/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ShpilkaWigdersonDepth3CircuitCore
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Shpilka–Wigderson Affine-Subspace Gate Elimination and Partial-Derivative Rank Preservation

This module mechanizes the two core technical engines of Shpilka and Wigderson's
(*CCC* 1999, `doi:10.1109/ccc.1999.766267`; *Comput. Complex.* 10(1):1–27, 2001,
`doi:10.1007/pl00001609`) lower bound for unrestricted (non-homogeneous) depth-3 (`ΣΠΣ`)
arithmetic circuits over fields of characteristic zero:

1. **Affine Variable Substitutions & Iterative High-Fan-In Gate Elimination (Section 1):**
   - Formalizes affine linear substitutions `substInLinearForm`, `substLinearForm`,
     `substInProdGate`, `substInDepth3SPS`, and single-variable elimination `elimVarForm`.
   - Proves `sw_eliminate_high_fanin_gates` and `sw_circuit_partition_after_elim`: eliminating
     high-fan-in product gates (`G.factors.length ≥ t`) yields `m ≤ n` (`(n - m) * t ≤ W(C)`),
     an embedding `freeIdx : Fin m ↪ Fin n`, and an affine parameterization
     `φ : Fin n → LinearForm F m` fixing every `freeIdx j` to `X_j` such that every high-fan-in
     gate restricts to `0` or a constant (`pdDimEq F k = 0` for `k ≥ 1`), giving
     `pdDimEq F k (substLinearForm φ C.toMvPoly) ≤ C.size * Nat.choose (t - 1) k` (and `0` for `t ≤ k`).
2. **Homogeneous Top-Component Projection & `Q(y)` Affine-Projection `pdDimEq` Bound (Section 2):**
   - Proves `pdDimEq_homogeneousComponent_le` and evaluates
     `homogeneousComponent d (substLinearForm φ (esym F n d)) = substLinearForm (linearFormHomogPart φ) (esym F n d)`.
   - Multiplies all nonzero dependent linear forms `Q(y) = ∏_{i ∈ J_nz} ℓ_i(y)`, extracts a
     nonzero monomial `μ` supported on `U` (`U.card ≤ n - m`), and shifts derivatives via `extractU`
     at `ν = μ + subsetMono U` to prove `sw_esym_affine_pdDimEq_lb`: whenever `n - m ≤ n - d` and
     `2 * k + 2 * (n - m) ≤ d`, `Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))`.
3. **Small-Codimension Non-Vanishing via Hessian Rank (`sw_esym_homog_vanish_codim_lb`, Section 3):**
   - Proves over every `[Field F] [CharZero F]` (`2 ≤ d ≤ n`) that if
     `substLinearForm (linearFormHomogPart φ) (esym F n d) = 0` under an affine parameterization
     `φ` fixing `freeIdx : Fin m ↪ Fin n`, then `3 * (n - m) + 2 * d ≥ n + 3`, using the Hessian
     of the polarized quadratic `q_v` at a class-separating vector `v = A *ᵥ y₀`
     (`Aᵀ H A = 0 ⇒ rank H ≤ 2 * (n - m)`, rank `≤ d - 1` outer-product decomposition `M`, and
     `P.natDegree = d - 2` root counting).
-/

namespace PNP.SWPartialDerivativeLinearRankCore

open scoped BigOperators
open Matrix
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds
open PNP.Depth3HomogeneousCircuitAndPDCore
open PNP.NisanWigdersonESymDepth3LB
open PNP.ShpilkaWigdersonDepth3CircuitCore

/-! ## Section 1: Affine Linear Substitutions & High-Fan-In Gate Elimination -/

/-- Substitute affine linear forms `φ : Fin n → LinearForm F m` into an affine `LinearForm F n`. -/
def substInLinearForm {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (L : LinearForm F n) : LinearForm F m where
  const := L.const + ∑ i : Fin n, L.coeffs i * (φ i).const
  coeffs := fun j => ∑ i : Fin n, L.coeffs i * (φ i).coeffs j

/-- Polynomial ring homomorphism `substLinearForm φ : MvPolynomial (Fin n) F →+* MvPolynomial (Fin m) F`
mapping `X_i ↦ (φ i).toMvPoly`. -/
noncomputable def substLinearForm {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) : MvPolynomial (Fin n) F →+* MvPolynomial (Fin m) F :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun i => (φ i).toMvPoly

/-- `substInLinearForm` commutes with `toMvPoly` and `substLinearForm`. -/
theorem substInLinearForm_toMvPoly {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (L : LinearForm F n) :
    (substInLinearForm φ L).toMvPoly = substLinearForm φ L.toMvPoly := by
  unfold substInLinearForm LinearForm.toMvPoly substLinearForm
  simp only [map_add, MvPolynomial.eval₂Hom_C, map_sum, map_mul, MvPolynomial.eval₂Hom_X']
  have hL :
      (∑ i : Fin n, MvPolynomial.C (L.coeffs i) * (MvPolynomial.C (φ i).const +
        ∑ j : Fin m, MvPolynomial.C ((φ i).coeffs j) * MvPolynomial.X j)) =
      (∑ i : Fin n, MvPolynomial.C (L.coeffs i * (φ i).const)) +
        ∑ j : Fin m, MvPolynomial.C (∑ i : Fin n, L.coeffs i * (φ i).coeffs j) *
          MvPolynomial.X j := by
    have h1 : ∀ i : Fin n,
        MvPolynomial.C (L.coeffs i) * (MvPolynomial.C (φ i).const +
          ∑ j : Fin m, MvPolynomial.C ((φ i).coeffs j) * MvPolynomial.X j) =
        MvPolynomial.C (L.coeffs i * (φ i).const) +
          ∑ j : Fin m, MvPolynomial.C (L.coeffs i * (φ i).coeffs j) * MvPolynomial.X j := by
      intro i
      rw [mul_add, ← map_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← mul_assoc, ← map_mul]
    calc (∑ i : Fin n, MvPolynomial.C (L.coeffs i) * (MvPolynomial.C (φ i).const +
            ∑ j : Fin m, MvPolynomial.C ((φ i).coeffs j) * MvPolynomial.X j))
        = ∑ i : Fin n, (MvPolynomial.C (L.coeffs i * (φ i).const) +
            ∑ j : Fin m, MvPolynomial.C (L.coeffs i * (φ i).coeffs j) * MvPolynomial.X j) :=
          Finset.sum_congr rfl fun i _ => h1 i
      _ = (∑ i : Fin n, MvPolynomial.C (L.coeffs i * (φ i).const)) +
            ∑ i : Fin n, ∑ j : Fin m,
              MvPolynomial.C (L.coeffs i * (φ i).coeffs j) * MvPolynomial.X j :=
          Finset.sum_add_distrib
      _ = (∑ i : Fin n, MvPolynomial.C (L.coeffs i * (φ i).const)) +
            ∑ j : Fin m, MvPolynomial.C (∑ i : Fin n, L.coeffs i * (φ i).coeffs j) *
              MvPolynomial.X j := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [map_sum, Finset.sum_mul]
  conv_rhs => simp only [LinearForm.toMvPoly]; rw [hL]
  rw [add_assoc]
  simp only [map_sum, map_mul]

/-- Substitute affine linear forms `φ` into a `Depth3ProdGate F n`. -/
def substInProdGate {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (G : Depth3ProdGate F n) : Depth3ProdGate F m where
  coeff := G.coeff
  factors := G.factors.map (substInLinearForm φ)

/-- `substInProdGate` preserves `factors.length`. -/
@[simp] theorem substInProdGate_factors_length {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (G : Depth3ProdGate F n) :
    (substInProdGate φ G).factors.length = G.factors.length := by
  simp [substInProdGate]

/-- `substInProdGate` commutes with `toMvPoly` and `substLinearForm`. -/
theorem substInProdGate_toMvPoly {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (G : Depth3ProdGate F n) :
    (substInProdGate φ G).toMvPoly = substLinearForm φ G.toMvPoly := by
  unfold substInProdGate Depth3ProdGate.toMvPoly
  rw [map_mul]
  have hC : substLinearForm φ (MvPolynomial.C G.coeff) = MvPolynomial.C G.coeff := by
    simp [substLinearForm]
  rw [hC, List.map_map, map_list_prod, List.map_map]
  congr 1
  congr 1
  exact List.map_congr_left fun L _ => substInLinearForm_toMvPoly φ L

/-- Substitute affine linear forms `φ` into an entire `SigmaPiSigma F n` circuit. -/
def substInDepth3SPS {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) : SigmaPiSigma F m where
  gates := C.gates.map (substInProdGate φ)

/-- `substInDepth3SPS` preserves `size`. -/
@[simp] theorem substInDepth3SPS_size {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) :
    (substInDepth3SPS φ C).size = C.size := by
  simp [substInDepth3SPS, Depth3SPS.size]

/-- `substInDepth3SPS` commutes with `toMvPoly` and `substLinearForm`. -/
theorem substInDepth3SPS_toMvPoly {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (C : SigmaPiSigma F n) :
    (substInDepth3SPS φ C).toMvPoly = substLinearForm φ C.toMvPoly := by
  unfold substInDepth3SPS Depth3SPS.toMvPoly
  rw [List.map_map, map_list_sum, List.map_map]
  congr 1
  exact List.map_congr_left fun G _ => substInProdGate_toMvPoly φ G

/-- Canonical coordinate linear form `X_i` in `n` variables. -/
def varLinearForm (F : Type) [Zero F] [One F] {n : Nat} (i : Fin n) : LinearForm F n where
  const := 0
  coeffs := fun j => if j = i then 1 else 0

/-- `(varLinearForm F i).toMvPoly = MvPolynomial.X i`. -/
@[simp] theorem varLinearForm_toMvPoly (F : Type) [CommSemiring F] {n : Nat} (i : Fin n) :
    (varLinearForm F i).toMvPoly = MvPolynomial.X i := by
  classical
  unfold varLinearForm LinearForm.toMvPoly
  rw [map_zero, zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [hji]
  · intro hnot; exact absurd (Finset.mem_univ i) hnot

/-- Substituting `varLinearForm F` is the identity ring homomorphism on `MvPolynomial (Fin n) F`. -/
theorem substLinearForm_varLinearForm {F : Type} [CommSemiring F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    substLinearForm (varLinearForm F (n := n)) f = f := by
  have heq : substLinearForm (varLinearForm F (n := n)) = RingHom.id _ := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [substLinearForm]) fun i => ?_
    simp [substLinearForm]
  exact RingHom.congr_fun heq f

/-- Compose two affine linear substitutions `φ : Fin n → LinearForm F m` and
`ψ : Fin m → LinearForm F k`. -/
def substComp {F : Type} [CommSemiring F] {n m k : Nat}
    (φ : Fin n → LinearForm F m) (ψ : Fin m → LinearForm F k) : Fin n → LinearForm F k :=
  fun i => substInLinearForm ψ (φ i)

/-- `substLinearForm (substComp φ ψ)` equals `(substLinearForm ψ).comp (substLinearForm φ)`. -/
theorem substLinearForm_comp {F : Type} [CommSemiring F] {n m k : Nat}
    (φ : Fin n → LinearForm F m) (ψ : Fin m → LinearForm F k) (f : MvPolynomial (Fin n) F) :
    substLinearForm (substComp φ ψ) f = substLinearForm ψ (substLinearForm φ f) := by
  have heq :
      substLinearForm (substComp φ ψ) = (substLinearForm ψ).comp (substLinearForm φ) := by
    refine MvPolynomial.ringHom_ext (fun c => by simp [substLinearForm]) fun i => ?_
    simp only [RingHom.comp_apply, substLinearForm, substComp, MvPolynomial.eval₂Hom_X']
    exact substInLinearForm_toMvPoly ψ (φ i)
  exact RingHom.congr_fun heq f

/-- Substituting any `ψ` into a constant `LinearForm` yields a constant `LinearForm`. -/
theorem substInLinearForm_isConst {F : Type} [CommSemiring F] {n m : Nat}
    {L : LinearForm F n} (hL : linearFormIsConst L) (ψ : Fin n → LinearForm F m) :
    linearFormIsConst (substInLinearForm ψ L) := by
  intro j
  change (∑ i : Fin n, L.coeffs i * (ψ i).coeffs j) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [hL i, zero_mul]

/-- Substituting `ψ` into `varLinearForm F i` yields `ψ i`. -/
@[simp] theorem substInLinearForm_varLinearForm {F : Type} [CommSemiring F] {n m : Nat}
    (i : Fin n) (ψ : Fin n → LinearForm F m) :
    substInLinearForm ψ (varLinearForm F i) = ψ i := by
  classical
  cases hψ : ψ i with
  | mk c cs =>
      unfold substInLinearForm varLinearForm
      have hc : (0 : F) + ∑ i_1 : Fin n, (if i_1 = i then (1 : F) else 0) * (ψ i_1).const = c := by
        rw [zero_add, Finset.sum_eq_single i]
        · simp [hψ]
        · intro j _ hji; simp [hji]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hcs : (fun j : Fin m =>
          ∑ i_1 : Fin n, (if i_1 = i then (1 : F) else 0) * (ψ i_1).coeffs j) = cs := by
        funext j
        rw [Finset.sum_eq_single i]
        · simp [hψ]
        · intro a _ hai; simp [hai]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      simp only [hc, hcs]

/-- Preimage index of `i ≠ p` in `Fin m` under `p.succAbove`. -/
private def predAboveFin {m : Nat} (p i : Fin (m + 1)) (hne : i ≠ p) : Fin m :=
  ⟨if i.val < p.val then i.val else i.val - 1, by
    split_ifs with hlt
    · omega
    · have hne_val : i.val ≠ p.val := fun h => hne (Fin.ext h)
      have hp_lt : p.val < m + 1 := p.isLt
      have hi_lt : i.val < m + 1 := i.isLt
      omega⟩

private theorem predAboveFin_succAbove {m : Nat} (p : Fin (m + 1)) (j : Fin m)
    (hne : p.succAbove j ≠ p) :
    predAboveFin p (p.succAbove j) hne = j := by
  unfold predAboveFin Fin.succAbove
  ext
  split_ifs with h1 h2 h3
  · rfl
  · exfalso
    have hj : j.castSucc.val < p.val := h1
    simp only [Fin.val_castSucc] at hj
    omega
  · exfalso
    have hj : ¬ (j.castSucc.val < p.val) := h1
    simp only [Fin.val_castSucc, Fin.val_succ] at hj h3
    omega
  · simp

/-- Single-variable affine elimination form `elimVarForm L p`: solves `L(x) = 0` for variable `p`
in terms of the remaining `m` variables `p.succAbove j`. -/
def elimVarForm {F : Type} [Field F] {m : Nat}
    (L : LinearForm F (m + 1)) (p : Fin (m + 1)) : Fin (m + 1) → LinearForm F m :=
  fun i =>
    if h : i = p then
      ⟨-(L.coeffs p)⁻¹ * L.const, fun j : Fin m => -(L.coeffs p)⁻¹ * L.coeffs (p.succAbove j)⟩
    else
      varLinearForm F (predAboveFin p i h)

/-- On `p.succAbove j`, `elimVarForm L p` equals `varLinearForm F j`. -/
@[simp] theorem elimVarForm_succAbove {F : Type} [Field F] {m : Nat}
    (L : LinearForm F (m + 1)) (p : Fin (m + 1)) (j : Fin m) :
    elimVarForm L p (p.succAbove j) = varLinearForm F j := by
  have hne : p.succAbove j ≠ p := Fin.succAbove_ne p j
  simp [elimVarForm, hne, predAboveFin_succAbove]

/-- Eliminating variable `p` where `L.coeffs p ≠ 0` annihilates `L` identically. -/
theorem substInLinearForm_elimVarForm_eq_zero {F : Type} [Field F] {m : Nat}
    (L : LinearForm F (m + 1)) (p : Fin (m + 1)) (hp : L.coeffs p ≠ 0) :
    (substInLinearForm (elimVarForm L p) L).toMvPoly = 0 := by
  have hconst : (substInLinearForm (elimVarForm L p) L).const = 0 := by
    change L.const + ∑ i : Fin (m + 1), L.coeffs i * (elimVarForm L p i).const = 0
    rw [Fin.sum_univ_succAbove _ p]
    have hp_val : (elimVarForm L p p).const = -(L.coeffs p)⁻¹ * L.const := by
      simp [elimVarForm]
    have hrest :
        (∑ j : Fin m, L.coeffs (p.succAbove j) * (elimVarForm L p (p.succAbove j)).const) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [elimVarForm_succAbove, varLinearForm]
    rw [hp_val, hrest, add_zero]
    have hmul : L.coeffs p * (-(L.coeffs p)⁻¹ * L.const) = -L.const := by
      calc L.coeffs p * (-(L.coeffs p)⁻¹ * L.const)
          = -(L.coeffs p * (L.coeffs p)⁻¹) * L.const := by ring
        _ = -1 * L.const := by rw [mul_inv_cancel₀ hp]
        _ = -L.const := by ring
    rw [hmul, add_neg_cancel]
  have hcoeffs : ∀ k : Fin m, (substInLinearForm (elimVarForm L p) L).coeffs k = 0 := by
    intro k
    change (∑ i : Fin (m + 1), L.coeffs i * (elimVarForm L p i).coeffs k) = 0
    rw [Fin.sum_univ_succAbove _ p]
    have hp_val : (elimVarForm L p p).coeffs k = -(L.coeffs p)⁻¹ * L.coeffs (p.succAbove k) := by
      simp [elimVarForm]
    have hrest :
        (∑ j : Fin m, L.coeffs (p.succAbove j) * (elimVarForm L p (p.succAbove j)).coeffs k) =
          L.coeffs (p.succAbove k) := by
      rw [Finset.sum_eq_single k]
      · simp [elimVarForm_succAbove, varLinearForm]
      · intro j _ hjk
        simp [elimVarForm_succAbove, varLinearForm, hjk.symm]
      · intro hnot; exact absurd (Finset.mem_univ k) hnot
    rw [hp_val, hrest]
    calc L.coeffs p * (-(L.coeffs p)⁻¹ * L.coeffs (p.succAbove k)) + L.coeffs (p.succAbove k)
        = (1 - L.coeffs p * (L.coeffs p)⁻¹) * L.coeffs (p.succAbove k) := by ring
      _ = (1 - 1) * L.coeffs (p.succAbove k) := by rw [mul_inv_cancel₀ hp]
      _ = 0 := by ring
  unfold LinearForm.toMvPoly
  rw [hconst, map_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [hcoeffs k, map_zero, zero_mul]

/-- If `G` contains a factor `L` with `L.coeffs p ≠ 0`, then `(substInProdGate (elimVarForm L p) G).toMvPoly = 0`. -/
theorem substInProdGate_elimVarForm_eq_zero {F : Type} [Field F] {m : Nat}
    (G : Depth3ProdGate F (m + 1)) {L : LinearForm F (m + 1)} (hL : L ∈ G.factors)
    (p : Fin (m + 1)) (hp : L.coeffs p ≠ 0) :
    (substInProdGate (elimVarForm L p) G).toMvPoly = 0 := by
  unfold substInProdGate Depth3ProdGate.toMvPoly
  have hzero : (0 : MvPolynomial (Fin m) F) ∈
      ((G.factors.map (substInLinearForm (elimVarForm L p))).map LinearForm.toMvPoly) := by
    rw [List.mem_map]
    refine ⟨substInLinearForm (elimVarForm L p) L, List.mem_map.mpr ⟨L, hL, rfl⟩,
      substInLinearForm_elimVarForm_eq_zero L p hp⟩
  rw [List.prod_eq_zero hzero, mul_zero]

/-- Composing `substInLinearForm` agrees with `substComp` on every `LinearForm`. -/
theorem substInLinearForm_substComp {F : Type} [CommSemiring F] {n m k : Nat}
    (φ : Fin n → LinearForm F m) (ψ : Fin m → LinearForm F k) (L : LinearForm F n) :
    substInLinearForm (substComp φ ψ) L = substInLinearForm ψ (substInLinearForm φ L) := by
  simp only [substInLinearForm, substComp]
  refine congrArg₂ LinearForm.mk ?_ (funext fun a => ?_)
  · simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
    rw [add_assoc]
    refine congrArg (L.const + ·) ?_
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring
  · simp only [Finset.mul_sum]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin m)))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => by ring

/-- **Iterative High-Fan-In Gate Elimination (`sw_eliminate_high_fanin_gates`):**
Given any list `gs` of `Depth3ProdGate F n`, iteratively eliminates one non-constant linear form
per gate whenever possible, producing `m ≤ n` (`n - gs.length ≤ m`), an embedding
`freeIdx : Fin m ↪ Fin n`, and affine linear forms `φ : Fin n → LinearForm F m` fixing every
`freeIdx j` to `varLinearForm F j` such that every gate `G ∈ gs` either evaluates to `0` under `φ`
or has all constant factors (hence `pdDimEq F k = 0` for `k ≥ 1`). -/
theorem sw_eliminate_high_fanin_gates {F : Type} [Field F] [DecidableEq F] {n : Nat} :
    ∀ gs : List (Depth3ProdGate F n),
      ∃ (m : Nat) (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m),
        m ≤ n ∧ n - gs.length ≤ m ∧
        (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) ∧
        (∀ G ∈ gs, (substInProdGate φ G).toMvPoly = 0 ∨
          ∀ L ∈ (substInProdGate φ G).factors, linearFormIsConst L)
  | [] =>
      ⟨n, Function.Embedding.refl _, varLinearForm F, le_rfl, Nat.sub_zero n ▸ le_rfl,
        fun _ => rfl, fun _ hG => nomatch hG⟩
  | G :: tl => by
      obtain ⟨m, freeIdx, φ, hmn, hmlen, hfree, htl⟩ := sw_eliminate_high_fanin_gates tl
      let G' := substInProdGate φ G
      by_cases hconst : ∀ L ∈ G'.factors, linearFormIsConst L
      · refine ⟨m, freeIdx, φ, hmn, ?_, hfree, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro G₀ hG₀
          rcases List.mem_cons.mp hG₀ with rfl | hG₀_tl
          · exact Or.inr hconst
          · exact htl G₀ hG₀_tl
      · push Not at hconst
        obtain ⟨L, hL_mem, hL_nc⟩ := hconst
        unfold linearFormIsConst at hL_nc
        push Not at hL_nc
        obtain ⟨p, hp⟩ := hL_nc
        have hm_pos : 1 ≤ m := Nat.lt_of_le_of_lt (Nat.zero_le p.val) p.isLt
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        let ψ := elimVarForm L p
        let freeIdx' : Fin m' ↪ Fin n := (Fin.succAboveEmb p).trans freeIdx
        let φ' : Fin n → LinearForm F m' := substComp φ ψ
        refine ⟨m', freeIdx', φ', by omega, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · intro j
          change substInLinearForm ψ (φ (freeIdx (p.succAbove j))) = varLinearForm F j
          rw [hfree (p.succAbove j), substInLinearForm_varLinearForm]
          exact elimVarForm_succAbove L p j
        · intro G₀ hG₀
          have hG₀_comp :
              (substInProdGate φ' G₀).toMvPoly =
                substLinearForm ψ (substInProdGate φ G₀).toMvPoly := by
            rw [substInProdGate_toMvPoly, substInProdGate_toMvPoly]
            exact substLinearForm_comp φ ψ G₀.toMvPoly
          rcases List.mem_cons.mp hG₀ with hG_eq | hG₀_tl
          · left
            rw [hG_eq]
            have h0 := substInProdGate_elimVarForm_eq_zero G' hL_mem p hp
            have hG'_eq : (substInProdGate ψ G').toMvPoly = (substInProdGate φ' G).toMvPoly := by
              rw [substInProdGate_toMvPoly, substInProdGate_toMvPoly,
                substInProdGate_toMvPoly]
              exact (substLinearForm_comp φ ψ G.toMvPoly).symm
            rw [← hG'_eq]
            exact h0
          · rcases htl G₀ hG₀_tl with hzero | hconst₀
            · left
              rw [hG₀_comp, hzero, map_zero]
            · right
              intro L' hL'
              simp only [substInProdGate, List.mem_map] at hL'
              obtain ⟨L₀, hL₀, rfl⟩ := hL'
              have hc₀ := hconst₀ (substInLinearForm φ L₀) (by
                simp only [substInProdGate, List.mem_map]
                exact ⟨L₀, hL₀, rfl⟩)
              change linearFormIsConst (substInLinearForm φ' L₀)
              dsimp only [φ']
              rw [substInLinearForm_substComp]
              exact substInLinearForm_isConst hc₀ ψ

/-- **High-Fan-In Circuit Elimination Corollary (`sw_circuit_partition_after_elim`):**
For any `C : SigmaPiSigma F n` and threshold `t ≥ 1`, eliminating the high-fan-in gates
`gs := C.gates.filter (fun G => t ≤ G.factors.length)` yields `m ≤ n`, `(n - m) * t ≤ W(C)`,
an embedding `freeIdx : Fin m ↪ Fin n`, and `φ : Fin n → LinearForm F m` fixing `freeIdx j` to
`X_j` such that for EVERY `k ≥ 1`:
`pdDimEq F k (substLinearForm φ C.toMvPoly) ≤ C.size * Nat.choose (t - 1) k`
(and `= 0` whenever `t ≤ k`). -/
theorem sw_circuit_partition_after_elim {F : Type} [Field F] [DecidableEq F] {n t : Nat}
    (ht : 1 ≤ t) (C : SigmaPiSigma F n) :
    ∃ (m : Nat) (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m),
      m ≤ n ∧
      (n - m) * t ≤ sigmaPiSigmaBottomProdWires C ∧
      (∀ j : Fin m, φ (freeIdx j) = varLinearForm F j) ∧
      (∀ k : Nat, 1 ≤ k →
        pdDimEq F k (substLinearForm φ C.toMvPoly) ≤ C.size * Nat.choose (t - 1) k) ∧
      (∀ k : Nat, 1 ≤ k → t ≤ k →
        pdDimEq F k (substLinearForm φ C.toMvPoly) = 0) := by
  let gs := C.gates.filter (fun G => t ≤ G.factors.length)
  obtain ⟨m, freeIdx, φ, hmn, hmlen, hfree, helim⟩ := sw_eliminate_high_fanin_gates gs
  have hgs_mul : gs.length * t ≤ sigmaPiSigmaBottomProdWires C := by
    have haux : ∀ ls : List (Depth3ProdGate F n),
        (ls.filter (fun G => t ≤ G.factors.length)).length * t ≤
          (ls.map fun G => G.factors.length).sum := by
      intro ls
      induction ls with
      | nil => simp
      | cons G tl ih =>
          simp only [List.filter_cons, List.map_cons, List.sum_cons]
          by_cases hG : t ≤ G.factors.length
          · simp only [decide_eq_true hG, ↓reduceIte, List.length_cons, Nat.succ_mul]
            omega
          · simp only [decide_eq_false hG, Bool.false_eq_true, ↓reduceIte]
            omega
    exact haux C.gates
  have hnm_mul : (n - m) * t ≤ sigmaPiSigmaBottomProdWires C :=
    (Nat.mul_le_mul_right t (by omega : n - m ≤ gs.length)).trans hgs_mul
  have hpart : ∀ k : Nat, 1 ≤ k →
      ∀ G' ∈ (substInDepth3SPS φ C).gates,
        pdDimEq F k G'.toMvPoly = 0 ∨ G'.factors.length < t := by
    intro k hk G' hG'
    simp only [substInDepth3SPS, List.mem_map] at hG'
    obtain ⟨G, hG_mem, rfl⟩ := hG'
    by_cases hG_hi : t ≤ G.factors.length
    · left
      have hG_gs : G ∈ gs := List.mem_filter.mpr ⟨hG_mem, decide_eq_true hG_hi⟩
      rcases helim G hG_gs with hzero | hconst
      · rw [hzero, pdDimEq_zero]
      · exact depth3ProdGate_pdDimEq_zero_of_all_const hk (substInProdGate φ G) hconst
    · right
      rw [substInProdGate_factors_length]
      omega
  refine ⟨m, freeIdx, φ, hmn, hnm_mul, hfree, ?_, ?_⟩
  · intro k hk
    rw [← substInDepth3SPS_toMvPoly, ← substInDepth3SPS_size φ C]
    exact depth3SPS_pdDimEq_le_of_partition ht (substInDepth3SPS φ C) (hpart k hk)
  · intro k hk htk
    rw [← substInDepth3SPS_toMvPoly]
    exact depth3SPS_pdDimEq_zero_of_partition_ge ht htk (substInDepth3SPS φ C) (hpart k hk)

/-! ## Section 2: Homogeneous Projection & `Q(y)` Affine-Projection `pdDimEq` Lower Bound -/

/-- Total degree of `μ + Finsupp.single i 1` is `Finsupp.weight 1 μ + 1`. -/
private theorem weight_one_add_single_sw {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) :
    Finsupp.weight (1 : Fin n → Nat) (μ + Finsupp.single i (1 : Nat)) =
      Finsupp.weight (1 : Fin n → Nat) μ + 1 := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

/-- `MvPolynomial.homogeneousComponent r` commutes with `MvPolynomial.pderiv i` by shifting degree
`r` to `r + 1`. -/
theorem homogeneousComponent_pderiv {F : Type} [CommSemiring F] {m : Nat}
    (i : Fin m) (r : Nat) (p : MvPolynomial (Fin m) F) :
    MvPolynomial.homogeneousComponent r (MvPolynomial.pderiv i p) =
      MvPolynomial.pderiv i (MvPolynomial.homogeneousComponent (r + 1) p) := by
  ext μ
  simp only [MvPolynomial.coeff_homogeneousComponent, MvPolynomial.coeff_pderiv]
  have hwt : Finsupp.degree (μ + Finsupp.single i (1 : Nat)) =
      Finsupp.degree μ + 1 := by
    rw [Finsupp.degree_eq_weight_one]
    exact weight_one_add_single_sw μ i
  rw [hwt]
  by_cases hr : Finsupp.degree μ = r
  · simp [hr]
  · simp [hr]

/-- `MvPolynomial.homogeneousComponent` commutes with `tuplePDeriv` for `k ≤ d`. -/
theorem homogeneousComponent_tuplePDeriv {F : Type} [CommSemiring F] {m : Nat} :
    {k : Nat} → (w : Fin k → Fin m) → {d : Nat} → k ≤ d → (p : MvPolynomial (Fin m) F) →
      MvPolynomial.homogeneousComponent (d - k) (tuplePDeriv w p) =
        tuplePDeriv w (MvPolynomial.homogeneousComponent d p)
  | 0, _, d, _, p => by simp
  | k + 1, w, d, hkd, p => by
      rw [tuplePDeriv_succ, tuplePDeriv_succ, homogeneousComponent_pderiv]
      have hsub : (d - (k + 1)) + 1 = d - k := by omega
      rw [hsub, homogeneousComponent_tuplePDeriv (fun j => w j.succ) (by omega) p]

/-- Passing to the homogeneous degree-`d` component cannot increase `pdDimEq F k` (`k ≤ d`). -/
theorem pdDimEq_homogeneousComponent_le {F : Type} [Field F] {m d k : Nat} (hkd : k ≤ d)
    (f : MvPolynomial (Fin m) F) :
    pdDimEq F k (MvPolynomial.homogeneousComponent d f) ≤ pdDimEq F k f := by
  have := pdSpaceEq_finite F k f
  let L : MvPolynomial (Fin m) F →ₗ[F] MvPolynomial (Fin m) F :=
    MvPolynomial.homogeneousComponent (d - k)
  have hsub : pdSpaceEq F k (MvPolynomial.homogeneousComponent d f) ≤
      (pdSpaceEq F k f).map L := by
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    refine ⟨tuplePDeriv w f, tuplePDeriv_mem_pdSpaceEq w f, ?_⟩
    exact homogeneousComponent_tuplePDeriv w hkd f
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le L (pdSpaceEq F k f))

/-- Homogeneous linear part of an affine linear substitution `φ`. -/
def linearFormHomogPart {F : Type} [Zero F] {n m : Nat}
    (φ : Fin n → LinearForm F m) : Fin n → LinearForm F m :=
  fun i => ⟨0, (φ i).coeffs⟩

/-- Every `(linearFormHomogPart φ i).toMvPoly` is homogeneous of degree `1`. -/
theorem linearFormHomogPart_isHomogeneous {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (i : Fin n) :
    (linearFormHomogPart φ i).toMvPoly.IsHomogeneous 1 := by
  unfold linearFormHomogPart LinearForm.toMvPoly
  rw [map_zero, zero_add]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun j _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin m) ((φ i).coeffs j)).mul
    (MvPolynomial.isHomogeneous_X F j)

/-- A product of `< d` homogeneous degree-1 polynomials (times a constant) has zero degree-`d`
homogeneous component. -/
private theorem homogeneousComponent_C_mul_prod_fin {F : Type} [CommSemiring F] {n m d : Nat}
    (c : F) (T : Finset (Fin n)) (g : Fin n → MvPolynomial (Fin m) F)
    (hg : ∀ i ∈ T, (g i).IsHomogeneous 1) (hlt : T.card < d) :
    MvPolynomial.homogeneousComponent d (MvPolynomial.C c * ∏ i ∈ T, g i) = 0 := by
  have hhom : (MvPolynomial.C c * ∏ i ∈ T, g i).IsHomogeneous T.card := by
    have hp := MvPolynomial.IsHomogeneous.prod T g (fun _ => 1) hg
    simpa using (MvPolynomial.isHomogeneous_C (Fin m) c).mul hp
  ext μ
  rw [MvPolynomial.coeff_homogeneousComponent, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
    Pi.zero_apply]
  split_ifs with hwt
  · by_contra hne
    have h1 := hhom hne
    rw [Finsupp.degree_eq_weight_one] at hwt
    have h1' : (Finsupp.weight fun _ : Fin m => (1 : Nat)) μ = T.card := h1
    omega
  · rfl

/-- The degree-`d` homogeneous component of `substLinearForm φ (esym F n d)` equals
`substLinearForm (linearFormHomogPart φ) (esym F n d)`. -/
theorem homogeneousComponent_subst_esym {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (d : Nat) :
    MvPolynomial.homogeneousComponent d (substLinearForm φ (esym F n d)) =
      substLinearForm (linearFormHomogPart φ) (esym F n d) := by
  classical
  rw [esym, ← esymmOn_univ, esymmOn, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  have hScard : S.card = d := (Finset.mem_powersetCard.mp hS).2
  conv_lhs => rw [map_prod]
  conv_rhs => rw [map_prod]
  have hprod_split :
      (∏ i ∈ S, substLinearForm φ (MvPolynomial.X i)) =
      ∏ i ∈ S, ((linearFormHomogPart φ i).toMvPoly + MvPolynomial.C (φ i).const) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    simp [substLinearForm, linearFormHomogPart, LinearForm.toMvPoly, add_comm]
  rw [hprod_split, Finset.prod_add, map_sum]
  rw [Finset.sum_eq_single S]
  · simp only [Finset.sdiff_self, Finset.prod_empty, mul_one]
    have hhom : (∏ i ∈ S, (linearFormHomogPart φ i).toMvPoly).IsHomogeneous d := by
      have hp := MvPolynomial.IsHomogeneous.prod S
        (fun i => (linearFormHomogPart φ i).toMvPoly) (fun _ => 1)
        fun i _ => linearFormHomogPart_isHomogeneous φ i
      simpa [hScard] using hp
    have heq : (∏ i ∈ S, substLinearForm (linearFormHomogPart φ) (MvPolynomial.X i)) =
        ∏ i ∈ S, (linearFormHomogPart φ i).toMvPoly :=
      Finset.prod_congr rfl fun i _ => by simp [substLinearForm]
    rw [heq]
    ext μ
    rw [MvPolynomial.coeff_homogeneousComponent]
    split_ifs with hwt
    · rfl
    · symm
      by_contra hne
      have h1 : (Finsupp.weight fun _ : Fin m => (1 : Nat)) μ = d := hhom hne
      rw [Finsupp.degree_eq_weight_one] at hwt
      exact hwt h1
  · intro T hT hTS
    have hTsub : T ⊆ S := Finset.mem_powerset.mp hT
    have hTlt : T.card < d := by
      have hss : T ⊂ S := lt_of_le_of_ne hTsub hTS
      have := Finset.card_lt_card hss
      omega
    have hCprod : (∏ i ∈ S \ T, MvPolynomial.C (φ i).const) =
        MvPolynomial.C (∏ i ∈ S \ T, (φ i).const) :=
      (map_prod (MvPolynomial.C : F →+* MvPolynomial (Fin m) F) _ _).symm
    rw [mul_comm, hCprod]
    exact homogeneousComponent_C_mul_prod_fin _ T (fun i => (linearFormHomogPart φ i).toMvPoly)
      (fun i _ => linearFormHomogPart_isHomogeneous φ i) hTlt
  · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot

/- Helper implementation for coefficient extraction `extractUFun ν U`. -/
private noncomputable def extractUFun {F : Type} [CommSemiring F] {m : Nat}
    (ν : Fin m →₀ Nat) (U : Finset (Fin m)) (p : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F :=
  ∑ β ∈ p.support, if (∀ i ∈ U, β i = ν i) then MvPolynomial.monomial (β - ν) (p.coeff β) else 0

/-- Coefficient extraction linear map `extractU ν U`: retains only monomials agreeing with `ν` on
`U` and shifts them down by `ν`. -/
noncomputable def extractU {F : Type} [CommSemiring F] {m : Nat}
    (ν : Fin m →₀ Nat) (U : Finset (Fin m)) :
    MvPolynomial (Fin m) F →ₗ[F] MvPolynomial (Fin m) F where
  toFun := extractUFun ν U
  map_add' p q := by
    classical
    unfold extractUFun
    let s : Finset (Fin m →₀ Nat) := p.support ∪ q.support
    have hs_add : (p + q).support ⊆ s := MvPolynomial.support_add
    have hpq_s : (∑ β ∈ (p + q).support, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) ((p + q).coeff β) else 0) =
        ∑ β ∈ s, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) ((p + q).coeff β) else 0 := by
      refine Finset.sum_subset hs_add fun β _ hβ => ?_
      have h0 : (p + q).coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]
      simp
    have hp_s : (∑ β ∈ p.support, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (p.coeff β) else 0) =
        ∑ β ∈ s, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (p.coeff β) else 0 := by
      refine Finset.sum_subset Finset.subset_union_left fun β _ hβ => ?_
      have h0 : p.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]
      simp
    have hq_s : (∑ β ∈ q.support, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (q.coeff β) else 0) =
        ∑ β ∈ s, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (q.coeff β) else 0 := by
      refine Finset.sum_subset Finset.subset_union_right fun β _ hβ => ?_
      have h0 : q.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]
      simp
    rw [hpq_s, hp_s, hq_s, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [AddMonoidAlgebra.coeff_add, map_add]
  map_smul' a p := by
    classical
    unfold extractUFun
    rw [RingHom.id_apply, Finset.smul_sum]
    let s : Finset (Fin m →₀ Nat) := (a • p).support ∪ p.support
    have hap_s : (∑ β ∈ (a • p).support, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) ((a • p).coeff β) else 0) =
        ∑ β ∈ s, if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) ((a • p).coeff β) else 0 := by
      refine Finset.sum_subset Finset.subset_union_left fun β _ hβ => ?_
      have h0 : (a • p).coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]
      simp
    have hp_s : (∑ β ∈ p.support, a • if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (p.coeff β) else 0) =
        ∑ β ∈ s, a • if (∀ i ∈ U, β i = ν i) then
          MvPolynomial.monomial (β - ν) (p.coeff β) else 0 := by
      refine Finset.sum_subset Finset.subset_union_right fun β _ hβ => ?_
      have h0 : p.coeff β = 0 := MvPolynomial.notMem_support_iff.mp hβ
      rw [h0]
      simp
    rw [hap_s, hp_s]
    refine Finset.sum_congr rfl fun β _ => ?_
    split_ifs <;> simp [AddMonoidAlgebra.coeff_smul, MvPolynomial.smul_monomial]

/-- Exact coefficient formula for `extractU ν U p` when `ν` is supported on `U`. -/
theorem extractU_coeff {F : Type} [CommSemiring F] {m : Nat}
    {ν : Fin m →₀ Nat} {U : Finset (Fin m)} (hν_supp : ∀ i ∉ U, ν i = 0)
    (p : MvPolynomial (Fin m) F) (α : Fin m →₀ Nat) :
    (extractU ν U p).coeff α = if (∀ i ∈ U, α i = 0) then p.coeff (ν + α) else 0 := by
  classical
  change (extractUFun ν U p).coeff α = _
  unfold extractUFun
  rw [MvPolynomial.coeff_sum]
  by_cases hα : ∀ i ∈ U, α i = 0
  · rw [ite_eq_left_iff.mpr fun hc => absurd hα hc]
    by_cases hmem : ν + α ∈ p.support
    · rw [Finset.sum_eq_single (ν + α)]
      · have hagree : ∀ i ∈ U, (ν + α) i = ν i := fun i hi => by
          simp [Finsupp.add_apply, hα i hi]
        have hsub : (ν + α) - ν = α := by ext i; simp
        rw [ite_eq_left_iff.mpr fun hc => absurd hagree hc, hsub, MvPolynomial.coeff_monomial,
          ite_eq_left_iff.mpr fun hc => absurd rfl hc]
      · intro β _ hβne
        split_ifs with hagree
        · rw [MvPolynomial.coeff_monomial]
          split_ifs with hsub
          · exfalso
            apply hβne
            ext i
            by_cases hi : i ∈ U
            · rw [Finsupp.add_apply, hα i hi, add_zero, hagree i hi]
            · have hνi : ν i = 0 := hν_supp i hi
              have hsubi := congrArg (fun f : Fin m →₀ Nat => f i) hsub
              simp only [Finsupp.tsub_apply, hνi, tsub_zero] at hsubi
              simp [Finsupp.add_apply, hνi, hsubi]
          · rfl
        · simp
      · intro hnot; exact absurd hmem hnot
    · have hp0 : p.coeff (ν + α) = 0 := MvPolynomial.notMem_support_iff.mp hmem
      rw [hp0]
      refine Finset.sum_eq_zero fun β _ => ?_
      split_ifs with hagree
      · rw [MvPolynomial.coeff_monomial]
        split_ifs with hsub
        · exfalso
          apply hmem
          have hEq : ν + α = β := by
            ext i
            by_cases hi : i ∈ U
            · rw [Finsupp.add_apply, hα i hi, add_zero, hagree i hi]
            · have hνi : ν i = 0 := hν_supp i hi
              have hsubi := congrArg (fun f : Fin m →₀ Nat => f i) hsub
              simp only [Finsupp.tsub_apply, hνi, tsub_zero] at hsubi
              simp [Finsupp.add_apply, hνi, hsubi]
          rwa [hEq]
        · rfl
      · simp
  · simp only [hα, ↓reduceIte]
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with hagree
    · rw [MvPolynomial.coeff_monomial]
      split_ifs with hsub
      · exfalso
        apply hα
        intro i hi
        have hsubi := congrArg (fun f : Fin m →₀ Nat => f i) hsub
        simp only [Finsupp.tsub_apply, hagree i hi, tsub_self] at hsubi
        exact hsubi.symm
      · rfl
    · simp

/-- `extractU ν U` commutes with `MvPolynomial.pderiv i` for every variable `i ∉ U`. -/
theorem extractU_pderiv_of_notMem {F : Type} [CommSemiring F] {m : Nat}
    {ν : Fin m →₀ Nat} {U : Finset (Fin m)} (hν_supp : ∀ i ∉ U, ν i = 0)
    {i : Fin m} (hi : i ∉ U) (p : MvPolynomial (Fin m) F) :
    extractU ν U (MvPolynomial.pderiv i p) = MvPolynomial.pderiv i (extractU ν U p) := by
  ext α
  rw [extractU_coeff hν_supp, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
    extractU_coeff hν_supp]
  have hsingle : ∀ j ∈ U, (α + Finsupp.single i (1 : Nat)) j = α j := by
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hji]
  by_cases hα : ∀ j ∈ U, α j = 0
  · have hα1 : ∀ j ∈ U, (α + Finsupp.single i (1 : Nat)) j = 0 := fun j hj => by
      rw [hsingle j hj, hα j hj]
    rw [ite_eq_left_iff.mpr (fun hc => absurd hα1 hc), ite_eq_left_iff.mpr (fun hc => absurd hα hc)]
    have hνi : ν i = 0 := hν_supp i hi
    have hadd : ν + α + Finsupp.single i (1 : Nat) = ν + (α + Finsupp.single i (1 : Nat)) := by
      abel
    have hsingle0 : (Finsupp.single i (1 : Nat)) i = 1 := Finsupp.single_eq_same
    rw [hadd, Finsupp.add_apply, hνi, zero_add]
  · have hα1 : ¬ ∀ j ∈ U, (α + Finsupp.single i (1 : Nat)) j = 0 := by
      intro h
      apply hα
      intro j hj
      have hj0 := h j hj
      rwa [hsingle j hj] at hj0
    rw [ite_eq_right_iff.mpr (fun hc => absurd hc hα1),
      ite_eq_right_iff.mpr (fun hc => absurd hc hα), zero_mul]

/-- `extractU ν U` commutes with `tuplePDeriv w` whenever every index in `w` avoids `U`. -/
theorem extractU_tuplePDeriv {F : Type} [CommSemiring F] {m : Nat}
    {ν : Fin m →₀ Nat} {U : Finset (Fin m)} (hν_supp : ∀ i ∉ U, ν i = 0) :
    {k : Nat} → (w : Fin k → Fin m) → (hw : ∀ a : Fin k, w a ∉ U) →
      (p : MvPolynomial (Fin m) F) →
      extractU ν U (tuplePDeriv w p) = tuplePDeriv w (extractU ν U p)
  | 0, _, _, _ => rfl
  | _ + 1, w, hw, p => by
      rw [tuplePDeriv_succ, tuplePDeriv_succ,
        extractU_pderiv_of_notMem hν_supp (hw 0),
        extractU_tuplePDeriv hν_supp (fun j => w j.succ) (fun j => hw j.succ) p]

/-- Lower bound `pdDimEq F k (extractU ν U g) ≤ pdDimEq F k g` whenever `ν` is supported on `U`. -/
theorem pdDimEq_extractU_le {F : Type} [Field F] {m k : Nat}
    {ν : Fin m →₀ Nat} {U : Finset (Fin m)} (hν_supp : ∀ i ∉ U, ν i = 0)
    (g : MvPolynomial (Fin m) F) :
    pdDimEq F k (extractU ν U g) ≤ pdDimEq F k g := by
  classical
  have hzero_U : ∀ i ∈ U, MvPolynomial.pderiv i (extractU ν U g) = 0 := by
    intro i hi
    ext α
    rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
    have hcoeff : (extractU ν U g).coeff (α + Finsupp.single i (1 : Nat)) = 0 := by
      rw [extractU_coeff hν_supp]
      have hne : ¬ ∀ j ∈ U, (α + Finsupp.single i (1 : Nat)) j = 0 := by
        intro h
        have hi0 := h i hi
        simp [Finsupp.add_apply] at hi0
      simp only [hne, ↓reduceIte]
    rw [hcoeff, zero_mul]
  have hcomm : ∀ (r : Nat) (q : MvPolynomial (Fin m) F) (i : Fin m) (u : Fin r → Fin m),
      MvPolynomial.pderiv i (tuplePDeriv u q) = tuplePDeriv u (MvPolynomial.pderiv i q) := by
    intro r
    induction r with
    | zero => intro q i u; rfl
    | succ r' ihr =>
        intro q i u
        rw [tuplePDeriv_succ, tuplePDeriv_succ, pderiv_comm, ihr q i (fun j => u j.succ)]
  have hzero_tuple : ∀ {r : Nat} (w : Fin r → Fin m),
      (∃ a : Fin r, w a ∈ U) → tuplePDeriv w (extractU ν U g) = 0 := by
    intro r w
    induction r with
    | zero => rintro ⟨a, _⟩; exact Fin.elim0 a
    | succ r ih =>
        rintro ⟨a, ha⟩
        rw [tuplePDeriv_succ]
        refine Fin.cases (fun ha0 => ?_) (fun a' ha' => ?_) a ha
        · rw [hcomm r (extractU ν U g) (w 0) (fun j => w j.succ), hzero_U (w 0) ha0,
            tuplePDeriv_zero_poly]
        · rw [ih (fun j => w j.succ) ⟨a', ha'⟩, map_zero]
  have := pdSpaceEq_finite F k g
  have hsub : pdSpaceEq F k (extractU ν U g) ≤ (pdSpaceEq F k g).map (extractU ν U) := by
    rw [pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    dsimp only
    by_cases hw : ∀ a : Fin k, w a ∉ U
    · refine ⟨tuplePDeriv w g, tuplePDeriv_mem_pdSpaceEq w g, ?_⟩
      exact extractU_tuplePDeriv hν_supp w hw g
    · push Not at hw
      rw [hzero_tuple w hw]
      exact Submodule.zero_mem _
  exact (Submodule.finrank_mono hsub).trans (Submodule.finrank_map_le (extractU ν U) _)

/-- Lifting `tuplePDeriv` along `MvPolynomial.rename ι` for an injective embedding `ι : Fin a ↪ Fin m`. -/
private theorem rename_tuplePDeriv {F : Type} [CommSemiring F] {a m : Nat} (ι : Fin a ↪ Fin m) :
    {k : Nat} → (w : Fin k → Fin a) → (p : MvPolynomial (Fin a) F) →
      MvPolynomial.rename ι (tuplePDeriv w p) =
        tuplePDeriv (fun j => ι (w j)) (MvPolynomial.rename ι p)
  | 0, _, _ => rfl
  | _ + 1, w, p => by
      rw [tuplePDeriv_succ, tuplePDeriv_succ]
      have hp : ∀ q : MvPolynomial (Fin a) F, ∀ i : Fin a,
          MvPolynomial.rename ι (MvPolynomial.pderiv i q) =
            MvPolynomial.pderiv (ι i) (MvPolynomial.rename ι q) := by
        intro q i
        induction q using MvPolynomial.induction_on with
        | C c => simp
        | add f g hf hg => simp [map_add, hf, hg]
        | mul_X f j hf =>
            simp only [map_mul, MvPolynomial.rename_X, Derivation.leibniz, smul_eq_mul]
            by_cases hji : j = i
            · subst hji
              simp only [MvPolynomial.pderiv_X_self, map_add, map_mul, MvPolynomial.rename_X,
                mul_one, hf]
            · have hine : ι j ≠ ι i := fun h => hji (ι.injective h)
              simp only [MvPolynomial.pderiv_X_of_ne hji, MvPolynomial.pderiv_X_of_ne hine,
                map_mul, MvPolynomial.rename_X, mul_zero, zero_add, hf]
      rw [hp, rename_tuplePDeriv ι (fun j => w j.succ) p]

/-- Lower bound `pdDimEq F k (esymmOn S d') ≥ pdDimEq F k (MvPolynomial.esymm (Fin S.card) F d')`
over every field `F`. -/
theorem pdDimEq_esymmOn_ge {F : Type} [Field F] {m : Nat} (S : Finset (Fin m)) (d' k : Nat) :
    pdDimEq F k (MvPolynomial.esymm (Fin S.card) F d') ≤ pdDimEq F k (esymmOn S d') := by
  classical
  let ι : Fin S.card ↪ Fin m := (S.orderEmbOfFin rfl).toEmbedding
  have hren_esym : MvPolynomial.rename ι (MvPolynomial.esymm (Fin S.card) F d') =
      esymmOn S d' := by
    rw [← esymmOn_univ, esymmOn, esymmOn, map_sum]
    refine Finset.sum_bij (fun A _ => A.map ι) ?_ ?_ ?_ ?_
    · intro A hA
      have hAc := (Finset.mem_powersetCard.mp hA).2
      refine Finset.mem_powersetCard.mpr ⟨?_, by simp [hAc]⟩
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨a, _, rfl⟩
      exact Finset.orderEmbOfFin_mem S rfl a
    · intro A₁ _ A₂ _ hEq
      exact Finset.map_injective ι hEq
    · intro B hB
      rcases Finset.mem_powersetCard.mp hB with ⟨hBS, hBc⟩
      let A : Finset (Fin S.card) := Finset.univ.filter fun a => ι a ∈ B
      refine ⟨A, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩, ?_⟩
      · have hmap : A.map ι = B := by
          ext x
          simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · rintro ⟨a, haB, rfl⟩; exact haB
          · intro hxB
            have hxS : x ∈ S := hBS hxB
            have hx_range : x ∈ Set.range (S.orderEmbOfFin rfl) := by
              rw [Finset.range_orderEmbOfFin S rfl]
              exact hxS
            obtain ⟨a, ha⟩ := Set.mem_range.mp hx_range
            exact ⟨a, ha ▸ hxB, ha⟩
        rw [← Finset.card_map ι, hmap, hBc]
      · ext x
        simp only [A, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨a, haB, rfl⟩; exact haB
        · intro hxB
          have hxS : x ∈ S := hBS hxB
          have hx_range : x ∈ Set.range (S.orderEmbOfFin rfl) := by
            rw [Finset.range_orderEmbOfFin S rfl]
            exact hxS
          obtain ⟨a, ha⟩ := Set.mem_range.mp hx_range
          exact ⟨a, ha ▸ hxB, ha⟩
    · intro A _
      rw [map_prod, Finset.prod_map]
      refine Finset.prod_congr rfl fun a _ => by simp
  let L : MvPolynomial (Fin S.card) F →ₗ[F] MvPolynomial (Fin m) F :=
    (MvPolynomial.rename (⇑ι) : MvPolynomial (Fin S.card) F →ₐ[F] MvPolynomial (Fin m) F).toLinearMap
  have hLinj : Function.Injective L := MvPolynomial.rename_injective (⇑ι) ι.injective
  have hsub : (pdSpaceEq F k (MvPolynomial.esymm (Fin S.card) F d')).map L ≤
      pdSpaceEq F k (esymmOn S d') := by
    rw [Submodule.map_le_iff_le_comap, pdSpaceEq, Submodule.span_le]
    rintro _ ⟨w, rfl⟩
    change (MvPolynomial.rename (⇑ι) : MvPolynomial (Fin S.card) F →ₐ[F] MvPolynomial (Fin m) F)
        (tuplePDeriv w (MvPolynomial.esymm (Fin S.card) F d')) ∈
      pdSpaceEq F k (esymmOn S d')
    rw [rename_tuplePDeriv, hren_esym]
    exact tuplePDeriv_mem_pdSpaceEq (fun j => ι (w j)) (esymmOn S d')
  have hdim_eq :
      Module.finrank F ↥((pdSpaceEq F k (MvPolynomial.esymm (Fin S.card) F d')).map L) =
        pdDimEq F k (MvPolynomial.esymm (Fin S.card) F d') :=
    (Submodule.equivMapOfInjective L hLinj _).finrank_eq.symm
  rw [← hdim_eq]
  have := pdSpaceEq_finite F k (esymmOn S d')
  exact Submodule.finrank_mono hsub

/-- **Shpilka–Wigderson Affine-Projection `pdDimEq` Lower Bound (`sw_esym_affine_pdDimEq_lb`):**
Over every `[Field F] [CharZero F]`, let `freeIdx : Fin m ↪ Fin n` and
`φ : Fin n → LinearForm F m` satisfy `∀ j, φ (freeIdx j) = varLinearForm F j` (so `φ`
parameterizes an affine subspace of codimension `n - m`). Whenever `n - m ≤ n - d` and
`2 * k + 2 * (n - m) ≤ d` (with `d ≤ n`), we have:
`Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d))`. -/
theorem sw_esym_affine_pdDimEq_lb {F : Type} [Field F] [CharZero F] {n m d k : Nat}
    (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m)
    (hfree : ∀ j : Fin m, φ (freeIdx j) = varLinearForm F j)
    (hr_ub : n - m ≤ n - d) (hkd : 2 * k + 2 * (n - m) ≤ d) (hdn : d ≤ n) :
    Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (substLinearForm φ (esym F n d)) := by
  classical
  have hkd_le : k ≤ d := by omega
  have hstep1 : pdDimEq F k (substLinearForm (linearFormHomogPart φ) (esym F n d)) ≤
      pdDimEq F k (substLinearForm φ (esym F n d)) := by
    rw [← homogeneousComponent_subst_esym φ d]
    exact pdDimEq_homogeneousComponent_le hkd_le _
  let φ₀ := linearFormHomogPart φ
  let ℓ : Fin n → MvPolynomial (Fin m) F := fun i => (φ₀ i).toMvPoly
  have hℓ_free : ∀ j : Fin m, ℓ (freeIdx j) = MvPolynomial.X j := by
    intro j
    dsimp only [ℓ, φ₀, linearFormHomogPart]
    rw [hfree j]
    simp [varLinearForm, LinearForm.toMvPoly]
  have hℓ_hom : ∀ i : Fin n, (ℓ i).IsHomogeneous 1 := linearFormHomogPart_isHomogeneous φ
  let I : Finset (Fin n) := Finset.univ.map freeIdx
  let J : Finset (Fin n) := Finset.univ \ I
  let J_nz : Finset (Fin n) := J.filter fun i => ℓ i ≠ 0
  have hI_card : I.card = m := by simp [I]
  have hm_le_n : m ≤ n := by
    simpa using Fintype.card_le_of_injective freeIdx freeIdx.injective
  have hJ_card : J.card = n - m := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      hI_card]
  have hJnz_le : J_nz.card ≤ n - m := (Finset.card_filter_le _ _).trans hJ_card.le
  let Q : MvPolynomial (Fin m) F := ∏ i ∈ J_nz, ℓ i
  have hQ_ne : Q ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact (Finset.mem_filter.mp hi).2
  have hQ_supp : Q.support.Nonempty := MvPolynomial.support_nonempty.mpr hQ_ne
  obtain ⟨μ, hμ_mem⟩ := hQ_supp
  have hQ_coeff : Q.coeff μ ≠ 0 := MvPolynomial.mem_support_iff.mp hμ_mem
  have hQ_hom : Q.IsHomogeneous J_nz.card := by
    have hp := MvPolynomial.IsHomogeneous.prod J_nz ℓ (fun _ => 1) fun i _ => hℓ_hom i
    simpa using hp
  have hμ_wt : Finsupp.weight (1 : Fin m → Nat) μ = J_nz.card := hQ_hom hQ_coeff
  let U : Finset (Fin m) := μ.support
  have hU_card : U.card ≤ J_nz.card := by
    have h1 : U.card = ∑ i ∈ U, 1 := by simp
    have h2 : ∑ i ∈ U, 1 ≤ ∑ i ∈ U, μ i := Finset.sum_le_sum fun i hi =>
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi))
    have h3 : ∑ i ∈ U, μ i = Finsupp.weight (1 : Fin m → Nat) μ := by
      simp [U, Finsupp.weight_apply, Finsupp.sum]
    omega
  let ν : Fin m →₀ Nat := μ + subsetMono U
  have hν_supp : ∀ i ∉ U, ν i = 0 := by
    intro i hi
    have hμ0 : μ i = 0 := Finsupp.notMem_support_iff.mp hi
    simp [ν, Finsupp.add_apply, hμ0, subsetMono_apply, hi]
  let d' : Nat := d - J_nz.card - U.card
  have hd_ge : J_nz.card + U.card ≤ d := by omega
  have hextract_eq :
      extractU ν U (substLinearForm φ₀ (esym F n d)) =
        MvPolynomial.C (Q.coeff μ) * esymmOn (Finset.univ \ U) d' := by
    have hpoly :
        substLinearForm φ₀ (esym F n d) =
          ((∏ j : Fin m, (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X)) *
            (∏ i ∈ J_nz, (1 + Polynomial.C (ℓ i) * Polynomial.X))).coeff d := by
      rw [esym, esymm_eq_prod_one_add_X_coeff]
      have hmap : substLinearForm φ₀
          ((∏ i : Fin n, (1 + Polynomial.C (MvPolynomial.X i : MvPolynomial (Fin n) F) *
            Polynomial.X)).coeff d) =
          ((∏ i : Fin n, (1 + Polynomial.C (ℓ i) * Polynomial.X))).coeff d := by
        rw [← Polynomial.coeff_map]
        congr 2
        rw [Polynomial.map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp [ℓ, substLinearForm]
      rw [hmap]
      congr 1
      have hIJ : (∏ i : Fin n, (1 + Polynomial.C (ℓ i) * Polynomial.X)) =
          (∏ i ∈ I, (1 + Polynomial.C (ℓ i) * Polynomial.X)) *
            (∏ i ∈ J, (1 + Polynomial.C (ℓ i) * Polynomial.X)) := by
        rw [← Finset.prod_union (Finset.disjoint_sdiff)]
        congr 1
        ext i; simp [I]
      have hI_eq : (∏ i ∈ I, (1 + Polynomial.C (ℓ i) * Polynomial.X)) =
          ∏ j : Fin m, (1 + Polynomial.C (MvPolynomial.X j) * Polynomial.X) := by
        simp only [I, Finset.prod_map]
        refine Finset.prod_congr rfl fun j _ => by simp only [hℓ_free j]
      have hJ_eq : (∏ i ∈ J, (1 + Polynomial.C (ℓ i) * Polynomial.X)) =
          ∏ i ∈ J_nz, (1 + Polynomial.C (ℓ i) * Polynomial.X) := by
        have hJ_split :
            (∏ i ∈ J_nz, (1 + Polynomial.C (ℓ i) * Polynomial.X)) *
              (∏ i ∈ J.filter (fun i => ¬ ℓ i ≠ 0), (1 + Polynomial.C (ℓ i) * Polynomial.X)) =
            ∏ i ∈ J, (1 + Polynomial.C (ℓ i) * Polynomial.X) :=
          Finset.prod_filter_mul_prod_filter_not J (fun i => ℓ i ≠ 0)
            (fun i => 1 + Polynomial.C (ℓ i) * Polynomial.X)
        have h1 : (∏ i ∈ J.filter (fun i => ¬ ℓ i ≠ 0),
            (1 + Polynomial.C (ℓ i) * Polynomial.X)) = 1 := by
          refine Finset.prod_eq_one fun i hi => ?_
          have h0 : ℓ i = 0 := not_ne_iff.mp (Finset.mem_filter.mp hi).2
          simp [h0]
        rw [← hJ_split, h1, mul_one]
      rw [hIJ, hI_eq, hJ_eq]
    have hsplit_U :
        (∏ j : Fin m, (1 + Polynomial.C (MvPolynomial.X j : MvPolynomial (Fin m) F) *
          Polynomial.X)) =
          (∏ i ∈ U, (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X)) *
            (∏ i ∈ Finset.univ \ U, (1 + Polynomial.C (MvPolynomial.X i) * Polynomial.X)) := by
      rw [← Finset.prod_union Finset.disjoint_sdiff]
      congr 1
      ext i; simp
    have hexp_prod : ∀ {ι : Type} [DecidableEq ι] (s : Finset ι)
        (g : ι → MvPolynomial (Fin m) F),
        (∏ i ∈ s, (1 + Polynomial.C (g i) * Polynomial.X)) =
          ∑ S ∈ s.powerset, Polynomial.C (∏ i ∈ S, g i) * Polynomial.X ^ S.card := by
      intro ι _ s g
      have hcomm : (∏ i ∈ s, (1 + Polynomial.C (g i) * Polynomial.X)) =
          ∏ i ∈ s, (Polynomial.C (g i) * Polynomial.X + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_mul_distrib, map_prod]
    have hexp_triple :
        ((∑ A ∈ U.powerset, Polynomial.C (∏ i ∈ A, MvPolynomial.X i) * Polynomial.X ^ A.card) *
          (∑ B ∈ (Finset.univ \ U).powerset,
            Polynomial.C (∏ i ∈ B, MvPolynomial.X i) * Polynomial.X ^ B.card) *
          (∑ C ∈ J_nz.powerset, Polynomial.C (∏ i ∈ C, ℓ i) * Polynomial.X ^ C.card)).coeff d =
        ∑ A ∈ U.powerset, ∑ B ∈ (Finset.univ \ U).powerset, ∑ C ∈ J_nz.powerset,
          ((Polynomial.C (∏ i ∈ A, MvPolynomial.X i) * Polynomial.X ^ A.card) *
            (Polynomial.C (∏ i ∈ B, MvPolynomial.X i) * Polynomial.X ^ B.card) *
            (Polynomial.C (∏ i ∈ C, ℓ i) * Polynomial.X ^ C.card)).coeff d := by
      rw [Finset.sum_mul, Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun A _ => ?_
      have h1 : (Polynomial.C (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin m) F)) *
          Polynomial.X ^ A.card *
          ∑ B ∈ (Finset.univ \ U).powerset,
            Polynomial.C (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial (Fin m) F)) *
              Polynomial.X ^ B.card) =
          ∑ B ∈ (Finset.univ \ U).powerset,
            (Polynomial.C (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin m) F)) *
              Polynomial.X ^ A.card) *
              (Polynomial.C (∏ i ∈ B, (MvPolynomial.X i : MvPolynomial (Fin m) F)) *
                Polynomial.X ^ B.card) := by
        rw [Finset.mul_sum]
      rw [h1, Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_congr rfl fun B _ => ?_
      rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
    have hterm_coeff : ∀ (A : Finset (Fin m)) (B : Finset (Fin m)) (C : Finset (Fin n)),
        ((Polynomial.C (∏ i ∈ A, MvPolynomial.X i) * Polynomial.X ^ A.card) *
          (Polynomial.C (∏ i ∈ B, MvPolynomial.X i) * Polynomial.X ^ B.card) *
          (Polynomial.C (∏ i ∈ C, ℓ i) * Polynomial.X ^ C.card)).coeff d =
          if A.card + B.card + C.card = d then
            (∏ i ∈ A, MvPolynomial.X i) * (∏ i ∈ B, MvPolynomial.X i) * (∏ i ∈ C, ℓ i)
          else 0 := by
      intro A B C
      have hre :
          (Polynomial.C (∏ i ∈ A, MvPolynomial.X i) * Polynomial.X ^ A.card) *
            (Polynomial.C (∏ i ∈ B, MvPolynomial.X i) * Polynomial.X ^ B.card) *
            (Polynomial.C (∏ i ∈ C, ℓ i) * Polynomial.X ^ C.card) =
          Polynomial.C ((∏ i ∈ A, MvPolynomial.X i) * (∏ i ∈ B, MvPolynomial.X i) *
            (∏ i ∈ C, ℓ i)) * Polynomial.X ^ (A.card + B.card + C.card) := by
        simp only [map_mul, pow_add]
        ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : A.card + B.card + C.card = d
      · simp [h]
      · have h' : d ≠ A.card + B.card + C.card := Ne.symm h
        simp [h, h']
    rw [hpoly, hsplit_U, hexp_prod U (fun i => MvPolynomial.X i),
      hexp_prod (Finset.univ \ U) (fun i => MvPolynomial.X i), hexp_prod J_nz ℓ, hexp_triple]
    simp_rw [hterm_coeff, map_sum]
    ext α
    rw [MvPolynomial.coeff_sum]
    simp_rw [MvPolynomial.coeff_sum]
    rw [MvPolynomial.coeff_C_mul, esymmOn_coeff]
    by_cases hα : ∀ i ∈ U, α i = 0
    · have hcoeff_term : ∀ A ∈ U.powerset, ∀ B ∈ (Finset.univ \ U).powerset,
          ∀ C ∈ J_nz.powerset,
          (extractU ν U (if A.card + B.card + C.card = d then
            (∏ i ∈ A, MvPolynomial.X i) * (∏ i ∈ B, MvPolynomial.X i) * (∏ i ∈ C, ℓ i)
            else 0)).coeff α =
          if A = U ∧ C = J_nz ∧ B.card = d' ∧ subsetMono B = α then Q.coeff μ else 0 := by
        intro A hA B hB C hC
        have hAU : A ⊆ U := Finset.mem_powerset.mp hA
        have hBU : Disjoint B U := by
          have hBs := Finset.mem_powerset.mp hB
          exact Finset.disjoint_left.mpr fun i hi => (Finset.mem_sdiff.mp (hBs hi)).2
        have hCJ : C ⊆ J_nz := Finset.mem_powerset.mp hC
        by_cases hdeg : A.card + B.card + C.card = d
        · simp only [hdeg, ↓reduceIte]
          rw [extractU_coeff hν_supp, ite_eq_left_iff.mpr fun hc => absurd hα hc]
          have hAB : (∏ i ∈ A, (MvPolynomial.X i : MvPolynomial (Fin m) F)) *
              (∏ i ∈ B, MvPolynomial.X i) =
              MvPolynomial.monomial (subsetMono A + subsetMono B) 1 := by
            rw [prod_X_eq_monomial_subsetMono, prod_X_eq_monomial_subsetMono,
              MvPolynomial.monomial_mul_monomial, mul_one]
          rw [hAB, MvPolynomial.coeff_monomial_mul', one_mul]
          have hC_hom : (∏ i ∈ C, ℓ i).IsHomogeneous C.card := by
            have hp := MvPolynomial.IsHomogeneous.prod C ℓ (fun _ => 1) fun i _ => hℓ_hom i
            simpa using hp
          by_cases hcond : A = U ∧ C = J_nz ∧ B.card = d' ∧ subsetMono B = α
          · rcases hcond with ⟨rfl, rfl, hBcard, rfl⟩
            simp only [true_and]
            by_cases hle : subsetMono U + subsetMono B ≤ ν + subsetMono B
            · rw [ite_eq_left_iff.mpr fun hc => absurd hle hc]
              have hdiff : ν + subsetMono B - (subsetMono U + subsetMono B) = μ := by
                ext i
                simp only [ν, Finsupp.tsub_apply, Finsupp.add_apply]
                omega
              rw [hdiff, ite_eq_left_iff.mpr fun hc => absurd ⟨hBcard, trivial⟩ hc]
            · exfalso
              apply hle
              intro i
              simp [ν, Finsupp.add_apply]
          · simp only [hcond, ↓reduceIte]
            by_cases hle : subsetMono A + subsetMono B ≤ ν + α
            · rw [ite_eq_left_iff.mpr fun hc => absurd hle hc]
              have hwt_gamma :
                  ∀ γ : Fin m →₀ Nat,
                    subsetMono A + subsetMono B + γ = ν + α →
                    (∏ i ∈ C, ℓ i).coeff γ ≠ 0 → False := by
                intro γ hsum hγ_ne
                have hγ_wt : Finsupp.weight (1 : Fin m → Nat) γ = C.card := hC_hom hγ_ne
                have hU_sum : ∑ i ∈ U, (subsetMono A + subsetMono B + γ) i =
                    ∑ i ∈ U, (ν + α) i := by
                  refine Finset.sum_congr rfl fun i _ => congrArg (fun f : Fin m →₀ Nat => f i) hsum
                have hLHS_U : ∑ i ∈ U, (subsetMono A + subsetMono B + γ) i =
                    A.card + ∑ i ∈ U, γ i := by
                  have h1 : (∑ i ∈ U, subsetMono A i) = A.card := by
                    rw [← Finset.sum_subset hAU (fun i _ hi => by simp [subsetMono_apply, hi])]
                    simp [subsetMono_apply]
                  have h2 : (∑ i ∈ U, subsetMono B i) = 0 := by
                    refine Finset.sum_eq_zero fun i hi => ?_
                    have hiB : i ∉ B := Finset.disjoint_right.mp hBU hi
                    simp [subsetMono_apply, hiB]
                  simp only [Finsupp.add_apply, Finset.sum_add_distrib, h1, h2, add_zero]
                have hRHS_U : ∑ i ∈ U, (ν + α) i = J_nz.card + U.card := by
                  have h1 : (∑ i ∈ U, μ i) = J_nz.card := by
                    rw [← hμ_wt]
                    simp [U, Finsupp.weight_apply, Finsupp.sum]
                  have h2 : (∑ i ∈ U, subsetMono U i) = U.card := by simp [subsetMono_apply]
                  have h3 : (∑ i ∈ U, α i) = 0 := Finset.sum_eq_zero hα
                  simp only [ν, Finsupp.add_apply, Finset.sum_add_distrib, h1, h2, h3, add_zero]
                have hγU_le : ∑ i ∈ U, γ i ≤ C.card := by
                  rw [← hγ_wt]
                  have hwt_sum : Finsupp.weight (1 : Fin m → Nat) γ = ∑ i ∈ γ.support, γ i := by
                    simp [Finsupp.weight_apply, Finsupp.sum]
                  have hs1 : ∑ i ∈ U, γ i = ∑ i ∈ U ∩ γ.support, γ i := by
                    refine (Finset.sum_subset Finset.inter_subset_left fun j _ hj => ?_).symm
                    have hnot : j ∉ γ.support := fun hm => hj (Finset.mem_inter.mpr ⟨‹_›, hm⟩)
                    exact Finsupp.notMem_support_iff.mp hnot
                  rw [hwt_sum, hs1]
                  exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
                have hA_le : A.card ≤ U.card := Finset.card_le_card hAU
                have hC_le : C.card ≤ J_nz.card := Finset.card_le_card hCJ
                have hA_eq : A = U := Finset.eq_of_subset_of_card_le hAU (by omega)
                have hC_eq : C = J_nz := Finset.eq_of_subset_of_card_le hCJ (by omega)
                subst hA_eq hC_eq
                have hB_eq : B.card = d' := by omega
                have hγ_U_full : ∑ i ∈ U, γ i = Finsupp.weight (1 : Fin m → Nat) γ := by
                  omega
                have hγ_out : ∀ i ∉ U, γ i = 0 := by
                  intro i hiU
                  by_contra hne
                  have hmem : i ∈ γ.support := Finsupp.mem_support_iff.mpr hne
                  have hs1 : ∑ j ∈ U, γ j = ∑ j ∈ U ∩ γ.support, γ j := by
                    refine (Finset.sum_subset Finset.inter_subset_left fun j hj hjn => ?_).symm
                    have hnot : j ∉ γ.support := fun hm => hjn (Finset.mem_inter.mpr ⟨hj, hm⟩)
                    exact Finsupp.notMem_support_iff.mp hnot
                  have hsplit : (∑ j ∈ γ.support \ (U ∩ γ.support), γ j) +
                      (∑ j ∈ U ∩ γ.support, γ j) = ∑ j ∈ γ.support, γ j :=
                    Finset.sum_sdiff Finset.inter_subset_right
                  have himem_diff : i ∈ γ.support \ (U ∩ γ.support) :=
                    Finset.mem_sdiff.mpr ⟨hmem, fun h => hiU (Finset.mem_inter.mp h).1⟩
                  have hpos : 0 < ∑ j ∈ γ.support \ (U ∩ γ.support), γ j :=
                    lt_of_lt_of_le (Nat.pos_of_ne_zero hne)
                      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) himem_diff)
                  have hwt_eq : Finsupp.weight (1 : Fin m → Nat) γ = ∑ j ∈ γ.support, γ j := by
                    simp [Finsupp.weight_apply, Finsupp.sum]
                  omega
                have hB_eq_α : subsetMono B = α := by
                  ext i
                  by_cases hiU : i ∈ U
                  · have hiB : i ∉ B := Finset.disjoint_right.mp hBU hiU
                    rw [subsetMono_apply, ite_eq_right_iff.mpr (fun hc => absurd hc hiB), hα i hiU]
                  · have hγ0 : γ i = 0 := hγ_out i hiU
                    have hν0 : ν i = 0 := hν_supp i hiU
                    have hU0 : subsetMono U i = 0 := by simp [subsetMono_apply, hiU]
                    have hi := congrArg (fun f : Fin m →₀ Nat => f i) hsum
                    simp only [Finsupp.add_apply, hU0, hγ0, hν0, zero_add, add_zero] at hi
                    exact hi
                exact hcond ⟨rfl, rfl, hB_eq, hB_eq_α⟩
              by_contra hne
              exact hwt_gamma _ (add_tsub_cancel_of_le hle) hne
            · rw [ite_eq_right_iff.mpr fun hc => absurd hc hle]
        · simp only [hdeg, ↓reduceIte, map_zero, AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero,
            Pi.zero_apply]
          split_ifs with hcond
          · rcases hcond with ⟨rfl, rfl, hBcard, _⟩
            exfalso
            apply hdeg
            omega
          · rfl
      have hLHS_sum :
          (∑ A ∈ U.powerset, ∑ B ∈ (Finset.univ \ U).powerset, ∑ C ∈ J_nz.powerset,
            (extractU ν U (if A.card + B.card + C.card = d then
              (∏ i ∈ A, MvPolynomial.X i) * (∏ i ∈ B, MvPolynomial.X i) * (∏ i ∈ C, ℓ i)
              else 0)).coeff α) =
          ∑ B ∈ (Finset.univ \ U).powersetCard d',
            if subsetMono B = α then Q.coeff μ else 0 := by
        have hstepA :
            (∑ A ∈ U.powerset, ∑ B ∈ (Finset.univ \ U).powerset, ∑ C ∈ J_nz.powerset,
              (extractU ν U (if A.card + B.card + C.card = d then
                (∏ i ∈ A, MvPolynomial.X i) * (∏ i ∈ B, MvPolynomial.X i) * (∏ i ∈ C, ℓ i)
                else 0)).coeff α) =
            ∑ A ∈ U.powerset, ∑ B ∈ (Finset.univ \ U).powerset, ∑ C ∈ J_nz.powerset,
              if A = U ∧ C = J_nz ∧ B.card = d' ∧ subsetMono B = α then Q.coeff μ else 0 := by
          refine Finset.sum_congr rfl fun A hA => Finset.sum_congr rfl fun B hB =>
            Finset.sum_congr rfl fun C hC => hcoeff_term A hA B hB C hC
        rw [hstepA, Finset.sum_eq_single U]
        · have hfilt : ((Finset.univ \ U).powerset.filter fun B => B.card = d') =
              (Finset.univ \ U).powersetCard d' := by
            ext B; simp [Finset.mem_powersetCard]
          have hsumB :
              (∑ B ∈ (Finset.univ \ U).powerset, ∑ C ∈ J_nz.powerset,
                if U = U ∧ C = J_nz ∧ B.card = d' ∧ subsetMono B = α then Q.coeff μ else 0) =
              ∑ B ∈ (Finset.univ \ U).powerset,
                if B.card = d' then (if subsetMono B = α then Q.coeff μ else 0) else 0 := by
            refine Finset.sum_congr rfl fun B _ => ?_
            rw [Finset.sum_eq_single J_nz]
            · by_cases hBc : B.card = d' <;> simp [hBc]
            · intro C _ hCne; simp [hCne]
            · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot
          rw [hsumB, ← Finset.sum_filter, hfilt]
        · intro A _ hAne
          refine Finset.sum_eq_zero fun B _ => Finset.sum_eq_zero fun C _ => ?_
          simp [hAne]
        · intro hnot; exact absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) hnot
      rw [hLHS_sum]
      by_cases hex : ∃ S ∈ (Finset.univ \ U).powersetCard d', subsetMono S = α
      · obtain ⟨S, hS, rfl⟩ := hex
        have hex' : ∃ S' ∈ (Finset.univ \ U).powersetCard d', subsetMono S' = subsetMono S :=
          ⟨S, hS, rfl⟩
        simp only [hex', ↓reduceIte, mul_one]
        rw [Finset.sum_eq_single S]
        · simp
        · intro B _ hBS
          have hne : subsetMono B ≠ subsetMono S := fun h => hBS (subsetMono_injective m h)
          simp [hne]
        · intro hnot; exact absurd hS hnot
      · simp only [hex, ↓reduceIte, mul_zero]
        refine Finset.sum_eq_zero fun B hB => ?_
        have hne : subsetMono B ≠ α := fun h => hex ⟨B, hB, h⟩
        simp [hne]
    · have hRHS_zero : ¬ ∃ S ∈ (Finset.univ \ U).powersetCard d', subsetMono S = α := by
        rintro ⟨S, hS, rfl⟩
        apply hα
        intro i hiU
        have hiS : i ∉ S := fun h => (Finset.mem_sdiff.mp ((Finset.mem_powersetCard.mp hS).1 h)).2 hiU
        simp [subsetMono_apply, hiS]
      simp only [hRHS_zero, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun A _ => Finset.sum_eq_zero fun B _ =>
        Finset.sum_eq_zero fun C _ => ?_
      rw [extractU_coeff hν_supp, ite_eq_right_iff.mpr fun hc => absurd hc hα]
  have hstep2 : pdDimEq F k (esymmOn (Finset.univ \ U) d') ≤
      pdDimEq F k (substLinearForm φ₀ (esym F n d)) := by
    have heq_dim : pdDimEq F k (esymmOn (Finset.univ \ U) d') =
        pdDimEq F k (MvPolynomial.C (Q.coeff μ) * esymmOn (Finset.univ \ U) d') := by
      refine le_antisymm ?_ (pdDimEq_C_mul_le F k (Q.coeff μ) _)
      have hmul_inv : esymmOn (Finset.univ \ U) d' =
          MvPolynomial.C ((Q.coeff μ)⁻¹) *
            (MvPolynomial.C (Q.coeff μ) * esymmOn (Finset.univ \ U) d') := by
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hQ_coeff, map_one, one_mul]
      conv_lhs => rw [hmul_inv]
      exact pdDimEq_C_mul_le F k ((Q.coeff μ)⁻¹) _
    rw [heq_dim, ← hextract_eq]
    exact pdDimEq_extractU_le hν_supp _
  have hcard_S : (Finset.univ \ U).card = m - U.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
  have hstep3 : Nat.choose (n - 2 * (n - m)) k ≤ pdDimEq F k (esymmOn (Finset.univ \ U) d') := by
    have h2k_d' : 2 * k ≤ d' := by omega
    have hd'_S : d' ≤ (Finset.univ \ U).card := by omega
    have hcz := esym_pdDimEq_eq_choose_charZero F h2k_d' hd'_S
    have hge := pdDimEq_esymmOn_ge (F := F) (Finset.univ \ U) d' k
    rw [hcz] at hge
    have hle_choose : Nat.choose (n - 2 * (n - m)) k ≤ Nat.choose (Finset.univ \ U).card k :=
      Nat.choose_le_choose k (by omega)
    exact hle_choose.trans hge
  exact hstep3.trans (hstep2.trans hstep1)

/-! ## Section 3: Small-Codimension Non-Vanishing via Hessian Rank -/

/-- Over any infinite field `F`, any nonzero multivariate polynomial has a non-root. -/
private theorem exists_mvPoly_eval_ne_zero {F : Type} [Field F] [Infinite F] :
    ∀ {m : Nat} (P : MvPolynomial (Fin m) F), P ≠ 0 → ∃ y : Fin m → F, MvPolynomial.eval y P ≠ 0
  | 0, P, hP => by
      refine ⟨Fin.elim0, ?_⟩
      have hC : P = MvPolynomial.C (P.coeff 0) := by
        ext μ
        have h0 : μ = 0 := Finsupp.ext fun i => Fin.elim0 i
        subst h0
        simp
      rw [hC, MvPolynomial.eval_C]
      intro hc
      apply hP
      rw [hC, hc, map_zero]
  | m + 1, P, hP => by
      classical
      let Q : Polynomial (MvPolynomial (Fin m) F) := MvPolynomial.finSuccEquiv F m P
      have hQ_ne : Q ≠ 0 := fun h => hP ((MvPolynomial.finSuccEquiv F m).injective (by simp [Q, h]))
      obtain ⟨r, hr_ne⟩ : ∃ r : Nat, Q.coeff r ≠ 0 := by
        by_contra h
        push Not at h
        exact hQ_ne (Polynomial.ext fun r => by simp [h r])
      obtain ⟨y', hy'⟩ := exists_mvPoly_eval_ne_zero (Q.coeff r) hr_ne
      let Q_eval : Polynomial F := Q.map (MvPolynomial.eval y')
      have hQeval_ne : Q_eval ≠ 0 := by
        intro h0
        have hc := congrArg (fun p : Polynomial F => p.coeff r) h0
        simp only [Q_eval, Polynomial.coeff_map, Polynomial.coeff_zero] at hc
        exact hy' hc
      obtain ⟨x₀, hx₀⟩ := Infinite.exists_notMem_finset Q_eval.roots.toFinset
      have hroot : ¬ Q_eval.IsRoot x₀ := by
        intro hr
        exact hx₀ (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hQeval_ne).mpr hr))
      refine ⟨Fin.cons x₀ y', ?_⟩
      rw [MvPolynomial.eval_eq_eval_mv_eval']
      exact hroot

/-- Over any infinite field `F`, a polynomial vanishing at every point is the zero polynomial. -/
private theorem mvPoly_eq_zero_of_forall_eval {F : Type} [Field F] [Infinite F] {m : Nat}
    (P : MvPolynomial (Fin m) F) (h : ∀ y : Fin m → F, MvPolynomial.eval y P = 0) :
    P = 0 := by
  by_contra hne
  obtain ⟨y, hy⟩ := exists_mvPoly_eval_ne_zero P hne
  exact hy (h y)

/- Polarized quadratic `q_v(x)` obtained as the `t^{d - 2}`-coefficient of `esym F n d (x + t v)`. -/
private noncomputable def polarizedESymQuad {F : Type} [CommSemiring F] (n d : Nat) (v : Fin n → F) :
    MvPolynomial (Fin n) F :=
  ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 2),
    MvPolynomial.C (∏ i ∈ T, v i) * esymmOn (Finset.univ \ T) 2

/-- Extracting the `t^{d - 2}`-coefficient of `esym F n d (u + t v)` yields `eval u (polarizedESymQuad n d v)`. -/
private theorem eval_polarizedESymQuad_eq_coeff {F : Type} [CommRing F] {n d : Nat} (hd : 2 ≤ d)
    (u v : Fin n → F) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      ∏ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)).coeff (d - 2) =
      MvPolynomial.eval u (polarizedESymQuad n d v) := by
  classical
  have hexp : ∀ S : Finset (Fin n),
      (∏ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)) =
        ∑ T ∈ S.powerset,
          Polynomial.C ((∏ i ∈ T, v i) * ∏ j ∈ S \ T, u j) * Polynomial.X ^ T.card := by
    intro S
    have hcomm : (∏ i ∈ S, (Polynomial.C (u i) + Polynomial.C (v i) * Polynomial.X)) =
        ∏ i ∈ S, (Polynomial.C (v i) * Polynomial.X + Polynomial.C (u i)) :=
      Finset.prod_congr rfl fun _ _ => add_comm _ _
    rw [hcomm, Finset.prod_add]
    refine Finset.sum_congr rfl fun T _ => ?_
    simp only [Finset.prod_mul_distrib, map_mul, map_prod, Finset.prod_const]
    ring
  simp_rw [hexp, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  have hLHS :
      (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
        ∑ T ∈ S.powerset, (∏ i ∈ T, v i) * (∏ j ∈ S \ T, u j) *
          if d - 2 = T.card then 1 else 0) =
      ∑ p ∈ (((Finset.univ : Finset (Fin n)).powersetCard (d - 2)) ×ˢ
          ((Finset.univ : Finset (Fin n)).powersetCard 2)).filter
          (fun p => Disjoint p.1 p.2),
        (∏ i ∈ p.1, v i) * (∏ j ∈ p.2, u j) := by
    have hsig :
        (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
          ∑ T ∈ S.powerset, (∏ i ∈ T, v i) * (∏ j ∈ S \ T, u j) *
            if d - 2 = T.card then 1 else 0) =
        ∑ p ∈ ((Finset.univ : Finset (Fin n)).powersetCard d).sigma (fun S => S.powerset),
          (∏ i ∈ p.2, v i) * (∏ j ∈ p.1 \ p.2, u j) *
            if d - 2 = p.2.card then 1 else 0 :=
      Finset.sum_sigma' _ _ _
    rw [hsig]
    have hfilt : ∀ p : Σ _ : Finset (Fin n), Finset (Fin n),
        (if d - 2 = p.2.card then (1 : F) else 0) =
        if p.2.card = d - 2 then 1 else 0 := fun p => by
      by_cases h : p.2.card = d - 2 <;> simp [h, eq_comm]
    simp_rw [hfilt, mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun p _ => (p.2, p.1 \ p.2)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨hp', hTcard⟩
      rcases Finset.mem_sigma.mp hp' with ⟨hSc, hTS⟩
      have hScard := (Finset.mem_powersetCard.mp hSc).2
      have hTsub := Finset.mem_powerset.mp hTS
      refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, hTcard⟩, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩⟩,
        Finset.disjoint_left.mpr fun _ hx h => (Finset.mem_sdiff.mp h).2 hx⟩
      rw [Finset.card_sdiff_of_subset hTsub, hScard, hTcard]
      omega
    · intro p₁ hp₁ p₂ hp₂ hEq
      have hTS₁ := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₁).1).2
      have hTS₂ := Finset.mem_powerset.mp (Finset.mem_sigma.mp (Finset.mem_filter.mp hp₂).1).2
      have hT : p₁.2 = p₂.2 := congrArg Prod.fst hEq
      have hR : p₁.1 \ p₁.2 = p₂.1 \ p₂.2 := congrArg Prod.snd hEq
      have hS : p₁.1 = p₂.1 := by
        rw [← Finset.union_sdiff_of_subset hTS₁, ← Finset.union_sdiff_of_subset hTS₂, hR, hT]
      exact Sigma.ext hS (by simpa using hT)
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨hq', hdisj⟩
      rcases Finset.mem_product.mp hq' with ⟨hT, hR⟩
      have hTc := (Finset.mem_powersetCard.mp hT).2
      have hRc := (Finset.mem_powersetCard.mp hR).2
      refine ⟨⟨q.1 ∪ q.2, q.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_sigma.mpr ⟨
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩,
        Finset.mem_powerset.mpr Finset.subset_union_left⟩, hTc⟩, ?_⟩
      · rw [Finset.card_union_of_disjoint hdisj, hTc, hRc]
        omega
      · ext x
        · rfl
        · simp only [Finset.mem_sdiff, Finset.mem_union]
          constructor
          · rintro ⟨hx1 | hx2, hnot⟩
            · exact absurd hx1 hnot
            · exact hx2
          · intro hx2
            exact ⟨Or.inr hx2, Finset.disjoint_right.mp hdisj hx2⟩
    · intro p _; rfl
  rw [hLHS, polarizedESymQuad, map_sum, Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun T hT => ?_
  simp only [map_mul, MvPolynomial.eval_C, esymmOn, map_sum, map_prod, MvPolynomial.eval_X,
    Finset.mul_sum]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext R
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.disjoint_left]
  constructor
  · rintro ⟨⟨hRsub, hRcard⟩, hdisj⟩
    refine ⟨fun x hx => Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, fun hxT => hdisj hxT hx⟩,
      hRcard⟩
  · rintro ⟨hRsub, hRcard⟩
    refine ⟨⟨Finset.subset_univ _, hRcard⟩, fun _ haT haR => ?_⟩
    exact (Finset.mem_sdiff.mp (hRsub haR)).2 haT

/-- Second-order partial derivatives of `polarizedESymQuad n d v` give the Hessian matrix `H`. -/
private theorem pderiv_pderiv_polarizedESymQuad {F : Type} [CommRing F] {n d : Nat}
    (v : Fin n → F) (i j : Fin n) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j (polarizedESymQuad n d v)) =
      if i = j then 0 else
        MvPolynomial.C (MvPolynomial.eval v (esymmOn ((Finset.univ.erase i).erase j) (d - 2))) := by
  classical
  unfold polarizedESymQuad
  rw [map_sum, map_sum]
  have hterm : ∀ T : Finset (Fin n),
      MvPolynomial.pderiv i (MvPolynomial.pderiv j (esymmOn (F := F) (Finset.univ \ T) 2)) =
        if i ≠ j ∧ i ∉ T ∧ j ∉ T then 1 else 0 := by
    intro T
    by_cases hjT : j ∈ T
    · have hj_not : j ∉ Finset.univ \ T := by simp [hjT]
      rw [pderiv_esymmOn_of_notMem hj_not, map_zero]
      simp [hjT]
    · have hj_mem : j ∈ Finset.univ \ T := by simp [hjT]
      rw [pderiv_esymmOn_of_mem hj_mem]
      by_cases hij : i = j
      · subst hij
        rw [pderiv_esymmOn_of_notMem (Finset.notMem_erase i _)]
        simp
      · by_cases hiT : i ∈ T
        · have hi_not : i ∉ (Finset.univ \ T).erase j := by simp [hiT]
          rw [pderiv_esymmOn_of_notMem hi_not]
          simp [hij, hiT]
        · have hi_mem : i ∈ (Finset.univ \ T).erase j := by simp [hij, hiT]
          rw [pderiv_esymmOn_of_mem hi_mem, esymmOn_zero]
          simp [hij, hiT, hjT]
  have hsum_terms :
      (∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 2),
        MvPolynomial.pderiv i (MvPolynomial.pderiv j
          (MvPolynomial.C (∏ a ∈ T, v a) * esymmOn (Finset.univ \ T) 2))) =
      ∑ T ∈ (Finset.univ : Finset (Fin n)).powersetCard (d - 2),
        if i ≠ j ∧ i ∉ T ∧ j ∉ T then MvPolynomial.C (∏ a ∈ T, v a) else 0 := by
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul]
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul, hterm T]
    split_ifs <;> simp
  rw [hsum_terms]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    refine Finset.sum_eq_zero fun T _ => by simp
  · simp only [hij, ↓reduceIte, ← Finset.sum_filter]
    unfold esymmOn
    rw [map_sum, map_sum]
    refine Finset.sum_congr ?_ fun T _ => ?_
    · ext T
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨⟨_, hTcard⟩, _, hiT, hjT⟩
        refine ⟨fun x hx => Finset.mem_erase.mpr ⟨fun hxj => hjT (hxj ▸ hx),
          Finset.mem_erase.mpr ⟨fun hxi => hiT (hxi ▸ hx), Finset.mem_univ x⟩⟩, hTcard⟩
      · rintro ⟨hTsub, hTcard⟩
        refine ⟨⟨Finset.subset_univ _, hTcard⟩, hij, fun hiT => ?_, fun hjT => ?_⟩
        · exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hTsub hiT)).2).1 rfl
        · exact (Finset.mem_erase.mp (hTsub hjT)).1 rfl
    · simp [map_prod]

/-- Clean chain rule for `pderiv k (substLinearForm φ f)`. -/
private theorem pderiv_substLinearForm {F : Type} [CommSemiring F] {n m : Nat}
    (φ : Fin n → LinearForm F m) (k : Fin m) (f : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv k (substLinearForm φ f) =
      ∑ i : Fin n, MvPolynomial.C ((φ i).coeffs k) * substLinearForm φ (MvPolynomial.pderiv i f) := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [substLinearForm]
  | add p q hp hq =>
      simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p i hp =>
      have hX_s : substLinearForm φ (MvPolynomial.X i) = (φ i).toMvPoly := by
        simp [substLinearForm]
      rw [map_mul, hX_s, Derivation.leibniz, linearForm_pderiv_toMvPoly, hp]
      simp only [smul_eq_mul, Finset.mul_sum]
      have h1 :
          (∑ x : Fin n,
            MvPolynomial.C ((φ x).coeffs k) *
              (substLinearForm φ (MvPolynomial.pderiv x p) * (φ i).toMvPoly)) =
          (∑ x : Fin n, MvPolynomial.C ((φ x).coeffs k) * substLinearForm φ (MvPolynomial.pderiv x p)) *
            (φ i).toMvPoly := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => by ring
      have h2 :
          (∑ x : Fin n,
            MvPolynomial.C ((φ x).coeffs k) *
              (substLinearForm φ p * substLinearForm φ (MvPolynomial.pderiv x (MvPolynomial.X i)))) =
          substLinearForm φ p * MvPolynomial.C ((φ i).coeffs k) := by
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro x _ hxi
          rw [MvPolynomial.pderiv_X_of_ne hxi.symm, map_zero, mul_zero, mul_zero]
        · intro hnot; exact absurd (Finset.mem_univ i) hnot
      have hRHS :
          (∑ x : Fin n, MvPolynomial.C ((φ x).coeffs k) *
            substLinearForm φ (MvPolynomial.pderiv x (p * MvPolynomial.X i))) =
          (∑ x : Fin n, MvPolynomial.C ((φ x).coeffs k) *
            (substLinearForm φ (MvPolynomial.pderiv x p) * (φ i).toMvPoly)) +
          (∑ x : Fin n, MvPolynomial.C ((φ x).coeffs k) *
            (substLinearForm φ p * substLinearForm φ (MvPolynomial.pderiv x (MvPolynomial.X i)))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hX_s]
        ring
      rw [hRHS, h1, h2, add_comm]
      refine congrArg (· + substLinearForm φ p * MvPolynomial.C ((φ i).coeffs k)) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => by ring

/-- Subadditivity of `Matrix.rank`. -/
private theorem matrix_rank_add_le {F : Type} [Field F] {n : Nat}
    (A B : Matrix (Fin n) (Fin n) F) : (A + B).rank ≤ A.rank + B.rank := by
  have hsub : LinearMap.range (A + B).mulVecLin ≤
      LinearMap.range A.mulVecLin ⊔ LinearMap.range B.mulVecLin := by
    rintro _ ⟨x, rfl⟩
    change (A + B) *ᵥ x ∈ _
    rw [Matrix.add_mulVec]
    exact Submodule.add_mem _ (Submodule.mem_sup_left ⟨x, rfl⟩) (Submodule.mem_sup_right ⟨x, rfl⟩)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range A.mulVecLin) (LinearMap.range B.mulVecLin)
  have hle := Submodule.finrank_mono hsub
  change (A + B).rank ≤ _ at hle
  change _ + _ = A.rank + B.rank at hsup
  omega

/-- Upper bound on matrix rank from `Aᵀ * H * A = 0` when `A` has an `m × m` identity submatrix. -/
private theorem rank_le_two_mul_codim_of_mul_eq_zero {F : Type} [Field F] {n m : Nat}
    (freeIdx : Fin m ↪ Fin n) (A : Matrix (Fin n) (Fin m) F)
    (hA_free : ∀ j k : Fin m, A (freeIdx j) k = if k = j then 1 else 0)
    (H : Matrix (Fin n) (Fin n) F) (hAHA : Aᵀ * H * A = 0) :
    H.rank ≤ 2 * (n - m) := by
  classical
  let A_lin : (Fin m → F) →ₗ[F] (Fin n → F) := Matrix.mulVecLin A
  let AT_lin : (Fin n → F) →ₗ[F] (Fin m → F) := Matrix.mulVecLin Aᵀ
  let H_lin : (Fin n → F) →ₗ[F] (Fin n → F) := Matrix.mulVecLin H
  have hm_le : m ≤ n := by
    simpa using Fintype.card_le_of_injective freeIdx freeIdx.injective
  have hA_inj : Function.Injective A_lin := by
    intro y₁ y₂ hEq
    funext j
    have hj := congrFun hEq (freeIdx j)
    change (A *ᵥ y₁) (freeIdx j) = (A *ᵥ y₂) (freeIdx j) at hj
    simp only [Matrix.mulVec, dotProduct, hA_free] at hj
    simpa using hj
  have hAT_surj : Function.Surjective AT_lin := by
    intro y
    refine ⟨fun i => if h : ∃ j : Fin m, freeIdx j = i then y h.choose else 0, ?_⟩
    funext k
    change (Aᵀ *ᵥ fun i => if h : ∃ j : Fin m, freeIdx j = i then y h.choose else 0) k = y k
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    rw [Finset.sum_eq_single (freeIdx k)]
    · have hex : ∃ j : Fin m, freeIdx j = freeIdx k := ⟨k, rfl⟩
      have hch : hex.choose = k := freeIdx.injective hex.choose_spec
      simp only [hex, ↓reduceDIte, hch, hA_free k k, ↓reduceIte, one_mul]
    · intro i _ hi
      split_ifs with hex
      · have hne : k ≠ hex.choose := fun h => hi (by rw [← hex.choose_spec, h])
        have hrow : A i k = A (freeIdx hex.choose) k := by rw [hex.choose_spec]
        rw [hrow, hA_free hex.choose k]
        simp only [hne, ↓reduceIte, zero_mul]
      · simp
    · intro hnot; exact absurd (Finset.mem_univ (freeIdx k)) hnot
  have hker_AT : Module.finrank F (LinearMap.ker AT_lin) ≤ n - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker AT_lin
    have hrange : LinearMap.range AT_lin = ⊤ := LinearMap.range_eq_top.mpr hAT_surj
    rw [hrange, finrank_top, Module.finrank_fin_fun, Module.finrank_fin_fun] at hrn
    omega
  have hATH_range : Module.finrank F (LinearMap.range (AT_lin.comp H_lin)) ≤ n - m := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (AT_lin.comp H_lin)
    have hle_ker : LinearMap.range A_lin ≤ LinearMap.ker (AT_lin.comp H_lin) := by
      rintro _ ⟨y, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply]
      change Aᵀ *ᵥ H *ᵥ A *ᵥ y = 0
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hAHA, Matrix.zero_mulVec]
    have hdimA : Module.finrank F (LinearMap.range A_lin) = m := by
      rw [LinearMap.finrank_range_of_inj hA_inj, Module.finrank_fin_fun]
    have hle_dim := Submodule.finrank_mono hle_ker
    rw [hdimA] at hle_dim
    rw [Module.finrank_fin_fun] at hrn
    omega
  have hH_eq : H.rank = Module.finrank F (LinearMap.range H_lin) := rfl
  rw [hH_eq]
  let T : LinearMap.range H_lin →ₗ[F] (Fin m → F) := AT_lin.comp (LinearMap.range H_lin).subtype
  have hTrn := LinearMap.finrank_range_add_finrank_ker T
  have hT_range : Module.finrank F (LinearMap.range T) ≤ n - m := by
    have hsub : LinearMap.range T ≤ LinearMap.range (AT_lin.comp H_lin) := by
      rintro _ ⟨⟨x, hx⟩, rfl⟩
      rcases hx with ⟨z, rfl⟩
      exact ⟨z, rfl⟩
    exact (Submodule.finrank_mono hsub).trans hATH_range
  have hT_ker : Module.finrank F (LinearMap.ker T) ≤ n - m := by
    have hmap : (LinearMap.ker T).map (LinearMap.range H_lin).subtype ≤ LinearMap.ker AT_lin := by
      rintro x ⟨⟨y, _⟩, hy, rfl⟩
      exact hy
    calc Module.finrank F (LinearMap.ker T)
        = Module.finrank F ↥((LinearMap.ker T).map (LinearMap.range H_lin).subtype) :=
          (Submodule.equivMapOfInjective _ Subtype.val_injective _).finrank_eq
      _ ≤ Module.finrank F (LinearMap.ker AT_lin) := Submodule.finrank_mono hmap
      _ ≤ n - m := hker_AT
  omega

/-- Polynomial truncation identity: `(1 + C a * X) * ∑ r ∈ range N, C ((-a)^r) * X^r = 1 - C ((-a)^N) * X^N`. -/
private theorem one_add_mul_geom_sum {F : Type} [CommRing F] (a : F) (N : Nat) :
    (1 + Polynomial.C a * Polynomial.X) *
        (∑ r ∈ Finset.range N, Polynomial.C ((-a) ^ r) * Polynomial.X ^ r) =
      1 - Polynomial.C ((-a) ^ N) * Polynomial.X ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [pow_succ, map_mul, map_neg]
      ring

/-- Off-diagonal generating-function expansion for `esymmOn ((univ.erase i).erase j) (d - 2)`. -/
private theorem esymmOn_erase_two_eq_sum {F : Type} [CommRing F] {n d : Nat} (hd : 2 ≤ d)
    (v : Fin n → F) {i j : Fin n} (hij : i ≠ j) :
    MvPolynomial.eval v (esymmOn ((Finset.univ.erase i).erase j) (d - 2)) =
      ∑ a ∈ Finset.range (d - 1), (-v i) ^ a *
        ∑ b ∈ Finset.range (d - 1 - a), (-v j) ^ b *
          MvPolynomial.eval v (esym F n (d - 2 - a - b)) := by
  classical
  let P_all : Polynomial F := ∏ k : Fin n, (1 + Polynomial.C (v k) * Polynomial.X)
  let P_ij : Polynomial F :=
    ∏ k ∈ (Finset.univ.erase i).erase j, (1 + Polynomial.C (v k) * Polynomial.X)
  have hP_all_coeff : ∀ r : Nat, P_all.coeff r = MvPolynomial.eval v (esym F n r) := by
    intro r
    rw [esym, esymm_eq_prod_one_add_X_coeff]
    have hev : MvPolynomial.eval v
        ((∏ k : Fin n, (1 + Polynomial.C (MvPolynomial.X k : MvPolynomial (Fin n) F) *
          Polynomial.X)).coeff r) = P_all.coeff r := by
      rw [← Polynomial.coeff_map]
      congr 2
      rw [Polynomial.map_prod]
      refine Finset.prod_congr rfl fun k _ => by simp
    exact hev.symm
  have hP_ij_coeff : ∀ r : Nat,
      P_ij.coeff r = MvPolynomial.eval v (esymmOn ((Finset.univ.erase i).erase j) r) := by
    intro r
    have hexp : P_ij = ∑ S ∈ ((Finset.univ.erase i).erase j).powerset,
        Polynomial.C (∏ k ∈ S, v k) * Polynomial.X ^ S.card := by
      have hcomm : P_ij = ∏ k ∈ (Finset.univ.erase i).erase j,
          (Polynomial.C (v k) * Polynomial.X + 1) :=
        Finset.prod_congr rfl fun _ _ => add_comm _ _
      rw [hcomm, Finset.prod_add]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp [Finset.prod_mul_distrib, map_prod]
    rw [hexp, Polynomial.finsetSum_coeff, esymmOn, map_sum]
    have hterm : ∀ S ∈ ((Finset.univ.erase i).erase j).powerset,
        (Polynomial.C (∏ k ∈ S, v k) * Polynomial.X ^ S.card).coeff r =
          if S.card = r then ∏ k ∈ S, v k else 0 := by
      intro S _
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases h : S.card = r
      · subst h; simp
      · have hne : r ≠ S.card := Ne.symm h
        simp [h, hne]
    have hterm_sum :
        (∑ S ∈ ((Finset.univ.erase i).erase j).powerset,
          (Polynomial.C (∏ k ∈ S, v k) * Polynomial.X ^ S.card).coeff r) =
        ∑ S ∈ ((Finset.univ.erase i).erase j).powerset,
          if S.card = r then ∏ k ∈ S, v k else 0 :=
      Finset.sum_congr rfl fun S hS => hterm S hS
    rw [hterm_sum]
    rw [← Finset.sum_filter]
    have hfilt : ((Finset.univ.erase i).erase j).powerset.filter (fun S => S.card = r) =
        ((Finset.univ.erase i).erase j).powersetCard r := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
    refine Finset.sum_congr rfl fun S _ => by simp [map_prod]
  have hprod_split : P_all = (1 + Polynomial.C (v i) * Polynomial.X) *
      (1 + Polynomial.C (v j) * Polynomial.X) * P_ij := by
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h1 := Finset.mul_prod_erase Finset.univ (fun k : Fin n => 1 + Polynomial.C (v k) * Polynomial.X)
      (Finset.mem_univ i)
    have h2 := Finset.mul_prod_erase (Finset.univ.erase i)
      (fun k : Fin n => 1 + Polynomial.C (v k) * Polynomial.X) hj_mem
    change P_all = _
    dsimp only [P_all, P_ij]
    rw [← h1, ← h2]
    ring
  let Gi : Polynomial F := ∑ a ∈ Finset.range (d - 1), Polynomial.C ((-v i) ^ a) * Polynomial.X ^ a
  let Gj : Polynomial F := ∑ b ∈ Finset.range (d - 1), Polynomial.C ((-v j) ^ b) * Polynomial.X ^ b
  have hmul : (P_all * Gi * Gj).coeff (d - 2) = P_ij.coeff (d - 2) := by
    have hre : P_all * Gi * Gj =
        ((1 + Polynomial.C (v i) * Polynomial.X) * Gi) *
          ((1 + Polynomial.C (v j) * Polynomial.X) * Gj) * P_ij := by
      rw [hprod_split]
      ring
    rw [hre, one_add_mul_geom_sum, one_add_mul_geom_sum]
    have hsub1 : (1 - Polynomial.C ((-v i) ^ (d - 1)) * Polynomial.X ^ (d - 1)) *
        (1 - Polynomial.C ((-v j) ^ (d - 1)) * Polynomial.X ^ (d - 1)) * P_ij =
        P_ij - Polynomial.X ^ (d - 1) * (Polynomial.C ((-v i) ^ (d - 1)) * P_ij +
          Polynomial.C ((-v j) ^ (d - 1)) * P_ij -
          Polynomial.C ((-v i) ^ (d - 1) * (-v j) ^ (d - 1)) * Polynomial.X ^ (d - 1) * P_ij) := by
      simp only [map_mul]
      ring
    rw [hsub1, Polynomial.coeff_sub]
    have hX : (Polynomial.X ^ (d - 1) * (Polynomial.C ((-v i) ^ (d - 1)) * P_ij +
        Polynomial.C ((-v j) ^ (d - 1)) * P_ij -
        Polynomial.C ((-v i) ^ (d - 1) * (-v j) ^ (d - 1)) * Polynomial.X ^ (d - 1) * P_ij)).coeff
        (d - 2) = 0 := by
      rw [Polynomial.coeff_X_pow_mul']
      simp [show ¬ (d - 1 ≤ d - 2) by omega]
    rw [hX, sub_zero]
  rw [← hP_ij_coeff (d - 2), ← hmul]
  have hGiGj : P_all * Gi * Gj = P_all * (Gi * Gj) := mul_assoc _ _ _
  rw [hGiGj]
  dsimp only [Gi, Gj]
  rw [Finset.sum_mul, Finset.mul_sum, Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha_lt : a < d - 1 := Finset.mem_range.mp ha
  rw [Finset.mul_sum, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hsplit_b :
      (∑ b ∈ Finset.range (d - 1),
        (P_all * (Polynomial.C ((-v i) ^ a) * Polynomial.X ^ a *
          (Polynomial.C ((-v j) ^ b) * Polynomial.X ^ b))).coeff (d - 2)) =
      ∑ b ∈ Finset.range (d - 1 - a), (-v i) ^ a *
        ((-v j) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b))) := by
    have hsub : Finset.range (d - 1 - a) ⊆ Finset.range (d - 1) :=
      Finset.range_mono (by omega)
    rw [← Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun b hb => ?_
      have hb_lt : b < d - 1 - a := Finset.mem_range.mp hb
      have hre : P_all * (Polynomial.C ((-v i) ^ a) * Polynomial.X ^ a *
          (Polynomial.C ((-v j) ^ b) * Polynomial.X ^ b)) =
          Polynomial.C ((-v i) ^ a * (-v j) ^ b) * (Polynomial.X ^ (a + b) * P_all) := by
        simp only [map_mul, pow_add]
        ring
      rw [hre, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul',
        ite_eq_left_iff.mpr (fun hc => absurd (by omega : a + b ≤ d - 2) hc), hP_all_coeff]
      have hsub_eq : d - 2 - (a + b) = d - 2 - a - b := by omega
      rw [hsub_eq, mul_assoc]
    · intro b hb hnot
      have hb_lt : b < d - 1 := Finset.mem_range.mp hb
      have hge : d - 1 - a ≤ b := by
        by_contra hlt
        exact hnot (Finset.mem_range.mpr (by omega))
      have hre : P_all * (Polynomial.C ((-v i) ^ a) * Polynomial.X ^ a *
          (Polynomial.C ((-v j) ^ b) * Polynomial.X ^ b)) =
          Polynomial.X ^ (a + b) * (Polynomial.C ((-v i) ^ a * (-v j) ^ b) * P_all) := by
        simp only [map_mul, pow_add]
        ring
      rw [hre, Polynomial.coeff_X_pow_mul']
      simp [show ¬ (a + b ≤ d - 2) by omega]
  rw [hsplit_b, Finset.mul_sum]

/-- **Small-Codimension Non-Vanishing of `ESym^d_n` (`sw_esym_homog_vanish_codim_lb`):**
Over every `[Field F] [CharZero F]` and `2 ≤ d ≤ n`, if `freeIdx : Fin m ↪ Fin n` and
`φ : Fin n → LinearForm F m` satisfy `∀ j, φ (freeIdx j) = varLinearForm F j`, and
`substLinearForm (linearFormHomogPart φ) (esym F n d) = 0`, then `n + 3 ≤ 3 * (n - m) + 2 * d`. -/
theorem sw_esym_homog_vanish_codim_lb {F : Type} [Field F] [CharZero F] {n m d : Nat}
    (hd : 2 ≤ d) (hdn : d ≤ n) (freeIdx : Fin m ↪ Fin n) (φ : Fin n → LinearForm F m)
    (hfree : ∀ j : Fin m, φ (freeIdx j) = varLinearForm F j)
    (hzero : substLinearForm (linearFormHomogPart φ) (esym F n d) = 0) :
    n + 3 ≤ 3 * (n - m) + 2 * d := by
  classical
  let φ₀ := linearFormHomogPart φ
  let A : Matrix (Fin n) (Fin m) F := fun i j => (φ i).coeffs j
  have hA_free : ∀ j k : Fin m, A (freeIdx j) k = if k = j then 1 else 0 := by
    intro j k
    change (φ (freeIdx j)).coeffs k = if k = j then 1 else 0
    rw [hfree j]
    rfl
  have hA_eval : ∀ (y : Fin m → F) (i : Fin n),
      MvPolynomial.eval y (φ₀ i).toMvPoly = (A *ᵥ y) i := by
    intro y i
    simp [φ₀, linearFormHomogPart, LinearForm.toMvPoly, A, Matrix.mulVec, dotProduct]
  have heval_esym : ∀ y : Fin m → F, MvPolynomial.eval (A *ᵥ y) (esym F n d) = 0 := by
    intro y
    have h1 := congrArg (MvPolynomial.eval y) hzero
    rw [map_zero] at h1
    have h2 : MvPolynomial.eval y (substLinearForm φ₀ (esym F n d)) =
        MvPolynomial.eval (A *ᵥ y) (esym F n d) := by
      have hcomp : (MvPolynomial.eval y : MvPolynomial (Fin m) F →+* F).comp
          (substLinearForm φ₀) =
          (MvPolynomial.eval (A *ᵥ y) : MvPolynomial (Fin n) F →+* F) := by
        refine MvPolynomial.ringHom_ext (fun c => by simp [substLinearForm]) fun i => ?_
        rw [RingHom.comp_apply]
        have hX : substLinearForm φ₀ (MvPolynomial.X i) = (φ₀ i).toMvPoly := by
          simp [substLinearForm]
        rw [hX, MvPolynomial.eval_X, hA_eval y i]
      exact RingHom.congr_fun hcomp (esym F n d)
    rw [← h2]
    exact h1
  let coordSetoid : Setoid (Fin n) :=
    { r := fun i₁ i₂ => A i₁ = A i₂
      iseqv := ⟨fun _ => rfl, fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  let Q_cls := Quotient coordSetoid
  let rowMap : (Fin m → F) →ₗ[F] (Q_cls → F) :=
    { toFun := fun y q => (A *ᵥ y) (Quotient.out q)
      map_add' := fun y₁ y₂ => by
        funext q
        simp [Matrix.mulVec_add]
      map_smul' := fun c y => by
        funext q
        simp [Matrix.mulVec_smul] }
  have hrow_inj : Function.Injective rowMap := by
    intro y₁ y₂ hEq
    funext j
    have hi : ∀ i : Fin n, (A *ᵥ y₁) i = (A *ᵥ y₂) i := by
      intro i
      let q : Q_cls := Quotient.mk coordSetoid i
      have hrel : A i = A (Quotient.out q) := Quotient.exact (Quotient.out_eq q).symm
      have hq := congrFun hEq q
      change (A *ᵥ y₁) (Quotient.out q) = (A *ᵥ y₂) (Quotient.out q) at hq
      have h1 : (A *ᵥ y₁) i = (A *ᵥ y₁) (Quotient.out q) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by rw [congrFun hrel k]
      have h2 : (A *ᵥ y₂) i = (A *ᵥ y₂) (Quotient.out q) := by
        simp only [Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun k _ => by rw [congrFun hrel k]
      rw [h1, h2, hq]
    have hj := hi (freeIdx j)
    simp only [Matrix.mulVec, dotProduct, hA_free] at hj
    simpa using hj
  have hm_le_c : m ≤ Fintype.card Q_cls := by
    have hle := LinearMap.finrank_le_finrank_of_injective hrow_inj
    simpa only [Module.finrank_fin_fun, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
      using hle
  let sepPoly : MvPolynomial (Fin m) F :=
    ∏ p ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 ≠ A p.2),
      ∑ k : Fin m, MvPolynomial.C (A p.1 k - A p.2 k) * MvPolynomial.X k
  have hsep_ne : sepPoly ≠ 0 := by
    rw [Finset.prod_ne_zero_iff]
    intro p hp
    have hne : A p.1 ≠ A p.2 := (Finset.mem_filter.mp hp).2
    have hex : ∃ k : Fin m, A p.1 k ≠ A p.2 k := by
      by_contra hnot
      apply hne
      funext k
      by_contra hk
      exact hnot ⟨k, hk⟩
    obtain ⟨k, hk⟩ := hex
    intro h0
    have hc := congrArg (fun q : MvPolynomial (Fin m) F => q.coeff (Finsupp.single k 1)) h0
    rw [MvPolynomial.coeff_sum] at hc
    rw [Finset.sum_eq_single k] at hc
    · rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hc
      simp only [↓reduceIte, mul_one] at hc
      exact hk (sub_eq_zero.mp hc)
    · intro j _ hjk
      rw [MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X]
      simp [Finsupp.single_left_inj Nat.one_ne_zero, hjk]
    · intro hnot; exact absurd (Finset.mem_univ k) hnot
  have hInf : Infinite F := Infinite.of_injective (Nat.cast : Nat → F) Nat.cast_injective
  obtain ⟨y₀, hy₀⟩ := @exists_mvPoly_eval_ne_zero F _ hInf m sepPoly hsep_ne
  let v : Fin n → F := A *ᵥ y₀
  have hv_sep : ∀ i₁ i₂ : Fin n, A i₁ ≠ A i₂ → v i₁ ≠ v i₂ := by
    intro i₁ i₂ hne hveq
    apply hy₀
    have hmem : (i₁, i₂) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => A p.1 ≠ A p.2) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    dsimp only [sepPoly]
    rw [map_prod, Finset.prod_eq_zero hmem]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    have hsub : (∑ k : Fin m, (A i₁ k - A i₂ k) * y₀ k) = v i₁ - v i₂ := by
      simp only [v, Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
    rw [hsub, hveq, sub_self]
  let q_v := polarizedESymQuad (F := F) n d v
  have hqv_eval_zero : ∀ y : Fin m → F, MvPolynomial.eval (A *ᵥ y) q_v = 0 := by
    intro y
    let Ft : Polynomial F := ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard d,
      ∏ i ∈ S, (Polynomial.C ((A *ᵥ y) i) + Polynomial.C (v i) * Polynomial.X)
    have hFt_eval : ∀ t : F, Ft.eval t = 0 := by
      intro t
      have hvec : (fun i : Fin n => (A *ᵥ y) i + v i * t) = A *ᵥ (y + t • y₀) := by
        funext i
        simp only [v, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, mul_comm t]
      have hev : Ft.eval t = MvPolynomial.eval (fun i => (A *ᵥ y) i + v i * t) (esym F n d) := by
        dsimp only [Ft]
        rw [Polynomial.eval_finsetSum, esym, ← esymmOn_univ, esymmOn, map_sum]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Polynomial.eval_prod, map_prod]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp
      rw [hev, hvec]
      exact heval_esym (y + t • y₀)
    have hFt_zero : Ft = 0 := by
      by_contra hne
      obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset Ft.roots.toFinset
      apply ht
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hFt_eval t))
    have hc := congrArg (fun p : Polynomial F => p.coeff (d - 2)) hFt_zero
    rw [Polynomial.coeff_zero, eval_polarizedESymQuad_eq_coeff hd (A *ᵥ y) v] at hc
    exact hc
  have hqv_subst_zero : substLinearForm φ₀ q_v = 0 := by
    refine @mvPoly_eq_zero_of_forall_eval F _ hInf m _ fun y => ?_
    have hcomp : (MvPolynomial.eval y : MvPolynomial (Fin m) F →+* F).comp (substLinearForm φ₀) =
        (MvPolynomial.eval (A *ᵥ y) : MvPolynomial (Fin n) F →+* F) := by
      refine MvPolynomial.ringHom_ext (fun c => by simp [substLinearForm]) fun i => ?_
      rw [RingHom.comp_apply]
      have hX : substLinearForm φ₀ (MvPolynomial.X i) = (φ₀ i).toMvPoly := by
        simp [substLinearForm]
      rw [hX, MvPolynomial.eval_X, hA_eval y i]
    change ((MvPolynomial.eval y : MvPolynomial (Fin m) F →+* F).comp (substLinearForm φ₀)) q_v = 0
    rw [hcomp]
    exact hqv_eval_zero y
  let H : Matrix (Fin n) (Fin n) F := fun i j =>
    if i = j then 0 else MvPolynomial.eval v (esymmOn ((Finset.univ.erase i).erase j) (d - 2))
  have hAHA : Aᵀ * H * A = 0 := by
    ext a b
    have hpd : MvPolynomial.pderiv a (MvPolynomial.pderiv b (substLinearForm φ₀ q_v)) = 0 := by
      rw [hqv_subst_zero, map_zero, map_zero]
    rw [pderiv_substLinearForm, map_sum] at hpd
    have hpd2 :
        (∑ j : Fin n, MvPolynomial.pderiv a (MvPolynomial.C ((φ₀ j).coeffs b) *
            substLinearForm φ₀ (MvPolynomial.pderiv j q_v))) =
          MvPolynomial.C ((Aᵀ * H * A) a b) := by
      have hterm : ∀ j : Fin n,
          MvPolynomial.pderiv a (MvPolynomial.C ((φ₀ j).coeffs b) *
            substLinearForm φ₀ (MvPolynomial.pderiv j q_v)) =
          ∑ i : Fin n, MvPolynomial.C ((φ₀ j).coeffs b * (φ₀ i).coeffs a * H i j) := by
        intro j
        rw [Derivation.leibniz, MvPolynomial.pderiv_C, smul_zero, add_zero, smul_eq_mul,
          pderiv_substLinearForm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [pderiv_pderiv_polarizedESymQuad v i j]
        have hC : substLinearForm φ₀
            (if i = j then 0 else MvPolynomial.C (MvPolynomial.eval v
              (esymmOn ((Finset.univ.erase i).erase j) (d - 2)))) =
            MvPolynomial.C (H i j) := by
          by_cases hij : i = j
          · simp [H, hij]
          · simp [H, hij, substLinearForm]
        rw [hC, ← map_mul, ← map_mul, mul_assoc]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      have hA_eq : ∀ (i : Fin n) (k : Fin m), (φ₀ i).coeffs k = A i k := fun _ _ => rfl
      simp_rw [hA_eq, ← map_sum]
      congr 1
      simp only [Matrix.mul_apply, Matrix.transpose_apply]
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hpd2] at hpd
    exact MvPolynomial.C_injective (Fin m) F (by simpa using hpd)
  have hH_rank : H.rank ≤ 2 * (n - m) :=
    rank_le_two_mul_codim_of_mul_eq_zero freeIdx A hA_free H hAHA
  let M : Matrix (Fin n) (Fin n) F := fun i j =>
    ∑ a ∈ Finset.range (d - 1), (-v i) ^ a *
      ∑ b ∈ Finset.range (d - 1 - a), (-v j) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b))
  have hM_rank : M.rank ≤ d - 1 := by
    have hterm_rank : ∀ a : Nat,
        (Matrix.of fun i j : Fin n => (-v i) ^ a *
          ∑ b ∈ Finset.range (d - 1 - a),
            (-v j) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b))).rank ≤ 1 := by
      intro a
      exact Matrix.rank_vecMulVec_le (fun i => (-v i) ^ a)
        (fun j => ∑ b ∈ Finset.range (d - 1 - a),
          (-v j) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b)))
    have hM_sum : M = ∑ a ∈ Finset.range (d - 1),
        Matrix.of (fun i j : Fin n => (-v i) ^ a *
          ∑ b ∈ Finset.range (d - 1 - a),
            (-v j) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b))) := by
      ext i j; simp [M, Matrix.sum_apply]
    rw [hM_sum]
    have haux : ∀ s : Finset Nat, ∀ f : Nat → Matrix (Fin n) (Fin n) F,
        (∀ a ∈ s, (f a).rank ≤ 1) → (∑ a ∈ s, f a).rank ≤ s.card := by
      intro s f hf
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
          have h1 := hf a (Finset.mem_insert_self a s)
          have h2 := ih fun b hb => hf b (Finset.mem_insert_of_mem hb)
          exact (matrix_rank_add_le _ _).trans (by omega)
    simpa using haux (Finset.range (d - 1)) _ fun a _ => hterm_rank a
  let P : Polynomial F :=
    ∑ k ∈ Finset.range (d - 1),
      Polynomial.C (((-1 : F) ^ k) * ((k + 1 : Nat) : F) *
        MvPolynomial.eval v (esym F n (d - 2 - k))) * Polynomial.X ^ k
  have hP_eval : ∀ i : Fin n, M i i = P.eval (v i) := by
    intro i
    dsimp only [M, P]
    rw [Polynomial.eval_finsetSum]
    have hLHS :
        (∑ a ∈ Finset.range (d - 1), (-v i) ^ a *
          ∑ b ∈ Finset.range (d - 1 - a), (-v i) ^ b * MvPolynomial.eval v (esym F n (d - 2 - a - b))) =
        ∑ p ∈ (Finset.range (d - 1)).sigma (fun a => Finset.range (d - 1 - a)),
          (-1 : F) ^ (p.1 + p.2) * MvPolynomial.eval v (esym F n (d - 2 - (p.1 + p.2))) *
            (v i) ^ (p.1 + p.2) := by
      have hsig :
          (∑ p ∈ (Finset.range (d - 1)).sigma (fun a => Finset.range (d - 1 - a)),
            (-1 : F) ^ (p.1 + p.2) * MvPolynomial.eval v (esym F n (d - 2 - (p.1 + p.2))) *
              (v i) ^ (p.1 + p.2)) =
          ∑ a ∈ Finset.range (d - 1), ∑ b ∈ Finset.range (d - 1 - a),
            (-1 : F) ^ (a + b) * MvPolynomial.eval v (esym F n (d - 2 - (a + b))) *
              (v i) ^ (a + b) :=
        (Finset.sum_sigma' (Finset.range (d - 1)) (fun a => Finset.range (d - 1 - a))
          (fun a b => (-1 : F) ^ (a + b) * MvPolynomial.eval v (esym F n (d - 2 - (a + b))) *
            (v i) ^ (a + b))).symm
      rw [hsig]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [show -v i = (-1 : F) * v i by ring, mul_pow, mul_pow, pow_add, pow_add]
      have hsub : d - 2 - a - b = d - 2 - (a + b) := by omega
      rw [hsub]
      ring
    have hRHS :
        (∑ k ∈ Finset.range (d - 1),
          (Polynomial.C ((-1 : F) ^ k * ((k + 1 : Nat) : F) *
            MvPolynomial.eval v (esym F n (d - 2 - k))) * Polynomial.X ^ k).eval (v i)) =
        ∑ q ∈ (Finset.range (d - 1)).sigma (fun k => Finset.range (k + 1)),
          (-1 : F) ^ q.1 * MvPolynomial.eval v (esym F n (d - 2 - q.1)) * (v i) ^ q.1 := by
      have hsig :
          (∑ q ∈ (Finset.range (d - 1)).sigma (fun k => Finset.range (k + 1)),
            (-1 : F) ^ q.1 * MvPolynomial.eval v (esym F n (d - 2 - q.1)) * (v i) ^ q.1) =
          ∑ k ∈ Finset.range (d - 1), ∑ _a ∈ Finset.range (k + 1),
            (-1 : F) ^ k * MvPolynomial.eval v (esym F n (d - 2 - k)) * (v i) ^ k :=
        (Finset.sum_sigma' (Finset.range (d - 1)) (fun k => Finset.range (k + 1))
          (fun k _a => (-1 : F) ^ k * MvPolynomial.eval v (esym F n (d - 2 - k)) *
            (v i) ^ k)).symm
      rw [hsig]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow,
        Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      ring
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => (⟨p.1 + p.2, p.1⟩ : Σ _ : Nat, Nat)) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨a, b⟩
      rcases Finset.mem_sigma.mp hp with ⟨ha, hb⟩
      have ha' : a < d - 1 := Finset.mem_range.mp ha
      have hb' : b < d - 1 - a := Finset.mem_range.mp hb
      refine Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_, Finset.mem_range.mpr ?_⟩
      · dsimp only; omega
      · dsimp only; omega
    · intro p₁ _ p₂ _ hEq
      rcases p₁ with ⟨a₁, b₁⟩
      rcases p₂ with ⟨a₂, b₂⟩
      have h1 : a₁ = a₂ := by simpa using congrArg Sigma.snd hEq
      have hsum : a₁ + b₁ = a₂ + b₂ := congrArg Sigma.fst hEq
      have h2 : b₁ = b₂ := by omega
      subst h1; subst h2; rfl
    · intro q hq
      rcases q with ⟨k, a⟩
      rcases Finset.mem_sigma.mp hq with ⟨hk, ha⟩
      have hk' : k < d - 1 := Finset.mem_range.mp hk
      have ha' : a < k + 1 := Finset.mem_range.mp ha
      refine ⟨⟨a, k - a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr ?_,
        Finset.mem_range.mpr ?_⟩, ?_⟩
      · dsimp only; omega
      · dsimp only; omega
      · have hsum : a + (k - a) = k := by omega
        simp [hsum]
    · intro p _; rfl
  have hP_deg : P.natDegree ≤ d - 2 := by
    refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun k hk => ?_)
    have hk' := Finset.mem_range.mp hk
    refine (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  have hP_ne : P ≠ 0 := by
    intro h0
    have hc := congrArg (fun p : Polynomial F => p.coeff (d - 2)) h0
    rw [Polynomial.coeff_zero] at hc
    dsimp only [P] at hc
    rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single (d - 2)] at hc
    · simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, ↓reduceIte, mul_one,
        Nat.sub_self, esym, MvPolynomial.esymm_zero, map_one] at hc
      have h1 : ((-1 : F) ^ (d - 2)) ≠ 0 := pow_ne_zero _ (by norm_num)
      have h2 : (((d - 2 + 1 : Nat) : F)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      exact mul_ne_zero h1 h2 hc
    · intro k _ hkne
      have hne' : k ≠ d - 2 := hkne
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      simp only [hne'.symm, ↓reduceIte, mul_zero]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hM_sub_H : M - H = Matrix.diagonal (fun i => P.eval (v i)) := by
    ext i j
    rw [Matrix.sub_apply]
    by_cases hij : i = j
    · subst hij
      simp only [H, ↓reduceIte, sub_zero, Matrix.diagonal_apply_eq]
      exact hP_eval i
    · have hM_ij := esymmOn_erase_two_eq_sum hd v hij
      simp only [H, hij, ↓reduceIte, Matrix.diagonal_apply_ne _ hij]
      change M i j - MvPolynomial.eval v (esymmOn ((Finset.univ.erase i).erase j) (d - 2)) = 0
      rw [hM_ij]
      exact sub_self _
  have hdiag_rank : (Matrix.diagonal (fun i => P.eval (v i))).rank ≤ (d - 1) + 2 * (n - m) := by
    have hrange : LinearMap.range (-H).mulVecLin = LinearMap.range H.mulVecLin := by
      ext w
      constructor
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        change H *ᵥ (-x) = (-H) *ᵥ x
        simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
      · rintro ⟨x, rfl⟩
        refine ⟨-x, ?_⟩
        change (-H) *ᵥ (-x) = H *ᵥ x
        simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
    have hneg : (-H).rank = H.rank := by
      rw [Matrix.rank, Matrix.rank, hrange]
    rw [← hM_sub_H, sub_eq_add_neg]
    exact (matrix_rank_add_le M (-H)).trans (by rw [hneg]; exact Nat.add_le_add hM_rank hH_rank)
  have hdiag_eq :
      (Matrix.diagonal (fun i => P.eval (v i))).rank =
        (Finset.univ.filter fun i : Fin n => P.eval (v i) ≠ 0).card := by
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
  have hnonroots :
      Fintype.card Q_cls - (d - 2) ≤
        (Finset.univ.filter fun i : Fin n => P.eval (v i) ≠ 0).card := by
    let S_good : Finset Q_cls := Finset.univ.filter fun q => P.eval (v (Quotient.out q)) ≠ 0
    have hS_inj : Function.Injective (fun q : Q_cls => Quotient.out q) := by
      intro q₁ q₂ hEq
      have h := congrArg (Quotient.mk coordSetoid) hEq
      simpa using h
    have hS_le : S_good.card ≤ (Finset.univ.filter fun i : Fin n => P.eval (v i) ≠ 0).card := by
      rw [← Finset.card_image_of_injective S_good hS_inj]
      refine Finset.card_le_card fun i hi => ?_
      rcases Finset.mem_image.mp hi with ⟨q, hq, rfl⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩
    let S_bad : Finset Q_cls := Finset.univ.filter fun q => P.eval (v (Quotient.out q)) = 0
    have hS_bad_le : S_bad.card ≤ d - 2 := by
      have hv_inj : Set.InjOn (fun q : Q_cls => v (Quotient.out q)) S_bad := by
        intro q₁ _ q₂ _ hveq
        by_contra hqne
        have hAne : A (Quotient.out q₁) ≠ A (Quotient.out q₂) := by
          intro hAeq
          apply hqne
          have h1 : Quotient.mk coordSetoid (Quotient.out q₁) = q₁ := Quotient.out_eq q₁
          have h2 : Quotient.mk coordSetoid (Quotient.out q₂) = q₂ := Quotient.out_eq q₂
          rw [← h1, ← h2]
          exact Quotient.sound hAeq
        exact hv_sep _ _ hAne hveq
      have himg_sub : (S_bad.image fun q : Q_cls => v (Quotient.out q)).val ⊆ P.roots := by
        intro x hx
        rw [Finset.mem_val, Finset.mem_image] at hx
        obtain ⟨q, hq, rfl⟩ := hx
        exact (Polynomial.mem_roots hP_ne).mpr (Finset.mem_filter.mp hq).2
      have hcard_img := Finset.card_image_of_injOn hv_inj
      have hle_roots : (S_bad.image fun q : Q_cls => v (Quotient.out q)).card ≤ P.roots.card :=
        Multiset.card_le_card ((Multiset.le_iff_subset (Finset.nodup _)).mpr himg_sub)
      exact (hcard_img.symm.trans_le hle_roots).trans ((Polynomial.card_roots' P).trans hP_deg)
    have hpart : S_good.card + S_bad.card = Fintype.card Q_cls := by
      have hpart' := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Q_cls))
        (fun q => P.eval (v (Quotient.out q)) = 0)
      rw [Finset.card_univ] at hpart'
      change S_bad.card + S_good.card = Fintype.card Q_cls at hpart'
      omega
    omega
  omega

end PNP.SWPartialDerivativeLinearRankCore

