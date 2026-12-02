/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PartialDerivMatrixRankBounds
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Nat.Choose.Sum

/-!
# Depth-3 Homogeneous & Unrestricted Arithmetic Circuits and Partial-Derivative Dimension

This module develops the characteristic-free core for Noam Nisan and Avi Wigderson's
(*FOCS 1995*, pp. 16–25; *Comput. Complex.* 6(3):217–234, 1997) partial-derivative method for
depth-3 arithmetic circuits (`ΣΠΣ`) over an arbitrary field `[Field F]`:

1. **Depth-3 Arithmetic Circuits (`HomogSigmaPiSigma` & `SigmaPiSigma`, Section 1):**
   - Reuses `PNP.AlgebraicNaturalProofsCore.{LinearForm, Depth3ProdGate, Depth3SPS}` without
     duplication, exposing `SigmaPiSigma F n` as an alias for unrestricted (non-homogeneous)
     `Depth3SPS F n` along with its explicit `sigmaPiSigmaGateCount` and
     `sigmaPiSigmaSparseWireSize`.
   - Defines `HomogLinearForm F n`, `HomogProdGate F n d`, and homogeneous depth-3 circuits
     `HomogSigmaPiSigma F n d` (sums of `s` products of `d` homogeneous linear forms), proves
     `HomogSigmaPiSigma.eval_isHomogeneous`, and establishes faithful translations between
     `HomogSigmaPiSigma F n d` and `SigmaPiSigma F n` circuits satisfying
     `sigmaPiSigmaIsHomogeneous d`.
2. **Iterated Formal Partial Derivatives & Partial-Derivative Spaces (Section 2):**
   - Defines `tuplePDeriv` (iterated formal partial derivatives along `Fin k → Fin n`), proves
     commutativity of `MvPolynomial.pderiv`, defines `subsetPDeriv S f` for `S : Finset (Fin n)`,
     and proves the exact characteristic-free coefficient formula for `subsetPDeriv`.
   - Defines the exact-order partial-derivative subspace `pdSpaceEq F k f` (`∂^{= k}(f)`) and
     bounded-order subspace `pdSpaceLe F k f` (`∂^{≤ k}(f)`), together with their finite
     dimensions `pdDimEq F k f` and `pdDim F k f`.
   - Proves subadditivity (`pdDimEq_add_le`, `pdDim_add_le`, `pdDimEq_list_sum_le`,
     `pdDim_list_sum_le`), scalar monotonicity, homogeneity preservation, and exact direct-sum
     additivity `pdDim F k f = ∑ r ∈ Finset.range (k + 1), pdDimEq F r f` for homogeneous `f`.
3. **Nisan–Wigderson Product-of-Linear-Forms Upper Bound (Section 3):**
   - Proves by induction on `k` via the Leibniz rule that for any product `P = ∏ j : Fin d,
     (L j).toMvPoly` of `d` (affine or homogeneous) linear forms, every `k`-th partial derivative
     lies in the `F`-linear span of the `C(d, k)` products of `d - k` factors of `L` (`0` for
     `k > d`), giving `pdDimEq_prod_linear_le` (`≤ C(d, k)`) and `pdDim_prod_linear_le`
     (`≤ ∑ r ≤ k, C(d, r)`).
   - Deduces `depth3SPS_pdDimEq_le_of_degBound`, `depth3SPS_pdDim_le_of_degBound`,
     `homogSigmaPiSigma_pdDimEq_le` (`pdDimEq F k C.eval ≤ C.size * Nat.choose d k`), and
     `homogSigmaPiSigma_pdDim_le`.
4. **Triangular & Diagonal Linear-Independence Lower-Bound Toolkit (Section 4):**
   - Proves `pdDimEq_ge_of_linearIndependent`, `linearIndependent_of_triangular_coeff`,
     `pdDimEq_ge_of_triangular_coeff`, and `pdDimEq_ge_of_diag_coeff`, enabling clean
     characteristic-free dimension lower bounds for `ESym`, `Det`, and `Perm`.
-/

namespace PNP.Depth3HomogeneousCircuitAndPDCore

open scoped BigOperators
open PNP.AlgebraicNaturalProofsCore
open PNP.PartialDerivMatrixRankBounds

/-! ## Section 1: Depth-3 (`ΣΠΣ`) Homogeneous & Non-Homogeneous Arithmetic Circuits -/

/-- Unrestricted (possibly non-homogeneous) depth-3 `ΣΠΣ` arithmetic circuit in `n` variables
over `F`, reusing `PNP.AlgebraicNaturalProofsCore.Depth3SPS`. -/
abbrev SigmaPiSigma (F : Type) (n : Nat) : Type :=
  Depth3SPS F n

/-- Total gate count of a `SigmaPiSigma F n` circuit: `1` top sum gate, `C.gates.length` product
gates, and `G.factors.length` bottom linear-form gates per product gate. -/
def sigmaPiSigmaGateCount {F : Type} {n : Nat} (C : SigmaPiSigma F n) : Nat :=
  1 + C.gates.length + (C.gates.map fun G => G.factors.length).sum

/-- Number of nonzero entries (constant term plus nonzero linear coefficients) of a `LinearForm`,
measuring its sparse bottom fan-in. -/
def linearFormSparseTerms {F : Type} [Zero F] [DecidableEq F] {n : Nat} (L : LinearForm F n) :
    Nat :=
  (if L.const = 0 then 0 else 1) + (Finset.univ.filter fun i : Fin n => L.coeffs i ≠ 0).card

/-- Sparse wire size of a `SigmaPiSigma F n` circuit, counting top sum wires plus nonzero bottom
wires of every linear form factor. -/
def sigmaPiSigmaSparseWireSize {F : Type} [Zero F] [DecidableEq F] {n : Nat}
    (C : SigmaPiSigma F n) : Nat :=
  C.gates.length +
    (C.gates.map fun G => G.factors.length + (G.factors.map linearFormSparseTerms).sum).sum

/-- Predicate asserting that an affine `LinearForm` has constant term `0` (homogeneous degree 1). -/
def linearFormIsHomogeneous {F : Type} [Zero F] {n : Nat} (L : LinearForm F n) : Prop :=
  L.const = 0

/-- A homogeneous linear form `∑ i : Fin n, a_i * X_i` over `F`. -/
structure HomogLinearForm (F : Type) (n : Nat) where
  -- Linear coefficients of the variables `X_0, ..., X_{n-1}`.
  coeffs : Fin n → F

/-- Embed a `HomogLinearForm` into an affine `LinearForm` with constant term `0`. -/
def HomogLinearForm.toLinearForm {F : Type} [Zero F] {n : Nat} (L : HomogLinearForm F n) :
    LinearForm F n :=
  ⟨0, L.coeffs⟩

/-- Formal polynomial `∑ i : Fin n, C (L.coeffs i) * X i` of a `HomogLinearForm`. -/
noncomputable def HomogLinearForm.toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (L : HomogLinearForm F n) : MvPolynomial (Fin n) F :=
  ∑ i : Fin n, MvPolynomial.C (L.coeffs i) * MvPolynomial.X i

/-- `HomogLinearForm.toLinearForm` preserves `toMvPoly`. -/
@[simp] theorem HomogLinearForm.toLinearForm_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (L : HomogLinearForm F n) :
    L.toLinearForm.toMvPoly = L.toMvPoly := by
  simp [HomogLinearForm.toLinearForm, HomogLinearForm.toMvPoly, LinearForm.toMvPoly]

/-- Every embedded `HomogLinearForm` is homogeneous. -/
theorem HomogLinearForm.toLinearForm_isHomogeneous {F : Type} [Zero F] {n : Nat}
    (L : HomogLinearForm F n) :
    linearFormIsHomogeneous L.toLinearForm := rfl

/-- Every `HomogLinearForm` represents a homogeneous polynomial of degree `1`. -/
theorem HomogLinearForm.isHomogeneous_one {F : Type} [CommSemiring F] {n : Nat}
    (L : HomogLinearForm F n) :
    L.toMvPoly.IsHomogeneous 1 := by
  unfold HomogLinearForm.toMvPoly
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) (L.coeffs i)).mul
    (MvPolynomial.isHomogeneous_X F i)

/-- A homogeneous depth-3 product gate `coeff * ∏ j : Fin d, L_j(x)` of exact degree `d`. -/
structure HomogProdGate (F : Type) (n d : Nat) where
  -- Scalar weight multiplying the product gate.
  coeff : F
  -- The `d` homogeneous linear form factors of the product gate.
  factors : Fin d → HomogLinearForm F n

/-- Embed a `HomogProdGate` as a `Depth3ProdGate`. -/
def HomogProdGate.toDepth3ProdGate {F : Type} [Zero F] {n d : Nat} (G : HomogProdGate F n d) :
    Depth3ProdGate F n :=
  ⟨G.coeff, (List.finRange d).map fun j => (G.factors j).toLinearForm⟩

/-- Formal polynomial computed by a `HomogProdGate`. -/
noncomputable def HomogProdGate.toMvPoly {F : Type} [CommSemiring F] {n d : Nat}
    (G : HomogProdGate F n d) : MvPolynomial (Fin n) F :=
  MvPolynomial.C G.coeff * ∏ j : Fin d, (G.factors j).toMvPoly

/-- `HomogProdGate.toDepth3ProdGate` preserves `toMvPoly`. -/
@[simp] theorem HomogProdGate.toDepth3ProdGate_toMvPoly {F : Type} [CommSemiring F] {n d : Nat}
    (G : HomogProdGate F n d) :
    G.toDepth3ProdGate.toMvPoly = G.toMvPoly := by
  simp only [HomogProdGate.toDepth3ProdGate, Depth3ProdGate.toMvPoly, HomogProdGate.toMvPoly,
    List.map_map]
  congr 1
  have hcomp :
      (LinearForm.toMvPoly ∘ fun j : Fin d => (G.factors j).toLinearForm) =
        fun j : Fin d => (G.factors j).toMvPoly := by
    funext j
    exact (G.factors j).toLinearForm_toMvPoly
  rw [hcomp, ← Fin.prod_univ_def]

/-- Every `HomogProdGate` of degree `d` computes a homogeneous polynomial of degree `d`. -/
theorem HomogProdGate.isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    (G : HomogProdGate F n d) :
    G.toMvPoly.IsHomogeneous d := by
  unfold HomogProdGate.toMvPoly
  have hprod : (∏ j : Fin d, (G.factors j).toMvPoly).IsHomogeneous d := by
    have h := MvPolynomial.IsHomogeneous.prod Finset.univ (fun j : Fin d => (G.factors j).toMvPoly)
      (fun _ => 1) fun j _ => (G.factors j).isHomogeneous_one
    simpa using h
  simpa using (MvPolynomial.isHomogeneous_C (Fin n) G.coeff).mul hprod

/-- A **Homogeneous Depth-3 `ΣΠΣ` Arithmetic Circuit** (`HomogSigmaPiSigma F n d`): sum of `s`
products of `d` homogeneous linear forms `∑_{i=1}^s c_i ∏_{j=1}^d L_{i,j}(x)`. -/
structure HomogSigmaPiSigma (F : Type) (n d : Nat) where
  -- List of homogeneous degree-`d` product gates summed at the top `Σ` gate.
  gates : List (HomogProdGate F n d)

/-- Top fan-in (number of product gates) of a `HomogSigmaPiSigma` circuit. -/
def HomogSigmaPiSigma.size {F : Type} {n d : Nat} (C : HomogSigmaPiSigma F n d) : Nat :=
  C.gates.length

/-- Formal polynomial computed by a `HomogSigmaPiSigma` circuit. -/
noncomputable def HomogSigmaPiSigma.eval {F : Type} [CommSemiring F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) : MvPolynomial (Fin n) F :=
  (C.gates.map HomogProdGate.toMvPoly).sum

/-- Embed a `HomogSigmaPiSigma F n d` circuit into an unrestricted `SigmaPiSigma F n` circuit. -/
def HomogSigmaPiSigma.toSigmaPiSigma {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) : SigmaPiSigma F n :=
  ⟨C.gates.map HomogProdGate.toDepth3ProdGate⟩

/-- Embedding `HomogSigmaPiSigma` into `SigmaPiSigma` preserves top fan-in (`size`). -/
@[simp] theorem HomogSigmaPiSigma.toSigmaPiSigma_size {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    C.toSigmaPiSigma.size = C.size := by
  simp [HomogSigmaPiSigma.toSigmaPiSigma, HomogSigmaPiSigma.size, Depth3SPS.size]

/-- Embedding `HomogSigmaPiSigma` into `SigmaPiSigma` preserves the computed polynomial. -/
@[simp] theorem HomogSigmaPiSigma.toSigmaPiSigma_toMvPoly {F : Type} [CommSemiring F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    C.toSigmaPiSigma.toMvPoly = C.eval := by
  simp only [HomogSigmaPiSigma.toSigmaPiSigma, Depth3SPS.toMvPoly, HomogSigmaPiSigma.eval,
    List.map_map]
  congr 1
  exact List.map_congr_left fun G _ => G.toDepth3ProdGate_toMvPoly

/-- Every `HomogSigmaPiSigma F n d` circuit satisfies `HasProdDegreeBound d`. -/
theorem HomogSigmaPiSigma.toSigmaPiSigma_hasProdDegreeBound {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    C.toSigmaPiSigma.HasProdDegreeBound d := by
  intro G hG
  simp only [HomogSigmaPiSigma.toSigmaPiSigma, List.mem_map] at hG
  obtain ⟨H, _, rfl⟩ := hG
  simp [HomogProdGate.toDepth3ProdGate]

/-- Every `HomogSigmaPiSigma F n d` circuit computes a homogeneous polynomial of degree `d`. -/
theorem HomogSigmaPiSigma.eval_isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    C.eval.IsHomogeneous d := by
  unfold HomogSigmaPiSigma.eval
  induction C.gates with
  | nil =>
      simp only [List.map_nil, List.sum_nil]
      exact MvPolynomial.isHomogeneous_zero (Fin n) F d
  | cons G gs ih =>
      simp only [List.map_cons, List.sum_cons]
      exact G.isHomogeneous.add ih

/-- Predicate characterizing when a general `SigmaPiSigma F n` (`Depth3SPS F n`) circuit is
syntactically homogeneous of degree `d`. -/
def sigmaPiSigmaIsHomogeneous {F : Type} [Zero F] {n : Nat}
    (C : SigmaPiSigma F n) (d : Nat) : Prop :=
  ∀ G ∈ C.gates, G.factors.length = d ∧ ∀ L ∈ G.factors, linearFormIsHomogeneous L

/-- Every embedded `HomogSigmaPiSigma F n d` satisfies `sigmaPiSigmaIsHomogeneous d`. -/
theorem HomogSigmaPiSigma.toSigmaPiSigma_isHomogeneous {F : Type} [Zero F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) :
    sigmaPiSigmaIsHomogeneous C.toSigmaPiSigma d := by
  intro G hG
  simp only [HomogSigmaPiSigma.toSigmaPiSigma, List.mem_map] at hG
  obtain ⟨H, _, rfl⟩ := hG
  refine ⟨by simp [HomogProdGate.toDepth3ProdGate], fun L hL => ?_⟩
  simp only [HomogProdGate.toDepth3ProdGate, List.mem_map] at hL
  obtain ⟨j, _, rfl⟩ := hL
  rfl

/-- Lift any `Depth3ProdGate` of `d` homogeneous linear forms into a `HomogProdGate F n d`. -/
def depth3ProdGateToHomog {F : Type} [Zero F] {n d : Nat} (G : Depth3ProdGate F n)
    (hlen : G.factors.length = d) : HomogProdGate F n d where
  coeff := G.coeff
  factors := fun j => ⟨(G.factors.get (j.cast hlen.symm)).coeffs⟩

/-- `depth3ProdGateToHomog` preserves `toMvPoly` whenever every factor is homogeneous. -/
theorem depth3ProdGateToHomog_toMvPoly {F : Type} [CommSemiring F] {n d : Nat}
    (G : Depth3ProdGate F n) (hlen : G.factors.length = d)
    (hhom : ∀ L ∈ G.factors, linearFormIsHomogeneous L) :
    (depth3ProdGateToHomog G hlen).toMvPoly = G.toMvPoly := by
  simp only [depth3ProdGateToHomog, HomogProdGate.toMvPoly, Depth3ProdGate.toMvPoly]
  congr 1
  rw [Fin.prod_univ_def]
  have hmap :
      ((List.finRange d).map fun j : Fin d =>
          (HomogLinearForm.mk (G.factors.get (j.cast hlen.symm)).coeffs).toMvPoly) =
        G.factors.map LinearForm.toMvPoly := by
    refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ => ?_
    have hi : i < G.factors.length := by simpa using hi₂
    simp only [List.getElem_map, List.getElem_finRange, Fin.cast_mk, List.get_eq_getElem]
    have hL : linearFormIsHomogeneous G.factors[i] := hhom _ (List.getElem_mem hi)
    simp only [HomogLinearForm.toMvPoly, LinearForm.toMvPoly, linearFormIsHomogeneous] at hL ⊢
    rw [hL, map_zero, zero_add]
  rw [hmap]

/-- Lift any syntactically homogeneous `SigmaPiSigma F n` circuit to a `HomogSigmaPiSigma F n d`
preserving top fan-in and formal polynomial identically. -/
theorem exists_homogSigmaPiSigma_of_isHomogeneous {F : Type} [CommSemiring F] {n d : Nat}
    (C : SigmaPiSigma F n) (hC : sigmaPiSigmaIsHomogeneous C d) :
    ∃ H : HomogSigmaPiSigma F n d, H.size = C.size ∧ H.eval = C.toMvPoly := by
  have haux : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, G.factors.length = d ∧ ∀ L ∈ G.factors, linearFormIsHomogeneous L) →
      ∃ hs : List (HomogProdGate F n d),
        hs.length = gs.length ∧
        (hs.map HomogProdGate.toMvPoly).sum = (gs.map Depth3ProdGate.toMvPoly).sum := by
    intro gs
    induction gs with
    | nil => intro _; exact ⟨[], rfl, rfl⟩
    | cons G tl ih =>
        intro h
        have hG := h G (by simp)
        obtain ⟨hs, hlen, hsum⟩ := ih fun G' hG' => h G' (by simp [hG'])
        refine ⟨depth3ProdGateToHomog G hG.1 :: hs, by simp [hlen], ?_⟩
        simp only [List.map_cons, List.sum_cons, hsum, depth3ProdGateToHomog_toMvPoly G hG.1 hG.2]
  obtain ⟨hs, hlen, hsum⟩ := haux C.gates hC
  exact ⟨⟨hs⟩, hlen, hsum⟩

/-! ## Section 2: Iterated Partial Derivatives & Partial-Derivative Linear Spaces -/

/-- Formal partial derivatives commute with scalar multiplication `c • f`. -/
theorem pderiv_smul {n : Nat} {F : Type} [CommSemiring F] (i : Fin n) (c : F)
    (f : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv i (c • f) = c • MvPolynomial.pderiv i f := by
  rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.smul_eq_C_mul, Derivation.leibniz,
    MvPolynomial.pderiv_C]
  simp [smul_eq_mul]

/-- Formal partial derivatives in distinct or equal variables commute over every commutative
semiring. -/
theorem pderiv_comm {n : Nat} {F : Type} [CommSemiring F] (i j : Fin n)
    (f : MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv i (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.pderiv i f) := by
  ext μ
  simp only [MvPolynomial.coeff_pderiv]
  have hadd : μ + Finsupp.single i (1 : Nat) + Finsupp.single j (1 : Nat) =
      μ + Finsupp.single j (1 : Nat) + Finsupp.single i (1 : Nat) := by
    abel
  rw [hadd]
  by_cases hij : i = j
  · subst hij; ring
  · have h1 : (μ + Finsupp.single i (1 : Nat)) j = μ j := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne (Ne.symm hij)]
    have h2 : (μ + Finsupp.single j (1 : Nat)) i = μ i := by
      simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hij]
    rw [h1, h2]
    ring

/-- Iterated formal partial derivative `tuplePDeriv w f` along a `k`-tuple of variable indices
`w : Fin k → Fin n`. -/
noncomputable def tuplePDeriv {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (Fin k → Fin n) → MvPolynomial (Fin n) F → MvPolynomial (Fin n) F
  | 0, _, f => f
  | _ + 1, w, f => MvPolynomial.pderiv (w 0) (tuplePDeriv (fun j => w j.succ) f)

/-- `tuplePDeriv` of order `0` is the identity. -/
@[simp] theorem tuplePDeriv_zero {n : Nat} {F : Type} [CommSemiring F]
    (w : Fin 0 → Fin n) (f : MvPolynomial (Fin n) F) :
    tuplePDeriv w f = f := rfl

/-- Recursive unfolding of `tuplePDeriv` at order `k + 1`. -/
@[simp] theorem tuplePDeriv_succ {n k : Nat} {F : Type} [CommSemiring F]
    (w : Fin (k + 1) → Fin n) (f : MvPolynomial (Fin n) F) :
    tuplePDeriv w f = MvPolynomial.pderiv (w 0) (tuplePDeriv (fun j => w j.succ) f) := rfl

/-- `tuplePDeriv w` vanishes on the zero polynomial. -/
@[simp] theorem tuplePDeriv_zero_poly {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → tuplePDeriv w (0 : MvPolynomial (Fin n) F) = 0
  | 0, _ => rfl
  | _ + 1, w => by simp [tuplePDeriv_succ, tuplePDeriv_zero_poly]

/-- `tuplePDeriv w` is additive. -/
theorem tuplePDeriv_add {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → (f g : MvPolynomial (Fin n) F) →
      tuplePDeriv w (f + g) = tuplePDeriv w f + tuplePDeriv w g
  | 0, _, _, _ => rfl
  | _ + 1, w, f, g => by
      simp only [tuplePDeriv_succ, tuplePDeriv_add, map_add]

/-- `tuplePDeriv w` commutes with scalar multiplication. -/
theorem tuplePDeriv_smul {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → (c : F) → (f : MvPolynomial (Fin n) F) →
      tuplePDeriv w (c • f) = c • tuplePDeriv w f
  | 0, _, _, _ => rfl
  | _ + 1, w, c, f => by
      simp only [tuplePDeriv_succ, tuplePDeriv_smul, pderiv_smul]

/-- `tuplePDeriv w` commutes with multiplication by a constant polynomial `MvPolynomial.C c`. -/
theorem tuplePDeriv_C_mul {n k : Nat} {F : Type} [CommSemiring F]
    (w : Fin k → Fin n) (c : F) (f : MvPolynomial (Fin n) F) :
    tuplePDeriv w (MvPolynomial.C c * f) = MvPolynomial.C c * tuplePDeriv w f := by
  rw [← MvPolynomial.smul_eq_C_mul, ← MvPolynomial.smul_eq_C_mul]
  exact tuplePDeriv_smul w c f

/-- Total degree of `μ + Finsupp.single i 1` is `Finsupp.weight 1 μ + 1`. -/
private theorem weight_one_add_single {n : Nat} (μ : Fin n →₀ Nat) (i : Fin n) :
    Finsupp.weight (1 : Fin n → Nat) (μ + Finsupp.single i (1 : Nat)) =
      Finsupp.weight (1 : Fin n → Nat) μ + 1 := by
  rw [map_add, Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum_single_index (by simp)]
  simp

/-- Formal partial derivative of a homogeneous degree-`d` polynomial: `pderiv i f` is homogeneous
of degree `d - 1` when `1 ≤ d`, and equals `0` when `d = 0`. -/
theorem pderiv_isHomogeneous {n d : Nat} {F : Type} [CommSemiring F] (i : Fin n)
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) :
    (MvPolynomial.pderiv i f).IsHomogeneous (d - 1) := by
  intro μ hμ
  rw [MvPolynomial.coeff_pderiv] at hμ
  have hne : f.coeff (μ + Finsupp.single i (1 : Nat)) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hμ
    exact hμ rfl
  have hdeg := hf hne
  rw [weight_one_add_single] at hdeg
  omega

/-- A constant (degree-`0` homogeneous) polynomial has zero partial derivatives. -/
theorem pderiv_eq_zero_of_isHomogeneous_zero {n : Nat} {F : Type} [CommSemiring F] (i : Fin n)
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous 0) :
    MvPolynomial.pderiv i f = 0 := by
  ext μ
  rw [MvPolynomial.coeff_pderiv]
  have hz : f.coeff (μ + Finsupp.single i (1 : Nat)) = 0 := by
    by_contra hne
    have hdeg := hf hne
    rw [weight_one_add_single] at hdeg
    omega
  simp [hz]

/-- Every `k`-th partial derivative of a homogeneous degree-`d` polynomial is homogeneous of
degree `d - k`. -/
theorem tuplePDeriv_isHomogeneous {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → {d : Nat} → {f : MvPolynomial (Fin n) F} →
      f.IsHomogeneous d → (tuplePDeriv w f).IsHomogeneous (d - k)
  | 0, _, _, _, hf => by simpa using hf
  | k + 1, w, d, f, hf => by
      rw [tuplePDeriv_succ, show d - (k + 1) = (d - k) - 1 by omega]
      exact pderiv_isHomogeneous (w 0) (tuplePDeriv_isHomogeneous (fun j => w j.succ) hf)

/-- Every `k`-th partial derivative of a homogeneous degree-`d` polynomial with `d < k` is `0`. -/
theorem tuplePDeriv_eq_zero_of_lt {n : Nat} {F : Type} [CommSemiring F] :
    {k : Nat} → (w : Fin k → Fin n) → {d : Nat} → {f : MvPolynomial (Fin n) F} →
      f.IsHomogeneous d → d < k → tuplePDeriv w f = 0
  | 0, _, _, _, _, hlt => by omega
  | k + 1, w, d, f, hf, hlt => by
      rw [tuplePDeriv_succ]
      by_cases hk : d < k
      · rw [tuplePDeriv_eq_zero_of_lt (fun j => w j.succ) hf hk, map_zero]
      · have hdk : d - k = 0 := by omega
        have hhom := tuplePDeriv_isHomogeneous (fun j => w j.succ) hf
        rw [hdk] at hhom
        exact pderiv_eq_zero_of_isHomogeneous_zero (w 0) hhom

/-- Iterated formal partial derivative along a list of variables. -/
noncomputable def listPDeriv {n : Nat} {F : Type} [CommSemiring F]
    (l : List (Fin n)) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  l.foldr (fun i q => MvPolynomial.pderiv i q) f

/-- `listPDeriv` equals `tuplePDeriv` applied to `List.get`. -/
theorem listPDeriv_eq_tuplePDeriv {n : Nat} {F : Type} [CommSemiring F] :
    ∀ (l : List (Fin n)) (f : MvPolynomial (Fin n) F),
      listPDeriv l f = tuplePDeriv (fun j : Fin l.length => l.get j) f
  | [], _ => rfl
  | a :: tl, f => by
      simp only [listPDeriv, List.foldr_cons, tuplePDeriv_succ]
      change MvPolynomial.pderiv a (listPDeriv tl f) =
        MvPolynomial.pderiv a (tuplePDeriv (fun j : Fin tl.length => tl.get j) f)
      rw [listPDeriv_eq_tuplePDeriv tl f]

/-- `listPDeriv` is invariant under list permutations (since `pderiv` operators commute). -/
theorem listPDeriv_perm {n : Nat} {F : Type} [CommSemiring F]
    {l₁ l₂ : List (Fin n)} (h : l₁.Perm l₂) (f : MvPolynomial (Fin n) F) :
    listPDeriv l₁ f = listPDeriv l₂ f := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
      simp only [listPDeriv, List.foldr_cons]
      exact congrArg (MvPolynomial.pderiv a) ih
  | swap a b tl =>
      simp only [listPDeriv, List.foldr_cons]
      exact pderiv_comm b a _
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Formal partial derivative with respect to a finite subset of distinct variables `S`:
differentiates once by each `i ∈ S` (order-independent by `pderiv_comm`). -/
noncomputable def subsetPDeriv {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) : MvPolynomial (Fin n) F :=
  listPDeriv (S.sort (· ≤ ·)) f

/-- `subsetPDeriv ∅ f = f`. -/
@[simp] theorem subsetPDeriv_empty {n : Nat} {F : Type} [CommSemiring F]
    (f : MvPolynomial (Fin n) F) :
    subsetPDeriv (∅ : Finset (Fin n)) f = f := by
  simp [subsetPDeriv, listPDeriv]

/-- Inserting a fresh variable `i ∉ S` applies `MvPolynomial.pderiv i` to `subsetPDeriv S f`. -/
theorem subsetPDeriv_insert {n : Nat} {F : Type} [CommSemiring F]
    {S : Finset (Fin n)} {i : Fin n} (hi : i ∉ S) (f : MvPolynomial (Fin n) F) :
    subsetPDeriv (insert i S) f = MvPolynomial.pderiv i (subsetPDeriv S f) := by
  have hperm : ((insert i S).sort (· ≤ ·)).Perm (i :: S.sort (· ≤ ·)) := by
    refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) ?_).mpr fun x => ?_
    · rw [List.nodup_cons]
      exact ⟨by simpa [Finset.mem_sort] using hi, Finset.sort_nodup _ _⟩
    · simp [Finset.mem_sort]
  rw [subsetPDeriv, listPDeriv_perm hperm f]
  rfl

/-- `subsetPDeriv S` is additive. -/
theorem subsetPDeriv_add {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (f g : MvPolynomial (Fin n) F) :
    subsetPDeriv S (f + g) = subsetPDeriv S f + subsetPDeriv S g := by
  rw [subsetPDeriv, listPDeriv_eq_tuplePDeriv, tuplePDeriv_add, ← listPDeriv_eq_tuplePDeriv,
    ← listPDeriv_eq_tuplePDeriv]
  rfl

/-- `subsetPDeriv S` commutes with scalar multiplication. -/
theorem subsetPDeriv_smul {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (c : F) (f : MvPolynomial (Fin n) F) :
    subsetPDeriv S (c • f) = c • subsetPDeriv S f := by
  rw [subsetPDeriv, listPDeriv_eq_tuplePDeriv, tuplePDeriv_smul, ← listPDeriv_eq_tuplePDeriv]
  rfl

/-- `subsetPDeriv S` distributes over `Finset.sum`. -/
theorem subsetPDeriv_sum {n : Nat} {ι : Type*} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (t : Finset ι) (g : ι → MvPolynomial (Fin n) F) :
    subsetPDeriv S (∑ a ∈ t, g a) = ∑ a ∈ t, subsetPDeriv S (g a) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      simp [subsetPDeriv, listPDeriv_eq_tuplePDeriv]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, subsetPDeriv_add, ih]

/-- Exact characteristic-free coefficient formula for `subsetPDeriv S f`:
`(subsetPDeriv S f).coeff μ = f.coeff (μ + subsetMono S) * ∏ i ∈ S, ((μ i + 1 : Nat) : F)`. -/
theorem subsetPDeriv_coeff {n : Nat} {F : Type} [CommSemiring F]
    (S : Finset (Fin n)) (f : MvPolynomial (Fin n) F) (μ : Fin n →₀ Nat) :
    (subsetPDeriv S f).coeff μ =
      f.coeff (μ + subsetMono S) * ∏ i ∈ S, ((μ i + 1 : Nat) : F) := by
  classical
  induction S using Finset.induction_on generalizing μ with
  | empty =>
      simp [subsetPDeriv_empty]
  | insert a T ha ih =>
      rw [subsetPDeriv_insert ha, MvPolynomial.coeff_pderiv, ih]
      have hmono : subsetMono (insert a T) = subsetMono T + Finsupp.single a (1 : Nat) := by
        ext x
        simp only [subsetMono_apply, Finsupp.add_apply, Finsupp.single_apply, Finset.mem_insert]
        by_cases hxa : x = a
        · subst hxa; simp [ha]
        · have hax : a ≠ x := Ne.symm hxa
          simp [hxa, hax]
      have hadd : μ + Finsupp.single a (1 : Nat) + subsetMono T = μ + subsetMono (insert a T) := by
        rw [hmono]; abel
      have hprod : (∏ i ∈ T, (((μ + Finsupp.single a (1 : Nat)) i + 1 : Nat) : F)) =
          ∏ i ∈ T, ((μ i + 1 : Nat) : F) := by
        refine Finset.prod_congr rfl fun i hi => ?_
        have hne : i ≠ a := fun h => ha (h ▸ hi)
        simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne]
      rw [hadd, hprod, Finset.prod_insert ha, Nat.cast_add, Nat.cast_one]
      ring

/-- Multilinear specialization: for disjoint variable subsets `S, T`, the `X_T`-coefficient of
`subsetPDeriv S f` equals `f.coeff (subsetMono (S ∪ T))` over every commutative semiring `F`. -/
theorem subsetPDeriv_coeff_subsetMono {n : Nat} {F : Type} [CommSemiring F]
    {S T : Finset (Fin n)} (hdisj : Disjoint S T) (f : MvPolynomial (Fin n) F) :
    (subsetPDeriv S f).coeff (subsetMono T) = f.coeff (subsetMono (S ∪ T)) := by
  rw [subsetPDeriv_coeff, subsetMono_union hdisj, add_comm (subsetMono T) (subsetMono S)]
  have hprod : (∏ i ∈ S, ((subsetMono T i + 1 : Nat) : F)) = 1 := by
    refine Finset.prod_eq_one fun i hi => ?_
    have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hi
    simp [subsetMono_apply, hiT]
  rw [hprod, mul_one]

/-- The **exact `k`-th order partial-derivative subspace** `∂^{= k}(f)` of `f`, spanned over `F`
by all `k`-th iterated partial derivatives `tuplePDeriv w f`. -/
noncomputable def pdSpaceEq (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) : Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F (Set.range fun w : Fin k → Fin n => tuplePDeriv w f)

/-- The **bounded-order partial-derivative subspace** `∂^{≤ k}(f)` of `f`, spanned over `F`
by all partial derivatives of order at most `k`. -/
noncomputable def pdSpaceLe (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) : Submodule F (MvPolynomial (Fin n) F) :=
  ⨆ r ∈ Finset.range (k + 1), pdSpaceEq F r f

/-- Dimension of the exact `k`-th order partial-derivative space `∂^{= k}(f)`. -/
noncomputable def pdDimEq (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) : Nat :=
  Module.finrank F (pdSpaceEq F k f)

/-- Dimension of the bounded-order partial-derivative space `∂^{≤ k}(f)`. -/
noncomputable def pdDim (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) : Nat :=
  Module.finrank F (pdSpaceLe F k f)

/-- `pdSpaceEq F k f` is finite-dimensional over `F`. -/
theorem pdSpaceEq_finite (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    Module.Finite F (pdSpaceEq F k f) :=
  Module.Finite.span_of_finite F (Set.finite_range _)

/-- Any finite supremum of `pdSpaceEq F r f` is finite-dimensional over `F`. -/
private theorem pdSpace_iSup_finite (F : Type) [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) (s : Finset Nat) :
    Module.Finite F (↥(⨆ r ∈ s, pdSpaceEq F r f)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      have hbot : (⨆ r ∈ (∅ : Finset Nat), pdSpaceEq F r f) = ⊥ := by simp
      rw [hbot]
      infer_instance
  | insert a s ha ih =>
      have hsup : (⨆ r ∈ insert a s, pdSpaceEq F r f) =
          pdSpaceEq F a f ⊔ ⨆ r ∈ s, pdSpaceEq F r f := by
        simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
      rw [hsup]
      have : Module.Finite F (pdSpaceEq F a f) := pdSpaceEq_finite F a f
      have : Module.Finite F (↥(⨆ r ∈ s, pdSpaceEq F r f)) := ih
      infer_instance

/-- `pdSpaceLe F k f` is finite-dimensional over `F`. -/
theorem pdSpaceLe_finite (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    Module.Finite F (pdSpaceLe F k f) :=
  pdSpace_iSup_finite F f (Finset.range (k + 1))

/-- Every generator `tuplePDeriv w f` belongs to `pdSpaceEq F k f`. -/
theorem tuplePDeriv_mem_pdSpaceEq {F : Type} [Field F] {n k : Nat}
    (w : Fin k → Fin n) (f : MvPolynomial (Fin n) F) :
    tuplePDeriv w f ∈ pdSpaceEq F k f :=
  Submodule.subset_span ⟨w, rfl⟩

/-- `subsetPDeriv S f` belongs to `pdSpaceEq F k f` whenever `S.card = k`. -/
theorem subsetPDeriv_mem_pdSpaceEq {F : Type} [Field F] {n k : Nat}
    {S : Finset (Fin n)} (hS : S.card = k) (f : MvPolynomial (Fin n) F) :
    subsetPDeriv S f ∈ pdSpaceEq F k f := by
  rw [subsetPDeriv, listPDeriv_eq_tuplePDeriv]
  have hlen : (S.sort (· ≤ ·)).length = k := by
    rw [Finset.length_sort, hS]
  let w : Fin k → Fin n := fun j => (S.sort (· ≤ ·)).get (j.cast hlen.symm)
  have heq : tuplePDeriv (fun j : Fin (S.sort (· ≤ ·)).length => (S.sort (· ≤ ·)).get j) f =
      tuplePDeriv w f := by
    cases hlen
    rfl
  rw [heq]
  exact tuplePDeriv_mem_pdSpaceEq w f

/-- Applying a first-order partial derivative `pderiv i` maps `pdSpaceEq F k f` into
`pdSpaceEq F (k + 1) f`. -/
theorem pderiv_mem_pdSpaceEq_succ {F : Type} [Field F] {n k : Nat}
    (i : Fin n) {f g : MvPolynomial (Fin n) F} (hg : g ∈ pdSpaceEq F k f) :
    MvPolynomial.pderiv i g ∈ pdSpaceEq F (k + 1) f := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨w, rfl⟩
    let w' : Fin (k + 1) → Fin n := Fin.cons i w
    have h0 : w' 0 = i := rfl
    have htail : (fun j : Fin k => w' j.succ) = w := by
      funext j; simp [w']
    have heq : MvPolynomial.pderiv i (tuplePDeriv w f) = tuplePDeriv w' f := by
      rw [tuplePDeriv_succ, h0, htail]
    rw [heq]
    exact tuplePDeriv_mem_pdSpaceEq w' f
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [pderiv_smul]
    exact Submodule.smul_mem _ c hx

/-- Applying a difference derivation `pderiv a - pderiv b` maps `pdSpaceEq F k f` into
`pdSpaceEq F (k + 1) f`. -/
theorem diffPDeriv_mem_pdSpaceEq_succ {F : Type} [Field F] {n k : Nat}
    (a b : Fin n) {f g : MvPolynomial (Fin n) F} (hg : g ∈ pdSpaceEq F k f) :
    MvPolynomial.pderiv a g - MvPolynomial.pderiv b g ∈ pdSpaceEq F (k + 1) f :=
  Submodule.sub_mem _ (pderiv_mem_pdSpaceEq_succ a hg) (pderiv_mem_pdSpaceEq_succ b hg)

/-- `f ∈ pdSpaceEq F 0 f`. -/
theorem self_mem_pdSpaceEq_zero {F : Type} [Field F] {n : Nat}
    (f : MvPolynomial (Fin n) F) :
    f ∈ pdSpaceEq F 0 f :=
  tuplePDeriv_mem_pdSpaceEq (fun j : Fin 0 => Fin.elim0 j) f

/-- `pdSpaceEq F k 0 = ⊥`. -/
@[simp] theorem pdSpaceEq_zero (F : Type) [Field F] {n : Nat} (k : Nat) :
    pdSpaceEq F k (0 : MvPolynomial (Fin n) F) = ⊥ := by
  rw [pdSpaceEq, Submodule.span_eq_bot]
  rintro _ ⟨w, rfl⟩
  exact tuplePDeriv_zero_poly w

/-- `pdDimEq F k 0 = 0`. -/
@[simp] theorem pdDimEq_zero (F : Type) [Field F] {n : Nat} (k : Nat) :
    pdDimEq F k (0 : MvPolynomial (Fin n) F) = 0 := by
  rw [pdDimEq, pdSpaceEq_zero, finrank_bot]

/-- `pdSpaceLe F k 0 = ⊥`. -/
@[simp] theorem pdSpaceLe_zero (F : Type) [Field F] {n : Nat} (k : Nat) :
    pdSpaceLe F k (0 : MvPolynomial (Fin n) F) = ⊥ := by
  simp [pdSpaceLe]

/-- `pdDim F k 0 = 0`. -/
@[simp] theorem pdDim_zero (F : Type) [Field F] {n : Nat} (k : Nat) :
    pdDim F k (0 : MvPolynomial (Fin n) F) = 0 := by
  rw [pdDim, pdSpaceLe_zero, finrank_bot]

/-- Subspace subadditivity for exact-order partial derivatives:
`pdSpaceEq F k (f + g) ≤ pdSpaceEq F k f ⊔ pdSpaceEq F k g`. -/
theorem pdSpaceEq_add_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (f g : MvPolynomial (Fin n) F) :
    pdSpaceEq F k (f + g) ≤ pdSpaceEq F k f ⊔ pdSpaceEq F k g := by
  rw [pdSpaceEq, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [tuplePDeriv_add]
  exact Submodule.add_mem _ (Submodule.mem_sup_left (tuplePDeriv_mem_pdSpaceEq w f))
    (Submodule.mem_sup_right (tuplePDeriv_mem_pdSpaceEq w g))

/-- Subspace subadditivity for bounded-order partial derivatives:
`pdSpaceLe F k (f + g) ≤ pdSpaceLe F k f ⊔ pdSpaceLe F k g`. -/
theorem pdSpaceLe_add_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (f g : MvPolynomial (Fin n) F) :
    pdSpaceLe F k (f + g) ≤ pdSpaceLe F k f ⊔ pdSpaceLe F k g := by
  refine iSup₂_le fun r hr => ?_
  refine (pdSpaceEq_add_le F r f g).trans (sup_le ?_ ?_)
  · exact le_trans (le_iSup₂ (f := fun r _ => pdSpaceEq F r f) r hr) le_sup_left
  · exact le_trans (le_iSup₂ (f := fun r _ => pdSpaceEq F r g) r hr) le_sup_right

/-- Helper: `finrank (A ⊔ B) ≤ finrank A + finrank B` for finite-dimensional submodules. -/
private theorem finrank_sup_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (A B : Submodule F V) [Module.Finite F A] [Module.Finite F B] :
    Module.finrank F (↥(A ⊔ B)) ≤ Module.finrank F A + Module.finrank F B := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  omega

/-- **Subadditivity of exact-order partial-derivative dimension:**
`pdDimEq F k (f + g) ≤ pdDimEq F k f + pdDimEq F k g`. -/
theorem pdDimEq_add_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (f g : MvPolynomial (Fin n) F) :
    pdDimEq F k (f + g) ≤ pdDimEq F k f + pdDimEq F k g := by
  have := pdSpaceEq_finite F k f
  have := pdSpaceEq_finite F k g
  exact (Submodule.finrank_mono (pdSpaceEq_add_le F k f g)).trans
    (finrank_sup_le (pdSpaceEq F k f) (pdSpaceEq F k g))

/-- **Subadditivity of bounded-order partial-derivative dimension:**
`pdDim F k (f + g) ≤ pdDim F k f + pdDim F k g`. -/
theorem pdDim_add_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (f g : MvPolynomial (Fin n) F) :
    pdDim F k (f + g) ≤ pdDim F k f + pdDim F k g := by
  have := pdSpaceLe_finite F k f
  have := pdSpaceLe_finite F k g
  exact (Submodule.finrank_mono (pdSpaceLe_add_le F k f g)).trans
    (finrank_sup_le (pdSpaceLe F k f) (pdSpaceLe F k g))

/-- Scalar multiplication cannot increase `pdSpaceEq`. -/
theorem pdSpaceEq_smul_le (F : Type) [Field F] {n : Nat} (k : Nat) (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdSpaceEq F k (c • f) ≤ pdSpaceEq F k f := by
  rw [pdSpaceEq, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  dsimp only
  rw [tuplePDeriv_smul]
  exact Submodule.smul_mem _ c (tuplePDeriv_mem_pdSpaceEq w f)

/-- Scalar multiplication cannot increase `pdDimEq`. -/
theorem pdDimEq_smul_le (F : Type) [Field F] {n : Nat} (k : Nat) (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDimEq F k (c • f) ≤ pdDimEq F k f := by
  have := pdSpaceEq_finite F k f
  exact Submodule.finrank_mono (pdSpaceEq_smul_le F k c f)

/-- Constant polynomial multiplication cannot increase `pdDimEq`. -/
theorem pdDimEq_C_mul_le (F : Type) [Field F] {n : Nat} (k : Nat) (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDimEq F k (MvPolynomial.C c * f) ≤ pdDimEq F k f := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact pdDimEq_smul_le F k c f

/-- Scalar multiplication cannot increase `pdDim`. -/
theorem pdDim_smul_le (F : Type) [Field F] {n : Nat} (k : Nat) (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDim F k (c • f) ≤ pdDim F k f := by
  have := pdSpaceLe_finite F k f
  refine Submodule.finrank_mono (iSup₂_le fun r hr => ?_)
  exact (pdSpaceEq_smul_le F r c f).trans (le_iSup₂ (f := fun r _ => pdSpaceEq F r f) r hr)

/-- Constant polynomial multiplication cannot increase `pdDim`. -/
theorem pdDim_C_mul_le (F : Type) [Field F] {n : Nat} (k : Nat) (c : F)
    (f : MvPolynomial (Fin n) F) :
    pdDim F k (MvPolynomial.C c * f) ≤ pdDim F k f := by
  rw [← MvPolynomial.smul_eq_C_mul]
  exact pdDim_smul_le F k c f

/-- List-sum subadditivity for `pdDimEq`. -/
theorem pdDimEq_list_sum_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (ps : List (MvPolynomial (Fin n) F)) :
    pdDimEq F k ps.sum ≤ (ps.map (pdDimEq F k)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (pdDimEq_add_le F k p tl.sum).trans (Nat.add_le_add_left ih _)

/-- List-sum subadditivity for `pdDim`. -/
theorem pdDim_list_sum_le (F : Type) [Field F] {n : Nat} (k : Nat)
    (ps : List (MvPolynomial (Fin n) F)) :
    pdDim F k ps.sum ≤ (ps.map (pdDim F k)).sum := by
  induction ps with
  | nil => simp
  | cons p tl ih =>
      simp only [List.sum_cons, List.map_cons]
      exact (pdDim_add_le F k p tl.sum).trans (Nat.add_le_add_left ih _)

/-- Exact-order dimension is bounded above by bounded-order dimension: `r ≤ k → pdDimEq r ≤ pdDim k`. -/
theorem pdDimEq_le_pdDim (F : Type) [Field F] {n : Nat} {r k : Nat} (hr : r ≤ k)
    (f : MvPolynomial (Fin n) F) :
    pdDimEq F r f ≤ pdDim F k f := by
  have := pdSpaceLe_finite F k f
  exact Submodule.finrank_mono
    (le_iSup₂ (f := fun j _ => pdSpaceEq F j f) r (Finset.mem_range.mpr (by omega)))

/-- Upper bound `pdDim F k f ≤ ∑ r ∈ Finset.range (k + 1), pdDimEq F r f`. -/
theorem pdDim_le_sum_pdDimEq (F : Type) [Field F] {n : Nat} (k : Nat)
    (f : MvPolynomial (Fin n) F) :
    pdDim F k f ≤ ∑ r ∈ Finset.range (k + 1), pdDimEq F r f := by
  have haux : ∀ s : Finset Nat,
      Module.finrank F (↥(⨆ r ∈ s, pdSpaceEq F r f)) ≤ ∑ r ∈ s, pdDimEq F r f := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
        have hbot : (⨆ r ∈ (∅ : Finset Nat), pdSpaceEq F r f) = ⊥ := by simp
        rw [hbot, Finset.sum_empty, finrank_bot]
    | insert a s ha ih =>
        have hsup : (⨆ r ∈ insert a s, pdSpaceEq F r f) =
            pdSpaceEq F a f ⊔ ⨆ r ∈ s, pdSpaceEq F r f := by
          simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
        have : Module.Finite F (pdSpaceEq F a f) := pdSpaceEq_finite F a f
        have : Module.Finite F (↥(⨆ r ∈ s, pdSpaceEq F r f)) := pdSpace_iSup_finite F f s
        rw [hsup, Finset.sum_insert ha]
        exact (finrank_sup_le _ _).trans (Nat.add_le_add_left ih _)
  exact haux (Finset.range (k + 1))

/-- Every element of `pdSpaceEq F r f` is homogeneous of degree `d - r` when `f.IsHomogeneous d`. -/
theorem mem_pdSpaceEq_isHomogeneous {F : Type} [Field F] {n d r : Nat}
    {f g : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hg : g ∈ pdSpaceEq F r f) :
    g.IsHomogeneous (d - r) := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨w, rfl⟩
    exact tuplePDeriv_isHomogeneous w hf
  · exact MvPolynomial.isHomogeneous_zero (Fin n) F (d - r)
  · intro x y _ _ hx hy
    exact hx.add hy
  · intro c x _ hx
    rw [MvPolynomial.smul_eq_C_mul]
    simpa using (MvPolynomial.isHomogeneous_C (Fin n) c).mul hx

/-- For `d < r`, `pdSpaceEq F r f = ⊥` whenever `f.IsHomogeneous d`. -/
theorem pdSpaceEq_eq_bot_of_lt {F : Type} [Field F] {n d r : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (hlt : d < r) :
    pdSpaceEq F r f = ⊥ := by
  rw [pdSpaceEq, Submodule.span_eq_bot]
  rintro _ ⟨w, rfl⟩
  exact tuplePDeriv_eq_zero_of_lt w hf hlt

/-- **Direct-Sum Additivity for Homogeneous Polynomials:**
If `f.IsHomogeneous d`, the exact-order partial-derivative spaces `∂^{= 0}(f), ..., ∂^{= k}(f)`
lie in distinct homogeneous degree components, so
`pdDim F k f = ∑ r ∈ Finset.range (k + 1), pdDimEq F r f`. -/
theorem pdDim_eq_sum_pdDimEq_of_isHomogeneous {F : Type} [Field F] {n d : Nat}
    {f : MvPolynomial (Fin n) F} (hf : f.IsHomogeneous d) (k : Nat) :
    pdDim F k f = ∑ r ∈ Finset.range (k + 1), pdDimEq F r f := by
  have haux : ∀ m : Nat,
      Module.finrank F (↥(⨆ r ∈ Finset.range m, pdSpaceEq F r f)) =
        ∑ r ∈ Finset.range m, pdDimEq F r f := by
    intro m
    induction m with
    | zero =>
        have hbot : (⨆ r ∈ Finset.range 0, pdSpaceEq F r f) = ⊥ := by simp
        rw [hbot, Finset.range_zero, Finset.sum_empty, finrank_bot]
    | succ m ih =>
        have hsup : (⨆ r ∈ Finset.range (m + 1), pdSpaceEq F r f) =
            pdSpaceEq F m f ⊔ ⨆ r ∈ Finset.range m, pdSpaceEq F r f := by
          rw [Finset.range_add_one]
          simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
        have hfinprev : Module.Finite F (↥(⨆ r ∈ Finset.range m, pdSpaceEq F r f)) := by
          cases m with
          | zero =>
              have hbot : (⨆ r ∈ Finset.range 0, pdSpaceEq F r f) = ⊥ := by simp
              rw [hbot]; infer_instance
          | succ m' => exact pdSpaceLe_finite F m' f
        have h1 := pdSpaceEq_finite F m f
        have h2 := hfinprev
        rw [hsup, Finset.sum_range_succ, Nat.add_comm]
        have hinf : pdSpaceEq F m f ⊓ (⨆ r ∈ Finset.range m, pdSpaceEq F r f) = ⊥ := by
          rw [eq_bot_iff]
          intro g hg
          rw [Submodule.mem_bot]
          by_cases hmd : d < m
          · have hbot := pdSpaceEq_eq_bot_of_lt hf hmd
            have hg1 : g ∈ pdSpaceEq F m f := hg.1
            rw [hbot] at hg1
            exact hg1
          · have hdeg_g : g.IsHomogeneous (d - m) := mem_pdSpaceEq_isHomogeneous hf hg.1
            have hhigh : ∀ (t : Nat), t ≤ d → ∀ (h : MvPolynomial (Fin n) F),
                h ∈ (⨆ r ∈ Finset.range t, pdSpaceEq F r f) →
                ∀ μ : Fin n →₀ Nat, h.coeff μ ≠ 0 →
                  d - t < Finsupp.weight (1 : Fin n → Nat) μ := by
              intro t
              induction t with
              | zero =>
                  intro _ h hh
                  have hbot : (⨆ r ∈ Finset.range 0, pdSpaceEq F r f) = ⊥ := by simp
                  rw [hbot, Submodule.mem_bot] at hh
                  subst hh
                  intro μ hne; exact absurd rfl hne
              | succ t iht =>
                  intro htd h hh μ hne
                  have hst : (⨆ r ∈ Finset.range (t + 1), pdSpaceEq F r f) =
                      pdSpaceEq F t f ⊔ ⨆ r ∈ Finset.range t, pdSpaceEq F r f := by
                    rw [Finset.range_add_one]
                    simp [Finset.mem_insert, iSup_or, iSup_sup_eq]
                  rw [hst, Submodule.mem_sup] at hh
                  obtain ⟨a, ha, b, hb, rfl⟩ := hh
                  by_cases ha0 : a.coeff μ = 0
                  · have hb0 : b.coeff μ ≠ 0 := by
                      intro hz
                      simp [ha0, hz] at hne
                    have hlt := iht (by omega) b hb μ hb0
                    omega
                  · have hda := mem_pdSpaceEq_isHomogeneous hf ha ha0
                    omega
            ext μ
            simp only [AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]
            by_contra hne
            have h1 := hdeg_g hne
            have h2 := hhigh m (by omega) g hg.2 μ hne
            omega
        have hadd := Submodule.finrank_sup_add_finrank_inf_eq
          (pdSpaceEq F m f) (⨆ r ∈ Finset.range m, pdSpaceEq F r f)
        rw [hinf, finrank_bot, add_zero] at hadd
        rw [hadd, ih]
        rfl
  exact haux (k + 1)

/-! ## Section 3: Nisan–Wigderson Product-of-Linear-Forms Upper Bound -/

/-- The formal partial derivative of any affine `LinearForm` is the constant polynomial
`MvPolynomial.C (L.coeffs i)`. -/
@[simp] theorem linearForm_pderiv_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (L : LinearForm F n) (i : Fin n) :
    MvPolynomial.pderiv i L.toMvPoly = MvPolynomial.C (L.coeffs i) := by
  classical
  unfold LinearForm.toMvPoly
  rw [map_add, MvPolynomial.pderiv_C, zero_add, map_sum]
  rw [Finset.sum_eq_single i]
  · rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_self]
    simp
  · intro j _ hji
    rw [Derivation.leibniz, MvPolynomial.pderiv_C, MvPolynomial.pderiv_X_of_ne hji]
    simp
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- The formal partial derivative of any `HomogLinearForm` is `MvPolynomial.C (L.coeffs i)`. -/
@[simp] theorem HomogLinearForm.pderiv_toMvPoly {F : Type} [CommSemiring F] {n : Nat}
    (L : HomogLinearForm F n) (i : Fin n) :
    MvPolynomial.pderiv i L.toMvPoly = MvPolynomial.C (L.coeffs i) := by
  rw [← L.toLinearForm_toMvPoly]
  exact linearForm_pderiv_toMvPoly L.toLinearForm i

/-- Leibniz rule for the formal partial derivative of a finite product of polynomials. -/
theorem pderiv_finset_prod {ι : Type*} [DecidableEq ι] {n : Nat} {F : Type} [CommSemiring F]
    (i : Fin n) (s : Finset ι) (g : ι → MvPolynomial (Fin n) F) :
    MvPolynomial.pderiv i (∏ j ∈ s, g j) =
      ∑ j ∈ s, MvPolynomial.pderiv i (g j) * ∏ l ∈ s.erase j, g l := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
        Finset.erase_insert ha]
      simp only [smul_eq_mul]
      rw [Finset.mul_sum, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j ≠ a := fun h => ha (h ▸ hj)
        have herase : (insert a s).erase j = insert a (s.erase j) := by
          ext x
          simp only [Finset.mem_erase, Finset.mem_insert]
          constructor
          · rintro ⟨hxj, rfl | hxs⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨hxj, hxs⟩
          · rintro (rfl | ⟨hxj, hxs⟩)
            · exact ⟨Ne.symm hja, Or.inl rfl⟩
            · exact ⟨hxj, Or.inr hxs⟩
        have ha_not : a ∉ s.erase j := fun h => ha (Finset.mem_of_mem_erase h)
        rw [herase, Finset.prod_insert ha_not]
        ring

/-- Subspace of `MvPolynomial (Fin n) F` spanned by all `m`-fold subproducts of `d` affine linear
forms `L : Fin d → LinearForm F n`. -/
noncomputable def prodLinearSpan (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (m : Nat) : Submodule F (MvPolynomial (Fin n) F) :=
  Submodule.span F
    (Set.range fun A : ↥((Finset.univ : Finset (Fin d)).powersetCard m) =>
      ∏ j ∈ A.1, (L j).toMvPoly)

/-- `prodLinearSpan F L m` has dimension at most `Nat.choose d m`. -/
theorem finrank_prodLinearSpan_le (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (m : Nat) :
    Module.finrank F (prodLinearSpan F L m) ≤ Nat.choose d m := by
  classical
  unfold prodLinearSpan
  refine (finrank_span_le_card _).trans ?_
  rw [Set.toFinset_card]
  calc Fintype.card (Set.range fun A : ↥((Finset.univ : Finset (Fin d)).powersetCard m) =>
          ∏ j ∈ A.1, (L j).toMvPoly)
      ≤ Fintype.card ↥((Finset.univ : Finset (Fin d)).powersetCard m) :=
        Fintype.card_range_le _
    _ = ((Finset.univ : Finset (Fin d)).powersetCard m).card := Fintype.card_coe _
    _ = Nat.choose d m := by simp

/-- Applying `MvPolynomial.pderiv i` maps `prodLinearSpan F L (m + 1)` into
`prodLinearSpan F L m`. -/
theorem pderiv_mem_prodLinearSpan_pred {F : Type} [Field F] {n d m : Nat}
    (L : Fin d → LinearForm F n) (i : Fin n) {g : MvPolynomial (Fin n) F}
    (hg : g ∈ prodLinearSpan F L (m + 1)) :
    MvPolynomial.pderiv i g ∈ prodLinearSpan F L m := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨⟨A, hA⟩, rfl⟩
    rw [Finset.mem_powersetCard] at hA
    rw [pderiv_finset_prod]
    refine Submodule.sum_mem _ fun j hj => ?_
    rw [linearForm_pderiv_toMvPoly, ← MvPolynomial.smul_eq_C_mul]
    refine Submodule.smul_mem _ _ ?_
    have hcard : (A.erase j).card = m := by
      rw [Finset.card_erase_of_mem hj, hA.2]
      omega
    exact Submodule.subset_span
      ⟨⟨A.erase j, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩⟩, rfl⟩
  · simp
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [pderiv_smul]
    exact Submodule.smul_mem _ c hx

/-- Every polynomial in `prodLinearSpan F L 0` is constant, so its partial derivatives vanish. -/
theorem pderiv_eq_zero_of_mem_prodLinearSpan_zero {F : Type} [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (i : Fin n) {g : MvPolynomial (Fin n) F}
    (hg : g ∈ prodLinearSpan F L 0) :
    MvPolynomial.pderiv i g = 0 := by
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hg
  · rintro _ ⟨⟨A, hA⟩, rfl⟩
    rw [Finset.mem_powersetCard] at hA
    have hemp : A = ∅ := Finset.card_eq_zero.mp hA.2
    subst hemp
    simp
  · simp
  · intro x y _ _ hx hy
    rw [map_add, hx, hy, add_zero]
  · intro c x _ hx
    rw [pderiv_smul, hx, smul_zero]

/-- Key Nisan–Wigderson span inclusion: every `k`-th partial derivative of a product of `d`
linear forms lies in `prodLinearSpan F L (d - k)` for `k ≤ d`, and equals `0` for `d < k`. -/
theorem tuplePDeriv_prod_linear_mem {F : Type} [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) :
    {k : Nat} → (w : Fin k → Fin n) →
      (k ≤ d → tuplePDeriv w (∏ j : Fin d, (L j).toMvPoly) ∈ prodLinearSpan F L (d - k)) ∧
      (d < k → tuplePDeriv w (∏ j : Fin d, (L j).toMvPoly) = 0)
  | 0, _ => by
      refine ⟨fun _ => ?_, fun hlt => by omega⟩
      simp only [tuplePDeriv_zero, Nat.sub_zero]
      exact Submodule.subset_span
        ⟨⟨Finset.univ, Finset.mem_powersetCard.mpr ⟨Finset.Subset.refl _, by simp⟩⟩, rfl⟩
  | k + 1, w => by
      have ih := tuplePDeriv_prod_linear_mem L (fun j => w j.succ)
      refine ⟨fun hle => ?_, fun hlt => ?_⟩
      · rw [tuplePDeriv_succ]
        have hmem := ih.1 (by omega)
        have heq : d - k = (d - (k + 1)) + 1 := by omega
        rw [heq] at hmem
        exact pderiv_mem_prodLinearSpan_pred L (w 0) hmem
      · rw [tuplePDeriv_succ]
        by_cases hk : d < k
        · rw [ih.2 hk, map_zero]
        · have hmem := ih.1 (by omega)
          have hdk : d - k = 0 := by omega
          rw [hdk] at hmem
          exact pderiv_eq_zero_of_mem_prodLinearSpan_zero L (w 0) hmem

/-- **Nisan–Wigderson Product-of-Linear-Forms Exact-Order Upper Bound (`pdDimEq_prod_linear_le`):**
For any `d` affine (or homogeneous) linear forms `L_0, ..., L_{d-1}`,
`pdDimEq F k (∏ j : Fin d, (L j).toMvPoly) ≤ Nat.choose d k` for every `k : Nat`. -/
theorem pdDimEq_prod_linear_le (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (k : Nat) :
    pdDimEq F k (∏ j : Fin d, (L j).toMvPoly) ≤ Nat.choose d k := by
  by_cases hkd : k ≤ d
  · have hle : pdSpaceEq F k (∏ j : Fin d, (L j).toMvPoly) ≤ prodLinearSpan F L (d - k) := by
      rw [pdSpaceEq, Submodule.span_le]
      rintro _ ⟨w, rfl⟩
      exact (tuplePDeriv_prod_linear_mem L w).1 hkd
    have : Module.Finite F (prodLinearSpan F L (d - k)) :=
      Module.Finite.span_of_finite F (Set.finite_range _)
    calc pdDimEq F k (∏ j : Fin d, (L j).toMvPoly)
        ≤ Module.finrank F (prodLinearSpan F L (d - k)) := Submodule.finrank_mono hle
      _ ≤ Nat.choose d (d - k) := finrank_prodLinearSpan_le F L (d - k)
      _ = Nat.choose d k := Nat.choose_symm hkd
  · have hbot : pdSpaceEq F k (∏ j : Fin d, (L j).toMvPoly) = ⊥ := by
      rw [pdSpaceEq, Submodule.span_eq_bot]
      rintro _ ⟨w, rfl⟩
      exact (tuplePDeriv_prod_linear_mem L w).2 (by omega)
    rw [pdDimEq, hbot, finrank_bot]
    exact Nat.zero_le _

/-- **Nisan–Wigderson Product-of-Linear-Forms Bounded-Order Upper Bound (`pdDim_prod_linear_le`):**
For any `d` linear forms `L_0, ..., L_{d-1}`,
`pdDim F k (∏ j : Fin d, (L j).toMvPoly) ≤ ∑ r ∈ Finset.range (k + 1), Nat.choose d r`. -/
theorem pdDim_prod_linear_le (F : Type) [Field F] {n d : Nat}
    (L : Fin d → LinearForm F n) (k : Nat) :
    pdDim F k (∏ j : Fin d, (L j).toMvPoly) ≤
      ∑ r ∈ Finset.range (k + 1), Nat.choose d r :=
  (pdDim_le_sum_pdDimEq F k _).trans
    (Finset.sum_le_sum fun r _ => pdDimEq_prod_linear_le F L r)

/-- Exact-order partial-derivative bound for a `Depth3ProdGate` of fan-in `m`. -/
theorem depth3ProdGate_pdDimEq_le (F : Type) [Field F] {n : Nat}
    (G : Depth3ProdGate F n) (k : Nat) :
    pdDimEq F k G.toMvPoly ≤ Nat.choose G.factors.length k := by
  unfold Depth3ProdGate.toMvPoly
  refine (pdDimEq_C_mul_le F k G.coeff _).trans ?_
  have hprod : (G.factors.map LinearForm.toMvPoly).prod =
      ∏ j : Fin G.factors.length, (G.factors.get j).toMvPoly := by
    rw [Fin.prod_univ_def]
    congr 1
    refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
    simp
  rw [hprod]
  exact pdDimEq_prod_linear_le F (fun j => G.factors.get j) k

/-- Bounded-order partial-derivative bound for a `Depth3ProdGate` of fan-in `m`. -/
theorem depth3ProdGate_pdDim_le (F : Type) [Field F] {n : Nat}
    (G : Depth3ProdGate F n) (k : Nat) :
    pdDim F k G.toMvPoly ≤ ∑ r ∈ Finset.range (k + 1), Nat.choose G.factors.length r :=
  (pdDim_le_sum_pdDimEq F k _).trans
    (Finset.sum_le_sum fun r _ => depth3ProdGate_pdDimEq_le F G r)

/-- **Nisan–Wigderson Upper Bound for Degree-Bounded `SigmaPiSigma` (`Depth3SPS`) Circuits:**
If every product gate of `C : SigmaPiSigma F n` has at most `d` affine linear factors, then
`pdDimEq F k C.toMvPoly ≤ C.size * Nat.choose d k`. -/
theorem depth3SPS_pdDimEq_le_of_degBound (F : Type) [Field F] {n d : Nat}
    (C : SigmaPiSigma F n) (hD : C.HasProdDegreeBound d) (k : Nat) :
    pdDimEq F k C.toMvPoly ≤ C.size * Nat.choose d k := by
  unfold Depth3SPS.toMvPoly Depth3SPS.size
  refine (pdDimEq_list_sum_le F k _).trans ?_
  rw [List.map_map]
  have haux : ∀ gs : List (Depth3ProdGate F n),
      (∀ G ∈ gs, G.factors.length ≤ d) →
      (gs.map (pdDimEq F k ∘ Depth3ProdGate.toMvPoly)).sum ≤ gs.length * Nat.choose d k := by
    intro gs
    induction gs with
    | nil => intro _; simp
    | cons G tl ih =>
        intro h
        simp only [List.map_cons, List.sum_cons, List.length_cons, Function.comp_apply]
        have h1 : pdDimEq F k G.toMvPoly ≤ Nat.choose d k :=
          (depth3ProdGate_pdDimEq_le F G k).trans (Nat.choose_le_choose k (h G (by simp)))
        have h2 := ih fun G' hG' => h G' (by simp [hG'])
        nlinarith
  exact haux C.gates hD

/-- Bounded-order Nisan–Wigderson upper bound for degree-bounded `SigmaPiSigma` circuits. -/
theorem depth3SPS_pdDim_le_of_degBound (F : Type) [Field F] {n d : Nat}
    (C : SigmaPiSigma F n) (hD : C.HasProdDegreeBound d) (k : Nat) :
    pdDim F k C.toMvPoly ≤ C.size * ∑ r ∈ Finset.range (k + 1), Nat.choose d r := by
  calc pdDim F k C.toMvPoly
      ≤ ∑ r ∈ Finset.range (k + 1), pdDimEq F r C.toMvPoly := pdDim_le_sum_pdDimEq F k _
    _ ≤ ∑ r ∈ Finset.range (k + 1), C.size * Nat.choose d r :=
        Finset.sum_le_sum fun r _ => depth3SPS_pdDimEq_le_of_degBound F C hD r
    _ = C.size * ∑ r ∈ Finset.range (k + 1), Nat.choose d r := by rw [← Finset.mul_sum]

/-- **Nisan–Wigderson Upper Bound for Homogeneous `ΣΠΣ` Circuits (`homogSigmaPiSigma_pdDimEq_le`):**
For every `C : HomogSigmaPiSigma F n d` of top fan-in `s = C.size` and degree `d`,
`pdDimEq F k C.eval ≤ C.size * Nat.choose d k`. -/
theorem homogSigmaPiSigma_pdDimEq_le (F : Type) [Field F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) (k : Nat) :
    pdDimEq F k C.eval ≤ C.size * Nat.choose d k := by
  rw [← C.toSigmaPiSigma_toMvPoly, ← C.toSigmaPiSigma_size]
  exact depth3SPS_pdDimEq_le_of_degBound F C.toSigmaPiSigma C.toSigmaPiSigma_hasProdDegreeBound k

/-- **Nisan–Wigderson Bounded-Order Upper Bound for Homogeneous `ΣΠΣ` Circuits
(`homogSigmaPiSigma_pdDim_le`):**
`pdDim F k C.eval ≤ C.size * ∑ r ∈ Finset.range (k + 1), Nat.choose d r`. -/
theorem homogSigmaPiSigma_pdDim_le (F : Type) [Field F] {n d : Nat}
    (C : HomogSigmaPiSigma F n d) (k : Nat) :
    pdDim F k C.eval ≤ C.size * ∑ r ∈ Finset.range (k + 1), Nat.choose d r := by
  rw [← C.toSigmaPiSigma_toMvPoly, ← C.toSigmaPiSigma_size]
  exact depth3SPS_pdDim_le_of_degBound F C.toSigmaPiSigma C.toSigmaPiSigma_hasProdDegreeBound k

/-! ## Section 4: Linear-Independence & Triangular-Coefficient Lower-Bound Toolkit -/

/-- Any `F`-linearly independent family `g : ι → MvPolynomial (Fin n) F` lying inside
`pdSpaceEq F k f` witnesses `Fintype.card ι ≤ pdDimEq F k f`. -/
theorem pdDimEq_ge_of_linearIndependent {F : Type} [Field F] {n k : Nat} {ι : Type*} [Fintype ι]
    {f : MvPolynomial (Fin n) F} (g : ι → MvPolynomial (Fin n) F)
    (hmem : ∀ a : ι, g a ∈ pdSpaceEq F k f)
    (hli : LinearIndependent F g) :
    Fintype.card ι ≤ pdDimEq F k f := by
  have := pdSpaceEq_finite F k f
  let gSub : ι → pdSpaceEq F k f := fun a => ⟨g a, hmem a⟩
  have hliSub : LinearIndependent F gSub :=
    LinearIndependent.of_comp (pdSpaceEq F k f).subtype hli
  exact hliSub.fintype_card_le_finrank

/-- **Triangular Coefficient Criterion for Linear Independence:**
If each polynomial `g a` has a witness monomial `μ a` with `(g a).coeff (μ a) ≠ 0`, and every
other `b ≠ a` with `(g b).coeff (μ a) ≠ 0` has strictly larger weight `weight a < weight b`, then
the family `g : ι → MvPolynomial (Fin n) F` is `F`-linearly independent over every `[Field F]`. -/
theorem linearIndependent_of_triangular_coeff {F : Type} [Field F] {n : Nat}
    {ι : Type*} [Fintype ι] (g : ι → MvPolynomial (Fin n) F)
    (weight : ι → Nat) (μ : ι → (Fin n →₀ Nat))
    (hdiag : ∀ a : ι, (g a).coeff (μ a) ≠ 0)
    (htri : ∀ a b : ι, a ≠ b → (g b).coeff (μ a) ≠ 0 → weight a < weight b) :
    LinearIndependent F g := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hsum
  by_contra hne
  have hex : ∃ a : ι, c a ≠ 0 := by
    push Not at hne
    exact hne
  let supp : Finset ι := Finset.univ.filter fun a => c a ≠ 0
  have hsupp_ne : supp.Nonempty := by
    obtain ⟨a, ha⟩ := hex
    exact ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ a, ha⟩⟩
  obtain ⟨a₀, ha₀_mem, ha₀_max⟩ := supp.exists_max_image weight hsupp_ne
  have hca₀ : c a₀ ≠ 0 := (Finset.mem_filter.mp ha₀_mem).2
  have hcoeff := congrArg (fun p : MvPolynomial (Fin n) F => p.coeff (μ a₀)) hsum
  rw [MvPolynomial.coeff_sum] at hcoeff
  simp only [AddMonoidAlgebra.coeff_zero] at hcoeff
  have hsingle : (∑ b : ι, (c b • g b).coeff (μ a₀)) = c a₀ * (g a₀).coeff (μ a₀) := by
    rw [Finset.sum_eq_single a₀]
    · simp
    · intro b _ hba
      rw [MvPolynomial.coeff_smul, smul_eq_mul]
      by_cases hcb : c b = 0
      · simp [hcb]
      · have hgb : (g b).coeff (μ a₀) = 0 := by
          by_contra hgne
          have hlt := htri a₀ b (Ne.symm hba) hgne
          have hle := ha₀_max b (Finset.mem_filter.mpr ⟨Finset.mem_univ b, hcb⟩)
          omega
        simp [hgb]
    · intro hnot; exact absurd (Finset.mem_univ a₀) hnot
  rw [hsingle] at hcoeff
  exact mul_ne_zero hca₀ (hdiag a₀) hcoeff

/-- Triangular coefficient lower bound directly on `pdDimEq F k f`. -/
theorem pdDimEq_ge_of_triangular_coeff {F : Type} [Field F] {n k : Nat}
    {ι : Type*} [Fintype ι] {f : MvPolynomial (Fin n) F}
    (g : ι → MvPolynomial (Fin n) F)
    (hmem : ∀ a : ι, g a ∈ pdSpaceEq F k f)
    (weight : ι → Nat) (μ : ι → (Fin n →₀ Nat))
    (hdiag : ∀ a : ι, (g a).coeff (μ a) ≠ 0)
    (htri : ∀ a b : ι, a ≠ b → (g b).coeff (μ a) ≠ 0 → weight a < weight b) :
    Fintype.card ι ≤ pdDimEq F k f :=
  pdDimEq_ge_of_linearIndependent g hmem
    (linearIndependent_of_triangular_coeff g weight μ hdiag htri)

/-- Diagonal (Kronecker-delta) coefficient lower bound on `pdDimEq F k f`. -/
theorem pdDimEq_ge_of_diag_coeff {F : Type} [Field F] {n k : Nat}
    {ι : Type*} [Fintype ι] {f : MvPolynomial (Fin n) F}
    (g : ι → MvPolynomial (Fin n) F)
    (hmem : ∀ a : ι, g a ∈ pdSpaceEq F k f)
    (μ : ι → (Fin n →₀ Nat))
    (hdiag : ∀ a : ι, (g a).coeff (μ a) ≠ 0)
    (hoff : ∀ a b : ι, a ≠ b → (g b).coeff (μ a) = 0) :
    Fintype.card ι ≤ pdDimEq F k f :=
  pdDimEq_ge_of_triangular_coeff g hmem (fun _ => 0) μ hdiag
    fun a b hab hne => absurd (hoff a b hab) hne

end PNP.Depth3HomogeneousCircuitAndPDCore
