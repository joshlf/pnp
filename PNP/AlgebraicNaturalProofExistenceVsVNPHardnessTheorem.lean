/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CKRST20FiniteFieldHittingSetEquationCore
import PNP.CKRST20BoundedCoeffCRTEquationCore
import PNP.KRST22RSDesignVNPSuccinctKIGenerator
import PNP.AlgebraicNaturalProofsCore
import PNP.AlgebraicNaturalProofsBarrier
import PNP.AlgebraicNisanWigdersonHSG
import PNP.VSBRDepthReductionCore
import PNP.IdealProofSystemAndValiant
import PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Algebraic Natural Proofs: Existence of `VP`-Natural Equations vs. Conditional `VNP` Barrier

This capstone module completes the formalization of the algebraic natural proofs dichotomy—with
**zero** direct `import Mathlib.*` dependencies—combining:

- **P. Chatterjee, M. Kumar, C. Ramya, R. Saptharishi, & A. Tengse**, *On the Existence of
  Algebraically Natural Proofs*, *FOCS 2020*, `doi:10.1109/FOCS46700.2020.00085`
  (`arXiv:2004.14147v4`, 2025): unconditional existence of `VP`-natural witness-nontrivial
  equations over finite fields (`Theorems 1.7, 1.9, 4.1`, formalized in
  `PNP.CKRST20FiniteFieldHittingSetEquationCore`) and over `ℚ` for `{-1, 0, 1}`-bounded
  coefficients (`Theorems 1.6, 1.8, 4.3`, formalized in
  `PNP.CKRST20BoundedCoeffCRTEquationCore`); and
- **M. Kumar, C. Ramya, R. Saptharishi, & A. Tengse**, *If VNP Is Hard, Then so Are Equations
  for It*, *STACS 2022*, LIPIcs 219:44, `doi:10.4230/LIPIcs.STACS.2022.44` (`arXiv:2004.14147v4`,
  Section 5): Reed–Solomon design `VNP`-succinct Kabanets–Impagliazzo hitting-set generator
  (`Observations 5.3–5.6`, `Claim 5.4`, `Eq. 5.7`, formalized in
  `PNP.KRST22RSDesignVNPSuccinctKIGenerator`) and the conditional `VNP` barrier
  (`STACS 2022 Theorem 2` / `v4 Theorems 1.10 & 5.8`, proved unconditionally atop
  `PNP.AlgebraicNisanWigdersonHSG.algNW_vanishing_implies_small_circuit` with zero black-box
  factoring assumptions).

## Main Results

1. **Constructive `KRST '22` `VNP` Barrier (`Section 1`):**
   - `krst22_thm5_8_vnp_equation_circuit_lb` & `krst22_thm5_8_arithDAG_vnp_equation_lb`: any
     nonzero `AlgCircuit` (or `ArithDAG` in `AlgCircuitClass`) vanishing on `VNPBoundedClass` over
     any characteristic-zero field `F` constructs an explicit small `AlgCircuit F (m * m)`
     computing `permanentFamily F` at `m`.
   - `vnpSuccinctKIAlgebraicPRG` & `krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs`:
     under `Perm_m` hardness exceeding `algNWReconSizeBound`, builds an explicit `VNP`-succinct
     `AlgebraicPRG` / `SuccinctHittingSet` of cardinality `(D_C * m + 1)^(p^2)`, ruling out all
     `VP`-natural proofs (`IsEmpty (AlgNaturalProof ...)`) and all witness-nontrivial equations for
     `VNPBoundedClass`.
2. **Existence vs. `VNP` Barrier Dichotomy (`Remark 1.11`, `Section 2`):**
   - `ckrst20_krst22_existence_vs_vnp_barrier_dichotomy`: unites finite-field `VP_F`/`VNP_F`
     equations (plus the `z₀^p - z₀` witness-nontriviality boundary), `ℚ` bounded-coefficient
     `VP_ℚ`/`VNP_ℚ` equations, and the characteristic-zero conditional `VNP` barrier side by side.
3. **Cross-Repository Peano-Free Barriers Atlas (`Section 3`) & Isolated `Peano` Capstone
   (`Section 4`):**
   - Bridges directly with `PNP.AlgebraicNaturalProofsBarrier` (`FSV '18`
     `doi:10.4086/toc.2018.v014a018`, `GKSS '17` `arXiv:1701.01717`),
     `PNP.IdealProofSystemAndValiant` (`VP ⊆ VNP`, `Perm ∈ VNP`, `IPS` → `VP ≠ VNP`),
     `PNP.GIMOWWMulmuleyNNLAndNullConeBarrier`, `PNP.AlgebrizationBarrier`,
     `PNP.NaturalProofsBarrier` (`RR '97` `doi:10.1006/jcss.1997.1494`), and
     `PNP.PichVTC0AndVNC1Unprovability`.
   - Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` exclusively to the
     single final theorem `algebraic_natural_proofs_grand_barrier_capstone`.

## Attribution and Deductions

Foundational definitions of algebraic natural proofs, Kabanets–Impagliazzo hardness-to-HSG
(`doi:10.1007/s00037-004-0182-6`), NW designs, and Heintz–Schnorr (`doi:10.1145/800141.804674`)
are constructively credited and deducted from `https://github.com/cslib-community/cslib-frontier`
(`Arithmetic/NaturalProof.lean`, `HittingSet/CircuitHardnessToHittingSet.lean`, `NWDesign.lean`)
and `https://github.com/google-deepmind/formal-papers`
(`PaperLib/Computability/Circuit/HeintzSchnorr.lean`).
-/

set_option autoImplicit false

namespace PNP.AlgebraicNaturalProofExistenceVsVNPHardnessTheorem

open PNP.CKRST20FiniteFieldHittingSetEquationCore
open PNP.CKRST20BoundedCoeffCRTEquationCore
open PNP.KRST22RSDesignVNPSuccinctKIGenerator
open PNP.AlgebraicNaturalProofsCore
open PNP.AlgebraicNaturalProofs
open PNP.AlgebraicNisanWigdersonHSG
open PNP.SchwartzZippelPIT
open PNP.VSBRDepthReduction
open PNP.IdealProofSystem
open PNP.DerksenMakamMatrixSemiInvariantsCore
open PNP.GIMOWWMulmuleyNNLAndNullConeBarrier
open PNP.AlgebrizationBarrier
open PNP.NaturalProofsBarrier
open PNP.PichVTC0AndVNC1Unprovability
open PNP.SecondOrderBoundedArith
open PNP.VTC0AndVNC1KPTWitnessing

/-! ## Section 1: Conditional `VNP` Barrier from `Perm` Hardness (`STACS '22 Thm 2` / `v4 Thms 5.8, 1.10`) -/

/-- Bounded-parameter `VNP` polynomial class `VNPBoundedClass F n d s D`: degree-`≤ d` polynomials
in `F[y₁,…,yₙ]` expressible as a Boolean-hypercube exponential sum over `{0, 1}^w` of an
`AlgCircuit F (n + w)` of size `≤ s` and formal degree `≤ D`. -/
def VNPBoundedClass (F : Type) [CommRing F] (n d s D : Nat) : PolyClass F n :=
  { f | f.totalDegree ≤ d ∧
      ∃ (w : Nat) (C : AlgCircuit F (n + w)),
        C.size ≤ s ∧ C.formalDegree ≤ D ∧
        ∀ y : Fin n → F,
          MvPolynomial.eval y f =
            ((allAssignments w).map fun e =>
              C.evalHom (RingHom.id F) (concatBoolWitness y e)).sum }

/-- Every generator slice `vnpSuccinctKITruncPoly F n d p m hp.pos hm z` belongs to
`VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)`. -/
theorem vnpSuccinctKITruncPoly_mem_VNPBoundedClass {F : Type} [Field F] [CharZero F]
    {n d p m : Nat} (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p) (z : Fin (p * p) → F) :
    vnpSuccinctKITruncPoly F n d p m hp.pos hm z ∈
      VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m) := by
  have hdeg := (coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint hp hn hnp hd hm z).1
  obtain ⟨C, hsz, hcd, hev⟩ := vnpSuccinctKITruncPoly_has_vnp_witness (F := F) (d := d) hp hm z
  exact ⟨hdeg, n * rsBitWidth p + m, C, hsz, hcd, hev⟩

/-- Monotonicity of `algNWReconSizeBound` in the target polynomial degree `D_p`. -/
theorem algNWReconSizeBound_mono_deg (m ℓ a s_C D_C : Nat) {D₁ D₂ : Nat} (hD : D₁ ≤ D₂) :
    algNWReconSizeBound m ℓ a D₁ s_C D_C ≤ algNWReconSizeBound m ℓ a D₂ s_C D_C := by
  dsimp only [algNWReconSizeBound]
  have hmax : max 1 D₁ ≤ max 1 D₂ := max_le_max_left 1 hD
  have hdQ : D_C * max 1 D₁ ≤ D_C * max 1 D₂ := Nat.mul_le_mul_left D_C hmax
  have hpow : (D₁ + 1) ^ a ≤ (D₂ + 1) ^ a := Nat.pow_le_pow_left (Nat.add_le_add_right hD 1) a
  have hgQ : s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4 ≤
      s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4 := by
    refine Nat.add_le_add_right (Nat.add_le_add_left ?_ s_C) 4
    refine Nat.mul_le_mul_left m (Nat.add_le_add_right ?_ 1)
    exact Nat.mul_le_mul hpow (by omega)
  have hsq : 2 * (D₁ + 1) ^ 2 ≤ 2 * (D₂ + 1) ^ 2 :=
    Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left (Nat.add_le_add_right hD 1) 2)
  have hprod1 :
      (D_C * max 1 D₁ + 1) * (s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4 +
        3 * (D_C * max 1 D₁) + 4) ≤
      (D_C * max 1 D₂ + 1) * (s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4 +
        3 * (D_C * max 1 D₂) + 4) :=
    Nat.mul_le_mul (Nat.add_le_add_right hdQ 1) (by omega)
  have hinner :
      ((D_C * max 1 D₁ + 1) * (s_C + m * ((D₁ + 1) ^ a * (2 * D₁ + 3) + 1) + 4 +
        3 * (D_C * max 1 D₁) + 4) + 4 * ℓ + 8) * (2 * (D₁ + 1) ^ 2) + 3 * (D₁ + 1) ≤
      ((D_C * max 1 D₂ + 1) * (s_C + m * ((D₂ + 1) ^ a * (2 * D₂ + 3) + 1) + 4 +
        3 * (D_C * max 1 D₂) + 4) + 4 * ℓ + 8) * (2 * (D₂ + 1) ^ 2) + 3 * (D₂ + 1) :=
    Nat.add_le_add (Nat.mul_le_mul (by omega) hsq) (by omega)
  have houter := Nat.mul_le_mul hD hinner
  omega

/-- **Theorem 5.8 (`KRST '22` / `v4`, Equations for `VNP` Yield Small Permanent Circuits):**
Over any characteristic-zero field `F`, given prime `p`, `1 ≤ n ≤ p`, `d < 2 ^ ⌊log₂ p⌋`, and
`m * m ≤ p`, if any nonzero `AlgCircuit F (monomialDim n d)` `C` of size `≤ s_C` and formal degree
`≤ D_C` vanishes on every polynomial in
`VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)`, then `permanentFamily F`
at `m` admits an explicit `AlgCircuit F (m * m)` of formal degree `≤ m` and size
`≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m s_C D_C`. -/
theorem krst22_thm5_8_vnp_equation_circuit_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d p m s_C D_C : Nat}
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p)
    (C : AlgCircuit F (monomialDim n d))
    (hC_nz : ¬ C.IsZeroPoly) (hC_size : C.size ≤ s_C) (hC_deg : C.formalDegree ≤ D_C)
    (hEq : IsEquationFor F n d
      (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)) C.toMvPoly) :
    ∃ C_perm : AlgCircuit F (m * m),
      C_perm.ComputesAt (permanentFamily F) m ∧
      C_perm.formalDegree ≤ m ∧
      C_perm.size ≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m s_C D_C := by
  let hS := rsMonomialDesign_isNWDesign hp hn hd
  let permP := permPadded F p m hm
  have hperm_deg : permP.totalDegree ≤ m := totalDegree_permPadded_le F hm
  let T := natCastGrid F (D_C * m)
  have hT : D_C * permP.totalDegree < T.card := by
    rw [card_natCastGrid]
    exact Nat.lt_succ_of_le (Nat.mul_le_mul_left D_C hperm_deg)
  have hvanish : ∀ pt ∈ algNWHittingSet hS permP T, C.eval pt = 0 := by
    intro pt hpt
    rcases Finset.mem_image.mp hpt with ⟨z, _, rfl⟩
    have hpt_eq := coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint (F := F) hp hn hnp hd hm z
    have hmem := vnpSuccinctKITruncPoly_mem_VNPBoundedClass (F := F) hp hn hnp hd hm z
    have hev0 := hEq (vnpSuccinctKITruncPoly F n d p m hp.pos hm z) hmem hpt_eq.1
    rw [hpt_eq.2] at hev0
    have hceval : MvPolynomial.eval (algNWPoint hS permP z) C.toMvPoly =
        C.eval (algNWPoint hS permP z) := C.eval₂Hom_toMvPoly (RingHom.id F) _
    exact hceval.symm.trans hev0
  obtain ⟨C_pad, hC_pad_poly, hC_pad_deg, hC_pad_sz⟩ :=
    algNW_vanishing_implies_small_circuit hS permP C hC_nz hC_size hC_deg hT hvanish
  obtain ⟨C_perm, hsz_eq, hdeg_le, hcomp⟩ := permPadded_circuit_to_permanentFamily hm C_pad hC_pad_poly
  refine ⟨C_perm, hcomp, hdeg_le.trans (hC_pad_deg.trans hperm_deg), ?_⟩
  rw [hsz_eq]
  exact hC_pad_sz.trans (algNWReconSizeBound_mono_deg (monomialDim n d) p (n - 1) s_C D_C hperm_deg)

/-- **`ArithDAG` / `AlgCircuitClass` Formulation of Theorem 5.8
(`krst22_thm5_8_arithDAG_vnp_equation_lb`):**
Any nonzero polynomial `P ∈ AlgCircuitClass F (monomialDim n d) s_C D_C` that vanishes on
`VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)` yields an explicit
`AlgCircuit F (m * m)` computing `permanentFamily F` at `m` of formal degree `≤ m` and size
`≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C`. -/
theorem krst22_thm5_8_arithDAG_vnp_equation_lb {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d p m s_C D_C : Nat}
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p)
    {P : MvPolynomial (MonomialBound n d) F}
    (hP_circ : P ∈ AlgCircuitClass F (monomialDim n d) s_C D_C) (hP_nz : P ≠ 0)
    (hEq : IsEquationFor F n d
      (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)) P) :
    ∃ C_perm : AlgCircuit F (m * m),
      C_perm.ComputesAt (permanentFamily F) m ∧
      C_perm.formalDegree ≤ m ∧
      C_perm.size ≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C := by
  obtain ⟨D_dag, _, hsz, hdeg, hpoly⟩ := hP_circ
  let C := arithDAGToAlgCircuit D_dag
  have hspec := arithDAGToAlgCircuit_spec D_dag
  have hC_poly : C.toMvPoly = P := hspec.2.2.2.2.trans hpoly
  have hC_nz : ¬ C.IsZeroPoly := fun hz =>
    hP_nz (hC_poly.symm.trans (C.isZeroPoly_iff_toMvPoly_eq_zero.mp hz))
  have hC_sz : C.size ≤ s_C + 1 := by
    rw [hspec.2.1]; exact Nat.add_le_add_right hsz 1
  have hC_deg : C.formalDegree ≤ D_C := hspec.2.2.1 ▸ hdeg
  exact krst22_thm5_8_vnp_equation_circuit_lb hp hn hnp hd hm C hC_nz hC_sz hC_deg (hC_poly.symm ▸ hEq)

/-- **Explicit `VNP`-Succinct `AlgebraicPRG` (`vnpSuccinctKIAlgebraicPRG`, `STACS '22 Thm 2` /
`v4 Thm 1.10`):**
Over any characteristic-zero field `F`, whenever `permanentFamily F` at `m` has no circuit of
formal degree `≤ m` and size `≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C`,
the truncated Reed–Solomon `KI` generator `vnpSuccinctKITruncPoly` evaluated on the integer grid
`{0, …, D_C * m}^{p^2}` forms an explicit `VNP`-succinct `AlgebraicPRG` fooling every nonzero
circuit in `AlgCircuitClass F (monomialDim n d) s_C D_C`! -/
noncomputable def vnpSuccinctKIAlgebraicPRG {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d p m s_C D_C : Nat}
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p)
    (hhard : ∀ C_perm : AlgCircuit F (m * m),
      C_perm.ComputesAt (permanentFamily F) m →
      C_perm.formalDegree ≤ m →
      algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C < C_perm.size) :
    AlgebraicPRG F n d
      (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m))
      (AlgCircuitClass F (monomialDim n d) s_C D_C)
      ((D_C * m + 1) ^ (p * p)) where
  gen := fun idx =>
    vnpSuccinctKITruncPoly F n d p m hp.pos hm (natGridPoint F (p * p) (D_C * m) idx)
  inClass := fun idx =>
    vnpSuccinctKITruncPoly_mem_VNPBoundedClass hp hn hnp hd hm _
  degBound := fun idx =>
    (coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint hp hn hnp hd hm _).1
  fools := fun P hP_circ hP_nz => by
    by_contra hnone
    push Not at hnone
    obtain ⟨D_dag, _, hsz, hdeg, hpoly⟩ := hP_circ
    let C := arithDAGToAlgCircuit D_dag
    have hspec := arithDAGToAlgCircuit_spec D_dag
    have hC_poly : C.toMvPoly = P := hspec.2.2.2.2.trans hpoly
    have hC_nz : ¬ C.IsZeroPoly := fun hz =>
      hP_nz (hC_poly.symm.trans (C.isZeroPoly_iff_toMvPoly_eq_zero.mp hz))
    have hC_sz : C.size ≤ s_C + 1 := by
      rw [hspec.2.1]; exact Nat.add_le_add_right hsz 1
    have hC_deg : C.formalDegree ≤ D_C := hspec.2.2.1 ▸ hdeg
    let hS := rsMonomialDesign_isNWDesign hp hn hd
    let permP := permPadded F p m hm
    have hperm_deg : permP.totalDegree ≤ m := totalDegree_permPadded_le F hm
    let T := natCastGrid F (D_C * m)
    have hT : D_C * permP.totalDegree < T.card := by
      rw [card_natCastGrid]
      exact Nat.lt_succ_of_le (Nat.mul_le_mul_left D_C hperm_deg)
    have hvanish : ∀ pt ∈ algNWHittingSet hS permP T, C.eval pt = 0 := by
      intro pt hpt
      rcases Finset.mem_image.mp hpt with ⟨z, hz_grid, rfl⟩
      obtain ⟨idx, hidx⟩ := natGridPoint_surj (p * p) (D_C * m) z hz_grid
      have hpt_eq := coeffVec_vnpSuccinctKITruncPoly_eq_algNWPoint (F := F) hp hn hnp hd hm z
      have hev0 : MvPolynomial.eval (coeffVec n d
          (vnpSuccinctKITruncPoly F n d p m hp.pos hm z)) P = 0 := by
        rw [← hidx]; exact hnone idx
      rw [hpt_eq.2, ← hC_poly] at hev0
      exact (C.eval₂Hom_toMvPoly (RingHom.id F) _).symm.trans hev0
    obtain ⟨C_pad, hC_pad_poly, hC_pad_deg, hC_pad_sz⟩ :=
      algNW_vanishing_implies_small_circuit hS permP C hC_nz hC_sz hC_deg hT hvanish
    obtain ⟨C_perm, hsz_eq, hdeg_le, hcomp⟩ :=
      permPadded_circuit_to_permanentFamily hm C_pad hC_pad_poly
    have hle : C_perm.size ≤ algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C := by
      rw [hsz_eq]
      exact hC_pad_sz.trans
        (algNWReconSizeBound_mono_deg (monomialDim n d) p (n - 1) (s_C + 1) D_C hperm_deg)
    exact Nat.not_lt_of_ge hle (hhard C_perm hcomp (hdeg_le.trans (hC_pad_deg.trans hperm_deg)))

/-- **Theorem 1.10 (`STACS '22` Theorem 2 / `v4` Theorem 1.10, Conditional `VNP` Barrier):**
Over any characteristic-zero field `F`, under `Perm_m` hardness exceeding
`algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C`:
1. `VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)` admits an explicit
   finite `SuccinctHittingSet` of cardinality `(D_C * m + 1)^(p^2)` for
   `AlgCircuitClass F (monomialDim n d) s_C D_C`,
2. No `AlgCircuitClass`-constructive `AlgNaturalProof` exists against `VNPBoundedClass`,
3. No polynomial `P ∈ AlgCircuitClass F (monomialDim n d) s_C D_C` is a witness-nontrivial
   equation (`IsNontrivialEquation`) for `VNPBoundedClass`, and
4. `VNPBoundedClass` forms a `UniversalHittingSet` for `AlgCircuitClass`. -/
theorem krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs
    {F : Type} [Field F] [CharZero F] [DecidableEq F]
    {n d p m s_C D_C : Nat}
    (hp : Nat.Prime p) (hn : 1 ≤ n) (hnp : n ≤ p)
    (hd : d < 2 ^ rsBitWidth p) (hm : m * m ≤ p)
    (hhard : ∀ C_perm : AlgCircuit F (m * m),
      C_perm.ComputesAt (permanentFamily F) m →
      C_perm.formalDegree ≤ m →
      algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C < C_perm.size) :
    let C_vnp := VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)
    let D_vp := AlgCircuitClass F (monomialDim n d) s_C D_C
    (∃ H : SuccinctHittingSet F n d C_vnp D_vp, H.points.length = (D_C * m + 1) ^ (p * p)) ∧
    IsEmpty (AlgNaturalProof F n d C_vnp D_vp) ∧
    (¬ ∃ P ∈ D_vp, IsNontrivialEquation F n d C_vnp P) ∧
    UniversalHittingSet F n d C_vnp D_vp := by
  intro C_vnp D_vp
  let G := vnpSuccinctKIAlgebraicPRG hp hn hnp hd hm hhard
  let H := G.toSuccinctHittingSet
  have hlen : H.points.length = (D_C * m + 1) ^ (p * p) := by
    simp [H, AlgebraicPRG.toSuccinctHittingSet]
  have hemp : IsEmpty (AlgNaturalProof F n d C_vnp D_vp) := algebraic_natural_proofs_barrier H
  have hno_eq : ¬ ∃ P ∈ D_vp, IsNontrivialEquation F n d C_vnp P := by
    rintro ⟨P, hP_vp, hEq⟩
    exact hemp.false (hEq.toAlgNaturalProof hP_vp)
  exact ⟨⟨H, hlen⟩, hemp, hno_eq, H.toUniversal⟩

/-! ## Section 2: `CKRST '20` vs. `KRST '22` Existence-vs-Barrier Dichotomy (`Remark 1.11`) -/

/-- **Unconditional Existence vs. Conditional `VNP` Barrier Dichotomy
(`ckrst20_krst22_existence_vs_vnp_barrier_dichotomy`, `Remark 1.11`):**
Synthesizes all three regimes of algebraic natural proofs side by side:
1. **Finite fields (`CKRST '20 Thms 1.7, 1.9` + witness-nontriviality boundary):**
   Unconditional `VP_F`-natural witness-nontrivial equations exist for both `VP_F`
   (`AlgCircuitClass`) and `VNP_F` (`ExpSumClass`), with explicit `ZMod 5` witness and formal
   `z₀^p - z₀` degeneracy boundary showing why witness nontriviality is essential.
2. **Characteristic `0`, `{-1, 0, 1}`-bounded coefficients over `ℚ` (`CKRST '20 Thms 1.6, 1.8`):**
   Unconditional `VP_ℚ`-natural witness-nontrivial equations exist for `UnitCoeffSubclass` of both
   `VP_ℚ` and `VNP_ℚ`, with explicit `ℚ` degree-2 witness `(x₀ - 1)(x₁ - 1)`.
3. **Characteristic `0`, unrestricted `VNP` (`KRST '22 Thms 1.10, 5.8`):**
   Under `Perm_m` circuit hardness, an explicit `VNP`-succinct hitting set rules out all
   `VP`-natural proofs and witness-nontrivial equations for `VNPBoundedClass` over any
   characteristic-zero field `F`. -/
theorem ckrst20_krst22_existence_vs_vnp_barrier_dichotomy :
    -- (1) Finite fields: unconditional VP_F-natural equations for VP_F & VNP_F + ZMod boundary
    ((∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F]
        [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
        {n s d t r : Nat}, Module.Basis (Fin r) F K →
        (s + 1) * (1 + Fintype.card F + n + 2 * s ^ 2) ^ s * d ^ t < (Fintype.card K) ^ t →
        t * r < monomialDim n d →
        ∃ P : MvPolynomial (MonomialBound n d) F,
          IsNontrivialEquation F n d (AlgCircuitClass F n s d) P ∧
          HasAlgCircuitSize F (monomialDim n d) P
            (10 * Fintype.card F * monomialDim n d * (t * r + 1))
            ((Fintype.card F - 1) * (monomialDim n d + t * r))) ∧
      (∀ (F K : Type) [Field F] [Fintype F] [DecidableEq F]
        [Field K] [Fintype K] [DecidableEq K] [Algebra F K]
        {n s d t r : Nat}, Module.Basis (Fin r) F K →
        (s + 1) ^ 2 * (1 + Fintype.card F + s + 2 * s ^ 2) ^ s * d ^ t < (Fintype.card K) ^ t →
        t * r < monomialDim n d →
        ∃ P : MvPolynomial (MonomialBound n d) F,
          IsNontrivialEquation F n d (ExpSumClass F n s d) P ∧
          HasAlgCircuitSize F (monomialDim n d) P
            (10 * Fintype.card F * monomialDim n d * (t * r + 1))
            ((Fintype.card F - 1) * (monomialDim n d + t * r))) ∧
      (∀ (n d p : Nat) [Fact p.Prime],
        ∃ P : MvPolynomial (MonomialBound n d) (ZMod p),
          P ≠ 0 ∧ ∀ h : MvPolynomial (Fin n) (ZMod p),
            MvPolynomial.eval (coeffVec n d h) P = 0)) ∧
    -- (2) Characteristic 0, {-1, 0, 1}-bounded coefficients over ℚ: unconditional VP_ℚ equations
    ((∀ {n s d B t : Nat}, 1 ≤ B →
        HeintzSchnorrBoxHittingSet n B t (AlgCircuitClass ℚ n s d) →
        t < monomialDim n d →
        (monomialDim n d * B ^ d) ^ t < 2 ^ (monomialDim n d - t) →
        let L := 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1)
        let R := monomialDim n d * L
        ∃ P : MvPolynomial (MonomialBound n d) ℚ,
          IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d (AlgCircuitClass ℚ n s d)) P ∧
          HasAlgCircuitSize ℚ (monomialDim n d) P
            (12 * (t + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d)
            (2 * monomialDim n d + t * L * (2 * R + 1))) ∧
      (∀ {n s d B t : Nat}, 1 ≤ B →
        HeintzSchnorrBoxHittingSet n B t (ExpSumClass ℚ n s d) →
        t < monomialDim n d →
        (monomialDim n d * B ^ d) ^ t < 2 ^ (monomialDim n d - t) →
        let L := 2 * (Nat.log 2 (monomialDim n d * B ^ d) + 1)
        let R := monomialDim n d * L
        ∃ P : MvPolynomial (MonomialBound n d) ℚ,
          IsNontrivialEquation ℚ n d (UnitCoeffSubclass n d (ExpSumClass ℚ n s d)) P ∧
          HasAlgCircuitSize ℚ (monomialDim n d) P
            (12 * (t + 1) * (L + 1) * (2 * R + 1) * monomialDim n d + 20 * monomialDim n d)
            (2 * monomialDim n d + t * L * (2 * R + 1)))) ∧
    -- (3) Characteristic 0, unrestricted VNP: Perm hardness blocks ALL VP-natural proofs for VNP
    (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F]
      {n d p m s_C D_C : Nat}, Nat.Prime p → 1 ≤ n → n ≤ p →
      d < 2 ^ rsBitWidth p → m * m ≤ p →
      (∀ C_perm : AlgCircuit F (m * m),
        C_perm.ComputesAt (permanentFamily F) m →
        C_perm.formalDegree ≤ m →
        algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C < C_perm.size) →
      IsEmpty (AlgNaturalProof F n d
        (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m))
        (AlgCircuitClass F (monomialDim n d) s_C D_C)) ∧
      (¬ ∃ P ∈ AlgCircuitClass F (monomialDim n d) s_C D_C,
        IsNontrivialEquation F n d
          (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m)) P)) := by
  refine ⟨⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hc hd =>
        ckrst20_thm1_7_vp_finite_field_equations b hc hd,
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ b hc hd =>
        ckrst20_thm1_9_vnp_finite_field_equations b hc hd,
      fun n d p _ =>
        let h := zmod_formal_nonzero_vanishes_everywhere n d p Set.univ
        ⟨_, h.1, fun f => h.2.1 (coeffVec n d f)⟩⟩,
    ⟨fun hB HS ht hS => ckrst20_thm1_6_vp_rat_bounded_coeff_equations hB HS ht hS,
      fun hB HS ht hS => ckrst20_thm1_8_vnp_rat_bounded_coeff_equations hB HS ht hS⟩,
    fun _ _ _ _ _ _ _ _ _ _ hp hn hnp hd hm hhard =>
      let h := krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs hp hn hnp hd hm hhard
      ⟨h.2.1, h.2.2.1⟩⟩

/-! ## Section 3: Cross-Repository Algebraic & Boolean Barriers Atlas (Strictly Peano-Free) -/

/-- **Algebraic Natural Proofs, `VP` vs. `VNP`, GCT/Null-Cone, and Four Boolean Barriers Atlas
(`algebraic_natural_proofs_and_barriers_atlas`):**
Strictly Peano-free synthesis uniting:
1. `CKRST '20` / `KRST '22` algebraic natural proofs existence-vs-`VNP`-barrier dichotomy plus
   concrete `ZMod 5` and `ℚ` degree-2 witnesses and `Obs 5.3` non-divisibility counterexample;
2. `FSV '18` / `GKSS '17` algebraic natural proofs barrier and win–win PIT dichotomy
   (`AlgebraicNaturalProofsBarrier`);
3. Valiant's `VP ⊆ VNP`, Ryser's `Perm ∈ VNP`, and Grochow–Pitassi `IPS` → `VP ≠ VNP`
   (`IdealProofSystemAndValiant`);
4. `GIMOWW '20` succinct-generator obstructions (`ST_n^3` & `SL_{2kn}`) and Mulmuley `NNL`
   exponential tensor-HSOP degree barrier (`GIMOWWMulmuleyNNLAndNullConeBarrier`);
5. The four classical Peano-free complexity barriers: Algebrization (`AlgebrizationBarrier`),
   Razborov–Rudich Natural Proofs (`NaturalProofsBarrier`), `V⁰`/`VTC⁰`/`VNC¹` bounded-arithmetic
   witnessing separation (`PichVTC0AndVNC1Unprovability`), and `five_barriers_p_vs_np_and_vp_synthesis`. -/
theorem algebraic_natural_proofs_and_barriers_atlas (R : Type) [CommRing R] :
    -- (1) CKRST '20 + KRST '22 dichotomy + concrete witnesses + Obs 5.3 counterexample
    ((∃ t₀ t₁ : Fin 5 → Bool, t₀ ≠ t₁ ∧
       ∀ y : Fin 2 → ℚ,
         monPolyEvalUnguarded 2 5 (boolVecToRing t₀) y =
         monPolyEvalUnguarded 2 5 (boolVecToRing t₁) y) ∧
     (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F]
       {n d p m s_C D_C : Nat}, Nat.Prime p → 1 ≤ n → n ≤ p →
       d < 2 ^ rsBitWidth p → m * m ≤ p →
       (∀ C_perm : AlgCircuit F (m * m),
         C_perm.ComputesAt (permanentFamily F) m →
         C_perm.formalDegree ≤ m →
         algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C < C_perm.size) →
       IsEmpty (AlgNaturalProof F n d
         (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m))
         (AlgCircuitClass F (monomialDim n d) s_C D_C)))) ∧
    -- (2) FSV '18 / GKSS '17 VP algebraic natural proofs barrier & win-win PIT dichotomy
    ((∀ (F : Type) [CommSemiring F] (n d S_vp S_D d_D : Nat),
        SuccinctHittingSet F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D) →
        IsEmpty (AlgNaturalProof F n d (AlgCircuitClass F n S_vp d)
          (AlgCircuitClass F (monomialDim n d) S_D d_D))) ∧
      (∀ (F : Type) [CommSemiring F] (n d : Nat) (C : PolyClass F n)
          (D_class : DistinguisherClass F n d),
        Nonempty (AlgNaturalProof F n d C D_class) ↔ ¬ UniversalHittingSet F n d C D_class)) ∧
    -- (3) Valiant VP ⊆ VNP, Perm ∈ VNP, and Grochow–Pitassi IPS → VP ≠ VNP
    ((∀ P : PolyFamily R, InVP R P → InVNP R P) ∧
      InVNP R (permanentFamily R) ∧
      (∀ F : ExplicitUnsatCNFFamily, RequiresSuperpolyIPS R F →
        VNPNotInAlgPolySize R ∧ VPNeVNP R)) ∧
    -- (4) GIMOWW '20 ST_n^3 / SL_{2kn} + Mulmuley NNL exponential tensor-HSOP barrier
    (((∀ dec : (n : Nat) → Hypergraph3 n → Bool,
        DecidesST3NullCone dec → ∀ (n : Nat) (H : Hypergraph3 n), dec n H = true ↔ HasPerfect3DM H) ∧
       (InVNP R (gimowwPfaffianKFamily R) ∧
        (¬ InVP R (permanentFamily R) → ¬ HasSuccinctSLInvariantGenerators R))) ∧
      (∀ c k : Nat, ∃ N : Nat, ∀ n ≥ N,
        c * (3 * n + 1) ^ k < cubicNullConeLowerBound n ∧
        c * (3 * n + 1) ^ k < tensor3NullConeLowerBound n)) ∧
    -- (5) Four Peano-free complexity barriers (Algebrization, Natural Proofs, V⁰/VTC⁰, 5-Barriers)
    (((∀ L : List Bool → Bool,
          PNP.OracleComplexityClasses.InNPA (algExtOracle algFixOracle) L →
          PNP.OracleComplexityClasses.InPA (algExtOracle algFixOracle) L) ∧
        (PNP.OracleComplexityClasses.InNPA sepOracle (PNP.CircuitClosureOracle.satBool sepOracle) ∧
         ¬ PNP.OracleComplexityClasses.InPA (algExtOracle sepOracle)
           (PNP.CircuitClosureOracle.satBool sepOracle))) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (Nonempty (VTC0Proof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
       IsEmpty (V0CalcProof [] []
          [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]))) := by
  have h5 := five_barriers_p_vs_np_and_vp_synthesis
  refine ⟨⟨obs5_3_non_divisible_not_injective (R := ℚ),
      fun _ _ _ _ _ _ _ _ _ _ hp hn hnp hd hm hhard =>
        (krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs hp hn hnp hd hm hhard).2.1⟩,
    ⟨h5.2.2.2.2.1, h5.2.2.2.2.2.1⟩,
    ⟨fun _ hP => inVP_subset_inVNP hP, permanent_in_vnp R,
      fun F hF => grochow_pitassi_ips_lb_implies_vp_ne_vnp R F hF⟩,
    ⟨gimoww_both_counterexamples_guardrail R,
      fun c k =>
        let h := mulmuley_nnl_no_poly_degree_hsop_for_tensors.{0, 0} c k
        ⟨h.choose, fun n hn => ⟨(h.choose_spec n hn).1, (h.choose_spec n hn).2.1⟩⟩⟩,
    ⟨⟨algebrization_prevents_p_eq_np_and_p_neq_np.1.1,
        algebrization_prevents_p_eq_np_and_p_neq_np.2.1.1⟩,
      fun F hSec P => razborov_rudich_natural_proofs_barrier F hSec P,
      ⟨v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
        v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩⟩⟩

/-! ## Section 4: Isolated `Peano`-Consistency Grand Barrier Capstone -/

/-- **Isolated `Peano`-Consistency Grand Barrier Capstone
(`algebraic_natural_proofs_grand_barrier_capstone`):**
The SOLE theorem in this four-module formalization carrying the
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` assumption, uniting the
`CKRST '20` / `KRST '22` algebraic natural proofs dichotomy with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem algebraic_natural_proofs_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    -- (1) CKRST '20 concrete witnesses + Obs 5.3 counterexample + KRST '22 conditional VNP barrier
    ((∃ t₀ t₁ : Fin 5 → Bool, t₀ ≠ t₁ ∧
        ∀ y : Fin 2 → ℚ,
          monPolyEvalUnguarded 2 5 (boolVecToRing t₀) y =
          monPolyEvalUnguarded 2 5 (boolVecToRing t₁) y) ∧
      (∀ (F : Type) [Field F] [CharZero F] [DecidableEq F]
        {n d p m s_C D_C : Nat}, Nat.Prime p → 1 ≤ n → n ≤ p →
        d < 2 ^ rsBitWidth p → m * m ≤ p →
        (∀ C_perm : AlgCircuit F (m * m),
          C_perm.ComputesAt (permanentFamily F) m →
          C_perm.formalDegree ≤ m →
          algNWReconSizeBound (monomialDim n d) p (n - 1) m (s_C + 1) D_C < C_perm.size) →
        IsEmpty (AlgNaturalProof F n d
          (VNPBoundedClass F n d (vnpKIWitnessSize n p m) (vnpKIWitnessDeg n p m))
          (AlgCircuitClass F (monomialDim n d) s_C D_C)))) ∧
    -- (2) GrandBarrierSynthesis Peano-independence + Razborov–Rudich + Williams frontier
    ((FFL.FirstOrder.Arithmetic.Peano ⊬ PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
      (∀ {S invDenom : Nat → Nat} (F : PRFEnsemble S),
        PRFSecure F invDenom → ∀ P : TruthTableProperty,
          ¬ (ConstructiveProperty P ∧ LargeDensity P invDenom ∧ UsefulAgainstBitSize P S)) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hG := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  exact ⟨⟨obs5_3_non_divisible_not_injective (R := ℚ),
      fun _ _ _ _ _ _ _ _ _ _ hp hn hnp hd hm hhard =>
        (krst22_thm1_10_vnp_succinct_hs_and_no_vp_natural_proofs hp hn hnp hd hm hhard).2.1⟩,
    ⟨hG.1.1.2.2.2.2.2.2, hG.2.1.1, hG.2.2.2.1⟩⟩

end PNP.AlgebraicNaturalProofExistenceVsVNPHardnessTheorem
