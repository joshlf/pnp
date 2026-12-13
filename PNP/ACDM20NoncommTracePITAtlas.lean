/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.ACDM20InverseLinearABPRITCore
import PNP.ACDM20InvertibleImageTheorem
import PNP.ACDM20TraceImageTheorem
import PNP.QuasipolyBlackBoxNonCommRITCore
import PNP.AlgebraicNaturalProofsBarrier

/-!
# Non-Commutative Matrix-Image PIT/RIT Atlas (`ACDM20` Theorems 1, 2, 5)

Unified synthesis of V. Arvind, Abhranil Chatterjee, Rajit Datta, and Partha Mukhopadhyay, *"A
Special Case of Rational Identity Testing and the Brešar–Klep Theorem"* (*MFCS 2020*, LIPIcs
Vol. 170, pp. 10:1–10:14, `https://doi.org/10.4230/LIPIcs.MFCS.2020.10`, §4), strictly scoped to
**`Theorems 1, 2, 5 ONLY`** (`Corollary 20` and `Remark 15` omitted, with explicit `d = 0` and
`d = k = 1` commutator counterexamples) and enforcing all Cold-P2 soundness fixes:

1. **Rational Identity Testing for Inverse-Linear ABPs (`Theorem 1`, `Claim 13`, `Lemma 11`):**
   - `ACDM20InverseLinearABPRITCore`: purely algebraic formal `PowerSeries` `(I - T N)⁻¹`
     expansion over `ValidInvForms` and `momentCurveSet`, giving deterministic polynomial-time
     white-box RIT (`acdm20_thm1_whitebox_pit`) and deterministic black-box matrix witness extraction
     (`acdm20_thm1_blackbox_pit`).
2. **Invertible Matrix Images for Non-Commutative ABPs (`Theorem 2`, `Lemma 14` inlined):**
   - `ACDM20InvertibleImageTheorem`: homogeneous slicing + cyclic shifts + `ROABP` hitting set
     interpolated by a Lagrange curve `L_curve` + degree-`d^2` homogeneous scaling
     (`acdm20_thm2_invertible_image`, `acdm20_thm2_finite_field`, `acdm20_thm2_deg_zero`).
3. **Trace-Image PIT (`Theorem 5`, `Lemmas 16, 17, 19`, `Corollary 18`):**
   - `ACDM20TraceImageTheorem`: `Lemma 16` with `|EvalPts| > d` (`Finset.range (d + 1)`, including
     `i = 0`) and `GF(2)` tightness witness `x₀ + x₀²`; `Lemma 17` and `Corollary 18` under
     `(ringChar F = 0 ∨ d < ringChar F)` with `GF(2)` refutation `x₀ x₁ x₀ x₁`; deterministic
     white-box (`acdm20_thm5_whitebox`, `acdm20_thm5_whitebox_opCount_le`) and black-box
     (`acdm20_thm5_blackbox`, `acdm20_thm5_blackbox_finite_field`) trace-image PIT.
4. **Cross-Paper Synthesis (`acdm20_to_acm24_and_barriers_bridge`):**
   - Connects `ACDM20` (`Thms 1, 2, 5`) with quasipolynomial `NCDivFormula` RIT over arbitrary
     division algebras (`QuasipolyBlackBoxNonCommRITCore`) and the algebraic natural proofs /
     hardness barriers (`AlgebraicNaturalProofsBarrier`).
-/

set_option autoImplicit false

namespace PNP.ACDM20NoncommTracePITAtlas

open scoped BigOperators Matrix Polynomial
open PNP.AFSSV16InterleavingAndReadKPIT
open PNP.NonCommutativeFormulaAndABP
open PNP.ROABPAndEvalDimension
open PNP.RazShpilkaDeterministicNCPIT
open PNP.Schutz61WeightedAutomataCore
open PNP.ACDM20InverseLinearABPRITCore
open PNP.ACDM20InvertibleImageTheorem
open PNP.ACDM20TraceImageTheorem
open PNP.QuasipolyBlackBoxNonCommRITCore
open PNP.AlgebraicNaturalProofs

/-- **Unified Formal Package for `ACDM20` (`Theorems 1, 2, 5 ONLY`):**
Collects all main theorems (`Theorem 1` white-box/black-box, `Claim 13`, `Theorem 2` invertible
image + finite-field + `d = 0`, `Lemma 16`, `Lemma 17`, `Corollary 18`, `Theorem 5`
white-box/black-box), explicit `GF(2)` characteristic/`|F| > d` counterexamples, and `Corollary 20`
commutator counterexamples (`d = 0` and `d = k = 1`). -/
structure ACDM20NoncommTracePITPackage : Prop where
  -- `Theorem 1` (White-Box PIT for `InvLinearABP`):
  -- Polynomial-time deterministic RIT over `momentCurveSet` for `ValidInvForms`.
  thm1_whitebox :
    ∀ (F : Type) [Field F] [DecidableEq F] {n d : Nat}
      (A : InvLinearABP F n d) (_hvalid : A.ValidInvForms),
      (∀ (α : Fin n → F),
        (∀ L ∈ A.invForms, L.eval α ≠ 0) →
          (invABPRitWhiteboxTest A α = true ↔ A.IsZeroInFreeSkewField) ∧
            invABPRitWhiteboxOpCount A α ≤
              A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1)) ∧
        ∀ (EvalPts : Finset F),
          n * A.invForms.length + 1 ≤ EvalPts.card →
            ∃ α ∈ momentCurveSet n EvalPts,
              (∀ L ∈ A.invForms, L.eval α ≠ 0) ∧
                (invABPRitWhiteboxTest A α = true ↔ A.IsZeroInFreeSkewField) ∧
                  invABPRitWhiteboxOpCount A α ≤
                    A.size * (6 * A.size * n * A.size ^ 3 + 2 * A.size ^ 2 + A.size + 1)
  -- `Theorem 1` (Black-Box Matrix Witness for `InvLinearABP`):
  -- Non-vanishing in the free skew field yields a defined `(k + 1) × (k + 1)` matrix witness from
  -- `momentCurveSet` and `ggRoabpHittingSet`.
  thm1_blackbox :
    ∀ (F : Type) [Field F] [DecidableEq F] {n d : Nat}
      (A : InvLinearABP F n d) (_hvalid : A.ValidInvForms)
      (_hnz : ¬ A.IsZeroInFreeSkewField) (EvalPts : Finset F)
      (_hInvPts : n * A.invForms.length + 1 ≤ EvalPts.card)
      (_hRoabpPts : ggMaxDeg (A.size * n) (2 * A.size) 1 < EvalPts.card),
      ∃ α ∈ momentCurveSet n EvalPts,
        ∃ k, ∃ (_hk : k < A.size),
          ∃ a ∈ ggRoabpHittingSet (A.size * n) (2 * A.size) 1 EvalPts,
            let a' : Fin (k * n) → F := fun idx =>
              a ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (Nat.mul_le_mul_right n _hk.le)⟩
            let M := fun i => algebraMap F (Matrix (Fin (k + 1)) (Fin (k + 1)) F) (α i) -
              superDiagMat a' i
            A.DefinedInAlg M ∧ A.evalInAlg M ≠ 0
  -- `Claim 13` (Formal Power-Series Non-Vanishing Characterization):
  claim13_power_series :
    ∀ (F : Type) [Field F] {n d : Nat} (A : InvLinearABP F n d) (α : Fin n → F)
      (_hα : ∀ L ∈ A.invForms, L.eval α ≠ 0),
      (∃ t, ∃ (_ : 0 < t), ∃ M : Fin n → Matrix (Fin t) (Fin t) F,
        A.DefinedInAlg M ∧ A.evalInAlg M ≠ 0) ↔
        wfaSeries (shiftedWFA A α) ≠ seriesZero
  -- `Theorem 2` (Deterministic Black-Box Invertible Matrix Image):
  thm2_invertible_image :
    ∀ (F : Type) [Field F] [DecidableEq F] {n L W : Nat}
      (A : LayeredNCABP F n L W) (d : Nat) (hd : 0 < d)
      (_hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
      (_hnz : homogComp d A.evalFormal ≠ 0) (BasePts CurvePts : Finset F)
      (_hRoabp : ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) < BasePts.card)
      (hH_le : (thm2HittingSet n L W d BasePts).card ≤ CurvePts.card)
      (_hZ_le : d ^ 2 * ((thm2HittingSet n L W d BasePts).card - 1) + 1 ≤ CurvePts.card)
      (_hT_le : d ^ 2 + 1 ≤ CurvePts.card),
      let H := thm2HittingSet n L W d BasePts
      let L_curve := lagrangeCurveThrough H CurvePts hH_le
      ∃ z₀ ∈ CurvePts, ∃ t₀ ∈ CurvePts,
        let M : Fin n → Matrix (Fin d) (Fin d) F :=
          fun i => t₀ • cycleDiagMat (fun idx => (L_curve idx).eval z₀) i
        IsUnit (evalNCPolyAlg M A.evalFormal)
  -- `Theorem 2` (Finite-Field Specialization):
  thm2_finite_field :
    ∀ (F : Type) [Field F] [Fintype F] [DecidableEq F] {n L W : Nat}
      (A : LayeredNCABP F n L W) (d : Nat) (_hd : 0 < d)
      (_hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
      (_hnz : homogComp d A.evalFormal ≠ 0)
      (_hCard :
        let H := thm2HittingSet n L W d (Finset.univ : Finset F)
        max H.card (max (d ^ 2 + 1)
          (max (ggMaxDeg (d * n) (thm2RoabpWidth W L d) (2 * d) + 1)
            (d ^ 2 * (H.card - 1) + 1))) ≤ Fintype.card F),
      ∃ M : Fin n → Matrix (Fin d) (Fin d) F, IsUnit (evalNCPolyAlg M A.evalFormal)
  -- `Theorem 2` (`d = 0` Corollary):
  thm2_deg_zero :
    ∀ (F : Type) [Field F] {n : Nat} (p : NCPoly F n)
      (_hdeg : ∀ w : NCMonomial n, 0 < w.length → p.coeff w = 0) (_hp : p ≠ 0),
      IsUnit (evalNCPolyAlg (fun _ : Fin n => (0 : Matrix (Fin 1) (Fin 1) F)) p)
  -- `Lemma 16` (`|EvalPts| > d`, all `i ∈ Finset.range (d + 1)`):
  lem16_homog_extraction :
    ∀ (F : Type) [Field F] [DecidableEq F] {n k d : Nat} (p : NCPoly F n)
      (_hp : ∀ w : NCMonomial n, d < w.length → p.coeff w = 0)
      (EvalPts : Finset F) (_hPts : d < EvalPts.card)
      (M : Fin n → Matrix (Fin k) (Fin k) F)
      (_htrace : ∀ t ∈ EvalPts, (evalNCPolyAlg (fun i => t • M i) p).trace = 0),
      ∀ i ∈ Finset.range (d + 1), (evalNCPolyAlg M (homogComp i p)).trace = 0
  -- `Lemma 17` (Orbit-Trace Sum and Word-Indicator Extraction):
  lem17_orbit_trace :
    ∀ (F : Type) [Field F] {n d : Nat} (hd : 0 < d) (p : NCPoly F n)
      (_hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0),
      (∀ (k : Nat) (M : Fin n → Matrix (Fin k) (Fin k) F),
        (d : F) * (evalNCPolyAlg M p).trace =
          (evalNCPolyAlg M (cyclicSymm d hd p)).trace) ∧
      (∀ u₀ : Fin d → Fin n,
        (evalNCPolyAlg (cycleDiagMat (fun idx : Fin (d * n) =>
          if ∃ j : Fin d, idx.val = j.val * n + (u₀ j).val then (1 : F) else 0)) p).trace =
          (cyclicSymm d hd p).coeff (freeMonoidOfFn u₀))
  -- `Corollary 18` (`1 ≤ d`, `ringChar F = 0 ∨ d < ringChar F`):
  cor18_char_guard :
    ∀ (F : Type) [Field F] {n d : Nat} (hd : 0 < d)
      (_hchar : ringChar F = 0 ∨ d < ringChar F)
      (p : NCPoly F n) (_hp : ∀ w : NCMonomial n, w.length ≠ d → p.coeff w = 0),
      (∀ (k : Nat), d ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
        (evalNCPolyAlg M p).trace = 0) ↔ cyclicSymm d hd p = 0
  -- `Theorem 5` (White-Box Trace-Image PIT + Complexity):
  thm5_whitebox :
    ∀ (F : Type) [Field F] [DecidableEq F] {n L W : Nat}
      (A : LayeredNCABP F n L W) (d : Nat)
      (_hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
      (_hchar : ringChar F = 0 ∨ d < ringChar F),
      (thm5WhiteBoxTest A d = true ↔
        ∀ (k : Nat), max d 1 ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
          (evalNCPolyAlg M A.evalFormal).trace = 0) ∧
      (let W_d := d * (((L + 1) * W) ^ 2)
       (thm5WhiteBoxTestCounted A d).ops ≤
         d * (6 * d * n * W_d ^ 3 + 2 * W_d ^ 2 + W_d + 1) + 1)
  -- `Theorem 5` (Black-Box Trace-Image PIT + Finite-Field Specialization):
  thm5_blackbox :
    ∀ (F : Type) [Field F] [DecidableEq F] {n L W : Nat}
      (A : LayeredNCABP F n L W) (d : Nat)
      (_hdeg : ∀ w : NCMonomial n, d < w.length → A.evalFormal.coeff w = 0)
      (_hchar : ringChar F = 0 ∨ d < ringChar F)
      (BasePts EvalPts : Finset F) (_hPts : d < EvalPts.card)
      (_hBase : ∀ m : Fin d,
        ggMaxDeg ((m.val + 1) * n) (thm5RoabpWidth W L (m.val + 1)) 1 < BasePts.card),
      (∀ (k : Nat), max d 1 ≤ k → ∀ (M : Fin n → Matrix (Fin k) (Fin k) F),
        (evalNCPolyAlg M A.evalFormal).trace = 0) ↔
        thm5BlackBoxTestPoints n L W d BasePts EvalPts A
  -- Cold-P2 `GF(2)` `|F| > d` Necessity Witness (`x₀ + x₀²`):
  gf2_lem16_witness :
    let f : NCPoly (ZMod 2) 1 := ncX 0 + ncX 0 * ncX 0
    Fintype.card (ZMod 2) = 2 ∧
    (∀ w : NCMonomial 1, 2 < w.length → f.coeff w = 0) ∧
    (∀ (k : Nat) (M : Fin 1 → Matrix (Fin k) (Fin k) (ZMod 2)) (t : ZMod 2),
      (evalNCPolyAlg (fun i => t • M i) f).trace = 0) ∧
    (evalNCPolyAlg (fun _ : Fin 1 => !![(1 : ZMod 2)]) (homogComp 1 f)).trace = 1
  -- Cold-P2 `GF(2)` Characteristic-Guard Refutation (`x₀ x₁ x₀ x₁`):
  gf2_cor18_witness :
    let g : NCPoly (ZMod 2) 2 := ncX 0 * ncX 1 * ncX 0 * ncX 1
    (∀ w : NCMonomial 2, w.length ≠ 4 → g.coeff w = 0) ∧
    cyclicSymm 4 (by decide) g = 0 ∧
    (evalNCPolyAlg (fun _ : Fin 2 => matE00 (ZMod 2)) g).trace = 1 ∧
    (evalNCPolyAlg (fun _ : Fin 2 => Matrix.of fun i j : Fin 4 =>
      if i.val = 0 ∧ j.val = 0 then (1 : ZMod 2) else 0) g).trace = 1
  -- Out-of-Scope `Corollary 20` (`d = 0` and `d = k = 1`) Counterexamples:
  cor20_counterexamples :
    (∀ (F : Type) [CommRing F] [Nontrivial F] (n : Nat),
      let f : NCPoly F n := 1
      f ≠ 0 ∧ ∀ (k : Nat) (M : Fin n → Matrix (Fin k) (Fin k) F) (z : Matrix (Fin k) (Fin k) F),
        z * evalNCPolyAlg M f - evalNCPolyAlg M f * z = 0) ∧
    (∀ (F : Type) [CommRing F] [Nontrivial F] {n : Nat} (hn : 0 < n),
      let f : NCPoly F n := ncX ⟨0, hn⟩
      f ≠ 0 ∧ ∀ (M : Fin n → Matrix (Fin 1) (Fin 1) F) (z : Matrix (Fin 1) (Fin 1) F),
        z * evalNCPolyAlg M f - evalNCPolyAlg M f * z = 0)

/-- **Master Theorem Assembly for `ACDM20` (`acdm20_noncomm_trace_pit_package`):**
Witnesses `ACDM20NoncommTracePITPackage` from `ACDM20InverseLinearABPRITCore`,
`ACDM20InvertibleImageTheorem`, and `ACDM20TraceImageTheorem` with zero incomplete placeholders. -/
theorem acdm20_noncomm_trace_pit_package : ACDM20NoncommTracePITPackage where
  thm1_whitebox := fun F _ _ _ _ A hv => acdm20_thm1_whitebox_pit A hv
  thm1_blackbox := fun F _ _ _ _ A hv hnz E hI hR => by
    obtain ⟨α, hα, k, hk, a, ha, hdef, hne⟩ := acdm20_thm1_blackbox_pit A hv hnz E hI hR
    exact ⟨α, hα, k, hk, a, ha, hdef, hne⟩
  claim13_power_series := fun F _ _ _ A α hα => acdm20_claim13_eval_nonzero_iff_wfa_nonzero A α hα
  thm2_invertible_image := fun F _ _ _ _ _ A d hd hdeg hnz B C hR hH hZ hT =>
    acdm20_thm2_invertible_image A d hd hdeg hnz B C hR hH hZ hT
  thm2_finite_field := fun F _ _ _ _ _ _ A d hd hdeg hnz hC =>
    acdm20_thm2_finite_field A d hd hdeg hnz hC
  thm2_deg_zero := fun F _ _ p hdeg hp => acdm20_thm2_deg_zero p hdeg hp
  lem16_homog_extraction := fun F _ _ _ _ _ p hp E hP M htr =>
    acdm20_lemma16_trace_zero_homog p hp E hP M htr
  lem17_orbit_trace := fun F _ _ _ hd p hp => by
    obtain ⟨h1, h2⟩ := acdm20_lemma17_orbit_trace_sum hd p hp
    exact ⟨h1, fun u₀ => h2 u₀⟩
  cor18_char_guard := fun F _ _ _ hd hc p hp =>
    acdm20_cor18_trace_zero_iff_cyclicSymm_zero hd hc p hp
  thm5_whitebox := fun F _ _ _ _ _ A d hdeg hc =>
    ⟨acdm20_thm5_whitebox A d hdeg hc, acdm20_thm5_whitebox_opCount_le A d⟩
  thm5_blackbox := fun F _ _ _ _ _ A d hdeg hc B E hP hB =>
    acdm20_thm5_blackbox A d hdeg hc B E hP hB
  gf2_lem16_witness := gf2_lemma16_counterexample
  gf2_cor18_witness := gf2_cor18_trace_counterexample
  cor20_counterexamples :=
    ⟨fun F _ _ n => cor20_deg_zero_counterexample F n,
     fun F _ _ _ hn => cor20_deg_one_one_by_one_counterexample F hn⟩

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- **Concrete `ZMod 2`, `ZMod 3`, `ZMod 5` Characteristic & Trace Witnesses:**
Demonstrates the sharp `ringChar F` threshold across `ZMod 2` (`Lemma 16` & `Cor 18` failures),
`ZMod 3` (`d = 2 < 3 = ringChar (ZMod 3)`), and `ZMod 5` (`d = 4 < 5 = ringChar (ZMod 5)`). -/
theorem acdm20_zmod_characteristic_witnesses :
    ringChar (ZMod 2) = 2 ∧
    ringChar (ZMod 3) = 3 ∧
    ringChar (ZMod 5) = 5 ∧
    ((2 : ZMod 3) ≠ 0) ∧
    ((4 : ZMod 5) ≠ 0) ∧
    (∀ {n : Nat} (p : NCPoly (ZMod 3) n),
      (∀ w, w.length ≠ 2 → p.coeff w = 0) →
      ((∀ (k : Nat), 2 ≤ k → ∀ M : Fin n → Matrix (Fin k) (Fin k) (ZMod 3),
          (evalNCPolyAlg M p).trace = 0) ↔ cyclicSymm 2 (by decide) p = 0)) ∧
    (∀ {n : Nat} (p : NCPoly (ZMod 5) n),
      (∀ w, w.length ≠ 4 → p.coeff w = 0) →
      ((∀ (k : Nat), 4 ≤ k → ∀ M : Fin n → Matrix (Fin k) (Fin k) (ZMod 5),
          (evalNCPolyAlg M p).trace = 0) ↔ cyclicSymm 4 (by decide) p = 0)) := by
  have hc2 : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  have hc3 : ringChar (ZMod 3) = 3 := ZMod.ringChar_zmod_n 3
  have hc5 : ringChar (ZMod 5) = 5 := ZMod.ringChar_zmod_n 5
  refine ⟨hc2, hc3, hc5,
    natCast_ne_zero_of_lt_char (ZMod 3) (by decide) (Or.inr (by rw [hc3]; decide)),
    natCast_ne_zero_of_lt_char (ZMod 5) (by decide) (Or.inr (by rw [hc5]; decide)),
    fun p hp => acdm20_cor18_trace_zero_iff_cyclicSymm_zero (by decide)
      (Or.inr (by rw [hc3]; decide)) p hp,
    fun p hp => acdm20_cor18_trace_zero_iff_cyclicSymm_zero (by decide)
      (Or.inr (by rw [hc5]; decide)) p hp⟩

/-- **Cross-Paper Bridge (`ACDM20` × `ACM24` Quasipolynomial RIT × Complexity Barriers):**
Packages `ACDM20NoncommTracePITPackage` (`Thms 1, 2, 5`) together with `ACM24` quasipolynomial
division-ring RIT (`acm24_quasipoly_rit_and_brent_mobius_capstone`) and the five complexity barriers
(`five_barriers_p_vs_np_and_vp_synthesis`). -/
theorem acdm20_to_acm24_and_barriers_bridge :
    ACDM20NoncommTracePITPackage ∧
    QuatDivAlg.HasAnisotropicNorm (-1 : ℚ) (-1 : ℚ) ∧
    (matE00 ℚ ≠ 0 ∧ matE11 ℚ ≠ 0 ∧ matE00 ℚ * matE11 ℚ = 0) ∧
    (¬ QuatDivAlg.HasAnisotropicNorm (-1 : ZMod 2) (-1 : ZMod 2)) ∧
    PNP.RazborovUnprovability.BoundedArithmeticBarrier := by
  exact ⟨acdm20_noncomm_trace_pit_package,
    acm24_quasipoly_rit_and_brent_mobius_capstone.{0, 0}.1,
    acm24_quasipoly_rit_and_brent_mobius_capstone.{0, 0}.2.1,
    acm24_quasipoly_rit_and_brent_mobius_capstone.{0, 0}.2.2.1,
    five_barriers_p_vs_np_and_vp_synthesis.1.2.2.2⟩

end PNP.ACDM20NoncommTracePITAtlas
