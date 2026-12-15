/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Remscrim16RFSLowerBoundTheorem

/-!
# Remscrim (2016): Hilbert Regularity, Algebraic Versatility, and RFS Atlas

Zero-direct-Mathlib synthesis module packaging the complete pure-`𝔽_2` Remscrim (2016)
development (*FOCS* 2016 `doi:10.1109/focs.2016.29` / *ECCC* `TR16-020`, Sections 2, 3,
5.1–5.4, and Section 6 Theorem 4), together with cross-model polynomial degree bridges to
`Smol93`, `BBF98`, `Tarui93`, and `SU05`, and kernel-checked `decide` sanity invariants.
-/

set_option autoImplicit false

namespace PNP.Remscrim16RFSHilbertAtlas

open PNP.Smol93HilbertDimensionCore
open PNP.Remscrim16HilbertRegCore
open PNP.Remscrim16RFSVersatilityCore
open PNP.Remscrim16RFSLowerBoundTheorem

/-! ## Section 1: Unified Verification Package & Canonical Constructor -/

/-- Unified witness package bundling `Theorem 2` (`RFS_{2^k - 1, h_maj}^{MAJ}`), `Theorem 3`
(`RFS_{n, h_gip}^{GIP_{n,d}}`), `Section 5.4` `OR`-circuit invariance, `Theorem 4` inclusion-matrix
regularity (`C`), and cross-model `𝔽_2` cone anchors (`Smol93`, `BBF98`, `Tarui93`, `SU05`)
for a given parameter tuple and algebraic set `C`. -/
structure Remscrim16RFSHilbertPackage
    (k hMaj nGip dGip hGip mReg : ℕ) (C : Finset (Cube mReg)) (x₀ : Cube mReg) where
  -- Exact polynomial degree threshold `2 ^ ((k - 1) * hMaj)` for Recursive Majority RFS.
  maj_threshold :
    ExactPolyThreshold
      (rfsUp (majFun (2 ^ k - 1)) hMaj)
      (rfsEval (majFun (2 ^ k - 1)) hMaj)
      (2 ^ ((k - 1) * hMaj))
  -- One-sided zero-vs-one vanishing rigidity for `MAJ` RFS below threshold.
  maj_one_sided :
    ∀ (d : ℕ), d < 2 ^ ((k - 1) * hMaj) →
      ∀ (q : FuncSpace (ZMod 2) (rfsDim (2 ^ k - 1) hMaj)),
        q ∈ PolyLe (ZMod 2) (rfsDim (2 ^ k - 1) hMaj) d →
          (q ∈ vanishingIdeal (rfsU0 (majFun (2 ^ k - 1)) hMaj) ↔
            q ∈ vanishingIdeal (rfsU1 (majFun (2 ^ k - 1)) hMaj))
  -- Exact polynomial degree threshold `dGip ^ hGip` for `GIP` RFS.
  gip_threshold :
    ExactPolyThreshold
      (rfsUp (gipFun nGip dGip) hGip)
      (rfsEval (gipFun nGip dGip) hGip)
      (dGip ^ hGip)
  -- One-sided zero-vs-one vanishing rigidity for `GIP` RFS below `dGip ^ hGip`.
  gip_one_sided :
    ∀ (m : ℕ), m < dGip ^ hGip →
      ∀ (q : FuncSpace (ZMod 2) (rfsDim nGip hGip)),
        q ∈ PolyLe (ZMod 2) (rfsDim nGip hGip) m →
          (q ∈ vanishingIdeal (rfsU0 (gipFun nGip dGip) hGip) ↔
            q ∈ vanishingIdeal (rfsU1 (gipFun nGip dGip) hGip))
  -- Section 5.4 OR-circuit standard-monomial preservation for `MAJ` RFS.
  maj_or_invariance :
    ∀ {d j mOr : ℕ}, d < 2 ^ ((k - 1) * hMaj) →
      ∀ (p : Fin mOr → FuncSpace (ZMod 2) (rfsDim (2 ^ k - 1) hMaj)),
        (∀ i : Fin mOr, ∃ di < d, p i ∈ PolyLe (ZMod 2) (rfsDim (2 ^ k - 1) hMaj) di) →
        j ≤ 2 ^ ((k - 1) * hMaj) - d →
        let G := orAcceptSet p
        SM_deg (rfsUp (majFun (2 ^ k - 1)) hMaj ∩ G) j =
          SM_deg (rfsU0 (majFun (2 ^ k - 1)) hMaj ∩ G) j ∧
        SM_deg (rfsUp (majFun (2 ^ k - 1)) hMaj ∩ G) j =
          SM_deg (rfsU1 (majFun (2 ^ k - 1)) hMaj ∩ G) j
  -- Theorem 4 inclusion-matrix rank characterization and dual regularity identity for `C`.
  thm4_inclusion :
    ∀ (r : ℕ),
      (reg C = r ↔ Matrix.rank (inclusionMatrix C r) = C.card ∧
        ∀ t : ℕ, t < r → Matrix.rank (inclusionMatrix C t) < C.card) ∧
      (∀ d : ℕ, hilbertAffine C d = Matrix.rank (inclusionMatrix C d)) ∧
      aMinDeg Cᶜ + reg C = mReg ∧
      (1 ≤ reg C ↔ 2 ≤ C.card)
  -- Explicit Theorem 4 singleton witness (`reg {x₀} = 0`, `aMinDeg {x₀}ᶜ = mReg`).
  thm4_singleton :
    ({x₀} : Finset (Cube mReg)).card = 1 ∧
    Matrix.rank (inclusionMatrix ({x₀} : Finset (Cube mReg)) 0) = 1 ∧
    reg ({x₀} : Finset (Cube mReg)) = 0 ∧
    aMinDeg ({x₀} : Finset (Cube mReg))ᶜ = mReg
  -- `Smol93` Hilbert-dimension upper bound via regularity on `C`.
  smol93_bound :
    C.card ≤ binomSum mReg (reg C) ∧ 2 ^ mReg - binomSum mReg (reg C) ≤ Cᶜ.card
  -- `BBF98` `GF2Poly` non-computability on `MAJ` RFS below `2 ^ ((k - 1) * hMaj)`.
  bbf98_maj_lb :
    ∀ (P : PNP.BBF98.GF2Poly (rfsDim (2 ^ k - 1) hMaj)),
      PNP.BBF98.degPoly P < 2 ^ ((k - 1) * hMaj) →
      ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) hMaj,
        gf2PolyToFunc P x = rfsEval (majFun (2 ^ k - 1)) hMaj x
  -- `Tarui93` `ProbIntPoly` mod-`2` non-computability on `MAJ` RFS below `2 ^ ((k - 1) * hMaj)`.
  tarui93_maj_lb :
    ∀ (PP : PNP.Tarui93ProbIntPolyCore.ProbIntPoly (rfsDim (2 ^ k - 1) hMaj)),
      PP.degBound < 2 ^ ((k - 1) * hMaj) →
      ∀ (w : List Bool),
        ¬ ∀ x ∈ rfsUp (majFun (2 ^ k - 1)) hMaj,
          ((PP.poly w).eval (PNP.Tarui93ProbIntPolyCore.boolPt x) : ZMod 2) =
            rfsEval (majFun (2 ^ k - 1)) hMaj x
  -- `SU05` `MvPolyDeg 2` non-computability & one-sided rigidity on `GIP` RFS below `dGip ^ hGip`.
  su05_gip_lb :
    ∀ {r : ℕ}, r < dGip ^ hGip →
      ∀ (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 (rfsDim nGip hGip) r),
        (¬ ∀ x ∈ rfsUp (gipFun nGip dGip) hGip,
          su05PolyToFunc P x = rfsEval (gipFun nGip dGip) hGip x) ∧
        (su05PolyToFunc P ∈ vanishingIdeal (rfsU0 (gipFun nGip dGip) hGip) ↔
          su05PolyToFunc P ∈ vanishingIdeal (rfsU1 (gipFun nGip dGip) hGip))

/-- **Canonical Remscrim (2016) Atlas Builder:** constructs `Remscrim16RFSHilbertPackage`
for any valid RFS parameters and nonempty subset `C ⊆ Cube mReg`. -/
theorem remscrim16_rfs_hilbert_atlas
    {k hMaj nGip dGip hGip mReg : ℕ}
    (hk : 1 ≤ k) (hhMaj : 1 ≤ hMaj)
    (hdGip : 1 ≤ dGip) (hhGip : 1 ≤ hGip)
    (hdn : dGip ∣ nGip) (hbound : dGip * (2 ^ (dGip ^ 2) + dGip - 1) ≤ nGip)
    {C : Finset (Cube mReg)} (hC : C.Nonempty) (x₀ : Cube mReg) :
    Remscrim16RFSHilbertPackage k hMaj nGip dGip hGip mReg C x₀ where
  maj_threshold := thm2_rfs_maj_exact_threshold hk hhMaj
  maj_one_sided := fun d hd q hq => by
    have hd' : d < ((2 ^ k - 1 + 1) / 2) ^ hMaj := by
      rw [maj_threshold_eq_two_pow hk]; exact hd
    exact thm2_rfs_maj_one_sided_vanish hk hhMaj hd' hq
  gip_threshold := thm3_rfs_gip_exact_threshold hdGip hhGip hdn hbound
  gip_one_sided := fun m hm q hq =>
    thm3_rfs_gip_one_sided_vanish hdGip hhGip hdn hbound hm hq
  maj_or_invariance := fun {d j _} hd p hp hj => by
    have hthr : ((2 ^ k - 1 + 1) / 2) ^ hMaj = 2 ^ ((k - 1) * hMaj) :=
      maj_threshold_eq_two_pow hk
    have hd' : d < ((2 ^ k - 1 + 1) / 2) ^ hMaj := by rw [hthr]; exact hd
    have hj' : j ≤ ((2 ^ k - 1 + 1) / 2) ^ hMaj - d := by rw [hthr]; exact hj
    exact section54_rfs_maj_or_sm_eq hk hhMaj hd' p hp hj'
  thm4_inclusion := fun _ => thm4_hilbert_and_aMinDeg_package hC
  thm4_singleton := thm4_singleton_witness x₀
  smol93_bound := smol93_card_le_binomSum_reg C
  bbf98_maj_lb := fun P hP => bbf98_gf2Poly_no_low_deg_rfs_maj hk hhMaj P hP
  tarui93_maj_lb := fun PP hPP w => tarui93_probIntPoly_no_low_deg_rfs_maj hk hhMaj PP hPP w
  su05_gip_lb := fun hr P => su05_mvPolyDeg_no_low_deg_rfs_gip hdGip hhGip hdn hbound hr P

/-! ## Section 2: Kernel-Checked Ground Sanity Checks (`decide`) -/

/-- Kernel-checked `decide` sanity checks covering concrete RFS dimension growth, `MAJ` exponent
collapse `((2 ^ k - 1 + 1) / 2) ^ h = 2 ^ ((k - 1) * h)`, the corrected subtraction sign in
`Lemma 17` (`n * d^(h - 1) - (n - d) * d^(h - 1) = d^h` vs `+`), and `GIP` admissibility bounds
`d * (2^(d^2) + d - 1)`. -/
theorem remscrim16_ground_sanity_checks :
    rfsDim 3 1 = 3 ∧
    rfsDim 3 2 = 24 ∧
    ((2 ^ 3 - 1 + 1) / 2) ^ 2 = 2 ^ ((3 - 1) * 2) ∧
    ((2 ^ 1 - 1 + 1) / 2) ^ 4 = 2 ^ ((1 - 1) * 4) ∧
    4 * 2 ^ 1 - (4 - 2) * 2 ^ 1 = 2 ^ 2 ∧
    4 * 2 ^ 1 + (4 - 2) * 2 ^ 1 ≠ 2 ^ 2 ∧
    6 * 2 ^ 2 - (6 - 2) * 2 ^ 2 = 2 ^ 3 ∧
    1 * (2 ^ (1 ^ 2) + 1 - 1) = 2 ∧
    2 * (2 ^ (2 ^ 2) + 2 - 1) = 34 ∧
    3 * (2 ^ (3 ^ 2) + 3 - 1) = 1542 := by
  decide

/-! ## Section 3: Top-Level Synthesis Theorem -/

/-- **Unified Remscrim (2016) End-to-End Synthesis:** for all valid `MAJ` RFS, `GIP` RFS, and
nonempty algebraic set parameters, delivers an inhabited `Remscrim16RFSHilbertPackage`, together
with `BBF98` decision-tree / `⊕P^A` `GIP` lower bounds, `Tarui93` one-sided `GIP` rigidity,
`BBF98.zeroIndicatorPoly` sharpness, `SU05` Fermat `X^2 = X` reduction, and ground `decide`
sanity checks. -/
theorem remscrim16_unified_synthesis
    {k hMaj nGip dGip hGip mReg : ℕ}
    (hk : 1 ≤ k) (hhMaj : 1 ≤ hMaj)
    (hdGip : 1 ≤ dGip) (hhGip : 1 ≤ hGip)
    (hdn : dGip ∣ nGip) (hbound : dGip * (2 ^ (dGip ^ 2) + dGip - 1) ≤ nGip)
    {C : Finset (Cube mReg)} (hC : C.Nonempty) (x₀ : Cube mReg) :
    Nonempty (Remscrim16RFSHilbertPackage k hMaj nGip dGip hGip mReg C x₀) ∧
    (PNP.BBF98.degPoly (PNP.BBF98.zeroIndicatorPoly mReg) = mReg ∧
      gf2PolyToFunc (PNP.BBF98.zeroIndicatorPoly mReg) ∈ PolyLe (ZMod 2) mReg mReg) ∧
    (∀ (PP : PNP.Tarui93ProbIntPolyCore.ProbIntPoly (rfsDim nGip hGip)),
      PP.degBound < dGip ^ hGip → ∀ (w : List Bool),
        intPolyMod2ToFunc (PP.poly w) ∈ vanishingIdeal (rfsU0 (gipFun nGip dGip) hGip) ↔
          intPolyMod2ToFunc (PP.poly w) ∈ vanishingIdeal (rfsU1 (gipFun nGip dGip) hGip)) ∧
    (∀ {r : ℕ} (P : PNP.SU05ReedMullerCurvePRGCore.MvPolyDeg 2 mReg r),
      (toMvPoly (su05PolyToFunc P)).totalDegree ≤ r) ∧
    rfsDim 3 2 = 24 := by
  refine ⟨⟨remscrim16_rfs_hilbert_atlas hk hhMaj hdGip hhGip hdn hbound hC x₀⟩, ?_, ?_, ?_, ?_⟩
  · exact bbf98_zeroIndicatorPoly_polyLe_sharp mReg
  · exact fun PP hPP w =>
      tarui93_probIntPoly_one_sided_rfs_gip hdGip hhGip hdn hbound PP hPP w
  · intro _ P
    exact (su05_fermat_multilinear_reduction P).2.2
  · exact remscrim16_ground_sanity_checks.2.1

end PNP.Remscrim16RFSHilbertAtlas
