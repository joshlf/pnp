/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BG21AlgIndepShiftCore
import PNP.BG21AnyOrderROABPOrbitTheorem
import PNP.FGS18ConeClosedTransferMatrixTheorem
import PNP.SV15GeneratorAndJustificationCore
import PNP.CommROABPFiniteDiffOperatorCore
import PNP.ROABPAndEvalDimensionCore
import PNP.SchwartzZippelAndPITCore
import PNP.FGS18LogVariateBlackboxPITAtlas
import PNP.PartialDerivCommROABPAtlas
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis
import PNP.HL25DecisionTreeAndSmallBiasBarrier

/-!
# Any-Order ROABP Affine-Orbit Hitting Set & Barriers Atlas (`BG21`)

This integration atlas unifies the complete formalization of **Vishwas Bhargava and Sumanta
Ghosh**, *"Improved Hitting Set for Orbit of ROABPs"* (`ECCC TR21-062`; *APPROX/RANDOM 2021*,
LIPIcs Vol. 207, pp. 30:1–30:23, `doi:10.4230/LIPIcs.APPROX/RANDOM.2021.30`; *Comput. Complex.*
2022, `doi:10.1007/s00037-022-00230-9`), strictly for `Secs 2–4 / Thm 1.1`, and bridges every
result directly into `PNP`'s algebraic PIT, `Type 0` clocked complexity, natural-proof,
algebrization, and bounded-arithmetic infrastructure. It imports **zero** Mathlib modules
directly (`PNP.*` only), keeps all core, anchor, constructive `Type 0` polynomial-time, and
barrier theorems Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to a single capstone theorem.

## Four-Section Architecture

1. **Section 1 — Kernel `decide` Sharpness & Errata Refutations:**
   - Kernel-decidable checks (`bg21_concrete_sharpness_decide`) verifying the tightened
     `w`-cone hitting-set exponent `bg21HittingSetParam`, swapped binomial transfer orientation,
     and `ceMatrix` `(0, 0)` counterexample evaluation over `ZMod 2`, `ZMod 3`, and `ZMod 5`.
   - Unified theorem `bg21_all_refutations_and_sharpness` assembling all four mandatory structural
     fixes (`p. 13` binomial orientation, `p. 16` Hasse vs iterated partial derivative, `Lemma 4.1`
     matrix-factorization refutation, and `ZMod 2` characteristic-guard sharpness).
2. **Section 2 — Complete `BG21` Core Package & Literature Anchor Bridges:**
   - Packages every section 2–4 theorem (`Lemma 3.1`, `Obs. 2.1`, `Lemmas 2.2, 2.12, 2.13,
     3.2, 3.3, 4.1, 4.2`, `Corollary 4.3`, and `Theorem 1.1` in polynomial, `AlgCircuit`,
     `HasFieldSizeGt`, commutative-ROABP, and diagonal-ROABP forms) inside
     `BG21AnyOrderOrbitPITPackage`, anchored to `FGS18LogVariatePITPackage`,
     `BT24CommROABPPackage`, `SV15`, and `ROABP.toAlgCircuit_spec`.
3. **Section 3 — Constructive `Type 0` Clocked `BMPolyTimeFn` Deciders & Peano-Free Barriers:**
   - Pure `Type 0` clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` deciders for
     `ceMatrix` factorization mismatch (`ceMatrixDiffBitWord`) and `w`-cone grid containment
     (`wConeCoverBitWord`), unified with all Peano-free separation and barrier pillars.
4. **Section 4 — Isolated Peano-Consistent Capstone (`bg21_any_order_orbit_grand_capstone`):**
   - Sole declaration in the `BG21` suite assuming
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.BG21AnyOrderROABPOrbitAtlas

open PNP.FGS18ConeSizeExtractionCore
open PNP.FGS18ConeClosedTransferMatrixTheorem
open PNP.SV15GeneratorAndJustificationCore
open PNP.SchwartzZippelPIT
open PNP.BG21AlgIndepShiftCore
open PNP.BG21AnyOrderROABPOrbitTheorem
open PNP.CommROABPFiniteDiffOperatorCore
open PNP.ROABPAndEvalDimension

/-! ## Section 1: Kernel `decide` Sharpness & Structural Refutations -/

section KernelSharpnessAndRefutations

/-- Concrete `Nat` cone-size helper `(a + 1) * (b + 1)` on two coordinates. -/
def natConeSize2 (a b : Nat) : Nat :=
  (a + 1) * (b + 1)

/-- Modular `(0, 0)` value of `ceMatrix (ZMod p)` at `(x₀, x₁)`, i.e. `(1 + x₀ * x₁) % p`. -/
def ceMatrixZeroZeroMod (p x₀ x₁ : Nat) : Nat :=
  (1 + x₀ * x₁) % p

/-- Kernel-decidable concrete witness checks verifying `bg21HittingSetParam` tightening vs
printed `w^2` / `2 d log w`, binomial `choose 2 1 = 2 ≠ 0 = choose 1 2`, and the `ceMatrix`
`(0, 0)` mismatch `(1 + 1 * 1) % p ≠ 1` across `p ∈ {2, 3, 5}`. -/
theorem bg21_concrete_sharpness_decide :
    (bg21HittingSetParam 100 8 3 = 11 ∧ bg21HittingSetParam 100 8 3 < 8 ^ 2) ∧
    (bg21HittingSetParam 100 16 1 = 9 ∧ bg21HittingSetParam 100 16 1 < 16 ^ 2) ∧
    (Nat.choose 2 1 = 2 ∧ Nat.choose 1 2 = 0 ∧ Nat.choose 2 1 % 2 = 0) ∧
    (ceMatrixZeroZeroMod 2 1 1 = 0 ∧ ceMatrixZeroZeroMod 2 1 1 ≠ 1) ∧
    (ceMatrixZeroZeroMod 3 1 1 = 2 ∧ ceMatrixZeroZeroMod 3 1 1 ≠ 1) ∧
    (ceMatrixZeroZeroMod 5 1 1 = 2 ∧ ceMatrixZeroZeroMod 5 1 1 ≠ 1) := by
  decide

/-- Unified collection of all concrete structural refutations and characteristic/index sharpness
witnesses for `BG21`. -/
theorem bg21_all_refutations_and_sharpness :
    type_of% @bg21_concrete_sharpness_decide ∧
    type_of% @bg21_p13_printed_transfer_orientation_refuted ∧
    type_of% @bg21_p16_hasse_vs_pderiv_witness ∧
    type_of% @bg21_matrix_factorization_refuted ∧
    type_of% @bg21_char_guard_sharpness_zmod2 :=
  ⟨bg21_concrete_sharpness_decide,
   bg21_p13_printed_transfer_orientation_refuted,
   bg21_p16_hasse_vs_pderiv_witness,
   bg21_matrix_factorization_refuted,
   bg21_char_guard_sharpness_zmod2⟩

end KernelSharpnessAndRefutations

/-! ## Section 2: Complete `BG21` Core Package & Literature Anchor Bridges -/

section CorePackageAndAnchors

/-- Complete theorem bundle capturing `BG21` Sections 2–4 and `Theorem 1.1` across
`BG21AlgIndepShiftCore` and `BG21AnyOrderROABPOrbitTheorem`. -/
structure BG21AnyOrderOrbitPITPackage : Prop where
  lem3_1_transfer : type_of% @lemma3_1_transferMat_det_ne_zero.{0}
  obs2_1_cone_deg : type_of% @observation2_1_cone_deg_support_bound
  lem2_2_deglex_least : type_of% @lemma2_2_unique_degLex_least_basis.{0}
  hom_trunc_linear : type_of% @homTrunc_aeval_linear.{0}
  lem2_13_affine_indep : type_of% @lemma2_13_affineForms_algIndep.{0}
  lem2_12_sv_ring : type_of% @lemma2_12_sv_nonzero_over_ring.{0}
  lem3_2_alg_shift : type_of% @lemma3_2_algIndep_shift_coneClosed.{0, 0}
  lem3_3_total_shift : type_of% @lemma3_3_totalDegIndep_shift_coneClosed.{0}
  split_rank_any_order : type_of% @hasAnyOrderROABPWidth_implies_splitRank
  lem4_1_w_cone : type_of% @lemma4_1_anyOrderROABP_w_cone_concentration
  lem4_2_affine_sv : type_of% @lemma4_2_affine_sv_algIndep
  cor4_3_sv_w_cone : type_of% @corollary4_3_affine_sv_w_cone_concentration
  thm1_1_poly : type_of% @theorem1_1_anyOrderROABP_orbit_hitting_set
  thm1_1_alg_circuit : type_of% @theorem1_1_hittingSet_algCircuit
  thm1_1_field_size : type_of% @theorem1_1_of_hasFieldSizeGt
  thm1_1_comm_orbit : type_of% @theorem1_1_commROABP_orbit_hitting_set
  thm1_1_diag_orbit : type_of% @theorem1_1_diagROABP_orbit_hitting_set
  param_tightening : type_of% @bg21HittingSetParam_le_tight_and_paper

/-- Constructive instantiation of `BG21AnyOrderOrbitPITPackage`. -/
theorem bg21_any_order_roabp_orbit_atlas : BG21AnyOrderOrbitPITPackage where
  lem3_1_transfer := @lemma3_1_transferMat_det_ne_zero.{0}
  obs2_1_cone_deg := @observation2_1_cone_deg_support_bound
  lem2_2_deglex_least := @lemma2_2_unique_degLex_least_basis.{0}
  hom_trunc_linear := @homTrunc_aeval_linear.{0}
  lem2_13_affine_indep := @lemma2_13_affineForms_algIndep.{0}
  lem2_12_sv_ring := @lemma2_12_sv_nonzero_over_ring.{0}
  lem3_2_alg_shift := @lemma3_2_algIndep_shift_coneClosed.{0, 0}
  lem3_3_total_shift := @lemma3_3_totalDegIndep_shift_coneClosed.{0}
  split_rank_any_order := @hasAnyOrderROABPWidth_implies_splitRank
  lem4_1_w_cone := @lemma4_1_anyOrderROABP_w_cone_concentration
  lem4_2_affine_sv := @lemma4_2_affine_sv_algIndep
  cor4_3_sv_w_cone := @corollary4_3_affine_sv_w_cone_concentration
  thm1_1_poly := @theorem1_1_anyOrderROABP_orbit_hitting_set
  thm1_1_alg_circuit := @theorem1_1_hittingSet_algCircuit
  thm1_1_field_size := @theorem1_1_of_hasFieldSizeGt
  thm1_1_comm_orbit := @theorem1_1_commROABP_orbit_hitting_set
  thm1_1_diag_orbit := @theorem1_1_diagROABP_orbit_hitting_set
  param_tightening := @bg21HittingSetParam_le_tight_and_paper

/-- Anchor bridge uniting `BG21` (`BG21AnyOrderOrbitPITPackage`) with `FGS18` log-variate
blackbox PIT (`FGS18LogVariateBlackboxPITAtlas`) and `BT24` commutative/diagonal ROABPs
(`PartialDerivCommROABPAtlas`). -/
theorem bg21_fgs18_and_bt24_anchor_bridge :
    BG21AnyOrderOrbitPITPackage ∧
    PNP.FGS18LogVariateBlackboxPITAtlas.FGS18LogVariatePITPackage ∧
    PNP.PartialDerivCommROABPAtlas.BT24CommROABPPackage :=
  ⟨bg21_any_order_roabp_orbit_atlas,
   PNP.FGS18LogVariateBlackboxPITAtlas.fgs18_log_variate_pit_grand_atlas,
   PNP.PartialDerivCommROABPAtlas.bt24_comm_roabp_atlas⟩

/-- Anchor bridge connecting `BG21` `Theorem 1.1` directly to `SV15` hitting sets
(`sv15_hsg_nonzero_of_evalSV_ne_zero`, `card_svHittingSet_le`), `ROABP.toAlgCircuit_spec`,
`HasCommROABPWidth.toAnyOrder`, and `HasDiagROABPWidth.asCommROABPWidth`. -/
theorem bg21_sv15_and_roabp_anchor_bridge :
    type_of% @theorem1_1_hittingSet_algCircuit ∧
    type_of% @sv15_hsg_nonzero_of_evalSV_ne_zero ∧
    type_of% @card_svHittingSet_le ∧
    type_of% @ROABP.toAlgCircuit_spec ∧
    type_of% @HasCommROABPWidth.toAnyOrder ∧
    type_of% @HasDiagROABPWidth.asCommROABPWidth :=
  ⟨@theorem1_1_hittingSet_algCircuit,
   @sv15_hsg_nonzero_of_evalSV_ne_zero,
   @card_svHittingSet_le,
   @ROABP.toAlgCircuit_spec,
   @HasCommROABPWidth.toAnyOrder,
   @HasDiagROABPWidth.asCommROABPWidth⟩

end CorePackageAndAnchors

/-! ## Section 3: Constructive `Type 0` Clocked `BMPolyTimeFn` Deciders & Peano-Free Barriers -/

section Type0AndBarriers

private def wordBitWindow : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitWindow k w.tail

private theorem core_wordBitWindow (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitWindow k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ _ ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitBool (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitWindow k w == [true]

private theorem core_wordBitBool (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitBool k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitWindow k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitBool idx w then bitTreeEval leaf (idx + 1) r (2 * acc + 1) w
      else bitTreeEval leaf (idx + 1) r (2 * acc) w

private theorem core_bitTreeEval (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [bitTreeEval leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitBool idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [bitTreeEval]
          cases wordBitBool idx w <;> rfl

private def ceMatrixDiffLeafBool (acc : Nat) : Bool :=
  let x0 : Nat := (acc / 2) % 2
  let x1 : Nat := acc % 2
  decide (ceMatrixZeroZeroMod 2 x0 x1 ≠ 1)

private def wConeCoverLeafBool (acc : Nat) : Bool :=
  let a : Nat := acc / 4
  let b : Nat := acc % 4
  decide (natConeSize2 a b ≤ 2)

/-- Constructive `Type 0` Boolean decider on `Word` detecting the `ZMod 2` `(0, 0)` mismatch of
`ceMatrix` at `2`-bit input `[x0, x1]`. -/
def ceMatrixDiffBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval ceMatrixDiffLeafBool 0 2 0 w

/-- Constructive `Type 0` Boolean decider on `Word` deciding whether `(a, b) ∈ {0..3}^2` encoded
in `4` bits satisfies the `w = 2` cone bound `natConeSize2 a b ≤ 2`. -/
def wConeCoverBitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval wConeCoverLeafBool 0 4 0 w

/-- Exhaustive kernel-verified agreement of `ceMatrixDiffBitWord` and `wConeCoverBitWord` with
their arithmetic specifications across all `2`-bit and `4`-bit Boolean inputs. -/
theorem bg21_type0_words_exact :
    (∀ x0 x1 : Bool,
      ceMatrixDiffBitWord [x0, x1] =
        decide (ceMatrixZeroZeroMod 2 (if x0 then 1 else 0) (if x1 then 1 else 0) ≠ 1)) ∧
    (∀ a1 a0 b1 b0 : Bool,
      wConeCoverBitWord [a1, a0, b1, b0] =
        decide (natConeSize2 ((if a1 then 2 else 0) + (if a0 then 1 else 0))
          ((if b1 then 2 else 0) + (if b0 then 1 else 0)) ≤ 2)) := by
  refine ⟨fun x0 x1 => ?_, fun a1 a0 b1 b0 => ?_⟩
  · cases x0 <;> cases x1 <;> decide
  · cases a1 <;> cases a0 <;> cases b1 <;> cases b0 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`ceMatrixDiffBitWord` and `wConeCoverBitWord`. -/
theorem bg21_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ceMatrixDiffBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [ceMatrixDiffBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [ceMatrixDiffBitWord w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wConeCoverBitWord w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [wConeCoverBitWord w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [wConeCoverBitWord w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [ceMatrixDiffBitWord w]) :=
    core_bitTreeEval ceMatrixDiffLeafBool 0 2 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wConeCoverBitWord w]) :=
    core_bitTreeEval wConeCoverLeafBool 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `BG21` + Literature Anchors + `Type 0` + Peano-Free Barriers:**
Unites `BG21AnyOrderOrbitPITPackage`, all concrete refutation and sharpness witnesses, literature
anchor bridges (`FGS18`, `BT24`, `SV15`, `ROABP`), constructive `Type 0` clocked deciders,
`HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`, algebrization, Boolean/algebraic
natural proofs, Pich's `VTC⁰`/`VNC¹` unprovability, and choice-free constructive separations
without assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem bg21_peano_free_pit_and_barriers_bridge :
    BG21AnyOrderOrbitPITPackage ∧
    type_of% @bg21_all_refutations_and_sharpness ∧
    type_of% @bg21_fgs18_and_bt24_anchor_bridge ∧
    type_of% @bg21_sv15_and_roabp_anchor_bridge ∧
    type_of% @bg21_type0_words_exact ∧
    type_of% @bg21_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨bg21_any_order_roabp_orbit_atlas,
   bg21_all_refutations_and_sharpness,
   bg21_fgs18_and_bt24_anchor_bridge,
   bg21_sv15_and_roabp_anchor_bridge,
   bg21_type0_words_exact,
   bg21_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Type0AndBarriers

/-! ## Section 4: Isolated Peano-Consistent Capstone -/

/-- **Isolated Peano-Consistent Capstone (`bg21_any_order_orbit_grand_capstone`):**
The **sole** theorem in the `BG21` formalization assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting the unconditional
`BG21AnyOrderOrbitPITPackage`, anchor bridges, `Type 0` clocked `BMPolyTimeFn` deciders, and
Peano-free barriers with `HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis` and
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem bg21_any_order_orbit_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    BG21AnyOrderOrbitPITPackage ∧
    type_of% @bg21_peano_free_pit_and_barriers_bridge ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨bg21_any_order_roabp_orbit_atlas,
   bg21_peano_free_pit_and_barriers_bridge,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.BG21AnyOrderROABPOrbitAtlas