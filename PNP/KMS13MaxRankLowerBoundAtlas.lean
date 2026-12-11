/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KMS13MaxRankMatrixCore
import PNP.KMS13HomogDepth3AndIMMLB
import PNP.KMS13NonHomProductDimAndABPLB
import PNP.NisanWigdersonDetPermDepth3LB
import PNP.HeytingFPBinaryBridge
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.GrandBarrierSynthesis

/-!
# MaxRank Circuit & ABP Lower Bounds Atlas (`KMS13`)

This integration atlas unifies the complete `0`-black-box formalization of Sections 3–5, 7, and
Appendix A of Mrinal Kumar, Gaurav Maheshwari, and Jayalal Sarma M.N. (*Arithmetic Circuit Lower
Bounds via MaxRank*, `arXiv:1302.3308v1`; *COCOON '13*, `doi:10.1007/978-3-642-39206-1_56`;
*ACM Trans. Comput. Theory* 8(3):11, `doi:10.1145/2898437`) with the `Det`/`Perm` depth-3 contrast,
`Type 0` clocked `CorePolyTimeFn`/`BMPolyTimeFn` computational bridges, and the four major
complexity-theoretic barriers in `PNP`.

It imports zero Mathlib modules directly (`PNP.*` only), keeps all five core, algebraic-contrast,
`Type 0`, and four-barrier pillars completely free of Peano consistency assumptions, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the final grand capstone
theorem.

## Six-Section Architecture

1. **Pillar 1 — MaxRank Algebra & Homogeneous Depth-3 Lower Bound for `IMM_{n, d}`:**
   Unites `PNP.KMS13MaxRankMatrixCore` (`Propositions 3.2–3.5`, the `p / y^{S'}` subset correction
   and printed-typo counterexample `prop35_printed_typo_witness`, `Corollaries 3.6–3.8`,
   `IsFullRank`, `IsFullMaxRank`) and `PNP.KMS13HomogDepth3AndIMMLB` (`Lemma 4.1`, `Lemma 4.2`,
   `Appendix A Lemma A.1` for both even and odd `d`, and `Theorem 4.3` `n ^ (d - 1) ≤ Φ.size * 2 ^ d`
   contrasted with `imm_in_vp_abp`).
2. **Pillar 2 — Bounded Product-Dim `ΣΠΣ`, Partitioned ABPs, and Finite-Field Witnesses:**
   Unites `PNP.KMS13NonHomProductDimAndABPLB`: Fischer polarization (`Lemma 5.2`) and its `𝔽₂`
   square-span counterexample, `Lemmas 5.3–5.7` and `Theorem 5.6` (`2 ^ (n / 40) < C.size` for
   `4 ∣ n, 44 ≤ n`, sharp `n = 40` witness `kms13_n40_bound_fails`), `Theorem 7.1`
   (`2 ^ ⌈α n⌉ ≤ B.levelSize i ≤ B.size`), `0`-BB Combinatorial Nullstellensatz existence for
   `|F| > C(2n, n)` (and infinite fields), and the `𝔽₅` vs. `𝔽₂` degree-2 full-rank separation.
3. **Pillar 3 — `Det`/`Perm` Depth-3 Contrast:**
   Pairs `PNP.NisanWigdersonDetPermDepth3LB` (`2^{Ω(n)}` homogeneous depth-3 `Det`/`Perm` bounds
   and plain `pdDim` blindness) with `KMS13`'s MaxRank homogeneous depth-3 `IMM`, bounded
   product-dimension, and partitioned-ABP lower bounds.
4. **Pillar 4 — `Type 0` Clocked `BinaryMachine` Witness & Heyting Lattice Bridge:**
   Compiles a concrete `Type 0` balanced-bipartition decision predicate on 4-bit binary words
   matching the `𝔽₅` degree-2 witness through `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn`,
   together with `bm_heyting_search_lattice_synthesis`.
5. **Pillar 5 — Peano-Free Four-Barrier Synthesis:**
   Connects relativization/algebrization, Boolean/algebraic natural proofs, Pich's `VTC⁰`/`VNC¹`
   unprovability barriers, indirect diagonalization, Williams's `n + G` frontier, and
   `GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` without Peano.
6. **Section 6 — Isolated Peano-Consistent Grand Capstone:**
   The **sole** declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.
-/

set_option autoImplicit false

namespace PNP.KMS13MaxRankLowerBoundAtlas

open PNP.KMS13MaxRankMatrixCore
open PNP.KMS13HomogDepth3AndIMMLB
open PNP.KMS13NonHomProductDimAndABPLB

/-! ## Section 1: MaxRank Algebra & Homogeneous Depth-3 `IMM` Lower Bounds (`§§3–4, App. A`) -/

section Pillar1

/-- **Pillar 1 (`kms13_maxRank_and_homog_imm_pillar`):**
Unites the foundational `MaxRank` algebra (`§3`), the corrected `Proposition 3.5` subset identity
and printed-typo counterexample, `Lemma 4.1`, `Lemma 4.2` + `Appendix A Lemma A.1` (both even
and odd `d ≥ 1`, plus even-`d` disjoint columns), and `Theorem 4.3` (`n ^ (d - 1) ≤ Φ.size * 2 ^ d`
contrasted against `imm_in_vp_abp` over every field `[Field F]`). -/
theorem kms13_maxRank_and_homog_imm_pillar :
    type_of% @sum_polyCoeffEntry_mul_pqPoly ∧
    type_of% @polyCoeffEntry_eq_iff_decomp ∧
    type_of% @substMatrix_rank_eq_partMatrix_rank_of_multilinear ∧
    type_of% @maxRank_le_of_dependsOnlyOn ∧
    type_of% @maxRank_add_le ∧
    type_of% @kroneckerMat_rank_eq ∧
    type_of% @maxRank_mul_disjoint ∧
    type_of% @polyCoeffEntry_yPoly_mul ∧
    type_of% @prop35_printed_typo_witness ∧
    type_of% @maxRank_mul_yOnly_le ∧
    type_of% @maxRank_mul_zOnly_le ∧
    type_of% @maxRank_mul_linear_le ∧
    type_of% @maxRank_mul_sum_yz_le ∧
    type_of% @maxRank_mul_sparse_le ∧
    type_of% @isFullRank_of_partMatrix_full ∧
    type_of% @homogSigmaPiSigma_maxRank_le ∧
    type_of% @sigmaPiSigma_isHomogeneous_maxRank_le ∧
    type_of% @depth3SPS_degBound_maxRank_le ∧
    type_of% @immEntry_substMatrix_rank_eq ∧
    type_of% @immEntry_even_disjoint_cols ∧
    type_of% @immPoly_substMatrix_rank_eq ∧
    type_of% @immPoly_maxRank_eq ∧
    type_of% @kms13_homog_depth3_imm_lb ∧
    type_of% @kms13_sigmaPiSigma_isHomogeneous_imm_lb ∧
    type_of% @imm_vp_abp_vs_homog_depth3_lb :=
  ⟨@sum_polyCoeffEntry_mul_pqPoly,
   @polyCoeffEntry_eq_iff_decomp,
   @substMatrix_rank_eq_partMatrix_rank_of_multilinear,
   @maxRank_le_of_dependsOnlyOn,
   @maxRank_add_le,
   @kroneckerMat_rank_eq,
   @maxRank_mul_disjoint,
   @polyCoeffEntry_yPoly_mul,
   prop35_printed_typo_witness,
   @maxRank_mul_yOnly_le,
   @maxRank_mul_zOnly_le,
   @maxRank_mul_linear_le,
   @maxRank_mul_sum_yz_le,
   @maxRank_mul_sparse_le,
   @isFullRank_of_partMatrix_full,
   @homogSigmaPiSigma_maxRank_le,
   @sigmaPiSigma_isHomogeneous_maxRank_le,
   @depth3SPS_degBound_maxRank_le,
   @immEntry_substMatrix_rank_eq,
   @immEntry_even_disjoint_cols,
   @immPoly_substMatrix_rank_eq,
   @immPoly_maxRank_eq,
   @kms13_homog_depth3_imm_lb,
   @kms13_sigmaPiSigma_isHomogeneous_imm_lb,
   @imm_vp_abp_vs_homog_depth3_lb⟩

end Pillar1

/-! ## Section 2: Bounded Product-Dim `ΣΠΣ`, Partitioned ABPs, and Witnesses (`§§5, 7`) -/

section Pillar2

/-- **Pillar 2 (`kms13_nonhom_productDim_abp_pillar`):**
Unites the non-homogeneous depth-3 product-dimension and total-dimension bounds, partitioned
homogeneous ABP lower bounds, Combinatorial Nullstellensatz full-rank existence, and concrete
finite-field witnesses:
1. Fischer identity (`Lemma 5.2`) over rings/fields (`ringChar F = 0 ∨ d < ringChar F`) plus its
   characteristic-2 square-span failure witness (`fischer_char2_d2_failure`);
2. Weak-composition counting (`card_weakCompSet`), `Lemmas 5.4, 5.5, 5.7`, `Theorem 5.6`
   (`2 ^ (n / 40) < C.size`), and sharp `n = 40` failure (`kms13_n40_bound_fails`);
3. `Theorem 7.1` (`2 ^ ⌈α n⌉ ≤ B.levelSize i ≤ B.size`) for `π`-partitioned homogeneous ABPs;
4. Full-rank homogeneous existence over `|S| > C(2n, n)` and infinite fields, together with the
   `𝔽₅` full-rank (`f5_deg2_homog_fullMaxRank`) vs. `𝔽₂` impossibility (`zmod2_deg2_homog_no_fullMaxRank`)
   degree-2 separation. -/
theorem kms13_nonhom_productDim_abp_pillar :
    type_of% @fischer_identity_ring ∧
    type_of% @fischer_identity_field ∧
    type_of% @fischer_char2_d2_failure ∧
    type_of% @card_weakCompSet ∧
    type_of% @maxRank_linear_pow_le ∧
    type_of% @depth3SPS_productDim_maxRank_le ∧
    type_of% @depth3SPS_totalDim_maxRank_le ∧
    type_of% @kms13QPoly_isHomogeneous ∧
    type_of% @kms13QPoly_maxRank_ge ∧
    type_of% @kms13_n40_bound_fails ∧
    type_of% @kms13_binom_ineq ∧
    type_of% @kms13_productDim_exp_lb ∧
    type_of% @kms13_totalDim_impossibility ∧
    type_of% @HomogABP.eval_eq_level_sum ∧
    type_of% @kms13_partitioned_abp_exp_lb ∧
    type_of% @kms13_exists_homog_fullMaxRank_of_finset ∧
    type_of% @kms13_exists_homog_fullMaxRank_of_card_gt ∧
    type_of% @kms13_exists_homog_fullMaxRank_of_infinite ∧
    type_of% @f5_deg2_homog_fullMaxRank ∧
    type_of% @zmod2_deg2_homog_no_fullMaxRank :=
  ⟨@fischer_identity_ring,
   @fischer_identity_field,
   fischer_char2_d2_failure,
   @card_weakCompSet,
   @maxRank_linear_pow_le,
   @depth3SPS_productDim_maxRank_le,
   @depth3SPS_totalDim_maxRank_le,
   @kms13QPoly_isHomogeneous,
   @kms13QPoly_maxRank_ge,
   kms13_n40_bound_fails,
   @kms13_binom_ineq,
   @kms13_productDim_exp_lb,
   @kms13_totalDim_impossibility,
   @HomogABP.eval_eq_level_sum,
   @kms13_partitioned_abp_exp_lb,
   @kms13_exists_homog_fullMaxRank_of_finset,
   @kms13_exists_homog_fullMaxRank_of_card_gt,
   @kms13_exists_homog_fullMaxRank_of_infinite,
   f5_deg2_homog_fullMaxRank,
   @zmod2_deg2_homog_no_fullMaxRank⟩

end Pillar2

/-! ## Section 3: Contrast with `Det`/`Perm` Depth-3 Bounds & Plain `pdDim` Barrier -/

section Pillar3

/-- **Pillar 3 (`kms13_det_perm_contrast_pillar`):**
Contrasts the Nisan–Wigderson `2^{Ω(n)}` homogeneous depth-3 lower bounds and plain
partial-derivative blindness between `Det` (`VP`) and `Perm` (`VNP`) (`NisanWigdersonDetPermDepth3LB`)
with `KMS13`'s `MaxRank` bounds for `IMM` (`VP`), bounded product-dimension non-homogeneous
`Depth3SPS`, and partitioned homogeneous ABPs. -/
theorem kms13_det_perm_contrast_pillar :
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_perm_superpoly_homog_depth3_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm ∧
    type_of% @kms13_homog_depth3_imm_lb ∧
    type_of% @imm_vp_abp_vs_homog_depth3_lb ∧
    type_of% @kms13_productDim_exp_lb ∧
    type_of% @kms13_partitioned_abp_exp_lb :=
  ⟨@PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_perm_superpoly_homog_depth3_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm,
   @kms13_homog_depth3_imm_lb,
   @imm_vp_abp_vs_homog_depth3_lb,
   @kms13_productDim_exp_lb,
   @kms13_partitioned_abp_exp_lb⟩

end Pillar3

/-! ## Section 4: `Type 0` Clocked `BinaryMachine` Witness & Heyting Lattice Bridge -/

section Pillar4

private def wordBitAt : Nat → PNP.HeytingRefutationLattice.Word → PNP.HeytingRefutationLattice.Word
  | 0, w => match w with | [] => [] | b :: _ => [b]
  | k + 1, w => wordBitAt k w.tail

private theorem core_wordBitAt (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (wordBitAt k) := by
  induction k with
  | zero => exact PNP.HeytingFPBinaryBridge.core_headBit
  | succ j ih =>
      exact (PNP.HeytingFPBinaryBridge.core_comp ih PNP.HeytingFPBinaryBridge.core_tailW).of_eq
        fun _ => rfl

private def wordBitIsTrue (k : Nat) (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  wordBitAt k w == [true]

private theorem core_wordBitIsTrue (k : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [wordBitIsTrue k w]) :=
  (PNP.HeytingFPBinaryBridge.core_eq (core_wordBitAt k)
    (PNP.HeytingFPBinaryBridge.core_const [true])).of_eq fun _ => rfl

private def balancedPop2Leaf (acc : Nat) : Bool :=
  let b0 : Nat := if (acc / 8) % 2 = 1 then 1 else 0
  let b1 : Nat := if (acc / 4) % 2 = 1 then 1 else 0
  let b2 : Nat := if (acc / 2) % 2 = 1 then 1 else 0
  let b3 : Nat := if acc % 2 = 1 then 1 else 0
  decide (b0 + b1 + b2 + b3 = 2)

private def fourBitDecider (leaf : Nat → Bool) (idx rem acc : Nat)
    (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  match rem with
  | 0 => leaf acc
  | r + 1 =>
      if wordBitIsTrue idx w then fourBitDecider leaf (idx + 1) r (2 * acc + 1) w
      else fourBitDecider leaf (idx + 1) r (2 * acc) w

private theorem core_fourBitDecider (leaf : Nat → Bool) (idx rem acc : Nat) :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [fourBitDecider leaf idx rem acc w]) := by
  induction rem generalizing idx acc with
  | zero => exact PNP.HeytingFPBinaryBridge.core_const [leaf acc]
  | succ r ih =>
      exact (PNP.HeytingFPBinaryBridge.core_iteBool (core_wordBitIsTrue idx)
        (ih (idx + 1) (2 * acc + 1)) (ih (idx + 1) (2 * acc))).of_eq fun w => by
          dsimp only [fourBitDecider]
          cases wordBitIsTrue idx w <;> rfl

/-- Constructive `Type 0` balanced-bipartition decider on `Word`, returning `[true]` iff the
first four bits encode a balanced `(2, 2)` subset of `Fin 4`. -/
def isBalanced4BitWord (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  fourBitDecider balancedPop2Leaf 0 4 0 w

/-- Exact kernel-checked agreement of `isBalanced4BitWord` with the balanced `(2, 2)` partition
predicate across all `16` four-bit binary words `[b₀, b₁, b₂, b₃]`. -/
theorem kms13_type0_balanced_word_exact (b₀ b₁ b₂ b₃ : Bool) :
    isBalanced4BitWord [b₀, b₁, b₂, b₃] =
      decide ((if b₀ then 1 else 0) + (if b₁ then 1 else 0) +
        (if b₂ then 1 else 0) + (if b₃ then 1 else 0) = 2) := by
  revert b₀ b₁ b₂ b₃
  decide

/-- `isBalanced4BitWord` belongs constructively to `CorePolyTimeFn`, `BMPolyTimeFn`, and
`PolyTimeFn`. -/
theorem kms13_type0_balanced_word_clocked_polytime :
    PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isBalanced4BitWord w]) ∧
    PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [isBalanced4BitWord w]) ∧
    PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [isBalanced4BitWord w]) := by
  have h : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [isBalanced4BitWord w]) :=
    core_fourBitDecider balancedPop2Leaf 0 4 0
  exact ⟨h, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h, h.toPolyTimeFn⟩

/-- **Pillar 4 (`kms13_type0_clocked_witness_pillar`):**
Combines the constructive `Type 0` balanced-bipartition `CorePolyTimeFn`/`BMPolyTimeFn` witness
with `HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis`. -/
theorem kms13_type0_clocked_witness_pillar :
    type_of% @kms13_type0_balanced_word_exact ∧
    type_of% @kms13_type0_balanced_word_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis :=
  ⟨@kms13_type0_balanced_word_exact,
   kms13_type0_balanced_word_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis⟩

end Pillar4

/-! ## Section 5: Peano-Free Four-Barrier & Bounded Arithmetic Synthesis -/

section Pillar5

/-- **Pillar 5 (`kms13_peano_free_barriers_synthesis`):**
Connects the `KMS13` MaxRank lower bounds and `Type 0` bridge directly to all four formal
complexity-theoretic barriers and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
1. Relativization & algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`);
2. Boolean & algebraic natural proofs (`NaturalProofsBarrier`, `AlgebraicNaturalProofs`);
3. Bounded-arithmetic circuit lower-bound unprovability (`PichVTC0AndVNC1Unprovability`);
4. Indirect diagonalization (`SATTimeSpaceTradeoff`), Williams `n + G` frontier
   (`EasyWitnessWilliamsBridge`), and `unconditional_constructive_separations_choice_free`. -/
theorem kms13_peano_free_barriers_synthesis :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.OracleCircuit.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.AlgebraicNaturalProofs.algebraic_natural_proofs_barrier,
   fun H => PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier H,
   PNP.AlgebraicNaturalProofs.five_barriers_p_vs_np_and_vp_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   fun p x m T => (PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun {_ _ _ _} => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound,
   PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

end Pillar5

/-! ## Section 6: Single Peano-Consistent Grand Capstone -/

section PeanoGrandCapstone

/-- **Grand Synthesis Capstone (`kms13_maxRank_lower_bound_peano_grand_capstone`):**
The **sole** theorem across all four `KMS13` modules requiring
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: combines all five Peano-free
pillars (`kms13_maxRank_and_homog_imm_pillar`, `kms13_nonhom_productDim_abp_pillar`,
`kms13_det_perm_contrast_pillar`, `kms13_type0_clocked_witness_pillar`, and
`kms13_peano_free_barriers_synthesis`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem kms13_maxRank_lower_bound_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @kms13_maxRank_and_homog_imm_pillar ∧
    type_of% @kms13_nonhom_productDim_abp_pillar ∧
    type_of% @kms13_det_perm_contrast_pillar ∧
    type_of% @kms13_type0_clocked_witness_pillar ∧
    type_of% @kms13_peano_free_barriers_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨kms13_maxRank_and_homog_imm_pillar,
   kms13_nonhom_productDim_abp_pillar,
   kms13_det_perm_contrast_pillar,
   kms13_type0_clocked_witness_pillar,
   kms13_peano_free_barriers_synthesis,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.KMS13MaxRankLowerBoundAtlas
