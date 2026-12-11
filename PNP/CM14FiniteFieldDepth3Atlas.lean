/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CM14AlonNogaAndLovaszShifts
import PNP.CM14FiniteFieldShiftPDCore
import PNP.CM14Depth3IMMNWLowerBound
import PNP.NisanWigdersonDetPermDepth3LB
import PNP.AlgebrizationBarrier
import PNP.MachineAlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.AlgebraicNaturalProofsBarrier
import PNP.SATTimeSpaceTradeoff
import PNP.EasyWitnessWilliamsBridge
import PNP.GrandBarrierSynthesis

/-!
# Finite-Field Unrestricted Depth-3 Lower Bounds & Complexity Barriers Atlas (`CM14`)

This integration atlas unifies the complete formalization of Suryajith Chillara and Partha
Mukhopadhyay (*On the Limits of Depth Reduction at Depth 3 Over Small Finite Fields*,
`arXiv:1401.0189v1`, *Inf. Comput.* 253(2):274–285, 2017, `doi:10.1016/j.ic.2017.04.007`,
Sections 3–6) with the surrounding `Det`/`Perm` depth-3 partial-derivative bounds and the four
major complexity-theoretic barriers in `PNP`. It imports zero Mathlib modules directly (`PNP.*`
only), keeps all core and barrier pillars Peano-free, and isolates
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to a single capstone theorem.

## Five-Section Architecture

1. **Section 1 — Finite-Field Covering & Derivative-Collapse Pillar (`cm14_covering_and_collapse_pillar`):**
   - Inductive Combinatorial Nullstellensatz (`alonNullstellensatz`, Theorem 7) and multilinear
     functional linear independence over `𝔽_q` (`monoFn_linearIndependent`, Lemma 9).
   - Downward-closed affine shift closure and `T_u(H_a) = H_{a+u}` (`shiftEquiv_map_vanishSubspace`,
     `downwardClosed_covering_dim_bound`) paired with the self-contained finite greedy pigeonhole
     covering bound `exists_shift_cover_log_free` (`|S| ≤ N * q ≤ 2 * N * q`).
   - Homogeneous linear-part rank (`gateLinRank`) low-rank/high-rank split with formal `∂^I` before
     `x^q = x` reduction (`low_rank_gate_pd_eval_dim_le`), exact uniform fiber counting
     (`affineEval_fiber_card`), `(n + 1)`-term binomial tail monotonicity (`binomial_tail_le_of_mul_le`),
     and uniform base-2 Lemma 8 (`cm14_depth3_error_set_lemma`, `cm14_downwardClosed_depth3_dim_le`).
2. **Section 2 — Explicit `IMM_{n,n}` & `0`-Padded `NW` Depth-3 Lower Bounds (`cm14_imm_nw_lower_bounds_pillar`):**
   - `immFamily_inVP` (`IMM ∈ VP` via `AlgBuilder`) and `cm14_imm_depth3_lb` (`2^{Ω(n log n)}`
     unrestricted `Depth3SPS` lower bound over every finite field `𝔽_q`, Theorem 2).
   - `nwFamily_inVNP` (`0`-padded `NW ∈ VNP` via `GaloisField 2 k` XOR/indicator circuits) and
     `cm14_nw_depth3_lb` (`2^{Ω(n log n)}` unrestricted `Depth3SPS` lower bound at dyadic sizes,
     Theorem 3).
   - `cm14_no_subexp_depth3_reduction` (`Corollary 3`: impossibility of `2^{o(n log n)}` depth-3
     reduction from `InVP F` over any fixed finite field `𝔽_q`), together with concrete finite
     witnesses (`cm14_e1_zmod3_rank_one_disjoint_witness`, `imm4_downwardSet_witness`,
     `nw4_gf4_downwardSet_witness`, `nw5_downwardSet_witness`).
3. **Section 3 — `Det`/`Perm` Depth-3 Contrast (`cm14_vs_nw_det_perm_contrast_pillar`):**
   - Pairs the characteristic-free `2^{Ω(n)}` homogeneous `ΣΠΣ` lower bounds for `Det` and `Perm`
     and the plain `pdDim` blindness barrier (`NisanWigdersonDetPermDepth3LB`) with the finite-field
     `2^{Ω(n log n)}` unrestricted `ΣΠΣ` separation (`CM14`).
4. **Section 4 — Peano-Free Four-Barrier & Algebraic Natural Proofs Synthesis (`cm14_peano_free_barriers_synthesis`):**
   - Unites relativization & algebrization (`AlgebrizationBarrier`, `MachineAlgebrizationBarrier`),
     Boolean & algebraic natural proofs (`NaturalProofsBarrier`, `AlgebraicNaturalProofsBarrier`),
     indirect diagonalization (`SATTimeSpaceTradeoff`), and Williams `CAPP`/`n + G` frontier
     (`EasyWitnessWilliamsBridge`) without any Peano consistency assumption.
5. **Section 5 — Single Peano-Consistent Grand Capstone (`cm14_finite_field_depth3_peano_grand_capstone`):**
   - The **sole** theorem assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`,
     combining Sections 1–4 with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

set_option autoImplicit false

namespace PNP.CM14FiniteFieldDepth3Atlas

open PNP.CM14AlonNogaAndLovaszShifts
open PNP.CM14FiniteFieldShiftPDCore
open PNP.CM14Depth3IMMNWLowerBound

/-! ## Section 1: Finite-Field Covering & Derivative-Collapse Pillar -/

section CoveringAndCollapse

/-- **Pillar 1 (`cm14_covering_and_collapse_pillar`):**
Unites the finite-field polynomial-method covering and derivative-collapse theorems across
`CM14AlonNogaAndLovaszShifts` and `CM14FiniteFieldShiftPDCore`:
1. Inductive Combinatorial Nullstellensatz (`alonNullstellensatz`) and multilinear functional
   independence (`monoFn_linearIndependent`);
2. Affine shift closure (`shiftEquiv_map_vanishSubspace`, `downwardClosed_covering_dim_bound`)
   and log-free greedy pigeonhole covering (`exists_shift_cover_log_free`);
3. Homogeneous linear-part rank split (`exists_linIndep_factors`, `low_rank_gate_pd_eval_dim_le`,
   `affineEval_fiber_card`, `binomial_tail_le_of_mul_le`, `cm14_badY_bound`);
4. Uniform Lemma 8 error-set collapse (`cm14_depth3_error_set_lemma`) and the downward-closed
   dimension ceiling (`cm14_downwardClosed_depth3_dim_le`). -/
theorem cm14_covering_and_collapse_pillar :
    type_of% @alonNullstellensatz ∧
    type_of% @monoFn_linearIndependent ∧
    type_of% @shiftEquiv_map_vanishSubspace ∧
    type_of% @downwardClosed_covering_dim_bound ∧
    type_of% @exists_shift_cover_log_free ∧
    type_of% @exists_linIndep_factors ∧
    type_of% @low_rank_gate_pd_eval_dim_le ∧
    type_of% @affineEval_fiber_card ∧
    type_of% @binomial_tail_le_of_mul_le ∧
    type_of% @cm14_badY_bound ∧
    type_of% @cm14_depth3_error_set_lemma ∧
    type_of% @cm14_downwardClosed_depth3_dim_le :=
  ⟨@alonNullstellensatz,
   @monoFn_linearIndependent,
   @shiftEquiv_map_vanishSubspace,
   @downwardClosed_covering_dim_bound,
   @exists_shift_cover_log_free,
   @exists_linIndep_factors,
   @low_rank_gate_pd_eval_dim_le,
   @affineEval_fiber_card,
   @binomial_tail_le_of_mul_le,
   @cm14_badY_bound,
   @cm14_depth3_error_set_lemma,
   @cm14_downwardClosed_depth3_dim_le⟩

end CoveringAndCollapse

/-! ## Section 2: `IMM_{n,n}`, `0`-Padded `NW`, Reduction Impossibility, and Concrete Witnesses -/

section IMMNWLowerBounds

/-- **Pillar 2 (`cm14_imm_nw_lower_bounds_pillar`):**
Unites the explicit complexity-class memberships, `2^{Ω(n log n)}` unrestricted `Depth3SPS` lower
bounds over every fixed finite field `𝔽_q` (`q ≥ 2`), subexponential depth-3 reduction impossibility,
and concrete finite-field witnesses:
1. `IMM_{n,n}`: `immDownwardSet_card_ge`, `immDownwardSet_mem_pdSpaceLe`, `immFamily_inVP`, and
   `cm14_imm_depth3_lb` (Theorem 2);
2. Global `0`-padded `NW`: `nwDownwardSet_card_ge`, `nwDownwardSet_mem_pdSpaceLe`, `nwFamily_inVNP`,
   and `cm14_nw_depth3_lb` (Theorem 3);
3. Impossibility of `2^{o(n log n)}` depth-3 reductions (`cm14_no_subexp_depth3_reduction`, Corollary 3);
4. Concrete witnesses: `cm14_e1_zmod3_rank_one_disjoint_witness`, `imm4_downwardSet_witness`,
   `nw4_gf4_downwardSet_witness`, and `nw5_downwardSet_witness`. -/
theorem cm14_imm_nw_lower_bounds_pillar :
    type_of% @immDownwardSet_card_ge ∧
    type_of% @immDownwardSet_mem_pdSpaceLe ∧
    type_of% @immFamily_inVP ∧
    type_of% @cm14_imm_depth3_lb ∧
    type_of% @nwDownwardSet_card_ge ∧
    type_of% @nwDownwardSet_mem_pdSpaceLe ∧
    type_of% @nwFamily_inVNP ∧
    type_of% @cm14_nw_depth3_lb ∧
    type_of% @cm14_no_subexp_depth3_reduction ∧
    type_of% @cm14_e1_zmod3_rank_one_disjoint_witness ∧
    type_of% @imm4_downwardSet_witness ∧
    type_of% @nw4_gf4_downwardSet_witness ∧
    type_of% @nw5_downwardSet_witness :=
  ⟨@immDownwardSet_card_ge,
   @immDownwardSet_mem_pdSpaceLe,
   @immFamily_inVP,
   @cm14_imm_depth3_lb,
   @nwDownwardSet_card_ge,
   @nwDownwardSet_mem_pdSpaceLe,
   @nwFamily_inVNP,
   @cm14_nw_depth3_lb,
   @cm14_no_subexp_depth3_reduction,
   @cm14_e1_zmod3_rank_one_disjoint_witness,
   @imm4_downwardSet_witness,
   @nw4_gf4_downwardSet_witness,
   @nw5_downwardSet_witness⟩

end IMMNWLowerBounds

/-! ## Section 3: Contrast with `Det`/`Perm` Depth-3 Bounds & Plain `pdDim` Barrier -/

section Depth3Contrast

/-- **Pillar 3 (`cm14_vs_nw_det_perm_contrast_pillar`):**
Contrasts the Nisan–Wigderson `2^{Ω(n)}` homogeneous depth-3 lower bounds and plain
partial-derivative blindness between `Det` (`VP`) and `Perm` (`VNP`) with `CM14`'s
`2^{Ω(n log n)}` unrestricted finite-field depth-3 separation for `IMM` (`VP`) and `NW` (`VNP`):
1. `NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb` and
   `NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb`;
2. `NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm` (`Det` and `Perm` share
   identical `pdDimEq = C(n, k)²` over every field);
3. `cm14_imm_depth3_lb`, `cm14_nw_depth3_lb`, and `cm14_no_subexp_depth3_reduction` (ruling out
   unrestricted `2^{o(n log n)}` depth-3 circuits over fixed finite fields `𝔽_q`). -/
theorem cm14_vs_nw_det_perm_contrast_pillar :
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb ∧
    type_of% @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm ∧
    type_of% @cm14_imm_depth3_lb ∧
    type_of% @cm14_nw_depth3_lb ∧
    type_of% @cm14_no_subexp_depth3_reduction :=
  ⟨@PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_det_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.nisan_wigderson_perm_homog_depth3_exp_lb,
   @PNP.NisanWigdersonDetPermDepth3LB.plain_pdDim_cannot_separate_det_perm,
   @cm14_imm_depth3_lb,
   @cm14_nw_depth3_lb,
   @cm14_no_subexp_depth3_reduction⟩

end Depth3Contrast

/-! ## Section 4: Peano-Free Four-Barrier & Algebraic Natural Proofs Synthesis -/

section PeanoFreeFourBarriers

/-- **Pillar 4 (`cm14_peano_free_barriers_synthesis`):**
Connects the finite-field depth-3 separation directly to all four formal complexity-theoretic
barriers and algebraic natural proofs without any Peano consistency assumption:
1. Relativization & algebrization (`AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` and
   `MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis`);
2. Boolean & algebraic natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`
   and `AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier`);
3. Indirect diagonalization quartic tableau bound and `barrierModel` (`SATTimeSpaceTradeoff`);
4. Williams `CAPP` / `n + G` algorithmic lower-bound frontier (`EasyWitnessWilliamsBridge`). -/
theorem cm14_peano_free_barriers_synthesis :
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier ∧
    (∀ (p : PNP.BinaryMachine.Program) (x : PNP.OracleCircuit.Word) (m T : Nat),
      200 * T ^ 4 ≤ (PNP.SATCertificate.compileTableauWord p x m T).length) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ {B S D_bound T_fast : Nat → Nat},
      PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False) :=
  ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   PNP.MachineAlgebrizationBarrier.machine_three_barriers_grand_synthesis,
   PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   fun H => PNP.AlgebraicNaturalProofs.vp_algebraic_natural_proofs_barrier H,
   fun p x m T => (PNP.SATTimeSpaceTradeoff.compileTableauWord_quartic_lower_bound p x m T).2,
   PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model,
   fun {_ _ _ _} => PNP.EasyWitnessWilliamsBridge.williams_faster_sat_implies_circuit_lower_bound⟩

end PeanoFreeFourBarriers

/-! ## Section 5: Single Peano-Consistent Grand Capstone -/

section PeanoGrandCapstone

/-- **Grand Synthesis Capstone (`cm14_finite_field_depth3_peano_grand_capstone`):**
The **sole** theorem in this atlas requiring `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`:
unites all four Peano-free pillars (`cm14_covering_and_collapse_pillar`,
`cm14_imm_nw_lower_bounds_pillar`, `cm14_vs_nw_det_perm_contrast_pillar`,
`cm14_peano_free_barriers_synthesis`) with
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem cm14_finite_field_depth3_peano_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    type_of% @cm14_covering_and_collapse_pillar ∧
    type_of% @cm14_imm_nw_lower_bounds_pillar ∧
    type_of% @cm14_vs_nw_det_perm_contrast_pillar ∧
    type_of% @cm14_peano_free_barriers_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨cm14_covering_and_collapse_pillar,
   cm14_imm_nw_lower_bounds_pillar,
   cm14_vs_nw_det_perm_contrast_pillar,
   cm14_peano_free_barriers_synthesis,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PeanoGrandCapstone

end PNP.CM14FiniteFieldDepth3Atlas
