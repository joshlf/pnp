/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DCM20DDNNFRectangleCoverCore
import PNP.DCM20BilinearWeakApproxLBTheorem
import PNP.DCM20LinearCodeStrongApproxLBTheorem
import PNP.DM02KnowledgeCompilationMapCore
import PNP.VBD15Bova16SDDExponentialSeparationsTheorem
import PNP.SententialDecisionDiagramCompilationAtlas
import PNP.HeytingFPBinaryBridge
import PNP.HL25DecisionTreeAndSmallBiasBarrier
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Lower Bounds for Approximate Knowledge Compilation (`dCM20`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, pure `BinaryMachine`) for
Alexis de Colnet and Stefan Mengel, *"Lower Bounds for Approximate Knowledge Compilation"*,
*IJCAI '20*, pp. 1844–1850 (`doi:10.24963/ijcai.2020/254`; `arXiv:2011.13721v1`,
`doi:10.48550/arXiv.2011.13721`):

1. **`DCM20ApproxKnowledgeCompPackage` & `dcm20_approx_knowledge_comp_atlas` (Section 1):**
   unites signed-discrepancy weak and strong rectangle-cover lower bounds (`Lemmas 1 & 3`,
   `[dCM20-E3]`), linear-size `DM02.IsDDNNF` binarization and shared-node heavy-child rectangle
   peeling (`Theorem 1`), zero-black-box random-matrix submatrix-rank existence (`[dCM20-E6]`,
   `n ≥ 73` exact / `n ≥ 85` crude), bilinear-form `d-DNNF` weak-approximation exponential lower
   bounds (`Claim 5`, `Lemma 7`, repaired `Lemma 8` `[dCM20-E1, E1b]`, `Lemma 9`, `Lemma 10`,
   repaired `Claim 6` `[dCM20-E2]`, `Theorem 2`), pure-`Nat` MGF existence and concentration of
   `(m - 1)`-good binary linear codes (`Lemma 4` `[dCM20-E5]`), trivial weak approximability with
   explicit non-vacuity guards (`Lemma 2` `[dCM20-E5b]`), exact `d-DNNF` linear-code lower bounds
   (`Lemma 5`, `Theorem 3`), iterative maximal core extraction with `2×` stronger pure-`Nat`
   squared AM-GM (`Defs 3–4`, `Claims 1–4`, `Lemma 6` `[dCM20-E4]`), and the exponential
   weak-vs.-strong `d-DNNF` approximation separation (`Theorem 4`).
2. **Live Knowledge Compilation Map & SDD Separations Bridge (Section 2):**
   directly connects `dCM20`'s approximate `DM02.IsDDNNF` lower bounds to Darwiche–Marquis
   (`doi:10.1613/jair.989`) exact `d-DNNF` queries/succinctness (`CT`, `VA`, `IM`, smoothing,
   `OBDD → d-DNNF`) and Bova (`doi:10.1609/aaai.v30i1.10107`) `SDD_c <_s OBDD` exponential
   separations (`PNP.SententialDecisionDiagramCompilationAtlas`).
3. **Constructive `Type 0` Clocked `BinaryMachine` & Peano-Free Barriers Bridge (Section 3):**
   clocked `CorePolyTimeFn` / `BMPolyTimeFn` / `PolyTimeFn` evaluators (`HeytingFPBinaryBridge`)
   for concrete `𝔽₂`-bilinear and linear-code witnesses, kernel-checked `decide` evaluations,
   and all four Peano-free classical complexity barriers.
4. **Isolated Peano-Consistent Grand Capstone (Section 4):**
   the sole declaration assuming `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`.

## Scope & Prior Art Credit

- **Scope fence:** All exponential lower bounds established here target `DM02.IsDDNNF` (and hence
  its polynomial-succinctness sub-languages `sd-DNNF`, `SDD`, `SDD_c`, and `OBDD`) under uniform
  weak and strong `ε`-approximation. No unrelativized separation of `P` from `NP`, `NP` from
  `PSPACE`, or general circuit lower bound is asserted or implied; unrelativized `P` vs. `NP`
  remains open and neutral.
- **Prior art credit:** Earlier mechanized developments cover prerequisite exact `d-DNNF`
  rectangle-cover / negation fragments (e.g., `NNF/DeterministicPartition.lean` for Bova et al.
  2016's exact rectangle-cover prerequisite). The self-contained approximate `d-DNNF`
  weak-approximation lower bound (`Theorem 2`), iterative core-extraction discrepancy analysis
  (`Lemma 6`), strong-approximation lower bound, and exponential weak-vs.-strong separation
  (`Theorem 4`) are formalized directly over `DM02.IsDDNNF` in the three modules packaged below.
-/

set_option autoImplicit false

namespace PNP.DCM20ApproxKnowledgeCompAtlas

open PNP.DCM20DDNNFRectangleCoverCore
open PNP.DCM20BilinearWeakApproxLBTheorem
open PNP.DCM20LinearCodeStrongApproxLBTheorem

/-! ## Section 1: Unified `dCM20` Package & Atlas Capstone -/

/-- Complete zero-black-box formalized package of de Colnet–Mengel (*IJCAI '20* /
`arXiv:2011.13721v1`), uniting `Lemmas 1–10`, `Claims 1–6`, `Theorems 1–4`, concrete kernel-checked
witnesses, and all manuscript-errata refutations `[dCM20-E1, E1b, E2, E3, E4, E5, E5b, E6]`. -/
structure DCM20ApproxKnowledgeCompPackage : Prop where
  exists_const_weak_half_approx_field : type_of% @exists_const_weak_half_approx
  diffCount_signedDiscInt_identity : type_of% @diffCount_eq_modelCount_sub_sum_signedDiscInt
  lemma1_cover_lb_int_field : type_of% @lemma1_cover_lb_int
  lemma1_weak_approx_cover_lb_field : type_of% @lemma1_weak_approx_cover_lb
  lemma3_strong_approx_cover_lb_field : type_of% @lemma3_strong_approx_cover_lb
  e3_signed_vs_unsigned_contrast : type_of% @dcm20_e3_signed_vs_unsigned_discrepancy_contrast
  binarizeDDNNF_spec_field : type_of% @binarizeDDNNF_spec
  theorem1_arityLeTwo_cover : type_of% @theorem1_arityLeTwo_ddnnf_rect_cover
  theorem1_ddnnf_cover : type_of% @theorem1_ddnnf_rect_cover
  ddnnf_weak_approx_lb : type_of% @ddnnf_weak_approx_lb_of_sDisc
  ddnnf_strong_approx_lb : type_of% @ddnnf_strong_approx_lb_of_signedDiscInt
  witness_shared_ddnnf3 : type_of% @witness_shared_ddnnf3_peeling
  e6_general_submatrix_rank : type_of% @exists_matrix_submatrix_rank_of_choose_lt
  e6_crude_bound_ge85 : type_of% @dcm20_e6_crude_bound_ge85
  e6_exact_bound_ge73 : type_of% @dcm20_e6_exact_bound_ge73
  exists_submatrix_rank_ge85 : type_of% @exists_submatrix_rank_matrix_ge85
  exists_submatrix_rank_ge73 : type_of% @exists_submatrix_rank_matrix_ge73
  bilinearFn_modelCount_field : type_of% @bilinearFn_modelCount
  claim5_bilinear_modelCount : type_of% @claim5_bilinear_modelCount_lb
  lemma7_bilinear_aligned_int : type_of% @lemma7_bilinear_aligned_disc_int
  lemma7_bilinear_aligned_rat : type_of% @lemma7_bilinear_aligned_disc_rat
  e1_printed_delta_refutation : type_of% @dcm20_e1_printed_delta_refutation
  e1b_scout1_bound_refutation : type_of% @dcm20_e1b_scout1_bound_refutation
  lemma8_balanced_conditioning : type_of% @lemma8_balanced_rect_conditioning
  lemma9_conditioning_disc : type_of% @lemma9_conditioning_disc_sq
  lemma10_conditioned_lift : type_of% @lemma10_conditioned_bilinear_lift
  claim6_bilinear_balanced_disc : type_of% @claim6_bilinear_balanced_rect_disc
  e2_printed_claim6_refutation : type_of% @dcm20_e2_printed_claim6_refutation
  theorem2_weak_approx_explicit : type_of% @theorem2_weak_approx_ddnnf_lb_explicit
  theorem2_weak_approx_exp : type_of% @theorem2_weak_approx_ddnnf_exp_lb
  codeFn_modelCount_field : type_of% @codeFn_modelCount
  codeFn_modelCount_ge_field : type_of% @codeFn_modelCount_ge
  constDAG_isDDNNF_field : type_of% @constDAG_isDDNNF
  lemma2_const_zero_weak : type_of% @lemma2_const_zero_weak_approx
  lemma2_linear_code_weak : type_of% @lemma2_linear_code_trivial_weak_approx
  e5b_small_n_vacuity : type_of% @dcm20_e5b_small_n_vacuity_witness
  e5_transpose_orth_pair : type_of% @not_isSGood_imp_exists_orth_pair
  card_orth_two_distinct_field : type_of% @card_orth_two_distinct
  mgf_sum_exact_field : type_of% @mgf_sum_exact
  mgf_markov_pair_bound_field : type_of% @mgf_markov_pair_bound
  e5_nat_base_ineq : type_of% @dcm20_e5_nat_base_ineq
  lemma4_concentration_nat : type_of% @lemma4_random_matrix_concentration_nat
  lemma4_failure_prob_cubed : type_of% @lemma4_failure_prob_cubed_le
  lemma4_exists_good_matrix : type_of% @lemma4_exists_good_parity_matrix
  lemma5_entailing_rect : type_of% @lemma5_balanced_rect_entailing_code
  theorem3_exact_code_lb : type_of% @theorem3_exact_ddnnf_code_lb
  theorem3_exists_hard_code : type_of% @theorem3_exists_hard_exact_code
  exists_coreExtractionOp_field : type_of% @exists_coreExtractionOp
  claim1_coreOp_coreRect : type_of% @claim1_coreOp_gives_coreRect
  claim2_off_blocks_fp : type_of% @claim2_core_off_blocks_false_positives
  claim3_fp_bands_disjoint : type_of% @claim3_false_positive_bands_disjoint
  claim4_cores_cover_inter : type_of% @claim4_cores_disjoint_cover_inter
  e4_nat_am_gm_core : type_of% @nat_am_gm_core
  lemma6_linear_code_disc : type_of% @lemma6_linear_code_rect_disc
  balanced_rect_code_disc_le : type_of% @balanced_rect_signedDiscInt_code_le
  witness_core_l0_l2 : type_of% @witness_core_extraction_l0_l2
  theorem4_strong_approx_lb : type_of% @theorem4_strong_approx_ddnnf_lb
  theorem4_weak_vs_strong_sep : type_of% @theorem4_weak_vs_strong_ddnnf_separation
  theorem4_eps_one_trivial : type_of% @theorem4_eps_eq_one_trivial_strong_approx

/-- Master witness of `DCM20ApproxKnowledgeCompPackage` using standard Lean axioms only. -/
theorem dcm20_approx_knowledge_comp_atlas : DCM20ApproxKnowledgeCompPackage :=
  ⟨@exists_const_weak_half_approx, @diffCount_eq_modelCount_sub_sum_signedDiscInt,
   @lemma1_cover_lb_int, @lemma1_weak_approx_cover_lb, @lemma3_strong_approx_cover_lb,
   @dcm20_e3_signed_vs_unsigned_discrepancy_contrast, @binarizeDDNNF_spec,
   @theorem1_arityLeTwo_ddnnf_rect_cover, @theorem1_ddnnf_rect_cover,
   @ddnnf_weak_approx_lb_of_sDisc, @ddnnf_strong_approx_lb_of_signedDiscInt,
   @witness_shared_ddnnf3_peeling, @exists_matrix_submatrix_rank_of_choose_lt,
   @dcm20_e6_crude_bound_ge85, @dcm20_e6_exact_bound_ge73,
   @exists_submatrix_rank_matrix_ge85, @exists_submatrix_rank_matrix_ge73,
   @bilinearFn_modelCount, @claim5_bilinear_modelCount_lb,
   @lemma7_bilinear_aligned_disc_int, @lemma7_bilinear_aligned_disc_rat,
   @dcm20_e1_printed_delta_refutation, @dcm20_e1b_scout1_bound_refutation,
   @lemma8_balanced_rect_conditioning, @lemma9_conditioning_disc_sq,
   @lemma10_conditioned_bilinear_lift, @claim6_bilinear_balanced_rect_disc,
   @dcm20_e2_printed_claim6_refutation, @theorem2_weak_approx_ddnnf_lb_explicit,
   @theorem2_weak_approx_ddnnf_exp_lb, @codeFn_modelCount, @codeFn_modelCount_ge,
   @constDAG_isDDNNF, @lemma2_const_zero_weak_approx, @lemma2_linear_code_trivial_weak_approx,
   @dcm20_e5b_small_n_vacuity_witness, @not_isSGood_imp_exists_orth_pair,
   @card_orth_two_distinct, @mgf_sum_exact, @mgf_markov_pair_bound,
   @dcm20_e5_nat_base_ineq, @lemma4_random_matrix_concentration_nat,
   @lemma4_failure_prob_cubed_le, @lemma4_exists_good_parity_matrix,
   @lemma5_balanced_rect_entailing_code, @theorem3_exact_ddnnf_code_lb,
   @theorem3_exists_hard_exact_code, @exists_coreExtractionOp,
   @claim1_coreOp_gives_coreRect, @claim2_core_off_blocks_false_positives,
   @claim3_false_positive_bands_disjoint, @claim4_cores_disjoint_cover_inter,
   @nat_am_gm_core, @lemma6_linear_code_rect_disc, @balanced_rect_signedDiscInt_code_le,
   @witness_core_extraction_l0_l2, @theorem4_strong_approx_ddnnf_lb,
   @theorem4_weak_vs_strong_ddnnf_separation, @theorem4_eps_eq_one_trivial_strong_approx⟩

/-! ## Section 2: Live `DM02` Knowledge Compilation Map & `VBD15`/`Bova16` SDD Bridge -/

/-- **Live Knowledge Compilation Map & SDD Exponential Separations Bridge:**
links `dCM20`'s approximate `DM02.IsDDNNF` lower bounds (`Theorems 1–4`) directly to:
1. Darwiche–Marquis (`2002`, `doi:10.1613/jair.989`) exact `d-DNNF` model counting (`CT`),
   validity (`VA`), implicant checking (`IM`), quadratic smoothing, linear `OBDD → d-DNNF`
   compilation, and succinctness hierarchy (`NNF ≤_s DNNF ≤_s d-DNNF ≡_s sd-DNNF ≤_s OBDD`);
2. Bova (`2016`, `doi:10.1609/aaai.v30i1.10107`) strict succinctness `SDD_c <_s OBDD` and
   `SDD <_s OBDD` via `generalizedHWB`; and
3. `PNP.SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_peano_free_atlas`. -/
theorem dcm20_knowledge_compilation_map_bridge :
    type_of% @PNP.DM02KnowledgeCompilationMapCore.ddnnf_modelCount_eq_card ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.ddnnf_valid_iff ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.ddnnf_implicant_iff ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.smoothDDNNF_spec ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.obddToDDNNF_spec ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.nnf_le_dnnf ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_le_ddnnf ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.ddnnf_le_sddnnf ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.ddnnf_le_obdd ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_strictly_more_succinct_dnf ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnf_cnf_incomparable ∧
    type_of% @PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_ghwb_sddc_cubic_ub ∧
    type_of% @PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_ghwb_obdd_exp_lb ∧
    type_of% @PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_sddc_strictly_more_succinct_obdd ∧
    type_of% @PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_sdd_strictly_more_succinct_obdd ∧
    type_of% @PNP.SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_peano_free_atlas ∧
    type_of% @theorem1_ddnnf_rect_cover ∧
    type_of% @theorem2_weak_approx_ddnnf_exp_lb ∧
    type_of% @theorem3_exists_hard_exact_code ∧
    type_of% @theorem4_weak_vs_strong_ddnnf_separation :=
  ⟨@PNP.DM02KnowledgeCompilationMapCore.ddnnf_modelCount_eq_card,
   @PNP.DM02KnowledgeCompilationMapCore.ddnnf_valid_iff,
   @PNP.DM02KnowledgeCompilationMapCore.ddnnf_implicant_iff,
   @PNP.DM02KnowledgeCompilationMapCore.smoothDDNNF_spec,
   @PNP.DM02KnowledgeCompilationMapCore.obddToDDNNF_spec,
   PNP.DM02KnowledgeCompilationMapCore.nnf_le_dnnf,
   PNP.DM02KnowledgeCompilationMapCore.dnnf_le_ddnnf,
   PNP.DM02KnowledgeCompilationMapCore.ddnnf_le_sddnnf,
   PNP.DM02KnowledgeCompilationMapCore.ddnnf_le_obdd,
   PNP.DM02KnowledgeCompilationMapCore.dnnf_strictly_more_succinct_dnf,
   PNP.DM02KnowledgeCompilationMapCore.dnf_cnf_incomparable,
   PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_ghwb_sddc_cubic_ub,
   PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_ghwb_obdd_exp_lb,
   PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_sddc_strictly_more_succinct_obdd,
   PNP.VBD15Bova16SDDExponentialSeparationsTheorem.bova16_sdd_strictly_more_succinct_obdd,
   PNP.SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_peano_free_atlas,
   @theorem1_ddnnf_rect_cover, @theorem2_weak_approx_ddnnf_exp_lb,
   @theorem3_exists_hard_exact_code, @theorem4_weak_vs_strong_ddnnf_separation⟩

/-! ## Section 3: `Type 0` Clocked `BinaryMachine` & `decide` Witnesses + Peano-Free Barriers -/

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
          dsimp only [bitTreeEval]; cases wordBitBool idx w <;> rfl

private def bilinear2Leaf (acc : Nat) : Bool :=
  let x0 := (acc / 8) % 2
  let x1 := (acc / 4) % 2
  let y0 := (acc / 2) % 2
  let y1 := acc % 2
  decide ((x0 * y0 + x1 * y1) % 2 == 1)

private def parityCode4Leaf (acc : Nat) : Bool :=
  let x0 := (acc / 8) % 2
  let x1 := (acc / 4) % 2
  let x2 := (acc / 2) % 2
  let x3 := acc % 2
  decide ((x0 + x1 + x2 + x3) % 2 == 0)

/-- Constructive `Type 0` Boolean decider on `4`-bit words `[x₀, x₁, y₀, y₁]` evaluating the
full-rank `2 × 2` `𝔽₂`-bilinear form `x₀·y₀ ⊕ x₁·y₁` (the `n = 2` prototype of `Theorem 2`). -/
def dcm20Bilinear2Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval bilinear2Leaf 0 4 0 w

/-- Constructive `Type 0` Boolean decider on `4`-bit words `[x₀, x₁, x₂, x₃]` deciding the
`4`-bit even-parity linear code `x₀ ⊕ x₁ ⊕ x₂ ⊕ x₃ = 0` (the `n = 4` prototype of `Lemma 6`). -/
def dcm20ParityCode4Word (w : PNP.HeytingRefutationLattice.Word) : Bool :=
  bitTreeEval parityCode4Leaf 0 4 0 w

/-- Kernel-checked `decide` witnesses for `dCM20`: concrete `Type 0` evaluations on
`dcm20Bilinear2Word` (zero annihilator + `6` models out of `16`, matching `2^(2n-1) - 2^(n-1)`)
and `dcm20ParityCode4Word` (even-weight codewords + odd-weight non-codewords), together with all
concrete witnesses and manuscript-errata refutations `[dCM20-E1, E1b, E2, E3, E4, E5, E5b, E6]`. -/
theorem dcm20_type0_and_decide_witnesses_exact :
    (∀ x0 x1 : Bool, dcm20Bilinear2Word [x0, x1, false, false] = false) ∧
    (dcm20Bilinear2Word [true, false, true, false] = true ∧
      dcm20Bilinear2Word [true, true, true, true] = false) ∧
    (dcm20ParityCode4Word [false, false, false, false] = true ∧
      dcm20ParityCode4Word [true, true, false, false] = true ∧
      dcm20ParityCode4Word [true, false, false, false] = false ∧
      dcm20ParityCode4Word [true, true, true, false] = false) ∧
    type_of% @witness_shared_ddnnf3_peeling ∧
    type_of% @witness_core_extraction_l0_l2 ∧
    type_of% @dcm20_e1_printed_delta_refutation ∧
    type_of% @dcm20_e1b_scout1_bound_refutation ∧
    type_of% @dcm20_e2_printed_claim6_refutation ∧
    type_of% @dcm20_e3_signed_vs_unsigned_discrepancy_contrast ∧
    type_of% @dcm20_e5_nat_base_ineq ∧
    type_of% @dcm20_e5b_small_n_vacuity_witness ∧
    type_of% @dcm20_e6_crude_bound_ge85 ∧
    type_of% @dcm20_e6_exact_bound_ge73 := by
  refine ⟨fun x0 x1 => ?_, by decide, by decide,
    @witness_shared_ddnnf3_peeling, @witness_core_extraction_l0_l2,
    @dcm20_e1_printed_delta_refutation, @dcm20_e1b_scout1_bound_refutation,
    @dcm20_e2_printed_claim6_refutation, @dcm20_e3_signed_vs_unsigned_discrepancy_contrast,
    @dcm20_e5_nat_base_ineq, @dcm20_e5b_small_n_vacuity_witness,
    @dcm20_e6_crude_bound_ge85, @dcm20_e6_exact_bound_ge73⟩
  cases x0 <;> cases x1 <;> decide

/-- Constructive clocked `CorePolyTimeFn`, `BMPolyTimeFn`, and `PolyTimeFn` membership for
`dcm20Bilinear2Word` and `dcm20ParityCode4Word` via `HeytingFPBinaryBridge` (pure `BM`). -/
theorem dcm20_type0_words_clocked_polytime :
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dcm20Bilinear2Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dcm20Bilinear2Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dcm20Bilinear2Word w])) ∧
    (PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dcm20ParityCode4Word w]) ∧
      PNP.HeytingFPBinaryBridge.BMPolyTimeFn (fun w => [dcm20ParityCode4Word w]) ∧
      PNP.HeytingRefutationLattice.PolyTimeFn (fun w => [dcm20ParityCode4Word w])) := by
  have h1 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dcm20Bilinear2Word w]) :=
    core_bitTreeEval bilinear2Leaf 0 4 0
  have h2 : PNP.HeytingFPBinaryBridge.CorePolyTimeFn (fun w => [dcm20ParityCode4Word w]) :=
    core_bitTreeEval parityCode4Leaf 0 4 0
  exact ⟨⟨h1, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h1, h1.toPolyTimeFn⟩,
    ⟨h2, (PNP.HeytingFPBinaryBridge.corePolyTimeFn_iff_bmPolyTimeFn _).mp h2, h2.toPolyTimeFn⟩⟩

/-- **Unconditional `dCM20` + Knowledge Compilation Bridge + `Type 0` + Peano-Free 4-Barriers:**
combines `DCM20ApproxKnowledgeCompPackage`, the `DM02`/`VBD15`/`Bova16` bridge, `Type 0` clocked
`BinaryMachine` deciders and `decide` witnesses, `HeytingFPBinaryBridge`, `AlgebrizationBarrier`,
`NaturalProofsBarrier`, `PichVTC0AndVNC1Unprovability`, `HL25DecisionTreeAndSmallBiasBarrier`,
and choice-free constructive separations without assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`. -/
theorem dcm20_type0_and_peano_free_barriers_bridge :
    DCM20ApproxKnowledgeCompPackage ∧
    type_of% @dcm20_knowledge_compilation_map_bridge ∧
    type_of% @dcm20_type0_and_decide_witnesses_exact ∧
    type_of% @dcm20_type0_words_clocked_polytime ∧
    type_of% @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis ∧
    type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np ∧
    type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis ∧
    type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf ∧
    type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers ∧
    type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free :=
  ⟨dcm20_approx_knowledge_comp_atlas, dcm20_knowledge_compilation_map_bridge,
   dcm20_type0_and_decide_witnesses_exact, dcm20_type0_words_clocked_polytime,
   @PNP.HeytingFPBinaryBridge.bm_heyting_search_lattice_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_consistency_free_barriers,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-! ## Section 4: Isolated Peano-Consistent Grand Barrier Synthesis Capstone -/

/-- **Isolated Peano-Consistent Capstone (`dcm20_grand_barrier_and_escape_capstone`):**
the **sole** theorem across the four `dCM20` approximate knowledge-compilation modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, uniting
`DCM20ApproxKnowledgeCompPackage`, `dcm20_type0_and_peano_free_barriers_bridge`,
`SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_grand_capstone`,
`hl25_grand_barrier_synthesis`, and `four_barrier_and_escape_route_synthesis`. -/
theorem dcm20_grand_barrier_and_escape_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    DCM20ApproxKnowledgeCompPackage ∧
    type_of% @dcm20_type0_and_peano_free_barriers_bridge ∧
    type_of% @PNP.SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_grand_capstone ∧
    type_of% @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis ∧
    type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis :=
  ⟨dcm20_approx_knowledge_comp_atlas, dcm20_type0_and_peano_free_barriers_bridge,
   @PNP.SententialDecisionDiagramCompilationAtlas.sdd_vtree_compilation_grand_capstone,
   @PNP.HL25DecisionTreeAndSmallBiasBarrier.hl25_grand_barrier_synthesis,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.DCM20ApproxKnowledgeCompAtlas
