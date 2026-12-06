/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 or MIT license as described in the file LICENSE.
-/
import PNP.SiggersAndAbsorbingSubalgebrasCore
import PNP.ZhukBulatovCSPDichotomyReduction
import PNP.BerkholzPCSoSSASeparationCore
import PNP.ProofComplexityMeetsAlgebraAtlas
import PNP.ExpanderSoSLowerBounds
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis
import PNP.ResXorLinearAlgebraCore
import PNP.KMOW17RandomCSPSoSDegreeCore

/-!
# Algebraic CSP Dichotomy, Berkholz `SoS`/`PC`, & Extended-Formulation Proof-Complexity Atlas

This module integrates the three core universal-algebraic and real-algebraic modules with the
published proof-complexity, expander `SoS`, linear-algebraic `Res(⊕)`, and barrier anchors,
directly discharging the scope notes left open in `PNP.ProofComplexityMeetsAlgebraAtlas`:

1. **Pillar 1 — Siggers / Absorbing Core Algebra & Zhuk–Bulatov Dichotomy
   (`siggers_absorbing_and_zhuk_bulatov_pillar`):**
   - Idempotence-guarded 4-ary Siggers operations (`isPolymorphism_addConstants_iff`,
     `siggers4_preserves_ppConstruct`), explicit `decide` witnesses for the non-idempotent
     constant-`0` trap (`constZeroOp_isSiggers4`, `constZeroOp_breaks_oneInThree`,
     `constZeroOp_breaks_horn3`, `constZeroOp_preserves_zeroValidHorn`) and the absence of
     idempotent `WNU_3` polymorphisms on `3-Coloring`, and Barto–Kozik absorbing-subalgebra
     closure (`absorbing_refl`, `absorbing_trans`, `absorbing_inter`, `fin3_two_absorbs_in_three`,
     `z2_no_proper_absorbing`).
   - Core Zhuk–Bulatov classification (`zhukBulatov_core_classification`), all-field `Ω(n)`
     lower-bound transfer for non-Siggers cores (`ppInterp_addConst_oneInThree_implies_allField_lb`,
     `ppInterp_addConst_threeColor_implies_allField_lb`), and composite
     `LIN_6` CRT Gaussian elimination separating `P` from `PC_{𝔽_p}` for **every** prime `p`
     simultaneously (`lin6_crt_poly_vs_pc_separation`).
   *(Directly discharges the Bulatov 2017 / Zhuk 2020 dichotomy gap in
   `ProofComplexityMeetsAlgebraAtlas`.)*

2. **Pillar 2 — Berkholz (2018) `SoS_{2d} ≥ PC_d(ℝ)`, General `pp`-`SoS` Lifting, & `PC_ℝ ⋈ SA`
   (`berkholz_sos_pc_sa_and_ppinterp_sos_pillar`):**
   - Unconditional soundness (`realSoS_sound`), constructive `PC_d(ℝ) ≤ RealSoS_{2d}`
     (`berkholz_sos_simulates_pc_real`), `SA_d ≤ SoS_{2d}` (`berkholz_sos_simulates_sa`), and
     Positivstellensatz/Nullstellensatz equivalence (`berkholz_psatz_equiv`).
   - General polynomial-substitution (`realSoS_subst_deg_le`) and **`ppInterp_preserves_realSoS`**
     (Atserias–Ochremiak 2019, Section 8), plus exponential `PC_ℝ ⋈ SA` and prime-field /
     `LIN_6` incomparability (`pc_real_vs_sa_incomparability`).
   *(Directly discharges the Atserias–Ochremiak 2019 Section 8 general `pp`-interpretation `SoS`
   degree-preservation gap in `ProofComplexityMeetsAlgebraAtlas`.)*

3. **Pillar 3 — `CLRS '16` (`SA → LP-EF`), `SDP-EF`, & Roberson–Seppelt `Lasserre` Bridge
   (`extended_formulations_clrs_lrs_lasserre_pillar`):**
   - Weak duality (`sa_pseudoExpectation_blocks_juntaLPEF`), `SA_D → n^{Ω(D)}` LP-EF size
     transfer (`clrs16_sa_degree_to_lp_ef_size_lb`, `clrs16_csp_sa_to_lp_ef_lb`), and unified
     `LP-EF` vs. `SDP-EF` (`sepMat4`) vs. `Lasserre` (`SA_{3k} ⪰ Lasserre_k`) synthesis
     (`lpef_vs_sdpef_and_lasserre_synthesis`).

4. **Pillar 4 & Capstone — Published Anchor Integration & Peano Barrier Synthesis
   (`algebraic_csp_published_anchors_and_barriers_pillar`,
   `algebraic_csp_dichotomy_proof_atlas_capstone`):**
   - Integrates with `PNP.ProofComplexityMeetsAlgebraAtlas.proof_complexity_meets_algebra_atlas`,
     `PNP.ExpanderSoSLowerBounds` (`explicitExpander_sos_degree_lb`,
     `expander_sos_exp_monomial_size_lb`), `PNP.KMOW17RandomCSPSoSDegreeCore`
     (`kmow_envelope_subexp_sandwich`, `f2_linear_csp_sos_vs_rref_separation`),
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`, and
     `PNP.GrandBarrierSynthesis` (isolating `[FFL.Entailment.Consistent Peano]` strictly to the
     single final capstone).

## Prior Art & Attribution

Constructively complements `https://github.com/google-deepmind/formal-papers` (`PromiseCSP/*`,
`SchaeferPolymorphismHolant/*`, `MaltsevCompleteness.lean`) and
`https://github.com/cslib-community/cslib-frontier` (`InvPol.lean`, `Schaefer.lean`,
`ExtendedFormulation.lean`, `QuantumPinsker.lean`), with zero direct `import Mathlib.*`
dependencies.

## References

- Mark H. Siggers (2010), *Algebra Universalis* 64:15–20, `doi:10.1007/s00012-010-0082-3`.
- Keith Kearnes, Petar Marković, and Ralph McKenzie (2014), *Algebra Universalis* 72(1):91–100,
  `doi:10.1007/s00012-014-0289-9`.
- Libor Barto and Marcin Kozik (2012), *Log. Methods Comput. Sci.* 8(1:7),
  `doi:10.2168/lmcs-8(1:7)2012`.
- Andrei A. Bulatov (2017), *FOCS 2017*, `doi:10.1109/focs.2017.37`.
- Dmitriy Zhuk (2020), *J. ACM* 67(5):30:1–30:78, `doi:10.1145/3402029`.
- Christoph Berkholz (2018), *STACS 2018*, LIPIcs 96:11:1–11:14, `doi:10.4230/LIPIcs.STACS.2018.11`.
- Siu On Chan, James R. Lee, Prasad Raghavendra, and David Steurer (2016), *J. ACM*
  63(4):34:1–34:22, `doi:10.1145/2811255`.
- Albert Atserias and Joanna Ochremiak (2019), *ACM Trans. Comput. Logic* 20(1):1:1–1:46,
  `doi:10.1145/3265985`.
- Pravesh K. Kothari, Raghu Meka, and Prasad Raghavendra (2017), *STOC 2017*,
  `doi:10.1145/3055399.3055438`.
- David E. Roberson and Tim Seppelt (2024), *TheoretiCS* 3:20, `doi:10.46298/theoretics.24.20`.
-/

set_option autoImplicit false

namespace PNP.AlgebraicCSPDichotomyProofAtlas

open PNP.SiggersAndAbsorbingSubalgebrasCore
open PNP.ZhukBulatovCSPDichotomyReduction
open PNP.BerkholzPCSoSSASeparationCore

/-! ## Pillar 1: Siggers / Absorbing Algebra & Zhuk–Bulatov Core Dichotomy -/

/-- **Pillar 1 (`siggers_absorbing_and_zhuk_bulatov_pillar`):**
bundles idempotent constant-expansion equivalence (`isPolymorphism_addConstants_iff`),
4-ary Siggers preservation across `pp`-constructibility (`siggers4_preserves_ppConstruct`),
explicit `decide` counterexamples for non-idempotent constant traps and `K_3` non-`WNU_3`,
Barto–Kozik absorbing subalgebra closure laws, all-field `Ω(n)` transfer, `LIN_6` CRT
Gaussian-elimination vs. `PC_{𝔽_p}` separation across all primes `p`, and
`zhukBulatov_core_classification`. -/
theorem siggers_absorbing_and_zhuk_bulatov_pillar :
    (type_of% @isPolymorphism_addConstants_iff) ∧
    (type_of% @siggers4_preserves_ppConstruct) ∧
    (¬ HasSiggers4Poly PNP.AtseriasOchremiakCSPLowerBounds.oneInThreeStruct ∧
      IsSiggers4 (constZeroOp 2 (by decide)) ∧
      ¬ IsIdempotent 2 4 (constZeroOp 2 (by decide)) ∧
      ¬ PNP.AtseriasOchremiakCSPReductionCore.IsPolymorphism
        PNP.AtseriasOchremiakCSPLowerBounds.oneInThreeStruct 4 (constZeroOp 2 (by decide)) ∧
      ¬ PNP.AtseriasOchremiakCSPReductionCore.IsPolymorphism
        PNP.AtseriasOchremiakCSPLowerBounds.horn3Struct 4 (constZeroOp 2 (by decide)) ∧
      PNP.AtseriasOchremiakCSPReductionCore.IsPolymorphism
        zeroValidHornStruct 4 (constZeroOp 2 (by decide)) ∧
      ¬ HasWNUPoly PNP.AtseriasOchremiakCSPLowerBounds.threeColorStruct 3) ∧
    (type_of% @absorbing_refl) ∧
    (type_of% @absorbing_trans) ∧
    (type_of% @absorbing_inter) ∧
    (type_of% @fin3_two_absorbs_in_three) ∧
    (type_of% @z2_no_proper_absorbing) ∧
    (type_of% @ppInterp_addConst_oneInThree_implies_allField_lb) ∧
    (type_of% @ppInterp_addConst_threeColor_implies_allField_lb) ∧
    (type_of% @lin6_crt_poly_vs_pc_separation) ∧
    (type_of% @zhukBulatov_core_classification) :=
  ⟨@isPolymorphism_addConstants_iff,
   @siggers4_preserves_ppConstruct,
   ⟨oneInThreeStruct_no_siggers4.2, constZeroOp_isSiggers4.1, constZeroOp_isSiggers4.2,
    constZeroOp_breaks_oneInThree, constZeroOp_breaks_horn3,
    constZeroOp_preserves_zeroValidHorn.1, threeColorStruct_no_idempotent_wnu3⟩,
   @absorbing_refl,
   @absorbing_trans,
   @absorbing_inter,
   fin3_two_absorbs_in_three,
   z2_no_proper_absorbing,
   @ppInterp_addConst_oneInThree_implies_allField_lb,
   @ppInterp_addConst_threeColor_implies_allField_lb,
   lin6_crt_poly_vs_pc_separation,
   zhukBulatov_core_classification⟩

/-! ## Pillar 2: Berkholz (2018) `SoS_{2d} ≥ PC_d(ℝ)`, `pp`-`SoS` Lifting, & `PC_ℝ ⋈ SA` -/

/-- **Pillar 2 (`berkholz_sos_pc_sa_and_ppinterp_sos_pillar`):**
unites real `RealSoSRefutation` soundness, Berkholz's `PC_d(ℝ) ≤ RealSoS_{2d}` and
`SA_d ≤ SoS_{2d}` simulations, static Positivstellensatz vs. `AlgNS_ℝ` equivalence, generic
`realSoS_subst_deg_le`, Atserias–Ochremiak (2019, Section 8) **`ppInterp_preserves_realSoS`**,
and exponential `PC_ℝ ⋈ SA` and prime-field / `LIN_6` separations. -/
theorem berkholz_sos_pc_sa_and_ppinterp_sos_pillar :
    (type_of% @realSoS_sound) ∧
    (type_of% @berkholz_sos_simulates_pc_real) ∧
    (type_of% @berkholz_sos_simulates_sa) ∧
    (type_of% @berkholz_psatz_equiv) ∧
    (type_of% @realSoS_subst_deg_le) ∧
    (type_of% @ppInterp_preserves_realSoS) ∧
    (type_of% @pc_real_vs_sa_incomparability) :=
  ⟨@realSoS_sound,
   @berkholz_sos_simulates_pc_real,
   @berkholz_sos_simulates_sa,
   @berkholz_psatz_equiv,
   @realSoS_subst_deg_le,
   @ppInterp_preserves_realSoS,
   pc_real_vs_sa_incomparability⟩

/-! ## Pillar 3: `CLRS '16` `SA → LP-EF` Transfer, `SDP-EF`, & `Lasserre` Bridge -/

/-- **Pillar 3 (`extended_formulations_clrs_lrs_lasserre_pillar`):**
packages `JuntaLPEFRefutation` duality (`sa_pseudoExpectation_blocks_juntaLPEF`), the
Chan–Lee–Raghavendra–Steurer (2016) `SA_D → n^{Ω(D)}` LP extended-formulation lower bound
(`clrs16_sa_degree_to_lp_ef_size_lb`, `clrs16_csp_sa_to_lp_ef_lb`), and the unified synthesis
across non-Siggers CSPs, `LIN_6`, `sepMat4` `SDP-EF` rank separation, and Roberson–Seppelt
`SA_{3k} ⪰ Lasserre_k` (`lpef_vs_sdpef_and_lasserre_synthesis`). -/
theorem extended_formulations_clrs_lrs_lasserre_pillar :
    (type_of% @sa_pseudoExpectation_blocks_juntaLPEF) ∧
    (type_of% @clrs16_sa_degree_to_lp_ef_size_lb) ∧
    (type_of% @clrs16_csp_sa_to_lp_ef_lb) ∧
    (type_of% @lpef_vs_sdpef_and_lasserre_synthesis) :=
  ⟨@sa_pseudoExpectation_blocks_juntaLPEF,
   @clrs16_sa_degree_to_lp_ef_size_lb,
   @clrs16_csp_sa_to_lp_ef_lb,
   lpef_vs_sdpef_and_lasserre_synthesis⟩

/-! ## Pillar 4: Published Proof-Complexity, Expander `SoS`, & Natural-Proofs Anchors -/

/-- **Pillar 4 (`algebraic_csp_published_anchors_and_barriers_pillar`):**
links Pillars 1–3 directly with `PNP.ProofComplexityMeetsAlgebraAtlas`, Grigoriev–Schoenebeck
expander `SoS` degree/size lower bounds (`ExpanderSoSLowerBounds`), the `KMOW '17` subexponential
envelope & `𝔽₂` RREF separation (`KMOW17RandomCSPSoSDegreeCore`), and the Razborov–Rudich
Natural-Proofs barrier (`NaturalProofsBarrier`). -/
theorem algebraic_csp_published_anchors_and_barriers_pillar :
    (type_of% @PNP.ProofComplexityMeetsAlgebraAtlas.proof_complexity_meets_algebra_atlas) ∧
    (type_of% @PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb) ∧
    (type_of% @PNP.ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb) ∧
    (type_of% @PNP.KMOW17RandomCSPSoSDegreeCore.kmow_envelope_subexp_sandwich) ∧
    (type_of% @PNP.KMOW17RandomCSPSoSDegreeCore.f2_linear_csp_sos_vs_rref_separation) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) :=
  ⟨PNP.ProofComplexityMeetsAlgebraAtlas.proof_complexity_meets_algebra_atlas,
   @PNP.ExpanderSoSLowerBounds.explicitExpander_sos_degree_lb,
   PNP.ExpanderSoSLowerBounds.expander_sos_exp_monomial_size_lb,
   @PNP.KMOW17RandomCSPSoSDegreeCore.kmow_envelope_subexp_sandwich,
   PNP.KMOW17RandomCSPSoSDegreeCore.f2_linear_csp_sos_vs_rref_separation,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier⟩

/-! ## Master Capstone (`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` Isolated Here) -/

/-- **Algebraic CSP Dichotomy, Berkholz `SoS`/`PC`, & Extended-Formulation Grand Atlas Capstone:**
combines Pillars 1–4 with `PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama`
and `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this final capstone. -/
theorem algebraic_csp_dichotomy_proof_atlas_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @siggers_absorbing_and_zhuk_bulatov_pillar) ∧
    (type_of% @berkholz_sos_pc_sa_and_ppinterp_sos_pillar) ∧
    (type_of% @extended_formulations_clrs_lrs_lasserre_pillar) ∧
    (type_of% @algebraic_csp_published_anchors_and_barriers_pillar) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨siggers_absorbing_and_zhuk_bulatov_pillar,
   berkholz_sos_pc_sa_and_ppinterp_sos_pillar,
   extended_formulations_clrs_lrs_lasserre_pillar,
   algebraic_csp_published_anchors_and_barriers_pillar,
   PNP.GrandBarrierSynthesis.unconditional_proved_separations_and_conservativity_panorama,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.AlgebraicCSPDichotomyProofAtlas
