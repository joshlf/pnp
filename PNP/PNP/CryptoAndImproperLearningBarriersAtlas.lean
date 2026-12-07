/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KearnsValiantRSABlumDFACore
import PNP.KharitonovUniformMQTC0Hardness
import PNP.PittValiantAndRandomKCNFDNFHardness
import PNP.Depth3TC0AndPRFFrontier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.BeameCookHooverTC0Division
import PNP.HesseAllenderBarringtonUniformIMUL
import PNP.BussTreeContractionFormulaEval
import PNP.FactoringAndModularRootsAtlas
import PNP.AtseriasPolynomialRefutationThreshold
import PNP.NaturalProofsBarrier
import PNP.GrandBarrierSynthesis

/-!
# Cryptographic & Improper Learning Barriers Atlas (`KV '94`, `Kharitonov '93`, `PV '88`, `DSS '16`)

This capstone atlas synthesizes our formalization of cryptographic learning hardness,
proper-vs.-improper learning separations, average-case refutation reductions, and their structural
bridges to constant-depth arithmetic circuits, Razborov–Rudich natural proofs, `VTC⁰`/`VNC¹`
unprovability, and subcritical Sum-of-Squares / Sherali–Adams proof-complexity lower bounds:

- Kearns and Valiant, *Cryptographic Limitations on Learning Boolean Formulae and Finite
  Automata*, *J. ACM* 41(1):67–95 (1994), `doi:10.1145/174644.174647`, contrasted with Angluin,
  *Learning Regular Sets from Queries and Counterexamples*, *Inf. Comput.* 75(2):87–106 (1987),
  `doi:10.1016/0890-5401(87)90052-6`;
- Kharitonov, *Cryptographic Hardness of Distribution-Specific Learning*, *STOC '93*,
  `doi:10.1145/167088.167197`, paired with Naor and Reingold, *Number-Theoretic Constructions of
  Efficient Pseudo-Random Functions*, *J. ACM* 51(2):231–262 (2004), `doi:10.1145/972639.972643`;
- Pitt and Valiant, *Computational Limitations on Learning from Examples*, *J. ACM*
  35(4):965–984 (1988), `doi:10.1145/48014.63140`;
- Alekhnovich, *More on Average Case vs Approximation Complexity*, *FOCS '03*,
  `doi:10.1109/SFCS.2003.1238204`, Feige, *Relations Between Average Case Complexity and
  Approximation Complexity*, *STOC '02*, `doi:10.1145/509907.509985`, and Daniely and
  Shalev-Shwartz, *Complexity Theoretic Limitations on Learning DNF's*, *COLT '16*, PMLR
  49:808–818 (`https://proceedings.mlr.press/v49/daniely16.html`).

We explicitly credit the external formalizations in
`https://github.com/google-deepmind/formal-papers` (`ThresholdCircuitLearning.lean`, conjecture
only) and `https://github.com/cslib-community/cslib-frontier` (`NaorReingold/PRF.lean`,
`CryptoHardness/GGM.lean`).

## Architecture (Three Pillars + Grand Capstone)

1. **Pillar 1 — Kearns–Valiant RSA / Blum-QR / DFA Learning Hardness & `NC¹` / `ZPP` Anchors
   (`kv94_blum_rsa_dfa_learning_pillar`):**
   Unites the Blum `p ≡ q ≡ 3 (mod 4)` unique-QR permutation, `-1 ∉ QR_N`, the non-Blum `N = 65`
   counterexample (`decide`), the RSA & Blum-QR representation-independent PAC reductions, Angluin
   `MQ + EQ` DFA learnability (`obsTable_distinct_rows_le_states`), `NC¹` formula evaluation
   (`BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction`), and the Rabin–Jeřábek two-way
   `ZPP` equivalence (`FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar`).
2. **Pillar 2 — Kharitonov Uniform `MQ` `TC⁰` Hardness, `TC⁰` Arithmetic, & `VTC⁰`/`VNC¹`
   Unprovability (`kharitonov_tc0_prf_vtc0_unprovability_pillar`):**
   Unites the exact unqueried-bit involution Markov bound, `kharitonov93_prf_blocks_uniform_mq_learning`,
   `kharitonov93_depth3_tc0_trifecta`, `BeameCookHooverTC0Division.{powTC0_spec, divModTC0_spec}`
   + `HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec` (`tc0_modular_power_and_crt_bridge`),
   Razborov–Rudich natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` &
   `Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`), and Pich's
   `VTC⁰`/`VNC¹` `KPT` unprovability (`vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`), contrasted with `AC⁰` Fourier truncation
   (`sign_disagree_le_sq_error`).
3. **Pillar 3 — Pitt–Valiant Proper/Improper Separation, Random `K`-SAT/XOR Improper DNF Hardness,
   & Subcritical `SoS`/`SA` Lower Bounds (`pitt_valiant_and_random_ksat_improper_dnf_pillar`):**
   Unites `pitt_valiant_kcoloring_iff_kterm_dnf`, `kterm_dnf_to_kcnf_equiv`,
   `improper_kcnf_elimination_sound`, the concrete `K_3` separation witness (`decide`),
   `alekhnovich03_noisy_3xor_to_improper_learning_hardness`, `dss16_clause_sat_iff_dual_dnf`,
   `dss16_improper_dnf_hardness_from_random_ksat_refutation`, and unconditional subcritical
   `SoS`/`SA` degree & size lower bounds
   (`AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb`).
4. **Final Capstone (`crypto_and_improper_learning_barriers_grand_atlas`):**
   Isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to this single
   capstone theorem, uniting Pillars 1–3 with
   `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`.
-/

namespace PNP.CryptoAndImproperLearningBarriersAtlas

/-! ## Pillar 1: Kearns–Valiant RSA / Blum-QR / DFA Hardness & `NC¹` / `ZPP` Anchors -/

/-- **Pillar 1 (`kv94_blum_rsa_dfa_learning_pillar`):**
Unites Blum `p ≡ q ≡ 3 (mod 4)` unique-QR bijection & `-1 ∉ QR_N`, the valid Blum witnesses
`N = 77, 209`, the non-Blum counterexample `N = 65` (`decide`), distinct-root factoring,
Kearns–Valiant '94 RSA and Blum-QR representation-independent weak PAC reductions, Angluin '87
`MQ + EQ` DFA non-vacuity separation, `NC¹` tree-contraction formula evaluation
(`BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction`), and the Rabin–Jeřábek `ZPP`
factoring/square-root equivalence (`FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar`). -/
theorem kv94_blum_rsa_dfa_learning_pillar :
    (type_of% @PNP.KearnsValiantRSABlumDFACore.blum_neg_one_not_square) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.blum_sq_bijective_on_qr) ∧
    (type_of% PNP.KearnsValiantRSABlumDFACore.blum_77_209_witnesses) ∧
    (type_of% PNP.KearnsValiantRSABlumDFACore.non_blum_65_counterexample) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.blum_distinct_sqrt_splits_modulus) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_rsa_bit_prediction) ∧
    (type_of% @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_blum_qr_bit_prediction) ∧
    (type_of% PNP.KearnsValiantRSABlumDFACore.angluin87_mq_eq_vs_kv94_pac_separation) ∧
    (type_of% @PNP.BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction) ∧
    (type_of% PNP.FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar) :=
  ⟨@PNP.KearnsValiantRSABlumDFACore.blum_neg_one_not_square,
   @PNP.KearnsValiantRSABlumDFACore.blum_sq_bijective_on_qr,
   PNP.KearnsValiantRSABlumDFACore.blum_77_209_witnesses,
   PNP.KearnsValiantRSABlumDFACore.non_blum_65_counterexample,
   @PNP.KearnsValiantRSABlumDFACore.blum_distinct_sqrt_splits_modulus,
   @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_rsa_bit_prediction,
   @PNP.KearnsValiantRSABlumDFACore.kv94_weak_pac_breaks_blum_qr_bit_prediction,
   PNP.KearnsValiantRSABlumDFACore.angluin87_mq_eq_vs_kv94_pac_separation,
   @PNP.BussTreeContractionEval.bfvp_in_nc1_via_tree_contraction,
   PNP.FactoringAndModularRootsAtlas.rabin_jerabek_zpp_equivalence_pillar⟩

/-! ## Pillar 2: Kharitonov Uniform-`MQ` `TC⁰` Hardness, Modular Arithmetic, & `VTC⁰`/`VNC¹` Unprovability -/

/-- **Pillar 2 (`kharitonov_tc0_prf_vtc0_unprovability_pillar`):**
Unites the exact unqueried-bit involution symmetry and Markov bound, Kharitonov '93 uniform-`MQ`
weak-learning hardness under PRFs, the depth-3 `TC⁰` learning / natural-proof / `VTC⁰` `KPT`
unprovability trifecta, the `TC⁰` modular-powering & two-level CRT arithmetic bridge
(`BeameCookHooverTC0Division.{powTC0_spec, divModTC0_spec}`,
`HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec`), `AC⁰` Fourier truncation contrast,
Razborov–Rudich natural proofs (`NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
`Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf`), and Pich's `VTC⁰` and
`VNC¹` (`Frege`) unprovability theorems. -/
theorem kharitonov_tc0_prf_vtc0_unprovability_pillar :
    (type_of% @PNP.KharitonovUniformMQTC0Hardness.unqueried_agree_sum_exact_half) ∧
    (type_of% @PNP.KharitonovUniformMQTC0Hardness.uniformHits_mq_markov_bound) ∧
    (type_of% @PNP.KharitonovUniformMQTC0Hardness.kharitonov93_prf_blocks_uniform_mq_learning) ∧
    (type_of% @PNP.KharitonovUniformMQTC0Hardness.kharitonov93_depth3_tc0_trifecta) ∧
    (type_of% PNP.KharitonovUniformMQTC0Hardness.tc0_modular_power_and_crt_bridge) ∧
    (type_of% @PNP.KharitonovUniformMQTC0Hardness.sign_disagree_le_sq_error) ∧
    (type_of% @PNP.BeameCookHooverTC0Division.powTC0_spec) ∧
    (type_of% @PNP.BeameCookHooverTC0Division.divModTC0_spec) ∧
    (type_of% @PNP.HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) :=
  ⟨@PNP.KharitonovUniformMQTC0Hardness.unqueried_agree_sum_exact_half,
   @PNP.KharitonovUniformMQTC0Hardness.uniformHits_mq_markov_bound,
   @PNP.KharitonovUniformMQTC0Hardness.kharitonov93_prf_blocks_uniform_mq_learning,
   @PNP.KharitonovUniformMQTC0Hardness.kharitonov93_depth3_tc0_trifecta,
   PNP.KharitonovUniformMQTC0Hardness.tc0_modular_power_and_crt_bridge,
   @PNP.KharitonovUniformMQTC0Hardness.sign_disagree_le_sq_error,
   @PNP.BeameCookHooverTC0Division.powTC0_spec,
   @PNP.BeameCookHooverTC0Division.divModTC0_spec,
   @PNP.HesseAllenderBarringtonUniformIMUL.habTwoLevelCRT_spec,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.Depth3TC0AndPRFFrontier.no_natural_proof_against_depth3_tc0_under_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf⟩

/-! ## Pillar 3: Pitt–Valiant Proper/Improper Split, Random `K`-SAT/XOR Hardness, & `SoS`/`SA` Bounds -/

/-- **Pillar 3 (`pitt_valiant_and_random_ksat_improper_dnf_pillar`):**
Unites Pitt–Valiant '88 exact `k`-Coloring ↔ `k`-Term DNF reduction, distributivity into `k`-CNF,
improper `k`-CNF elimination soundness, the concrete `K_3` separation witness (`decide`),
Alekhnovich '03 noisy `3`-XOR improper learning hardness, Daniely–Shalev-Shwartz '16 / Feige '02
conditional improper DNF learning hardness from random `K`-SAT refutation, and unconditional
subcritical `m ≤ n^{3/2 - ε}` `SoS`/`SA` degree & size lower bounds
(`AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb`). -/
theorem pitt_valiant_and_random_ksat_improper_dnf_pillar :
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.pitt_valiant_kcoloring_iff_kterm_dnf) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.kterm_dnf_to_kcnf_equiv) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.improper_kcnf_elimination_sound) ∧
    (type_of% PNP.PittValiantAndRandomKCNFDNFHardness.pitt_valiant_k3_separation_witness) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.alekhnovich03_noisy_3xor_to_improper_learning_hardness) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.dss16_clause_sat_iff_dual_dnf) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.dss16_improper_dnf_hardness_from_random_ksat_refutation) ∧
    (type_of% @PNP.PittValiantAndRandomKCNFDNFHardness.atserias_sos_sa_subcritical_evidence_for_feige_dss) ∧
    (type_of% @PNP.AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb) :=
  ⟨@PNP.PittValiantAndRandomKCNFDNFHardness.pitt_valiant_kcoloring_iff_kterm_dnf,
   @PNP.PittValiantAndRandomKCNFDNFHardness.kterm_dnf_to_kcnf_equiv,
   @PNP.PittValiantAndRandomKCNFDNFHardness.improper_kcnf_elimination_sound,
   PNP.PittValiantAndRandomKCNFDNFHardness.pitt_valiant_k3_separation_witness,
   @PNP.PittValiantAndRandomKCNFDNFHardness.alekhnovich03_noisy_3xor_to_improper_learning_hardness,
   @PNP.PittValiantAndRandomKCNFDNFHardness.dss16_clause_sat_iff_dual_dnf,
   @PNP.PittValiantAndRandomKCNFDNFHardness.dss16_improper_dnf_hardness_from_random_ksat_refutation,
   @PNP.PittValiantAndRandomKCNFDNFHardness.atserias_sos_sa_subcritical_evidence_for_feige_dss,
   @PNP.AtseriasPolynomialRefutationThreshold.atserias_subcritical_sos_sa_3halves_lb⟩

/-! ## Final Capstone: Unified Cryptographic Learning & Complexity-Barrier Synthesis -/

/-- **Grand Cryptographic & Improper Learning Barriers Capstone
(`crypto_and_improper_learning_barriers_grand_atlas`):**
Master synthesis uniting Pillars 1–3 with the four-barrier complexity synthesis
`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. The Peano arithmetic consistency
assumption `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` is isolated strictly to
this final capstone theorem. -/
theorem crypto_and_improper_learning_barriers_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% kv94_blum_rsa_dfa_learning_pillar) ∧
    (type_of% kharitonov_tc0_prf_vtc0_unprovability_pillar) ∧
    (type_of% pitt_valiant_and_random_ksat_improper_dnf_pillar) ∧
    (type_of% PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨kv94_blum_rsa_dfa_learning_pillar,
   kharitonov_tc0_prf_vtc0_unprovability_pillar,
   pitt_valiant_and_random_ksat_improper_dnf_pillar,
   PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.CryptoAndImproperLearningBarriersAtlas
