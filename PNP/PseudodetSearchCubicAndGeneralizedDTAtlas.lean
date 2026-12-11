/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.CDM23MultiOutputQueryCubicTheorem
import PNP.CDM23BoundarySearchAndGeneralizedDTCore
import PNP.CDM23PolarizedHypercubeColoringTheorem
import PNP.GGR13PseudodeterministicQueryAndClassCore
import PNP.GIP21PseudodetSearchAndFind1Core
import PNP.GIP21ExpanderXORAndColoringCore
import PNP.AFS24ParityDecisionTreeCore
import PNP.ABSRWBoundaryExpansion
import PNP.NaturalProofsBarrier
import PNP.AlgebrizationBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# CDM '23 Cubic Pseudodeterministic Derandomization, Generalized-DT Separations, & Polarized Colorings Atlas

Capstone synthesis of Arkadev Chattopadhyay, Yogesh Dahiya, and Meena Mahajan, *Query Complexity of
Search Problems*, *48th International Symposium on Mathematical Foundations of Computer Science
(MFCS 2023)*, LIPIcs Vol. 272, Art. 34, pp. 34:1–34:15
(`https://doi.org/10.4230/LIPIcs.MFCS.2023.34`; ECCC TR23-039; journal version *Computational
Complexity* 34, 2025, `https://doi.org/10.1007/s00037-025-00266-7`), with zero direct Mathlib
imports in this atlas module, zero external black-boxes, and full explicit proofs of all six
verified repairs and counterexamples (`[CDM23-E1]` through `[CDM23-E6]`):

1. **Pillar 1 — Multi-Output Query Measures, Output-Independent Cubic Derandomization (`Theorem 3.1`,
   `Theorem 3.2`), & Conditional Lifting Functor (`Claim 5.1`)
   (`PNP.CDM23MultiOutputQueryCubicTheorem`):**
   - Multi-output sensitivity, block sensitivity, polarized variants (`s`, `bs`, `s_b`, `bs_b`),
     certificate complexity (`C`, `C_b`), and color-certificate extrema (`ρ_1`, `ρ_2`) with explicit
     empty-fiber and singleton-range guards (`[CDM23-E2]`).
   - Exact Yao minimax margin `(k - d) / (2 k) > 1 / 3 ↔ 3 d < k` (`[CDM23-E1]`, `k = 4, d = 1`
     witness) proving `bs(f) ≤ 3 · R_{1/3}^{dt}(f)` on arbitrary promise domains, together with
     `C(f) ≤ s(f) · bs(f)`, `C(f) ≤ D^{dt}(f) ≤ ρ_1(f) · ρ_2(f) ≤ C(f)^2`, and
     `D^{dt}(f) ≤ 2 · C(f) · bs(f)` (Theorem 3.1(1)–(4)).
   - **Theorem 3.2 (`totalSearch_detDT_le_54_pseudodet_cube`):** output-independent cubic
     derandomization `D^{dt}(S) ≤ 54 · psD_{1/3}^{dt}(S)^3` for every total search relation `S`,
     strictly sharpening `GGR '13`'s `162 · q^4` bound (`cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3`,
     `cdm23_cubic_strictly_beats_ggr13_quartic`).
   - **Claim 5.1 (`claim5_1_depth_lift`, `claim5_1_size_lift`):** fully polymorphic conditional
     lifting functor over any compositional `QueryModel` (instantiated on standard `QueryDT`,
     `AndDT`, and `ParityDT`).

2. **Pillar 2 — `BalancedFind1`, Read-Once Boundary-Expander Search Lower Bounds, & Generalized
   `AND`/`Parity`-DT Separations (`Proposition 4.1`, `Section 4`, `Theorems 6.1, 6.3, 6.6`)
   (`PNP.CDM23BoundarySearchAndGeneralizedDTCore`):**
   - **Proposition 4.1:** `BalancedFind1` exhibits `R_{1/3}^{dt} ≤ 2` vs `D^{dt} = n / 2` and
     `psD_{1/3}^{dt} = Ω(n^{1/3})` via Theorem 3.2.
   - **`[CDM23-E3]` repair & Proof-Complexity-Free Boundary-Expander Search Lower Bounds:**
     read-once pre-pruning (`pruneReadOnce`) paired with bottom-up redundant-node elimination
     (`pruneRedundant_valid_cnf`), verified with an explicit 2-variable 4-clause counterexample to
     non-read-once pruning (`cdm23_e3_non_read_once_pruning_counterexample`), 3-line
     `(r, 1)`-boundary-expander `r`-satisfiability (`cnf_r_sat_of_boundary_expander`, zero Hall's
     theorem), `searchCNF_detDT_ge_boundary_exp`, `searchCNF_pseudodet_cuberoot_lb`, and the
     companion unique-neighbor peeling lower bound `xorSearch_detDT_ge_boundary_exp` bridged
     directly to `ABSRWBoundaryExpansion.explicitExpanderMat` and
     `GIP21ExpanderXORAndColoringCore.exists_gip21_expander_xor` (`O(1)` vs `Ω(n^{1/3})` `TFNP^{dt}`
     separation without Nullstellensatz or Huang's sensitivity theorem).
   - **Generalized `AND`-DT Separation (`Theorem 6.1`, `Corollary 6.2`, `Theorem 6.3`, `[CDM23-E4]`):**
     zero-fixing adversary proving `bs_0(f) ≤ 3 · R_{1/3}^{\wedge-dt}(f)` (`andDT_rand_ge_bs0_div_three`),
     repaired `ApproxHamWt` pseudodeterministic lower bound `n - 2 ⌊n / 10⌋ ≤ 3 d` and
     `4 n ≤ 15 d` (`approxHamWt_andDT_pseudodet_lb`), and unconditional `K = 675` Chebyshev
     `O(1)` randomized upper bound (`approxHamWt_randDT_and_andDT_const_ub`).
   - **Generalized `Parity`-DT Exponential Separation (`Theorem 6.6`, `[CDM23-E5]`):**
     exact `D^{\oplus-dt}(SearchOR) = n` via `𝔽₂`-kernel pigeonhole (`searchOR_detPDT_eq_n`) vs
     repaired `psD_{1/3}^{\oplus-dt}(SearchOR) ≤ ⌈log₂ n⌉ · ⌈log₂(3 ⌈log₂ n⌉)⌉ + 1` valid across
     all `n ≥ 2` on both `0^n` and `x ≠ 0^n` (`searchOR_pseudodetPDT_ub`), with explicit small-`n`
     witness (`cdm23_e5_small_n_witness`).

3. **Pillar 3 — Constructive Polarized Hypercube Coloring (`Theorem 7.3`, `Algorithm 1`,
   `[CDM23-E6]`) & `PromiseFIND1` `Ω(n^{1/3})` Lower Bound
   (`PNP.CDM23PolarizedHypercubeColoringTheorem`):**
   - Exact integer cube root `floorCbrt` and strict odd/even margin invariants
     `t (t - 1)^2 < t^3` and `2 (t - 1)^3 + 2 ≤ 2 t^3` (`[CDM23-E6]`).
   - Complete constructive formalization of `Algorithm 1` (`alg1Run`) proving
     `properColoring_exists_polarized_bs0_or_bs1_cuberoot`: every promise-domain proper coloring of
     `{0, 1}^n` has a point `β` with `|β| ≥ n / 2` satisfying `bs_0^{X}(φ, β) ≥ ⌊(n / 2)^{1/3}⌋`
     or `bs_1^{X}(φ, β) ≥ ⌊(n / 2)^{1/3}⌋`.
   - Deterministic branch witnesses for all three non-trivial exits of `Algorithm 1`: `n = 16`
     (`line21_bs0` and `line12_bs1`) and `n = 54` (`line16_s0`).
   - Direct self-contained combinatorial `Ω(n^{1/3})` lower bound on `PromiseFIND1`
     (`promiseFind1_pseudodet_cuberoot_lb`) without expanders, Nullstellensatz, or Huang's theorem.

4. **Comparative Cross-Paper Synthesis, Peano-Free Four-Barrier Fence, & Isolated Peano Capstone
   (`Sections 1–3`):**
   - Synthesizes `GGR '13 → CDM '23` (`O(q^4) → 54 q^3`), `GIP '21` vs `CDM '23` hypercube colorings
     and `FIND1` lower bounds, `ABSRW` explicit expanders, and `AFS '24` parity decision trees.
   - Couples the repository's four barrier anchors (relativization, algebrization, natural proofs,
     and `VTC⁰`/`VNC¹` unprovability) with `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`
     strictly isolated to `cdm23_peano_consistent_grand_barrier_capstone`.

## References

- Arkadev Chattopadhyay, Yogesh Dahiya, and Meena Mahajan (2023), *Query Complexity of Search
  Problems*, *MFCS 2023*, LIPIcs Vol. 272, Art. 34, pp. 34:1–34:15
  (`https://doi.org/10.4230/LIPIcs.MFCS.2023.34`; journal version *Computational Complexity* 34,
  2025, `https://doi.org/10.1007/s00037-025-00266-7`).
- Oded Goldreich, Shafi Goldwasser, and Dana Ron (2013), *On the Possibilities and Limitations of
  Pseudodeterministic Algorithms*, *ITCS 2013* (`https://doi.org/10.1145/2422436.2422453`).
- Shafi Goldwasser, Russell Impagliazzo, Toniann Pitassi, and Rahul Santhanam (2021), *On the
  Pseudo-Deterministic Query Complexity of NP Search Problems*, *CCC 2021*
  (`https://doi.org/10.4230/LIPIcs.CCC.2021.36`).
- Yaroslav Alekseev, Yuval Filmus, and Alexander Smal (2024), *Lifting Dichotomies*, *CCC 2024*
  (`https://doi.org/10.4230/LIPIcs.CCC.2024.9`).
-/

set_option autoImplicit false

namespace PNP.PseudodetSearchCubicAndGeneralizedDTAtlas

/-! ## Section 1: Pillars 1–3, Flagship Headline, & Cross-Paper Synthesis Bridges -/

/-- **Pillar 1 (`cdm23_pillar1_multioutput_cubic_and_lifting`):**
multi-output query complexity relations (`Theorem 3.1(1)–(4)` with `[CDM23-E1]` exact Yao margin
and `[CDM23-E2]` empty-fiber / singleton-range guards), output-independent cubic total search
derandomization `D^{dt}(S) ≤ 54 · psD_{1/3}^{dt}(S)^3` (`Theorem 3.2`, sharpening `GGR '13`'s
`162 · q^4`), and the conditional lifting functor `Claim 5.1` (`depth` and `size`). -/
theorem cdm23_pillar1_multioutput_cubic_and_lifting :
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.colorCert_empty_fiber) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.rho2_eq_zero_of_le_one) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cert_le_sens_mul_bs) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_e1_exact_yao_margin) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_e1_k4_d1_witness) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.bs_le_three_mul_randDT_on_dom) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.bs_le_three_mul_randDT) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cert_le_detDT) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_rho1_mul_rho2) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_cert_sq) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_two_mul_cert_mul_bs) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_multioutput_le_54_randDT_cube) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.totalSearch_detDT_le_54_pseudodet_cube) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_cubic_strictly_beats_ggr13_quartic) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_surjective_range_cap) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_depth_lift) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_size_lift) :=
  ⟨@PNP.CDM23MultiOutputQueryCubicTheorem.colorCert_empty_fiber,
   @PNP.CDM23MultiOutputQueryCubicTheorem.rho2_eq_zero_of_le_one,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cert_le_sens_mul_bs,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_e1_exact_yao_margin,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_e1_k4_d1_witness,
   @PNP.CDM23MultiOutputQueryCubicTheorem.bs_le_three_mul_randDT_on_dom,
   @PNP.CDM23MultiOutputQueryCubicTheorem.bs_le_three_mul_randDT,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cert_le_detDT,
   @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_rho1_mul_rho2,
   @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_cert_sq,
   @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_le_two_mul_cert_mul_bs,
   @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_multioutput_le_54_randDT_cube,
   @PNP.CDM23MultiOutputQueryCubicTheorem.totalSearch_detDT_le_54_pseudodet_cube,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_cubic_strictly_beats_ggr13_quartic,
   @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_surjective_range_cap,
   @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_depth_lift,
   @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_size_lift⟩

/-- **Pillar 2 (`cdm23_pillar2_boundary_search_and_generalized_dt`):**
`BalancedFind1` (`Proposition 4.1`), read-once pre-pruning + redundant-node elimination
(`[CDM23-E3]` + 2-variable counterexample), 3-line `(r, 1)`-boundary-expander `r`-satisfiability,
proof-complexity-free `SearchCNF` and `SearchXOR` boundary-expander lower bounds (bridged to
`ABSRW` and `GIP '21`), `AND`-DT `Theorem 6.1`, `Corollary 6.2`, and `ApproxHamWt` separation
`Theorem 6.3` (`[CDM23-E4]`), and `Parity`-DT `SearchOR` exponential separation `Theorem 6.6`
(`[CDM23-E5]`). -/
theorem cdm23_pillar2_boundary_search_and_generalized_dt :
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_rand_ub) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_det_ub) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_det_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_pseudodet_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cnf_boundary_expander_of_vertex_expander) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cnf_r_sat_of_boundary_expander) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.pruneRedundant_valid_cnf) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e3_non_read_once_pruning_counterexample) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_detDT_ge_boundary_exp) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_pseudodet_cuberoot_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.xorSearch_detDT_ge_boundary_exp) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.absrw_explicitExpander_xorSearch_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.gip21_expander_xorSearch_cdm23_separation) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_rand_ge_bs0_div_three) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_pseudodet_ge_min_bs0_div_three) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_s0_ge) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_andDT_pseudodet_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_randDT_and_andDT_const_ub) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_detPDT_eq_n) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e5_small_n_witness) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_pseudodetPDT_ub) :=
  ⟨@PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_rand_ub,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_det_ub,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_det_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_pseudodet_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cnf_boundary_expander_of_vertex_expander,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cnf_r_sat_of_boundary_expander,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.pruneRedundant_valid_cnf,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e3_non_read_once_pruning_counterexample,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_detDT_ge_boundary_exp,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_pseudodet_cuberoot_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.xorSearch_detDT_ge_boundary_exp,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.absrw_explicitExpander_xorSearch_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.gip21_expander_xorSearch_cdm23_separation,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_rand_ge_bs0_div_three,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_pseudodet_ge_min_bs0_div_three,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_s0_ge,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_andDT_pseudodet_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_randDT_and_andDT_const_ub,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_detPDT_eq_n,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e5_small_n_witness,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_pseudodetPDT_ub⟩

/-- **Pillar 3 (`cdm23_pillar3_polarized_hypercube_coloring_and_find1`):**
exact cube-root and `[CDM23-E6]` strict-margin arithmetic across odd and even `n`, constructive
`Algorithm 1` proving `Theorem 7.3` (`properColoring_exists_polarized_bs0_or_bs1_cuberoot` and
global `GIP '21` specialization), deterministic branch witnesses at `n = 16` (`line21_bs0` and
`line12_bs1`) and `n = 54` (`line16_s0`), and the direct combinatorial `Ω(n^{1/3})` lower bound on
`PromiseFIND1` (`promiseFind1_pseudodet_cuberoot_lb`). -/
theorem cdm23_pillar3_polarized_hypercube_coloring_and_find1 :
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.floorCbrt_half_spec) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.cdm23_e6_strict_margin) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.cdm23_e6_odd_even_witness) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.properHypercubeColoring_to_promise) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.min_one_block_gives_zero_sens_singletons) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.properColoring_exists_polarized_bs0_or_bs1_cuberoot) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.gip21_properColoring_polarized_cuberoot) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n16_line21_bs0) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n16_line12_bs1) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n54_line16_s0) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.promiseFind1_pseudodet_cuberoot_lb) :=
  ⟨@PNP.CDM23PolarizedHypercubeColoringTheorem.floorCbrt_half_spec,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.cdm23_e6_strict_margin,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.cdm23_e6_odd_even_witness,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.properHypercubeColoring_to_promise,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.min_one_block_gives_zero_sens_singletons,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.properColoring_exists_polarized_bs0_or_bs1_cuberoot,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.gip21_properColoring_polarized_cuberoot,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n16_line21_bs0,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n16_line12_bs1,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.alg1_witness_n54_line16_s0,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.promiseFind1_pseudodet_cuberoot_lb⟩

/-- **Flagship CDM '23 Headline Theorem (`cdm23_flagship_pseudodet_cubic_and_gen_dt_headline`):**
flat projection uniting `Theorem 3.1(1)–(4)`, `Theorem 3.2` (`54 · q^3`), `Proposition 4.1`,
proof-complexity-free `SearchCNF` / `SearchXOR` boundary-expander lower bounds, `Claim 5.1`,
`Theorem 6.1`, `Corollary 6.2`, `Theorem 6.3` (`ApproxHamWt` `O(1)` vs `Ω(n)`), `Theorem 6.6`
(`SearchOR` `n` vs `O(log n log log n)`), `Theorem 7.3` (polarized `Ω(n^{1/3})` proper hypercube
coloring), `PromiseFIND1` `Ω(n^{1/3})` lower bound, and the `[CDM23-E3]` counterexample. -/
theorem cdm23_flagship_pseudodet_cubic_and_gen_dt_headline :
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.detDT_multioutput_le_54_randDT_cube) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.totalSearch_detDT_le_54_pseudodet_cube) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_depth_lift) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_pseudodet_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e3_non_read_once_pruning_counterexample) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_pseudodet_cuberoot_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.gip21_expander_xorSearch_cdm23_separation) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_rand_ge_bs0_div_three) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_andDT_pseudodet_lb) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_randDT_and_andDT_const_ub) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_detPDT_eq_n) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_pseudodetPDT_ub) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.properColoring_exists_polarized_bs0_or_bs1_cuberoot) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.promiseFind1_pseudodet_cuberoot_lb) :=
  ⟨@PNP.CDM23MultiOutputQueryCubicTheorem.detDT_multioutput_le_54_randDT_cube,
   @PNP.CDM23MultiOutputQueryCubicTheorem.totalSearch_detDT_le_54_pseudodet_cube,
   @PNP.CDM23MultiOutputQueryCubicTheorem.claim5_1_depth_lift,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.balancedFind1_pseudodet_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.cdm23_e3_non_read_once_pruning_counterexample,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchCNF_pseudodet_cuberoot_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.gip21_expander_xorSearch_cdm23_separation,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.andDT_rand_ge_bs0_div_three,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_andDT_pseudodet_lb,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.approxHamWt_randDT_and_andDT_const_ub,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_detPDT_eq_n,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.searchOR_pseudodetPDT_ub,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.properColoring_exists_polarized_bs0_or_bs1_cuberoot,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.promiseFind1_pseudodet_cuberoot_lb⟩

/-- **Comparative Cross-Paper Synthesis Bridge (`cdm23_vs_ggr13_gip21_afs24_absrw_bridge`):**
unites `CDM '23` side by side with its four upstream / sibling repository anchors:
1. **`GGR '13 → CDM '23` Cubic Sharpening:** pairs `ggr13_total_pseudodet_det_query_o_q4` (`162 · q^4`)
   and `promiseGap_2query_vs_det_lb` against `cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3`
   (`54 · q^3`) and `cdm23_cubic_strictly_beats_ggr13_quartic`;
2. **`GIP '21` vs `CDM '23` Expander `k`-XOR, `FIND1`, & Hypercube Colorings:** contrasts `GIP '21`'s
   unpolarized `Ω(√n)` expander/Nullstellensatz/Huang bounds (`theorem4_find1_separation`,
   `corollary8_biregular_xor_separation`, `theorem14_hypercube_proper_coloring_bs`) with `CDM '23`'s
   elementary combinatorial polarized `bs_0`/`bs_1` `Ω(n^{1/3})` bounds
   (`gip21_expander_xorSearch_cdm23_separation`, `gip21_properColoring_polarized_cuberoot`,
   `promiseFind1_pseudodet_cuberoot_lb`) and `FIND1` upper bound (`find1_rand_ub`,
   `theorem3_find1_completeness`);
3. **`ABSRW` Explicit Boundary Expanders:** bridges `ABSRWBoundaryExpansion.explicitExpanderMat_boundary_expander`
   into `absrw_explicitExpander_xorSearch_lb`;
4. **`AFS '24` Parity Decision Trees:** pairs `afs24_zs10_pdtDepth_le_parityCert_sq` and
   `afs24_thm5_11_andOr_pdtSize_lb` alongside `SearchOR`'s exponential deterministic-vs-pseudodeterministic
   `Parity`-DT separation (`searchOR_detPDT_eq_n`, `searchOR_pseudodetPDT_ub`). -/
theorem cdm23_vs_ggr13_gip21_afs24_absrw_bridge :
    (type_of% @PNP.GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4) ∧
    (type_of% @PNP.GGR13PseudodeterministicQueryAndClassCore.promiseGap_2query_vs_det_lb) ∧
    (type_of% @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.find1_rand_ub) ∧
    (type_of% @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation) ∧
    (type_of% @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs) ∧
    (type_of% @PNP.CDM23PolarizedHypercubeColoringTheorem.gip21_properColoring_polarized_cuberoot) ∧
    (type_of% @PNP.ABSRWGenerator.explicitExpanderMat_boundary_expander) ∧
    (type_of% @PNP.CDM23BoundarySearchAndGeneralizedDTCore.absrw_explicitExpander_xorSearch_lb) ∧
    (type_of% @PNP.AFS24ParityDecisionTreeCore.afs24_zs10_pdtDepth_le_parityCert_sq) ∧
    (type_of% @PNP.AFS24ParityDecisionTreeCore.afs24_thm5_11_andOr_pdtSize_lb) :=
  ⟨@PNP.GGR13PseudodeterministicQueryAndClassCore.ggr13_total_pseudodet_det_query_o_q4,
   @PNP.GGR13PseudodeterministicQueryAndClassCore.promiseGap_2query_vs_det_lb,
   @PNP.CDM23MultiOutputQueryCubicTheorem.cdm23_sharpens_ggr13_total_pseudodet_det_query_54_q3,
   @PNP.GIP21PseudodetSearchAndFind1Core.find1_rand_ub,
   @PNP.GIP21PseudodetSearchAndFind1Core.theorem3_find1_completeness,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem4_find1_separation,
   @PNP.GIP21ExpanderXORAndColoringCore.corollary8_biregular_xor_separation,
   @PNP.GIP21ExpanderXORAndColoringCore.theorem14_hypercube_proper_coloring_bs,
   @PNP.CDM23PolarizedHypercubeColoringTheorem.gip21_properColoring_polarized_cuberoot,
   @PNP.ABSRWGenerator.explicitExpanderMat_boundary_expander,
   @PNP.CDM23BoundarySearchAndGeneralizedDTCore.absrw_explicitExpander_xorSearch_lb,
   @PNP.AFS24ParityDecisionTreeCore.afs24_zs10_pdtDepth_le_parityCert_sq,
   @PNP.AFS24ParityDecisionTreeCore.afs24_thm5_11_andOr_pdtSize_lb⟩

/-! ## Section 2: Peano-Free Four-Barrier Fence & Master Atlas Package -/

/-- **Peano-Free Four-Barrier Fence (`cdm23_four_barriers_peano_free`):**
couples the relativization and algebrization barriers, Razborov–Rudich natural proofs barrier,
Pich `VTC⁰`/`VNC¹` bounded-arithmetic unprovability and unconditional witnessing contrast, and
choice-free constructive separations with zero Peano consistency assumptions. -/
theorem cdm23_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_depth3_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- Master **CDM '23 Pseudodeterministic Search Cubic & Generalized-DT Atlas** package uniting
Pillars 1–3, the flagship headline projection, the `GGR '13`/`GIP '21`/`ABSRW`/`AFS '24`
comparative bridge, and the Peano-free four-barrier fence. -/
structure CDM23PseudodetSearchAtlasPackage : Prop where
  -- Pillar 1: multi-output measures, Theorem 3.1(1)–(4), Theorem 3.2 (54 q^3), & Claim 5.1.
  pillar1CubicAndLifting : type_of% @cdm23_pillar1_multioutput_cubic_and_lifting
  -- Pillar 2: BalancedFind1, boundary-expander search LBs, AND-DT & Parity-DT separations.
  pillar2BoundaryAndGenDT : type_of% @cdm23_pillar2_boundary_search_and_generalized_dt
  -- Pillar 3: constructive Algorithm 1 polarized coloring (Theorem 7.3), witnesses, & PromiseFIND1 LB.
  pillar3PolarizedColoring : type_of% @cdm23_pillar3_polarized_hypercube_coloring_and_find1
  -- Flat flagship projection of main CDM '23 theorems and counterexample witness.
  headline : type_of% @cdm23_flagship_pseudodet_cubic_and_gen_dt_headline
  -- Side-by-side bridge with GGR '13, GIP '21, ABSRW, and AFS '24.
  crossPaperBridge : type_of% @cdm23_vs_ggr13_gip21_afs24_absrw_bridge
  -- Peano-free four-barrier fence (relativization, algebrization, natural proofs, VTC⁰/VNC¹).
  fourBarriersPeanoFree : type_of% @cdm23_four_barriers_peano_free

/-- **Peano-Free Master Atlas (`cdm23_peano_free_master_atlas`):**
constructive witness of `CDM23PseudodetSearchAtlasPackage` over standard Lean foundations with zero
Peano consistency assumptions. -/
theorem cdm23_peano_free_master_atlas : CDM23PseudodetSearchAtlasPackage where
  pillar1CubicAndLifting := cdm23_pillar1_multioutput_cubic_and_lifting
  pillar2BoundaryAndGenDT := cdm23_pillar2_boundary_search_and_generalized_dt
  pillar3PolarizedColoring := cdm23_pillar3_polarized_hypercube_coloring_and_find1
  headline := cdm23_flagship_pseudodet_cubic_and_gen_dt_headline
  crossPaperBridge := cdm23_vs_ggr13_gip21_afs24_absrw_bridge
  fourBarriersPeanoFree := cdm23_four_barriers_peano_free

/-! ## Section 3: Concrete `decide` Errata Witnesses & Isolated Peano Grand Capstone -/

/-- Concrete `decide` arithmetic witnesses verifying every numerical checkpoint across
`[CDM23-E1]` through `[CDM23-E6]`:
1. `[CDM23-E1]` exact Yao minimax threshold `3 * d < k` at `k = 4, d = 1` (`3 * (4 - 1) > 2 * 4`,
   i.e., `3 / 8 > 1 / 3`) and `54 · q^3 < 162 · q^4` cubic-vs-quartic sharpening (`q = 1, 10`);
2. `[CDM23-E4]` `ApproxHamWt` Chebyshev sample count `K = 675` (`900 = 30^2`, `3 * 225 = 675`,
   `4 * 675 = 2700 = 3 * 900`, `n = 20` margin `20 + 30 ≤ 30 * (20 / 10)`) and restored `1 / 3`
   Corollary 6.2 factor (`4 * 15 = 15 * 4`, `3 * 5 = 15`);
3. `[CDM23-E5]` `SearchOR` repaired repetition ceiling `k = ⌈log₂(3 ⌈log₂ n⌉)⌉` at `n = 2` and
   `n = 4` (`3 * 1 ≤ 2^2`, `3 * 2 ≤ 2^3`);
4. `[CDM23-E6]` Algorithm 1 strict promise-domain margins across odd and even `n` (`n = 16, 17, 54,
   55`: `2 * 1^2 < 2^3`, `3 * 2^2 < 3^3`, `2 * 1^3 + 2 ≤ 2 * 2^3`, `2 * 2^3 + 2 ≤ 2 * 3^3`,
   `2 * (17 - 2 * 1^2) ≥ 17`, `2 * (55 - 3 * 2^2) ≥ 55`). -/
theorem cdm23_numerical_and_errata_decide_witnesses :
    (3 * 1 < 4) ∧
    (3 * (4 - 1) > 2 * 4) ∧
    (54 * 1 ^ 3 < 162 * 1 ^ 4) ∧
    (54 * 10 ^ 3 < 162 * 10 ^ 4) ∧
    (30 ^ 2 = 900) ∧
    (4 * 675 = 3 * 900) ∧
    (20 + 30 ≤ 30 * (20 / 10)) ∧
    (3 * 5 = 15) ∧
    (3 * 1 ≤ 2 ^ 2) ∧
    (3 * 2 ≤ 2 ^ 3) ∧
    (2 * (2 - 1) ^ 2 < 2 ^ 3) ∧
    (3 * (3 - 1) ^ 2 < 3 ^ 3) ∧
    (2 * (2 - 1) ^ 3 + 2 ≤ 2 * 2 ^ 3) ∧
    (2 * (3 - 1) ^ 3 + 2 ≤ 2 * 3 ^ 3) ∧
    (2 * (17 - 2 * (2 - 1) ^ 2) ≥ 17) ∧
    (2 * (55 - 3 * (3 - 1) ^ 2) ≥ 55) := by
  decide

/-- **Isolated Peano-Consistent Grand Barrier Capstone
(`cdm23_peano_consistent_grand_barrier_capstone`):**
the *sole* theorem across the CDM '23 four-module suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with the repository's four-barrier and escape-route synthesis
(`GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`). -/
theorem cdm23_peano_consistent_grand_barrier_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @cdm23_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@cdm23_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.PseudodetSearchCubicAndGeneralizedDTAtlas
