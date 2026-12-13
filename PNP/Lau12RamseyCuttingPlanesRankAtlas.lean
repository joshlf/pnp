/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Lau12FractionalGraphProtectionCore
import PNP.Lau12DiagonalFlipRamseyGraphCore
import PNP.Lau12RamseyCuttingPlanesRankTheorem
import PNP.RamseyProofComplexityAtlas
import PNP.ChvatalGomoryRankBounds
import PNP.BGHMPChvatalGomoryProtectionCore
import PNP.CuttingPlanesVerifierCore
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Ramsey Cutting Planes Rank Lower Bound Atlas (`PNP.Lau12RamseyCuttingPlanesRankAtlas`)

Zero-Mathlib master synthesis module completing the four-module zero-black-box formalization of
Massimo Lauria, *A Rank Lower Bound for Cutting Planes Proofs of Ramsey's Theorem* (*ACM Trans.
Comput. Theory* 8(3):2016, `doi:10.1145/2903266`; *SAT 2013*, LNCS 7962, pp. 299–309,
`doi:10.1007/978-3-642-39071-5_26`; *ECCC TR12-124*, 2012), using strictly `PNP.*` imports:

1. **Section 1 — Concrete Witnesses & `[LAU12-E1..E5]` Sharpness Receipts
   (`lau12_concrete_witnesses`):**
   - Bundles the `[LAU12-E1]` cross-edge overlap witness (`|{0, 1} ∩ {1, 2}| = 1`), the
     `[LAU12-E5]` odd-`|J|` parity and `Lemma 6` polytope counterexamples (`N = 3` and
     `N = 4, I = {0}`), the empty-`J` vacuity counterexample (`N = 2, I = V`), the deterministic
     `K₀ = K₁ = ∅` regime for `k ∈ {4, 5, 6, 7}`, and explicit rank lower bounds at even `k = 4`
     and odd `k = 5`.
2. **Section 2 — Completing `RamseyProofComplexityAtlas` with the Cutting Planes Column
   (`lau12_ramsey_cutting_planes_column_atlas`):**
   - Joins the live `RamseyProofComplexityAtlas` pillars (phase transition, polynomial `TC⁰`-Frege
     and `Frege` refutations, exponential `DAGRes` and `AC⁰`-Frege lower bounds, bounded arithmetic
     and `TFNP`) with the new Cutting Planes / Chvátal–Gomory rank column (`CGRankAtLeast
     (2 ^ (k / 2 - 1) + 1)`, `2 ^ (k / 2 - 1) < cnfCGRank`, and `2 ^ (k / 2 - 1) < cpDivisionDepth π`
     for all `k ≥ 4`, even and odd, and every even `N ≥ 2 ^ (k / 2)`, specifically `N = 4 ^ k`).
3. **Section 3 — Overlapping (`Lau12`) vs. Disjoint (`BGHMP`) Protection Contrast & Clocked
   `ClockedVerifierFor` Type-0 Witness (`lau12_overlapping_vs_bghmp_disjoint_protection_contrast`,
   `lau12_clocked_cpVerifier_witness_atlas`):**
   - Contrasts Lauria's overlapping-coordinate fractional-graph protection (`Lemma 5`, `J₀/J₁`
     parity theorem, `Lemma 6`) against disjoint single-coordinate half-integral and `1/q`-grid
     protection (`halfIntegral_coord_protection_lemma`, `grid_protection_step`).
   - Pairs the live clocked `BinaryMachine` `ClockedVerifierFor coSatWord` Cutting Planes verifier
     `CuttingPlanesVerifierCore.cpVerifier` with the `diagRamseyCNF k (4 ^ k)` division-depth and
     bit-length lower bound `lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb`.
4. **Section 4 — Peano-Free Four-Barrier Fence & Isolated Peano-Conditional Grand Capstone:**
   - Unconditional Peano-free four-barrier fence (`lau12_four_barriers_peano_free`) and Peano-free
     master atlas (`lau12_peano_free_master_atlas`), plus the sole Peano-conditional capstone
     (`lau12_peano_consistent_grand_capstone`).
-/

set_option autoImplicit false

namespace PNP.Lau12RamseyCuttingPlanesRankAtlas

open PNP.Lau12FractionalGraphProtectionCore
open PNP.Lau12DiagonalFlipRamseyGraphCore
open PNP.Lau12RamseyCuttingPlanesRankTheorem

/-! ## Section 1: Concrete Witnesses & `[LAU12-E1..E5]` Sharpness Receipts -/

/-- **Concrete `Lau12` Witnesses & Sharpness Receipts (`lau12_concrete_witnesses`):**
Bundles the `[LAU12-E1]` cross-edge overlap witness, the `[LAU12-E5]` odd-`|J|` parity and
`Lemma 6` polytope counterexamples and empty-`J` vacuity counterexample, deterministic
`K₀ = K₁ = ∅` emptiness for `k = 4, 5, 6, 7`, pure-`Nat` `Eq. (11)` evaluations, and concrete
Cutting Planes rank bounds on `diagRamseyCNF 4 (4 ^ 4)` (even `k = 4`) and
`diagRamseyCNF 5 (4 ^ 5)` (odd `k = 5`). -/
theorem lau12_concrete_witnesses :
    (type_of% @lau12_e1_cross_edge_card_witness) ∧
    (type_of% @lau12_e5_odd_J_parity_counterexample) ∧
    (type_of% @lau12_e5_odd_J_lemma6_counterexample) ∧
    (type_of% @lau12_e5_empty_J_vacuity_counterexample) ∧
    (K0 (2 ^ (4 / 2 - 1)) 4 = ∅ ∧ K1 (2 ^ (4 / 2 - 1)) 4 = ∅) ∧
    (K0 (2 ^ (5 / 2 - 1)) 5 = ∅ ∧ K1 (2 ^ (5 / 2 - 1)) 5 = ∅) ∧
    (K0 (2 ^ (6 / 2 - 1)) 6 = ∅ ∧ K1 (2 ^ (6 / 2 - 1)) 6 = ∅) ∧
    (K0 (2 ^ (7 / 2 - 1)) 7 = ∅ ∧ K1 (2 ^ (7 / 2 - 1)) 7 = ∅) ∧
    (2 * (2 ^ 8 * Nat.choose (2 ^ (8 / 2 - 1)) 8) +
        4 * (2 ^ (8 - 2) * Nat.choose (2 ^ (8 / 2 - 1)) (8 - 1)) < 2 ^ Nat.choose 8 2) ∧
    (2 < PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank
      (PNP.PropositionalRamseyCore.diagRamseyCNF 4 (4 ^ 4))
      (PNP.PropositionalRamseyCore.diagRamseyCNF_unsat_four_pow 4)) ∧
    (2 < PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank
      (PNP.PropositionalRamseyCore.diagRamseyCNF 5 (4 ^ 5))
      (PNP.PropositionalRamseyCore.diagRamseyCNF_unsat_four_pow 5)) :=
  ⟨@lau12_e1_cross_edge_card_witness,
   @lau12_e5_odd_J_parity_counterexample,
   @lau12_e5_odd_J_lemma6_counterexample,
   @lau12_e5_empty_J_vacuity_counterexample,
   lau12_small_k_K0_K1_empty (by decide) (by decide),
   lau12_small_k_K0_K1_empty (by decide) (by decide),
   lau12_small_k_K0_K1_empty (by decide) (by decide),
   lau12_small_k_K0_K1_empty (by decide) (by decide),
   lau12_eq11_nat_bound (by decide),
   (lau12_thm7_four_pow (k := 4) (by decide)).2.1,
   (lau12_thm7_four_pow (k := 5) (by decide)).2.1⟩

/-! ## Section 2: Completing `RamseyProofComplexityAtlas` with the Cutting Planes Column -/

/-- **Master `Lau12` Cutting Planes Rank Package (`Lau12TheoremPackage`):**
Collects every core definition and theorem across `Lau12FractionalGraphProtectionCore`,
`Lau12DiagonalFlipRamseyGraphCore`, and `Lau12RamseyCuttingPlanesRankTheorem`. -/
structure Lau12TheoremPackage : Prop where
  e1_cross_edge : type_of% @lau12_e1_cross_edge_card_witness
  lemma5_shift_parity : type_of% @lau12_lemma5_shift_parity
  lemma5_odd_protects : type_of% @lau12_lemma5_odd_protects
  j0_j1_even_parity : type_of% @lau12_j0_j1_even_parity_sum
  even_all_pairs_dotQ_int : type_of% @lau12_even_all_pairs_implies_dotQ_int
  e5_odd_J_parity_ce : type_of% @lau12_e5_odd_J_parity_counterexample
  e5_odd_J_lemma6_ce : type_of% @lau12_e5_odd_J_lemma6_counterexample
  e5_empty_J_vacuity_ce : type_of% @lau12_e5_empty_J_vacuity_counterexample
  lemma6_cgProtected : type_of% @lau12_lemma6_cgProtected
  e3_cgStep_conicClosure : type_of% @lau12_e3_cgStep_to_conicClosure_holdsQ
  lemma6_overlapping : type_of% @lau12_lemma6_overlapping_protection
  protection_self_mem : type_of% @lau12_isProtectionSet_self_mem
  nonDiag_complement : type_of% @nonDiagColor_complement
  det_nonmono : type_of% @hasSmallerBeforePair_both_colors
  kSubset_trichotomy_thm : type_of% @kSubset_trichotomy
  card_K0 : type_of% @card_K0_eq
  card_K1 : type_of% @card_K1_eq
  toggle_counting : type_of% @card_filter_agree_on_finset.{0}
  badSamples_K0 : type_of% @card_badSamples_K0
  badSamples_K1 : type_of% @card_badSamples_K1
  eq11_nat_bound : type_of% @lau12_eq11_nat_bound
  small_k_empty : type_of% @lau12_small_k_K0_K1_empty
  claim1_exists_model : type_of% @lau12_claim1_exists_model
  model_both_edges : type_of% @diagFlipRamseyModel_both_edges
  eq6_bridge : type_of% @fracSol_diagRamseyCNF_iff
  model_fracSol : type_of% @modelFracGraph_fracSol
  extend_compPairExt : type_of% @extendModel_isCompPairExt
  delayer_induction : type_of% @lau12_delayer_induction
  allHalf_in_cgPolytope : type_of% @lau12_allHalf_in_cgPolytope
  thm7_general_even : type_of% @lau12_thm7_general_even
  thm7_four_pow : type_of% @lau12_thm7_four_pow
  cp_depth_lt_size : type_of% @cpDivisionDepth_lt_size
  cpVerifier_depth_bitlen_lb : type_of% @lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb

/-- Canonical inhabited witness of `Lau12TheoremPackage` verified using only standard Lean 4
axioms (`propext`, `Classical.choice`, `Quot.sound`). -/
theorem lau12_theorem_package : Lau12TheoremPackage :=
  ⟨@lau12_e1_cross_edge_card_witness,
   @lau12_lemma5_shift_parity,
   @lau12_lemma5_odd_protects,
   @lau12_j0_j1_even_parity_sum,
   @lau12_even_all_pairs_implies_dotQ_int,
   @lau12_e5_odd_J_parity_counterexample,
   @lau12_e5_odd_J_lemma6_counterexample,
   @lau12_e5_empty_J_vacuity_counterexample,
   @lau12_lemma6_cgProtected,
   @lau12_e3_cgStep_to_conicClosure_holdsQ,
   @lau12_lemma6_overlapping_protection,
   @lau12_isProtectionSet_self_mem,
   @nonDiagColor_complement,
   @hasSmallerBeforePair_both_colors,
   @kSubset_trichotomy,
   @card_K0_eq,
   @card_K1_eq,
   @card_filter_agree_on_finset.{0},
   @card_badSamples_K0,
   @card_badSamples_K1,
   @lau12_eq11_nat_bound,
   @lau12_small_k_K0_K1_empty,
   @lau12_claim1_exists_model,
   @diagFlipRamseyModel_both_edges,
   @fracSol_diagRamseyCNF_iff,
   @modelFracGraph_fracSol,
   @extendModel_isCompPairExt,
   @lau12_delayer_induction,
   @lau12_allHalf_in_cgPolytope,
   @lau12_thm7_general_even,
   @lau12_thm7_four_pow,
   @cpDivisionDepth_lt_size,
   @lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb⟩

/-- **Completed Ramsey Proof-Complexity Atlas (`lau12_ramsey_cutting_planes_column_atlas`):**
Completes `PNP.RamseyProofComplexityAtlas` with the Cutting Planes / Chvátal–Gomory rank column,
juxtaposing:
- `DAGRes` & `AC⁰`-Frege super-polynomial size lower bounds (`ramsey_proof_complexity_and_tfnp_atlas`),
- `TC⁰`-Frege & `Frege` polynomial-size refutations (`ramsey_lexProd_and_frege_upper_bounds_atlas`),
- Bounded-arithmetic & `TFNP` landscape (`ramsey_tfnp_and_bounded_arith_atlas`), and
- Lauria's exponential-in-`k` (`≥ 2 ^ (k / 2 - 1) + 1`) Cutting Planes rank and division-depth
  lower bound on `diagRamseyCNF k (4 ^ k)` for every `k ≥ 4` (even and odd). -/
theorem lau12_ramsey_cutting_planes_column_atlas :
    (type_of% @PNP.RamseyProofComplexityAtlas.ramsey_phase_transition_atlas) ∧
    (type_of% @PNP.RamseyProofComplexityAtlas.ramsey_lexProd_and_frege_upper_bounds_atlas) ∧
    (type_of% @PNP.RamseyProofComplexityAtlas.ramsey_pudlak_pullback_and_lower_bounds_atlas) ∧
    (type_of% @PNP.RamseyProofComplexityAtlas.ramsey_tfnp_and_bounded_arith_atlas) ∧
    (type_of% @PNP.RamseyProofComplexityAtlas.ramsey_proof_complexity_and_tfnp_atlas) ∧
    (type_of% @lau12_allHalf_in_cgPolytope) ∧
    (type_of% @lau12_thm7_general_even) ∧
    (type_of% @lau12_thm7_four_pow) :=
  ⟨@PNP.RamseyProofComplexityAtlas.ramsey_phase_transition_atlas,
   @PNP.RamseyProofComplexityAtlas.ramsey_lexProd_and_frege_upper_bounds_atlas,
   @PNP.RamseyProofComplexityAtlas.ramsey_pudlak_pullback_and_lower_bounds_atlas,
   @PNP.RamseyProofComplexityAtlas.ramsey_tfnp_and_bounded_arith_atlas,
   @PNP.RamseyProofComplexityAtlas.ramsey_proof_complexity_and_tfnp_atlas,
   @lau12_allHalf_in_cgPolytope,
   @lau12_thm7_general_even,
   @lau12_thm7_four_pow⟩

/-! ## Section 3: Overlapping (`Lau12`) vs. Disjoint (`BGHMP`) Protection & `ClockedVerifierFor` -/

/-- **Overlapping (`Lau12`) vs. Disjoint (`BGHMP`) Chvátal–Gomory Protection Contrast:**
Contrasts Lauria's overlapping-coordinate fractional-graph protection (`lau12_lemma6_cgProtected`,
`lau12_lemma6_overlapping_protection`, where each vertex-pair move simultaneously fixes `2|I| + 1`
overlapping edge variables via parity cancellation across even `|V \ I| ≥ 2`) with the disjoint
single-coordinate half-integral protection (`halfIntegral_coord_protection_lemma`) and `1/q`-grid
protection (`grid_protection_step`, `cnfCGRank_eq_min_depth`) of BGHMP (2006), both plugging into
the same `ChvatalGomoryRankBounds.cg_protection_step` engine. -/
theorem lau12_overlapping_vs_bghmp_disjoint_protection_contrast :
    (type_of% @PNP.ChvatalGomoryRankBounds.cg_protection_step) ∧
    (type_of% @PNP.ChvatalGomoryRankBounds.halfIntegral_coord_protection_lemma) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.grid_protection_step) ∧
    (type_of% @PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank_eq_min_depth) ∧
    (type_of% @PNP.ChvatalGomoryRankCore.cpProof_divisionDepth_le_iff_hasCGRefutation) ∧
    (type_of% @lau12_lemma6_cgProtected) ∧
    (type_of% @lau12_e3_cgStep_to_conicClosure_holdsQ) ∧
    (type_of% @lau12_lemma6_overlapping_protection) :=
  ⟨@PNP.ChvatalGomoryRankBounds.cg_protection_step,
   @PNP.ChvatalGomoryRankBounds.halfIntegral_coord_protection_lemma,
   @PNP.BGHMPChvatalGomoryProtectionCore.grid_protection_step,
   @PNP.BGHMPChvatalGomoryProtectionCore.cnfCGRank_eq_min_depth,
   @PNP.ChvatalGomoryRankCore.cpProof_divisionDepth_le_iff_hasCGRefutation,
   @lau12_lemma6_cgProtected,
   @lau12_e3_cgStep_to_conicClosure_holdsQ,
   @lau12_lemma6_overlapping_protection⟩

/-- **Type-0 `ClockedVerifierFor` Cutting Planes Witness (`lau12_clocked_cpVerifier_witness_atlas`):**
Pairs the concrete clocked `BinaryMachine` verifier `CuttingPlanesVerifierCore.cpVerifier :
ClockedVerifierFor coSatWord` (soundness and completeness on canonical CNF encodings) with the
`Lau12` division-depth and bit-length lower bound on `diagRamseyCNF k (4 ^ k)`. -/
theorem lau12_clocked_cpVerifier_witness_atlas :
    Nonempty (PNP.OptimalProofSystems.ClockedVerifierFor PNP.OptimalProofSystems.coSatWord) ∧
    (type_of% @PNP.CuttingPlanesVerifierCore.cpVerifier_accepts_formula_iff) ∧
    (type_of% @PNP.CuttingPlanesVerifierCore.cpVerifier_accepts_cnf_sound) ∧
    (type_of% @PNP.CuttingPlanesVerifierCore.cpVerifier_complete_cnf) ∧
    (type_of% @cpDivisionDepth_lt_size) ∧
    (type_of% @lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb) :=
  ⟨⟨PNP.CuttingPlanesVerifierCore.cpVerifier⟩,
   @PNP.CuttingPlanesVerifierCore.cpVerifier_accepts_formula_iff,
   @PNP.CuttingPlanesVerifierCore.cpVerifier_accepts_cnf_sound,
   @PNP.CuttingPlanesVerifierCore.cpVerifier_complete_cnf,
   @cpDivisionDepth_lt_size,
   @lau12_cpVerifier_diagRamsey_depth_and_bitlen_lb⟩

/-! ## Section 4: Peano-Free Four-Barrier Fence & Isolated Peano-Conditional Capstone -/

/-- **Peano-Free Four-Barrier Fence (`lau12_four_barriers_peano_free`):**
Pairs the relativization/algebrization synthesis, Razborov–Rudich natural proofs barrier, Pich
`VTC⁰` / `VNC¹` bounded-arithmetic unprovability and witnessing contrast, and choice-free
constructive separations with zero Peano consistency assumption. -/
theorem lau12_four_barriers_peano_free :
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) ∧
    (type_of% @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free) :=
  ⟨@PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_circuitLB_of_nc1_refutation_resistant,
   @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast,
   @PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free⟩

/-- **Peano-Free Master Atlas (`lau12_peano_free_master_atlas`):**
Unites the concrete `Lau12` witnesses, `Lau12TheoremPackage`, the completed Ramsey proof-complexity
Cutting Planes column, the overlapping-vs-disjoint protection contrast, the clocked
`ClockedVerifierFor` Cutting Planes witness, and the Peano-free four-barrier fence. -/
theorem lau12_peano_free_master_atlas :
    (type_of% @lau12_concrete_witnesses) ∧
    Lau12TheoremPackage ∧
    (type_of% @lau12_ramsey_cutting_planes_column_atlas) ∧
    (type_of% @lau12_overlapping_vs_bghmp_disjoint_protection_contrast) ∧
    (type_of% @lau12_clocked_cpVerifier_witness_atlas) ∧
    (type_of% @lau12_four_barriers_peano_free) :=
  ⟨@lau12_concrete_witnesses,
   lau12_theorem_package,
   @lau12_ramsey_cutting_planes_column_atlas,
   @lau12_overlapping_vs_bghmp_disjoint_protection_contrast,
   @lau12_clocked_cpVerifier_witness_atlas,
   @lau12_four_barriers_peano_free⟩

/-- **Isolated Peano-Conditional Grand Capstone (`lau12_peano_consistent_grand_capstone`):**
The sole theorem across the four-module `Lau12` suite assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`, pairing the Peano-free master atlas
with `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`. -/
theorem lau12_peano_consistent_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @lau12_peano_free_master_atlas) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨@lau12_peano_free_master_atlas,
   @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.Lau12RamseyCuttingPlanesRankAtlas
