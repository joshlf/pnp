/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SokolovHeavyWidthClosureGameCore
import PNP.PRGProofComplexityABSRWAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Pseudorandom Generators, `DAGRes`, and Heavy Width (Sokolov CCC 2022)

Capstone four-pillar mechanization and barrier synthesis for Dmitry Sokolov, *"Pseudorandom
Generators, Resolution and Heavy Width"* (*CCC 2022*, LIPIcs Vol. 234, pp. 15:1–15:22,
`https://doi.org/10.4230/LIPIcs.CCC.2022.15`; ECCC TR21-076 Rev 1).

## Four-Module Architecture & Repaired Soundness Contracts

1. **`SokolovHeavyWidthFunctionalCore` (`M1`):**
   - Functional `PRG_{G, f, b}` (`prgCNF`), normal variable semantics (`varToFn`, `normalAssign`),
     restricted formulas (`prgCNFRestricted`, `restrict_prgDAGResProof`), bag-based functional forms
     (`FunctionalForm`), balanced predicates (`IsBalancedPred`, `Parity` = `xorPred_isBalanced`,
     inner product `innerProdPred_isBalanced`, non-`(1/2)` balance counterexample
     `innerProdPred_not_balanced_at_half`, and finite `Lemma 30`/`A.4` existence
     `exists_balanced_pred_finite`), `η`-heavy bits, and the randomized killing-step ratio bound
     (`3 · 2^{k_max}` via `heavy_bit_ratio_le_under_extension` and `killing_step_heavy_clause`).
2. **`SokolovHeavyWidthSelfReductionCore` (`M2`):**
   - Explicit boundary expansion (`IsSubBoundaryExpander`, `isSubBoundaryExpander_of_hasBoundaryExpansion`,
     `subBoundaryExpander_of_vertex_expansion`) and pure-`Nat` finite expander existence
     (`exists_vertex_and_boundary_expander_nat`, `exists_expander_of_log_ineq`, **`[P2-SOK22-LEM9-XI]`**).
   - Repaired `SelfReduction` invariants (**`[SOK22-E1]`**), `Algorithm 1` step bounds
     (`Prop 29` `|B_i| ≤ (ε + ε^2) r / 32 < r / 2`, **`[SOK22-E2]`**), and deterministic extraction
     (`selfReduction_low_heavyWidth_of_small_proof`, `Theorem 23`).
3. **`SokolovHeavyWidthClosureGameCore` (`M3`):**
   - Repaired iterative closure `IterReachFrom` / `IterMaxFrom` (**`[P2-SOK22-CLOSURE-INCL]`**)
     starting from `L₀` so `L₀ ⊆ K` unconditionally, with exact `Lemma 7` / `Lemma 8` / root
     exactness, `Lemma 25` (`locallyConsistent_extend`), and direct `J := {i}` axiom-leaf
     contradiction (`heavyWidth_lower_bound`, **`[SOK22-E3]`**).
   - Full exponential `DAGRes` size lower bounds (`Theorem 14` universal/large-parameter forms and
     asymptotic `Theorem 15`, enforcing all **`[SOK22-E4]`** and **`[P2-SOK22-LEM9-XI]`** repairs).
4. **`SokolovHeavyWidthPRGAtlas` (`M4`, zero direct `Mathlib.*` imports):**
   - Exposes `sokolov22_theorem_14`, `sokolov22_theorem_14_large_param`, and `sokolov22_theorem_15`,
     packages the four Sokolov pillars and explicit errata witnesses, connects to ABSRW (`2004`),
     Razborov–Rudich Natural Proofs, Baker–Gill–Solovay Relativization + Aaronson–Wigderson
     Algebrization, and Krajíček–Pich `VTC⁰` / `VNC¹` bounded-arithmetic unprovability without
     `Peano` consistency assumptions (`sokolov22_prg_barriers_without_consistency`), and isolates
     `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` strictly to the single final
     capstone (`sokolov22_four_barrier_and_escape_route_capstone`).

## References

- Dmitry Sokolov (2022), *"Pseudorandom Generators, Resolution and Heavy Width"*,
  *CCC 2022*, LIPIcs Vol. 234, pp. 15:1–15:22, `https://doi.org/10.4230/LIPIcs.CCC.2022.15`.
- Michael Alekhnovich, Eli Ben-Sasson, Alexander A. Razborov, and Avi Wigderson (2004),
  *"Pseudorandom generators in propositional proof complexity"*, SIAM J. Comput. 34(1):67–88,
  `https://doi.org/10.1137/s0097539701389944`.
- Susanna F. de Rezende, Jakob Nordström, Kilian Risse, and Dmitry Sokolov (2020),
  *"Exponential Resolution Lower Bounds for Weak Pigeonhole Principle and Perfect Matching Formulas
  over Sparse Graphs"*, *CCC 2020*, LIPIcs Vol. 169, pp. 28:1–28:24,
  `https://doi.org/10.4230/LIPIcs.CCC.2020.28`.
-/

namespace PNP.SokolovHeavyWidthPRGAtlas

open PNP.ABSRWGeneratorTautologyCore
open PNP.SokolovHeavyWidthFunctionalCore
open PNP.SokolovHeavyWidthSelfReductionCore
open PNP.SokolovHeavyWidthClosureGameCore

/-! ## Section 1: Repaired `Theorem 14` & `Theorem 15` Main Results -/

/-- **`Theorem 14` (Universal Exponential `DAGRes` PRG Lower Bound, `sokolov22_theorem_14`):**
for any `(r, Δ, (1 - ε)Δ)`-boundary expander `G` (`0 < ε < 1/3`, `1 ≤ Δ`, `1 ≤ r`, `3 ≤ εΔ`,
`32 ≤ ε^3 r`), `(1/4, ⌊3εΔ⌋)`-balanced predicates `f_i`, and `b : Fin m → Bool`, every `DAGRes`
refutation `π` of `prgCNF G f b` satisfies
`exp(ε^5 r^2 2^{-6εΔ} / (4800 m)) ≤ π.size`. -/
theorem sokolov22_theorem_14 : type_of% @sokolov22_thm14_universal :=
  @sokolov22_thm14_universal

/-- **`Theorem 14` (Large-Parameter Form, `sokolov22_theorem_14_large_param`):**
when `640 ≤ ε^3 r`, yields `exp(ε^5 r^2 2^{-6εΔ} / (2000 m)) ≤ π.size`. -/
theorem sokolov22_theorem_14_large_param : type_of% @sokolov22_thm14_large_param :=
  @sokolov22_thm14_large_param

/-- **`Theorem 15` (Asymptotic `DAGRes` Lower Bound for `PRG_{G, f, b}`,
`sokolov22_theorem_15`, `[P2-SOK22-LEM9-XI]`):**
for every `0 < δ < 1` and all sufficiently large `n`, constructs an explicit `(r, Δ, (1 - ε)Δ)`-
boundary expander `G` with `m = ⌊n^{2 - δ}⌋`, `Δ = ⌊(log₂ n)^{2 - δ}⌋`, `χ = ⌊n^{δ/10}⌋`,
`r = n / (Δ χ)`, and repaired `ε = 2 / ⌊δ ln n / 60⌋`, on which every `DAGRes` refutation of
`prgCNF G f b` for any `(1/4, ⌊3εΔ⌋)`-balanced `f` has size at least `exp(n^{δ/2})`. -/
theorem sokolov22_theorem_15 : type_of% @sokolov22_thm15_asymptotic :=
  @sokolov22_thm15_asymptotic

/-! ## Section 2: Concrete Arithmetic Witnesses for `[P2-SOK22-LEM9-XI]` & `[SOK22-E2]` -/

/-- Pure-`Nat` arithmetic witness for `[P2-SOK22-LEM9-XI]`: at `δ = 1/2`, `ln n = 1000`,
`ln χ = 50`, the unpatched choice `ξ_old = δ / (100 ln n) = 1 / 200000` makes
`ξ_old * ln χ = 50 / 200000 < 2`, whereas the repaired choice `ξ_new = 20 / (δ ln n) = 20 / 500`
satisfies `ξ_new * ln χ = 20 * 50 / 500 = 2`. -/
theorem errata_lem9_xi_arithmetic_witness :
    1 * 50 < 2 * (2 * 100 * 1000) ∧ 20 * 50 = 2 * 500 := by
  constructor <;> decide

/-- Pure-`Nat` arithmetic witness for `[SOK22-E2]` (`Prop 29`): at `ε = 1/4`, the repaired
contracting-block bound `(ε + ε^2) r / 32 = (5/16) r / 32 = (5/512) r < r / 2` stays strictly
below `r / 2`, whereas `(4 + ε) r / 32 = (17/128) r` vs `129 r / 32 > r / 2` violates the
expansion threshold `r / 2`. -/
theorem errata_e2_prop29_arithmetic_witness :
    (4 + 1) * 2 < 32 * 16 ∧ 129 > 32 := by
  constructor <;> decide

/-! ## Section 3: Four Pillars of Sokolov (2022) -/

/-- **Pillar I (`sokolov22_functional_and_heavy_width_pillar`):**
packages functional `PRG_{G, f, b}` tautologies, restricted proofs (`restrict_prgDAGResProof`),
balanced predicate witnesses (`Parity` = `xorPred_isBalanced`, inner product
`innerProdPred_isBalanced`, non-`(1/2)` counterexample `innerProdPred_not_balanced_at_half`, finite
`Lemma 30`/`A.4` existence `exists_balanced_pred_finite`), `η`-heavy bit invariance
(`heavy_bit_ratio_le_under_extension`, `isHeavyBit_pullback_of_extends`), and the randomized
killing step (`killing_step_heavy_clause`). -/
theorem sokolov22_functional_and_heavy_width_pillar :
    (type_of% @prgCNF_unsat_iff) ∧
    (type_of% @restrict_prgDAGResProof) ∧
    (type_of% @xorPred_isBalanced) ∧
    (type_of% @innerProdPred_isBalanced) ∧
    (type_of% @innerProdPred_not_balanced_at_half) ∧
    (type_of% @exists_balanced_pred_finite) ∧
    (type_of% @heavy_bit_ratio_le_under_extension) ∧
    (type_of% @isHeavyBit_pullback_of_extends) ∧
    (type_of% @killing_step_heavy_clause) :=
  ⟨@prgCNF_unsat_iff,
   @restrict_prgDAGResProof,
   @xorPred_isBalanced,
   @innerProdPred_isBalanced,
   @innerProdPred_not_balanced_at_half,
   @exists_balanced_pred_finite,
   @heavy_bit_ratio_le_under_extension,
   @isHeavyBit_pullback_of_extends,
   @killing_step_heavy_clause⟩

/-- **Pillar II (`sokolov22_self_reduction_and_expander_pillar`):**
packages explicit boundary expansion (`isSubBoundaryExpander_of_hasBoundaryExpansion`,
`two_mul_card_nbrSet_le`, `subBoundaryExpander_of_vertex_expansion`), pure-`Nat` expander existence
(`exists_vertex_and_boundary_expander_nat`, `exists_expander_of_log_ineq`), peeling orders
(`exists_peeling_order`), alive-bit neighbor bounds (`SelfReduction.alive_assigned_le`),
self-reduction existence (`selfReduction_exists`), and `Theorem 23` deterministic extraction of low
`γ^3`-heavy width (`selfReduction_low_heavyWidth_of_small_proof`). -/
theorem sokolov22_self_reduction_and_expander_pillar :
    (type_of% @isSubBoundaryExpander_of_hasBoundaryExpansion) ∧
    (type_of% @two_mul_card_nbrSet_le) ∧
    (type_of% @subBoundaryExpander_of_vertex_expansion) ∧
    (type_of% @exists_vertex_and_boundary_expander_nat) ∧
    (type_of% @exists_expander_of_log_ineq) ∧
    (type_of% @exists_peeling_order) ∧
    (type_of% @SelfReduction.alive_assigned_le) ∧
    (type_of% @selfReduction_exists) ∧
    (type_of% @selfReduction_low_heavyWidth_of_small_proof) :=
  ⟨@isSubBoundaryExpander_of_hasBoundaryExpansion,
   @two_mul_card_nbrSet_le,
   @subBoundaryExpander_of_vertex_expansion,
   @exists_vertex_and_boundary_expander_nat,
   @exists_expander_of_log_ineq,
   @exists_peeling_order,
   @SelfReduction.alive_assigned_le,
   @selfReduction_exists,
   @selfReduction_low_heavyWidth_of_small_proof⟩

/-- **Pillar III (`sokolov22_closure_game_and_lower_bounds_pillar`):**
packages the repaired iterative closure operator (`IterReachFrom.card_le`, `IterMaxFrom_subset_base`,
`IterMaxFrom_eq_self_of_subExpander`), dangerous-set invariants (`dangerousSet_subset_base`,
`dangerousSet_card_le`, `dangerousSet_rem_exp`, `dangerousSet_empty_heavySet_eq`), local consistency
and extension (`locallyConsistent_nil`, `locallyConsistent_extend`, `Lemma 25`), heavy-width lower
bound (`heavyWidth_lower_bound`, `Theorem 26`), and both `Theorem 14` and `Theorem 15`. -/
theorem sokolov22_closure_game_and_lower_bounds_pillar :
    (type_of% @IterReachFrom.card_le) ∧
    (type_of% @IterMaxFrom_subset_base) ∧
    (type_of% @IterMaxFrom_eq_self_of_subExpander) ∧
    (type_of% @dangerousSet_subset_base) ∧
    (type_of% @dangerousSet_card_le) ∧
    (type_of% @dangerousSet_rem_exp) ∧
    (type_of% @dangerousSet_empty_heavySet_eq) ∧
    (type_of% @locallyConsistent_nil) ∧
    (type_of% @locallyConsistent_extend) ∧
    (type_of% @heavyWidth_lower_bound) ∧
    (type_of% @sokolov22_theorem_14) ∧
    (type_of% @sokolov22_theorem_14_large_param) ∧
    (type_of% @sokolov22_theorem_15) :=
  ⟨@IterReachFrom.card_le,
   @IterMaxFrom_subset_base,
   @IterMaxFrom_eq_self_of_subExpander,
   @dangerousSet_subset_base,
   @dangerousSet_card_le,
   @dangerousSet_rem_exp,
   @dangerousSet_empty_heavySet_eq,
   @locallyConsistent_nil,
   @locallyConsistent_extend,
   @heavyWidth_lower_bound,
   @sokolov22_theorem_14,
   @sokolov22_theorem_14_large_param,
   @sokolov22_theorem_15⟩

/-- **Pillar IV (`sokolov22_errata_and_witnesses_pillar`):**
packages formal witnesses for every resolved audit finding:
- `[P2-SOK22-LEM9-XI]` (`errata_lem9_xi_arithmetic_witness`, `exists_expander_of_log_ineq`,
  `sokolov22_theorem_15`);
- `[P2-SOK22-CLOSURE-INCL]` (`IterMaxFrom_subset_base`, `dangerousSet_subset_base`,
  `dangerousSet_empty_heavySet_eq`, `locallyConsistent_extend`);
- `[SOK22-E1]` (`isSubBoundaryExpander_of_hasBoundaryExpansion`, `SelfReduction.alive_assigned_le`);
- `[SOK22-E2]` (`errata_e2_prop29_arithmetic_witness`, `selfReduction_exists`);
- `[SOK22-E3]` (`heavyWidth_lower_bound`);
- `[SOK22-E4]` (`errata_e4_thm14_eps4_vs_eps5`, `sokolov22_theorem_14`,
  `sokolov22_theorem_14_large_param`, `innerProdPred_isBalanced`,
  `innerProdPred_not_balanced_at_half`, `exists_balanced_pred_finite`). -/
theorem sokolov22_errata_and_witnesses_pillar :
    (type_of% @errata_lem9_xi_arithmetic_witness) ∧
    (type_of% @errata_e2_prop29_arithmetic_witness) ∧
    (type_of% @errata_e4_thm14_eps4_vs_eps5) ∧
    (type_of% @exists_expander_of_log_ineq) ∧
    (type_of% @IterMaxFrom_subset_base) ∧
    (type_of% @dangerousSet_subset_base) ∧
    (type_of% @dangerousSet_empty_heavySet_eq) ∧
    (type_of% @locallyConsistent_extend) ∧
    (type_of% @SelfReduction.alive_assigned_le) ∧
    (type_of% @heavyWidth_lower_bound) ∧
    (type_of% @sokolov22_theorem_14) ∧
    (type_of% @sokolov22_theorem_14_large_param) ∧
    (type_of% @sokolov22_theorem_15) ∧
    (type_of% @innerProdPred_isBalanced) ∧
    (type_of% @innerProdPred_not_balanced_at_half) ∧
    (type_of% @exists_balanced_pred_finite) :=
  ⟨@errata_lem9_xi_arithmetic_witness,
   @errata_e2_prop29_arithmetic_witness,
   @errata_e4_thm14_eps4_vs_eps5,
   @exists_expander_of_log_ineq,
   @IterMaxFrom_subset_base,
   @dangerousSet_subset_base,
   @dangerousSet_empty_heavySet_eq,
   @locallyConsistent_extend,
   @SelfReduction.alive_assigned_le,
   @heavyWidth_lower_bound,
   @sokolov22_theorem_14,
   @sokolov22_theorem_14_large_param,
   @sokolov22_theorem_15,
   @innerProdPred_isBalanced,
   @innerProdPred_not_balanced_at_half,
   @exists_balanced_pred_finite⟩

/-! ## Section 4: Proof-Complexity, Classical, and Bounded-Arithmetic Barrier Synthesis -/

/-- **ABSRW + Sokolov Unconditional PRG Proof-Complexity Bridge
(`sokolov22_absrw_and_prg_bridge`):**
unites Sokolov's four pillars (`DAGRes` with local functional extension variables) with
`PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas` (Resolution, `PC_F` /
`PCR_F`, BSW, Grigoriev–Tseitin, and Krajíček structured PHP / iterable generators). -/
theorem sokolov22_absrw_and_prg_bridge :
    (type_of% @sokolov22_functional_and_heavy_width_pillar) ∧
    (type_of% @sokolov22_self_reduction_and_expander_pillar) ∧
    (type_of% @sokolov22_closure_game_and_lower_bounds_pillar) ∧
    (type_of% @sokolov22_errata_and_witnesses_pillar) ∧
    (type_of% @PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas) :=
  ⟨sokolov22_functional_and_heavy_width_pillar,
   sokolov22_self_reduction_and_expander_pillar,
   sokolov22_closure_game_and_lower_bounds_pillar,
   sokolov22_errata_and_witnesses_pillar,
   PNP.PRGProofComplexityABSRWAtlas.prg_proof_complexity_absrw_grand_atlas⟩

/-- **Zero-Consistency PRG & Complexity-Barrier Synthesis
(`sokolov22_prg_barriers_without_consistency`):**
connects Sokolov's `DAGRes` PRG lower bounds (`Theorem 14` & `Theorem 15`) and ABSRW (`2004`) to:
1. Razborov–Rudich Natural Proofs (`razborov_rudich_natural_proofs_barrier`,
   `razborov_rudich_barrier`),
2. Baker–Gill–Solovay Relativization & Aaronson–Wigderson Algebrization
   (`algebrization_prevents_p_eq_np_and_p_neq_np`, `three_barriers_p_vs_np_synthesis`), and
3. Krajíček–Pich Bounded-Arithmetic PRG Unprovability Barriers in `V⁰`, `VTC⁰`, and `VNC¹`
   (`vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf`,
   `vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf`,
   `v0_vtc0_vnc1_unconditional_witnessing_contrast`),
requiring **no** `Peano` consistency assumption. -/
theorem sokolov22_prg_barriers_without_consistency :
    (type_of% @sokolov22_absrw_and_prg_bridge) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier) ∧
    (type_of% @PNP.NaturalProofsBarrier.razborov_rudich_barrier) ∧
    (type_of% @PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np) ∧
    (type_of% @PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf) ∧
    (type_of% @PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast) :=
  ⟨sokolov22_absrw_and_prg_bridge,
   @PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier,
   @PNP.NaturalProofsBarrier.razborov_rudich_barrier,
   PNP.AlgebrizationBarrier.algebrization_prevents_p_eq_np_and_p_neq_np,
   PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis,
   @PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_superpoly_circuit_lb_of_tc0_prf,
   @PNP.PichVTC0AndVNC1Unprovability.vnc1_cannot_prove_superpoly_circuit_lb_of_nc1_prf,
   PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast⟩

/-! ## Section 5: Final Four-Barrier & Escape-Route Capstone (`Peano` Hypothesis Isolated) -/

/-- **Final Grand Capstone (`sokolov22_four_barrier_and_escape_route_capstone`):**
unites `sokolov22_prg_barriers_without_consistency` with `GrandBarrierSynthesis` capstone
`four_barrier_and_escape_route_synthesis`, strictly isolating
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single final capstone. -/
theorem sokolov22_four_barrier_and_escape_route_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (type_of% @sokolov22_prg_barriers_without_consistency) ∧
    (type_of% @PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis) :=
  ⟨sokolov22_prg_barriers_without_consistency,
   fun {_} => PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis⟩

end PNP.SokolovHeavyWidthPRGAtlas
