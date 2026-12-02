/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.RazYehudayoffExpLBAndHierarchy
import PNP.UnrestrictedHomogDepth4Atlas
import PNP.Depth4IMMLowerBoundAtlas
import PNP.ConstantDepthProofHierarchyAtlas

/-!
# Constant-Depth Multilinear Circuits Atlas (Raz–Yehudayoff 2009 Synthesis)

This capstone atlas unites the unconditional formalization of constant-depth syntactically
multilinear arithmetic circuit lower bounds and strict depth hierarchy from
`PNP.ConstDepthMultilinearCircuitCore`, `PNP.RazYehudayoffProductDecompositionCore`, and
`PNP.RazYehudayoffExpLBAndHierarchy` — motivated by Ran Raz and Amir Yehudayoff,
*"Lower Bounds and Separations for Constant Depth Multilinear Circuits"*, *Comput. Complex.*
**18**(2):171–207 (2009), `doi:10.1007/s00037-009-0270-8` (preliminary version *CCC* 2008,
pp. 128–139, `doi:10.1109/ccc.2008.8`) — and positions these results beside the published
algebraic-complexity and constant-depth-hierarchy atlases in `PNP`:

- `PNP.MultilinearCircuitVsFormulaAtlas` (Raz 2004/2006/2009 unbounded-depth multilinear formulas,
  `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`, Jerrum–Snir monotone separations, and
  the algebraic natural proofs barrier);
- `PNP.UnrestrictedHomogDepth4Atlas` (Kumar–Saraf unrestricted homogeneous depth-4 lower bounds via
  projected shifted partial derivatives);
- `PNP.Depth4IMMLowerBoundAtlas` (Fournier–Limaye–Malod–Srinivasan depth-4 lower bounds for
  iterated matrix multiplication `IMM_{n,d}` and Tavenas optimality); and
- `PNP.ConstantDepthProofHierarchyAtlas` (Krajíček 1994 constant-depth propositional proof
  hierarchy `LK_d` and bounded-arithmetic separations).

## Four-Pillar Architecture

1. **Pillar 1 — Circuit Model, Unwinding, Projection, & Rank Primitives
   (`ry09_circuit_and_rank_pillar`):**
   - Exact Kronecker multiplicativity of partial-derivative matrix rank for variable-disjoint
     products (`partMatrix_mul_rank_eq`) and the linear-form rank ceiling `≤ 2`
     (`partMatrix_rank_linear_le_two`).
   - Fan-in-preserving unwinding `MultilinAC0Circuit.exists_sumMLTree` of any alternating
     syntactically multilinear circuit `C` of product depth `≤ d + 1` into a `SumMLTree R n d`,
     and universal projection commutativity `MultilinAC0Circuit.map_eval_project`.
   - Exact full partial-derivative matrix rank `2 ^ m` for paired-sum products
     `∏ k, (X (y k) + X (z k))` (`sumPairProd_partMatrix_rank_eq`) over every field `F`, the
     linear-size depth-2 (`ΠΣ`) circuit `canonicalPairProdCircuit_spec`, and
     `HasAllPartitionFullRank` for `permPoly F n`, `detPoly F n`, and `razWitnessPoly F m`.

2. **Pillar 2 — Product Decomposition & All-Field Rank Upper Bounds
   (`ry09_product_decomp_and_rank_ub_pillar`):**
   - Exact balanced-subset counting (`sum_five_pow_exactBalanced_le`, `card_few_unbalanced_le`) and
     unbalanced-blocks rank deficiency `rank ≤ 2 ^ (m - t / 2)`
     (`blockProd_rank_le_of_unbalanced_blocks`).
   - One-step Cartesian distribution (`ry_decomp_step`) and `d`-step iterative Raz–Yehudayoff
     decomposition (`ry_multi_step_decomp`) along the explicit geometric schedule
     `ryX L A t = (10 * L + 1) ^ t * (L + A)`.
   - Universal ring-homomorphism rank upper bound `ry_constDepth_multilin_rank_ub`, circuit-level
     rank upper bound `ry_circuit_rank_ub`, and existence of a balanced bipartition `(Y, Z)` forcing
     strict rank deficiency `< 2 ^ m` under every specialization (`ry_circuit_exists_lt_full_rank`).

3. **Pillar 3 — Exponential Lower Bounds & Strict Constant-Depth Hierarchy
   (`ry09_exp_lb_and_hierarchy_pillar`):**
   - Master all-field exponential lower bound `2 ^ r ≤ C.size + 1` whenever `ryA m d ≤ r` and
     `3 * (11 * r) ^ (d + 1) ≤ m` (`ry_constDepth_multilin_exp_lb`), yielding explicit exponential
     `2^{Ω(m^{1/(d+1)})}` lower bounds for `permPoly`, `detPoly`, and `razWitnessPoly`
     (`ry_perm_constDepth_exp_lb`, `ry_det_constDepth_exp_lb`, `ry_witness_constDepth_exp_lb`) and
     super-polynomial lower bounds (`ry_constDepth_superpoly_lb`).
   - Explicit product-depth-`(d + 2)` (`depth = 2 * d + 5`) syntactically multilinear hierarchy
     circuit `ryHierarchyCirc F d B` of quadratic size `≤ (8 * B + 8) * N ≤ 16 * (N + 2) ^ 2`
     (`ryHierarchyCirc_spec`) on `N = ryHierVars d B ≤ (2 * B) ^ ((d + 2) * (32 * B + 5))`
     variables (`ryHierVars_le`), proved `HasAllPartitionFullRank` over every field `F`
     (`ryHierarchyPoly_hasAllPartitionFullRank`) via non-crossing 0-hole/1-hole tree clustering.
   - Quantitative exponential separation (`ry_constDepth_multilin_hierarchy`) and strict
     consecutive product-depth hierarchy separating product depth `d + 2` from `≤ d + 1` over every
     field `F`, every `d : Nat`, and every polynomial bound `c * (N + 2) ^ k`
     (`ry_strict_constDepth_hierarchy`), separation of constant-depth multilinear circuits from
     `MultilinearCircuit_poly` and `VP` (`ry_constDepth_sep_from_multilinCirc_and_vp`), and the
     exact base depth-2 (`ΠΣ` vs `ΣΠ`) exponential separation (`ry_base_depth2_piSigma_vs_sigmaPi`).

4. **Pillar 4 — Published Algebraic-Complexity & Constant-Depth Context
   (`ry09_published_bridges_pillar`):**
   - Unites the Raz–Yehudayoff (2009) development with the published atlases
     `raz_multilinear_and_algebraic_separations_atlas`, `unrestricted_homog_depth4_grand_atlas`,
     `depth4_imm_lower_bound_grand_atlas`, and `krajicek_constant_depth_proof_hierarchy_atlas`
     verbatim via `type_of%`.

## Honest Scope Notes

- **All fields, zero extra axioms:** Every lower bound and hierarchy separation in Pillars 1–3 is
  unconditional and holds over **every** field `F` (including characteristic `2` and finite fields).
- **Product-depth exponent accounting:** Circuits in `MultilinAC0Circuit` are alternating
  syntactically multilinear `Σ`/`Π` DAGs graded by `prodDepth ≤ d + 1` (corresponding to `d + 1`
  multiplication layers and alternating depth `≤ 2 * d + 3`). At product depth `d + 1`, our
  explicit root-scale condition `3 * (11 * r) ^ (d + 1) ≤ m` yields the all-field bound
  `2 ^ Ω(m ^ (1 / (d + 1)))` in the primary-variable half-count `m` (so `2 ^ Ω(n ^ (1 / (d + 1)))`
  in `n = 2 * m` primary variables, matching the `2 ^ Ω(n ^ c_Δ)` form of Raz–Yehudayoff 2009
  with explicit elementary constants).
- **Hierarchy selector-variable parameterization:** The strict consecutive separation
  `ry_strict_constDepth_hierarchy` separates product depth `d + 2` (size `≤ 16 * (N + 2) ^ 2`) from
  product depth `≤ d + 1` (size `> c * (N + 2) ^ k`) for every `d`, every `(c, k)`, and every field
  `F` using deterministic region-split selector variables (`N = ryHierVars d B` with `B = s^{d+1}`,
  `m = B^{d+2}`). In terms of primary variables `2 * m`, the separation is exponential
  `2 ^ (s ^ (d + 2) / 33)` (`ry_constDepth_multilin_hierarchy`); in terms of total variable count
  `N`, the size gap is super-polynomial for every fixed `d`, `c`, `k` (choosing `s = 2^L` large
  enough relative to `c, k, d`), whereas the paper's probabilistic construction keeps total
  variables polynomial in `m`.
- **Comparative context:** Boolean `AC⁰` and Krajíček's `LK_d` proof hierarchy in Pillar 4 are
  included as published reference points in the same repository; no reduction between algebraic
  syntactically multilinear circuits and Boolean `AC⁰` or `LK_d` is claimed.
-/

namespace PNP.ConstDepthMultilinearAtlas

open scoped BigOperators
open PNP.PartialDerivMatrixRankBounds
open PNP.MultilinearFormulaAndLogProdCore
open PNP.MultilinearCircuitVsFormulaAtlas
open PNP.ConstDepthMultilinearCircuitCore
open PNP.RazYehudayoffProductDecompositionCore
open PNP.RazYehudayoffExpLBAndHierarchy

/-! ## Section 1: Pillar 1 — Circuit Model, Unwinding, Projection, & Rank Primitives -/

/-- **Pillar 1 (`ry09_circuit_and_rank_pillar`):**
Bundles the core algebraic and circuit-model primitives of `PNP.ConstDepthMultilinearCircuitCore`:
1. Exact Kronecker rank multiplicativity for variable-disjoint products (`partMatrix_mul_rank_eq`);
2. Linear-form partition-matrix rank bound `≤ 2` (`partMatrix_rank_linear_le_two`);
3. Fan-in-preserving unwinding `MultilinAC0Circuit.exists_sumMLTree`;
4. Universal projection commutativity `MultilinAC0Circuit.map_eval_project`;
5. Exact full rank `2 ^ m` for paired-sum products (`sumPairProd_partMatrix_rank_eq`);
6. Linear-size depth-2 (`ΠΣ`) circuit specification (`canonicalPairProdCircuit_spec`); and
7. `HasAllPartitionFullRank` for `permPoly`, `detPoly`, and `razWitnessPoly` over every field. -/
theorem ry09_circuit_and_rank_pillar :
    type_of% @partMatrix_mul_rank_eq ∧
    type_of% @partMatrix_rank_linear_le_two ∧
    type_of% @MultilinAC0Circuit.exists_sumMLTree ∧
    type_of% @MultilinAC0Circuit.map_eval_project ∧
    type_of% @sumPairProd_partMatrix_rank_eq ∧
    type_of% @canonicalPairProdCircuit_spec ∧
    type_of% @permPoly_hasAllPartitionFullRank ∧
    type_of% @detPoly_hasAllPartitionFullRank ∧
    type_of% @razWitnessPoly_hasAllPartitionFullRank :=
  ⟨@partMatrix_mul_rank_eq,
   @partMatrix_rank_linear_le_two,
   @MultilinAC0Circuit.exists_sumMLTree,
   @MultilinAC0Circuit.map_eval_project,
   @sumPairProd_partMatrix_rank_eq,
   @canonicalPairProdCircuit_spec,
   @permPoly_hasAllPartitionFullRank,
   @detPoly_hasAllPartitionFullRank,
   @razWitnessPoly_hasAllPartitionFullRank⟩

/-! ## Section 2: Pillar 2 — Product Decomposition & All-Field Rank Upper Bounds -/

/-- **Pillar 2 (`ry09_product_decomp_and_rank_ub_pillar`):**
Bundles the counting, iterative decomposition, and partial-derivative rank upper bounds of
`PNP.RazYehudayoffProductDecompositionCore`:
1. Exact balanced-subset exponential sum bound (`sum_five_pow_exactBalanced_le`);
2. Few-unbalanced-blocks partition counting bound (`card_few_unbalanced_le`);
3. Unbalanced-blocks rank deficiency `≤ 2 ^ (m - t / 2)`
   (`blockProd_rank_le_of_unbalanced_blocks`);
4. One-step product-depth distribution (`ry_decomp_step`);
5. Multi-step iterative Raz–Yehudayoff decomposition (`ry_multi_step_decomp`);
6. Tree-level universal specialization rank upper bound (`ry_constDepth_multilin_rank_ub`);
7. Circuit-level rank upper bound (`ry_circuit_rank_ub`); and
8. Existence of a strict rank-deficient balanced bipartition
   (`ry_circuit_exists_lt_full_rank`). -/
theorem ry09_product_decomp_and_rank_ub_pillar :
    type_of% @sum_five_pow_exactBalanced_le ∧
    type_of% @card_few_unbalanced_le ∧
    type_of% @blockProd_rank_le_of_unbalanced_blocks ∧
    type_of% @ry_decomp_step ∧
    type_of% @ry_multi_step_decomp ∧
    type_of% @ry_constDepth_multilin_rank_ub ∧
    type_of% @ry_circuit_rank_ub ∧
    type_of% @ry_circuit_exists_lt_full_rank :=
  ⟨@sum_five_pow_exactBalanced_le,
   @card_few_unbalanced_le,
   @blockProd_rank_le_of_unbalanced_blocks,
   @ry_decomp_step,
   @ry_multi_step_decomp,
   @ry_constDepth_multilin_rank_ub,
   @ry_circuit_rank_ub,
   @ry_circuit_exists_lt_full_rank⟩

/-! ## Section 3: Pillar 3 — Exponential Lower Bounds & Strict Constant-Depth Hierarchy -/

/-- **Pillar 3 (`ry09_exp_lb_and_hierarchy_pillar`):**
Bundles the main lower bounds, hierarchy construction, and strict separations of
`PNP.RazYehudayoffExpLBAndHierarchy`:
1. Master all-field exponential lower bound (`ry_constDepth_multilin_exp_lb`);
2. Explicit exponential lower bounds for `permPoly`, `detPoly`, and `razWitnessPoly`
   (`ry_perm_constDepth_exp_lb`, `ry_det_constDepth_exp_lb`, `ry_witness_constDepth_exp_lb`);
3. All-field super-polynomial lower bound (`ry_constDepth_superpoly_lb`);
4. Hierarchy variable bound (`ryHierVars_le`), circuit depth/size spec (`ryHierarchyCirc_spec`),
   and all-partition full rank (`ryHierarchyPoly_hasAllPartitionFullRank`);
5. Quantitative exponential constant-depth separation (`ry_constDepth_multilin_hierarchy`) and
   strict consecutive product-depth hierarchy separating `d + 2` from `≤ d + 1`
   (`ry_strict_constDepth_hierarchy`);
6. Separation from `MultilinearCircuit_poly` and `VP`
   (`ry_constDepth_sep_from_multilinCirc_and_vp`); and
7. Base depth-2 `ΠΣ` vs `ΣΠ` exponential separation (`ry_base_depth2_piSigma_vs_sigmaPi`). -/
theorem ry09_exp_lb_and_hierarchy_pillar :
    type_of% @ry_constDepth_multilin_exp_lb ∧
    type_of% @ry_perm_constDepth_exp_lb ∧
    type_of% @ry_det_constDepth_exp_lb ∧
    type_of% @ry_witness_constDepth_exp_lb ∧
    type_of% @ry_constDepth_superpoly_lb ∧
    type_of% @ryHierVars_le ∧
    type_of% @ryHierarchyCirc_spec ∧
    type_of% @ryHierarchyPoly_hasAllPartitionFullRank ∧
    type_of% @ry_constDepth_multilin_hierarchy ∧
    type_of% @ry_strict_constDepth_hierarchy ∧
    type_of% @ry_constDepth_sep_from_multilinCirc_and_vp ∧
    type_of% @ry_base_depth2_piSigma_vs_sigmaPi :=
  ⟨@ry_constDepth_multilin_exp_lb,
   @ry_perm_constDepth_exp_lb,
   @ry_det_constDepth_exp_lb,
   @ry_witness_constDepth_exp_lb,
   @ry_constDepth_superpoly_lb,
   @ryHierVars_le,
   @ryHierarchyCirc_spec,
   @ryHierarchyPoly_hasAllPartitionFullRank,
   @ry_constDepth_multilin_hierarchy,
   @ry_strict_constDepth_hierarchy,
   @ry_constDepth_sep_from_multilinCirc_and_vp,
   @ry_base_depth2_piSigma_vs_sigmaPi⟩

/-! ## Section 4: Pillar 4 — Published Algebraic-Complexity & Constant-Depth Context -/

/-- **Pillar 4 (`ry09_published_bridges_pillar`):**
Restates verbatim through `type_of%` the four surrounding published atlases in `PNP`:
1. `PNP.MultilinearCircuitVsFormulaAtlas.raz_multilinear_and_algebraic_separations_atlas`
   (unbounded-depth multilinear formulas, `MultilinearFormula_poly ⊊ MultilinearCircuit_poly ⊆ VP`,
   monotone `mVP ⊊ mVNP`/`mVP ⊊ VP`, and the algebraic natural proofs barrier);
2. `PNP.UnrestrictedHomogDepth4Atlas.unrestricted_homog_depth4_grand_atlas` (Kumar–Saraf
   unrestricted homogeneous depth-4 lower bounds via projected shifted partial derivatives);
3. `PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas` (FLMS depth-4 `IMM_{n,d}`
   lower bounds and Tavenas optimality); and
4. `PNP.ConstantDepthProofHierarchyAtlas.krajicek_constant_depth_proof_hierarchy_atlas` (Krajíček
   1994 constant-depth propositional proof hierarchy `LK_d` and bounded-arithmetic separations). -/
theorem ry09_published_bridges_pillar :
    type_of% @PNP.MultilinearCircuitVsFormulaAtlas.raz_multilinear_and_algebraic_separations_atlas ∧
    type_of% @PNP.UnrestrictedHomogDepth4Atlas.unrestricted_homog_depth4_grand_atlas ∧
    type_of% @PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas ∧
    type_of% @PNP.ConstantDepthProofHierarchyAtlas.krajicek_constant_depth_proof_hierarchy_atlas :=
  ⟨PNP.MultilinearCircuitVsFormulaAtlas.raz_multilinear_and_algebraic_separations_atlas,
   PNP.UnrestrictedHomogDepth4Atlas.unrestricted_homog_depth4_grand_atlas,
   PNP.Depth4IMMLowerBoundAtlas.depth4_imm_lower_bound_grand_atlas,
   PNP.ConstantDepthProofHierarchyAtlas.krajicek_constant_depth_proof_hierarchy_atlas⟩

/-! ## Section 5: Grand Unified Raz–Yehudayoff (2009) Constant-Depth Multilinear Atlas -/

/-- **Grand Unified Raz–Yehudayoff (2009) Constant-Depth Multilinear Atlas
(`const_depth_multilinear_ry09_grand_atlas`):**
Conjunction of all four pillars: circuit & rank primitives (`ry09_circuit_and_rank_pillar`),
product decomposition & all-field rank upper bounds (`ry09_product_decomp_and_rank_ub_pillar`),
all-field exponential lower bounds & strict consecutive constant-depth hierarchy
(`ry09_exp_lb_and_hierarchy_pillar`), and surrounding published algebraic/proof-complexity
atlases (`ry09_published_bridges_pillar`). -/
theorem const_depth_multilinear_ry09_grand_atlas :
    type_of% @ry09_circuit_and_rank_pillar ∧
    type_of% @ry09_product_decomp_and_rank_ub_pillar ∧
    type_of% @ry09_exp_lb_and_hierarchy_pillar ∧
    type_of% @ry09_published_bridges_pillar :=
  ⟨ry09_circuit_and_rank_pillar,
   ry09_product_decomp_and_rank_ub_pillar,
   ry09_exp_lb_and_hierarchy_pillar,
   ry09_published_bridges_pillar⟩

end PNP.ConstDepthMultilinearAtlas
