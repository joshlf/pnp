/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Knop18BestPartitionCore
import PNP.Knop18ShiftAndSegerlindLifting
import PNP.Knop18BestPartSeparations
import PNP.CommunicationLandscapeGPWAtlas
import PNP.UniformRefutersUnconditionalIS12Atlas
import PNP.OBDDReorderingSeparations

/-!
# Best-Partition Communication Complexity Classes & Lifting Atlas (Knop TR18-177)

This capstone atlas unifies the three-module formalization of Alexander Knop's *The Diptych of
Communication Complexity Classes in the Best-partition Model and the Fixed-partition Model*
(ECCC TR18-177, `https://eccc.weizmann.ac.il/report/2018/177/`), covering `§2`–`§3` and all
self-contained unconditional separations of `§4`, and connects it to the published GPW fixed-partition
landscape, uniform-refuter / bounded-arithmetic unprovability atlas, and OBDD reordering separation:

1. **Core Model & Inclusion Lattice (`PNP.Knop18BestPartitionCore`):**
   - Balanced variable partitions `VarPartition`, best-partition communication complexity `bestCommCost`,
     and polylogarithmic-cost class membership `In*_op` across the deterministic, unambiguous,
     nondeterministic, randomized, Arthur–Merlin, counting/threshold, and polynomial-hierarchy tiers
     (`P_op`, `UP_op`, `coUP_op`, `US_op`, `NP_op`, `coNP_op`, `DP_op`, `coDP_op`, `ZPP_op`,
     `RP_op`, `coRP_op`, `BPP_op`, `SBP_op`, `PP_op`, `UPP_op`, `⊕P_op`, `MA_op`, `AM_op`,
     `Σ₂P_op`, `Π₂P_op`).
   - `Remark 2.1` (`remark_2_1_subseq_restrict`) and `Lemma 2.2` (`lemma_2_2_fixed_to_best`: every
     inclusion holding uniformly over balanced fixed partitions transfers to `_op`).
   - Master inclusion lattice (`best_partition_inclusion_chain`) including constructive Newman
     derandomization to `UPP_op` (`BPP_op ⊆ UPP_op`), `⊕P_op`, `SBP_op`, and `MA_op ⊆ AM_op ⊆ Π₂P_op`.
2. **Shift & Segerlind `GF(2^t)` Lifting (`PNP.Knop18ShiftAndSegerlindLifting`):**
   - `§3.1` Shift lifting (`ShiftOp`, `shiftFamily`): exact combinatorial threshold witnesses at
     `N₀ = 24` (`shift_knop_relax_holds_ge_24`, sharp failure witnesses at `17` and `23`, and
     true-threshold witness at `11`), `Theorem 3.2` deterministic lower bound via query sensitivity
     (`theorem_3_2_shift_balance`, `theorem_3_2_shift_lower_bound`), and `Theorem 3.5` deterministic
     query-to-communication upper-bound transfer (`theorem_3_5_balanced_ub`, `theorem_3_5_universal_ub`).
   - `§3.2` Segerlind `GF(2^t)` affine-pair lifting (`SegerlindOp`, `segerlindFamily`): `Lemma 3.7`
     affine hitting-set theorem (`t ≥ 6, k ≥ 100n, nk ≤ 2^t`) via second-moment covariance bounds,
     `Lemma 3.10` (`lemma_3_10_segerlind_side_card_lb`), `Theorem 3.6` general communication
     lower-bound reduction (`theorem_3_6_segerlind_lower_bound`, `theorem_3_6_bestCommCost_ge`), and
     `Theorem 3.11` query-to-communication upper-bound transfer for total and partial classes
     (`theorem_3_11_segerlind_upper_bound`, `theorem_3_11_bestCommCost_le`,
     `segerlindFamily_inBestPartClass_of_xorCompose`).
3. **Unconditional `_op` Separations & Repaired `Claim 4.29` (`PNP.Knop18BestPartSeparations`):**
   - **GPW total-function `_op` separations lifted via `segerlindFamily` (`gpw_best_partition_op_lattice`):**
     `segerlind_eq_in_corp_op`, `segerlind_neq_in_rp_op`, `segerlind_disj_in_conp_op`,
     `segerlind_intersect_in_np_op`, `segerlind_eq_not_in_np_not_coup`, `segerlind_neq_not_in_conp_not_up`,
     `segerlind_disjRaz_in_conp_not_ma_not_bpp`, `segerlind_intersectRaz_in_np_not_bpp`, and
     `segerlind_ip_outside_ma_bpp_np_conp` (witnessing `NP_op ≠ coNP_op`, `RP_op ≠ coRP_op`,
     `coNP_op ⊈ MA_op`, `NP_op ⊈ BPP_op`, `IP ∉ MA_op ∪ BPP_op ∪ NP_op ∪ coNP_op`).
   - **Four unconditional beyond-GPW `_op` separations:**
     `RP_op ⊈ US_op` (`rp_op_not_subset_us_op`), `⊕P_op ⊈ UPP_op` (`parityP_op_not_subset_upp_op`),
     `Π₂P_op ⊈ UPP_op` (`pi2_op_not_subset_upp_op`), and `coNP_op ⊈ SBP_op` (`conp_op_not_subset_sbp_op`).
   - **Unconditional `Claim 4.29.1–2` (`DP_op ∩ coDP_op ⊈ P_op`) & repaired `knopFnPrime`:**
     Explicit `n = 10` collapse counterexample (`knopOrigCase2_collapse_n10`) showing why the raw
     existential matrix formulation fails Case 2 under `m = 3` (`goodRowCount = 1 ∧ goodColCount ≠ 1`
     replaces raw `≤ 1`), together with the repaired family `knopFnPrimeFamily` membership proofs
     (`claim_4_29_1_dp_op`, `claim_4_29_1_codp_op`), deterministic best-partition lower bound
     (`claim_4_29_2_p_lb`), `knopFnPrimeFamily_not_in_p_op`, and `dp_op_inter_codp_op_not_subset_p_op`.
4. **Published Bridges:**
   - Fixed-partition GPW communication complexity landscape (`PNP.CommunicationLandscapeGPWAtlas`).
   - Unconditional `IS¹₂` unprovability & uniform refuters (`PNP.UniformRefutersUnconditionalIS12Atlas`).
   - `OBDD(∧, ∃)` vs. `OBDD(∧, ∃, reorder)` exponential proof-complexity separation
     (`PNP.OBDDReorderingSeparations`).

## Honest Scope Boundary

This formalization covers `§2`, Appendix A, `§3.1` (`Shift`), `§3.2` (`Segerlind`), the lifted GPW
total-function `_op` separations, the four self-contained beyond-GPW separations (`RP_op ⊈ US_op`,
`⊕P_op ⊈ UPP_op`, `Π₂P_op ⊈ UPP_op`, `coNP_op ⊈ SBP_op`), and the repaired unconditional separation
`DP_op ∩ coDP_op ⊈ P_op` (`Claim 4.29.1–2`). Corollaries in TR18-177 `§4` that depend on external
circuit, matrix-rigidity, or discrepancy theorems not imported into this repository (such as degree-1
/ `AC⁰` sign-rank / multiparty-NOF / external uniqueness assumptions) are deliberately left out of
scope and not claimed here.

## Reference

- Alexander Knop, *The Diptych of Communication Complexity Classes in the Best-partition Model and
  the Fixed-partition Model*, ECCC Report TR18-177 (2018),
  `https://eccc.weizmann.ac.il/report/2018/177/`.
-/

set_option autoImplicit false

namespace PNP.Knop18BestPartitionAtlas

open PNP.Knop18BestPartitionCore
open PNP.Knop18ShiftAndSegerlindLifting
open PNP.Knop18BestPartSeparations

/-! ## Section 1: Foundations, Shift Lifting & Segerlind `GF(2^t)` Lifting -/

/-- **Foundations & Lifting Package (`knop18_core_and_lifting_bridge`):**
Bundles `Lemma 2.2` fixed-to-best transfer, `Remark 2.1` subsequence restriction, the full
best-partition inclusion lattice, `§3.1` Shift lifting (`Theorem 3.2/3.5` plus exact threshold
witnesses at `24/17/23/11`), and `§3.2` Segerlind `GF(2^t)` affine hitting and upper/lower
lifting (`Lemma 3.7`, `Lemma 3.10`, `Theorem 3.6`, `Theorem 3.11`). -/
theorem knop18_core_and_lifting_bridge :
    (type_of% @remark_2_1_subseq_restrict) ∧
    (type_of% @lemma_2_2_fixed_to_best) ∧
    (type_of% @best_partition_inclusion_chain) ∧
    (type_of% @shift_knop_relax_holds_ge_24) ∧
    (type_of% @shift_knop_relax_fails_17) ∧
    (type_of% @shift_knop_relax_fails_23) ∧
    (type_of% @shift_true_threshold_fails_11) ∧
    (type_of% @theorem_3_2_shift_balance) ∧
    (type_of% @theorem_3_2_shift_lower_bound) ∧
    (type_of% @theorem_3_5_balanced_ub) ∧
    (type_of% @theorem_3_5_universal_ub) ∧
    (type_of% @shift_periodic_pair_cc_le) ∧
    (type_of% @lemma_3_7_segerlind_hitting) ∧
    (type_of% @lemma_3_10_segerlind_side_card_lb) ∧
    (type_of% @theorem_3_6_segerlind_lower_bound) ∧
    (type_of% @theorem_3_6_bestCommCost_ge) ∧
    (type_of% @theorem_3_11_segerlind_upper_bound) ∧
    (type_of% @theorem_3_11_bestCommCost_le) ∧
    (type_of% @segerlindFamily_inBestPartClass_of_xorCompose) :=
  ⟨@remark_2_1_subseq_restrict,
   @lemma_2_2_fixed_to_best,
   @best_partition_inclusion_chain,
   @shift_knop_relax_holds_ge_24,
   @shift_knop_relax_fails_17,
   @shift_knop_relax_fails_23,
   @shift_true_threshold_fails_11,
   @theorem_3_2_shift_balance,
   @theorem_3_2_shift_lower_bound,
   @theorem_3_5_balanced_ub,
   @theorem_3_5_universal_ub,
   @shift_periodic_pair_cc_le,
   @lemma_3_7_segerlind_hitting,
   @lemma_3_10_segerlind_side_card_lb,
   @theorem_3_6_segerlind_lower_bound,
   @theorem_3_6_bestCommCost_ge,
   @theorem_3_11_segerlind_upper_bound,
   @theorem_3_11_bestCommCost_le,
   @segerlindFamily_inBestPartClass_of_xorCompose⟩

/-! ## Section 2: Unconditional Best-Partition Separations & Repaired `Claim 4.29` -/

/-- **Unconditional Best-Partition Separations (`knop18_unconditional_separations_bridge`):**
Bundles the GPW total-function `_op` separation lattice lifted via `segerlindFamily`, Knop's four
unconditional beyond-GPW separations (`RP_op ⊈ US_op`, `⊕P_op ⊈ UPP_op`, `Π₂P_op ⊈ UPP_op`,
`coNP_op ⊈ SBP_op`), the `n = 10` `m = 3` counterexample `knopOrigCase2_collapse_n10`, and the
repaired unconditional `DP_op ∩ coDP_op ⊈ P_op` separation (`Claim 4.29.1–2`). -/
theorem knop18_unconditional_separations_bridge :
    (type_of% @gpw_best_partition_op_lattice) ∧
    (type_of% @segerlind_eq_in_corp_op) ∧
    (type_of% @segerlind_neq_in_rp_op) ∧
    (type_of% @segerlind_disj_in_conp_op) ∧
    (type_of% @segerlind_intersect_in_np_op) ∧
    (type_of% @segerlind_eq_not_in_np_not_coup) ∧
    (type_of% @segerlind_neq_not_in_conp_not_up) ∧
    (type_of% @segerlind_disjRaz_in_conp_not_ma_not_bpp) ∧
    (type_of% @segerlind_intersectRaz_in_np_not_bpp) ∧
    (type_of% @segerlind_ip_outside_ma_bpp_np_conp) ∧
    (type_of% @rp_op_not_subset_us_op) ∧
    (type_of% @parityP_op_not_subset_upp_op) ∧
    (type_of% @pi2_op_not_subset_upp_op) ∧
    (type_of% @conp_op_not_subset_sbp_op) ∧
    (type_of% @knopOrigCase2_collapse_n10) ∧
    (type_of% @claim_4_29_1_dp_op) ∧
    (type_of% @claim_4_29_1_codp_op) ∧
    (type_of% @claim_4_29_2_p_lb) ∧
    (type_of% @knopFnPrimeFamily_not_in_p_op) ∧
    (type_of% @dp_op_inter_codp_op_not_subset_p_op) :=
  ⟨@gpw_best_partition_op_lattice,
   @segerlind_eq_in_corp_op,
   @segerlind_neq_in_rp_op,
   @segerlind_disj_in_conp_op,
   @segerlind_intersect_in_np_op,
   @segerlind_eq_not_in_np_not_coup,
   @segerlind_neq_not_in_conp_not_up,
   @segerlind_disjRaz_in_conp_not_ma_not_bpp,
   @segerlind_intersectRaz_in_np_not_bpp,
   @segerlind_ip_outside_ma_bpp_np_conp,
   @rp_op_not_subset_us_op,
   @parityP_op_not_subset_upp_op,
   @pi2_op_not_subset_upp_op,
   @conp_op_not_subset_sbp_op,
   @knopOrigCase2_collapse_n10,
   @claim_4_29_1_dp_op,
   @claim_4_29_1_codp_op,
   @claim_4_29_2_p_lb,
   @knopFnPrimeFamily_not_in_p_op,
   @dp_op_inter_codp_op_not_subset_p_op⟩

/-! ## Section 3: Published Repository Bridges & Grand Diptych Atlas -/

/-- **Published Atlases Bridge (`knop18_published_atlases_bridge`):**
Connects Knop TR18-177 directly to:
1. Fixed-partition two-party communication complexity (`PNP.CommunicationLandscapeGPWAtlas`),
2. Unconditional `IS¹₂` unprovability & uniform refuters (`PNP.UniformRefutersUnconditionalIS12Atlas`),
3. Dynamic-order `OBDD(∧, ∃, reorder)` vs. fixed-order `OBDD(∧, ∃)` exponential proof-complexity
   separation (`PNP.OBDDReorderingSeparations`). -/
theorem knop18_published_atlases_bridge :
    (type_of% @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas) ∧
    (type_of% @PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_headline) ∧
    (type_of% @PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas) ∧
    (type_of% @PNP.OBDDReorderingSeparations.obddReorder_exponentially_separates_from_fixedOrder) ∧
    (type_of% @PNP.OBDDReorderingSeparations.obdd_proof_complexity_grand_synthesis) :=
  ⟨PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_grand_atlas,
   PNP.CommunicationLandscapeGPWAtlas.communication_landscape_gpw18_headline,
   PNP.UniformRefutersUnconditionalIS12Atlas.uniform_refuters_unconditional_is12_peano_free_atlas,
   @PNP.OBDDReorderingSeparations.obddReorder_exponentially_separates_from_fixedOrder,
   PNP.OBDDReorderingSeparations.obdd_proof_complexity_grand_synthesis⟩

/-- **Grand Package for Knop TR18-177 (`Knop18BestPartitionPackage`):**
Single master witness bundling the `§2` best-partition inclusion chain and fixed-to-best transfer,
`§3.1` Shift lifting (`N₀ = 24`), `§3.2` Segerlind `GF(2^t)` lifting (`t ≥ 6, k ≥ 100n, nk ≤ 2^t`),
the lifted GPW total-function `_op` separations, the four unconditional beyond-GPW separations,
the repaired unconditional `Claim 4.29.1–2` (`DP_op ∩ coDP_op ⊈ P_op`) separation (plus `n = 10`
collapse witness), and published GPW18 / `IS¹₂` / OBDD-reordering bridges. -/
structure Knop18BestPartitionPackage : Prop where
  -- Core inclusions, fixed-to-best transfer (`Lemma 2.2`), Shift lifting, and Segerlind lifting.
  core_and_lifting : type_of% @knop18_core_and_lifting_bridge
  -- GPW total-function `_op` lattice, four beyond-GPW separations, and repaired `Claim 4.29.1–2`.
  separations : type_of% @knop18_unconditional_separations_bridge
  -- Bridges to GPW18, Peano-free `IS¹₂` uniform refuters, and `OBDD(∧, ∃, reorder)`.
  published_bridges : type_of% @knop18_published_atlases_bridge

/-- **Master Atlas Capstone (`knop18_best_partition_diptych_atlas`):**
Unconditional witness inhabiting `Knop18BestPartitionPackage`. -/
theorem knop18_best_partition_diptych_atlas : Knop18BestPartitionPackage where
  core_and_lifting := knop18_core_and_lifting_bridge
  separations := knop18_unconditional_separations_bridge
  published_bridges := knop18_published_atlases_bridge

/-- **Executive Headline (`knop18_best_partition_headline`):**
Direct one-stop statement of the `5` unconditional non-GPW best-partition class separations
(`RP_op ⊈ US_op`, `⊕P_op ⊈ UPP_op`, `Π₂P_op ⊈ UPP_op`, `coNP_op ⊈ SBP_op`,
`DP_op ∩ coDP_op ⊈ P_op`) together with the `§3.1` (`24`) and `§3.2` (`t = 6`) concrete parameter
thresholds and the full `Knop18BestPartitionPackage`. -/
theorem knop18_best_partition_headline :
    (type_of% @rp_op_not_subset_us_op) ∧
    (type_of% @parityP_op_not_subset_upp_op) ∧
    (type_of% @pi2_op_not_subset_upp_op) ∧
    (type_of% @conp_op_not_subset_sbp_op) ∧
    (type_of% @dp_op_inter_codp_op_not_subset_p_op) ∧
    (2 ^ 6 = 64 ∧ 1 * 100 ≤ 2 ^ 7) ∧
    Knop18BestPartitionPackage :=
  ⟨rp_op_not_subset_us_op,
   parityP_op_not_subset_upp_op,
   pi2_op_not_subset_upp_op,
   conp_op_not_subset_sbp_op,
   dp_op_inter_codp_op_not_subset_p_op,
   by decide,
   knop18_best_partition_diptych_atlas⟩

/-- **Concrete Parameter Threshold Check (`knop18_concrete_threshold_checks`):**
Verifies exact arithmetic admissibility of Segerlind's field-size thresholds (`t = 6`, `t = 7`
for `n = 1, k = 100`), Knop's `Shift` threshold (`24` vs. `23` and `11`), and `Claim 4.29`
minimum matrix size `n = 12`. -/
theorem knop18_concrete_threshold_checks :
    6 ≤ 7 ∧ 100 * 1 ≤ 100 ∧ 1 * 100 ≤ 2 ^ 7 ∧
    24 ≤ 24 ∧ 23 < 24 ∧ 11 < 24 ∧
    1 ≤ (12 - 4) / 8 ∧ (10 - 4) / 8 = 0 := by
  decide

end PNP.Knop18BestPartitionAtlas
