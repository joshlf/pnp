/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.DM02KnowledgeCompilationMapCore
import PNP.DCM20DDNNFRectangleCoverCore
import PNP.DeHaan18DNNFRectCoverCore
import PNP.DeHaan18DNNFLinOrdersLB

/-!
# Atlas: Exponential `DNNF` Lower & Upper Bounds for Linear Orders (`DeHaan18`)

Unified `PNP.*`-only capstone (zero direct `Mathlib.*` imports, zero black boxes, zero
`MeasureTheory`, zero `Heyt_PNP`) for Ronald de Haan,
*"Expressing Linear Orders Requires Exponential-Size DNNFs"* (`arXiv:1807.06397v3 [cs.CC]`,
May 2019, `CC-BY`):

1. **Complete `DeHaan18` Theorem & Errata Bundle (`DeHaan18CompletePackage`, `deHaan18_complete_atlas`):**
   - **Linear Orders & `3CNF` Encoding (`Definition 1`, `Observation 2`):** canonical triangular
     pair indexing (`pairIdx` / `unpairIdx`), unified orientation helper (`orientedVar` /
     `evalOriented`), strict linear order / permutation equivalences (`linRel_iff_exists_perm`,
     `linRel_iff_exists_strictLinearOrder`), exact `n!` model counting
     (`linRel_modelCount_eq_factorial`), and explicit `O(n^3)` `3CNF` (`lin3CNF`,
     `evalCNF_lin3CNF`, `lin3CNF_size_le`).
   - **Self-Contained General `DM02.IsDNNF` Balanced Rectangle Cover (`0` Black Boxes):** wire
     deduplication (`dedupDNNF_spec`), arbitrary-arity binarization (`binarizeDNNF_spec`), upward
     `orNode`-pruned context circuit (`filterTo`, `filterTo_varsAt_disjoint`, `filterTo_sound`,
     `filterTo_complete`), and unconditional balanced rectangle cover extraction for general
     non-deterministic `DM02.IsDNNF` (`dnnf_balanced_rect_cover`,
     `dnnf_balanced_rect_cover_of_size`), replacing the external BCMS16 Proposition 2 citation
     internally across overlapping `orNode` children, multi-path diamonds, unsat branches, and
     empty `orNode []`.
   - **Repaired `Lemma 4` & `Lemma 5`:** balanced 2-coloring bicolored-vertex theorem for all
     `n ≥ 2` (`lemma4_balanced_coloring_bicolored_vertices`), greedy `⌊n / 300⌋` disjoint mixed
     triangle packing (`greedy_mixed_triangles`), majority split (`exists_monotype_disjoint_triangles`),
     `S_3^k` equal-size pattern partition (`six_pattern_partition_rect_bound`), and exponential
     balanced-rectangle model bound (`lemma5_balanced_rect_linRel_bound`), together with formal
     errata receipts documenting all four repaired manuscript gaps.
   - **Main Unconditional Lower & Upper Bounds (`Theorem 3`, `Proposition 6`, `Definition 7`,
     `Proposition 8`):** unconditional `2^{Ω(n)}` general non-deterministic `DM02.IsDNNF` lower
     bound on both `G.edgeSize` and vertex count `G.size` (`deHaan18_dnnf_linRel_exp_lb`),
     matching `≤ (n + 1) * 2^n` `DM02.IsDNNF` upper bound (`deHaan18_dnnf_linRel_ub`), and
     orientation-repaired `lin-top_{n,k}` (`linTop_iff_def7`, `linTop_orientation_clash_witness`)
     with `n^{O(k)}` `DM02.IsDNNF` upper bound (`deHaan18_dnnf_linTop_ub`).
2. **Concrete Kernel-Checked `decide` Witnesses (Section 2):**
   - `n = 3` linear-order and 3-cycle witnesses (`linRel 3`, `lin3CNF 3`, `linRelDNNF 3`),
   - overlapping non-deterministic `orNode` + diamond + empty `orNode []` `filterTo` pruning
     witness (`overlapWitnessDNNF3`),
   - `n = 3, k = 1` top-`k` linear order circuit witness (`linTopDNNF 3 1`).
3. **Live `DM02` / `DCM20` Knowledge Compilation Map Bridge (Section 3):**
   - Links `DeHaan18`'s unconditional general-`DNNF` exponential lower bound directly to
     Darwiche–Marquis (`2002`) `IsDNNF` polytime query algorithms (`CO`, `CE`, `FO`) and strict
     succinctness hierarchy, contrasting with `DCM20`'s deterministic `d-DNNF` cover theory.

## Scope Boundary

All lower bounds target general non-deterministic `DM02.IsDNNF` circuits (and hence all
sub-languages `d-DNNF`, `sd-DNNF`, `OBDD`, `DNF`) expressing `lin_n`. No unrelativized
separation of `P` from `NP` or general Boolean circuit lower bound is asserted or implied;
unrelativized `P` vs. `NP` remains open and neutral.
-/

set_option autoImplicit false

namespace PNP.DeHaan18DNNFLinOrdersAtlas

open PNP.DM02KnowledgeCompilationMapCore
open PNP.DCM20DDNNFRectangleCoverCore
open PNP.DeHaan18DNNFRectCoverCore
open PNP.DeHaan18DNNFLinOrdersLB

/-! ## Section 1: Unified `DeHaan18` Complete Package & Master Atlas -/

/-- Complete zero-black-box formalized package of de Haan (`arXiv:1807.06397v3`, May 2019),
uniting `Definition 1`, `Observation 2`, self-contained general `IsDNNF` balanced rectangle cover
extraction, repaired `Lemmas 4–5`, `Theorem 3` (`2^{Ω(n)}` general `DNNF` LB), `Proposition 6`
(`≤ (n + 1) * 2^n` UB), `Definition 7`, `Proposition 8` (`n^{O(k)}` `lin-top_{n,k}` UB), and all
manuscript-errata receipts. -/
structure DeHaan18CompletePackage : Prop where
  unpairIdx_pairIdx_field : type_of% @unpairIdx_pairIdx
  pairIdx_unpairIdx_field : type_of% @pairIdx_unpairIdx
  evalOriented_symm_field : type_of% @evalOriented_symm
  linRel_iff_perm : type_of% @linRel_iff_exists_perm
  linRel_iff_strictOrder : type_of% @linRel_iff_exists_strictLinearOrder
  linRel_modelCount_factorial : type_of% @linRel_modelCount_eq_factorial
  obs2_lin3CNF_is_3cnf : type_of% @lin3CNF_is_3cnf
  obs2_evalCNF_lin3CNF : type_of% @evalCNF_lin3CNF
  obs2_lin3CNF_size : type_of% @lin3CNF_size_le
  dedupDNNF_spec_field : type_of% @dedupDNNF_spec
  binarizeDNNF_spec_field : type_of% @binarizeDNNF_spec
  filterTo_wellFormed_field : type_of% @filterTo_wellFormed
  filterTo_agree_false : type_of% @filterTo_agree_of_reaches_false
  filterTo_varsAt_disjoint_field : type_of% @filterTo_varsAt_disjoint
  filterTo_sound_field : type_of% @filterTo_sound
  filterTo_complete_field : type_of% @filterTo_complete
  arityLeTwo_dnnf_cover : type_of% @arityLeTwo_dnnf_balanced_rect_cover
  dnnf_balanced_cover : type_of% @dnnf_balanced_rect_cover
  dnnf_balanced_cover_size : type_of% @dnnf_balanced_rect_cover_of_size
  witness_overlap_nondet : type_of% @witness_overlap_nondet_dnnf3
  lemma4_repaired : type_of% @lemma4_balanced_coloring_bicolored_vertices
  lemma4_erratum_matching : type_of% @lemma4_erratum_n_div_3_sparse_matching
  lemma4_erratum_fractions : type_of% @lemma4_erratum_group3_fraction_and_markov
  lemma5_greedy_triangles : type_of% @greedy_mixed_triangles
  lemma5_erratum_budget : type_of% @lemma5_erratum_n_div_200_exceeds_budget
  lemma5_monotype_split : type_of% @exists_monotype_disjoint_triangles
  lemma5_six_pattern_bound : type_of% @six_pattern_partition_rect_bound
  lemma5_repaired_rect_lb : type_of% @lemma5_balanced_rect_linRel_bound
  theorem3_cover_exp_lb : type_of% @linRel_balanced_cover_exp_lb
  theorem3_dnnf_exp_lb : type_of% @deHaan18_dnnf_linRel_exp_lb
  prop6_dnnf_linRel_ub : type_of% @deHaan18_dnnf_linRel_ub
  def7_orientation_clash : type_of% @linTop_orientation_clash_witness
  def7_linTop_equiv : type_of% @linTop_iff_def7
  prop8_dnnf_linTop_ub : type_of% @deHaan18_dnnf_linTop_ub

/-- Master zero-black-box witness of `DeHaan18CompletePackage` using only standard Lean axioms
(`{propext, Classical.choice, Quot.sound}`). -/
theorem deHaan18_complete_atlas : DeHaan18CompletePackage :=
  ⟨@unpairIdx_pairIdx, @pairIdx_unpairIdx, @evalOriented_symm, @linRel_iff_exists_perm,
   @linRel_iff_exists_strictLinearOrder, @linRel_modelCount_eq_factorial, @lin3CNF_is_3cnf,
   @evalCNF_lin3CNF, @lin3CNF_size_le, @dedupDNNF_spec, @binarizeDNNF_spec, @filterTo_wellFormed,
   @filterTo_agree_of_reaches_false, @filterTo_varsAt_disjoint, @filterTo_sound,
   @filterTo_complete, @arityLeTwo_dnnf_balanced_rect_cover, @dnnf_balanced_rect_cover,
   @dnnf_balanced_rect_cover_of_size, @witness_overlap_nondet_dnnf3,
   @lemma4_balanced_coloring_bicolored_vertices, @lemma4_erratum_n_div_3_sparse_matching,
   @lemma4_erratum_group3_fraction_and_markov, @greedy_mixed_triangles,
   @lemma5_erratum_n_div_200_exceeds_budget, @exists_monotype_disjoint_triangles,
   @six_pattern_partition_rect_bound, @lemma5_balanced_rect_linRel_bound,
   @linRel_balanced_cover_exp_lb, @deHaan18_dnnf_linRel_exp_lb, @deHaan18_dnnf_linRel_ub,
   @linTop_orientation_clash_witness, @linTop_iff_def7, @deHaan18_dnnf_linTop_ub⟩

/-! ## Section 2: Concrete Kernel-Checked `decide` Witnesses (`n = 3`, `filterTo`, `linTop`) -/

/-- Concrete `n = 3` assignment representing the valid strict linear order `0 ≺ 1 ≺ 2`:
`x_{0,1} = true`, `x_{0,2} = true`, `x_{1,2} = true`. -/
def lin3ValidAssign : Fin (numPairs 3) → Bool :=
  fun _ => true

/-- Concrete `n = 3` assignment representing the strict 3-cycle `0 ≺ 1 ≺ 2 ≺ 0`:
`x_{0,1} = true`, `x_{0,2} = false` (`2 ≺ 0`), `x_{1,2} = true`. -/
def lin3CycleAssign : Fin (numPairs 3) → Bool :=
  fun k => match k.val with
    | 0 => true
    | 1 => false
    | _ => true

/-- Concrete `n = 3, k = 1` assignment for `lin-top_{3,1}` with top set `K = {0}`:
`x_{0,1} = true`, `x_{0,2} = true`, and all other ordered pairs `false`. -/
def linTop31Top0Assign : Fin (numOrdPairs 3) → Bool :=
  fun idx => decide ((unordPairIdx 3 idx).1.1.val = 0)

/-- Kernel-checked `decide` and constructive witnesses for `n = 3` `linRel`, `lin3CNF`,
`linRelDNNF 3`, overlapping non-deterministic `orNode` `filterTo` pruning
(`overlapWitnessDNNF3`), and `n = 3, k = 1` `linTopDNNF 3 1`. -/
theorem deHaan18_concrete_decide_witnesses :
    numPairs 3 = 3 ∧
    modelCount (linRel 3) = 6 ∧
    linRel 3 lin3ValidAssign = true ∧
    linRel 3 lin3CycleAssign = false ∧
    evalCNF (lin3CNF 3) lin3ValidAssign = true ∧
    evalCNF (lin3CNF 3) lin3CycleAssign = false ∧
    (lin3CNF 3).length = 6 ∧
    (linRelDNNF 3).size ≤ (3 + 1) * 2 ^ 3 ∧
    evalNNF (linRelDNNF 3) lin3ValidAssign = true ∧
    evalNNF (linRelDNNF 3) lin3CycleAssign = false ∧
    (filterTo 5 overlapWitnessDNNF3).nodes[7]? = some (.orNode [5]) ∧
    evalNNF overlapWitnessDNNF3 (fun _ => true) = true ∧
    evalNNF (filterTo 5 overlapWitnessDNNF3) (fun _ => true) = true ∧
    numOrdPairs 3 = 6 ∧
    linTop 3 1 linTop31Top0Assign = true ∧
    (linTopDNNF 3 1).size ≤ 2 * 3 ^ 2 + (3 + 1) * (1 + 1) * 3 ^ 1 := by
  have hmc3 : modelCount (linRel 3) = 6 := by
    rw [linRel_modelCount_eq_factorial 3]; rfl
  have hub3 := deHaan18_dnnf_linRel_ub 3
  have htop31 := deHaan18_dnnf_linTop_ub 3 1 (by decide)
  have hr5 : reaches overlapWitnessDNNF3.nodes 5 5 = true := by rw [reaches]; simp
  have hr0 : reaches overlapWitnessDNNF3.nodes 5 0 = false := by
    rw [reaches]; simp [overlapWitnessDNNF3]
  have hr3 : reaches overlapWitnessDNNF3.nodes 5 3 = false := by
    rw [reaches]; simp [overlapWitnessDNNF3]
  have hr6 : reaches overlapWitnessDNNF3.nodes 5 6 = false := by
    rw [reaches]; simp [overlapWitnessDNNF3]; exact ⟨hr0, hr3⟩
  have hr7 : reaches overlapWitnessDNNF3.nodes 5 7 = true := by
    rw [reaches]; simp [overlapWitnessDNNF3]; exact Or.inl hr5
  have hfilt7 : (filterTo 5 overlapWitnessDNNF3).nodes[7]? = some (.orNode [5]) := by
    simp only [filterTo, List.getElem?_mapIdx, show overlapWitnessDNNF3.nodes[7]? =
      some (.orNode [5, 6, 3]) from rfl, Option.map_some, Option.some.injEq]
    simp [filterToNode, hr5, hr6, hr3, hr7]
  have hfilt5 : (filterTo 5 overlapWitnessDNNF3).nodes[5]? = some (.const true) := by
    simp only [filterTo, List.getElem?_mapIdx, show overlapWitnessDNNF3.nodes[5]? =
      some (.andNode [4, 2]) from rfl, Option.map_some, Option.some.injEq]
    simp [filterToNode]
  have hev5 : evalAt overlapWitnessDNNF3.nodes (fun _ => true) 5 = true := by
    rw [evalAt_andNode (by rfl) (by decide)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [evalAt_andNode (by rfl) (by decide)]
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    rw [evalAt_lit _ _ (by rfl), evalAt_lit _ _ (by rfl), evalAt_lit _ _ (by rfl)]; rfl
  have hev7 : evalNNF overlapWitnessDNNF3 (fun _ => true) = true := by
    change evalAt overlapWitnessDNNF3.nodes (fun _ => true) 7 = true
    rw [evalAt_orNode (by rfl) (by decide)]
    simp only [List.any_cons, hev5, Bool.true_or]
  have hevF7 : evalNNF (filterTo 5 overlapWitnessDNNF3) (fun _ => true) = true := by
    change evalAt (filterTo 5 overlapWitnessDNNF3).nodes (fun _ => true) 7 = true
    rw [evalAt_orNode hfilt7 (by decide)]
    simp only [List.any_cons, List.any_nil, Bool.or_false]
    exact evalAt_const _ _ hfilt5
  have hlt31 : linTop 3 1 linTop31Top0Assign = true := by
    unfold linTop
    rw [htop31.2.1 linTop31Top0Assign]
    refine ⟨[(0 : Fin 3)], rfl, by decide, fun _ _ => by simp, ?_⟩
    intro a b _ _ hab
    unfold linTop31Top0Assign
    rw [unordPairIdx_ordPairIdx]
    by_cases ha : a = (0 : Fin 3)
    · subst ha; simp; exact Or.inl hab.symm
    · have hne0 : a.val ≠ 0 := fun hv => ha (Fin.ext hv)
      simp [hne0]; intro h0; exact absurd h0 ha
  refine ⟨by decide, hmc3, by decide, by decide, by decide, by decide, by decide,
    hub3.2.2, ?_, ?_, hfilt7, hev7, hevF7, by decide, hlt31, htop31.2.2.2⟩
  · rw [hub3.2.1 lin3ValidAssign]; decide
  · rw [hub3.2.1 lin3CycleAssign]; decide

/-! ## Section 3: Live `DM02` / `DCM20` Knowledge Compilation Map Bridge -/

/-- **Live Knowledge Compilation Map Bridge (`DM02` + `DCM20` + `DeHaan18`):**
connects `DeHaan18`'s unconditional general non-deterministic `DM02.IsDNNF` exponential lower
bound (`deHaan18_dnnf_linRel_exp_lb`) and matching `2^{O(n)}` upper bound
(`deHaan18_dnnf_linRel_ub`) directly to Darwiche–Marquis (`2002`) `IsDNNF` polytime queries
(`CO`, `CE`, `FO`) and succinctness (`DNNF ≤_s d-DNNF`, `DNNF <_s DNF`), together with `DCM20`'s
deterministic `IsDDNNF` disjoint rectangle-cover theorem (`theorem1_ddnnf_rect_cover`). -/
theorem deHaan18_knowledge_compilation_map_bridge :
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_consistent_iff_sat ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_entailsClause_iff ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_forgetVar_spec ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_le_ddnnf ∧
    type_of% @PNP.DM02KnowledgeCompilationMapCore.dnnf_strictly_more_succinct_dnf ∧
    type_of% @PNP.DCM20DDNNFRectangleCoverCore.theorem1_ddnnf_rect_cover ∧
    type_of% @dnnf_balanced_rect_cover ∧
    type_of% @deHaan18_dnnf_linRel_exp_lb ∧
    type_of% @deHaan18_dnnf_linRel_ub ∧
    type_of% @deHaan18_dnnf_linTop_ub :=
  ⟨@PNP.DM02KnowledgeCompilationMapCore.dnnf_consistent_iff_sat,
   @PNP.DM02KnowledgeCompilationMapCore.dnnf_entailsClause_iff,
   @PNP.DM02KnowledgeCompilationMapCore.dnnf_forgetVar_spec,
   PNP.DM02KnowledgeCompilationMapCore.dnnf_le_ddnnf,
   PNP.DM02KnowledgeCompilationMapCore.dnnf_strictly_more_succinct_dnf,
   @PNP.DCM20DDNNFRectangleCoverCore.theorem1_ddnnf_rect_cover,
   @dnnf_balanced_rect_cover,
   @deHaan18_dnnf_linRel_exp_lb,
   @deHaan18_dnnf_linRel_ub,
   @deHaan18_dnnf_linTop_ub⟩

end PNP.DeHaan18DNNFLinOrdersAtlas
