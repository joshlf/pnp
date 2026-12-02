/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.FormulaCachingAndFBDDCore
import PNP.BIPSFormulaCachingSeparations
import PNP.BIPSFBDDAndCachingLowerBounds
import PNP.SubResolutionGrandAtlas
import PNP.CDCLWidthAndRestartsAtlas

/-!
# Memoized DPLL, Formula/Component Caching, FBDD, and SAT-Solver Proof-Complexity Grand Atlas

This capstone atlas unifies the entire memoized-DPLL and formula/component caching proof-complexity
hierarchy (`PNP.FormulaCachingAndFBDDCore`, `PNP.BIPSFormulaCachingSeparations`,
`PNP.BIPSFBDDAndCachingLowerBounds`) with the sub-Resolution hierarchy
(`PNP.SubResolutionGrandAtlas`) and the `CDCL+Restarts` width, restarts, and automatability
landscape (`PNP.CDCLWidthAndRestartsAtlas`).

## Complete Formalized SAT-Solver Proof-Complexity Landscape

```
                    UnitRes ≡_p InputRes
                     /        |        \
                    ⊊_p      ⊊_p       ⊊_p
          OrderedRes    TreeRes ≡_p    LinearRes
          ≡_p OBDD     DPLL_no_cache       |
              \         /        \         |
               \       ⊊_p        ⊊_p      |
                \   FormulaCache  ActiveCache
                 \       |           ≤_p
                  \     ⊊_p     ActiveCompCache
                   \  CompCache      ≤_p
                    \               /
                     ⊊_p           /
             FBDD ≡_p FullCache ≡_p RegularRes
                          |
                         ⊊_p
                       PoolRes
                          |
                         ≤_p
            DAGRes ≡_p CDCL+Restarts ≡_p Res(1) ⊊_p Res(2) ⊊_p ...
```

Alongside:
- `TreeRes ⋈_p OrderedRes` (incomparable),
- `OrderedRes ⊀_p FormulaCache` and `OrderedRes ⊀_p CompCache`,
- Provenance-tracked caching (`ActiveCache ≤_p ActiveCompCache ≤_p FullCache ≡_p FBDD ≡_p RegularRes`)
  strictly below `PoolRes ≤_p DAGRes ≡_p CDCL+Restarts`,
- Provenance-free syntactic residual caching (`TreeRes ≡_p DPLL_no_cache ⊊_p FormulaCache ⊊_p CompCache`),
- Unconditional `2^{Ω(n)}` lower bounds across `linSepCNF`, `compSepCNF`, `orderedSepCNF`,
  `ajpuGtCNF`, `phpCNF`, expander bijective Graph-PHP, `3D`-grid and MGG expander Tseitin,
  Chvátal–Szemerédi random `k`-CNF / `3`-CNF, and explicit `Mod_2` / `Mod_3` / universal expander
  `k`-CNFs.

## References

- P. Beame, R. Impagliazzo, T. Pitassi, & N. Segerlind, *Formula Caching in DPLL*,
  *ACM Trans. Comput. Theory* 1(3), Article 9, 2010 (conf. CCC 2003).
- A. Darwiche, *Decomposable Negation Normal Form*, *J. ACM* 48(4):608–647, 2001.
- A. Atserias, J. K. Fichte, & M. Thurley, *Clause-Learning Algorithms with Many Restarts and
  Bounded-Width Resolution*, *JAIR* 40:353–373, 2011.
- K. Pipatsrisawat & A. Darwiche, *On the Power of Clause-Learning SAT Solvers as Resolution
  Engines*, *Artificial Intelligence* 175(2):512–525, 2011.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.MemoizedDPLLAndCachingAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation (CNFProofSystem dagResSystem)
open PNP.BussFregePHP (PSimulates cnfSize treeResSystem)
open PNP.TC0Frege (PSimulates.refl PSimulates.trans)
open PNP.RegularResAndROBP hiding treeResSystem
open PNP.RegularVsDAGResolution
open PNP.PoolResolution
open PNP.PoolResBeatsRegularRes
open PNP.CDCLAssertingLearningCore
open PNP.CDCLRestartsEquivDAGRes
open PNP.CDCLClauseLearning1UIPCore
open PNP.SATCertificate (satWord InP)
open PNP.ProofAutomatabilityCore (Automatable)
open PNP.SubResolutionHierarchyCore
open PNP.OrderedResVsTreeResIncomparability
open PNP.LinearAndInputResSeparations
open PNP.BSWWidthSizeAndExpanderRes
open PNP.BoundaryExpanderKCNFCore
open PNP.GraphBranchWidthAndTreeWidthCore
open PNP.CanonicalGraphWidthFamilies
open PNP.GraphOrderingPrincipleCore
open PNP.AlekhnovichRazborovTseitinWidthLB
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.FormulaCachingAndFBDDCore
open PNP.BIPSFormulaCachingSeparations
open PNP.BIPSFBDDAndCachingLowerBounds
open PNP.SubResolutionGrandAtlas
open PNP.CDCLWidthAndRestartsAtlas

/-! ## Section 1: Cross-Hierarchy Strict Dominance Bridges (`InputRes`, `CDCL`, Caching, `FBDD`) -/

/-- **`InputRes ⊊_p FormulaCache`:** Pure Syntactic Formula Caching strictly `p`-dominates
Input Resolution (and hence Unit Resolution). -/
theorem inputRes_strictly_below_formulaCache :
    PSimulates formulaCacheSystem inputResSystem ∧
    ¬ PSimulates inputResSystem formulaCacheSystem :=
  ⟨PSimulates.trans formulaCache_p_simulates_treeRes inputRes_strictly_p_dominated_by_treeRes.1,
    fun h => inputRes_strictly_p_dominated_by_treeRes.2
      (PSimulates.trans h formulaCache_p_simulates_treeRes)⟩

/-- **`InputRes ⊊_p CompCache`:** Syntactic Component Caching strictly `p`-dominates Input
Resolution. -/
theorem inputRes_strictly_below_compCache :
    PSimulates compCacheSystem inputResSystem ∧
    ¬ PSimulates inputResSystem compCacheSystem :=
  ⟨PSimulates.trans compCache_p_simulates_formulaCache inputRes_strictly_below_formulaCache.1,
    fun h => inputRes_strictly_below_formulaCache.2
      (PSimulates.trans h compCache_p_simulates_formulaCache)⟩

/-- **`InputRes ⊊_p FBDD`:** `FBDDRefutation` strictly `p`-dominates Input Resolution. -/
theorem inputRes_strictly_below_fbdd :
    PSimulates fbddSystem inputResSystem ∧ ¬ PSimulates inputResSystem fbddSystem :=
  ⟨PSimulates.trans fbdd_p_equiv_regularRes.1 inputRes_strictly_p_dominated_by_regularRes.1,
    fun h => inputRes_strictly_p_dominated_by_regularRes.2
      (PSimulates.trans h fbdd_p_equiv_regularRes.1)⟩

/-- **`InputRes ⊊_p FullCache`:** Subsumption-Aware Formula Caching strictly `p`-dominates Input
Resolution. -/
theorem inputRes_strictly_below_fullCache :
    PSimulates fullCacheSystem inputResSystem ∧ ¬ PSimulates inputResSystem fullCacheSystem :=
  ⟨PSimulates.trans fullCache_p_simulates_fbdd inputRes_strictly_below_fbdd.1,
    fun h => inputRes_strictly_below_fbdd.2 (PSimulates.trans h fullCache_p_simulates_fbdd)⟩

/-- **`FBDD ⊊_p CDCL+Restarts`:** `CDCL` with restarts strictly `p`-dominates `FBDDRefutation`. -/
theorem fbdd_strictly_below_cdcl :
    PSimulates cdclSystem fbddSystem ∧ ¬ PSimulates fbddSystem cdclSystem :=
  ⟨PSimulates.trans cdcl_equiv_dagRes.1 dagRes_p_simulates_fbdd,
    fun h => fbdd_strictly_below_dagRes.2 (PSimulates.trans h cdcl_equiv_dagRes.1)⟩

/-- **`FullCache ⊊_p CDCL+Restarts`:** `CDCL` with restarts strictly `p`-dominates
provenance-tracked subsumption/component caching (`FullCacheProof`). -/
theorem fullCache_strictly_below_cdcl :
    PSimulates cdclSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem cdclSystem :=
  ⟨PSimulates.trans cdcl_equiv_dagRes.1 dagRes_p_simulates_provenance_caching.1,
    fun h => fullCache_strictly_below_dagRes.2 (PSimulates.trans h cdcl_equiv_dagRes.1)⟩

/-- **`ActiveCompCache ⊊_p CDCL+Restarts`:** `CDCL` with restarts strictly `p`-dominates
provenance-tracked component caching (`ActiveCompCacheProof`). -/
theorem activeCompCache_strictly_below_cdcl :
    PSimulates cdclSystem activeCompCacheSystem ∧ ¬ PSimulates activeCompCacheSystem cdclSystem :=
  ⟨PSimulates.trans cdcl_equiv_dagRes.1 dagRes_p_simulates_provenance_caching.2.1,
    fun h => activeCompCache_strictly_below_dagRes.2 (PSimulates.trans h cdcl_equiv_dagRes.1)⟩

/-- **`ActiveCache ⊊_p CDCL+Restarts`:** `CDCL` with restarts strictly `p`-dominates
provenance-tracked formula caching (`ActiveCacheProof`). -/
theorem activeCache_strictly_below_cdcl :
    PSimulates cdclSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem cdclSystem :=
  ⟨PSimulates.trans cdcl_equiv_dagRes.1 dagRes_p_simulates_provenance_caching.2.2,
    fun h => activeCache_strictly_below_dagRes.2 (PSimulates.trans h cdcl_equiv_dagRes.1)⟩

/-! ## Section 2: Unified SAT-Solver & Caching Simulation Lattice -/

/-- **Complete Memoized-DPLL, Caching, and Sub-Resolution Simulation Lattice
(`memoized_dpll_caching_hierarchy_atlas`):**
maps every equivalence, simulation, incomparability, and strict dominance across:
- `UnitRes ≡_p InputRes ⊊_p {TreeRes ≡_p DPLL_no_cache ⋈_p OrderedRes}`,
- Syntactic residual caching: `TreeRes ≡_p DPLL_no_cache ⊊_p FormulaCache ⊊_p CompCache`,
  with `OrderedRes ⊀_p FormulaCache` and `OrderedRes ⊀_p CompCache`,
- Provenance-tracked caching & FBDD:
  `TreeRes ≤_p ActiveCache ≤_p ActiveCompCache ≤_p FullCache ≡_p FBDD ≡_p RegularRes`,
  with `TreeRes ⊊_p FullCache` and `OrderedRes ⊊_p FBDD ≡_p FullCache`,
- Upper SAT-solver lattice:
  `{ActiveCache, ActiveCompCache, FullCache, FBDD, RegularRes} ⊊_p PoolRes ≤_p DAGRes ≡_p CDCL`. -/
theorem memoized_dpll_caching_hierarchy_atlas :
    -- Tier 1: UnitRes ≡_p InputRes ⊊_p {TreeRes ≡_p DPLL_no_cache ⋈_p OrderedRes}
    ((PSimulates unitResSystem inputResSystem ∧ PSimulates inputResSystem unitResSystem) ∧
      (PSimulates treeResSystem dpllNoCacheSystem ∧ PSimulates dpllNoCacheSystem treeResSystem) ∧
      (PSimulates treeResSystem inputResSystem ∧ ¬ PSimulates inputResSystem treeResSystem) ∧
      (PSimulates orderedResSystem inputResSystem ∧ ¬ PSimulates inputResSystem orderedResSystem) ∧
      (¬ PSimulates treeResSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem treeResSystem)) ∧
    -- Tier 2: Syntactic residual caching branch TreeRes ⊊_p FormulaCache ⊊_p CompCache
    ((PSimulates formulaCacheSystem treeResSystem ∧ ¬ PSimulates treeResSystem formulaCacheSystem) ∧
      (PSimulates formulaCacheSystem dpllNoCacheSystem ∧
        ¬ PSimulates dpllNoCacheSystem formulaCacheSystem) ∧
      (PSimulates compCacheSystem formulaCacheSystem ∧
        ¬ PSimulates formulaCacheSystem compCacheSystem) ∧
      (PSimulates formulaCacheSystem inputResSystem ∧ ¬ PSimulates inputResSystem formulaCacheSystem) ∧
      (PSimulates compCacheSystem inputResSystem ∧ ¬ PSimulates inputResSystem compCacheSystem) ∧
      ¬ PSimulates orderedResSystem formulaCacheSystem ∧
      ¬ PSimulates orderedResSystem compCacheSystem) ∧
    -- Tier 3: Provenance-tracked caching & FBDD ≡_p FullCache ≡_p RegularRes
    (PSimulates activeCacheSystem dpllNoCacheSystem ∧
      PSimulates activeCompCacheSystem activeCacheSystem ∧
      PSimulates fullCacheSystem activeCompCacheSystem ∧
      (PSimulates fullCacheSystem fbddSystem ∧ PSimulates fbddSystem fullCacheSystem) ∧
      (PSimulates fbddSystem regularResSystem ∧ PSimulates regularResSystem fbddSystem) ∧
      (PSimulates fullCacheSystem regularResSystem ∧ PSimulates regularResSystem fullCacheSystem) ∧
      (PSimulates fullCacheSystem treeResSystem ∧ ¬ PSimulates treeResSystem fullCacheSystem) ∧
      (PSimulates fbddSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem fbddSystem) ∧
      (PSimulates fullCacheSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem fullCacheSystem)) ∧
    -- Tier 4: Upper SAT-solver lattice {Active*, FullCache, FBDD, RegularRes} ⊊_p PoolRes ≤_p DAGRes ≡_p CDCL
    ((PSimulates poolResSystem fbddSystem ∧ ¬ PSimulates fbddSystem poolResSystem) ∧
      (PSimulates poolResSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem poolResSystem) ∧
      (PSimulates poolResSystem activeCompCacheSystem ∧
        ¬ PSimulates activeCompCacheSystem poolResSystem) ∧
      (PSimulates poolResSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem poolResSystem) ∧
      PSimulates dagResSystem poolResSystem ∧
      (PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem) ∧
      (PSimulates cdclSystem fbddSystem ∧ ¬ PSimulates fbddSystem cdclSystem) ∧
      (PSimulates cdclSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem cdclSystem) ∧
      (PSimulates cdclSystem activeCompCacheSystem ∧ ¬ PSimulates activeCompCacheSystem cdclSystem) ∧
      (PSimulates cdclSystem activeCacheSystem ∧ ¬ PSimulates activeCacheSystem cdclSystem)) :=
  ⟨⟨chang_unitRes_p_equiv_inputRes,
      treeRes_p_equiv_dpllNoCache,
      inputRes_strictly_p_dominated_by_treeRes,
      inputRes_strictly_p_dominated_by_orderedRes,
      treeRes_orderedRes_incomparable⟩,
    ⟨treeRes_strictly_below_formulaCache,
      dpllNoCache_strictly_below_formulaCache,
      formulaCache_strictly_below_compCache,
      inputRes_strictly_below_formulaCache,
      inputRes_strictly_below_compCache,
      orderedRes_not_p_simulates_formulaCache,
      orderedRes_not_p_simulates_compCache⟩,
    ⟨activeCache_p_simulates_dpllNoCache,
      activeCompCache_p_simulates_activeCache,
      fullCache_p_simulates_activeCompCache,
      fullCache_p_equiv_fbdd,
      fbdd_p_equiv_regularRes,
      fullCache_p_equiv_regularRes,
      treeRes_strictly_below_fullCache,
      orderedRes_strictly_below_fbdd,
      orderedRes_strictly_below_fullCache⟩,
    ⟨fbdd_strictly_below_poolRes,
      fullCache_strictly_below_poolRes,
      activeCompCache_strictly_below_poolRes,
      activeCache_strictly_below_poolRes,
      dagRes_p_simulates_poolRes,
      cdcl_equiv_dagRes,
      fbdd_strictly_below_cdcl,
      fullCache_strictly_below_cdcl,
      activeCompCache_strictly_below_cdcl,
      activeCache_strictly_below_cdcl⟩⟩

/-! ## Section 3: Unified Unconditional Exponential Lower Bounds Atlas -/

/-- **Unconditional Exponential Lower Bounds Atlas Across Memoized DPLL, Caching, FBDD, and CDCL:**
aggregates the concrete separating upper/lower bounds (`linSepCNF`, `compSepCNF`, `orderedSepCNF`,
`ajpuGtCNF`) together with the BSW width-to-size bottlenecks and unconditional `2^{Ω(n)}` lower
bounds across `PHP`, expander Graph-PHP, `3D`-grid / MGG Tseitin, random `3`-CNF, and explicit
expander `k`-CNF families for `FBDD`, `FullCache`, `ActiveCompCache`, `ActiveCache`, syntactic
`FormulaCache`, and `CDCL+Restarts`. -/
theorem memoized_dpll_unconditional_lower_bounds_atlas :
    -- 1. Concrete hierarchy separation witnesses
    ((∀ (h : Nat) (hh : 1 ≤ h),
        (∃ P : FormulaCacheProof (linSepCNF h hh), P.size ≤ 4 * (h + 1) ^ 2 + 1) ∧
        (∀ t : TreeResProof (linSepCNF h hh), 2 ^ (h - 1) ≤ t.tree.size)) ∧
      (∀ (m : Nat) (hm : 2 ≤ m),
        (∃ P : CompCacheProof (compSepCNF (2 * m) (by omega)), P.size ≤ 9 * (2 * m + 1) ^ 2) ∧
        (∀ P : FormulaCacheProof (compSepCNF (2 * m) (by omega)), 2 ^ m ≤ P.size)) ∧
      (∀ (k : Nat), 1 ≤ k →
        (∃ πd : DAGResProof (ajpuGtCNF k), πd.size ≤ 300000 * k ^ 3) ∧
        (∃ πp : PoolResProof (ajpuGtCNF k), πp.size ≤ 7000000000 * k ^ 6) ∧
        (∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size) ∧
        (∀ P : FullCacheProof (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ 2 * P.size))) ∧
    -- 2. BSW width-to-size / width-to-conflict bottlenecks across FBDD, FullCache, and CDCL
    ((∀ {n : Nat} (cnf : CNF n) (B : FBDDRefutation cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size) ∧
      (∀ {n : Nat} (cnf : CNF n) (P : FullCacheProof cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size) ∧
      (∀ {n : Nat} (cnf : CNF n) (σ : CDCLRefutation cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤
          cnf.length + 1 + cdclConflicts σ * (n + 1))) ∧
    -- 3. Universal 2^{Ω(n)} lower bounds across PHP, Graph-PHP, Tseitin, Random 3-CNF, Expander k-CNF
    ((∀ (n : Nat), 4 ^ 125 ≤ n →
        ∀ P : FullCacheProof (phpCNF n),
          2 ^ (PNP.AC0FregePHPLowerBound.natRoot 125 n) ≤
            (2 * P.size * (3 * n + 4) + 1) * (2 * (n + 1) * n + 2 * n + 5) + 1) ∧
      (∀ {n : Nat}, 6400000 ≤ n →
        let F := graphBijectivePHPCNF (explicitExpanderBipartiteGraph n)
        (∀ B : FBDDRefutation F, 2 ^ (n / expGraphResConst) ≤ B.size) ∧
        (∀ P : FullCacheProof F, 2 ^ (n / expGraphResConst) ≤ 2 * P.size)) ∧
      (∀ (m : Nat), 2 ≤ m →
        ∀ charge : Fin (grid3Graph m).numV → Bool,
        totalCharge (grid3Graph m) charge = true →
        let F := tseitinCNF (grid3Graph m) charge
        (∀ B : FBDDRefutation F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ B.size) ∧
        (∀ P : FullCacheProof F, 2 ^ ((m * m / 9 - 6) ^ 2 / (24 * (m * m * m))) ≤ 2 * P.size)) ∧
      (∀ (n : Nat), 64 ≤ n →
        ∀ charge : Fin (simpleGraphToTseitin (explicitMGTGraph n)).numV → Bool,
        totalCharge (simpleGraphToTseitin (explicitMGTGraph n)) charge = true →
        let F := tseitinCNF (simpleGraphToTseitin (explicitMGTGraph n)) charge
        (∀ B : FBDDRefutation F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ B.size) ∧
        (∀ P : FullCacheProof F, 2 ^ ((n / 93 - 22) ^ 2 / (176 * n)) ≤ 2 * P.size)) ∧
      (∀ {n Δ : Nat}, 6 ≤ Δ → randomKCNFDAGThreshold 3 Δ ≤ n →
        ∀ F ∈ goodRandomKCNFs n 3 Δ,
          F.toCNF.Unsatisfiable ∧
          (∀ B : FBDDRefutation F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ B.size) ∧
          (∀ P : FullCacheProof F.toCNF, 2 ^ (n / randomKCNFDAGSizeConst 3 Δ) ≤ 2 * P.size)) ∧
      (∃ C : Nat, 1 ≤ C ∧ ∀ n : Nat, C ≤ n →
        (∀ B : FBDDRefutation (universalExpanderKCNF n), 2 ^ (n / C) ≤ B.size) ∧
        (∀ P : FullCacheProof (universalExpanderKCNF n), 2 ^ (n / C) ≤ 2 * P.size) ∧
        (∀ σ : CDCLRefutation (universalExpanderKCNF n),
          2 ^ (n / C) ≤
            (universalExpanderKCNF n).length + 1 + cdclConflicts σ * (3 * n + 1 + 1)))) := by
  refine ⟨⟨fun h hh => ⟨linSepCNF_poly_formulaCache_refutation h hh,
          fun t => (linSepCNF_exp_treeRes_lower_bound h hh t).2⟩,
        fun m hm => ⟨compSepCNF_poly_compCache_refutation (2 * m) (by omega),
          fun P => compSepCNF_exp_formulaCache_lb hm P⟩,
        fun k hk => let h := poolRes_and_dagRes_exp_separate_fbdd_and_fullCache k hk
          ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩⟩,
    ⟨fun cnf B => (fbdd_bsw_width_size_tradeoff cnf B).2,
      fun cnf P => (fullCache_bsw_width_size_tradeoff cnf P).2,
      cdcl_unconditional_exponential_lower_bounds_synthesis.1⟩,
    ⟨fun n hn => (phpCNF_fbdd_and_caching_exp_lb n hn).2.2.1,
      fun hn => let h := explicitExpanderGraphPHP_fbdd_and_caching_exp_lb hn; ⟨h.1, h.2.1⟩,
      fun m hm ch hodd => let h := grid3_tseitin_fbdd_and_caching_exp_lb m hm ch hodd; ⟨h.1, h.2.1⟩,
      fun n hn ch hodd =>
        let h := explicit_mgt_tseitin_fbdd_and_caching_exp_lb n hn ch hodd; ⟨h.1, h.2.1⟩,
      fun hΔ hn F hF =>
        let h := (random_3cnf_fbdd_and_caching_exp_lb hΔ hn).1 F hF; ⟨h.1, h.2.1, h.2.2.1⟩,
      ?_⟩⟩
  obtain ⟨C₁, hC₁, hExp1⟩ := expanderKCNF_families_fbdd_and_caching_exp_lb
  obtain ⟨C₂, hC₂, hExp2⟩ := cdcl_unconditional_exponential_lower_bounds_synthesis.2.2.2.2.2
  refine ⟨max C₁ C₂, by omega, fun n hn => ?_⟩
  have h1 := (hExp1 n (le_trans (le_max_left _ _) hn)).2.2
  have h2 := (hExp2 n (le_trans (le_max_right _ _) hn)).2.2
  have hdiv1 : n / max C₁ C₂ ≤ n / C₁ := Nat.div_le_div_left (le_max_left _ _) hC₁
  have hdiv2 : n / max C₁ C₂ ≤ n / C₂ := Nat.div_le_div_left (le_max_right _ _) hC₂
  exact ⟨fun B => Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv1) (h1.1 B),
    fun P => Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv1) (h1.2.1 P),
    fun σ => Nat.le_trans (Nat.pow_le_pow_right (by omega) hdiv2) (h2 σ)⟩

/-! ## Section 4: Master Capstone Grand Atlas -/

/-- **Beame–Impagliazzo–Pitassi–Segerlind Memoized-DPLL & SAT-Solver Proof-Complexity Grand Atlas
(`bips_memoized_dpll_grand_atlas`):**
single kernel-checked synthesis uniting:
1. Soundness, completeness, and linear `RegularRes ≡_p FBDD ≡_p FullCache` compilers
   (`canonical_caching_simulation_spine` and `regularRes_le_fbdd_and_fc`);
2. Full simulation and strict-separation lattice across `UnitRes`, `InputRes`, `TreeRes`,
   `DPLL_no_cache`, `OrderedRes`, `FormulaCache`, `CompCache`, `ActiveCache`, `ActiveCompCache`,
   `FullCache`, `FBDD`, `RegularRes`, `PoolRes`, `DAGRes`, and `CDCL+Restarts`;
3. Unconditional `2^{Ω(n)}` lower bounds across all six classic hard CNF families plus concrete
   caching separation witnesses;
4. Full integration with `SubResolutionGrandAtlas` and `CDCLWidthAndRestartsAtlas`. -/
theorem bips_memoized_dpll_grand_atlas :
    -- Pillar 1: Exact soundness, completeness, and linear BIPS equivalences
    ((∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (FormulaCacheProof cnf)) ∧
      (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (CompCacheProof cnf)) ∧
      (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable ↔ Nonempty (FBDDRefutation cnf)) ∧
      (∀ {n : Nat} {cnf : CNF n} (π : RegularResProof cnf),
        ∃ (B : FBDDRefutation cnf) (P : FullCacheProof cnf),
          B.size ≤ π.size ∧ P.size ≤ 3 * π.size + 1) ∧
      (∀ {n : Nat} {cnf : CNF n} (P : FullCacheProof cnf),
        ∃ (B : FBDDRefutation cnf) (π : RegularResProof cnf),
          B.size ≤ 2 * P.size ∧ π.size ≤ 2 * P.size)) ∧
    -- Pillar 2: Complete SAT-solver & caching hierarchy
    ((PSimulates formulaCacheSystem treeResSystem ∧ ¬ PSimulates treeResSystem formulaCacheSystem) ∧
      (PSimulates compCacheSystem formulaCacheSystem ∧
        ¬ PSimulates formulaCacheSystem compCacheSystem) ∧
      (PSimulates fbddSystem orderedResSystem ∧ ¬ PSimulates orderedResSystem fbddSystem) ∧
      (PSimulates fullCacheSystem fbddSystem ∧ PSimulates fbddSystem fullCacheSystem) ∧
      (PSimulates fbddSystem regularResSystem ∧ PSimulates regularResSystem fbddSystem) ∧
      (PSimulates poolResSystem fbddSystem ∧ ¬ PSimulates fbddSystem poolResSystem) ∧
      (PSimulates cdclSystem fullCacheSystem ∧ ¬ PSimulates fullCacheSystem cdclSystem) ∧
      (PSimulates cdclSystem dagResSystem ∧ PSimulates dagResSystem cdclSystem)) ∧
    -- Pillar 3: BSW width-size bottleneck & unconditional exponential lower bounds
    ((∀ {n : Nat} (cnf : CNF n) (B : FBDDRefutation cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ B.size) ∧
      (∀ {n : Nat} (cnf : CNF n) (P : FullCacheProof cnf),
        2 ^ ((minDAGResWidth cnf - cnfWidth cnf) ^ 2 / (8 * n)) ≤ 2 * P.size) ∧
      (∀ {m : Nat} (hm : 2 ≤ m) (P : FormulaCacheProof (compSepCNF (2 * m) (by omega))),
        2 ^ m ≤ P.size) ∧
      (∀ k : Nat, ∀ B : FBDDRefutation (ajpuGtCNF k), 2 ^ ((k - 4) / 6) ≤ B.size)) ∧
    -- Pillar 4: Sub-Resolution & CDCL width/restarts/automatability integration
    ((∀ {n : Nat} {cnf : CNF n} (σ : CDCLRefutation cnf),
        ∃ δ : DAGResProof cnf, δ.size ≤ cnf.length + 1 + cdclConflicts σ * (n + 1)) ∧
      (∀ {n : Nat} (F : CNF n) (π : DAGResProof F),
        let wStar := min (cnfWidth F + Nat.sqrt (8 * n * (Nat.log2 π.size + 1))) (2 * n)
        ∃ π' : DAGResProof F,
          PNP.BSWWidthBoundedResAutomator.bswWidthAutomate F wStar = some π' ∧
          π'.width ≤ wStar ∧
          π'.size ≤ (2 * n + 1) ^ (wStar + 1)) ∧
      (Automatable PNP.DAGResolutionVerifier.dagResVerifier → InP satWord)) :=
  ⟨⟨canonical_caching_simulation_spine.2.2.2.2.2.2.2.2.2.1,
      canonical_caching_simulation_spine.2.2.2.2.2.2.2.2.2.2.1,
      canonical_caching_simulation_spine.2.2.2.2.2.2.2.2.2.2.2,
      regularRes_le_fbdd_and_fc.1,
      regularRes_le_fbdd_and_fc.2.2.1⟩,
    ⟨treeRes_strictly_below_formulaCache,
      formulaCache_strictly_below_compCache,
      orderedRes_strictly_below_fbdd,
      fullCache_p_equiv_fbdd,
      fbdd_p_equiv_regularRes,
      fbdd_strictly_below_poolRes,
      fullCache_strictly_below_cdcl,
      cdcl_equiv_dagRes⟩,
    ⟨fun cnf B => (fbdd_bsw_width_size_tradeoff cnf B).2,
      fun cnf P => (fullCache_bsw_width_size_tradeoff cnf P).2,
      fun hm P => compSepCNF_exp_formulaCache_lb hm P,
      fun k => (ajpuGtCNF_fbdd_and_caching_exp_lb k).1⟩,
    ⟨aft_cdcl_width_and_restarts_grand_atlas.1,
      aft_cdcl_width_and_restarts_grand_atlas.2.2.2.2.2.1,
      aft_cdcl_width_and_restarts_grand_atlas.2.2.2.2.2.2⟩⟩

end PNP.MemoizedDPLLAndCachingAtlas
