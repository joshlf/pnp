/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.ABSRWUnifiedProofSpaceCore
import PNP.ABSRWResolutionClauseSpaceLowerBounds
import PNP.ABSRWPCMonomialSpaceAndFregeSpace
import PNP.AlgebraicProofSpaceTradeoffAtlas
import PNP.ResolutionTimeSpaceTradeoffAtlas
import PNP.EstebanToranStrahlerTreeSpace
import PNP.AlgebraicMonomialSpaceFrameworkAtlas
import PNP.TotalSymbolSpaceLowerBoundsAndAtlas

/-!
# Unified Propositional Proof Space Atlas (Alekhnovich–Ben-Sasson–Razborov–Wigderson 2002)

This capstone atlas bundles the mechanized unified propositional space-complexity theory of
Alekhnovich, Ben-Sasson, Razborov, and Wigderson (2002), *Space Complexity in Propositional
Calculus* (*SIAM J. Comput.* **31**(4):1184–1211, `doi:10.1137/S0097539700366735`), across
**Resolution**, **Polynomial Calculus (`PC_F` / `PCR_F`)**, and **Frege / `AC⁰`-Frege**, together
with the published space-complexity and time–space trade-off atlases in this library.

## Five Pillars

1. **Unified Blackboard Space Core (`absrw_unified_blackboard_pillar`):**
   - Simultaneous-erasure blackboard Resolution (`ABSRWResProof`) with choice-free soundness,
     restriction closure, and exact `±1` equivalence with add-before-erase `ResConfigProof` and
     `ResSpaceProof`.
   - Exact universal `n + 1` clause-space upper bound for every unsatisfiable `n`-variable CNF
     (`absrwRes_universal_clauseSpace_ub`), plus Strahler/depth tree scheduling
     (`treeRes_absrwSpace_le_strahler`, `treeRes_resSpace_le_depth_add_two`).
   - Standard blackboard Polynomial Calculus `PC_F` without twin variables (`PCSpaceProof`),
     exact `2 ^ clausePosCount c` monomial count for clean clauses, and space-preserving
     `PC_F → PCR_F` compilations (`pcSpace_to_pcrSpace_of_clean`, `pcSpace_to_pcrSpace_of_width`).
2. **ABSRW Resolution Clause-Space Lower-Bound Engine (`absrw_resolution_clause_space_lb_pillar`):**
   - General `(s, r)` semantic-adversary theorem (`absrw_adversary_clauseSpace_lb`:
     `s ≤ r * (π.clauseSpace - 1)`), instantiated on:
     - `phpCNF n`: tight `n + 1 ≤ π.clauseSpace` matching `∃ π, π.clauseSpace ≤ n + 2`;
     - `ctCNF n`: exact matching `n + 1` upper and lower bounds on `2 ^ n` clauses;
     - `(s, 1)`-online matchings (`s + 1 ≤ π.clauseSpace`) and `(2 * s, 1 + δ)`-bipartite expanders
       (`δ * s + 1 ≤ π.clauseSpace`);
     - explicit `10`-CNF expander `graphPHPCNF` (`Ω(n)`) and explicit `3`-CNF expander
       `expanderTseitin3CNF` (`Ω(m)`).
3. **Polynomial Calculus `PC_F` & `PCR_F` Monomial-Space Theory (`absrw_pc_pcr_monomial_space_pillar`):**
   - Essential clean-clause lower bound (`2 ^ clausePosCount c ≤ pcMonomialSpace π`) over every
     field `[Field F]`.
   - Unconditional exponential `PC_F` vs. `PCR_F` monomial-space separation on `ctCNF n` (`2 ^ n`
     vs. `≤ n + 8`) and on `phpCNF n` (`2 ^ n` vs. tight `Θ(n)`: `(n + 2) / 4 < Space ≤ n + 9`).
   - Direct algebraic `phpPolySystem F n` lower bound (`n + 1 ≤ pcPolyMonomialSpace π`) in
     `PCPolySpaceProof F` over every field `F`.
   - Constant-width expander lower bounds in **both** `PCR_F` and `PC_F` over every field `F`:
     general `(2 * s, 2 + δ)`-expanders, explicit `10`-CNF `graphPHPCNF` (`Ω(n)`), explicit
     `3`-CNF `expanderTseitin3CNF` (`Ω(√m)` contrasting with degree-`≤ 3` linear size over
     `ZMod 2`), and explicit `10`-CNF `graphBijectivePHPCNF` (`Ω(√n)`).
4. **Frege & `AC⁰`-Frege Space Upper Bounds & Cross-System Separations
   (`absrw_frege_and_cross_system_separation_pillar`):**
   - Choice-free `DAGResProof` and `ABSRWResProof` compilations to `O(1)` (`≤ 5`) Frege line
     space (`dagRes_to_const_space_frege`, `absrwRes_to_const_space_frege`,
     `every_unsat_cnf_const_space_frege`), `O(log S)` tree-like Frege line space
     (`treeFrege_log_space_ub`), and `AC⁰_d → AC⁰_{d+1}` `≤ 5` formula-space collapse.
   - Cross-system separations on `phpCNF n`, explicit `10`-CNF `graphPHPCNF`, and explicit
     `3`-CNF `expanderTseitin3CNF` contrasting `O(1)` (`≤ 5`) Frege line space against `Ω(n)`
     Resolution clause space and `Ω(n)` / `Ω(√m)` / `2 ^ n` `PCR_F` and `PC_F` monomial space.
5. **Library Context Atlases (`UnifiedPropositionalSpaceABSRWAtlasPackage`):**
   - Bundles Pillars 1–4 with `EstebanToranStrahlerTreeSpace.completeBinaryTree_requires_log_treeSpace`,
     `TotalSymbolSpaceLowerBoundsAndAtlas.propositional_proof_space_grand_atlas`,
     `AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas`,
     `AlgebraicMonomialSpaceFrameworkAtlas.algebraic_monomial_space_framework_grand_atlas`, and
     `ResolutionTimeSpaceTradeoffAtlas.resolution_time_space_tradeoff_grand_atlas`.

## Transparent Scope & Encoding Notes

- **Simultaneous-erasure vs. add-before-erase Resolution:** `ABSRWResProof` erases obsolete clauses
  simultaneously with downloading/resolving a new clause, attaining the exact universal `n + 1`
  upper bound matching `CT_n` at `n + 1`. Add-before-erase models (`ResConfigProof`,
  `ResSpaceProof`) pay one temporary slot (`n + 2` universal upper bound), linked by exact `±1`
  simulations (`resConfig_to_absrwRes`, `absrwRes_to_resSpace`).
- **`PC_F` (no twin variables) vs. `PCR_F` (twin variables):** Wide positive clauses (`CT_n`,
  `phpCNF n`) carry `2 ^ n` monomials in `PC_F` without twin variables, separating `PC_F`
  exponentially from `PCR_F` (`O(n)`). On constant-width expanders (`10`-CNF `GraphPHP`, `3`-CNF
  Tseitin) where every `PC_F` axiom has `O(1)` monomials, the `Ω(n)` (`GraphPHP`) and `Ω(√m)`
  (Tseitin, via width-to-space) lower bounds hold in both `PC_F` and `PCR_F` over every field `F`.
- **Frege line/formula space vs. total symbol space:** Conjunction packing collapses Frege
  line/formula count to `≤ 5` (`O(1)`) while total symbol space scales linearly with derivation
  size (`O(S)`), and tree-like Frege line space scales as `O(log S)` via Strahler rank.
-/

namespace PNP.UnifiedPropositionalSpaceABSRWAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.ABSRWPCMonomialSpaceAndFregeSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.OntoAndBijectivePHPCore
open PNP.GraphBijectivePHPExpanderResLB
open PNP.BonacinaGalesiPHPAndGraphSpaceLB
open PNP.AlgebraicVsSemiAlgebraicSpaceAtlas
open PNP.FregeTreeAndDepth
open PNP.BlackboardFregeSpaceCore
open PNP.EstebanToranStrahlerTreeSpace

/-- **Pillar 1 (`absrw_unified_blackboard_pillar`):**
simultaneous-erasure Resolution soundness, universal `n + 1` clause-space upper bound, `±1`
equivalence with `ResConfigProof`/`ResSpaceProof`, Strahler/depth tree scheduling, and standard
`PC_F` soundness, `2 ^ posCount` clean-clause support, and `PC_F → PCR_F` compilations. -/
theorem absrw_unified_blackboard_pillar :
    (∀ {n : Nat} {cnf : CNF n}, ABSRWResProof cnf → cnf.Unsatisfiable) ∧
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ π : ABSRWResProof cnf, π.clauseSpace ≤ n + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : ABSRWResProof cnf),
      ∃ π' : ResSpaceProof cnf, resClauseSpace π' ≤ π.clauseSpace + 1) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : ResConfigProof cnf),
      (resConfig_to_absrwRes π).clauseSpace = π.clauseSpace) ∧
    (∀ {n : Nat} {cnf : CNF n} (π : TreeResProof cnf),
      ∃ π' : ABSRWResProof cnf,
        π'.clauseSpace ≤ strahlerRank (treeResToBinTree π.tree) ∧
        π'.clauseSpace ≤ treeResDepth π.tree + 1) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n}, PCSpaceProof F cnf → cnf.Unsatisfiable) ∧
    (∀ (F : Type) [Field F] {n : Nat} {c : Clause n}, clauseIsClean c →
      (pcClausePoly F c).support.card = 2 ^ clausePosCount c) ∧
    (∀ (F : Type) [Field F] {n : Nat} {cnf : CNF n},
      (∀ c ∈ cnf, clauseIsClean c) →
      ∀ π : PCSpaceProof F cnf,
        ∃ π' : PCRSpaceProof F cnf, pcrMonomialSpace π' ≤ 9 * pcMonomialSpace π + 12) := by
  refine ⟨fun π => absrwRes_sound π,
    fun huns => let ub := absrwRes_universal_clauseSpace_ub huns; ⟨ub.1, ub.2⟩,
    fun π => let rs := absrwRes_to_resSpace π; ⟨rs.1, rs.2⟩,
    fun π => (resConfig_to_absrwRes_preserves π).1,
    fun π => let t := treeRes_absrwSpace_le_strahler π; ⟨t.1, t.2.1, t.2.2.1⟩,
    fun _ _ _ _ π => pcSpace_sound π,
    fun F _ _ _ hcl => card_support_pcClausePoly_of_clean (F := F) hcl,
    fun _ _ _ _ hcl π => pcSpace_to_pcrSpace_of_clean hcl π⟩

/-- **Pillar 2 (`absrw_resolution_clause_space_lb_pillar`):**
the ABSRW `(s, r)` semantic-adversary lower-bound engine, tight `n + 1 ≤ Space ≤ n + 2` on
`phpCNF n`, exact `n + 1` on `ctCNF n`, `(2 * s, 1 + δ)`-expander bounds, and explicit `10`-CNF
`GraphPHP` and `3`-CNF Tseitin linear clause-space lower bounds. -/
theorem absrw_resolution_clause_space_lb_pillar :
    (∀ {n s r : Nat} {cnf : CNF n}, ABSRWClauseSpaceAdversary cnf s r →
      ∀ π : ABSRWResProof cnf, s ≤ r * (π.clauseSpace - 1)) ∧
    (∀ n : Nat,
      (∀ π : ABSRWResProof (phpCNF n), n + 1 ≤ π.clauseSpace) ∧
      (∃ π : ABSRWResProof (phpCNF n), π.clauseSpace ≤ n + 2)) ∧
    (∀ n : Nat,
      (ctCNF n).length = 2 ^ n ∧
      (∃ π : ABSRWResProof (ctCNF n), π.clauseSpace ≤ n + 1) ∧
      (∀ π : ABSRWResProof (ctCNF n), n + 1 ≤ π.clauseSpace)) ∧
    (∀ {n s delta : Nat} {cnf : CNF n}, 1 ≤ delta →
      IsBipartiteExpander cnf (2 * s) (1 + delta) →
      ∀ π : ABSRWResProof cnf, delta * s + 1 ≤ π.clauseSpace) ∧
    (∀ {n : Nat}, 320000 ≤ n →
      ∀ π : ABSRWResProof (graphPHPCNF (explicitExpanderBipartiteGraph n)),
        (n / 320000) / 2 < π.clauseSpace + 7) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := PNP.ABSRWGenerator.explicitExpanderMat m
      let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (expanderTseitin3CNF A hwt b).Unsatisfiable ∧
        cnfWidth (expanderTseitin3CNF A hwt b) ≤ 3 ∧
        ∀ π : ABSRWResProof (expanderTseitin3CNF A hwt b), m / 4832 - 4 ≤ π.clauseSpace) := by
  refine ⟨fun adv π => absrw_adversary_clauseSpace_lb adv π,
    fun n => ⟨(absrw_php_clauseSpace_lb n).1, absrw_php_clauseSpace_ub n⟩,
    fun n => let h := absrw_ctCNF_exact_clauseSpace n; ⟨h.1, h.2.2.1, h.2.2.2.1⟩,
    fun hdelta hexp => (absrw_bipartite_expander_clauseSpace_lb hdelta hexp).1,
    fun hn => (absrw_explicit_expander_graphPHP_clauseSpace_lb hn).2.2.1,
    fun m hm => ?_⟩
  obtain ⟨b, huns, hw, hlb, _⟩ := absrw_explicit_expander_tseitin_clauseSpace_lb m hm
  exact ⟨b, huns, hw, hlb⟩

/-- **Pillar 3 (`absrw_pc_pcr_monomial_space_pillar`):**
all-field `PC_F` and `PCR_F` monomial-space lower bounds and separations: `CT_n` exponential
`PC_F` vs. `PCR_F` separation, `phpCNF n` `2 ^ n` vs. tight `Θ(n)` separation, direct algebraic
`phpPolySystem F n` `n + 1` lower bound, general `(2 * s, 2 + δ)`-expanders, explicit `10`-CNF
`GraphPHP` `Ω(n)`, explicit `3`-CNF Tseitin `Ω(√m)` (vs. degree-`≤ 3` linear size over `ZMod 2`),
and explicit `10`-CNF `graphBijectivePHPCNF` `Ω(√n)`. -/
theorem absrw_pc_pcr_monomial_space_pillar :
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ π : PCSpaceProof F (ctCNF n), 2 ^ n ≤ pcMonomialSpace π) ∧
      (∃ π : PCRSpaceProof F (ctCNF n), pcrMonomialSpace π ≤ n + 8)) ∧
    (∀ (F : Type) [Field F] (n : Nat),
      (∀ π : PCSpaceProof F (phpCNF n), 2 ^ n ≤ pcMonomialSpace π) ∧
      (∀ π : PCRSpaceProof F (phpCNF n), (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∃ π : PCRSpaceProof F (phpCNF n), pcrMonomialSpace π ≤ n + 9) ∧
      (∀ π : PCPolySpaceProof F (phpPolySystem F n), n + 1 ≤ pcPolyMonomialSpace π)) ∧
    (∀ (F : Type) [Field F] {n s delta : Nat} {cnf : CNF n},
      1 ≤ delta → IsBipartiteExpander cnf (2 * s) (2 + delta) →
      (∀ π : PCRSpaceProof F cnf, (delta * s) / 8 < pcrMonomialSpace π) ∧
      (∀ k : Nat, (∀ c ∈ cnf, c.length ≤ k) →
        ∀ π : PCSpaceProof F cnf, (delta * s) / 8 < pcMonomialSpace π + 8 * 2 ^ k + 12)) ∧
    (∀ {n : Nat}, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcMonomialSpace π + 8204)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := PNP.ABSRWGenerator.explicitExpanderMat m
      let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (∃ π_pcr : PCRSpaceProof (ZMod 2) (expanderTseitin3CNF A hwt b),
          π_pcr.steps.length ≤ 7512 * m + 1 ∧ pcrSpaceMaxDegree π_pcr ≤ 3) ∧
        (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
        (∀ (F : Type) [Field F] (π : PCSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * (pcMonomialSpace π + 76) * (pcMonomialSpace π + 77) + 4)) ∧
    (∀ {n : Nat}, 6400000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphBijectivePHPCNF G)),
        2 * ((n / 160000) / 2 + 1) ≤ 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 10) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphBijectivePHPCNF G)),
        2 * ((n / 160000) / 2 + 1) ≤
          2 * (pcMonomialSpace π + 8204) * (pcMonomialSpace π + 8205) + 10)) := by
  refine ⟨pc_vs_pcr_ctCNF_exp_separation,
    fun F _ n =>
      let h := pc_vs_pcr_phpCNF_separation F n
      ⟨h.1, h.2.1, h.2.2, pc_poly_php_monomial_space_lb F n⟩,
    fun F _ _ _ _ _ hdelta hexp =>
      let h := absrw_bipartite_expander_pc_pcr_monomial_space_lb F hdelta hexp
      ⟨h.1, h.2.2⟩,
    fun hn =>
      let h := absrw_explicit_expander_graphPHP_pc_pcr_lb hn
      ⟨h.2.2.1, h.2.2.2⟩,
    fun m hm => ?_,
    fun hn =>
      let h := absrw_explicit_expander_graphBijectivePHP_pc_pcr_lb hn
      ⟨h.2.1, h.2.2⟩⟩
  obtain ⟨b, _, _, hlin, hpcr, hpc⟩ := absrw_explicit_expander_tseitin_pc_pcr_lb m hm
  exact ⟨b, hlin, hpcr, hpc⟩

/-- **Pillar 4 (`absrw_frege_and_cross_system_separation_pillar`):**
`O(1)` (`≤ 5`) Frege line space for every unsatisfiable CNF, `O(log S)` tree-like Frege line space,
`AC⁰_d → AC⁰_{d+1}` `≤ 5` formula-space collapse, and cross-system separations contrasting `O(1)`
Frege against `Ω(n)` Resolution and `Ω(n)` / `Ω(√m)` / `2 ^ n` `PCR_F` and `PC_F`. -/
theorem absrw_frege_and_cross_system_separation_pillar :
    (∀ {n : Nat} {cnf : CNF n}, cnf.Unsatisfiable →
      ∃ b : FregeCNFRefutation cnf, fregeLineSpace b ≤ 5) ∧
    (∀ {φ : BForm} (π : TreeFregeProof φ),
      ∃ b : FregeBlackboardDeriv [] φ, b.formulaSpace ≤ Nat.log2 π.treeSize + 2) ∧
    (∀ {n d : Nat} {cnf : CNF n} (π : AC0FregeBlackboardDeriv d cnf),
      ∃ b : AC0FregeBlackboardDeriv (d + 1) cnf, b.formulaSpace ≤ 5) ∧
    (∀ n : Nat,
      (∃ b : FregeCNFRefutation (phpCNF n), fregeLineSpace b ≤ 5) ∧
      (∀ π : ABSRWResProof (phpCNF n), n + 1 ≤ π.clauseSpace) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (phpCNF n)),
        (n + 2) / 4 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (phpCNF n)), 2 ^ n ≤ pcMonomialSpace π)) ∧
    (∀ {n : Nat}, 320000 ≤ n →
      let G := explicitExpanderBipartiteGraph n
      (∃ b : FregeCNFRefutation (graphPHPCNF G), fregeLineSpace b ≤ 5) ∧
      (∀ π : ABSRWResProof (graphPHPCNF G), (n / 320000) / 2 < π.clauseSpace + 7) ∧
      (∀ (F : Type) [Field F] (π : PCRSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcrMonomialSpace π) ∧
      (∀ (F : Type) [Field F] (π : PCSpaceProof F (graphPHPCNF G)),
        (n / 320000) / 2 < pcMonomialSpace π + 8204)) ∧
    (∀ (m : Nat) (hm : 1208 ≤ m),
      let A := PNP.ABSRWGenerator.explicitExpanderMat m
      let hwt := PNP.ABSRWGenerator.explicitExpanderMat_exactRowWeight m (by omega)
      ∃ b : Fin (2 * m) → Bool,
        (∃ bf : FregeCNFRefutation (expanderTseitin3CNF A hwt b), fregeLineSpace bf ≤ 5) ∧
        (∀ π : ABSRWResProof (expanderTseitin3CNF A hwt b), m / 4832 - 4 ≤ π.clauseSpace) ∧
        (∀ (F : Type) [Field F] (π : PCRSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * pcrMonomialSpace π * (pcrMonomialSpace π + 1) + 4) ∧
        (∀ (F : Type) [Field F] (π : PCSpaceProof F (expanderTseitin3CNF A hwt b)),
          m / 4832 < 2 * (pcMonomialSpace π + 76) * (pcMonomialSpace π + 77) + 4)) := by
  refine ⟨fun huns => let b := every_unsat_cnf_const_space_frege huns; ⟨b.1, b.2.1⟩,
    fun π => let b := treeFrege_log_space_ub π; ⟨b.1, b.2.1⟩,
    fun π => let b := ac0Frege_depth_bump_const_space_ub π; ⟨b.1, b.2.1⟩,
    fun n =>
      let h := frege_vs_res_and_pc_pcr_php_separation n
      ⟨h.1, h.2.1, h.2.2.2.1, h.2.2.2.2.2.1⟩,
    fun hn =>
      let h := frege_vs_res_and_pc_pcr_expander_graphPHP_separation hn
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
    fun m hm => ?_⟩
  obtain ⟨b, _, _, hfr, hres, hpcr, hpc⟩ :=
    frege_vs_res_and_pc_pcr_expander_tseitin_separation m hm
  exact ⟨b, hfr, hres, hpcr, hpc⟩

/-- Capstone package uniting the four ABSRW 2002 pillars with the published proof-space and
time–space trade-off atlases across Resolution, Polynomial Calculus, and Frege. -/
structure UnifiedPropositionalSpaceABSRWAtlasPackage : Prop where
  -- Pillar 1: unified blackboard space core (`ABSRWRes`, `PC`, `PCR`, `Frege`).
  unifiedCore : type_of% @absrw_unified_blackboard_pillar
  -- Pillar 2: ABSRW Resolution clause-space lower-bound engine (`PHP`, `CT_n`, expanders).
  resolutionLowerBounds : type_of% @absrw_resolution_clause_space_lb_pillar
  -- Pillar 3: all-field `PC_F` & `PCR_F` monomial-space lower bounds & separations.
  pcAndPCRMonomialSpace : type_of% @absrw_pc_pcr_monomial_space_pillar
  -- Pillar 4: `O(1)` Frege / `O(log S)` tree-Frege / `AC⁰`-Frege bounds & separations.
  fregeAndSeparations : type_of% @absrw_frege_and_cross_system_separation_pillar
  -- Published context: exact logarithmic tree-like blackboard space on complete binary trees.
  strahlerTreeSpace :
    type_of% @PNP.EstebanToranStrahlerTreeSpace.completeBinaryTree_requires_log_treeSpace
  -- Published context: propositional total- and symbol-space grand atlas.
  propositionalTotalSpace :
    type_of% @PNP.TotalSymbolSpaceLowerBoundsAndAtlas.propositional_proof_space_grand_atlas
  -- Published context: algebraic proof-space trade-off grand atlas.
  algebraicSpaceTradeoffs :
    type_of% @PNP.AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas
  -- Published context: algebraic monomial-space framework grand atlas.
  algebraicMonomialFramework :
    type_of% @PNP.AlgebraicMonomialSpaceFrameworkAtlas.algebraic_monomial_space_framework_grand_atlas
  -- Published context: Resolution time–space trade-off grand atlas.
  resolutionTimeSpace :
    type_of% @PNP.ResolutionTimeSpaceTradeoffAtlas.resolution_time_space_tradeoff_grand_atlas

/-- **Unified Propositional Proof Space Grand Atlas (`unified_propositional_space_absrw_atlas`,
Alekhnovich–Ben-Sasson–Razborov–Wigderson 2002):**
all pillars hold unconditionally under standard axioms `[propext, Classical.choice, Quot.sound]`. -/
theorem unified_propositional_space_absrw_atlas : UnifiedPropositionalSpaceABSRWAtlasPackage where
  unifiedCore := absrw_unified_blackboard_pillar
  resolutionLowerBounds := absrw_resolution_clause_space_lb_pillar
  pcAndPCRMonomialSpace := absrw_pc_pcr_monomial_space_pillar
  fregeAndSeparations := absrw_frege_and_cross_system_separation_pillar
  strahlerTreeSpace := PNP.EstebanToranStrahlerTreeSpace.completeBinaryTree_requires_log_treeSpace
  propositionalTotalSpace :=
    PNP.TotalSymbolSpaceLowerBoundsAndAtlas.propositional_proof_space_grand_atlas
  algebraicSpaceTradeoffs :=
    PNP.AlgebraicProofSpaceTradeoffAtlas.algebraic_proof_space_tradeoff_grand_atlas
  algebraicMonomialFramework :=
    PNP.AlgebraicMonomialSpaceFrameworkAtlas.algebraic_monomial_space_framework_grand_atlas
  resolutionTimeSpace :=
    PNP.ResolutionTimeSpaceTradeoffAtlas.resolution_time_space_tradeoff_grand_atlas

end PNP.UnifiedPropositionalSpaceABSRWAtlas
