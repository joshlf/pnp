/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BSGMatchingGameSpaceCore
import PNP.BSGExpanderClauseSpaceLB
import PNP.BSGRandomKCNFSpaceAndWPHP
import PNP.UnifiedPropositionalSpaceABSRWAtlas
import PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas
import PNP.WeakPigeonholeSubexpResAtlas
import PNP.BSWWidthSizeAndExpanderRes

/-!
# Random Formula Resolution Space Grand Atlas (Ben-Sasson–Galesi 2003)

Capstone unification of Ben-Sasson–Galesi (*Random Structures & Algorithms* **23**(1):92–109,
2003, `doi:10.1002/rsa.10089`; *CCC* 2001, `doi:10.1109/ccc.2001.933871`) across five pillars and
live bridges to the published propositional proof complexity atlases:

1. **Pillar 1 (`pillar1_bsg_matching_game_core` — BSG Hall Criterion & Dynamic Matchmaker):**
   Generalizes Hall's matching condition to `k`-matchings (`ClauseVarKMatching`), derives local
   satisfiability (`bsg_expander_local_satisfiability`) from `(r, cNum, cDen)`-expansion
   (`cDen < cNum`), constructs online matchmakers for any rational expansion factor
   `1 + p / cDen > 1` (`1 ≤ p`), and establishes the dynamic blackboard matching-game invariant
   (`BSG` Theorem 3.3).
2. **Pillar 2 (`pillar2_bsg_expander_clause_space_lb` — Expander Space & Wide-Clause Contrast):**
   Establishes `bsg_expander_clause_space_lb` (`BSG` Theorem 3.4: `(p * (r / 2)) / cDen + 1`
   clause space across `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof`, plus
   `(p * (r / 2)) / cDen` total space), the boundary-expander path (`bsg_boundary_expander_clause_space_lb`),
   and the explicit
   width-blind contrast against Atserias–Dalmau (`w(F ⊢ ⊥) - cnfWidth F = 0` on `ctCNF n`, plus
   arbitrary-width expanders and explicit constant-width expanders `graphPHPCNF` / `expanderTseitin3CNF`).
3. **Pillar 3 (`pillar3_bsg_random_kcnf_linear_and_superlinear` — `BSG` Theorems 4.1 & 5.1):**
   Unites parametric `Δ^{1 / (k - 2)}`-regime concentration (`bsg_random_kcnf_parametric_clause_space_lb`
   with `b < d * (k - 2)` and superlinear density `bsg_random_kcnf_superlinear_density_lb`),
   first-moment unsatisfiability above `(2 : ℝ) ^ k * Real.log 2 ≤ (Δ : ℝ)`, random `k`-CNF
   (`k ≥ 4`, integer `(r, k - 2)`-expansion, `BSG` Theorem 4.1), and linear-density random `3`-CNF
   (`Δ ≥ 6`, rational `(r, 15 / 8)`-expansion, `BSG` Theorem 5.1) linear `Ω(n)` clause space with
   `1 - O(1 / n)` probability and matching `n + 1` upper bound.
4. **Pillar 4 (`pillar4_bsg_wphp_space_vs_buss_pitassi` — Arbitrary-`m` `WPHP^m_n` Space vs. Size):**
   Via `WPHPPartialMatching m n` and `fwphpMatchingAdversary m n`, proves exact `n + 1 ≤ clauseSpace`
   across `ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof` for **every** pigeon count
   `m : Nat` (both `wphpCNF m n` and `fwphpCNF m n`), matching `≤ n + 2` for `n + 1 ≤ m`, and
   juxtaposes `Θ(n)` clause space on `WPHP^{2^n}_n` against Buss–Pitassi subexponential
   (`2 ^ (6 * bpRadius n)`) and polynomial (`≤ 25 * m ^ 2`) Resolution size upper bounds.
5. **Pillar 5 (`pillar5_published_space_width_and_wphp_bridges` — Live Published Bridges):**
   Connects directly to `PNP.UnifiedPropositionalSpaceABSRWAtlas` (ABSRW semantic space, `PC_F` /
   `PCR_F`, `O(1)` Frege), `PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas` (Ben-Sasson size–space
   trade-offs), `PNP.WeakPigeonholeSubexpResAtlas` (`WPHP` regular/DAG/ROBP bounds), and
   `PNP.BSWWidthSizeAndExpanderRes` (`BSW` width-to-size and explicit expander `DAGRes` bounds).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.RandomFormulaSpaceBSGAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word nodup_length_le_of_subset
open PNP.DAGResolutionWidthSize
open PNP.BlackboardProofSpaceCore
open PNP.ResolutionBlackboardSpaceCore
open PNP.ABSRWUnifiedProofSpaceCore
open PNP.GalesiKolodziejczykThapenPCRSpace
open PNP.PCRShadowLocalityAndMatching
open PNP.ABSRWResolutionClauseSpaceLowerBounds
open PNP.ABSRWGenerator
open PNP.HrubesPudlakRandomCNFCPLB
open PNP.RandomKCNFExpansionConcentrationCore
open PNP.ChvatalSzemerediRandomResLB
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.RegularResAndROBP
open PNP.BussPitassiSubexpResolutionUB
open PNP.WeakPigeonholeSubexpResAtlas
open PNP.BSWWidthSizeAndExpanderRes
open PNP.UnifiedPropositionalSpaceABSRWAtlas
open PNP.ResolutionSizeSpaceTradeoffsBenSassonAtlas
open PNP.BSGMatchingGameSpaceCore
open PNP.BSGExpanderClauseSpaceLB
open PNP.BSGRandomKCNFSpaceAndWPHP

/-! ## Section 1: Five BSG Random Formula & Matching-Game Pillars -/

/-- **Pillar 1 (`pillar1_bsg_matching_game_core`):**
Generalizes Hall's theorem to `k`-matchings, constructs clause–variable matchings and local
satisfying assignments (`paCard ≤ S.card`) from `(r, cNum, cDen)`-expansion (`cDen < cNum`),
builds rational online matchmakers for any `1 + p / cDen > 1` (`1 ≤ p`, `1 ≤ cDen`), and proves
the dynamic matching-game trace invariant (`BSG` Theorem 3.3). -/
theorem pillar1_bsg_matching_game_core :
    type_of% @bsg_hall_k_matching_of_hall ∧
    (∀ {n r cNum cDen : Nat} {cnf : CNF n},
      cDen ≤ cNum → IsBSGExpander cnf r cNum cDen →
      ∀ S : Finset (Fin cnf.length), S.card ≤ r →
        (∃ ρ : PartialAssign n, paCard ρ = S.card ∧ ∀ ci ∈ S, satByPA ρ cnf[ci]) ∧
        (∃ a : Assignment n, ∀ ci ∈ S, cnf[ci].eval a = true)) ∧
    (∀ {n s p cDen : Nat} {cnf : CNF n},
      1 ≤ p → 1 ≤ cDen → IsBSGExpander cnf (2 * s) (cDen + p) cDen →
      Nonempty (ABSRWClauseSpaceAdversary cnf ((p * s) / cDen) 1)) ∧
    (∀ {n s_cap : Nat} {cnf : CNF n} (M : OnlineMatching cnf s_cap 1)
        (ss : List (ABSRWResStep n)),
      absrwResValid cnf [] ss →
      (∀ m ∈ absrwResTrace [] ss, cfgResClauseSpace m ≤ s_cap) →
      ∃ L : { L : Finset (Fin cnf.length × Fin n) // M.mem L },
        paCard (onlineMatchingPA M L) ≤ cfgResClauseSpace (absrwResRun [] ss) ∧
        L.1.card ≤ cfgResClauseSpace (absrwResRun [] ss) ∧
        ∀ c ∈ absrwResRun [] ss, satByPA (onlineMatchingPA M L) c) :=
  ⟨fun cnf S hhall => bsg_hall_k_matching_of_hall cnf S hhall,
   fun hge hexp _S hS => bsg_expander_local_satisfiability hge hexp hS,
   fun hp hcDen hexp => bsg_matching_game_adversary_of_expander hp hcDen hexp,
   fun M ss hval hcs => bsg_matching_game_trace_invariant M ss hval hcs⟩

/-- **Pillar 2 (`pillar2_bsg_expander_clause_space_lb`):**
Unconditional BSG Theorem 3.4 clause-space and total-space lower bounds for arbitrary rational
`(r, 1 + p / cDen)`-expanders, boundary-expander `DAGRes` width and clause-space bounds, the
explicit wide-clause contrast against Atserias–Dalmau on `ctCNF n`, and explicit constant-width
expander space bounds (`graphPHPCNF` and `expanderTseitin3CNF`). -/
theorem pillar2_bsg_expander_clause_space_lb :
    (∀ {n r p cDen : Nat} {cnf : CNF n},
      1 ≤ p → 1 ≤ cDen → IsBSGExpander cnf r (cDen + p) cDen →
      (∀ π : ABSRWResProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof cnf, (p * (r / 2)) / cDen + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof cnf, (p * (r / 2)) / cDen + 1 ≤ resClauseSpace π) ∧
      (∀ π : ABSRWResProof cnf, (p * (r / 2)) / cDen ≤ π.totalSpace)) ∧
    (∀ {n r : Nat} {cnf : CNF n},
      IsBSGIntExpander cnf r 2 →
      (∀ π : ABSRWResProof cnf, r / 2 + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResConfigProof cnf, r / 2 + 1 ≤ π.clauseSpace) ∧
      (∀ π : ResSpaceProof cnf, r / 2 + 1 ≤ resClauseSpace π)) ∧
    type_of% @bsg_boundary_expander_clause_space_lb ∧
    type_of% @bsg_vs_atserias_dalmau_wide_clause_contrast ∧
    type_of% @bsg_explicit_expander_const_width_space_bounds :=
  ⟨fun hp hcDen hexp =>
     let hcs := bsg_expander_clause_space_lb hp hcDen hexp
     ⟨hcs.1, hcs.2.1, hcs.2.2, bsg_expander_total_space_lb hp hcDen hexp⟩,
   fun hexp => bsg_r2_expander_clause_space_lb hexp,
   bsg_boundary_expander_clause_space_lb,
   bsg_vs_atserias_dalmau_wide_clause_contrast,
   bsg_explicit_expander_const_width_space_bounds⟩

/-- **Pillar 3 (`pillar3_bsg_random_kcnf_linear_and_superlinear`):**
Unites BSG parametric `Δ^{1 / (k - 2)}`-exponent concentration (`b < d * (k - 2)`), explicit
superlinear `k ≥ 4` scaling `Ω(n / (Δ^{1 / (k - 2)} · (log Δ)²))`, and linear-density `Ω(n)`
Resolution clause-space lower bounds with `1 - O(1 / n)` probability for both `k ≥ 4` (`Δ ≥ 2 ^ k`,
`BSG` Theorem 4.1) and `3`-CNF (`Δ ≥ 6`, `BSG` Theorem 5.1), matching the universal `n + 1` ceiling. -/
theorem pillar3_bsg_random_kcnf_linear_and_superlinear :
    type_of% @bsg_random_kcnf_parametric_clause_space_lb ∧
    type_of% @bsg_random_kcnf_superlinear_density_lb ∧
    type_of% @bsg_goodLinearKCNF_linear_space_lb ∧
    type_of% @bsg_random_kcnf_ge4_linear_space_lb ∧
    type_of% @bsg_random_3cnf_linear_space_lb :=
  ⟨bsg_random_kcnf_parametric_clause_space_lb,
   bsg_random_kcnf_superlinear_density_lb,
   bsg_goodLinearKCNF_linear_space_lb,
   bsg_random_kcnf_ge4_linear_space_lb,
   bsg_random_3cnf_linear_space_lb⟩

/-- **Pillar 4 (`pillar4_bsg_wphp_space_vs_buss_pitassi`):**
Exact `m`-invariant Resolution clause-space lower bound `n + 1 ≤ clauseSpace` across
`ABSRWResProof`, `ResConfigProof`, and `ResSpaceProof` for both `fwphpCNF m n` and `wphpCNF m n`,
matching `≤ n + 2` upper bound whenever `n + 1 ≤ m`, and explicit juxtaposition against
Buss–Pitassi subexponential (`≤ 2 ^ (6 * bpRadius n)`) and polynomial (`≤ 25 * m ^ 2`) size
upper bounds. -/
theorem pillar4_bsg_wphp_space_vs_buss_pitassi :
    type_of% @bsg_wphp_arbitrary_m_clause_space_lb ∧
    type_of% @bsg_wphp_arbitrary_m_clause_space_ub ∧
    type_of% @bsg_wphp_space_vs_buss_pitassi_size_contrast :=
  ⟨bsg_wphp_arbitrary_m_clause_space_lb,
   bsg_wphp_arbitrary_m_clause_space_ub,
   bsg_wphp_space_vs_buss_pitassi_size_contrast⟩

/-- **Pillar 5 (`pillar5_published_space_width_and_wphp_bridges`):**
Live bridges connecting the BSG random-formula and matching-game space theorems directly into the
library's published `ABSRW` propositional proof space atlas, Ben-Sasson size–space trade-off atlas,
weak pigeonhole subexponential Resolution atlas, and `BSW` width-to-size / explicit expander
lower bounds. -/
theorem pillar5_published_space_width_and_wphp_bridges :
    UnifiedPropositionalSpaceABSRWAtlasPackage ∧
    BenSassonSizeSpaceAtlasPackage ∧
    type_of% @weak_pigeonhole_subexp_res_grand_atlas ∧
    (∀ {n w : Nat} {cnf : CNF n},
      (∀ π : DAGResProof cnf, w ≤ π.width) →
      ∀ π : DAGResProof cnf, 2 ^ ((w - cnfWidth cnf) ^ 2 / (8 * n)) ≤ π.size) ∧
    type_of% @expanderKCNF_families_exp_dagRes_lb :=
  ⟨unified_propositional_space_absrw_atlas,
   ben_sasson_size_space_tradeoffs_grand_atlas,
   weak_pigeonhole_subexp_res_grand_atlas,
   fun hw π => bsw_dag_width_to_size hw π,
   expanderKCNF_families_exp_dagRes_lb⟩

/-! ## Section 2: Capstone Package & Grand Atlas -/

/-- Capstone record bundling all five Ben-Sasson–Galesi (2003) pillars and published bridges. -/
structure RandomFormulaSpaceBSGAtlasPackage : Prop where
  -- Pillar 1: BSG Hall `k`-matching criterion, local satisfiability, and online matchmaker.
  matchingGameCore : type_of% @pillar1_bsg_matching_game_core
  -- Pillar 2: Expander clause-space and total-space lower bounds and Atserias–Dalmau contrast.
  expanderClauseSpace : type_of% @pillar2_bsg_expander_clause_space_lb
  -- Pillar 3: Parametric `Δ^{1 / (k - 2)}` and linear-density random `k`-CNF (`k ≥ 3`) bounds.
  randomKCNFSpace : type_of% @pillar3_bsg_random_kcnf_linear_and_superlinear
  -- Pillar 4: Arbitrary-`m` `WPHP^m_n` exact `Θ(n)` clause space vs. Buss–Pitassi size.
  wphpSpaceVsSize : type_of% @pillar4_bsg_wphp_space_vs_buss_pitassi
  -- Pillar 5: Live bridges to `ABSRW`, Ben-Sasson size–space, `WPHP`, and `BSW` atlases.
  publishedBridges : type_of% @pillar5_published_space_width_and_wphp_bridges

/-- **Grand Atlas of Random Formula Space Complexity in Resolution (`random_formula_space_bsg_grand_atlas`,
Ben-Sasson–Galesi 2003):**
every theorem across matching games, expander clause space, random `k`-CNF (`k ≥ 4`) and
linear-density `3`-CNF linear `Ω(n)` space lower bounds, arbitrary-`m` `WPHP^m_n` exact `Θ(n)`
clause space vs. Buss–Pitassi size, and published `ABSRW` / Ben-Sasson / `WPHP` / `BSW` bridges
holds unconditionally under `[propext, Classical.choice, Quot.sound]`. -/
theorem random_formula_space_bsg_grand_atlas : RandomFormulaSpaceBSGAtlasPackage where
  matchingGameCore := pillar1_bsg_matching_game_core
  expanderClauseSpace := pillar2_bsg_expander_clause_space_lb
  randomKCNFSpace := pillar3_bsg_random_kcnf_linear_and_superlinear
  wphpSpaceVsSize := pillar4_bsg_wphp_space_vs_buss_pitassi
  publishedBridges := pillar5_published_space_width_and_wphp_bridges

end PNP.RandomFormulaSpaceBSGAtlas
