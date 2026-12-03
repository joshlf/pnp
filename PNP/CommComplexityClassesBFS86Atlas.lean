/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BFS86CommClassSeparationsTheorem
import PNP.CommunicationLandscapeGPWAtlas
import PNP.GPWQueryToCommClassLiftingCore
import PNP.SherstovDiscrepancyAndCommLB
import PNP.LovettRootRankProtocolTheorem
import PNP.KKNFormulaSizeDualityAndBounds

/-!
# Babai–Frankl–Simon (1986) Communication Complexity Classes Atlas

This capstone atlas unifies the four-module formalization of László Babai, Péter Frankl, and János
Simon, *"Complexity Classes in Communication Complexity Theory"* (*27th IEEE FOCS*, 1986,
pp. 337–347, `doi:10.1109/SFCS.1986.15`), and bridges it to five published repository modules:

1. **Module 1 (`PNP.BFS86CommClassTaxonomyCore`):**
   - Complete Babai–Frankl–Simon polylogarithmic communication complexity class hierarchy over
     families `F : CommFamily` with resource bound `cost n ≤ C · (log₂ (inputBits n + 2) + 1)^k`:
     `P^{cc}`, `UP^{cc}`, `coUP^{cc}`, `NP^{cc}`, `coNP^{cc}`, `ZPP^{cc}`, `RP^{cc}`, `coRP^{cc}`,
     `BPP^{cc}`, `PP^{cc}` (weakly unbounded error `≤ 1/2 - 2^{-(c+1)}`), `UPP^{cc}` (strictly
     unbounded error `> 1/2`, bounded by `log₂ rank_±((-1)^f)` via Paturi–Simon), `Σ_k^{cc}`,
     `Π_k^{cc}`, `PH^{cc} = ⋃_k Σ_k^{cc}`, and unbounded-alternation `PSPACE^{cc}`.
   - Exact structural inclusion lattice: Aho–Ullman–Yannakakis collapse
     `P^{cc} = NP^{cc} ∩ coNP^{cc}`, `P^{cc} ⊆ ZPP^{cc} ⊆ RP^{cc} ∩ coRP^{cc} ⊆ BPP^{cc}`,
     `RP^{cc} ⊆ NP^{cc}`, `coRP^{cc} ⊆ coNP^{cc}`, `BPP^{cc} ⊆ PP^{cc} ⊆ UPP^{cc}`,
     `NP^{cc} ∪ coNP^{cc} ⊆ PP^{cc}`, and `Σ_0^{cc} = P^{cc}`, `Σ_1^{cc} = NP^{cc}`,
     `Π_1^{cc} = coNP^{cc}`, `Σ_2^{cc} ⊆ PH^{cc} ⊆ PSPACE^{cc}`.
2. **Module 2 (`PNP.BFS86ProjectionReductionsAndCompleteCore`):**
   - Zero-communication rectangular (projection) reductions `F ≤_{rect} G` with quasipolynomial
     input-length blowup `G.inputBits (idx n) ≤ 2^{polylog(n)}` and uniform downward closure of
     every BFS 1986 class.
   - Complete problems: `DISJ` is `coNP^{cc}`-complete, `INTERSECT` is `NP^{cc}`-complete, and
     `ExistsForallDisj` (`∃ i, ∀ j, ¬(x_{i,j} ∧ y_{i,j})`) is `Σ_2^{cc}`-complete.
   - Canonical benchmarks: `GT_n` has sign-rank `≤ 2`, 2-bit `UPP^{cc}`, `O(log n · log log n)`
     `BPP^{cc} ⊆ PP^{cc}`, yet `D^{cc}(GT_n) ≥ n` (`GT ∉ P^{cc}`); `IP_n` has sign-rank
     `≥ 2^{n/2}` (`IP ∉ UPP^{cc}`, `IP ∉ PP^{cc}`) via Forster's theorem yet lies in `PSPACE^{cc}`
     via a `2 ⌈log₂ n⌉ + 2`-bit binary-tree alternating parity game.
3. **Module 3 (`PNP.BFS86CommClassSeparationsTheorem`):**
   - Unconditional separation lattice: `P^{cc} ⊊ RP^{cc} ⊆ NP^{cc}`, `P^{cc} ⊊ coRP^{cc} ⊆ coNP^{cc}`,
     `NP^{cc} ≠ coNP^{cc}`, `BPP^{cc} ⊄ NP^{cc} ∪ coNP^{cc}` (`EQ ⊕ NEQ`), `NP^{cc} ⊄ BPP^{cc}`
     and `coNP^{cc} ⊄ BPP^{cc}` (`INTERSECT`, `DISJ`), establishing that `BPP^{cc}` is incomparable
     with `NP^{cc}` and `coNP^{cc}`; `BPP^{cc} ⊊ PP^{cc}`, `NP^{cc} ⊊ PP^{cc}`, `coNP^{cc} ⊊ PP^{cc}`;
     direct Lindsey-discrepancy lower bound `IP_n ∉ PP^{cc}`; and `PSPACE^{cc} ⊄ UPP^{cc}` (`IP`).
4. **Published Cross-Module Bridges (5 Live Modules):**
   - `PNP.GPWQueryToCommClassLiftingCore`: Razborov–Klauck disjointness `BPP` lower bound
     (`disj_bpp_lb`) and 2-party Lindsey discrepancy bound (`ip_rect_corr_sq_le`).
   - `PNP.CommunicationLandscapeGPWAtlas`: GPW (2018) extended landscape package (`UP^{cc}`,
     `MA^{cc}`, `AM^{cc}`, partial lifting).
   - `PNP.SherstovDiscrepancyAndCommLB`: Paturi–Simon sign-rank characterization
     (`paturi_simon_signRank_le_two_pow_pp`) and generalized Forster sign-rank lower bound
     (`generalized_forster_signRank_lb`).
   - `PNP.LovettRootRankProtocolTheorem`: Two-sided log-rank sandwich (`log_rank_sandwich`) and
     exact rank/communication bounds for `GT`, `EQ`, `DISJ`, and `IP`.
   - `PNP.KKNFormulaSizeDualityAndBounds`: Fractional-vs-combinatorial cover duality for `EQ`,
     `DISJ`, and the tight `Ω(n)` integrality gap of `NEQ`.

## Honest Scope Notes & Open BFS 1986 Frontiers

- **Class Definitions:** Every class in this package uses exact polylogarithmic communication
  budgets `∃ C k, ∀ n, cost n ≤ C * (Nat.log 2 (F.inputBits n + 2) + 1) ^ k` over finite domains
  with `|X n|, |Y n| ≤ 2 ^ F.inputBits n`. `PP^{cc}` uses private-coin protocols with bias at least
  `2^{-(c+1)}`; `UPP^{cc}` uses private-coin protocols with strictly positive bias (`> 1/2`);
  `PH^{cc} = ⋃_k Σ_k^{cc}` uses bounded-alternation games; `PSPACE^{cc}` uses unbounded-alternation
  games of polylogarithmic total path bit-cost.
- **Famous Open Problems (Explicitly Not Claimed):**
  - Strictness or collapse of `PH^{cc}` (including `NP^{cc}` vs. `Σ_2^{cc}` and `Σ_2^{cc}` vs.
    `Π_2^{cc}`);
  - Whether `PH^{cc} ⊄ UPP^{cc}` or `PH^{cc} ⊆ UPP^{cc}`;
  - Whether `PH^{cc} ⊊ PSPACE^{cc}` (in particular, whether `IP_n ∈ PH^{cc}`).

## References

- Alfred V. Aho, Jeffrey D. Ullman, and Mihalis Yannakakis (1983), *On notions of information
  transfer in VLSI circuits*, *15th ACM STOC*, pp. 133–139, `doi:10.1145/800061.808742`.
- László Babai, Péter Frankl, and János Simon (1986), *Complexity classes in communication
  complexity theory*, *27th IEEE FOCS*, pp. 337–347, `doi:10.1109/SFCS.1986.15`.
- Ramamohan Paturi and János Simon (1986), *Probabilistic communication complexity*, *J. Comput.
  Syst. Sci.* 33(1):106–123, `doi:10.1016/0022-0000(86)90046-2`.
- Alexander A. Razborov (1992), *On the distributional complexity of disjointness*, *Theor. Comput.
  Sci.* 106(2):385–390, `doi:10.1016/0304-3975(92)90260-M`.
- Jürgen Forster (2002), *A linear lower bound on the unbounded error probabilistic communication
  complexity*, *J. Comput. Syst. Sci.* 65(4):612–625, `doi:10.1016/S0022-0000(02)00019-3`.
- Mika Göös, Toniann Pitassi, and Thomas Watson (2018), *The Landscape of Communication Complexity
  Classes*, *Computational Complexity* 27(2):245–304, `doi:10.1007/s00037-018-0166-6`.
-/

namespace PNP.CommComplexityClassesBFS86Atlas

open PNP.DeterministicQueryLiftingCore (DetCommProtocol HasCCCost MonoRectPartition
  HasRectPartition)
open PNP.CommunicationComplexityClassesCore
open PNP.BFS86CommClassTaxonomyCore
open PNP.BFS86ProjectionReductionsAndCompleteCore
open PNP.BFS86CommClassSeparationsTheorem
open PNP.GPWQueryToCommClassLiftingCore (ipFn disjFn rectCorr ip_rect_corr_sq_le disj_bpp_lb)
open PNP.GPWCommunicationSeparations (ipFamily neqFamily_in_rpcc eqFamily_in_corpcc
  neqFamily_in_npcc neqFamily_not_in_conpcc eqFamily_in_conpcc eqFamily_not_in_npcc)
open PNP.CommunicationLandscapeGPWAtlas (CommunicationLandscapeGPW18Package
  communication_landscape_gpw18_grand_atlas)
open PNP.SherstovApproxDegreeDualCore (sgn)
open PNP.SherstovDiscrepancyAndCommLB (PrivRandProtocol PrivComputesPP HasSignRankLe
  paturi_simon_signRank_le_two_pow_pp)
open PNP.LovettDiscrepancyAndRankCore (matRank)
open PNP.LovettRootRankProtocolTheorem (HasMonoCover lovettCCConst lovettPartConst
  log_rank_sandwich gtMatrix gtMatrix_comm_bounds)
open PNP.FractionalRectangleCoverCore (fracCover coverNum)
open PNP.KKNFormulaSizeDualityAndBounds (eqOneCoverRel disjOneCoverRel neqOneCoverRel
  kkn_eq_fracCover_exact kkn_disj_fracCover_exact kkn_neq_tight_integrality_gap)

/-- **Grand Package for Babai–Frankl–Simon (1986) Communication Complexity Classes
(`CommComplexityClassesBFS86Package`):**
Bundles the full class taxonomy, inclusion lattice, rectangular-reduction closure, `coNP^{cc}` /
`NP^{cc}` / `Σ_2^{cc}` completeness theorems, unconditional class separations, and bridges to five
published communication complexity modules. -/
structure CommComplexityClassesBFS86Package : Prop where
  -- Pillar 1: Full BFS 1986 structural inclusion lattice and exact Aho–Ullman–Yannakakis collapse
  -- `P^{cc} = NP^{cc} ∩ coNP^{cc}`.
  taxonomy_lattice : ∀ F : CommFamily,
    (InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (InPcc F → InZPPcc F) ∧
    (InZPPcc F → InRPcc F ∧ InCoRPcc F) ∧
    (InRPcc F → InBPPcc F) ∧
    (InCoRPcc F → InBPPcc F) ∧
    (InRPcc F → InNPcc F) ∧
    (InCoRPcc F → InCoNPcc F) ∧
    (InBPPcc F → InPPcc F) ∧
    (InPPcc F → InUPPcc F) ∧
    (InNPcc F → InPPcc F) ∧
    (InCoNPcc F → InPPcc F) ∧
    (InSigmaKcc 0 F ↔ InPcc F) ∧
    (InSigmaKcc 1 F ↔ InNPcc F) ∧
    (InPiKcc 1 F ↔ InCoNPcc F) ∧
    (InSigmaKcc 2 F ↔ InSigma2cc F) ∧
    (InPiKcc 2 F ↔ InPi2cc F) ∧
    (∀ k, InSigmaKcc k F → InSigmaKcc (k + 1) F) ∧
    (∀ k, InPiKcc k F → InSigmaKcc (k + 1) F) ∧
    (InNPcc F → InSigma2cc F) ∧
    (InSigma2cc F → InPHcc F) ∧
    (InBPPcc F → InPHcc F) ∧
    (InPHcc F → InPSPACEcc F)
  -- Pillar 2: Uniform downward closure of every BFS 1986 class under `≤_{rect}`.
  rect_closure : ∀ {F G : CommFamily}, RectReduces F G →
    (InPcc G → InPcc F) ∧
    (InNPcc G → InNPcc F) ∧
    (InCoNPcc G → InCoNPcc F) ∧
    (InZPPcc G → InZPPcc F) ∧
    (InRPcc G → InRPcc F) ∧
    (InCoRPcc G → InCoRPcc F) ∧
    (InBPPcc G → InBPPcc F) ∧
    (InPPcc G → InPPcc F) ∧
    (InUPPcc G → InUPPcc F) ∧
    (∀ k, InSigmaKcc k G → InSigmaKcc k F) ∧
    (∀ k, InPiKcc k G → InPiKcc k F) ∧
    (InPHcc G → InPHcc F) ∧
    (InPSPACEcc G → InPSPACEcc F)
  -- Pillar 2: Completeness of `DISJ` (`coNP^{cc}`), `INTERSECT` (`NP^{cc}`), and
  -- `ExistsForallDisj` (`Σ_2^{cc}`) under rectangular reductions.
  complete_problems :
    (InCoNPcc stdDisjFamily ∧ ∀ F, InCoNPcc F → RectReduces F stdDisjFamily) ∧
    (InNPcc stdIntersectFamily ∧ ∀ F, InNPcc F → RectReduces F stdIntersectFamily) ∧
    (InSigmaKcc 2 existsForallDisjFamily ∧
      ∀ F, InSigmaKcc 2 F → RectReduces F existsForallDisjFamily)
  -- Pillar 2: `GT_n` exact sign-rank `≤ 2`, `BPP^{cc}`, `PP^{cc}`, `UPP^{cc}`, and `∉ P^{cc}`.
  gt_profile :
    (∀ n, HasSignRankLe (fun x y => sgn (gtMatrix n x y)) 2) ∧
    InBPPcc gtFamily ∧ InPPcc gtFamily ∧ InUPPcc gtFamily ∧ ¬ InPcc gtFamily
  -- Pillar 2: `IP_n` Forster sign-rank lower bound (`2^n ≤ r^2`), Lindsey-discrepancy `PP`
  -- lower bound (`n ≤ 4 c`), `∉ UPP^{cc}`, `∉ PP^{cc}`, and `∈ PSPACE^{cc}`.
  ip_profile :
    (∀ n r, HasSignRankLe (fun x y => sgn (ipFn n x y)) r → 2 ^ n ≤ r ^ 2) ∧
    (∀ {n c}, HasPPCost (ipFn n) c → n ≤ 4 * c) ∧
    InPSPACEcc ipFamily ∧ ¬ InUPPcc ipFamily ∧ ¬ InPPcc ipFamily
  -- Pillar 3: Complete unconditional BFS 1986 separation landscape (`P ⊊ RP, coRP`, `NP ≠ coNP`,
  -- `BPP ⊥ NP, coNP`, `BPP, NP, coNP ⊊ PP`, `PSPACE ⊄ UPP`).
  unconditional_separations :
    (∃ F, InRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InBPPcc F ∧ ¬ InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InPPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InPPcc F ∧ ¬ InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InPSPACEcc F ∧ ¬ InUPPcc F ∧ ¬ InPPcc F)
  -- Bridge 1 (`PNP.GPWQueryToCommClassLiftingCore`): Razborov–Klauck `DISJ` `BPP` lower bound
  -- and 2-party Lindsey's lemma for `IP_n`.
  gpw_lb_bridge :
    (∀ {r c : Nat}, 1 ≤ r → HasBPPCost (disjFn (192 * r - 1)) c → r ≤ 120 * c + 6) ∧
    (∀ (n : Nat) (R : BoolRect (Fin n → Bool) (Fin n → Bool)),
      (rectCorr (ipFn n) R).natAbs ^ 2 ≤ 2 ^ (3 * n))
  -- Bridge 2 (`PNP.CommunicationLandscapeGPWAtlas`): Full GPW (2018) extended communication
  -- landscape package (`UP^{cc}`, `MA^{cc}`, `AM^{cc}`, partial lifting).
  gpw_landscape_bridge : CommunicationLandscapeGPW18Package
  -- Bridge 3 (`PNP.SherstovDiscrepancyAndCommLB`): Paturi–Simon private-coin `UPP` to sign-rank
  -- bridge `rank_±((-1)^F) ≤ 2^{cost}`.
  sherstov_signRank_bridge :
    ∀ {X Y : Type} (F : X → Y → Bool) (P : PrivRandProtocol X Y Bool),
      PrivComputesPP P F → HasSignRankLe (fun x y => sgn (F x y)) (2 ^ P.cost)
  -- Bridge 4 (`PNP.LovettRootRankProtocolTheorem`): Two-sided log-rank sandwich and exact
  -- `D^{cc}(GT_n) ≥ n` lower bound.
  lovett_rank_bridge :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] (M : X → Y → Bool),
      (∀ c : Nat, HasCCCost M c → Nat.clog 2 (matRank M) ≤ c ∧ Nat.log 2 (matRank M) ≤ c) ∧
      HasCCCost M
        (lovettCCConst * (Nat.sqrt (matRank M) + 1) * (Nat.clog 2 (matRank M + 2) + 1)) ∧
      HasMonoCover M (2 ^ (lovettPartConst * (Nat.sqrt (matRank M) + 1)))) ∧
    (∀ n, 2 ≤ n → ∀ π : DetCommProtocol (Fin (2 ^ n)) (Fin (2 ^ n)) Bool,
      π.ComputesFn (gtMatrix n) → n ≤ π.ccCost)
  -- Bridge 5 (`PNP.KKNFormulaSizeDualityAndBounds`): Exact fractional/combinatorial cover duality
  -- for `EQ_n` and `DISJ_n` plus the tight `Ω(n)` integrality gap for `NEQ_n`.
  kkn_cover_bridge :
    (∀ n, fracCover (eqOneCoverRel n) = (2 : ℝ) ^ n ∧ coverNum (eqOneCoverRel n) = 2 ^ n) ∧
    (∀ n, fracCover (disjOneCoverRel n) = (2 : ℝ) ^ n ∧ coverNum (disjOneCoverRel n) = 2 ^ n) ∧
    (∀ {n : Nat}, 1 ≤ n →
      (n : ℝ) / 4 < (coverNum (neqOneCoverRel n) : ℝ) / fracCover (neqOneCoverRel n) ∧
      Real.logb 2 (fracCover (neqOneCoverRel n)) < 2)

/-- **Grand Atlas Theorem for Babai–Frankl–Simon (1986) Communication Complexity Classes
(`comm_complexity_classes_bfs86_atlas`):**
Instantiates `CommComplexityClassesBFS86Package` from kernel-checked theorems across the four-module
BFS 1986 chain and five published repository modules. -/
theorem comm_complexity_classes_bfs86_atlas : CommComplexityClassesBFS86Package where
  taxonomy_lattice := bfs86_taxonomy_lattice
  rect_closure := fun hR => bfs86_rectReduces_closure hR
  complete_problems :=
    ⟨bfs86_disj_conp_complete, bfs86_intersect_np_complete, bfs86_existsForallDisj_sigma2_complete⟩
  gt_profile :=
    ⟨gtMatrix_signRank_le_two, gtFamily_in_bppcc, gtFamily_in_ppcc, gtFamily_in_uppcc,
     gtFamily_not_in_pcc⟩
  ip_profile :=
    ⟨ip_signRank_lb, fun h => ip_pp_discrepancy_lb h, ipFamily_in_pspacecc, ipFamily_not_in_uppcc,
     ipFamily_not_in_ppcc⟩
  unconditional_separations :=
    ⟨⟨_, neqFamily_in_rpcc, neqFamily_not_in_pcc⟩,
     ⟨_, eqFamily_in_corpcc, eqFamily_not_in_pcc⟩,
     ⟨_, neqFamily_in_npcc, neqFamily_not_in_conpcc⟩,
     ⟨_, eqFamily_in_conpcc, eqFamily_not_in_npcc⟩,
     ⟨_, eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc, eqOrNeqFamily_not_in_conpcc⟩,
     ⟨_, bfs86_intersect_np_complete.1, stdIntersectFamily_not_in_bppcc⟩,
     ⟨_, stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩,
     ⟨_, conpcc_subset_ppcc stdDisjFamily_in_conpcc, stdDisjFamily_not_in_bppcc⟩,
     ⟨_, bppcc_subset_ppcc eqOrNeqFamily_in_bppcc, eqOrNeqFamily_not_in_npcc,
       eqOrNeqFamily_not_in_conpcc⟩,
     ⟨_, ipFamily_in_pspacecc, ipFamily_not_in_uppcc, ipFamily_not_in_ppcc⟩⟩
  gpw_lb_bridge := ⟨fun hr h => disj_bpp_lb hr h, ip_rect_corr_sq_le⟩
  gpw_landscape_bridge := communication_landscape_gpw18_grand_atlas
  sherstov_signRank_bridge := fun F P hP => paturi_simon_signRank_le_two_pow_pp F P hP
  lovett_rank_bridge :=
    ⟨fun M =>
       let h := log_rank_sandwich M
       ⟨h.1, h.2.2.1, h.2.2.2.2⟩,
     fun n hn => (gtMatrix_comm_bounds n).2.1 hn⟩
  kkn_cover_bridge :=
    ⟨fun n => let h := kkn_eq_fracCover_exact n; ⟨h.1, h.2.1⟩,
     fun n => let h := kkn_disj_fracCover_exact n; ⟨h.1, h.2.1⟩,
     fun hn => let h := kkn_neq_tight_integrality_gap hn; ⟨h.1, h.2.2.2⟩⟩

/-- **Headline Theorem (`comm_complexity_classes_bfs86_headline`):**
Single-statement summary of the core Babai–Frankl–Simon (1986) theorem package:
1. Exact collapse `P^{cc} = NP^{cc} ∩ coNP^{cc}` (Aho–Ullman–Yannakakis);
2. `DISJ` is `coNP^{cc}`-complete, `INTERSECT` is `NP^{cc}`-complete, and `ExistsForallDisj` is
   `Σ_2^{cc}`-complete under rectangular reductions `≤_{rect}`;
3. Unconditional separations `P^{cc} ⊊ RP^{cc}`, `P^{cc} ⊊ coRP^{cc}`, `NP^{cc} ≠ coNP^{cc}`;
4. Unconditional incomparability of `BPP^{cc}` with `NP^{cc}` and `coNP^{cc}`;
5. `BPP^{cc} ⊊ PP^{cc} ⊆ UPP^{cc}` and `PSPACE^{cc} ⊄ UPP^{cc}` (`IP ∈ PSPACE^{cc} \ UPP^{cc}`). -/
theorem comm_complexity_classes_bfs86_headline :
    (∀ F, InPcc F ↔ InNPcc F ∧ InCoNPcc F) ∧
    (InCoNPcc stdDisjFamily ∧ ∀ F, InCoNPcc F → RectReduces F stdDisjFamily) ∧
    (InNPcc stdIntersectFamily ∧ ∀ F, InNPcc F → RectReduces F stdIntersectFamily) ∧
    (InSigmaKcc 2 existsForallDisjFamily ∧
      ∀ F, InSigmaKcc 2 F → RectReduces F existsForallDisjFamily) ∧
    (∃ F, InRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InCoRPcc F ∧ ¬ InPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InNPcc F) ∧
    (∃ F, InBPPcc F ∧ ¬ InNPcc F ∧ ¬ InCoNPcc F) ∧
    (∃ F, InNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InCoNPcc F ∧ ¬ InBPPcc F) ∧
    (∃ F, InPPcc F ∧ ¬ InBPPcc F) ∧
    (InPSPACEcc ipFamily ∧ ¬ InUPPcc ipFamily ∧ ¬ InPPcc ipFamily) :=
  let pkg := comm_complexity_classes_bfs86_atlas
  ⟨fun F => (pkg.taxonomy_lattice F).1,
   pkg.complete_problems.1,
   pkg.complete_problems.2.1,
   pkg.complete_problems.2.2,
   pkg.unconditional_separations.1,
   pkg.unconditional_separations.2.1,
   pkg.unconditional_separations.2.2.1,
   pkg.unconditional_separations.2.2.2.1,
   pkg.unconditional_separations.2.2.2.2.1,
   pkg.unconditional_separations.2.2.2.2.2.1,
   pkg.unconditional_separations.2.2.2.2.2.2.1,
   pkg.unconditional_separations.2.2.2.2.2.2.2.1,
   pkg.ip_profile.2.2⟩

end PNP.CommComplexityClassesBFS86Atlas
