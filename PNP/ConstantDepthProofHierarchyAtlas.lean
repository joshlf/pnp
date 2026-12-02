/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.KrajicekDepthDVsDPlusOneSeparation
import PNP.AC0FregeDepthHierarchyAtlas
import PNP.BoundedArithHierarchyConservativity

/-!
# Constant-Depth Propositional Proof Hierarchy Atlas (Krajíček 1994 Synthesis)

This atlas synthesizes the mechanized constant-depth sequent calculus `LK_d`, strict depth
hierarchy, surrounding propositional proof-complexity ladder, and bounded-arithmetic bridges
motivated by Jan Krajíček, *"Lower Bounds to the Size of Constant-Depth Propositional Proofs"*,
The Journal of Symbolic Logic **59**(1):73–86 (1994), `doi:10.2307/2275250`.

## Four-Pillar Architecture

1. **Pillar 1 — `LK_d` Calculus, Restriction Closure, Sipser Expressivity, & Mutual Simulations
   (`krajicek_lk_foundations_pillar`):**
   - Soundness of `LK_d` (`lkRefutation_sound`) and linear-size closure under partial truth
     assignments (`lkRefutation_restrict`).
   - Exact base equivalence `LK_0 ≡_p DAGRes` (`lk0_p_equiv_dagRes`) and exact same-depth mutual
     equivalence `LK_d ≡_p AC⁰_d`-Frege for every `d ≥ 1` (`lk_p_equiv_ac0PKFrege`).
   - Uniform `Res(k) ≤_p LK_d` (`d ≥ 1`), alternating Sipser formulas `lkSipser d w topOr`,
     direct depth-`0` vs depth-`1` expressivity separation (`lkSipser_one_not_depth_zero`), and
     2-step `LK_d` Sipser excluded-middle derivations (`lkSipserTautology_derivable`).

2. **Pillar 2 — Unconditional Strict `LK_d` Depth Hierarchy & Exact `+1` Transitions
   (`krajicek_lk_depth_hierarchy_pillar`):**
   - Exact base-level separation `LK_0 ⊊_p LK_1` on 3-CNFs (`lk0_strictly_below_lk1` &
     `lk0_level0CNF_superpoly_lb`).
   - Arbitrary-depth strict separation `LK_d ⊊_p LK_{sepTargetDepth d}` for every `d : Nat`
     (`lk_strict_depth_separation` & `lk_depthSepCNF_superpoly_lb` for `d ≥ 1`), the infinite
     strictly increasing chain `lk_strictly_increasing_hierarchy`, and
     `no_fixed_depth_simulates_lk`.
   - Infinitely many exact consecutive `+1` CNF separations `LK_r ⊊_p LK_{r+1}` and
     `AC⁰_r-Frege ⊊_p AC⁰_{r+1}-Frege` (`lk_infinitely_many_exact_d_vs_d_plus_one`,
     `ac0Frege_infinitely_many_exact_d_vs_d_plus_one`).
   - Matching lower and upper bounds on PHP (`lk_php_exponential_lower_bound` vs
     `phpCNF_lk_subexp_ub`) and weak PHP (`lk0_wphp2n_subexp_lower_bound` vs
     `wphpSq_lk1_quasipoly_ub` and `wphp2n_lk4_quasipoly_ub`).

3. **Pillar 3 — Surrounding Constant-Depth Proof-Complexity Ladder & Prover–Liar Calibration
   (`krajicek_proof_complexity_ladder_pillar`):**
   - Positions `LK_d` inside the full propositional hierarchy:
     `DAGRes ≡_p LK_0 ⊊_p Res(2) ⊊_p ... ⊊_p Res(k) ⊊_p LK_d ≡_p AC⁰_d-Frege ⊊_p AC⁰[2]_d-Frege`
     and `LK_d ⊊_p PK` (unrestricted Frege), paired with the Buss–Pudlák Prover–Liar depth
     calibration from `PNP.AC0FregeDepthHierarchyAtlas`.

4. **Pillar 4 — Bounded-Arithmetic Connections & Exact-Level Witnessing Hierarchy
   (`krajicek_bounded_arithmetic_pillar`):**
   - Unconditional Paris–Wilkie translation `V⁰ → poly AC⁰-Frege`, `V⁰ ⊬ PHP`, and `V⁰ ⊊ V⁰[2]`.
   - Unconditional exact level-by-level relativized separation
     `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for EVERY `i ≥ 1`
     (`relativized_buss_exact_level_hierarchy`), together with the Buss inclusion chain
     `S^i_2 ⊆ T^i_2 ⊆ S^{i+1}_2` and union `S_2 = ⋃_i T^i_2`.
   - Explicit typed `ParisWilkieQuasipolyLKBridge` transfer
     (`exp_lk_lb_implies_unprovable_under_pw_bridge`) turning any quasipolynomial constant-depth
     `LK_d` translation of PHP into arithmetic unprovability.

## Transparent Scope Notes

- **Unconditional vs. open `F_d` vs `F_{d+1}` on CNFs:** All depth-hierarchy theorems in Pillars
  1–3 are unconditional (`LK_0 ⊊_p LK_1` on 3-CNFs; `LK_d ⊊_p LK_{sepTargetDepth d}` for all `d`;
  infinitely many exact consecutive `+1` CNF separations `LK_r ⊊_p LK_{r+1}`; and exact
  `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for every `i ≥ 1`). Proving
  `StrictPSimulates (lkSystem (d + 1)) (lkSystem d)` on CNF tautologies for **every** individual
  `d ≥ 1` remains a well-known open problem in proof complexity and is not claimed.
- **Unconditional vs. interface-conditional arithmetic transfer:** `V⁰ ⊬ PHP`, `V⁰ ⊊ V⁰[2]`, the
  Buss inclusion/union hierarchy, and `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` are unconditional;
  the general quasipolynomial translation transfer `exp_lk_lb_implies_unprovable_under_pw_bridge`
  takes an explicit `ParisWilkieQuasipolyLKBridge` witness.
-/

set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.ConstantDepthProofHierarchyAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.DAGResolutionWidthSize
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.AC02FregeWRPBarrier hiding Word
open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BussFregePHP
open PNP.BoundedDepthSequentLKCore
open PNP.SipserDepthTautologies
open PNP.SipserDepthPHPUpperBound
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingCore
open PNP.ResKSwitchingAndSeparations
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.WeakPigeonholeComposition
open PNP.WeakPigeonholeResArbitraryM
open PNP.ParisWilkieWoodsHalvingCompiler
open PNP.TC0Frege
open PNP.BussPudlakLiarGame
open PNP.AC0FregePHPLowerBound
open PNP.AC0FregeDepthHierarchyLB
open PNP.AC0FregeDepthHierarchyAtlas
open PNP.AC0FregeTseitinSeparations
open PNP.ModularFregeCore
open PNP.RazRazborovWPHPDAGResLB
open PNP.KrajicekSipserAndDepthHierarchyCore
open PNP.KrajicekDepthDVsDPlusOneSeparation

/-! ## Section 1: Pillar 1 — `LK_d` Foundations, Restrictions, Sipser Formulas, & Equivalences -/

/-- **Pillar 1 (`krajicek_lk_foundations_pillar`):**
unites soundness of `LK_d`, restriction closure (`≤ 7×` symbol size), exact base equivalence
`LK_0 ≡_p DAGRes`, exact same-depth equivalence `LK_d ≡_p AC⁰_d`-Frege (`d ≥ 1`), uniform
`Res(k) ≤_p LK_d` (`d ≥ 1`), and alternating Sipser formula expressivity and `LK_d` derivability. -/
theorem krajicek_lk_foundations_pillar :
    (∀ {n d : Nat} {cnf : CNF n}, LKRefutation cnf d → cnf.Unsatisfiable) ∧
    (∀ {n d : Nat} {cnf : CNF n} (ρ : LKRestriction n) (π : LKRefutation cnf d),
      ∃ π' : LKRefutation (restrictCNF ρ cnf) d, π'.symbolSize ≤ 7 * π.symbolSize) ∧
    (PSimulates (lkSystem 0) dagResSystem ∧ PSimulates dagResSystem (lkSystem 0)) ∧
    (∀ d : Nat, 1 ≤ d →
      PSimulates (lkSystem d) (ac0PKFregeSystem d) ∧
      PSimulates (ac0PKFregeSystem d) (lkSystem d)) ∧
    (∀ k d : Nat, 1 ≤ d → PSimulates (lkSystem d) (resKSystem k)) ∧
    (∀ w : Nat, 2 ≤ w → ∀ φ : LKFormula (w ^ 1), φ.depth = 0 →
      ∃ a : Assignment (w ^ 1), φ.eval a ≠ (lkSipser 1 w true).eval a) ∧
    (∀ d w : Nat, 1 ≤ w →
      ∃ π : LKDerivation ([] : CNF (w ^ d)) d (lkSipserTautology d w),
        π.steps.length = 2 ∧ π.symbolSize ≤ 4 * (w + 1) ^ d + 4) :=
  ⟨fun π => lkRefutation_sound π,
   fun ρ π => let r := lkRefutation_restrict ρ π; ⟨r.1, r.2⟩,
   lk0_p_equiv_dagRes,
   fun d hd => lk_p_equiv_ac0PKFrege d hd,
   fun k d hd => lk_p_simulates_resK k d hd,
   fun w hw φ hd => lkSipser_one_not_depth_zero w hw φ hd,
   fun d w hw => lkSipserTautology_derivable d w hw⟩

/-! ## Section 2: Pillar 2 — Strict `LK_d` Depth Hierarchy, `+1` Transitions, & PHP/WPHP Bounds -/

/-- **Pillar 2 (`krajicek_lk_depth_hierarchy_pillar`):**
unites exact `LK_0 ⊊_p LK_1` on 3-CNFs, arbitrary-depth `LK_d ⊊_p LK_{sepTargetDepth d}` for all
`d`, the infinite strictly increasing chain, `no_fixed_depth_simulates_lk`, infinitely many exact
consecutive `+1` CNF separations (`LK_r ⊊_p LK_{r+1}` and `AC⁰_r-Frege ⊊_p AC⁰_{r+1}-Frege`),
and explicit matching lower and upper bounds on PHP and weak PHP. -/
theorem krajicek_lk_depth_hierarchy_pillar :
    StrictPSimulates (lkSystem 1) (lkSystem 0) ∧
    (∀ d : Nat, StrictPSimulates (lkSystem (sepTargetDepth d)) (lkSystem d) ∧
      d < sepTargetDepth d) ∧
    (∀ {i j : Nat}, i < j →
      depthChain i < depthChain j ∧
      StrictPSimulates (lkSystem (depthChain j)) (lkSystem (depthChain i))) ∧
    ¬ (∃ d₀ : Nat, ∀ d : Nat, PSimulates (lkSystem d₀) (lkSystem d)) ∧
    (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (lkSystem (r + 1)) (lkSystem r)) ∧
    (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (ac0PKFregeSystem (r + 1)) (ac0PKFregeSystem r)) ∧
    (∀ d k C : Nat, ∃ n : Nat, 2 ≤ n ∧ ∀ π : LKRefutation (phpCNF n) d,
      C * (n + 2) ^ k < π.symbolSize) ∧
    (∀ K B n : Nat, 1 ≤ K → 2 ≤ B → n + 1 ≤ B ^ K →
      ∃ π : LKRefutation (phpCNF n) (2 * K + 1),
        π.symbolSize ≤
          (24 * (cnfSize (phpCNF n) + (n + 1) * n + 2) ^ 2 + 1) *
          (4 * B ^ K) ^ (3 * K * B + 16)) ∧
    (∃ N₀ : Nat, ∀ n : Nat, N₀ ≤ n → ∀ m : Nat, m ≤ 2 * n →
      ∀ π : LKRefutation (wphpCNF m n) 0,
        2 ^ natRoot 2 n < 110 * (n + 1) ^ 4 * π.symbolSize) ∧
    (∀ n : Nat, 2 ≤ n →
      (∃ π : LKRefutation (wphpSurplusCNF (n * n) n) 1,
        π.symbolSize ≤
          (24 * (cnfSize (wphpSurplusCNF (n * n) n) + n * n * n + 2) ^ 2 + 1) *
          2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
      (∃ π : LKRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤
          (24 * (cnfSize (wphpSurplusCNF (2 * n) n) + 2 * n * n + 2) ^ 2 + 1) *
          2 ^ (124 * (ceilLog2 n + 2) ^ 2))) :=
  ⟨lk0_strictly_below_lk1,
   lk_strict_depth_separation,
   fun hij => ⟨depthChain_strictMono hij, lk_strictly_increasing_hierarchy hij⟩,
   no_fixed_depth_simulates_lk.2,
   lk_infinitely_many_exact_d_vs_d_plus_one,
   ac0Frege_infinitely_many_exact_d_vs_d_plus_one,
   lk_php_superpoly_lower_bound,
   phpCNF_lk_subexp_ub,
   lk0_wphp2n_subexp_lower_bound,
   fun n hn => ⟨wphpSq_lk1_quasipoly_ub n hn, wphp2n_lk4_quasipoly_ub n hn⟩⟩

/-! ## Section 3: Pillar 3 — Constant-Depth Ladder (`Res(k) ⊊_p LK_d ⊊_p AC⁰[2]_d ⊊_p PK`) -/

/-- **Pillar 3 (`krajicek_proof_complexity_ladder_pillar`):**
positions `LK_d` cleanly within the surrounding propositional proof-complexity ladder:
`DAGRes ≡_p LK_0 ⊊_p Res(k) ⊊_p LK_d` (`k ≥ 1, d ≥ 1`), `LK_d ⊊_p AC⁰[2]_d`-Frege (`d ≥ 1`),
and `LK_d ⊊_p PK` (unrestricted Frege, for all `d : Nat`), paired with the Buss–Pudlák
Prover–Liar depth calibration on `depthSepCNF d N`. -/
theorem krajicek_proof_complexity_ladder_pillar :
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d → StrictPSimulates (lkSystem d) (resKSystem k)) ∧
    (∀ d : Nat, 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (lkSystem d)) ∧
    (∀ d : Nat, StrictPSimulates pkFregeSystem (lkSystem d)) ∧
    ((∀ d N : Nat,
        ProverWinsDepthBounded (sepTargetDepth d + 2) (2 ^ 69 * (N + 2))
          (10 * ceilLog2 (N + 2) + 670) (cnfInitState (depthSepCNF d N))) ∧
      (∀ (d d₀ C_r C_s k_s : Nat), 1 ≤ d → d₀ ≤ d →
        ∃ N : Nat,
          ¬ ProverWinsDepthBounded d₀ (C_s * (N + 2) ^ k_s)
            (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N)) ∧
          LiarSurvivesDepthBounded d₀ (C_s * (N + 2) ^ k_s)
            (C_r * ceilLog2 (N + 2) + C_r) (cnfInitState (depthSepCNF d N)))) := by
  have hAtlas := ac0Frege_depth_hierarchy_grand_atlas
  refine ⟨?_, ?_, ?_, hAtlas.2.2.2.2.2.2.2.2.2.1⟩
  · intro k d hk hd
    have hRes := hAtlas.2.2.2.2.1 k d hk hd
    have hEq := lk_p_equiv_ac0PKFrege d hd
    refine ⟨PSimulates.trans hEq.1 hRes.1, fun hrev => ?_⟩
    exact hRes.2 (PSimulates.trans hrev hEq.1)
  · intro d hd
    have hMod := hAtlas.2.2.2.2.2.2.1 d hd
    have hEq := lk_p_equiv_ac0PKFrege d hd
    refine ⟨PSimulates.trans hMod.1 hEq.2, fun hrev => ?_⟩
    exact hMod.2 (PSimulates.trans hEq.2 hrev)
  · intro d
    cases d with
    | zero =>
        have h1 := hAtlas.2.2.2.2.2.2.2.1 1
        have hEq1 := lk_p_equiv_ac0PKFrege 1 (Nat.le_refl 1)
        refine ⟨PSimulates.trans (PSimulates.trans h1.1 hEq1.2)
          (lkSystem_p_simulates_of_le (Nat.zero_le 1)), fun hrev => ?_⟩
        exact lk0_strictly_below_lk1.2
          (PSimulates.trans hrev (PSimulates.trans h1.1 hEq1.2))
    | succ d₀ =>
        have hd1 : 1 ≤ d₀ + 1 := Nat.succ_le_succ (Nat.zero_le d₀)
        have hPK := hAtlas.2.2.2.2.2.2.2.1 (d₀ + 1)
        have hEq := lk_p_equiv_ac0PKFrege (d₀ + 1) hd1
        refine ⟨PSimulates.trans hPK.1 hEq.2, fun hrev => ?_⟩
        exact hPK.2 (PSimulates.trans hEq.2 hrev)

/-! ## Section 4: Pillar 4 — Bounded-Arithmetic Bridges & Grand Unified Atlas -/

/-- **Pillar 4 (`krajicek_bounded_arithmetic_pillar`):**
unites:
1. Unconditional `V⁰ → poly AC⁰-Frege` translation, `IsEmpty (V0Proof [] [phpSigmaB0Form])`, and
   `V⁰ ⊊ V⁰[2]` (from `ac0Frege_depth_hierarchy_grand_atlas`);
2. Unconditional exact level-by-level relativized separation
   `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)` for every `i ≥ 1`
   (`relativized_buss_exact_level_hierarchy`);
3. Unconditional Buss inclusion chain `S^i_2 ⊆ T^i_2 ⊆ S^{i+1}_2` and union `S_2 = ⋃_i T^i_2`
   (from `BoundedArithHierarchyConservativity.buss_arbitrary_level_hierarchy_synthesis`); and
4. Explicit `ParisWilkieQuasipolyLKBridge` unprovability transfer on `phpCNF n`
   (`exp_lk_lb_implies_unprovable_under_pw_bridge`). -/
theorem krajicek_bounded_arithmetic_pillar :
    ((∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
        ∃ d k : Nat, ∀ n : Nat,
          ∃ D : AC0FregeDerivation ([] : PigeonholeTreeResolution.CNF n) d
              (pwSequent n (fun _ => 0) Γ Δ),
            D.symbolSize ≤ (n + 2) ^ k) ∧
      IsEmpty (V0Proof [] [phpSigmaB0Form])) ∧
    (∀ {i : Nat}, 1 ≤ i →
      ((∀ {ctx : Nat} {Γ Δ : List (PNP.RelativizedBoundedArithmetic.RelBussForm ctx)},
          Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof i Γ Δ) →
          Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i Γ Δ)) ∧
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
          [PNP.RelativizedSipserCollapseCore.maxSipserForm i]) ∧
        ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof i []
          [PNP.RelativizedSipserCollapseCore.maxSipserForm i])) ∧
      ((∀ {ctx : Nat} {Γ Δ : List (PNP.RelativizedBoundedArithmetic.RelBussForm ctx)},
          Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i Γ Δ) →
          Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof (i + 1) Γ Δ)) ∧
        Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof (i + 1) []
          [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i]) ∧
        ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
          [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i]))) ∧
    ((∀ {i ctx : Nat} {Γ Δ : List (PNP.BussS12Witnessing.BussForm ctx)},
        PNP.BoundedArithHierarchyCore.Si2Proof i Γ Δ →
        PNP.BoundedArithHierarchyCore.Ti2Proof i Γ Δ) ∧
      (∀ {i ctx : Nat} {Γ Δ : List (PNP.BussS12Witnessing.BussForm ctx)},
        PNP.BoundedArithHierarchyCore.Ti2Proof i Γ Δ →
        PNP.BoundedArithHierarchyCore.Si2Proof (i + 1) Γ Δ) ∧
      (∀ {ctx : Nat} (Γ Δ : List (PNP.BussS12Witnessing.BussForm ctx)),
        PNP.BoundedArithHierarchyCore.S2Proof Γ Δ ↔
          ∃ i : Nat, PNP.BoundedArithHierarchyCore.Ti2Proof i Γ Δ)) ∧
    (∀ {TheoryProof : Prop},
      ParisWilkieQuasipolyLKBridge TheoryProof (fun n => (n + 1) * n) phpCNF → ¬ TheoryProof) :=
  ⟨⟨v0_unprovability_of_php_and_lk_lb.1, v0_unprovability_of_php_and_lk_lb.2.1⟩,
   fun hi => relativized_buss_exact_level_hierarchy hi,
   PNP.BoundedArithHierarchyConservativity.buss_arbitrary_level_hierarchy_synthesis.1,
   fun bridge => exp_lk_lb_implies_unprovable_under_pw_bridge bridge⟩

/-- **Grand Unified Constant-Depth Proof Hierarchy Atlas (Krajíček 1994, `doi:10.2307/2275250`):**
packages all four pillars—`LK_d` foundations and exact simulations (`LK_0 ≡_p DAGRes`,
`LK_d ≡_p AC⁰_d`-Frege), the unconditional strict depth hierarchy (`LK_0 ⊊_p LK_1`,
`LK_d ⊊_p LK_{sepTargetDepth d}`, infinitely many exact consecutive `+1` CNF separations
`LK_r ⊊_p LK_{r+1}`), the surrounding proof-complexity ladder and Prover–Liar calibration, and
the bounded-arithmetic bridges (`V⁰ ⊬ PHP`, `S^i_2(α) ⊊ T^i_2(α) ⊊ S^{i+1}_2(α)`, Buss
inclusion/union, and `ParisWilkieQuasipolyLKBridge`). -/
theorem krajicek_constant_depth_proof_hierarchy_atlas :
    (∀ {n d : Nat} {cnf : CNF n}, LKRefutation cnf d → cnf.Unsatisfiable) ∧
    (PSimulates (lkSystem 0) dagResSystem ∧ PSimulates dagResSystem (lkSystem 0)) ∧
    (∀ d : Nat, 1 ≤ d →
      PSimulates (lkSystem d) (ac0PKFregeSystem d) ∧
      PSimulates (ac0PKFregeSystem d) (lkSystem d)) ∧
    StrictPSimulates (lkSystem 1) (lkSystem 0) ∧
    (∀ d : Nat, StrictPSimulates (lkSystem (sepTargetDepth d)) (lkSystem d) ∧
      d < sepTargetDepth d) ∧
    ¬ (∃ d₀ : Nat, ∀ d : Nat, PSimulates (lkSystem d₀) (lkSystem d)) ∧
    (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (lkSystem (r + 1)) (lkSystem r)) ∧
    (∀ d : Nat, ∃ r : Nat, d ≤ r ∧ r < sepTargetDepth d ∧
      StrictPSimulates (ac0PKFregeSystem (r + 1)) (ac0PKFregeSystem r)) ∧
    (∀ k d : Nat, 1 ≤ k → 1 ≤ d → StrictPSimulates (lkSystem d) (resKSystem k)) ∧
    (∀ d : Nat, 1 ≤ d →
      StrictPSimulates (ac0ModPFregeSystem 2 d Nat.zero_lt_two) (lkSystem d)) ∧
    (∀ d : Nat, StrictPSimulates pkFregeSystem (lkSystem d)) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
    (∀ {i : Nat}, 1 ≤ i →
      Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
        [PNP.RelativizedSipserCollapseCore.maxSipserForm i]) ∧
      ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof i []
        [PNP.RelativizedSipserCollapseCore.maxSipserForm i]) ∧
      Nonempty (PNP.BussHierarchyArbitraryLevel.FullS2iProof (i + 1) []
        [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i]) ∧
      ¬ Nonempty (PNP.BussHierarchyArbitraryLevel.FullT2iProof i []
        [PNP.RelativizedSipserCollapseCore.bbPiSipserForm i])) ∧
    (∀ {TheoryProof : Prop},
      ParisWilkieQuasipolyLKBridge TheoryProof (fun n => (n + 1) * n) phpCNF → ¬ TheoryProof) :=
  ⟨krajicek_lk_foundations_pillar.1,
   krajicek_lk_foundations_pillar.2.2.1,
   krajicek_lk_foundations_pillar.2.2.2.1,
   krajicek_lk_depth_hierarchy_pillar.1,
   krajicek_lk_depth_hierarchy_pillar.2.1,
   krajicek_lk_depth_hierarchy_pillar.2.2.2.1,
   krajicek_lk_depth_hierarchy_pillar.2.2.2.2.1,
   krajicek_lk_depth_hierarchy_pillar.2.2.2.2.2.1,
   krajicek_proof_complexity_ladder_pillar.1,
   krajicek_proof_complexity_ladder_pillar.2.1,
   krajicek_proof_complexity_ladder_pillar.2.2.1,
   krajicek_bounded_arithmetic_pillar.1.2,
   fun hi =>
     let h := krajicek_bounded_arithmetic_pillar.2.1 hi
     ⟨h.1.2.1, h.1.2.2, h.2.2.1, h.2.2.2⟩,
   krajicek_bounded_arithmetic_pillar.2.2.2⟩

end PNP.ConstantDepthProofHierarchyAtlas
