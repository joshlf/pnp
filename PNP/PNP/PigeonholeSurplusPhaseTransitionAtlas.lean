/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuasiPolyAC0FregeAndResPolylogWPHP
import PNP.SipserDepthPHPUpperBound
import PNP.ResKSwitchingAndSeparations
import PNP.TC0FregeSimulations
import PNP.WilkieParisExpIndependence
import PNP.APC1ApproxCountingCore
import PNP.RamseyBoundedArithAndTFNP

/-!
# Pigeonhole Surplus Phase-Transition Atlas: `n + 1 → n` vs. `2n → n` & `n² → n`

This synthesis atlas unifies all three faces of the propositional and bounded-arithmetic
pigeonhole surplus phase transition:

1. **Strict `n + 1 → n` `PHP` (`phpCNF n = wphpSurplusCNF (n + 1) n`):**
   - Constant-width `Res(k)` requires exponential size `≥ 2 ^ (natRoot 125 n / 8)`
     (`resK_php_exp_lower_bound`) and constant-depth `AC⁰`-Frege requires exponential size
     `≥ 2 ^ natRoot (5 ^ (d + 2)) n` (`ac0_frege_php_exponential_lower_bound`), with strict
     depth/system separations `Res(k) ⊊_p AC⁰-Frege ⊊_p TC⁰-Frege` and `depthSepCNF` depth
     tradeoffs (`ac0Frege_php_depth_subexp_ub`, `ac0Frege_depthSepCNF_poly_ub`).
   - Threshold and algebraic/Frege systems collapse strict `PHP` to polynomial size:
     `TC⁰`-Frege (`≤ 1000000 * (n + 2) ^ 11`), Cutting Planes (`≤ 3 * (n + 1) ^ 3`), and
     Hilbert Frege (`≤ 2 ^ 49 * (n + 2) ^ 19`).
2. **Weak `2n → n` and `n² → n` (`WPHP`) Collapse vs. `Res(k)` Barrier:**
   - Depth-`1` `AC⁰`-Frege collapses `WPHP_{n², n}` to `2^{O((log n)²)}`
     (`mpw_wphpSq_quasipoly_ac0Frege`), depth-`4` `AC⁰`-Frege collapses `WPHP_{2n, n}` to
     `2^{O((log n)²)}` (`mpw_wphp2n_quasipoly_ac0Frege`), `Res(⌈log₂ n⌉ + 2)` collapses
     `WPHP_{n², n}` to `2^{O((log n)²)}` (`mpw_wphpSq_resLog`), and `Res(polylog n)` collapses
     `WPHP_{2n, n}` to `2^{O((log n)³)}` (`mpw_wphp2n_quasipoly_resPolylog`,
     `mpw_wphp2n_resPolylogSystem`).
   - By contrast, for every fixed constant `k`, `Res(k)` still requires subexponential symbol size
     `> 2 ^ ⌊√n⌋` on `WPHP_{2n, n}` (`krajicek_resK_wphp_lower_bound`), strictly separating
     `Res(k) ⊊_p Res(polylog n)` (`resK_const_strictly_p_dominated_by_resPolylog`), while semantic
     single-axiom clause proofs still require linear clause width `> n / 3`
     (`weakPhp_semantic_clause_width_lower_bound`).
3. **Bounded Arithmetic & `TFNP` Bridge:**
   - Paris–Wilkie translation (`paris_wilkie_v0_proof_to_ac0_frege`) yields unconditional `V⁰ ⊬ PHP`
     (`v0_cannot_prove_php`).
   - Wilkie–Paris (`s12_strictly_weaker_than_s12_plus_exp`), probabilistic approximate counting
     (`apc1_dwphp_amplification`, `approx_counting_existence_and_consistency`, `apc2_dwphp2_elim`,
     `apc2_am_refutation_via_dwphp2`), and `TFNP` Ramsey/collision reductions
     (`wphp_reduces_to_queryRamsey`, `erdos_wphp_collision_via_ramsey`,
     `wphp_reduces_to_succinctRamsey`) place weak pigeonhole principles at the core of bounded
     arithmetic and total search problems.

## External Prior-Art Attribution

- External Lean 4 formalizations such as `cslib-community/cslib-frontier`
  (`CslibFrontier/Logics/Propositional/Pigeonhole/Variants.lean`,
  `CslibFrontier/Logics/Propositional/Algebraic/FunctionalPigeonhole.lean`) and
  `open-goat/pequalnp-proofs` (`ProofComplexity/Helpers/WeakPhpBase.lean`,
  `ProofComplexity/Helpers/SmallPhpLin.lean`) formalize base propositional/algebraic `PHP` variants
  and basic weak-PHP linear/semantic properties.
- This module composes the full surplus-dependent phase-transition theorem connecting the
  quasi-polynomial weak-PHP compilers and `Res(k)` switching lower bounds with the existing strict
  `PHP`, bounded-arithmetic, and `TFNP` components of the library.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.PigeonholeSurplusPhaseTransitionAtlas

open PNP.FiniteSearch
open PNP.PigeonholeTreeResolution hiding Word
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.BussFregePHP
open PNP.BussPudlakLiarGame
open PNP.ParisWilkieAC0FregeIndependence
open PNP.AC0FregePHPLowerBound
open PNP.SipserDepthPHPUpperBound
open PNP.ResKCoreAndHierarchy
open PNP.ResKSwitchingAndSeparations
open PNP.TC0Frege
open PNP.ParallelKtAndWeakProofBarrier
open PNP.WeakPigeonholeComposition
open PNP.QuasiPolyAC0FregeAndResPolylogWPHP
open PNP.AC0FregeTseitinSeparations

/-! ## Section 1: Strict `n + 1 → n` `PHP` Lower Bounds, Upper Bounds & Separations -/

/-- Exact identification `wphpSurplusCNF (n + 1) n = phpCNF n` together with unsatisfiability. -/
theorem strict_php_matches_surplus_one (n : Nat) :
    wphpSurplusCNF (n + 1) n = phpCNF n ∧ (phpCNF n).Unsatisfiable :=
  ⟨wphpSurplusCNF_succ_eq_phpCNF n,
    wphpSurplusCNF_succ_eq_phpCNF n ▸ wphpSurplusCNF_unsat (n + 1) n (Nat.le_refl _)⟩

/-- **Regime I (Strict `n + 1 → n` `PHP`):**
Unconditional exponential lower bounds for `Res(k)` and constant-depth `AC⁰`-Frege, parameterized
constant-depth `AC⁰`-Frege subexponential tradeoffs and `depthSepCNF` hierarchy separation,
polynomial upper bounds in `TC⁰`-Frege, Cutting Planes, and Hilbert Frege, and strict
`p`-simulation separations `Res(k) ⊊_p AC⁰-Frege ⊊_p TC⁰-Frege`. -/
theorem strict_php_regime_atlas :
    (∀ n : Nat, wphpSurplusCNF (n + 1) n = phpCNF n ∧ (phpCNF n).Unsatisfiable) ∧
    (∀ (k n : Nat), (2 ^ 17) ^ 125 ≤ n →
      ∀ (π : ResKProof k (phpCNF n)), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
    (∀ (k deg C : Nat), ∃ n : Nat, 2 ≤ n ∧
      ∀ (π : ResKProof k (phpCNF n)), C * (n + 2) ^ deg < π.symbolSize) ∧
    (∀ (d : Nat), let E := 5 ^ (d + 2); let N₀ := 4 ^ E;
      ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (phpCNF n) d),
        4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
    (∀ (d k C : Nat), ∃ n : Nat, 2 ≤ n ∧
      ∀ (π : AC0FregeRefutation (phpCNF n) d), C * (n + 2) ^ k < π.symbolSize) ∧
    (∀ (K B n : Nat), 1 ≤ K → 2 ≤ B → n + 1 ≤ B ^ K →
      ∃ π : AC0FregeRefutation (phpCNF n) (2 * K + 1),
        π.symbolSize ≤ (4 * B ^ K) ^ (3 * K * B + 16)) ∧
    (∀ (d N : Nat),
      ∃ π : AC0FregeRefutation (depthSepCNF d N) (sepTargetDepth d),
        π.symbolSize ≤ N + 8 ^ 22) ∧
    (∀ (n : Nat) {d : Nat}, 1 ≤ d →
      ∃ π : PKTRefutation (phpCNF n) d, π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
    (∀ n : Nat, ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
    (∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
    (∀ (k d : Nat), 1 ≤ k → 1 ≤ d →
      StrictPSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
      StrictPSimulates (tc0PKFregeSystem d) (resKSystem k)) ∧
    (∀ (d : Nat), 1 ≤ d →
      PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
      ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d)) :=
  ⟨strict_php_matches_surplus_one,
   resK_php_exp_lower_bound,
   resK_php_superpoly_lower_bound,
   ac0_frege_php_exponential_lower_bound,
   ac0_frege_php_superpoly_lower_bound,
   ac0Frege_php_depth_subexp_ub,
   ac0Frege_depthSepCNF_poly_ub,
   fun n _ hd => tc0_frege_proves_php_poly_size n hd,
   php_cuttingPlanes_poly_refutation,
   buss_frege_php_poly_proof,
   fun k d hk hd =>
     ⟨resK_strictly_p_dominated_by_ac0Frege k d hk hd,
      resK_strictly_p_dominated_by_tc0Frege k d hk hd⟩,
   tc0_frege_strictly_stronger_than_ac0_frege⟩

/-! ## Section 2: Weak `2n → n` and `n² → n` `WPHP` Collapse vs. `Res(k)` Barrier -/

/-- **Regime II (Weak `2n → n` and `n² → n` `WPHP` Phase Transition):**
Unites the Maciel–Pitassi–Woods / Paris–Wilkie–Woods quasi-polynomial upper bounds in depth-`1`
`AC⁰`-Frege (`WPHP_{n², n}`), depth-`4` `AC⁰`-Frege (`WPHP_{2n, n}`), `Res(log n)` (`WPHP_{n², n}`),
and `Res(polylog n)` (`WPHP_{2n, n}`) against Krajíček's `2 ^ ⌊√n⌋` constant-width `Res(k)` lower
bound, strict separation `Res(k) ⊊_p Res(polylog n)`, and semantic linear size/clause-width
lower bounds. -/
theorem weak_wphp_quasipoly_collapse_and_resK_separation :
    (∀ n : Nat, 2 ≤ n →
      ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
        π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
        π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
        π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
        π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
    (∀ n : Nat, 2 ≤ n →
      ∃ π : resPolylogSystem.Proof (wphpSurplusCNF (2 * n) n),
        resPolylogSystem.size π ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
    (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)), 2 ^ (natRoot 2 n) < π.symbolSize) ∧
    (∀ k C deg : Nat, ∃ N₀ : Nat, 2 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
      ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)),
        C * 2 ^ ((ceilLog2 n + 2) ^ deg) < π.symbolSize) ∧
    (∀ k : Nat, StrictPSimulates resPolylogSystem (resKSystem k)) ∧
    (∀ (m n : Nat) (Lines : SemanticLineLanguage (m * n))
      (π : SemanticRefutation Lines (wphpSurplusCNF m n)), π.maxAxiomFanIn ≤ 1 → n < π.size) ∧
    (∀ m n : Nat, 3 ≤ n → n + 1 ≤ m →
      ∀ π : SemanticRefutation (clauseLineLang (m * n)) (wphpSurplusCNF m n),
        π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → n / 3 < π.maxMeasure) :=
  ⟨mpw_wphpSq_quasipoly_ac0Frege,
   mpw_wphp2n_quasipoly_ac0Frege,
   mpw_wphpSq_resLog,
   mpw_wphp2n_quasipoly_resPolylog,
   mpw_wphp2n_resPolylogSystem,
   krajicek_resK_wphp_lower_bound,
   krajicek_resK_wphp_super_quasipoly,
   resK_const_strictly_p_dominated_by_resPolylog,
   weakPhp_semantic_size_lower_bound,
   weakPhp_semantic_clause_width_lower_bound⟩

/-! ## Section 3: Bounded Arithmetic & `TFNP` Weak Pigeonhole Bridge -/

/-- **Regime III (Bounded Arithmetic & `TFNP` Bridge):**
Connects strict-PHP independence (`V⁰ ⊬ PHP` via Paris–Wilkie translation), the Wilkie–Paris
`S¹₂ ⊊ S¹₂ + Exp` exponentiation gap, `APC₁` / `APC₂` dual weak-PHP amplification and approximate
counting, and `TFNP` reductions from `WPHP` to Query and Succinct `Ramsey`. -/
theorem bounded_arith_tfnp_wphp_bridge :
    (∀ {Γ Δ : List SigmaB0Form}, V0Proof Γ Δ →
      ∃ d k : Nat, ∀ n : Nat,
        ∃ D : AC0FregeDerivation ([] : CNF n) d (pwSequent n (fun _ => 0) Γ Δ),
          D.symbolSize ≤ (n + 2) ^ k) ∧
    IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
    (∀ t : PNP.PV1BoundedArithmetic.PV1Term false 1, ∃ c k : Nat, ∀ x : Nat,
      PNP.BussS12Witnessing.evalTermPure (fun _ => x) t ≤
        2 ^ (c * (PNP.PV1BoundedArithmetic.bitLen x + 2) ^ k)) ∧
    (∀ c k : Nat, ∃ x₀ : Nat, ∀ x : Nat, x₀ ≤ x →
      2 ^ (c * (PNP.PV1BoundedArithmetic.bitLen x + 2) ^ k) < 2 ^ x) ∧
    ((∀ {ctx : Nat} {Γ Δ : List (PNP.S12FreeCutElimination.FOForm ctx)},
        PNP.S12FreeCutElimination.FOS12Proof PNP.BussS12Witnessing.BussBasicAx Γ Δ →
          PNP.WilkieParisExpIndependence.S12PlusExpProof
            (Γ.map PNP.WilkieParisExpIndependence.ofFOForm)
            (Δ.map PNP.WilkieParisExpIndependence.ofFOForm)) ∧
      IsEmpty (PNP.WilkieParisExpIndependence.S12PlusExpProof
        ([] : List (PNP.WilkieParisExpIndependence.ExpForm 0)) [.bot]) ∧
      ∃ ψ : PNP.S12FreeCutElimination.FOForm 0,
        PNP.WilkieParisExpIndependence.S12PlusExpProof []
          [PNP.WilkieParisExpIndependence.ofFOForm ψ] ∧
        IsEmpty (PNP.S12FreeCutElimination.FOS12Proof
          PNP.BussS12Witnessing.BussBasicAx [] [ψ])) ∧
    ((∀ {ctx : Nat} (a : PNP.PV1BoundedArithmetic.PV1Term false ctx)
        (f : PNP.PV1BoundedArithmetic.PV1Term false (ctx + 1)) (j : Nat),
        PNP.APC1ApproxCounting.APC1Proof [.neg (.eq a PNP.PV1BoundedArithmetic.zeroTerm)]
          [PNP.APC1ApproxCounting.dwphpBody a
            (PNP.APC1ApproxCounting.iterS0Term (j + 1) a) f]) ∧
      (∀ (X : Finset Nat) (m : Nat), 0 < m → ∃ s, PNP.APC1ApproxCounting.ApproxCard X s m) ∧
      (∀ (X : Finset Nat) (s m : Nat), 0 < m → PNP.APC1ApproxCounting.ApproxCard X s m →
        s * (m - 1) ≤ X.card * m ∧ X.card * m ≤ s * (m + 1))) ∧
    (∀ {ctx : Nat} (a : PNP.APC2HigherApproxCounting.APC2Term ctx)
      (f : PNP.APC2HigherApproxCounting.APC2Term (ctx + 1))
      {Γ Δ : List (PNP.APC2HigherApproxCounting.APC2Form ctx)},
      .neg (.eq a PNP.APC2HigherApproxCounting.zeroTerm2) ∈ Γ →
      PNP.APC2HigherApproxCounting.APC2Proof
        (PNP.APC2HigherApproxCounting.dwphp2Body a
          (PNP.APC2HigherApproxCounting.s0Term2 a) f :: Γ) Δ →
      PNP.APC2HigherApproxCounting.APC2Proof Γ Δ) ∧
    (∀ (m k : Nat) (Acc : Finset (PNP.APC2HigherApproxCounting.BitVecBool m)),
      k * Acc.card < 2 ^ m →
      ∀ s : Fin k → PNP.APC2HigherApproxCounting.BitVecBool m,
        ∃ r : PNP.APC2HigherApproxCounting.BitVecBool m,
          ∀ i : Fin k, (PNP.APC1RandomizedComplexity.xorShift m).sh r (s i) ∉ Acc) ∧
    (∀ {s t N M : Nat} {H : Assignment (PNP.PropositionalRamseyCore.ramseyNumVars M)},
      (PNP.PropositionalRamseyCore.ramseyCNF s t M).eval H = true →
      ∀ (f : Fin N → Fin M) {w : PNP.RamseyBoundedArithAndTFNP.QueryRamseyWitness N},
        PNP.RamseyBoundedArithAndTFNP.checkQueryRamseyWitness s t
          (PNP.RamseyBoundedArithAndTFNP.wphpPullbackAssign H f) w = true →
        w.color = false ∧ ∃ p : Fin N × Fin N,
          PNP.RamseyBoundedArithAndTFNP.findCollisionInList f w.verts = some p ∧
          p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
    (∀ {k N M : Nat}, 4 ≤ k → 4 ^ k ≤ N → M ≤ 2 ^ (k / 2) →
      ∃ H : Assignment (PNP.PropositionalRamseyCore.ramseyNumVars M),
        (PNP.PropositionalRamseyCore.diagRamseyCNF k M).eval H = true ∧
        ∀ f : Fin N → Fin M,
          (∃ w : PNP.RamseyBoundedArithAndTFNP.QueryRamseyWitness N,
            PNP.RamseyBoundedArithAndTFNP.checkQueryRamseyWitness k k
              (PNP.RamseyBoundedArithAndTFNP.wphpPullbackAssign H f) w = true) ∧
          ∀ w : PNP.RamseyBoundedArithAndTFNP.QueryRamseyWitness N,
            PNP.RamseyBoundedArithAndTFNP.checkQueryRamseyWitness k k
              (PNP.RamseyBoundedArithAndTFNP.wphpPullbackAssign H f) w = true →
            ∃ p : Fin N × Fin N,
              PNP.RamseyBoundedArithAndTFNP.findCollisionInList f w.verts = some p ∧
              p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) ∧
    (∀ {k M : Nat}, 2 ≤ k → ∀ {H : Assignment (PNP.PropositionalRamseyCore.ramseyNumVars M)},
      (PNP.PropositionalRamseyCore.diagRamseyCNF k M).eval H = true →
      ∀ (f : Fin (4 ^ k) → Fin M) (inst : PNP.RamseyBoundedArithAndTFNP.SuccinctRamseyInstance k),
        (∀ u v : Fin (4 ^ k), u ≠ v →
          inst.edgeColor u v =
            (decide (f u ≠ f v) && PNP.PropositionalRamseyCore.graphEdge H (f u) (f v))) →
        (∃ w : PNP.RamseyBoundedArithAndTFNP.SuccinctRamseyWitness k,
          inst.checkWitness w = true) ∧
        ∀ w : PNP.RamseyBoundedArithAndTFNP.SuccinctRamseyWitness k,
          inst.checkWitness w = true →
          w.color = false ∧ ∃ p : Fin (4 ^ k) × Fin (4 ^ k),
            PNP.RamseyBoundedArithAndTFNP.findCollisionInList f w.verts = some p ∧
            p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2) := by
  refine ⟨paris_wilkie_v0_proof_to_ac0_frege, v0_cannot_prove_php,
    PNP.WilkieParisExpIndependence.pv1Term_growth_bound,
    PNP.WilkieParisExpIndependence.two_pow_eventually_beats_smash_poly,
    PNP.WilkieParisExpIndependence.s12_strictly_weaker_than_s12_plus_exp,
    ⟨PNP.APC1ApproxCounting.apc1_dwphp_amplification.1,
     PNP.APC1ApproxCounting.approx_counting_existence_and_consistency.1,
     PNP.APC1ApproxCounting.approx_counting_existence_and_consistency.2.1⟩,
    fun {_} a f {_ _} hne hπ => PNP.APC2HigherApproxCounting.apc2_dwphp2_elim a f hne hπ,
    PNP.APC2HigherApproxCounting.apc2_am_refutation_via_dwphp2,
    fun {_ _ _ _ _} hH f {_} hw => PNP.RamseyBoundedArithAndTFNP.wphp_reduces_to_queryRamsey hH f hw,
    fun hk hN hM => PNP.RamseyBoundedArithAndTFNP.erdos_wphp_collision_via_ramsey hk hN hM,
    fun {_ _} hk {_} hH f inst hinst =>
      PNP.RamseyBoundedArithAndTFNP.wphp_reduces_to_succinctRamsey hk hH f inst hinst⟩

/-! ## Section 4: Master Synthesis (`pigeonhole_surplus_phase_transition_atlas`) -/

/-- **Pigeonhole Surplus Phase-Transition Grand Synthesis
(`pigeonhole_surplus_phase_transition_atlas`, `[propext, Quot.sound, Classical.choice]`):**
Unifies all three regimes of the `PHP` vs. `WPHP` phase transition across propositional proof
complexity, bounded arithmetic, and `TFNP`:
1. Strict `n + 1 → n` `PHP` (`strict_php_regime_atlas`): exponential `Res(k)` / `AC⁰`-Frege
   lower bounds, `Sipser` depth tradeoffs, polynomial `TC⁰`-Frege / `CP` / `Frege` upper bounds,
   and strict `p`-separations `Res(k) ⊊_p AC⁰-Frege ⊊_p TC⁰-Frege`.
2. Weak `2n → n` and `n² → n` `WPHP` (`weak_wphp_quasipoly_collapse_and_resK_separation`):
   quasi-polynomial collapse in depth-`1`/`4` `AC⁰`-Frege and `Res(log n)` / `Res(polylog n)` vs.
   Krajíček's `2^{⌊√n⌋}` `Res(k)` lower bound, strict `Res(k) ⊊_p Res(polylog n)` separation, and
   semantic linear clause-width barriers.
3. Bounded Arithmetic & `TFNP` (`bounded_arith_tfnp_wphp_bridge`): `V⁰ ⊬ PHP`, `S¹₂ ⊊ S¹₂ + Exp`,
   `APC₁`/`APC₂` `dWPHP` amplification & approximate counting, and Ramsey-to-WPHP collision
   reductions. -/
theorem pigeonhole_surplus_phase_transition_atlas :
    ((∀ n : Nat, wphpSurplusCNF (n + 1) n = phpCNF n ∧ (phpCNF n).Unsatisfiable) ∧
     (∀ (k n : Nat), (2 ^ 17) ^ 125 ≤ n →
       ∀ (π : ResKProof k (phpCNF n)), 2 ^ (natRoot 125 n / 8) ≤ π.symbolSize) ∧
     (∀ (d : Nat), let E := 5 ^ (d + 2); let N₀ := 4 ^ E;
       ∀ (n : Nat), N₀ ≤ n → ∀ (π : AC0FregeRefutation (phpCNF n) d),
         4 ≤ natRoot E n ∧ 2 ^ (natRoot E n) ≤ π.symbolSize) ∧
     (∀ (K B n : Nat), 1 ≤ K → 2 ≤ B → n + 1 ≤ B ^ K →
       ∃ π : AC0FregeRefutation (phpCNF n) (2 * K + 1),
         π.symbolSize ≤ (4 * B ^ K) ^ (3 * K * B + 16)) ∧
     (∀ (n : Nat) {d : Nat}, 1 ≤ d →
       ∃ π : PKTRefutation (phpCNF n) d, π.symbolSize ≤ 1000000 * (n + 2) ^ 11) ∧
     (∀ n : Nat, ∃ π : CPProof (phpCNF n), π.size ≤ 3 * (n + 1) ^ 3) ∧
     (∀ n : Nat, ∃ π : FregeRefutation (phpCNF n), π.symbolSize ≤ 2 ^ 49 * (n + 2) ^ 19) ∧
     (∀ (k d : Nat), 1 ≤ k → 1 ≤ d →
       StrictPSimulates (ac0PKFregeSystem d) (resKSystem k) ∧
       StrictPSimulates (tc0PKFregeSystem d) (resKSystem k)) ∧
     (∀ (d : Nat), 1 ≤ d →
       PSimulates (tc0PKFregeSystem d) (ac0PKFregeSystem d) ∧
       ∀ d₀ : Nat, ¬ PSimulates (ac0PKFregeSystem d₀) (tc0PKFregeSystem d))) ∧
    ((∀ n : Nat, 2 ≤ n →
       ∃ π : AC0FregeRefutation (wphpSurplusCNF (n * n) n) 1,
         π.symbolSize ≤ 2 ^ (108 * (ceilLog2 n + 2) ^ 2)) ∧
     (∀ n : Nat, 2 ≤ n →
       ∃ π : AC0FregeRefutation (wphpSurplusCNF (2 * n) n) 4,
         π.symbolSize ≤ 2 ^ (124 * (ceilLog2 n + 2) ^ 2)) ∧
     (∀ n : Nat, 2 ≤ n →
       ∃ π : ResKProof (ceilLog2 n + 2) (wphpSurplusCNF (n * n) n),
         π.symbolSize ≤ 2 ^ (26 * (ceilLog2 n + 2) ^ 2)) ∧
     (∀ n : Nat, 2 ≤ n →
       ∃ π : ResKProof ((ceilLog2 n + 2) ^ 2) (wphpSurplusCNF (2 * n) n),
         π.symbolSize ≤ 2 ^ (32 * (ceilLog2 n + 2) ^ 3)) ∧
     (∀ k : Nat, ∃ N₀ : Nat, 2 ^ 20 ≤ N₀ ∧ ∀ (n : Nat), N₀ ≤ n →
       ∀ (π : ResKProof k (wphpSurplusCNF (2 * n) n)), 2 ^ (natRoot 2 n) < π.symbolSize) ∧
     (∀ k : Nat, StrictPSimulates resPolylogSystem (resKSystem k)) ∧
     (∀ m n : Nat, 3 ≤ n → n + 1 ≤ m →
       ∀ π : SemanticRefutation (clauseLineLang (m * n)) (wphpSurplusCNF m n),
         π.maxAxiomFanIn ≤ 1 → π.maxInferArity ≤ 2 → n / 3 < π.maxMeasure)) ∧
    (IsEmpty (V0Proof [] [phpSigmaB0Form]) ∧
     (∃ ψ : PNP.S12FreeCutElimination.FOForm 0,
       PNP.WilkieParisExpIndependence.S12PlusExpProof []
         [PNP.WilkieParisExpIndependence.ofFOForm ψ] ∧
       IsEmpty (PNP.S12FreeCutElimination.FOS12Proof
         PNP.BussS12Witnessing.BussBasicAx [] [ψ])) ∧
     (∀ {ctx : Nat} (a : PNP.PV1BoundedArithmetic.PV1Term false ctx)
       (f : PNP.PV1BoundedArithmetic.PV1Term false (ctx + 1)) (j : Nat),
       PNP.APC1ApproxCounting.APC1Proof [.neg (.eq a PNP.PV1BoundedArithmetic.zeroTerm)]
         [PNP.APC1ApproxCounting.dwphpBody a
           (PNP.APC1ApproxCounting.iterS0Term (j + 1) a) f]) ∧
     (∀ {s t N M : Nat} {H : Assignment (PNP.PropositionalRamseyCore.ramseyNumVars M)},
       (PNP.PropositionalRamseyCore.ramseyCNF s t M).eval H = true →
       ∀ (f : Fin N → Fin M) {w : PNP.RamseyBoundedArithAndTFNP.QueryRamseyWitness N},
         PNP.RamseyBoundedArithAndTFNP.checkQueryRamseyWitness s t
           (PNP.RamseyBoundedArithAndTFNP.wphpPullbackAssign H f) w = true →
         w.color = false ∧ ∃ p : Fin N × Fin N,
           PNP.RamseyBoundedArithAndTFNP.findCollisionInList f w.verts = some p ∧
           p.1 ∈ w.verts ∧ p.2 ∈ w.verts ∧ p.1.val < p.2.val ∧ f p.1 = f p.2)) := by
  have ⟨hMatch, hResKExp, _, hAC0Exp, _, hSubexp, _, hTC0, hCP, hFrege, hSep1, hSep2⟩ :=
    strict_php_regime_atlas
  have ⟨hwSqA, hw2nA, hwSqR, hw2nR, _, hResKW, _, hStrictRes, _, hSemW⟩ :=
    weak_wphp_quasipoly_collapse_and_resK_separation
  have ⟨_, hV0, _, _, ⟨_, _, hS12⟩, ⟨hApc1, _, _⟩, _, _, hQRed, _, _⟩ :=
    bounded_arith_tfnp_wphp_bridge
  exact ⟨⟨hMatch, hResKExp, hAC0Exp, hSubexp, hTC0, hCP, hFrege, hSep1, hSep2⟩,
    ⟨hwSqA, hw2nA, hwSqR, hw2nR, hResKW, hStrictRes, hSemW⟩,
    ⟨hV0, hS12, hApc1, hQRed⟩⟩

end PNP.PigeonholeSurplusPhaseTransitionAtlas
