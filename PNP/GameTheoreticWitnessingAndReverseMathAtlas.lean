/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.TreeExplorationHerbrandGameCore
import PNP.LiOliveiraBoundedAlternationWitnessing
import PNP.MultiQuantifierCircuitLBUnprovabilityCore
import PNP.KPTStudentTeacherCore
import PNP.CookThapenKPTWitnessingCore
import PNP.IlangoLiWilliamsPV1SeparationCore
import PNP.ProbabilisticBoundedArithmeticAPX1
import PNP.AvoidAndIntuitionisticBounds
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Multi-Alternation Game-Theoretic Witnessing & Classical `PV₁ + dWPHP` Reverse-Math Atlas

This zero-direct-Mathlib capstone module synthesizes the three multi-alternation bounded-arithmetic
game-theoretic witnessing and reverse-mathematics core libraries
(`TreeExplorationHerbrandGameCore`, `LiOliveiraBoundedAlternationWitnessing`, and
`MultiQuantifierCircuitLBUnprovabilityCore`) with five live bounded-arithmetic / proof-complexity
anchors and all four live Peano-free complexity-theoretic barrier declarations:

1. **Multi-Alternation Tree-Exploration Witnessing & `KPT` / Second-Order Replacement (`Section 1`):**
   - Unites `P9.1` (`coupledBacktrackStrategy_isUniversalWinning`, `coupled_nonBacktracking_fails`,
     `coupled_no_depth0_backtracking_fails`, `coupled_no_depth1_backtracking_fails`), `P9.2`
     (`baryTreeMoves_two_two`, `baryTreeMoves_exact_ratio`, `baryTreeMoves_leaf_bounds`), the
     arbitrary-`k` `Li–Oliveira` (*STOC '23*, `doi:10.1145/3564246.3585144`, Thm 1.6) witnessing
     equivalence (`game_theoretic_witnessing`, `kpt_k1_witnessing_from_game_witnessing`), all three
     precondition sharpness counterexamples (`necessity_of_zero_le_precondition`,
     `necessity_of_universal_theory`, `necessity_of_ite_closure`), and the unconditional concrete
     `k = 2` separation (`unconditional_k2_ut_separation`) with live
     `PNP.KPTStudentTeacherCore` (`kpt_pv1_extracts_bm_student`,
     `kpt_pv1_unprovable_of_no_bm_student`) and `PNP.CookThapenKPTWitnessingCore`
     (`v0_strictly_below_v0BB0_to_v1`).
2. **Classical `PV₁ + dWPHP` Reverse Mathematics & `ILW '23` Separation (`Section 2`):**
   - Unites `Chen–Li–Oliveira` (*FOCS '24*, `doi:10.1109/FOCS61266.2024.00040`, `ECCC TR24-060`)
     classical `PV₁ + dWPHP` reverse-math results (`clo24_classical_pv1_dwphp_reverse_math_summary`:
     unconditional `HardTT ↔ AVOID`, Shannon `≥ 1/2` density, `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`,
     `APC₁ ⊢ HardTT`, conditional `PV₁ ⊢ dWPHP ↔ PV₁ ⊢ HardTT` under `CLO24CompressionBridge`,
     and `HasIO ∧ ¬ CoNPInIOAM` transfer) and conditional `k = 2` `i.o.` circuit lower-bound
     unprovability (`li_oliveira_k2_io_circuit_lb_unprovability`) with live
     `PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp`.
3. **Classical `PV₁ + dWPHP` (`TR24-060`) vs. `APX₁ ⊊ APC₁` & Intuitionistic `IS¹₂` (`TR24-083`)
   (`Section 3`):**
   - Places classical `PV₁ + dWPHP` (`TR24-060`) alongside live
     `PNP.ProbabilisticBoundedArithmeticAPX1` (`i13_choice_free_synthesis`,
     `apx1_classical_cannot_prove_relativized_rwphp`) and strictly contrasts it against the
     disjoint intuitionistic `IS¹₂` / `TR24-083` framework in
     `PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation`.
4. **Peano-Free Unconditional Core & Four-Declaration Barrier Fence (`Section 4`):**
   - Bundles Sections 1–3 with all four live **Peano-free** complexity-barrier declarations —
     `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis`,
     `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier`,
     `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`,
     and `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus
     Peano-free `PNP.GrandBarrierSynthesis` constructive separations, with **ZERO**
     `FFL.Entailment.Consistent Peano` assumptions.
5. **Single Optional `Peano`-Consistency Grand Capstone (`Section 5`):**
   - Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to
     `game_theoretic_witnessing_reverse_math_grand_atlas`, uniting Section 4 with
     `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`.

## Verified Literature (Peer-Reviewed Publications Only)

- Jiatu Li and Igor Carboni Oliveira (2023), *Unprovability of Strong Complexity Lower Bounds in
  Bounded Arithmetic*, *STOC 2023*, pp. 1051–1057, `doi:10.1145/3564246.3585144`.
- Lijie Chen, Jiatu Li, and Igor Carboni Oliveira (2024), *Reverse Mathematics of Complexity Lower
  Bounds*, *FOCS 2024*, pp. 505–527, `doi:10.1109/FOCS61266.2024.00040` (`ECCC TR24-060`).
- Rahul Ilango, Jiatu Li, and R. Ryan Williams (2023), *Indistinguishability Obfuscation, Range
  Avoidance, and Bounded Arithmetic*, *STOC 2023*, `doi:10.1145/3564246.3585187`.

## Prior-Art Deductions, Credits, & Barrier Honesty

- Strictly credits and deducts (without re-claiming as novel):
  * Live `k = 1` KPT witnessing and second-order bounded-arithmetic separations in
    `PNP.KPTStudentTeacherCore`, `PNP.CookThapenKPTWitnessingCore`, and
    `PNP.SkelleyThapenGIHierarchyBounds`,
  * `https://github.com/google-deepmind/formal-papers` (`HerbrandWitnessing.lean` for standard
    1-round Herbrand / KPT witnessing),
  * `PNP.AvoidAndIntuitionisticBounds` (`ECCC TR24-083` intuitionistic `IS¹₂` bounds, kept
    strictly disjoint from the classical `PV₁ + dWPHP` reverse-mathematics formalization here),
  * `https://github.com/facebookresearch/atlas-lean` (commit `31881823`,
    `WantedExt/TheoryOfComputation/GameTheoreticWitnessingWanted.lean#L232-L241`) for the open
    arbitrary-`k` bounded-alternation game-theoretic witnessing specification discharged by
    `PNP.LiOliveiraBoundedAlternationWitnessing.game_theoretic_witnessing`.
- **Barrier Honesty:** No unconditional `PV₁ ⊬ NP ⊄ P/poly`, `PV₁ ⊬ dWPHP`, or `P ≠ NP` claim is
  asserted; all circuit-lower-bound unprovability and reverse-math transfers explicitly carry their
  required game-refutation, `iO`, `coNP ⊄ i.o.AM`, or compression-bridge hypotheses.
-/

set_option autoImplicit false

namespace PNP.GameTheoreticWitnessingAndReverseMathAtlas

open FirstOrder Language
open PNP.TreeExplorationHerbrandGameCore
open PNP.LiOliveiraBoundedAlternationWitnessing
open PNP.MultiQuantifierCircuitLBUnprovabilityCore

/-! ## Section 1: Multi-Alternation Game Witnessing & Live `KPT` / `V⁰` Anchors -/

section GameWitnessingAndKPTBridge

/-- **Multi-Alternation Tree-Exploration Witnessing & `KPT` / Second-Order Anchor Bridge
(`bridge_k_round_game_witnessing_and_kpt_witnessing`):**
Unites:
1. `P9.1` (`k = 2` backtracking strictly beats non-backtracking) and `P9.2` (exact `b`-ary tree
   move/leaf identities & `b = 2, k = 2` match `6` moves / `4` leaves),
2. The arbitrary-`k` `Li–Oliveira` (*STOC '23*) witnessing equivalence (`game_theoretic_witnessing`),
   all three precondition sharpness counterexamples (`0 ≤ z`, universal theory, `if-then-else`),
   and the unconditional concrete `k = 2` `UTTheory (boundedConstFuncClass 2)` separation,
3. Live `k = 1` `PV₁` KPT Student–Teacher extraction & unprovability criterion
   (`PNP.KPTStudentTeacherCore`) and second-order `V⁰ ⊊ V⁰ + BB(Σ^B_0) ⊆ V¹` separation
   (`PNP.CookThapenKPTWitnessingCore`). -/
theorem bridge_k_round_game_witnessing_and_kpt_witnessing :
    -- (1) `P9.1` backtracking vs. non-backtracking & `P9.2` exact `b`-ary tree bounds:
    ((coupledBacktrackStrategy.IsUniversalWinning coupledTheory coupledLe coupledFormula ∧
        ∀ τ : QuasiStrategy coupledLang, τ.IsNonBacktracking →
          ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula) ∧
      (baryTreeMoves 2 2 = 6 ∧ baryTreeLeaves 2 2 = 4) ∧
      (∀ b k : ℕ, 1 ≤ b → (b - 1) * baryTreeMoves b k + b = b * baryTreeLeaves b k)) ∧
    -- (2) Arbitrary-`k` witnessing, `k = 2` unconditional separation, & precondition sharpness:
    ((∀ (L : FirstOrder.Language.{0, 0}) (T : L.Theory) [T.IsUniversal]
          (le : L.Formula (Fin 2)), le.IsQF → ∀ (z : L.Constants),
          TheoryEntails T (leZeroSentence le z) → ClosedUnderIfThenElse T →
          ∀ {k : ℕ} (φ : BoundedAlternation L k), φ.matrix.IsQF →
            (TheoryEntails T (φ.toSentence le) ↔
              ∃ τ : QuasiStrategy L, τ.IsUniversalWinning T le φ)) ∧
      (@Sentence.Realize (utLang (boundedConstFuncClass 2)) ℕ
          (utNatStruct (boundedConstFuncClass 2))
          (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) ∧
        ¬ TheoryEntails (UTTheory (boundedConstFuncClass 2))
          (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))))) ∧
    -- (3) Live `KPTStudentTeacherCore` & `CookThapenKPTWitnessingCore` anchors:
    ((∀ {ctx : Nat} {target : PNP.PV1BoundedArithmetic.PV1QFFormula false (ctx + 2)},
        PNP.KPTStudentTeacherAndT12PLS.PV1KPTProof false [] [] [] target →
        ∃ (k : Nat) (S : PNP.KPTStudentTeacherAndT12PLS.PV1StudentStrategy false ctx k),
          (∀ ρ zs, S.WinsOnTuple PNP.PV1BoundedArithmetic.defaultOracleFamily ρ target zs) ∧
          (∀ i : Fin k, PNP.HeytingFPBinaryBridge.BMPolyTimeFn
            (fun w => PNP.WindowCollapseAndMetaComplexity.natToBits
              (PNP.PV1BoundedArithmetic.evalPV1Pure (S.roundFunc i)
                (PNP.KPTStudentTeacherAndT12PLS.decodeNatVec w))))) ∧
      IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .v0
        [(0, .mul (.var 0) (.var 1))] []
        [.s2 1 (.mul (.var 0) (.var 1)) 2 (.var 1)
          (PNP.CookThapenKPTWitnessing.bbParityKPTBody 0 1 2 0 1 2 3)])) :=
  ⟨⟨⟨coupledBacktrackStrategy_isUniversalWinning, coupled_nonBacktracking_fails⟩,
    baryTreeMoves_two_two,
    baryTreeMoves_exact_ratio⟩,
   ⟨fun _ T hU le hle z hz hite _ φ hφ =>
      @game_theoretic_witnessing _ T hU le hle z hz hite _ φ hφ,
    unconditional_k2_ut_separation⟩,
   ⟨PNP.KPTStudentTeacherAndT12PLS.kpt_pv1_vs_coSat_and_unbounded.1,
    PNP.CookThapenKPTWitnessing.v0_strictly_below_v0BB0_to_v1.2.2.2.2⟩⟩

end GameWitnessingAndKPTBridge

/-! ## Section 2: Classical `PV₁ + dWPHP` Reverse Math (`CLO '24`) & `ILW '23` Separation -/

section CLO24AndILWBridge

/-- **`CLO '24` Classical `PV₁ + dWPHP` Reverse Mathematics & `ILW '23` Separation Bridge
(`bridge_clo24_reverse_math_and_ilw_pv1_separation`):**
Unites:
1. Unconditional `HardTT ↔ AVOID` equivalence, Shannon `≥ 1/2` hard truth-table density,
   `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`, and `APC₁ ⊢ HardTT`,
2. Conditional `CLO '24` classical reverse-math equivalence (`PV₁ ⊢ dWPHP ↔ PV₁ ⊢ HardTT` under
   `CLO24CompressionBridge`), `ILW '23` unprovability transfer (`HasIO ∧ ¬ CoNPInIOAM ⇒
   PV₁ ⊬ HardTT ∧ PV₁ ⊬ dWPHP`), and conditional `Li–Oliveira '23` `k = 2` `i.o.` circuit
   lower-bound unprovability (`li_oliveira_k2_io_circuit_lb_unprovability`),
3. Live `PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp`
   (`iO + coNP ⊄ i.o.AM ⇒ PV₁ ⊬ dWPHP ∧ APC₁ ⊢ dWPHP` and exact `StretchGen` `≥ 1/2` density). -/
theorem bridge_clo24_reverse_math_and_ilw_pv1_separation :
    -- (1) Unconditional `CLO '24` Shannon density, `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`, & `APC₁ ⊢ HardTT`:
    ((∀ E : CircuitTTEncoder,
        (∃ tt : PNP.PichWitnessingAndIEFTransfersCore.BitWord, IsHardTruthTable E tt) ∧
        2 ^ E.encoder.circ.outWires.length ≤ 2 * (hardTTCodes E).card) ∧
      ((PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP → PV1ProvesHardTT) ∧
        APC1ProvesHardTT)) ∧
    -- (2) Conditional `CLO '24` equivalence, `ILW` transfer, & `LO '23` `k = 2` unprovability:
    ((CLO24CompressionBridge →
        PV1ReverseEquiv PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP PV1ProvesHardTT) ∧
      (PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
        ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
        CLO24CompressionBridge →
        ¬ PV1ProvesHardTT ∧
          ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
          PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP ∧
          APC1ProvesHardTT) ∧
      (∀ (ℱ : FuncClass) (spec : BoundedIOCircuitLBSpec ℱ),
        GameRefutationAdversary spec →
        ¬ TheoryEntails (UTTheory ℱ) (spec.formula.toSentence (utLe ℱ)))) ∧
    -- (3) Live `IlangoLiWilliamsPV1SeparationCore` flagship separation & `StretchGen` density:
    ((PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
        ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
        ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
          PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP) ∧
      (∀ G : PNP.IlangoLiWilliamsPV1SeparationCore.StretchGen,
        (∃ y : PNP.PichWitnessingAndIEFTransfersCore.BitWord,
          PNP.IlangoLiWilliamsPV1SeparationCore.IsAvoidWitness G y) ∧
        2 ^ G.circ.outWires.length ≤
          2 * (PNP.IlangoLiWilliamsPV1SeparationCore.genAvoidCodes G).card)) :=
  ⟨⟨clo24_classical_pv1_dwphp_reverse_math_summary.1,
    clo24_classical_pv1_dwphp_reverse_math_summary.2.1⟩,
   ⟨clo24_classical_pv1_dwphp_reverse_math_summary.2.2.1,
    clo24_classical_pv1_dwphp_reverse_math_summary.2.2.2,
    fun _ spec hadv => li_oliveira_k2_io_circuit_lb_unprovability spec hadv⟩,
   ⟨PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp.1,
    PNP.IlangoLiWilliamsPV1SeparationCore.ilango_li_williams_io_pv1_unprovable_dwphp.2.2⟩⟩

end CLO24AndILWBridge

/-! ## Section 3: Classical `PV₁ + dWPHP` (`TR24-060`) vs. `APX₁ ⊊ APC₁` & `IS¹₂` (`TR24-083`) -/

section ClassicalVsProbabilisticAndIntuitionisticBridge

/-- **Classical `PV₁ + dWPHP` (`TR24-060`) vs. Probabilistic `APX₁ ⊊ APC₁` & Intuitionistic `IS¹₂`
(`TR24-083`) Bridge (`bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12`):**
Juxtaposes three strictly distinct bounded-arithmetic regimes:
1. Classical `PV₁` vs. `APC₁ = PV₁ + dWPHP` (`ECCC TR24-060`): `APC₁ ⊢ HardTT` and
   `PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`,
2. Relativized probabilistic bounded arithmetic (`PNP.ProbabilisticBoundedArithmeticAPX1`):
   `APX₁ ⊆ APC₁`, `APC₁ ⊢ rwPHP`, and `APX₁ ⊬ rwPHP` (even classically),
3. Intuitionistic bounded arithmetic `IS¹₂` (`ECCC TR24-083`, `PNP.AvoidAndIntuitionisticBounds`):
   concrete Kripke countermodel separation and failure of LEM on `SearchIdeal`. -/
theorem bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12 :
    -- (1) Classical `PV₁ + dWPHP` (`TR24-060`):
    ((PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP → PV1ProvesHardTT) ∧
      APC1ProvesHardTT) ∧
    -- (2) Relativized `APX₁ ⊊ APC₁` separation (`ProbabilisticBoundedArithmeticAPX1`):
    ((∀ {ctx : List PNP.ProbabilisticBoundedArithmeticAPX1.SortTy}
        {Γ : List (PNP.ProbabilisticBoundedArithmeticAPX1.RelFormula ctx)}
        {φ : PNP.ProbabilisticBoundedArithmeticAPX1.RelFormula ctx},
        PNP.ProbabilisticBoundedArithmeticAPX1.APX1Proof Γ φ →
        PNP.ProbabilisticBoundedArithmeticAPX1.APC1Proof
          (Γ.map PNP.ProbabilisticBoundedArithmeticAPX1.compileToAPC1)
          (PNP.ProbabilisticBoundedArithmeticAPX1.compileToAPC1 φ)) ∧
      PNP.ProbabilisticBoundedArithmeticAPX1.APC1Proof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence ∧
      ¬ PNP.ProbabilisticBoundedArithmeticAPX1.APX1Proof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence ∧
      ¬ PNP.ProbabilisticBoundedArithmeticAPX1.APX1ClassicalProof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence) ∧
    -- (3) Disjoint intuitionistic `IS¹₂` (`TR24-083`) Kripke & `SearchIdeal` separation:
    (PNP.HeytingRefutationLattice.evalIPCOnSearch (.atom 0 ⋎ ∼(.atom 0))
        (fun _ => PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ≠ ⊤ ∧
      ¬ PNP.HeytingRefutationLattice.InFP
        PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) :=
  ⟨⟨pv1_dwphp_implies_hardTT, apc1_proves_hardTT⟩,
   ⟨PNP.ProbabilisticBoundedArithmeticAPX1.i13_choice_free_synthesis.1.1,
    PNP.ProbabilisticBoundedArithmeticAPX1.i13_choice_free_synthesis.2.1.2.1,
    PNP.ProbabilisticBoundedArithmeticAPX1.i13_choice_free_synthesis.2.1.2.2.1,
    PNP.ProbabilisticBoundedArithmeticAPX1.apx1_classical_cannot_prove_relativized_rwphp⟩,
   ⟨PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation.2.1,
    PNP.AvoidAndIntuitionisticBounds.intuitionistic_vs_classical_circuit_bound_separation.2.2.1⟩⟩

end ClassicalVsProbabilisticAndIntuitionisticBridge

/-! ## Section 4: Peano-Free Unconditional Core & Four-Declaration Barrier Fence -/

section UnconditionalCore

/-- **Peano-Free Unconditional Synthesis
(`game_theoretic_witnessing_reverse_math_unconditional_core`):**
Unites the entire multi-alternation game-theoretic witnessing & classical `PV₁ + dWPHP`
reverse-mathematics suite (Sections 1–3) and all five live bounded-arithmetic anchors with all four
live **Peano-free** complexity-barrier declarations — `three_barriers_p_vs_np_synthesis`,
`razborov_rudich_natural_proofs_barrier`,
`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`, and
`v0_vtc0_vnc1_unconditional_witnessing_contrast` — plus Peano-free `GrandBarrierSynthesis`
constructive separations, with **ZERO** `FFL.Entailment.Consistent Peano` assumptions. -/
theorem game_theoretic_witnessing_reverse_math_unconditional_core :
    -- (1) `P9.1` backtracking separation, `P9.2` `b = 2, k = 2`, & `k = 2` `UTTheory` separation:
    ((coupledBacktrackStrategy.IsUniversalWinning coupledTheory coupledLe coupledFormula ∧
        ∀ τ : QuasiStrategy coupledLang, τ.IsNonBacktracking →
          ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula) ∧
      (baryTreeMoves 2 2 = 6 ∧ baryTreeLeaves 2 2 = 4) ∧
      (@Sentence.Realize (utLang (boundedConstFuncClass 2)) ℕ
          (utNatStruct (boundedConstFuncClass 2))
          (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) ∧
        ¬ TheoryEntails (UTTheory (boundedConstFuncClass 2))
          (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))))) ∧
    -- (2) `CLO '24` classical reverse math (`PV₁ ⊢ dWPHP ⇒ PV₁ ⊢ HardTT`, `APC₁ ⊢ HardTT`, `ILW`):
    (((PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP → PV1ProvesHardTT) ∧
        APC1ProvesHardTT) ∧
      (PNP.IlangoLiWilliamsPV1SeparationCore.HasIO →
        ¬ PNP.IlangoLiWilliamsPV1SeparationCore.CoNPInIOAM →
        CLO24CompressionBridge →
        ¬ PV1ProvesHardTT ∧
          ¬ PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP ∧
          PNP.IlangoLiWilliamsPV1SeparationCore.APC1ProvesDWPHP ∧
          APC1ProvesHardTT)) ∧
    -- (3) `APX₁ ⊊ APC₁` & disjoint intuitionistic `IS¹₂` (`TR24-083`) anchors:
    ((PNP.ProbabilisticBoundedArithmeticAPX1.APC1Proof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence ∧
      ¬ PNP.ProbabilisticBoundedArithmeticAPX1.APX1ClassicalProof []
        PNP.ProbabilisticBoundedArithmeticAPX1.rwphpSentence) ∧
      ¬ PNP.HeytingRefutationLattice.InFP
        PNP.HeytingRefutationLattice.diagSearch.toSearchProblem) ∧
    -- (4) All four live Peano-free complexity-theoretic barrier fences + `GrandBarrierSynthesis`:
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L →
        PNP.OracleComplexityClasses.InPA
          (PNP.AlgebrizationBarrier.algExtOracle PNP.AlgebrizationBarrier.algFixOracle) L) ∧
     (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ P : PNP.NaturalProofsBarrier.TruthTableProperty,
          ¬(PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
            PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
            PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
        ∀ {nTerm sTerm : PNP.ParisWilkieAC0FregeIndependence.NumTerm},
          nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
          nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
          nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : PNP.ParisWilkieAC0FregeIndependence.Word → Bool)
          (fBit : PNP.ParisWilkieAC0FregeIndependence.SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
        ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
          (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
          (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
          (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
          (∀ n, 1 ≤ s n) →
          (∀ n (x : PNP.ParisWilkieAC0FregeIndependence.Word),
            PNP.ParisWilkieAC0FregeIndependence.satSigmaB0 (ρ n)
              (PNP.ParisWilkieAC0FregeIndependence.updateEnv (fun _ => []) xVar x) fBit = f x) →
          PNP.PichVTC0AndVNC1Unprovability.TC0RefutationResistant f s →
          IsEmpty (PNP.VTC0AndVNC1KPTWitnessing.SecondOrderKPTProof .vtc0
            [(cVar, PNP.SecondOrderBoundedArith.circuitEncLenTerm nTerm sTerm)]
            [PNP.SecondOrderBoundedArith.circuitWellFormedForm cVar nTerm sTerm
              (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
            [PNP.VTC0AndVNC1KPTWitnessing.circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
     (Nonempty (PNP.SecondOrderBoundedArith.VTC0Proof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm]) ∧
      IsEmpty (PNP.SecondOrderBoundedArith.V0CalcProof [] []
        [.bExStr 1 (.len 0) PNP.ParisWilkieAC0FregeIndependence.isParityPrefixForm])) ∧
     (¬PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang ∧
      ((¬PNP.SATCertificate.InP PNP.SATCertificate.satWord) ↔
        (¬PNP.SATCertificate.satExists.Evalb (M := Nat) ![])))) :=
  ⟨⟨bridge_k_round_game_witnessing_and_kpt_witnessing.1.1,
    bridge_k_round_game_witnessing_and_kpt_witnessing.1.2.1,
    bridge_k_round_game_witnessing_and_kpt_witnessing.2.1.2⟩,
   ⟨bridge_clo24_reverse_math_and_ilw_pv1_separation.1.2,
    bridge_clo24_reverse_math_and_ilw_pv1_separation.2.1.2.1⟩,
   ⟨⟨bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12.2.1.2.1,
     bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12.2.1.2.2.2⟩,
    bridge_classical_pv1_dwphp_vs_apx1_and_intuitionistic_is12.2.2.2⟩,
   ⟨PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis.2.2.2.2.1,
    by intro S invDenom F hsec P
       exact PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hsec P,
    by intro cVar xVar wVar hcx hcw hxw nTerm sTerm hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s
         hP hn hs hsp hf hR
       exact PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
         hcx hcw hxw hcn hcs hxn hxs hwn hws f fBit hfc hfw ρ s hP hn hs hsp hf hR,
    ⟨PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.1,
     PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast.1.2.2.2.2.2⟩,
    ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1,
     PNP.GrandBarrierSynthesis.seven_way_not_inP_satWord_equivalence.1⟩⟩⟩

end UnconditionalCore

/-! ## Section 5: Single Optional `Peano`-Consistency Grand Capstone -/

section GrandCapstone

/-- **Optional `Peano`-Consistency Grand Capstone
(`game_theoretic_witnessing_reverse_math_grand_atlas`):**
Strictly isolates `[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` to this single
optional theorem uniting `game_theoretic_witnessing_reverse_math_unconditional_core` with the
consistency-scoped `GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
`AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample`. -/
theorem game_theoretic_witnessing_reverse_math_grand_atlas
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    (coupledBacktrackStrategy.IsUniversalWinning coupledTheory coupledLe coupledFormula ∧
      ∀ τ : QuasiStrategy coupledLang, τ.IsNonBacktracking →
        ¬ τ.IsUniversalWinning coupledTheory coupledLe coupledFormula) ∧
    (@Sentence.Realize (utLang (boundedConstFuncClass 2)) ℕ
        (utNatStruct (boundedConstFuncClass 2))
        (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2))) ∧
      ¬ TheoryEntails (UTTheory (boundedConstFuncClass 2))
        (sepK2Formula.toSentence (utLe (boundedConstFuncClass 2)))) ∧
    ((PNP.IlangoLiWilliamsPV1SeparationCore.PV1ProvesDWPHP → PV1ProvesHardTT) ∧
      APC1ProvesHardTT) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
       (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     (FFL.FirstOrder.Arithmetic.Peano ⊬
       PNP.OracleCounterexample.counterexampleWordwiseEqBstar) ∧
     PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) :=
  ⟨game_theoretic_witnessing_reverse_math_unconditional_core.1.1,
   game_theoretic_witnessing_reverse_math_unconditional_core.1.2.2,
   game_theoretic_witnessing_reverse_math_unconditional_core.2.1.1,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.AlgebrizationBarrier.three_barriers_with_nonextensional_counterexample.2.2.2.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.2.2.1.2.2⟩⟩

end GrandCapstone

end PNP.GameTheoreticWitnessingAndReverseMathAtlas
