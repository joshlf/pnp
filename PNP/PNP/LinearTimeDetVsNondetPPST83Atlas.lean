/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.PPSTLinearTimeSeparationTheorem
import PNP.SATTimeSpaceTradeoff
import PNP.PhysicalTMUniversalSim
import PNP.TreeEvalCatalyticSpace
import PNP.GrandBarrierSynthesis

/-!
# Paul–Pippenger–Szemerédi–Trotter (FOCS 1983) `DTIME(n) ⊊ NTIME(n)` Four-Pillar Atlas

This atlas unifies the four-module formalization of Paul, Pippenger, Szemerédi, and Trotter
(*On Determinism Versus Non-Determinism and Related Problems*, FOCS 1983, pp. 429–438,
`doi:10.1109/sfcs.1983.39`) and bridges its results into the published repository infrastructure:

- **Pillar I (`PPSTBlockComputationDAGCore`):** Bounded-in-degree computation DAGs (`CompDAG`),
  Valiant bit-bucket depth reduction (`compDAG_valiant_depth_reduction`), Hopcroft–Paul–Valiant
  black-pebbling upper bounds (`compDAG_valiant_black_pebbling_ub`), non-crossing pushdown
  quotient bounds (`noncrossing_quotient_card_le`), block-respecting multi-tape computation
  graphs (`blockCompGraph_is_pushdownDAG`), and exact soundness/completeness of the `Σ_4`
  segregator verification game (`segregator_sigma4_sound_complete`).
- **Pillar II (`PPSTSigma4TimeSpeedupCore`):** Concrete multi-tape Turing-machine combinators,
  linear-time pairing/unpairing and length-ratio verification machines, divergence of the
  iterated base-2 logarithm (`logStar_unbounded`), linear and general alternation collapse
  (`dtime_eq_ntime_collapses_sigma_k_linear`, `dtime_eq_ntime_collapses_sigma_k`), padding lift
  (`padding_dtime_eq_ntime_lifts`), and the PPST `Σ_4` speedup theorem
  (`ppst_sigma4_time_speedup`).
- **Pillar III (`PPSTLinearTimeSeparationTheorem`):** Book–Greibach–Wegbreit (1970) linear-time
  nondeterministic execution traces (`bgwTraceValid_iff_accepts`), sharp `ω(1)` deterministic
  time diagonalization (`sharp_dtime_hierarchy_of_linear_universal`), linear-time separation
  `DTIME(n) ⊊ NTIME(n)` (`ppst_1983_dtime_ne_ntime`, `ppst_1983_dtime_ne_ntime_of_logStar_rate`),
  and weakly-superlinear separation `DTIME(t) ⊊ NTIME(t)`
  (`ppst_1983_weakly_superlinear_separation`).
- **Pillar IV (Published Repository Bridges):** Live integration with:
  1. `PNP.SATTimeSpaceTradeoff` (`indirect_diag_ceiling_barrier`, `indirect_diag_barrier_model`),
     contrasting PPST's sublogarithmic `log* n` deterministic-vs-nondeterministic separation with
     the `c < 2` indirect-diagonalization ceiling for `SAT` time-space trade-offs;
  2. `PNP.PhysicalTMUniversalSim` (`wSimTM_runV`, `wSimStepB_le_pow5`), contrasting polynomial
     physical single-tape simulation against BGW linear-time multi-tape nondeterministic trace
     verification (`bgwTraceExtract_length`);
  3. `PNP.TreeEvalCatalyticSpace` (`catalytic_treeEval_block_simulation`,
     `avoid_and_catalytic_plasticity_bridge`), connecting block-respecting computation-graph
     compression with catalytic `TreeEval` waypoint compression;
  4. `PNP.GrandBarrierSynthesis` (`four_barrier_and_escape_route_synthesis`), situating PPST's
     non-relativizing block-graph segregation alongside the four classical complexity barriers
     under `[Entailment.Consistent Peano]`.
-/

namespace PNP

namespace LinearTimeDetVsNondetPPST83Atlas

open PNP.PPSTBlockComputationDAGCore
open PNP.PPSTSigma4TimeSpeedupCore
open PNP.PPSTLinearTimeSeparationTheorem
open PNP.BSIWGraphPebblingHardDAGCore (BlackPebblable)
open PNP.ArithmeticEvaluator (power)
open PNP.SATTimeSpaceTradeoff (SpaceBounded stepPadSpace)
open PNP.RangeAvoidanceAndNktAsymmetry (AltWaypointCheck)
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Pillar I: Computation DAG Depth Reduction, Pushdown Block Graphs, and `Σ_4` Game -/

/-- **Pillar I Synthesis (`ppst_pillar1_dag_and_segregator_game`):**
collects Valiant bit-bucket depth reduction, black-pebbling upper bounds, non-crossing quotient
edge bounds, pushdown block-graph structure, and `Σ_4` block-segregation game soundness and
completeness. -/
theorem ppst_pillar1_dag_and_segregator_game :
    (∀ {B d : Nat} (G : CompDAG B d) (r : Nat), B ≤ 2 ^ r → ∀ s ≤ r,
      ∃ (K : Finset (Fin B)) (ht : Fin B → Nat),
        K.card * (r - s + 1) ≤ s * (d * B) ∧ G.IsCutHeight K (2 ^ (r - s)) ht) ∧
    (∀ {B : Nat} (G : CompDAG B 2) (r : Nat), B + 1 ≤ 2 ^ r → ∀ s ≤ r,
      ∃ k : Nat, k * (r - s + 1) ≤ 2 * s * (B + 1) ∧
        BlackPebblable (compDAGToPebDAG G) (k + 2 ^ (r - s))) ∧
    (∀ {B q : Nat} (L : NonCrossingLayer B) (blk : Fin B → Fin q),
      (∀ {x y : Fin B}, blk x < blk y → x.val < y.val) →
      (quotientActivePairs L blk).card ≤ 2 * q) ∧
    (∀ {k : Nat} (M : DetMultiTapeTM k) (x : Word) {b : Nat} (hb : 1 ≤ b) (B : Nat),
      (∀ v, ((blockCompGraphDAG M x hb B).preds v).length ≤ 2 * k + 1) ∧
      (∀ v u, u ∈ (blockCompGraphDAG M x hb B).preds v → u.val < v.val)) ∧
    (∀ {k : Nat}, 1 ≤ k → ∀ (M : DetMultiTapeTM k) (x : Word) (b B : Nat)
      (hb : 1 ≤ b) (hB : 1 ≤ B) (sCut sAnc : Nat),
      (∃ J : Finset (Fin B), IsSegregator (blockCompGraphDAG M x hb B) J sCut sAnc) →
      (M.observe (M.run x (B * b)) = some true ↔
        SegregatorSigma4GameWins M x b B hb hB sCut sAnc)) :=
  ⟨fun {_ _} G r hB s hs => compDAG_valiant_depth_reduction G r hB s hs,
   fun {_} G r hr s hs => compDAG_valiant_black_pebbling_ub G r hr s hs,
   fun {_ _} L blk hmono => noncrossing_quotient_card_le L blk hmono,
   fun {_} M x {_} hb B => blockCompGraph_is_pushdownDAG M x hb B,
   fun {_} hk M x b B hb hB sCut sAnc hseg =>
     segregator_sigma4_sound_complete hk M x b B hb hB sCut sAnc hseg⟩

/-! ## Pillar II: `logStar` Divergence, Alternation Collapse, Padding, and `Σ_4` Speedup -/

/-- **Pillar II Synthesis (`ppst_pillar2_speedup_and_padding_collapse`):**
collects `logStar` divergence, linear and general alternation collapse of `Σ_m-TIME`, padding lift
from `NTIME(n) ⊆ DTIME(n)`, and the PPST `Σ_4` time-speedup theorem. -/
theorem ppst_pillar2_speedup_and_padding_collapse :
    (∀ M : Nat, ∃ N₀ : Nat, ∀ n, N₀ ≤ n → M ≤ logStar n) ∧
    ((∀ L : Word → Bool, InNTIME id L → InDTIME id L) →
      ∀ (m : Nat) (L : Word → Bool), InSigmaTime m id L → InDTIME id L) ∧
    ((∀ L : Word → Bool, InNTIME id L → InDTIME id L) →
      ∀ (m : Nat) (t : Nat → Nat), TimeConstructible t → (∀ n, n ≤ t n) →
        ∀ L : Word → Bool, InSigmaTime m t L → InDTIME t L) ∧
    ((∀ L : Word → Bool, InNTIME id L → InDTIME id L) →
      ∀ (t : Nat → Nat), TimeConstructible t → (∀ n, n ≤ t n) →
        ∀ L : Word → Bool, InNTIME t L → InDTIME t L) ∧
    (∀ (S : HasPushdownSegregator), HasPPSTSigma4Machine S →
      ∀ {t u : Nat → Nat} {C₀ : Nat}, 1 ≤ C₀ → (∀ n, n ≤ t n) → (∀ n, n ≤ u n) →
      (∀ n, t n ≤ C₀ * (u n + 1) * max 1 (S.rate (t n))) →
      ∀ {L : Word → Bool}, InDTIME t L → InSigmaTime 4 u L) :=
  ⟨logStar_unbounded,
   dtime_eq_ntime_collapses_sigma_k_linear,
   fun hEq m t ht hle L hL => dtime_eq_ntime_collapses_sigma_k hEq m t ht hle L hL,
   fun hEq t ht hle L hL => padding_dtime_eq_ntime_lifts hEq t ht hle L hL,
   fun S M4 {_ _ _} hC₀ ht hu hbound {_} hL => ppst_sigma4_time_speedup S M4 hC₀ ht hu hbound hL⟩

/-! ## Pillar III: BGW Traces, Sharp Diagonalization, and PPST (1983) Separations -/

/-- **Pillar III Synthesis (`ppst_pillar3_bgw_diagonalization_and_separation`):**
collects concrete BGW trace soundness/completeness, sharp `ω(1)` deterministic time hierarchy,
`DTIME(n) ⊊ NTIME(n)` (general and `logStar`-rate), and the weakly-superlinear separation
`DTIME(t) ⊊ NTIME(t)`. -/
theorem ppst_pillar3_bgw_diagonalization_and_separation :
    (∀ {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat),
      (∃ tr : BGWTrace k M.numStates, tr.length ≤ T + 1 ∧ bgwTraceValid M x tr = true) ↔
        M.observe (M.run x T) = some true) ∧
    (∀ (U : HasLinearUniversalNTIME), InDTIME id U.univLang →
      ∀ {T u : Nat → Nat}, TimeConstructible T → (∀ n, n ≤ T n) →
      (∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (u n + 1) ≤ T n) →
      ∃ L_diag : Word → Bool, InDTIME T L_diag ∧ ¬ InDTIME u L_diag) ∧
    (∀ (S : HasPushdownSegregator), S.rate = logStar →
      HasPPSTSigma4Machine S → HasLinearUniversalNTIME →
      TimeConstructible (fun n => n * max 1 (logStar n)) →
      (∀ L : Word → Bool, InDTIME id L → InNTIME id L) ∧
      (∃ L : Word → Bool, InNTIME id L ∧ ¬ InDTIME id L)) ∧
    (∀ (S : HasPushdownSegregator), HasPPSTSigma4Machine S → HasLinearUniversalNTIME →
      ∀ {t T : Nat → Nat} {C₀ : Nat}, 1 ≤ C₀ →
      (∀ n, n ≤ t n) → Monotone t →
      (∀ c : Nat, ∃ C ≥ 1, ∀ n, t (c * (n + 1)) ≤ C * (t n + 1)) →
      TimeConstructible T → (∀ n, n ≤ T n) →
      (∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (t n + 1) ≤ T n) →
      (∀ n, t (T n) ≤ C₀ * (n + 1) * max 1 (S.rate (t (T n)))) →
      (∀ L : Word → Bool, InDTIME t L → InNTIME t L) ∧
      (∃ L : Word → Bool, InNTIME t L ∧ ¬ InDTIME t L)) :=
  ⟨fun {_} M x T => bgwTraceValid_iff_accepts M x T,
   fun U hU {_ _} hT hT_le ho => sharp_linear_dtime_hierarchy U hU hT hT_le ho,
   fun S hR M4 U ht => ppst_1983_dtime_ne_ntime_of_logStar_rate S hR M4 U ht,
   fun S M4 U {_ _ _} hC₀ ht_le ht_mono ht_lin hT hT_le ho hsp =>
     ppst_1983_weakly_superlinear_separation S M4 U hC₀ ht_le ht_mono ht_lin hT hT_le ho hsp⟩

/-! ## Pillar IV: Live Bridges to Published Complexity Barriers and Simulation Modules -/

/-- **Pillar IV Bridge (`ppst_pillar4_published_repo_bridges`):**
connects the PPST separation chain directly to four published repository modules:
1. `SATTimeSpaceTradeoff`: indirect-diagonalization `c < 2` ceiling barrier and explicit
   `barrierModel` (`SATInDTIMESpace barrierModel 2 0`);
2. `PhysicalTMUniversalSim`: `O(Z^5)` physical universal TM step bound (`wSimStepB_le_pow5`)
   alongside exact `(T + 1)` BGW linear trace length (`bgwTraceExtract_length`);
3. `TreeEvalCatalyticSpace`: catalytic `TreeEval` block-simulation theorem
   (`catalytic_treeEval_block_simulation`);
4. `GrandBarrierSynthesis`: four-barrier and escape-route synthesis
   (`four_barrier_and_escape_route_synthesis`) under `[Entailment.Consistent Peano]`. -/
theorem ppst_pillar4_published_repo_bridges [Entailment.Consistent Peano] :
    -- (1) Indirect-diagonalization time-space ceiling (`SATTimeSpaceTradeoff`):
    ((∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
        ¬ (D ^ 2 * c * (c + ε) < 2) ∧
        ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2) ∧
        ¬ (c ^ 2 < c + 1)) ∧
      PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0) ∧
    -- (2) Physical universal TM degree-5 step bound (`PhysicalTMUniversalSim`) vs BGW `T + 1`:
    ((∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (Z : V),
        PNP.PhysicalTMUniversalSim.wSimStepB Z ≤
          (1000000000000000000000000 : V) * power (Z + 2) 5) ∧
      (∀ {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat),
        (bgwTraceExtract M x T).length = T + 1)) ∧
    -- (3) Catalytic `TreeEval` block-check compression (`TreeEvalCatalyticSpace`):
    (∀ (p : BinaryMachine.Program) (S k d L q : Nat) (hk : 1 ≤ k)
      (cs : Fin (k ^ d + 1) → BinaryMachine.Config),
      (∀ j, (cs j).1 ≤ p.length) → (∀ j, SpaceBounded S (cs j)) →
      TreeEvalCatalyticSpace.IsPrimeModulus q →
      k * TreeEvalCatalyticSpace.blockSummaryBits p.length S < q →
      (TreeEvalCatalyticSpace.evalTree
        (TreeEvalCatalyticSpace.blockCheckTree p S k d L hk cs)).valid = true →
        AltWaypointCheck p S d k L (cs 0) (cs ⟨k ^ d, Nat.lt_succ_self _⟩) ∧
        stepPadSpace p S (k ^ d * L) (cs 0) =
          some (cs ⟨k ^ d, Nat.lt_succ_self _⟩)) ∧
    -- (4) Grand four-barrier synthesis (`GrandBarrierSynthesis`):
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
      (∀ (S : Nat → Nat), (∃ n₀ : Nat, ∀ n ≥ n₀, S n + 1 ≤ 2 ^ n) →
        PNP.NaturalProofsBarrier.UsefulAgainstBitSize
          (PNP.NaturalProofsBarrier.isFirstHardProp S) S) ∧
      (∀ {B S D_bound T_fast : Nat → Nat},
        PNP.EasyWitnessWilliamsBridge.AlgorithmicLowerBoundHypothesis B S D_bound T_fast → False)) := by
  have hgrand := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  refine ⟨⟨fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩,
   ⟨fun V _ _ Z => PNP.PhysicalTMUniversalSim.wSimStepB_le_pow5 Z,
    fun {_} M x T => bgwTraceExtract_length M x T⟩,
   fun p S k d L q hk cs hpc hsb hq hDq hval =>
     (PNP.TreeEvalCatalyticSpace.catalytic_treeEval_block_simulation
       p S k d L q hk cs hpc hsb hq hDq).2.1 hval,
   ⟨hgrand.1.1.1, fun S hS => (hgrand.2.1.2 S hS).1, hgrand.2.2.2.1⟩⟩

/-! ## Grand Four-Pillar Atlas Theorem -/

/-- **PPST (1983) Four-Pillar Grand Atlas (`ppst_1983_four_pillar_atlas`):**
simultaneously packages all four pillars of the Paul–Pippenger–Szemerédi–Trotter (FOCS 1983)
`DTIME(n) ⊊ NTIME(n)` formalization and its published repository bridges into a single
top-level theorem. -/
theorem ppst_1983_four_pillar_atlas [Entailment.Consistent Peano] :
    -- Pillar I: Valiant depth reduction + block-graph `Σ_4` game soundness/completeness.
    ((∀ {B d : Nat} (G : CompDAG B d) (r : Nat), B ≤ 2 ^ r → ∀ s ≤ r,
        ∃ (K : Finset (Fin B)) (ht : Fin B → Nat),
          K.card * (r - s + 1) ≤ s * (d * B) ∧ G.IsCutHeight K (2 ^ (r - s)) ht) ∧
      (∀ {k : Nat}, 1 ≤ k → ∀ (M : DetMultiTapeTM k) (x : Word) (b B : Nat)
        (hb : 1 ≤ b) (hB : 1 ≤ B) (sCut sAnc : Nat),
        (∃ J : Finset (Fin B), IsSegregator (blockCompGraphDAG M x hb B) J sCut sAnc) →
        (M.observe (M.run x (B * b)) = some true ↔
          SegregatorSigma4GameWins M x b B hb hB sCut sAnc))) ∧
    -- Pillar II: `logStar` divergence + alternation collapse + `Σ_4` speedup.
    ((∀ M : Nat, ∃ N₀ : Nat, ∀ n, N₀ ≤ n → M ≤ logStar n) ∧
      ((∀ L : Word → Bool, InNTIME id L → InDTIME id L) →
        ∀ (m : Nat) (L : Word → Bool), InSigmaTime m id L → InDTIME id L) ∧
      (∀ (S : HasPushdownSegregator), HasPPSTSigma4Machine S →
        ∀ {t u : Nat → Nat} {C₀ : Nat}, 1 ≤ C₀ → (∀ n, n ≤ t n) → (∀ n, n ≤ u n) →
        (∀ n, t n ≤ C₀ * (u n + 1) * max 1 (S.rate (t n))) →
        ∀ {L : Word → Bool}, InDTIME t L → InSigmaTime 4 u L)) ∧
    -- Pillar III: BGW trace soundness/completeness + `DTIME(n) ⊊ NTIME(n)` + superlinear sep.
    ((∀ {k : Nat} (M : DetMultiTapeTM k) (x : Word) (T : Nat),
        (∃ tr : BGWTrace k M.numStates, tr.length ≤ T + 1 ∧ bgwTraceValid M x tr = true) ↔
          M.observe (M.run x T) = some true) ∧
      (∀ (S : HasPushdownSegregator), S.rate = logStar →
        HasPPSTSigma4Machine S → HasLinearUniversalNTIME →
        TimeConstructible (fun n => n * max 1 (logStar n)) →
        (∀ L : Word → Bool, InDTIME id L → InNTIME id L) ∧
        (∃ L : Word → Bool, InNTIME id L ∧ ¬ InDTIME id L)) ∧
      (∀ (S : HasPushdownSegregator), HasPPSTSigma4Machine S → HasLinearUniversalNTIME →
        ∀ {t T : Nat → Nat} {C₀ : Nat}, 1 ≤ C₀ →
        (∀ n, n ≤ t n) → Monotone t →
        (∀ c : Nat, ∃ C ≥ 1, ∀ n, t (c * (n + 1)) ≤ C * (t n + 1)) →
        TimeConstructible T → (∀ n, n ≤ T n) →
        (∀ C : Nat, ∃ n₀ : Nat, ∀ n, n₀ ≤ n → C * (t n + 1) ≤ T n) →
        (∀ n, t (T n) ≤ C₀ * (n + 1) * max 1 (S.rate (t (T n)))) →
        (∀ L : Word → Bool, InDTIME t L → InNTIME t L) ∧
        (∃ L : Word → Bool, InNTIME t L ∧ ¬ InDTIME t L))) ∧
    -- Pillar IV: Published barrier and simulation bridges.
    (PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
      (∀ (V : Type) [ORingStructure V] [V↓[ℒₒᵣ] ⊧* Peano] (Z : V),
        PNP.PhysicalTMUniversalSim.wSimStepB Z ≤
          (1000000000000000000000000 : V) * power (Z + 2) 5) ∧
      PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle)) := by
  have hp1 := ppst_pillar1_dag_and_segregator_game
  have hp2 := ppst_pillar2_speedup_and_padding_collapse
  have hp3 := ppst_pillar3_bgw_diagonalization_and_separation
  have hp4 := ppst_pillar4_published_repo_bridges
  exact ⟨⟨hp1.1, hp1.2.2.2.2⟩,
   ⟨hp2.1, hp2.2.1, hp2.2.2.2.2⟩,
   ⟨hp3.1, hp3.2.2.1, hp3.2.2.2⟩,
   ⟨hp4.1.2, hp4.2.1.1, hp4.2.2.2.1⟩⟩

end LinearTimeDetVsNondetPPST83Atlas

end PNP
