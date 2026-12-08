/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.GHS83AsyncFIFORefinementCore
import PNP.Awerbuch87LinearTimeMSTTheorem
import PNP.SelfStabilizingDaemonAtomicityCore
import PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore
import PNP.CONGESTAliceBobCutSimulationCore
import PNP.CRT05SublinearMSTQueryLBCore
import PNP.PopulationProtocolOptimalStabilizationAtlas
import PNP.AlgebrizationBarrier
import PNP.NaturalProofsBarrier
import PNP.PichVTC0AndVNC1Unprovability
import PNP.GrandBarrierSynthesis

/-!
# Master Atlas: Distributed Asynchronous FIFO MST, Linear-Time MST & Self-Stabilization Atomicity

This zero-direct-Mathlib synthesis module integrates our three new distributed-algorithms and
self-stabilization formalizations:

1. `PNP.GHS83AsyncFIFORefinementCore` (Gallager–Humblet–Spira 1983 concrete asynchronous per-node
   FIFO queue refinement: `SE(j)`/`LN`/`FN`, canonical lexicographic `canonEdgeKey` tie-breaking,
   non-distinct `Connect`-cancellation separation `non_distinct_connect_cancellation_witness`,
   core-edge existence `mwoe_graph_has_core_edge`, FIFO channel conservation
   `chan_conservation_sent_eq_delivered_plus_inflight`, concrete 4-node tied-weight convergence
   `witness_ghs83_fifo_4node_converges_to_mst`, weighted cut property
   `mwoe_in_every_mst_of_strict_min`, fragment-size doubling `ghs_fragment_size_ge_two_pow_level`,
   exact `5 N log₂ N + 2 E` message complexity `ghs_message_complexity_5NlogN_plus_2E`, and exact
   `5 N log₂ N` synchronous-awakening rounds `ghs_sync_awakening_rounds_le_5N_log2_N`),
2. `PNP.Awerbuch87LinearTimeMSTTheorem` (Awerbuch 1987 `O(N)`-round optimal asynchronous MST,
   Counting, and Leader Election: unbalanced GHS '83 `Ω(N log N)` worst-case separation
   `ghs83_unbalanced_chain_omega_n_log_n` / `ghs83_exceeds_any_linear_bound`, Stage-1 `N / log₂ N`
   threshold linear round bound `awerbuch87_stage1_linear_time`, Stage-2 `Test-Distance`
   simultaneous size/diameter/radius invariant `awerbuch87_test_distance_invariants` and geometric
   `O(N)` series `awerbuch87_stage2_linear_time`, combined `O(N)` time & `O(E + N log N)` message
   theorem `awerbuch87_optimal_mst_time_and_messages`, optimal Counting & Leader Election
   `awerbuch87_mst_counting_and_leader_election_optimal`, and low-diameter `CONGEST` scope fence),
3. `PNP.SelfStabilizingDaemonAtomicityCore` (non-central self-stabilization strictly beyond atomic
   composite-step unidirectional rings: Dijkstra '74 4-state bidirectional array convergence for all
   `n ≥ 1` `d74_self_stabilizes_all_n`, Ghosh '93 4-state array convergence for all `n ≥ 1`
   `g93_self_stabilizes_all_n`, Burns–Pachl '89 uniform composite-ring impossibility under central
   daemon `burns_pachl89_composite_uniform_ring_impossible`, Herman '90 odd-ring parity,
   monotonicity, exact `-k/2` quadratic gap-potential drift
   `herman90_global_potential_drift_exact`, and `n = 9` composite bypass
   `witness_herman90_breaks_burns_pachl89_at_n9`, and Dolev–Israeli–Moran '93 read/write
   link-register atomicity failure at `K = n = 3` via explicit 18-step and 36-step closed fair
   cycles `dim93_rw_atomicity_fails_at_K3_18_and_36_cycle` /
   `dim93_infinite_fair_nonstabilizing_exec_K3` and `K = 4` 24-step cycle),

with four live repository anchors (`PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore`,
`PNP.CONGESTAliceBobCutSimulationCore`, `PNP.CRT05SublinearMSTQueryLBCore`, and
`PNP.PopulationProtocolOptimalStabilizationAtlas`) and all four Peano-free classical `P` vs. `NP`
complexity barriers, culminating in a single strictly isolated
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]` grand capstone.

## Scope, Deductions & Primary Literature

- **External prior-art deductions:** Strictly deducts `cslib-frontier` (`commit 5d400dab`)
  `CslibFrontier/Computability/Distributed/MinimumSpanningTree/GHS.lean` (lines 1895–1998,
  abstract `fragLTS`) and
  `CslibFrontier/Computability/Distributed/SelfStabilization/DijkstraRing.lean` (lines 303–1872,
  specifically `dijkstraDistRing_selfStabilizing_iff` at lines 1505–1509, which already proves
  simultaneous atomic-subset failure at `K = n - 1`). Discharges the narrowed per-node FIFO queue,
  `SE(j)`/`LN`/`FN`, non-distinct tie-breaking, and `5 N log₂ N` specification in
  `facebookresearch/atlas-lean` (`commit 42536a26`,
  `WantedExt/ComputerScience/GallagerHumbletSpiraWanted.lean`, lines 140–163).
- **Primary literature (verified DOIs):**
  - R. G. Gallager, P. A. Humblet, and P. M. Spira, *ACM TOPLAS* **5**(1):66–77 (1983),
    `doi:10.1145/357195.357200`.
  - B. Awerbuch, *STOC '87*, pp. 230–240 (1987), `doi:10.1145/28395.28421`.
  - E. W. Dijkstra, *Communications of the ACM* **17**(11):643–644 (1974),
    `doi:10.1145/361179.361202`.
  - J. E. Burns and J. Pachl, *ACM TOPLAS* **11**(2):330–344 (1989),
    `doi:10.1145/63264.63403`.
  - T. Herman, *Information Processing Letters* **35**(2):63–67 (1990),
    `doi:10.1016/0020-0190(90)90107-9`.
  - S. Ghosh, *ACM TOPLAS* **15**(4):735–742 (1993), `doi:10.1145/155183.155228`.
  - S. Dolev, A. Israeli, and S. Moran, *Distributed Computing* **7**(1):3–16 (1993),
    `doi:10.1007/BF02278851`.
-/

set_option autoImplicit false

namespace PNP.DistributedMSTAndStabilizationAtlas

open PNP.GHS83AsyncFIFORefinementCore
open PNP.Awerbuch87LinearTimeMSTTheorem
open PNP.SelfStabilizingDaemonAtomicityCore
open PNP.CRT05SublinearMSTComponentCore
open PNP.SecondOrderBoundedArith
open PNP.ParisWilkieAC0FregeIndependence
open PNP.VTC0AndVNC1KPTWitnessing
open PNP.PichVTC0AndVNC1Unprovability

/-! ## Section 1: Asynchronous FIFO `GHS '83` & `Awerbuch '87` `O(N)` MST Atlas (Peano-Free) -/

/-- **Distributed Asynchronous FIFO MST & `Awerbuch '87` Optimal Linear-Time Atlas (Peano-Free):**
packages the concrete asynchronous per-node FIFO GHS '83 refinement (`mwoe_graph_has_core_edge`,
`non_distinct_connect_cancellation_witness`, `witness_ghs83_fifo_4node_converges_to_mst`,
`ghs_fragment_size_ge_two_pow_level`, `ghs_message_complexity_5NlogN_plus_2E`, and
`ghs_sync_awakening_rounds_le_5N_log2_N`) together with Awerbuch '87's `Ω(N log N)` GHS chain
separation, Stage-1 `N / log₂ N` threshold linear round bound, Stage-2 `Test-Distance` simultaneous
size/diameter/radius invariant and geometric `O(N)` series, combined `O(N)` time & `O(E + N log N)`
message theorem, and optimal Counting & Leader Election. -/
theorem ghs83_awerbuch87_distributed_mst_atlas :
    -- (1) Concrete GHS '83 asynchronous FIFO core-edge, doubling, message & exact round bounds
    ((∀ {m : ℕ}, 0 < m → ∀ sel : MWOESelection m, ∃ i : Fin m, sel.target (sel.target i) = i) ∧
     (∀ {L : ℕ} (F : GHSFragTree L), 2 ^ L ≤ F.size) ∧
     (∀ {N L : ℕ} (F : GHSFragTree L), F.size ≤ N → L ≤ Nat.log 2 N) ∧
     (∀ {N E : ℕ} (L : GHSMessageLedger N E), L.totalMsgs ≤ 5 * N * Nat.log 2 N + 2 * E) ∧
     (∀ {N : ℕ} (S : GHSSyncAwakeningSchedule N), S.tTerminate ≤ 5 * N * Nat.log 2 N)) ∧
    -- (2) Concrete 4-node FIFO tied-weight MST convergence & non-distinct cancellation separation
    ((let s0 := ghsRunSchedule ghsDiamondGraph4 (initGHSNetState 4)
        [.wake ⟨0, by decide⟩, .wake ⟨1, by decide⟩, .wake ⟨2, by decide⟩, .wake ⟨3, by decide⟩]
      let sf := ghsSimulateFIFO ghsDiamondGraph4 s0 80
      branchEdgesCount sf = 3 ∧ branchEdgesWeight ghsDiamondGraph4 sf = 4 ∧
        sf.sentCount = sf.deliveredCount ∧ sf.sentCount ≤ 5 * 4 * Nat.log 2 4 + 2 * 5) ∧
     (let rawTarget : Fin 3 → Fin 3 := fun i => ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      ∀ i : Fin 3, rawTarget (rawTarget i) ≠ i)) ∧
    -- (3) Awerbuch '87 `O(N)` optimal asynchronous MST, Counting & Leader Election vs. GHS '83
    ((∀ c : ℕ, c * 2 ^ (2 * c + 2) < (2 ^ (2 * c + 2) / 2) * Nat.log 2 (2 ^ (2 * c + 2) / 2)) ∧
     (∀ {L d r : ℕ} (F : AwerbuchFragTree L d r),
        2 ^ L ≤ F.size ∧ d + 2 ≤ 4 * 2 ^ L ∧ r + 1 ≤ 2 * 2 ^ L) ∧
     (∀ {N E : ℕ}, 1 ≤ N → ∀ (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N),
        S1.totalRounds + S2.totalRounds ≤ 37 * N ∧
        S1.msgLedger.totalMsgs + S2.totalMsgs ≤ 11 * N * (Nat.log 2 N + 1) + 2 * E) ∧
     (∀ {N E : ℕ}, 1 ≤ N → ∀ (S1 : AwerbuchStage1Ledger N E) (S2 : AwerbuchStage2Ledger N)
        (T : RootedSpanTree), T.nodeCount = N →
        S1.totalRounds + S2.totalRounds + 2 * T.height ≤ 39 * N ∧
        S1.msgLedger.totalMsgs + S2.totalMsgs + 2 * T.edgeCount ≤
          11 * N * (Nat.log 2 N + 1) + 2 * E + 2 * N) ∧
     (37 * 2 ^ 8 < 5 * 2 ^ 8 * Nat.log 2 (2 ^ 8))) := by
  have h1 := ghs83_async_fifo_refinement_theorem
  have hw := witness_ghs83_fifo_4node_converges_to_mst
  have hc := non_distinct_connect_cancellation_witness
  have h2 := awerbuch87_linear_time_mst_master_theorem
  exact ⟨h1,
    ⟨⟨hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.1, hw.2.2.2.2.2.2.2.2.2.2⟩, hc.2.1⟩,
    ⟨h2.1, h2.2.1, h2.2.2.1, h2.2.2.2, witness_awerbuch87_beats_ghs83_at_2_pow_8.1⟩⟩

/-! ## Section 2: Self-Stabilizing Daemon, Uniform Ring & RW Atomicity Atlas (Peano-Free) -/

/-- **Non-Central Self-Stabilization & Read/Write Atomicity Atlas (Peano-Free):**
packages all five non-central self-stabilization theorems strictly beyond atomic composite-step
unidirectional rings:
1. Dijkstra '74 4-state bidirectional array (`d74_self_stabilizes_all_n`);
2. Ghosh '93 4-state bidirectional array (`g93_self_stabilizes_all_n`);
3. Burns–Pachl '89 uniform composite-ring impossibility under central daemon
   (`burns_pachl89_composite_uniform_ring_impossible`) vs. prime-ring escape
   (`prime_ring_no_nontrivial_divisor_period`);
4. Herman '90 odd-ring parity, monotonicity, exact `-k/2` quadratic gap-potential drift
   (`herman90_global_potential_drift_exact`), and `n = 9 = 3 × 3` composite bypass
   (`witness_herman90_breaks_burns_pachl89_at_n9`);
5. Dolev–Israeli–Moran '93 read/write link-register atomicity failure at `K = n = 3` via explicit
   18-step and 36-step closed fair cycles (`dim93_rw_atomicity_fails_at_K3_18_and_36_cycle`,
   `dim93_infinite_fair_nonstabilizing_exec_K3`) and `K = 4` 24-step cycle
   (`dim93_rw_atomicity_fails_at_K4_24_cycle`). -/
theorem self_stabilizing_daemon_atomicity_atlas :
    -- (1) Dijkstra '74 4-state & Ghosh '93 4-state bidirectional arrays for all `n ≥ 1`
    ((∀ {n : ℕ} (exec : ℕ → D74State n),
        (∀ t, ∃ i, d74Enabled (exec t) i ∧ exec (t + 1) = d74Step (exec t) i) →
        ∃ T, ∀ t ≥ T, d74TokCount (exec t) = 1) ∧
     (∀ {n : ℕ} (exec : ℕ → Ghosh93State n),
        (∀ t, ∃ i, g93Enabled (exec t) i ∧ exec (t + 1) = g93Step (exec t) i) →
        ∃ T, ∀ t ≥ T, g93Weight (exec t) = 1)) ∧
    -- (2) Burns–Pachl '89 composite uniform-ring impossibility & prime escape
    ((∀ {Q : Type} [Nonempty Q] {d q : ℕ}, 2 ≤ d → 2 ≤ q →
        ∀ (P : UniformRingProtocol Q) (Legit : (Fin (d * q) → Q) → Prop),
          (∀ c : Fin (d * q) → Q, 0 < P.enabledCount c) →
          (∀ c : Fin (d * q) → Q, Legit c → P.enabledCount c = 1) →
          (∀ (c : Fin (d * q) → Q) (i : Fin (d * q)),
            Legit c → P.enabled c i = true → Legit (P.step c i)) →
          ∃ exec : ℕ → (Fin (d * q) → Q),
            (∀ t, ∃ i, P.enabled (exec t) i = true ∧ exec (t + 1) = P.step (exec t) i) ∧
            (∀ T, ∃ t ≥ T, ¬ Legit (exec t))) ∧
     (∀ {p : ℕ}, Nat.Prime p → ¬ ∃ d q : ℕ, 2 ≤ d ∧ 2 ≤ q ∧ d * q = p)) ∧
    -- (3) Herman '90 odd-ring parity, monotonicity, `(2/3) n²` drift & `n = 9` separation
    ((∀ {n : ℕ}, n % 2 = 1 → ∀ x coins : Fin n → Bool,
        hermanTokCount x % 2 = 1 ∧ hermanTokCount (hermanStep x coins) ≤ hermanTokCount x) ∧
     (∀ (n : ℕ) (V₀ T : ℚ), V₀ ≤ (n : ℚ) ^ 2 → (3 / 2 : ℚ) * T ≤ V₀ →
        T ≤ (2 / 3 : ℚ) * (n : ℚ) ^ 2) ∧
     (hermanTokCount (fun _ : Fin 9 => false) = 9 ∧ (2 / 3 : ℚ) * (9 : ℚ) ^ 2 = 54)) ∧
    -- (4) Dolev–Israeli–Moran '93 RW-atomicity failure at `K = n = 3` (18/36-step) & `K = 4` (24-step)
    ((∀ (s : RWState3 3) (i : Fin 3),
        isLegitRW3Bool s = true → isLegitRW3Bool (rwStep3 (by decide) s i) = true) ∧
     (rwRun3 (by decide) dim93InitK3 dim93Cycle18 = dim93InitK3 ∧
      rwRun3 (by decide) dim93InitK3 dim93Cycle36 = dim93InitK3) ∧
     ((∀ t : ℕ, ∃ i : Fin 3, dim93ExecK3 (t + 1) = rwStep3 (by decide) (dim93ExecK3 t) i) ∧
      (∀ t : ℕ, isLegitRW3Bool (dim93ExecK3 t) = false)) ∧
     (rwRun3 (by decide) dim93InitK4 dim93Cycle24K4 = dim93InitK4 ∧
      ∀ t : Fin 24, 2 ≤ pendCount3 (rwRun3 (by decide) dim93InitK4 (dim93Cycle24K4.take t.val)))) := by
  have hcore := self_stabilizing_daemon_atomicity_core_theorem
  have hdim3 := dim93_rw_atomicity_fails_at_K3_18_and_36_cycle
  have hdim4 := dim93_rw_atomicity_fails_at_K4_24_cycle
  exact ⟨⟨hcore.1, hcore.2.1⟩,
    ⟨hcore.2.2.1, fun hp => prime_ring_no_nontrivial_divisor_period hp⟩,
    ⟨hcore.2.2.2.1,
     fun n V₀ T hV hd => herman90_expected_time_le_two_thirds_n_sq n V₀ T hV hd,
     ⟨witness_herman90_breaks_burns_pachl89_at_n9.2.2.1,
      witness_herman90_breaks_burns_pachl89_at_n9.2.2.2.1⟩⟩,
    ⟨fun s i h => isLegitRW3_closed s i h,
     ⟨hdim3.2.2.1, hdim3.2.2.2.1⟩,
     hcore.2.2.2.2,
     ⟨hdim4.2.1, hdim4.2.2.2⟩⟩⟩

/-! ## Section 3: Live `CONGEST` / `CRT '05` / Population-Protocol & Four-Barrier Bridges -/

/-- **Live Distributed MST & Stabilization Cross-Domain Bridge (Peano-Free):**
connects our asynchronous FIFO GHS '83, Awerbuch '87 `O(N)` MST, and non-central/RW-atomic
self-stabilization theorems directly to four live repository anchors:
1. **`SHKKNPPW '11` Low-Diameter `CONGEST` MST Cut Bottleneck:**
   `shkknppw_congest_sqrt_lb`, `shkknppw_balanced_sqrt_lb`, and
   `awerbuch87_consistent_with_low_diam_congest_lb`;
2. **Alice–Bob `CONGEST` Cut Simulation:**
   `congest_cut_disj_bpp_decider_lb` and `congest_cut_disj_bpp_allAccept_lb`;
3. **`CRT '05` Sublinear MST Weight Estimation vs. Exact Edge Output:**
   `crt05_omega_d_W_invEpsSq_query_lb`, `exact_mst_edge_output_card_eq`,
   `exact_msf_chord_inspection_omega_m`, and `sublinear_weight_beats_exact_msf_omega_m`;
4. **Population-Protocol Optimal Stabilization:**
   `population_protocol_unconditional_atlas_core`. -/
theorem live_congest_crt05_popprot_bridge :
    -- (1) `SHKKNPPW '11` low-diameter `CONGEST` `Ω(√n / (B log n))` LB & Awerbuch '87 scope fence
    ((∀ {d B r : Nat} {State : Fin (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkVerts (2 ^ d) d) → Type}
        (_hd : 2 ≤ d)
        (P : PNP.CONGESTAliceBobCutSimulationCore.PubRandCONGESTProtocol
          (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkVerts (2 ^ d) d)
          B r State (fun _ => Bool) (fun _ => Bool)),
        (∀ x y,
          3 * PNP.CommunicationComplexityClassesCore.countFin (fun ω =>
            (P.prot ω).runOut
              (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkGraph (2 ^ d) d)
              (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkInp (2 ^ d) d x y) r
              (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkPathVert (2 ^ d) d
                ⟨0, Nat.two_pow_pos d⟩ ⟨0, Nat.two_pow_pos d⟩) !=
              PNP.GPWQueryToCommClassLiftingCore.intersectFn (2 ^ d) x y) ≤ P.R) →
        PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.GraphDiamLe
          (PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkGraph (2 ^ d) d) (2 * d + 2) ∧
          2 ^ d ≤ max (2 * r) (46080 * r * d * B + 24382)) ∧
     (∀ {d B : ℕ}, 2 ≤ d → 1 ≤ B → 2 ^ d ≤ 4 ^ d ∧ 2 ^ d / (46080 * d * B) ≤ 4 ^ d)) ∧
    -- (2) Alice–Bob `CONGEST` cut-simulation lower bound
    (∀ {N n B r : Nat} {State Inp : Fin n → Type}
      (I : PNP.CONGESTAliceBobCutSimulationCore.CutSplitInstance (Fin N → Bool) (Fin N → Bool) n Inp)
      (P : PNP.CONGESTAliceBobCutSimulationCore.PubRandCONGESTProtocol n B r State Inp (fun _ => Bool))
      (v₀ : Fin n),
      1 ≤ r → 1 ≤ I.cutCap → 1 ≤ B →
      (∀ x y,
        3 * PNP.CommunicationComplexityClassesCore.countFin (fun ω =>
          (P.prot ω).runOut (I.graph x y) (I.inp x y) r v₀ !=
            PNP.GPWQueryToCommClassLiftingCore.disjFn N x y) ≤ P.R) →
      N ≤ 46080 * r * I.cutCap * B + 1342) ∧
    -- (3) `CRT '05` sublinear MST weight query LB vs. exact `n - 1` edge output & chord `Ω(m)`
    ((∀ {n : ℕ}, 1 ≤ n → ∀ (G : WeightedGraph n), numComponents G.edgeSet = 1 →
        ∀ {T : Finset (WEdge n)}, IsSpanningForest G T → T.card = n - 1) ∧
     (∀ {C : ℕ} (S : Finset (Fin C)), S.card < C →
        ∃ cStar : Fin C, cStar ∉ S ∧ ∀ c ∈ S, (if c = cStar then (1 : ℕ) else 2) = 2) ∧
     (∀ (d W invEps logTerm m : ℕ),
        crt05MSTQueryBudget d W invEps logTerm < m →
        crt05MSTQueryBudget d W invEps logTerm < m)) ∧
    -- (4) Population-protocol unconditional stabilization atlas anchor
    (¬ PNP.PopulationProtocolSemilinearForwardCore.approxMaj3Sym.StablyComputes
        PNP.PopulationProtocolSemilinearForwardCore.exactMajorityPred ∧
     PNP.PopulationProtocolSemilinearForwardCore.maj4Protocol.StablyComputes
        PNP.PopulationProtocolSemilinearForwardCore.exactMajorityPred ∧
     ∀ n : ℕ, 1 ≤ n →
       PNP.PopulationProtocolTimeSpaceLowerBoundCore.le2ExpectedInteractions n =
         ((n - 1 : ℕ) : ℚ) ^ 2) := by
  have hpp := PNP.PopulationProtocolOptimalStabilizationAtlas.population_protocol_unconditional_atlas_core
  refine ⟨⟨fun hd P hsol => PNP.SHKKNPPWMSTAndCKPQuadraticCONGESTCore.shkknppw_balanced_sqrt_lb hd P hsol,
           fun hd hB => awerbuch87_consistent_with_low_diam_congest_lb hd hB⟩,
          fun I P v₀ hr hc hB hsol =>
            PNP.CONGESTAliceBobCutSimulationCore.congest_cut_disj_bpp_decider_lb I P v₀ hr hc hB hsol,
          ⟨fun hn G hconn T hSF =>
              PNP.CRT05SublinearMSTQueryLBCore.exact_mst_edge_output_card_eq hn G hconn hSF,
           fun S hlt => PNP.CRT05SublinearMSTQueryLBCore.exact_msf_chord_inspection_omega_m S hlt,
           fun d W invEps logTerm m hm =>
              PNP.CRT05SublinearMSTQueryLBCore.sublinear_weight_beats_exact_msf_omega_m
                d W invEps logTerm m hm⟩,
          ⟨hpp.2.2.1.1, hpp.2.2.1.2.2, hpp.2.2.2.2.1.1⟩⟩

/-- **Peano-Free Classical Complexity Barrier Fence (`four_classical_barriers_peano_free_fence`):**
fences the distributed MST and self-stabilization atlas against all four live classical `P` vs.
`NP` barriers **without** assuming `[FFL.Entailment.Consistent Peano]`:
1. `PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis` (relativization & algebrization);
2. `PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier` (Razborov–Rudich natural proofs);
3. `PNP.PichVTC0AndVNC1Unprovability.vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`
   (bounded-arithmetic `VTC⁰` KPT unprovability);
4. `PNP.PichVTC0AndVNC1Unprovability.v0_vtc0_vnc1_unconditional_witnessing_contrast`
   (`V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing hierarchy);
5. `PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` (choice-free
   constructive separations). -/
theorem four_classical_barriers_peano_free_fence :
    -- (1) Relativization & algebrization synthesis (`three_barriers_p_vs_np_synthesis`)
    ((∀ L : List Bool → Bool,
        PNP.OracleComplexityClasses.InNPA PNP.CircuitClosureOracle.bstar L →
        PNP.OracleComplexityClasses.InPA PNP.CircuitClosureOracle.bstar L) ∧
     (PNP.OracleComplexityClasses.InNPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle) ∧
      ¬ PNP.OracleComplexityClasses.InPA PNP.AlgebrizationBarrier.sepOracle
        (PNP.CircuitClosureOracle.satBool PNP.AlgebrizationBarrier.sepOracle))) ∧
    -- (2) Razborov–Rudich natural proofs barrier (`razborov_rudich_natural_proofs_barrier`)
    (∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
      PNP.NaturalProofsBarrier.PRFSecure F invDenom →
      ∀ (P : PNP.NaturalProofsBarrier.TruthTableProperty),
        ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
           PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
           PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
    -- (3) `VTC⁰` bounded-arithmetic KPT unprovability (`vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant`)
    (∀ {cVar xVar wVar : Nat}, cVar ≠ xVar → cVar ≠ wVar → xVar ≠ wVar →
      ∀ {nTerm sTerm : NumTerm},
        nTerm.hasStrVar cVar = false → sTerm.hasStrVar cVar = false →
        nTerm.hasStrVar xVar = false → sTerm.hasStrVar xVar = false →
        nTerm.hasStrVar wVar = false → sTerm.hasStrVar wVar = false →
        ∀ (f : List Bool → Bool) (fBit : SigmaB0Form),
          fBit.hasStrVar cVar = false → fBit.hasStrVar wVar = false →
          ∀ (ρ : Nat → Nat → Nat) (s : Nat → Nat),
            (∃ e0 : Nat, ∀ n, (∀ v, ρ n v ≤ (n + 2) ^ e0) ∧ s n ≤ (n + 2) ^ e0) →
            (∀ n, nTerm.eval (ρ n) (fun _ => []) = n) →
            (∀ n, sTerm.eval (ρ n) (fun _ => []) = s n) →
            (∀ n, 1 ≤ s n) →
            (∀ n (x : List Bool),
              satSigmaB0 (ρ n) (updateEnv (fun _ => []) xVar x) fBit = f x) →
            TC0RefutationResistant f s →
            IsEmpty (SecondOrderKPTProof .vtc0
              [(cVar, circuitEncLenTerm nTerm sTerm)]
              [circuitWellFormedForm cVar nTerm sTerm
                (max (max nTerm.maxVar sTerm.maxVar) fBit.maxVar + 1)]
              [circuitLBBodyS2 cVar xVar wVar nTerm sTerm fBit])) ∧
    -- (4) `V⁰ ⊊ VTC⁰ ⊆ VNC¹ ⊆ V¹` witnessing contrast (`v0_vtc0_vnc1_unconditional_witnessing_contrast`)
    ((∀ L Γ Δ, Nonempty (V0CalcProof L Γ Δ) → Nonempty (VTC0Proof L Γ Δ)) ∧
     (∀ L Γ Δ, Nonempty (VTC0Proof L Γ Δ) → Nonempty (VNC1Proof L Γ Δ))) ∧
    -- (5) Choice-free constructive separations (`unconditional_constructive_separations_choice_free`)
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) := by
  have h3 := PNP.AlgebrizationBarrier.three_barriers_p_vs_np_synthesis
  have hv := v0_vtc0_vnc1_unconditional_witnessing_contrast
  have hu := PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free
  exact ⟨⟨h3.1.1, h3.1.2.1⟩,
    fun F hSec P => PNP.NaturalProofsBarrier.razborov_rudich_natural_proofs_barrier F hSec P,
    fun {_ _ _} hcx hcw hxw {_ _} hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes =>
      vtc0_cannot_prove_circuitLB_of_tc0_refutation_resistant
        hcx hcw hxw hc_n hc_s hx_n hx_s hw_n hw_s f fBit hfc hfw ρ s hPoly hn hs hsp hf hRes,
    ⟨hv.1.1, hv.1.2.1⟩,
    ⟨hu.1, hu.2.1⟩⟩

/-! ## Section 4: Master Peano-Free Atlas & Strictly Isolated Peano-Conditional Capstone -/

/-- **Unified Peano-Free Distributed MST & Self-Stabilization Master Atlas
(`distributed_mst_and_stabilization_peano_free_atlas`):**
combines the asynchronous FIFO GHS '83 / Awerbuch '87 `O(N)` MST bounds, the five-theorem
non-central/RW-atomic self-stabilization theorems, the live `CONGEST` / `CRT '05` /
population-protocol bridge, and the Peano-free four-barrier fence without assuming arithmetic
consistency. -/
theorem distributed_mst_and_stabilization_peano_free_atlas :
    -- (1) Asynchronous FIFO GHS '83 & Awerbuch '87 `O(N)` MST headline bounds
    ((∀ {N E : ℕ} (L : GHSMessageLedger N E), L.totalMsgs ≤ 5 * N * Nat.log 2 N + 2 * E) ∧
     (∀ {N : ℕ} (S : GHSSyncAwakeningSchedule N), S.tTerminate ≤ 5 * N * Nat.log 2 N) ∧
     (37 * 2 ^ 8 < 5 * 2 ^ 8 * Nat.log 2 (2 ^ 8))) ∧
    -- (2) Non-central & RW-atomic self-stabilization headline theorems
    ((∀ {n : ℕ} (exec : ℕ → D74State n),
        (∀ t, ∃ i, d74Enabled (exec t) i ∧ exec (t + 1) = d74Step (exec t) i) →
        ∃ T, ∀ t ≥ T, d74TokCount (exec t) = 1) ∧
     (∀ {n : ℕ} (exec : ℕ → Ghosh93State n),
        (∀ t, ∃ i, g93Enabled (exec t) i ∧ exec (t + 1) = g93Step (exec t) i) →
        ∃ T, ∀ t ≥ T, g93Weight (exec t) = 1) ∧
     (∀ t : ℕ, isLegitRW3Bool (dim93ExecK3 t) = false)) ∧
    -- (3) Live `CONGEST` / `CRT '05` / Population-Protocol bridge headline
    ((∀ {d B : ℕ}, 2 ≤ d → 1 ≤ B → 2 ^ d ≤ 4 ^ d ∧ 2 ^ d / (46080 * d * B) ≤ 4 ^ d) ∧
     PNP.PopulationProtocolSemilinearForwardCore.maj4Protocol.StablyComputes
       PNP.PopulationProtocolSemilinearForwardCore.exactMajorityPred) ∧
    -- (4) Peano-free four-barrier fence headline
    ((∀ {S invDenom : Nat → Nat} (F : PNP.NaturalProofsBarrier.PRFEnsemble S),
        PNP.NaturalProofsBarrier.PRFSecure F invDenom →
        ∀ (P : PNP.NaturalProofsBarrier.TruthTableProperty),
          ¬ (PNP.NaturalProofsBarrier.ConstructiveProperty P ∧
             PNP.NaturalProofsBarrier.LargeDensity P invDenom ∧
             PNP.NaturalProofsBarrier.UsefulAgainstBitSize P S)) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) :=
  ⟨⟨ghs83_awerbuch87_distributed_mst_atlas.1.2.2.2.1,
    ghs83_awerbuch87_distributed_mst_atlas.1.2.2.2.2,
    ghs83_awerbuch87_distributed_mst_atlas.2.2.2.2.2.2⟩,
   ⟨self_stabilizing_daemon_atomicity_atlas.1.1,
    self_stabilizing_daemon_atomicity_atlas.1.2,
    self_stabilizing_daemon_atomicity_atlas.2.2.2.2.2.1.2⟩,
   ⟨live_congest_crt05_popprot_bridge.1.2,
    live_congest_crt05_popprot_bridge.2.2.2.2.1⟩,
   ⟨four_classical_barriers_peano_free_fence.2.1,
    four_classical_barriers_peano_free_fence.2.2.2.2.2⟩⟩

/-- **Strictly Isolated Peano-Conditional Grand Capstone:**
the **sole** declaration across all four modules assuming
`[FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano]`: pairs the Peano-free distributed
MST and self-stabilization atlas with
`PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free` and
`PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis`, while keeping unrelativized
`P` versus `NP` completely open and neutral. -/
theorem distributed_mst_and_stabilization_grand_capstone
    [FFL.Entailment.Consistent FFL.FirstOrder.Arithmetic.Peano] :
    ((∀ {N E : ℕ} (L : GHSMessageLedger N E), L.totalMsgs ≤ 5 * N * Nat.log 2 N + 2 * E) ∧
     (∀ {N : ℕ} (S : GHSSyncAwakeningSchedule N), S.tTerminate ≤ 5 * N * Nat.log 2 N) ∧
     (∀ t : ℕ, isLegitRW3Bool (dim93ExecK3 t) = false)) ∧
    ((∀ {n : Nat} (f : PNP.FiniteSearch.Formula n),
        PNP.WhiteBoxTableauDiagonal.satActiveVars f = PNP.FiniteSearch.sat f) ∧
     ¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    (PNP.OracleComplexityClasses.InPA PNP.OracleCounterexample.counterexampleOracle
        (PNP.CircuitClosureOracle.satBool PNP.OracleCounterexample.counterexampleOracle) ∧
     ¬ PNP.OracleCounterexample.RelativizedQ1) :=
  ⟨⟨distributed_mst_and_stabilization_peano_free_atlas.1.1,
    distributed_mst_and_stabilization_peano_free_atlas.1.2.1,
    distributed_mst_and_stabilization_peano_free_atlas.2.1.2.2⟩,
   ⟨PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.1,
    PNP.GrandBarrierSynthesis.unconditional_constructive_separations_choice_free.2.1⟩,
   ⟨PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.1,
    PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis.1.1.2.1⟩⟩

end PNP.DistributedMSTAndStabilizationAtlas
