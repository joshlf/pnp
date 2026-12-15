/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Moore56SequentialMachineCore
import PNP.GM07SuccinctCellProbeCore
import PNP.IRT22AnonElectionModelCore
import PNP.EGWZ19SignalDetectionCore
import PNP.AlistarhEF25FactionGraphCore
import PNP.AlistarhEF25ValueContentionModelCore
import PNP.AlistarhEF25StepLowerBoundTheorem

/-!
# Leader Election Lower Bound with Bounded Value Contention Atlas (Alistarh–Ellen–Fedorov, 2025)

Unified public atlas for the complete formalization of:
- Dan Alistarh, Faith Ellen, and Alexander Fedorov,
  *An Almost-Logarithmic Lower Bound for Leader Election with Bounded Value Contention*,
  39th International Symposium on Distributed Computing (DISC 2025),
  LIPIcs Vol. 356, Art. 3, pp. 3:1–3:16, `https://doi.org/10.4230/LIPIcs.DISC.2025.3`.

## Contents

1. **Unified Package (`AlistarhEF25LeaderElectionPackage` & `alistarhEF25_leader_election_atlas`):**
   - Pure-`ℕ` exponential bounds (`(m + 1) ^ m < 3 * m ^ m`, `(a + b) ^ a ≤ 3 ^ b * a ^ a`),
     AM-GM, faction-graph independent-set lemma (`Theorem 5`: `3 * (N + |E⋆|) * α ≥ N ^ 2`),
     and exact pure-`ℕ` Turán's Theorem (`Theorem 3`).
   - Read/Write Weak Leader Election and Full Leader Election semantics, solo executions,
     prefix indistinguishability (`Lemmas 1–2`), and bounded value vs. write contention
     (`Definition 6`, `Q ≤ κ`, `Q ≤ |V|`, `1 ≤ Q` for `N ≥ 2`).
   - Round-by-round conflict faction graph construction, terminated-singleton swap
     (`[AlistarhEF25-E2]`), `Theorem 7` (`N ≤ (3 * (Q + T ^ 2)) ^ T` and repaired uniform
     base-2 `Nat.log 2` bound `[AlistarhEF25-E1]`), `Corollaries 9–11` (`[AlistarhEF25-E3]`, with
     `Corollary 8` excluded as an external randomized black box).
   - Cross-model bridges to `IRT22AnonElectionModelCore`, `Moore56SequentialMachineCore`, and
     `EGWZ19SignalDetectionCore`.
2. **Concrete Witnesses, Splitter Realization, and Errata Refutations (`Section 2`):**
   - Kernel-checked `decide` witnesses for pure-`ℕ` inequalities, `K_3` sharpness, Figure 1(a)
     faction graph, `[AlistarhEF25-E1]` counterexamples (`(4, 4)`, `(16, 8)`, `(64, 32)`, and
     `8 ^ 2 * 2 ^ 5 < 5 ^ 5` refuting `ln(ln 8) ≥ 1`), `[AlistarhEF25-E2]` fast-terminating
     splitter witness (`N = 3`), Moir–Anderson splitter `WeakLeaderElection` verification with
     `Q_door = 1 < κ_door = N`, and concrete `IRT22`/`Moore56`/`EGWZ19` bridge traces.
-/

set_option autoImplicit false

namespace PNP.AlistarhEF25LeaderElectionAtlas

open PNP.Moore56SequentialMachineCore
open PNP.GM07SuccinctCellProbeCore
open PNP.IRT22AnonElectionModelCore
open PNP.EGWZ19SignalDetectionCore
open PNP.AlistarhEF25FactionGraphCore
open PNP.AlistarhEF25ValueContentionModelCore
open PNP.AlistarhEF25ValueContentionModelCore.RWAlgo
open PNP.AlistarhEF25StepLowerBoundTheorem

/-! ## Section 1: Unified Theorem Package -/

section ClassicalPackage

open Classical

/-- Complete formal package bundling all theorems, pure-`ℕ` bounds, errata repairs
(`[AlistarhEF25-E1]`, `[AlistarhEF25-E2]`, `[AlistarhEF25-E3]`), and cross-model bridges for
Alistarh–Ellen–Fedorov (DISC 2025). -/
structure AlistarhEF25LeaderElectionPackage : Prop where
  -- Pure-`ℕ` exponential bounds (`(m + 1) ^ m < 3 * m ^ m` and `(a + b) ^ a ≤ 3 ^ b * a ^ a`)
  -- and discrete Finset AM-GM.
  pure_nat_exp_and_amgm :
    (∀ m : ℕ, (m + 1) ^ m < 3 * m ^ m) ∧
    (∀ a b : ℕ, (a + b) ^ a ≤ 3 ^ b * a ^ a) ∧
    (∀ {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → ℕ),
      s.card ^ s.card * ∏ x ∈ s, f x ≤ (∑ x ∈ s, f x) ^ s.card)
  -- Theorem 5 (faction-graph independent set bound: `3`-factor, `4`-factor, nonempty) and
  -- exact Turán's Theorem 3 in pure `ℕ`.
  turan_faction_and_exact :
    (∀ {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
        (G : FactionGraph V F),
      ∃ I : Finset V, G.IsIndepSet I ∧
        (Fintype.card V) ^ 2 ≤ 3 * (Fintype.card V + G.superEdges.card) * I.card) ∧
    (∀ {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
        (G : FactionGraph V F),
      ∃ I : Finset V, G.IsIndepSet I ∧
        (Fintype.card V) ^ 2 ≤ 4 * (Fintype.card V + G.superEdges.card) * I.card) ∧
    (∀ {V F : Type*} [Fintype V] [Fintype F] [DecidableEq V] [DecidableEq F]
        (G : FactionGraph V F),
      1 ≤ Fintype.card V →
      ∃ I : Finset V, G.IsIndepSet I ∧ I.Nonempty ∧
        (Fintype.card V) ^ 2 ≤ 3 * (Fintype.card V + G.superEdges.card) * I.card) ∧
    (∀ {V : Type*} [Fintype V] [DecidableEq V] (rel : V → V → Prop) [DecidableRel rel],
      (∀ u, ¬ rel u u) → (∀ u w, rel u w → rel w u) →
      ∃ I : Finset V, (∀ u ∈ I, ∀ w ∈ I, ¬ rel u w) ∧
        (Fintype.card V) ^ 2 ≤
          (Fintype.card V + ∑ v : V, ((Finset.univ : Finset V).filter (rel v)).card) * I.card)
  -- Prefix visibility, erasure, and Weak/Full Leader Election invariants (`Lemmas 1–2`).
  prefix_and_lemmas12 :
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) (E : List (Fin N)) (P' : Finset (Fin N)),
      IsClosedLW A E P' →
      (∀ p ∈ P', (execFromInit A (E.filter (· ∈ P'))).proc p = (execFromInit A E).proc p) ∧
      (LeaderElection A → P'.Nonempty → ∀ sched : ℕ → Fin N, IsFairFor P' sched →
        ∃ t : ℕ,
          (∀ p ∈ P',
            (decision A (execInfinite A (execFromInit A (E.filter (· ∈ P'))) sched t) p).isSome) ∧
          (P'.filter (fun p =>
            decision A (execInfinite A (execFromInit A (E.filter (· ∈ P'))) sched t) p =
              some .leader)).card = 1)) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V), LeaderElection A →
      ∀ (E : List (Fin N)) (parts : Finset (Finset (Fin N))),
      (∀ P₁ ∈ parts, ∀ P₂ ∈ parts, P₁ ≠ P₂ → Disjoint P₁ P₂) →
      (∀ P' ∈ parts, P'.Nonempty ∧ IsClosedLW A E P') →
      (parts.filter (fun P' => ∀ p ∈ P', (decision A (execFromInit A E) p).isSome)).card ≤ 1) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V), WeakLeaderElection A →
      ∀ (E : List (Fin N)) (P : Finset (Fin N)),
      (∀ p ∈ P, SoloIndist A E p) →
      (P.filter fun p => (decision A (execFromInit A E) p).isSome).card ≤ 1) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {t : ℕ} {P : Finset (Fin N)},
      GoodRoundSet A hW t P → (P.filter fun p => soloTermStep A hW p ≤ t).card ≤ 1)
  -- Bounded contention hierarchy (`Definition 6`): `Q ≤ κ`, `Q ≤ |V|`, and `1 ≤ Q` when `2 ≤ N`.
  contention_hierarchy :
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) [DecidableEq V] {κ : ℕ},
      HasBoundedWriteContention A κ → HasBoundedValueContention A κ) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) [Fintype V] [DecidableEq V] {C : ℕ},
      Fintype.card V ≤ C → HasBoundedValueContention A C) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) [DecidableEq V] {Q : ℕ},
      2 ≤ N → WeakLeaderElection A → HasBoundedValueContention A Q → 1 ≤ Q)
  -- Theorem 7 (`WeakLeaderElection` & `LeaderElection`): exponential bound, coupled `Nat.log 2`,
  -- and uniform repaired separated `Nat.clog 2` lower bound (`[AlistarhEF25-E1]`).
  theorem7_bounds :
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q : ℕ}, 2 ≤ N → HasBoundedValueContention A Q →
      ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
        N ≤ (3 * (Q + (soloTermStep A hW p) ^ 2)) ^ soloTermStep A hW p) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q : ℕ}, 2 ≤ N → HasBoundedValueContention A Q →
      ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
        Nat.log 2 N ≤ soloTermStep A hW p * Nat.clog 2 (3 * (Q + (Nat.log 2 N) ^ 2))) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q : ℕ}, 2 ≤ N → HasBoundedValueContention A Q →
      ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
        Nat.log 2 N ≤
          soloTermStep A hW p * (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N))) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hL : LeaderElection A)
        {Q : ℕ}, 2 ≤ N → HasBoundedValueContention A Q →
      ∃ p : Fin N, 1 ≤ soloTermStep A hL.toWeakLeaderElection p ∧
        Nat.log 2 N ≤
          soloTermStep A hL.toWeakLeaderElection p *
            (3 + Nat.clog 2 Q + 2 * Nat.clog 2 (Nat.log 2 N)))
  -- Corollaries 9–11 (excluding Corollary 8): polynomial contention for constant solo steps,
  -- `Ω(log N / log log N)` solo steps for polylog contention, and adaptive impossibility.
  corollaries_9_10_11 :
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q c : ℕ}, 2 ≤ N → HasBoundedValueContention A Q →
      (∀ p : Fin N, soloTermStep A hW p ≤ c) → N ≤ (3 * (c ^ 2 + 1)) ^ c * Q ^ c) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {κ c : ℕ}, 2 ≤ N → HasBoundedWriteContention A κ →
      (∀ p : Fin N, soloTermStep A hW p ≤ c) → N ≤ (3 * (c ^ 2 + 1)) ^ c * κ ^ c) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V]
        (A : RWAlgo N R S V) [Fintype V] (hW : WeakLeaderElection A) {c : ℕ},
      2 ≤ N → (∀ p : Fin N, soloTermStep A hW p ≤ c) →
      N ≤ (3 * (c ^ 2 + 1)) ^ c * (Fintype.card V) ^ c) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q C d : ℕ}, 2 ≤ N → HasBoundedValueContention A Q → Q ≤ C * (Nat.clog 2 N) ^ d →
      ∃ p : Fin N, 1 ≤ soloTermStep A hW p ∧
        Nat.log 2 N ≤ soloTermStep A hW p *
          (3 + Nat.clog 2 C + (d + 2) * Nat.clog 2 (Nat.clog 2 N))) ∧
    (∀ {N R : ℕ} {S V : Type} [DecidableEq V] (A : RWAlgo N R S V) (hW : WeakLeaderElection A)
        {Q : ℕ} (f : ℕ → ℕ), 2 ≤ N → HasBoundedValueContention A Q →
      (3 * (f 1 ^ 2 + 1)) ^ f 1 * Q ^ f 1 < N → ¬ (∀ p : Fin N, soloTermStep A hW p ≤ f 1))
  -- Exact semantic bridges to `IRT22AnonElectionModelCore`, `Moore56SequentialMachineCore`,
  -- and `EGWZ19SignalDetectionCore`.
  cross_model_bridges :
    (∀ {N R : ℕ} {S V : Type} (A : AnonRWAlgo R S V) (sched : ℕ → Fin N) (t : ℕ),
      execInfinite (ofAnonRWAlgo N A) (initCfg (ofAnonRWAlgo N A)) sched t =
        execRW A (idMemPerms N R) sched t) ∧
    (∀ {N R : ℕ} {S V : Type} (A : AnonRWAlgo R S V),
      RWSolvesAnonMemNonMandatoryDElection N 1 A → WeakLeaderElection (ofAnonRWAlgo N A)) ∧
    (∀ {N R : ℕ} {S V : Type} (A : RWAlgo N R S V) (cfg : SysCfg N R S V) (E : List (Fin N)),
      A.toMooreMach.run cfg E = execList A cfg E) ∧
    (∀ {n : ℕ} {S V : Type} (A : RWAlgo (n + 1) 1 S V) (α : Schedule n),
      let cfg := execList A (initCfg A) (α.map procToFin)
      let C := A.toSignalDetectionSys.exec A.toSignalDetectionSys.initConfig α
      C.bb = cfg.mem 0 ∧ C.sigState = cfg.proc 0 ∧
        (∀ i : Fin n, C.readerState i = cfg.proc i.succ))

/-- **Master Atlas Witness:** Constructive witness of `AlistarhEF25LeaderElectionPackage`. -/
theorem alistarhEF25_leader_election_atlas : AlistarhEF25LeaderElectionPackage where
  pure_nat_exp_and_amgm :=
    ⟨succ_pow_lt_three_mul_pow, add_pow_le_three_pow_mul_pow,
      fun s f => finset_am_gm_nat s f⟩
  turan_faction_and_exact :=
    ⟨fun G => FactionGraph.turan_faction_graph_indep_set G,
      fun G => FactionGraph.turan_faction_graph_indep_set_four G,
      fun G hN => FactionGraph.turan_faction_graph_nonempty_indep G hN,
      @turan_graph_indep_set⟩
  prefix_and_lemmas12 :=
    ⟨lemma1_erase_closed_subset,
      lemma2_partition_at_most_one_terminated,
      weakLE_at_most_one_terminated_of_soloIndist,
      @goodRoundSet_at_most_one_terminated⟩
  contention_hierarchy :=
    ⟨@writeContention_le_valueContention,
      @valueContention_le_domain_card,
      @valueContention_pos_of_weakLE⟩
  theorem7_bounds :=
    ⟨@theorem7_solo_step_pow_bound,
      @theorem7_nat_log_lower_bound,
      @theorem7_separated_clog_lower_bound,
      @theorem7_leader_election_clog_lower_bound⟩
  corollaries_9_10_11 :=
    ⟨@corollary9_const_solo_poly_contention,
      @corollary9_const_solo_write_contention,
      @corollary9_const_solo_domain_card,
      @corollary10_polylog_contention_log_loglog_lb,
      @corollary11_adaptive_impossibility⟩
  cross_model_bridges :=
    ⟨ofAnonRWAlgo_execInfinite_eq_execRW,
      fun {_ _ _ _ _} hsol => ofAnonRWAlgo_weakLE_of_nonMandatory hsol,
      toMooreMach_run_eq_execList,
      fun A α => toSignalDetectionSys_exec_eq A α⟩

end ClassicalPackage

/-! ## Section 2: Concrete Witnesses, Moir–Anderson Splitter, and Errata Refutations -/

/-- Pure-`ℕ` inequality check (`(m + 1) ^ m < 3 * m ^ m` for `m ≤ 4`), `(a + b) ^ a ≤ 3 ^ b * a ^ a`
check, and `K_3` sharpness (`(N + |E⋆|) * α = (3 + 3) * 1 = 6 < 9 = N ^ 2` when the constant factor
`3` is replaced by `1`, while `3 * 6 * 1 = 18 ≥ 9`). -/
theorem witness_pure_nat_ineq_and_K3_sharpness :
    (0 + 1) ^ 0 < 3 * 0 ^ 0 ∧
    (1 + 1) ^ 1 < 3 * 1 ^ 1 ∧
    (2 + 1) ^ 2 < 3 * 2 ^ 2 ∧
    (3 + 1) ^ 3 < 3 * 3 ^ 3 ∧
    (4 + 1) ^ 4 < 3 * 4 ^ 4 ∧
    (2 + 3) ^ 2 ≤ 3 ^ 3 * 2 ^ 2 ∧
    (3 + 3) * 1 < 3 ^ 2 ∧
    3 ^ 2 ≤ 3 * (3 + 3) * 1 := by
  decide

/-- Concrete Figure 1(a) faction graph (`V = Fin 7`, `F = Fin 3`, `|E⋆| = 3`):
factions `{0, 1} ↦ 0`, `{2, 3, 4} ↦ 1`, `{5, 6} ↦ 2`, super-edges `{(0, 1), (0, 2), (2, 2)}`. -/
def fig1aFactionGraph : FactionGraph (Fin 7) (Fin 3) where
  factionOf v :=
    if v.val < 2 then 0
    else if v.val < 5 then 1
    else 2
  superEdges := {(0, 1), (0, 2), (2, 2)}
  no_self_faction := by decide

/-- Kernel-checked verification on `fig1aFactionGraph`: `I = {1, 3, 5}` is an independent set
of size `3`, satisfying `7 ^ 2 = 49 ≤ 90 = 3 * (7 + 3) * 3` (Theorem 5). -/
theorem witness_fig1a_faction_graph :
    fig1aFactionGraph.superEdges.card = 3 ∧
    fig1aFactionGraph.IsIndepSet {1, 3, 5} ∧
    7 ^ 2 ≤ 3 * (7 + fig1aFactionGraph.superEdges.card) * 3 := by
  decide

/-- **`[AlistarhEF25-E1]` Literal `L670` Inequality Refutations (Pure `ℕ`):**
Verifies all concrete counterexamples breaking the literal paper claim
`log N / (log Q + log log N) ≥ 1`:
- `(N = 4, Q = 4)`: `log₂ 4 = 2 < 2 + 1 = log₂ 4 + log₂ (log₂ 4)` (`2 / 3 < 1`).
- `(N = 16, Q = 8)`: `log₂ 16 = 4 < 3 + 2 = log₂ 8 + log₂ (log₂ 16)` (`4 / 5 < 1`).
- `(N = 64, Q = 32)`: `log₂ 64 = 6 < 5 + 2 = log₂ 32 + log₂ (log₂ 64)` (`6 / 7 < 1`).
- `(N = 8, Q = 1)` for `ln`: `8 ^ 2 * 2 ^ 5 = 2048 < 3125 = 5 ^ 5`, showing `8 < (5/2) ^ (5/2) < e ^ e`,
  so `ln 1 + ln (ln 8) < 1` even though `N ≥ 4` and `Q ≥ 1`. -/
theorem witness_erratum_E1_L670_refutations :
    Nat.log 2 4 < Nat.log 2 4 + Nat.log 2 (Nat.log 2 4) ∧
    Nat.log 2 16 < Nat.log 2 8 + Nat.log 2 (Nat.log 2 16) ∧
    Nat.log 2 64 < Nat.log 2 32 + Nat.log 2 (Nat.log 2 64) ∧
    8 ^ 2 * 2 ^ 5 < 5 ^ 5 ∧
    Nat.log 2 4 ≤ 1 * (3 + Nat.clog 2 4 + 2 * Nat.clog 2 (Nat.log 2 4)) ∧
    Nat.log 2 64 ≤ 1 * (3 + Nat.clog 2 32 + 2 * Nat.clog 2 (Nat.log 2 64)) := by
  decide

/-- Moir–Anderson 2-register Splitter algorithm (`last` at reg `0`, `door` at reg `1`, encoded in
`Option (Option (Fin N))` where `none` denotes closed door/empty `last`, `some none` denotes open
door, and `some (some p)` denotes process identifier `p`). -/
def splitterAlgo (N : ℕ) : RWAlgo N 2 ℕ (Option (Option (Fin N))) where
  initState _ := 0
  initVal _ := none
  step p s :=
    match s with
    | 0 => .memOp 0 (.write (some (some p))) (fun _ => 1)
    | 1 => .memOp 1 .read (fun out => match out with
        | .readVal v => if v == none then 2 else 5
        | .writeAck => 5)
    | 2 => .memOp 1 (.write (some none)) (fun _ => 3)
    | 3 => .memOp 0 .read (fun out => match out with
        | .readVal v => if v == some (some p) then 4 else 5
        | .writeAck => 5)
    | 4 => .done .leader
    | _ => .done .notLeader

/-- Fast-terminating 3-process Splitter variant (`[AlistarhEF25-E2]` witness): process `0` runs the
4-step splitter (`soloTermStep = 4`), while processes `1, 2` insert two `.localStep` pads at states
`10, 11` (`soloTermStep = 6`), causing `{0}` to terminate by round `4` while `1, 2` remain active. -/
def fastZeroSplitterAlgo : RWAlgo 3 2 ℕ (Option (Option (Fin 3))) where
  initState _ := 0
  initVal _ := none
  step p s :=
    if p.val = 0 then (splitterAlgo 3).step p s
    else
      match s with
      | 0 => .memOp 0 (.write (some (some p))) (fun _ => 10)
      | 10 => .localStep 11
      | 11 => .localStep 1
      | _ => (splitterAlgo 3).step p s

-- Closed configuration invariant for `splitterAlgo N`.
private def splitterInv (N : ℕ) (cfg : SysCfg N 2 ℕ (Option (Option (Fin N)))) : Prop :=
  (cfg.mem 1 = none ∨ cfg.mem 1 = some none) ∧
  (cfg.mem 1 = none → ∀ q : Fin N, cfg.proc q ≤ 2) ∧
  (∀ q : Fin N, cfg.proc q ≤ 5) ∧
  (∀ p : Fin N, cfg.proc p = 4 →
    ∀ q : Fin N, q ≠ p →
      cfg.proc q ≠ 4 ∧
        ((cfg.proc q = 2 ∨ cfg.proc q = 3) → cfg.mem 0 ≠ some (some q)))

-- Exact single-step transition table for `splitterAlgo N`.
private theorem splitter_step_char (N : ℕ)
    (cfg : SysCfg N 2 ℕ (Option (Option (Fin N)))) (r : Fin N) :
    (cfg.proc r = 0 →
      (stepCfg (splitterAlgo N) cfg r).proc r = 1 ∧
      (stepCfg (splitterAlgo N) cfg r).mem 0 = some (some r) ∧
      (stepCfg (splitterAlgo N) cfg r).mem 1 = cfg.mem 1) ∧
    (cfg.proc r = 1 →
      (stepCfg (splitterAlgo N) cfg r).proc r = (if cfg.mem 1 == none then 2 else 5) ∧
      (stepCfg (splitterAlgo N) cfg r).mem 0 = cfg.mem 0 ∧
      (stepCfg (splitterAlgo N) cfg r).mem 1 = cfg.mem 1) ∧
    (cfg.proc r = 2 →
      (stepCfg (splitterAlgo N) cfg r).proc r = 3 ∧
      (stepCfg (splitterAlgo N) cfg r).mem 0 = cfg.mem 0 ∧
      (stepCfg (splitterAlgo N) cfg r).mem 1 = some none) ∧
    (cfg.proc r = 3 →
      (stepCfg (splitterAlgo N) cfg r).proc r = (if cfg.mem 0 == some (some r) then 4 else 5) ∧
      (stepCfg (splitterAlgo N) cfg r).mem 0 = cfg.mem 0 ∧
      (stepCfg (splitterAlgo N) cfg r).mem 1 = cfg.mem 1) ∧
    (4 ≤ cfg.proc r → stepCfg (splitterAlgo N) cfg r = cfg) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h
    simp [stepCfg, splitterAlgo, h, applyRW, Function.update_self]
  · intro h
    simp [stepCfg, splitterAlgo, h, applyRW, Function.update_self]
  · intro h
    simp [stepCfg, splitterAlgo, h, applyRW, Function.update_self]
  · intro h
    simp [stepCfg, splitterAlgo, h, applyRW, Function.update_self]
  · intro h
    unfold stepCfg splitterAlgo
    rcases hs : cfg.proc r with _ | _ | _ | _ | _ | _ <;> simp_all

-- `splitterAlgo N` satisfies `WeakLeaderElection` for every process count `N`.
private theorem splitterAlgo_weakLE (N : ℕ) : WeakLeaderElection (splitterAlgo N) := by
  have hinv : ∀ E : List (Fin N), splitterInv N (execFromInit (splitterAlgo N) E) := by
    intro E
    induction E using List.reverseRecOn with
    | nil =>
        refine ⟨Or.inl rfl, fun _ _ => Nat.zero_le 2, fun _ => Nat.zero_le 5, fun p hp => by
          change (0 : ℕ) = 4 at hp; omega⟩
    | append_singleton E r ih =>
        have hstep :
            execFromInit (splitterAlgo N) (E ++ [r]) =
              stepCfg (splitterAlgo N) (execFromInit (splitterAlgo N) E) r := by
          simp [execFromInit, execList_append]
        rw [hstep]
        set cfg := execFromInit (splitterAlgo N) E
        rcases ih with ⟨hd_vals, hd_none, hle5, hwin⟩
        obtain ⟨s0, s1, s2, s3, s4⟩ := splitter_step_char N cfg r
        rcases hst : cfg.proc r with _ | _ | _ | _ | _ | n
        · obtain ⟨hp, hm0, hm1⟩ := s0 hst
          refine ⟨by rw [hm1]; exact hd_vals, ?_, fun q => ?_, fun p hpp q hqp => ?_⟩
          · intro hdoor q
            rw [hm1] at hdoor
            by_cases hqr : q = r
            · subst hqr; omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hd_none hdoor q
          · by_cases hqr : q = r
            · subst hqr; omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hle5 q
          · have hpr : p ≠ r := by
              intro h; subst h; rw [hp] at hpp; omega
            rw [stepCfg_proc_ne (splitterAlgo N) cfg hpr] at hpp
            by_cases hqr : q = r
            · subst hqr
              rw [hp]
              exact ⟨by omega, fun h23 => by rcases h23 with h | h <;> omega⟩
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]
              have hq_old := hwin p hpp q hqp
              refine ⟨hq_old.1, fun h23 heq => ?_⟩
              rw [hm0] at heq
              exact hqr (Option.some.inj (Option.some.inj heq)).symm
        · obtain ⟨hp, hm0, hm1⟩ := s1 hst
          refine ⟨by rw [hm1]; exact hd_vals, ?_, fun q => ?_, fun p hpp q hqp => ?_⟩
          · intro hdoor q
            rw [hm1] at hdoor
            by_cases hqr : q = r
            · subst hqr
              simp only [hdoor, beq_self_eq_true, ↓reduceIte] at hp
              omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hd_none hdoor q
          · by_cases hqr : q = r
            · subst hqr; split_ifs at hp <;> omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hle5 q
          · have hpr : p ≠ r := by
              intro h; subst h; split_ifs at hp <;> omega
            rw [stepCfg_proc_ne (splitterAlgo N) cfg hpr] at hpp
            by_cases hqr : q = r
            · subst hqr
              have hp_not_none : cfg.mem 1 ≠ none := by
                intro h0; have := hd_none h0 p; omega
              have hd_is : cfg.mem 1 = some none := by
                rcases hd_vals with h | h
                · exact absurd h hp_not_none
                · exact h
              have hq5 : (stepCfg (splitterAlgo N) cfg q).proc q = 5 := by
                simp [hp, hd_is]
              rw [hq5]
              exact ⟨by omega, fun h23 => by rcases h23 with h | h <;> omega⟩
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr, hm0]
              exact hwin p hpp q hqp
        · obtain ⟨hp, hm0, hm1⟩ := s2 hst
          refine ⟨Or.inr hm1, ?_, fun q => ?_, fun p hpp q hqp => ?_⟩
          · intro hdoor _
            rw [hm1] at hdoor
            cases hdoor
          · by_cases hqr : q = r
            · subst hqr; omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hle5 q
          · have hpr : p ≠ r := by
              intro h; subst h; omega
            rw [stepCfg_proc_ne (splitterAlgo N) cfg hpr] at hpp
            by_cases hqr : q = r
            · subst hqr
              rw [hp, hm0]
              have hq_old := hwin p hpp q hqp
              exact ⟨by omega, fun _ => hq_old.2 (Or.inl hst)⟩
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr, hm0]
              exact hwin p hpp q hqp
        · obtain ⟨hp, hm0, hm1⟩ := s3 hst
          refine ⟨by rw [hm1]; exact hd_vals, fun hdoor q => ?_, fun q => ?_,
              fun p hpp q hqp => ?_⟩
          · rw [hm1] at hdoor
            have hbad := hd_none hdoor r
            omega
          · by_cases hqr : q = r
            · subst hqr; split_ifs at hp <;> omega
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr]; exact hle5 q
          · by_cases hpr : p = r
            · subst hpr
              rw [stepCfg_proc_ne (splitterAlgo N) cfg hqp, hm0]
              have hm0_eq : cfg.mem 0 = some (some p) := by
                by_contra hne
                have hbeq : (cfg.mem 0 == some (some p)) = false := beq_false_of_ne hne
                simp [hbeq] at hp
                omega
              have h_no_win : cfg.proc q ≠ 4 := by
                intro hq4
                exact (hwin q hq4 p (Ne.symm hqp)).2 (Or.inr hst) hm0_eq
              refine ⟨h_no_win, fun _ heq => ?_⟩
              rw [hm0_eq] at heq
              exact hqp (Option.some.inj (Option.some.inj heq)).symm
            · rw [stepCfg_proc_ne (splitterAlgo N) cfg hpr] at hpp
              by_cases hqr : q = r
              · subst hqr
                have hq_old := hwin p hpp q hqp
                have hne_m0 : cfg.mem 0 ≠ some (some q) := hq_old.2 (Or.inr hst)
                have hbeq : (cfg.mem 0 == some (some q)) = false := beq_false_of_ne hne_m0
                have hq5 : (stepCfg (splitterAlgo N) cfg q).proc q = 5 := by
                  simp [hp, hbeq]
                rw [hq5]
                exact ⟨by omega, fun h23 => by rcases h23 with h | h <;> omega⟩
              · rw [stepCfg_proc_ne (splitterAlgo N) cfg hqr, hm0]
                exact hwin p hpp q hqp
        · have hcfg : stepCfg (splitterAlgo N) cfg r = cfg := s4 (by omega)
          rw [hcfg]
          exact ⟨hd_vals, hd_none, hle5, hwin⟩
        · have hcfg : stepCfg (splitterAlgo N) cfg r = cfg := s4 (by omega)
          rw [hcfg]
          exact ⟨hd_vals, hd_none, hle5, hwin⟩
  refine ⟨?_, ?_⟩
  · intro E
    by_contra hgt
    have hinvE := hinv E
    set S := Finset.univ.filter (fun p : Fin N =>
      decision (splitterAlgo N) (execFromInit (splitterAlgo N) E) p = some .leader)
    have hgt' : 1 < S.card := by omega
    obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.mp hgt'
    rw [Finset.mem_filter] at hp hq
    have hdec_eq4 : ∀ x : Fin N,
        decision (splitterAlgo N) (execFromInit (splitterAlgo N) E) x = some .leader →
          (execFromInit (splitterAlgo N) E).proc x = 4 := by
      intro x hx
      unfold decision at hx
      rcases hst : (execFromInit (splitterAlgo N) E).proc x with _ | _ | _ | _ | _ | _ <;>
        (try rw [hst] at hx) <;> simp [splitterAlgo, RWAction.decision?] at hx
    have hp4 := hdec_eq4 p hp.2
    have hq4 := hdec_eq4 q hq.2
    exact (hinvE.2.2.2 p hp4 q (Ne.symm hpq)).1 hq4
  · intro p
    refine ⟨4, ?_⟩
    have s0 : (soloCfg (splitterAlgo N) p 0).proc p = 0 := rfl
    have s0_m1 : (soloCfg (splitterAlgo N) p 0).mem 1 = none := rfl
    obtain ⟨c0, _, _, _, _⟩ := splitter_step_char N (soloCfg (splitterAlgo N) p 0) p
    have h1 : (soloCfg (splitterAlgo N) p 1).proc p = 1 ∧
        (soloCfg (splitterAlgo N) p 1).mem 0 = some (some p) ∧
        (soloCfg (splitterAlgo N) p 1).mem 1 = none := by
      have hm := c0 s0
      rw [← soloCfg_succ, s0_m1] at hm
      exact hm
    obtain ⟨_, c1, _, _, _⟩ := splitter_step_char N (soloCfg (splitterAlgo N) p 1) p
    have h2 : (soloCfg (splitterAlgo N) p 2).proc p = 2 ∧
        (soloCfg (splitterAlgo N) p 2).mem 0 = some (some p) := by
      have hm := c1 h1.1
      rw [← soloCfg_succ, h1.2.2, h1.2.1] at hm
      simp only [beq_self_eq_true, ↓reduceIte] at hm
      exact ⟨hm.1, hm.2.1⟩
    obtain ⟨_, _, c2, _, _⟩ := splitter_step_char N (soloCfg (splitterAlgo N) p 2) p
    have h3 : (soloCfg (splitterAlgo N) p 3).proc p = 3 ∧
        (soloCfg (splitterAlgo N) p 3).mem 0 = some (some p) := by
      have hm := c2 h2.1
      rw [← soloCfg_succ, h2.2] at hm
      exact ⟨hm.1, hm.2.1⟩
    obtain ⟨_, _, _, c3, _⟩ := splitter_step_char N (soloCfg (splitterAlgo N) p 3) p
    have h4 : (soloCfg (splitterAlgo N) p 4).proc p = 4 := by
      have hm := c3 h3.1
      rw [← soloCfg_succ, h3.2] at hm
      simp only [beq_self_eq_true, ↓reduceIte] at hm
      exact hm.1
    change ((splitterAlgo N).step p ((soloCfg (splitterAlgo N) p 4).proc p)).decision? =
      some .leader
    rw [h4]
    rfl

/-- **Moir–Anderson Splitter `WeakLeaderElection` & Door-Register Value vs. Write Contention:**
For `N ≥ 2`, `splitterAlgo N` solves `WeakLeaderElection`, and on register `1` (`door`), every
reachable configuration has at most `1` distinct poised write value (`some none`), strictly
separating value contention `1 < κ = N` for `N ≥ 2`. -/
theorem witness_splitter_weakLE_and_door_Q1 (N : ℕ) :
    WeakLeaderElection (splitterAlgo N) ∧
    (∀ E : List (Fin N), (poisedWriteValues (splitterAlgo N) (execFromInit (splitterAlgo N) E)
      1).card ≤ 1) := by
  refine ⟨splitterAlgo_weakLE N, fun E => ?_⟩
  set cfg := execFromInit (splitterAlgo N) E
  have hsub : poisedWriteValues (splitterAlgo N) cfg 1 ⊆ {some none} := by
    intro v hv
    rw [mem_poisedWriteValues] at hv
    obtain ⟨p, hp⟩ := hv
    unfold poisedWriteVal splitterAlgo at hp
    rcases hst : cfg.proc p with _ | _ | _ | _ | _ | _ <;> simp [hst] at hp
    rw [← hp]
    exact Finset.mem_singleton_self _
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- **Concrete `[AlistarhEF25-E2]` Terminated-Singleton Swap Witness (`fastZeroSplitterAlgo`):**
In `fastZeroSplitterAlgo` on `N = 3` processes, process `0` has already reached `.leader` at
solo step `4`, whereas processes `1` and `2` are still active at round `4` (not terminating until
step `6`), demonstrating why `{0}` in `P_4` must be swapped for `{1}` or `{2}` when shrinking `P_t`. -/
theorem witness_erratum_E2_fastZero_splitter :
    decision fastZeroSplitterAlgo (soloCfg fastZeroSplitterAlgo ⟨0, by omega⟩ 4) ⟨0, by omega⟩ =
      some .leader ∧
    decision fastZeroSplitterAlgo (soloCfg fastZeroSplitterAlgo ⟨1, by omega⟩ 4) ⟨1, by omega⟩ =
      none ∧
    decision fastZeroSplitterAlgo (soloCfg fastZeroSplitterAlgo ⟨2, by omega⟩ 4) ⟨2, by omega⟩ =
      none ∧
    decision fastZeroSplitterAlgo (soloCfg fastZeroSplitterAlgo ⟨1, by omega⟩ 6) ⟨1, by omega⟩ =
      some .leader ∧
    decision fastZeroSplitterAlgo (soloCfg fastZeroSplitterAlgo ⟨2, by omega⟩ 6) ⟨2, by omega⟩ =
      some .leader := by
  simp [decision, soloCfg, soloPrefix, List.replicate, execFromInit, execList, stepCfg, initCfg,
    fastZeroSplitterAlgo, splitterAlgo, applyRW, RWAction.decision?]

/-- Concrete kernel-checked bridge trace for `splitterAlgo 2`: verifies `toMooreMach` output at step
`4` for process `0`, and `toSignalDetectionSys` (`R = 1` projection) agreement along `[sig, r0]`. -/
theorem witness_cross_model_bridges_concrete :
    let E0 : List (Fin 2) := [⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨0, by omega⟩]
    let machCfg := (splitterAlgo 2).toMooreMach.run (initCfg (splitterAlgo 2)) E0
    (splitterAlgo 2).toMooreMach.out machCfg ⟨0, by omega⟩ = some .leader ∧
    (∀ A : RWAlgo 2 1 ℕ Bool,
      let α : Schedule 1 := [.sig, .reader ⟨0, by omega⟩]
      (A.toSignalDetectionSys.exec A.toSignalDetectionSys.initConfig α).bb =
        (execList A (initCfg A) (α.map procToFin)).mem ⟨0, by omega⟩) := by
  refine ⟨?_, fun A => ?_⟩
  · simp [toMooreMach, MooreMach.run, initCfg, stepCfg, splitterAlgo, applyRW,
      decision, RWAction.decision?]
  · exact (toSignalDetectionSys_exec_eq A [.sig, .reader ⟨0, by omega⟩]).1

end PNP.AlistarhEF25LeaderElectionAtlas
