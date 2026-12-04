/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.LT82TightTimeSpaceTheorem
import PNP.SuperconcentratorPebblingAtlas
import PNP.SATTimeSpaceTradeoff
import PNP.WilliamsBlockRespectingTMCore
import PNP.SelfReduciblePSPACE
import PNP.GrandBarrierSynthesis

/-!
# Atlas: Asymptotically Tight Black-Pebble Time–Space Trade-Offs (Lengauer–Tarjan 1982)

This capstone atlas unites the Lengauer–Tarjan (1982) black-pebble time–space trade-off formalization
(`LT82BlackPebbleTradeoffCore`, `LT82BitReversalAndSuperconcLBCore`, and `LT82TightTimeSpaceTheorem`)
with five live complexity-theoretic foundations in the repository:

1. **Superconcentrators & Paul–Tarjan–Celoni `Θ(n / log n)` Pebbling Bridge
   (`lt82_superconcentrator_pebbling_bridge`):**
   - Connects `PNP.SuperconcentratorGraphCore` (`valiantSC`, `superconcentrator_pebbling_bottleneck`)
     and `PNP.SuperconcentratorPebblingAtlas` (`superconcentrator_pebbling_grand_atlas`) with our
     `r`-layer stacked superconcentrator exponential time–space cliff (`valiantStackedSuperconc r m`,
     `T ≥ (m / 2) * 2 ^ (r - 1)` at `S ≤ m / 8` vs. exact linear time `r * (valiantSC m).size` at
     `S ≤ 512 * m + 1`) and exact quadratic bit-reversal trade-off `T · S = Θ(n²)`.
2. **Contrasting DAG Pebbling vs. `SAT` Indirect-Diagonalization Time–Space Trade-Offs
   (`lt82_sat_timespace_tradeoff_bridge`):**
   - Places the unconditional black-pebble time–space trade-offs (`T · S = Θ(n²)` on `bitRevGraph m`
     and `T = 2^{Ω(r)}` on stacked superconcentrators) alongside `PNP.SATTimeSpaceTradeoff`
     (`one_round_indirect_diag_contradiction`, `two_round_indirect_diag_contradiction`,
     `indirect_diag_ceiling_barrier`, and `indirect_diag_barrier_model`), highlighting why pebble-game
     lower bounds are completely unconditional on fixed computation DAGs whereas indirect
     diagonalization for uniform `SAT` hits the `c ≥ 2` barrier.
3. **Block-Respecting Turing-Machine Computation DAG Bridge
   (`blockRespectingPhaseDAG`, `lt82_williams_block_tm_bridge`):**
   - Explicitly compiles any `b`-block-respecting `k`-tape Turing-machine base table
     `m : ℕ → Fin k → ℤ` from `PNP.WilliamsBlockRespectingTMCore` over `N` phases into a concrete
     topologically ordered `LTDAG N` with `indegreeBound = 2 * k + 1` (`blockRespectingPhaseDAG`),
     certifying acyclicity via `predIndex_lt` and pairing it with `localConfig_agree` and
     `phase_summary_eq_local_step`.
4. **`PSPACE` Space-Complexity & QBF Self-Reducibility Bridge
   (`lt82_self_reducible_pspace_bridge`):**
   - Connects bounded-space black pebbling (including the explicit `O(r)`-space recursive pebbling
     of `completeBipStackedSuperconc r m` and general depth-`d` recursive pebbling) with `PSPACE`
     via `PNP.SelfReduciblePSPACE` (`qbf_existential_iff_pa_certificate`,
     `ordinaryPSPACE_Q1_iff_pa_cert`, and `passesQBFLocalTests_iff_correct`).
5. **Grand Barrier & Synthesis Panorama (`lt82_grand_barrier_synthesis_bridge`,
   `pebbling_tradeoffs_lengauer_tarjan_82_atlas`):**
   - Unites all four Lengauer–Tarjan (1982) pillars (bit-reversal tight `Θ(n²)` trade-off, stacked
     superconcentrator exponential cliff, chain vs. bit-reversal separation, and concrete verified
     witnesses) with `PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis` and
     `unconditional_constructive_separations_choice_free`.

## Honest scope

- **Black vs. black–white nondeterministic pebbling:** This development formalizes the
  deterministic *black*-pebble game (`PebStrategy`, `pebSpace`, `pebTime`) of Lengauer & Tarjan
  (1982). Black–white nondeterministic pebbling (Meyer auf der Heide 1981; Lengauer & Tarjan 1982
  Section 6) is a complementary framework not formalized here (see `PNP.NarrowSpaciousPebblingCore`
  for separate black–white pebbling bounds on binary trees and `OR₂`-substituted formulas).
- **Cook–Sethi / Gilbert–Lengauer–Tarjan `PSPACE`-completeness:** The `PSPACE`-completeness of
  deciding minimum black-pebble space on arbitrary DAGs (Gilbert–Lengauer–Tarjan 1980, building on
  Cook–Sethi 1976) is not formalized here; our `PSPACE` bridge pairs black-pebble space–time bounds
  with the repository's live QBF/PSPACE self-reducibility development (`PNP.SelfReduciblePSPACE`).
- **General-DAG `S = O(n / log n)` upper bound vs. family-specific tightness:** For arbitrary
  fan-in-2 `LTDAG`s, we prove the depth-recursive upper bound (`S ≤ dep w + 2, T ≤ 2 ^ (dep w + 1)`)
  and link to `pebDAG_valiant_black_pebbling_ub` (`O(N log log N / log N)`); the Hopcroft–Paul–
  Valiant (1977) general-DAG `O(n / log n)` space upper bound and its Lengauer–Tarjan (1982)
  general-DAG `T = S · 2^{O(n / S)}` time-bounded refinement remain future extensions. On the
  canonical bit-reversal and stacked-superconcentrator families themselves, both lower bounds and
  matching constructive upper bounds are proved in full.

## References

- Thomas Lengauer and Robert Endre Tarjan (1982), *Asymptotically tight bounds on time-space
  trade-offs in a pebble game*, Journal of the ACM 29(4), 1087–1130
  (`doi:10.1145/322344.322354`).
- Wolfgang J. Paul and Robert Endre Tarjan (1978), *Time-space trade-offs in a pebble game*,
  Acta Informatica 10(2), 111–115 (`doi:10.1007/bf00289150`).
- John R. Gilbert, Thomas Lengauer, and Robert Endre Tarjan (1980), *The pebbling problem is
  complete in polynomial space*, SIAM J. Comput. 9(3), 513–524 (`doi:10.1137/0209038`).
- Stephen A. Cook and Ravi Sethi (1976), *Storage requirements for deterministic polynomial time
  recognizable languages*, J. Comput. Syst. Sci. 13(1), 25–37.
- John E. Hopcroft, Wolfgang J. Paul, and Leslie G. Valiant (1977), *On time versus space*,
  J. ACM 24(2), 332–337 (`doi:10.1145/322003.322015`).
- Ryan Williams (2008), *Time-space tradeoffs for counting NP solutions modulo integers*,
  Comput. Complexity 17(2), 179–219; R. Ryan Williams (2025), *Simulating Time With Square-Root
  Space*, STOC 2025.
-/

namespace PNP

namespace PebblingTradeoffsLengauerTarjan82Atlas

open PNP.SuperconcentratorGraphCore
open PNP.SuperconcentratorPebblingAtlas
open PNP.LT82BlackPebbleTradeoffCore
open PNP.LT82BitReversalAndSuperconcLBCore
open PNP.LT82TightTimeSpaceTheorem
open PNP.WilliamsBlockRespectingTMCore
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic

/-! ## Bridge 1: Superconcentrators and Paul–Tarjan–Celoni Black Pebbling -/

/-- **Bridge 1 (`lt82_superconcentrator_pebbling_bridge`):**
Unites Valiant–Pippenger linear-size superconcentrators and the Paul–Tarjan–Celoni
`Θ(n / log n)` space lower bound (`PNP.SuperconcentratorPebblingAtlas`) with the Lengauer–Tarjan
(1982) stacked-superconcentrator exponential `2^{Ω(r)}` time–space cliff and bit-reversal tight
`T · S = Θ(n²)` trade-off. -/
theorem lt82_superconcentrator_pebbling_bridge :
    -- (1) Linear-size fan-in-2 superconcentrators (`valiantSC`):
    (∀ n : Nat, (valiantSC n).size ≤ 512 * n ∧ IsSuperconcentratorCut (valiantSC n)) ∧
    -- (2) Paul–Tarjan–Celoni tight `Θ(m / log m)` black-pebble space family:
    (∀ m : Nat, m ≤ (PNP.PTCOmegaNOverLogNPebblingLB.ptcPebDAG m).numVerts ∧
      (PNP.PTCOmegaNOverLogNPebblingLB.ptcPebDAG m).numVerts ≤ 205002 * (m + 1) ∧
      PNP.BSIWGraphPebblingHardDAGCore.BlackPebblable
        (PNP.PTCOmegaNOverLogNPebblingLB.ptcPebDAG m)
        (206000 * (m / (Nat.log 2 m + 1) + 1) + 3) ∧
      ∀ s, PNP.BSIWGraphPebblingHardDAGCore.BlackPebblable
        (PNP.PTCOmegaNOverLogNPebblingLB.ptcPebDAG m) s →
        m ≤ 2 * (s + 1) * (Nat.log 2 m + 1)) ∧
    -- (3) Lengauer–Tarjan stacked-superconcentrator exponential time–space cliff on `valiantSC`:
    (∀ (m r : Nat), 4 ≤ m → (hr : 1 ≤ r) →
      r * (valiantSC m).size ≤ 512 * r * m ∧
      (∀ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
      (∃ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        pebSpace strat ≤ 512 * m + 1 ∧ pebTime strat = r * (valiantSC m).size)) ∧
    -- (4) Lengauer–Tarjan exact quadratic `T · S = Θ(n²)` trade-off on `bitRevGraph m`:
    (∀ m : Nat,
      (∀ strat : PebStrategy (bitRevGraph m) {bitRevSink m},
        (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
      (∀ S : Nat, 3 ≤ S →
        ∃ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
          pebSpace strat ≤ S ∧ pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S)) := by
  obtain ⟨hSC, hPTC, _, _, _, _⟩ := superconcentrator_pebbling_grand_atlas
  refine ⟨hSC, hPTC, fun m r hm hr => ?_, fun m => ?_⟩
  · obtain ⟨⟨hsz, _, _, hlb, ⟨st, hsp, htm, _⟩⟩, _⟩ :=
      lt82_superconcentrator_exp_ts_tradeoff m r hm hr
    exact ⟨hsz, hlb, ⟨st, hsp, htm⟩⟩
  · obtain ⟨_, hlb, _, hub⟩ := lt82_bit_reversal_tight_ts_tradeoff m
    exact ⟨hlb, fun S hS => let ⟨st, hsp, _, hprod, _⟩ := hub S hS; ⟨st, hsp, hprod⟩⟩

/-! ## Bridge 2: Contrasting DAG Pebbling vs. `SAT` Indirect-Diagonalization Trade-Offs -/

/-- **Bridge 2 (`lt82_sat_timespace_tradeoff_bridge`):**
Contrasts the unconditional black-pebble time–space trade-offs on fixed DAGs (`T · S = Θ(n²)` on
bit-reversal graphs and `T = 2^{Ω(r)}` on stacked superconcentrators) with Fortnow–Lipton–Williams
indirect-diagonalization time–space lower bounds and the `c ≥ 2` barrier for `SAT` from
`PNP.SATTimeSpaceTradeoff`. -/
theorem lt82_sat_timespace_tradeoff_bridge :
    -- (1) Unconditional black-pebble quadratic and exponential time–space trade-offs:
    (∀ m : Nat, ∀ strat : PebStrategy (bitRevGraph m) {bitRevSink m},
      (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
    (∀ (m r : Nat), 4 ≤ m → (hr : 1 ≤ r) →
      ∀ strat : PebStrategy (valiantStackedSuperconc r m)
        (stackedSuperconcOutputs (valiantSC m) hr),
      8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
    -- (2) Uniform `SAT` indirect-diagonalization refutations (`D^2 c (c + ε) < 2`, `D^3 c^2 (c + ε) < 2`):
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) (c ε : ℚ),
      0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 2 * c * (c + ε) < 2 → False) ∧
    (∀ {Lang : Type} (sys : PNP.SATTimeSpaceTradeoff.TimeSpaceSystem Lang) (c ε : ℚ),
      0 ≤ c → 0 ≤ ε → PNP.SATTimeSpaceTradeoff.SATInDTIMESpace sys c ε →
      sys.D ^ 3 * c ^ 2 * (c + ε) < 2 → False) ∧
    -- (3) Uniform `SAT` indirect-diagonalization ceiling barrier (`c = 2` model):
    (∀ (D c ε a₀ : ℚ), 1 ≤ D → 2 ≤ c → 0 ≤ ε → 0 < a₀ →
      ¬ (D ^ 2 * c * (c + ε) < 2) ∧ ¬ (D ^ 3 * c ^ 2 * (c + ε) < 2)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  refine ⟨fun m s => lt82_bitrev_quadratic_lb m s,
    fun m r hm hr s hs => lt82_superconc_exponential_lb (valiantSC_isSuperconcentrator m) hm hr s hs,
    fun {_} sys _ _ hc hε hsat hexp =>
      PNP.SATTimeSpaceTradeoff.one_round_indirect_diag_contradiction sys hc hε hsat hexp,
    fun {_} sys _ _ hc hε hsat hexp =>
      PNP.SATTimeSpaceTradeoff.two_round_indirect_diag_contradiction sys hc hε hsat hexp,
    fun D c ε a₀ hD hc hε ha =>
      let h := PNP.SATTimeSpaceTradeoff.indirect_diag_ceiling_barrier D c ε a₀ hD hc hε ha
      ⟨h.2.2.1, h.2.2.2.1⟩,
    PNP.SATTimeSpaceTradeoff.indirect_diag_barrier_model⟩

/-! ## Bridge 3: Williams Block-Respecting TM Computation DAGs as `LTDAG`s -/

/-- Predecessor list of phase vertex `v : Fin N` in the block-respecting `k`-tape TM computation
graph with block size `b` and base table `m : ℕ → Fin k → ℤ`, deduplicated across the `2k + 1`
predecessor slots of `PNP.WilliamsBlockRespectingTMCore.predIndex`. -/
def blockRespectingPreds {k : Nat} (b : Nat) (m : Nat → Fin k → Int) (N : Nat)
    (v : Fin N) : List (Fin N) :=
  ((List.finRange (2 * k + 1)).filterMap (fun i =>
    match h : predIndex b m v.val i with
    | none => none
    | some j' => some ⟨j', lt_trans (predIndex_lt h) v.isLt⟩)).dedup

/-- **Block-Respecting TM Phase Computation DAG (`blockRespectingPhaseDAG`):**
Compiles any `b`-block-respecting `k`-tape TM base table `m` over `N` phases directly into an
`LTDAG N` with `indegreeBound = 2 * k + 1`, bridging Williams's block-respecting simulation DAGs
to the Lengauer–Tarjan black-pebbling framework. -/
def blockRespectingPhaseDAG {k : Nat} (b : Nat) (m : Nat → Fin k → Int) (N : Nat) : LTDAG N where
  preds := blockRespectingPreds b m N
  acyclic := by
    intro v u hu
    unfold blockRespectingPreds at hu
    rw [List.mem_dedup] at hu
    obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hu
    split at hi
    · cases hi
    · rename_i j' hsome
      cases hi
      exact predIndex_lt hsome
  indegreeBound := 2 * k + 1
  indegree_le := by
    intro v
    unfold blockRespectingPreds
    calc ((List.finRange (2 * k + 1)).filterMap _).dedup.length
        ≤ ((List.finRange (2 * k + 1)).filterMap _).length :=
          (List.dedup_sublist _).length_le
      _ ≤ (List.finRange (2 * k + 1)).length := List.length_filterMap_le _ _
      _ = 2 * k + 1 := List.length_finRange
  preds_nodup := fun v => List.nodup_dedup _

/-- Every predecessor slot `predIndex b m v.val i = some j'` appears as an edge of
`blockRespectingPhaseDAG b m N`. -/
theorem mem_blockRespectingPhaseDAG_preds {k : Nat} (b : Nat) (m : Nat → Fin k → Int) (N : Nat)
    (v : Fin N) (i : Fin (2 * k + 1)) {j' : Nat} (h : predIndex b m v.val i = some j') :
    (⟨j', lt_trans (predIndex_lt h) v.isLt⟩ : Fin N) ∈
      (blockRespectingPhaseDAG b m N).preds v := by
  change _ ∈ blockRespectingPreds b m N v
  unfold blockRespectingPreds
  rw [List.mem_dedup]
  refine List.mem_filterMap.mpr ⟨i, List.mem_finRange i, ?_⟩
  split
  · rename_i hnone
    rw [h] at hnone
    cases hnone
  · rename_i j'' hsome
    rw [h] at hsome
    cases hsome
    rfl

/-- **Bridge 3 (`lt82_williams_block_tm_bridge`):**
Connects `PNP.WilliamsBlockRespectingTMCore` to `LT82BlackPebbleTradeoffCore`:
1. Every `k`-tape block-respecting phase schedule compiles to an `LTDAG N` of indegree
   `≤ 2 * k + 1` preserving every `predIndex` edge.
2. Exact local phase determinism (`localConfig_agree` & `phase_summary_eq_local_step`): evaluating
   vertex `j` in this computation DAG requires only the summaries at its `≤ 2k + 1` predecessors,
   matching the black-pebble move precondition `∀ u ∈ G.preds v, u ∈ C`.
3. Every `LTDAG N` (including `blockRespectingPhaseDAG`) obeys the universal path-flow interval
   accounting lemma (`interval_must_touch_all_inputs_or_flow`). -/
theorem lt82_williams_block_tm_bridge :
    -- (1) Compilation of block-respecting phase schedules into `LTDAG N` of indegree `≤ 2k + 1`:
    (∀ {k : Nat} (b : Nat) (m : Nat → Fin k → Int) (N : Nat),
      (blockRespectingPhaseDAG b m N).indegreeBound = 2 * k + 1 ∧
      ∀ (v : Fin N) (i : Fin (2 * k + 1)) (j' : Nat) (h : predIndex b m v.val i = some j'),
        (⟨j', lt_trans (predIndex_lt h) v.isLt⟩ : Fin N) ∈
          (blockRespectingPhaseDAG b m N).preds v) ∧
    -- (2) Exact local phase determinism over the `2k + 1` DAG predecessors:
    (∀ {k : Nat} {Q Γ : Type} [DecidableEq Q] [DecidableEq Γ]
        (M : MultiTapeTM k Q Γ) (c₀ : Config k Q Γ) (b : Nat) (hb : 0 < b)
        (m : Nat → Fin k → Int) (j : Nat) (pred : Fin (2 * k + 1) → Summary k b Q Γ),
      MultiTapeTM.AgreeOn (fun r p => InWin b (m j r) p) (localConfig M c₀ b m j pred)
        (M.run c₀ (j * b)) →
      (phaseCheck M b m j (localConfig M c₀ b m j pred) ↔ PhaseOK M c₀ b m j) ∧
      (PhaseOK M c₀ b m j →
        Represents M.blank (gate M c₀ b m hb j pred) (m j) (M.run c₀ ((j + 1) * b)))) ∧
    -- (3) Universal path-flow interval accounting on every `LTDAG`:
    (∀ {n p s : Nat} {G : LTDAG n} {targets : Finset (Fin n)} (S : PebStrategy G targets)
        (t₁ t₂ : Nat), t₂ ≤ S.len →
      ∀ (P : Fin p → VertexPath G),
        (∀ i j : Fin p, i ≠ j → Disjoint (P i).verts.toFinset (P j).verts.toFinset) →
        (∀ i : Fin p, StratPebbledIn S t₁ t₂ (P i).last) →
        (S.cfg t₁).card ≤ s →
        p - s ≤ intervalPlacements S t₁ t₂) := by
  refine ⟨fun {_} b m N => ⟨rfl, fun v i _ h => mem_blockRespectingPhaseDAG_preds b m N v i h⟩,
    fun {_ _ _ _ _} M c₀ _ hb _ j pred hagree => phase_summary_eq_local_step M c₀ hb j pred hagree,
    fun {_ _ _ _ _} S _ _ ht₂ P hdisj htarg hspace => ?_⟩
  obtain ⟨_, _, _, _, _, _, _, hplace⟩ :=
    interval_must_touch_all_inputs_or_flow S ht₂ P hdisj htarg hspace
  exact hplace

/-! ## Bridge 4: `PSPACE` Space Bounds and QBF Self-Reducibility -/

/-- **Bridge 4 (`lt82_self_reducible_pspace_bridge`):**
Connects small-space recursive pebbling (depth-recursive fan-in-2 pebbling in space `dep w + 2`
and `completeBipStackedSuperconc` in space `r + 2`) with `PSPACE` characterization and QBF
self-reducibility from `PNP.SelfReduciblePSPACE`. -/
theorem lt82_self_reducible_pspace_bridge :
    -- (1) Small-space recursive pebbling (`S ≤ r + 2` on `r`-stacked superconcentrators & `dep + 2` on general DAGs):
    (∀ (m r : Nat), 1 ≤ m → (hr : 1 ≤ r) →
      ∃ strat : PebStrategy (completeBipStackedSuperconc r m)
          (stackedSuperconcOutputs (completeBipIODAG m) hr),
        pebSpace strat ≤ r + 2 ∧ pebTime strat ≤ m * (2 * m + 2) * (m + 1) ^ (r - 1)) ∧
    (∀ {n : Nat} (G : LTDAG n), G.indegreeBound ≤ 2 →
      ∀ (dep : Fin n → Nat), (∀ v, ∀ u ∈ G.preds v, dep u < dep v) →
      ∀ w : Fin n, ∃ strat : PebStrategy G {w},
        pebSpace strat ≤ dep w + 2 ∧ pebTime strat ≤ 2 ^ (dep w + 1)) ∧
    -- (2) `PSPACE` / QBF self-reducibility and proof-theoretic certificates (`PNP.SelfReduciblePSPACE`):
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    ((PNP.SelfReduciblePSPACE.OrdinaryPSPACE_Q1) ↔
      ((Peano ⊢ PNP.SelfReduciblePSPACE.qbfExists) →
        ∃ w : Nat, Peano ⊢
          PNP.SelfReduciblePSPACE.qbfCert/[(↑w : ClosedTerm ℒₒᵣ)])) :=
  ⟨fun m r hm hr => stackedCompleteBip_small_space_ub m r hm hr,
   fun G hdeg dep hdep w => lt82_general_depth_recursive_ub G hdeg dep hdep w,
   PNP.SelfReduciblePSPACE.passesQBFLocalTests_iff_correct,
   PNP.SelfReduciblePSPACE.ordinaryPSPACE_Q1_iff_pa_cert⟩

/-! ## Bridge 5: Grand Barrier Synthesis and Capstone Atlas -/

/-- **Bridge 5 (`lt82_grand_barrier_synthesis_bridge`):**
Places the unconditional Lengauer–Tarjan (1982) black-pebble time–space separations alongside the
repository's grand barrier synthesis (`PNP.GrandBarrierSynthesis`), uniting all four complexity
barriers and constructive unconditional separations under one roof. -/
theorem lt82_grand_barrier_synthesis_bridge
    [Entailment.Consistent Peano] :
    -- (1) Chain vs. bit-reversal unconditional separation (`T · S ≤ 4n` vs. `n² ≤ 32 · T · S`):
    (∀ m : Nat,
      (∃ sc : PebStrategy (chainDAG (2 * 2 ^ m)) Finset.univ,
        pebSpace sc ≤ 2 ∧ pebTime sc = 2 * 2 ^ m ∧ pebTime sc * pebSpace sc ≤ 4 * 2 ^ m) ∧
      (∀ sb : PebStrategy (bitRevGraph m) {bitRevSink m},
        (2 ^ m) ^ 2 ≤ 32 * pebTime sb * pebSpace sb)) ∧
    -- (2) Concrete verified finite witnesses (`bitRevGraph 3` and `2`-/`10`-layer stacked superconcentrators):
    ((List.range 8).map (bitRev 3) = [0, 4, 2, 6, 1, 5, 3, 7] ∧
      (∀ strat : PebStrategy (completeBipStackedSuperconc 10 96)
          (stackedSuperconcOutputs (completeBipIODAG 96) (by omega)),
        pebSpace strat ≤ 12 → 846526464 ≤ pebTime strat) ∧
      (∃ strat_lin : PebStrategy (completeBipStackedSuperconc 10 96)
          (stackedSuperconcOutputs (completeBipIODAG 96) (by omega)),
        pebSpace strat_lin ≤ 194 ∧ pebTime strat_lin = 93120)) ∧
    -- (3) Grand barrier synthesis (`PNP.GrandBarrierSynthesis`):
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : BinaryMachine.Word) (m T : Nat) (w : BinaryMachine.Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : BinaryMachine.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) ∧
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 := by
  have hbar := PNP.GrandBarrierSynthesis.four_barrier_and_escape_route_synthesis
  obtain ⟨h10_lb, _, h10_lin⟩ := stackedSuperconc_ten_layer_separation_witness
  refine ⟨fun m => ?_, ⟨bitRev3_table, fun s hs => (h10_lb s hs).2, h10_lin⟩,
    hbar.1.2, hbar.2.2.1.2.2⟩
  obtain ⟨_, hsc, _, hsb⟩ := lt82_chain_vs_bitrev_separation m
  exact ⟨hsc, hsb⟩

/-- **Capstone Atlas (`pebbling_tradeoffs_lengauer_tarjan_82_atlas`):**
Master unification of Lengauer & Tarjan (1982) asymptotically tight black-pebble time–space
trade-offs across bit-reversal graphs (`T · S = Θ(n²)`), linear-size stacked superconcentrators
(`T = 2^{Ω(r)}` vs. linear time), chain-vs-bit-reversal separations, concrete verified witnesses,
and all five live repository bridges (`SuperconcentratorGraphCore` / `SuperconcentratorPebblingAtlas`,
`SATTimeSpaceTradeoff`, `WilliamsBlockRespectingTMCore`, `SelfReduciblePSPACE`, and
`GrandBarrierSynthesis`). -/
theorem pebbling_tradeoffs_lengauer_tarjan_82_atlas
    [Entailment.Consistent Peano] :
    -- Pillar 1: Tight `T · S = Θ(n²)` on `bitRevGraph m` (`2 * 2^m` vertices, indegree `≤ 2`):
    (∀ m : Nat,
      (∀ strat : PebStrategy (bitRevGraph m) {bitRevSink m},
        (2 ^ m) ^ 2 ≤ 32 * pebTime strat * pebSpace strat) ∧
      (∀ S : Nat, 3 ≤ S →
        ∃ strat : PebStrategy (bitRevGraph m) (bitRevOutputs m),
          pebSpace strat ≤ S ∧ pebTime strat * S ≤ 3 * (2 ^ m) ^ 2 + 4 * 2 ^ m * S)) ∧
    -- Pillar 2: Linear-size stacked superconcentrators `2^{Ω(r)}` cliff vs. linear time:
    (∀ (m r : Nat), 4 ≤ m → (hr : 1 ≤ r) →
      r * (valiantSC m).size ≤ 512 * r * m ∧
      (∀ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        8 * pebSpace strat ≤ m → (m / 2) * 2 ^ (r - 1) ≤ pebTime strat) ∧
      (∃ strat : PebStrategy (valiantStackedSuperconc r m)
          (stackedSuperconcOutputs (valiantSC m) hr),
        pebSpace strat ≤ 512 * m + 1 ∧ pebTime strat = r * (valiantSC m).size)) ∧
    -- Pillar 3: Chain vs. bit-reversal separation + block-respecting TM `LTDAG` compilation:
    (∀ m : Nat,
      (∃ sc : PebStrategy (chainDAG (2 * 2 ^ m)) Finset.univ,
        pebSpace sc ≤ 2 ∧ pebTime sc = 2 * 2 ^ m ∧ pebTime sc * pebSpace sc ≤ 4 * 2 ^ m)) ∧
    (∀ {k : Nat} (b : Nat) (m : Nat → Fin k → Int) (N : Nat),
      (blockRespectingPhaseDAG b m N).indegreeBound = 2 * k + 1) ∧
    -- Pillar 4: `SAT` time–space barrier model + `PSPACE` QBF self-reducibility + Grand Barrier:
    PNP.SATTimeSpaceTradeoff.SATInDTIMESpace PNP.SATTimeSpaceTradeoff.barrierModel 2 0 ∧
    (∀ run : PNP.SelfReduciblePSPACE.BoundedQBFCandidate,
      (∀ qs f, PNP.SelfReduciblePSPACE.qbfLocalTest run qs f = true) ↔
        (∀ qs f, run qs f = some (PNP.SelfReduciblePSPACE.evalQBF qs f))) ∧
    (∃ p₁ p₂ : BinaryMachine.Program,
      (∀ (x : BinaryMachine.Word) (m T : Nat) (w : BinaryMachine.Word), w.length = m →
        BinaryMachine.evaluate p₁ (x ++ w) T = BinaryMachine.evaluate p₂ (x ++ w) T) ∧
      (∀ (x : BinaryMachine.Word) (m T : Nat),
        SATCertificate.compileTableauWord p₁ x m T ≠
          SATCertificate.compileTableauWord p₂ x m T)) := by
  obtain ⟨_, _, hSC_cliff, hBR⟩ := lt82_superconcentrator_pebbling_bridge
  obtain ⟨_, _, _, _, _, hSAT_bar⟩ := lt82_sat_timespace_tradeoff_bridge
  obtain ⟨hTM, _, _⟩ := lt82_williams_block_tm_bridge
  obtain ⟨_, _, hQBF, _⟩ := lt82_self_reducible_pspace_bridge
  obtain ⟨hChain, _, hGrand, _⟩ := lt82_grand_barrier_synthesis_bridge
  exact ⟨hBR, hSC_cliff, fun m => (hChain m).1, fun {_} b m N => (hTM b m N).1,
    hSAT_bar, hQBF, hGrand⟩

end PebblingTradeoffsLengauerTarjan82Atlas

end PNP
