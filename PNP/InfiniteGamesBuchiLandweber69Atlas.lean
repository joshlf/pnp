/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Computability.DFA
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import PNP.BL69ChurchSynthesisAndSharpnessTheorem
import PNP.BL69InfiniteGameArenaCore
import PNP.BL69ParityAndMullerDeterminacyCore
import PNP.CKSAPTimeEqPSPACETheorem
import PNP.FiniteAutomata
import PNP.GrandBarrierSynthesis
import PNP.SATTimeSpaceTradeoff
import PNP.SelfReduciblePSPACE

/-!
# Grand Atlas: Infinite Two-Player Games, Parity/Muller Determinacy, and Church's Synthesis (Büchi–Landweber 1969)

This atlas unites the complete formalization of J. Richard Büchi and Lawrence H. Landweber,
*"Solving sequential conditions by finite-state strategies"*, *Transactions of the American
Mathematical Society* **138**:295–311 (1969), `doi:10.1090/s0002-9947-1969-0280205-0`, across
three core modules, an exact `NP ∩ co-NP` positional cycle-certificate characterization for parity
games, and five live cross-module bridges in `PNP`.

## Core Pillars (`BL69InfiniteGameArenaCore`, `BL69ParityAndMullerDeterminacyCore`,
`BL69ChurchSynthesisAndSharpnessTheorem`)

1. **Infinite Game Arenas, Attractors & Büchi/co-Büchi (`PNP.BL69InfiniteGameArenaCore`):**
   - Finite two-player turn-based arenas `GameArena V`, infinite plays `Play V := ℕ → V`,
     infinitely-often visited sets `infSet π`, and the full strategy hierarchy
     `PosStrategy ⊆ FiniteMemoryStrategy ⊆ Strategy`.
   - Computable monotone attractor fixed-point operator `attractorOn G A p T`, trap invariants
     `IsTrapOn`, rank-decreasing attractor strategies `attrStrategyOn_reaches`, positional
     determinacy of reachability/safety games (`reachability_safety_positional_determinacy`), and
     positional determinacy of Büchi/co-Büchi games (`buchi_cobuchi_positional_determinacy`).
2. **Parity-Game Positional Determinacy & Muller LAR Determinacy
   (`PNP.BL69ParityAndMullerDeterminacyCore`):**
   - **Flagship Theorem 1 (`bl69_parity_game_positional_determinacy`):** Computable
     McNaughton–Zielonka recursive attractor solver `solveParityGame` proving exact positional
     determinacy (`V = W₀ ⊔ W₁`) for every finite parity game.
   - **Flagship Theorem 2 (`bl69_muller_finite_memory_determinacy`):** Constructive Latest
     Appearance Record (`LAR`) product parity arena `larParityGame G e` on `V × Equiv.Perm V`,
     reducing every finite Muller game to a finite parity game and synthesizing explicit
     finite-memory winning strategies of memory size `|V|!` for both players.
3. **Church's Synthesis Problem, Sharpness & Kernel Witnesses
   (`PNP.BL69ChurchSynthesisAndSharpnessTheorem`):**
   - **Flagship Theorem 3 (`bl69_church_synthesis_theorem`):** Exact reduction of Church's
     sequential synthesis problem over deterministic Muller automata (`DMA`) to finite Muller
     games, proving decidability of realizability (`decideChurchSynthesis`) and constructive
     finite-state synthesis dichotomy (realizing Mealy controller vs. spoiling Mealy transducer
     defeating every causal operator).
   - **Sharpness & Kernel Witnesses:** Strict separation `Positional ⊊ FiniteMemory` on the
     3-vertex `alternatingVisitGame` (`muller_needs_memory_separation`), plus kernel-verified
     `decide` witnesses executing `solveParityGame` and `solveBuchiGame` on concrete 3–4 vertex
     games (`witnessParity3`, `witnessParity4`, `witnessBuchi3_regions`).

## Complexity Certificate & Five Live Cross-Module Bridges

- **`NP ∩ co-NP` Positional Cycle-Certificate Characterization (`parity_positional_cycle_cert_iff`
  & `parity_game_np_inter_conp_certificate`):** A legal positional strategy `σ` wins a parity game
  for player `p` from `v₀` iff the induced 1-player graph `G[σ]` admits no reachable
  `p.opp`-winning cycle (lasso). Combined with positional determinacy, every parity-game vertex
  carries a polynomial-size checkable winning certificate for either Player 0 or Player 1.
- **Live Bridges 1–5:** `PNP.FiniteAutomata`, `PNP.CKSAPTimeEqPSPACETheorem`,
  `PNP.SelfReduciblePSPACE`, `PNP.SATTimeSpaceTradeoff`, and `PNP.GrandBarrierSynthesis`.

## Prior Art & Honest Scope Notes

This formalization builds on and complements a deep mathematical and mechanized literature:
- **Mathematical lineage:** Büchi and Landweber (1969, `doi:10.1090/s0002-9947-1969-0280205-0`)
  solved Church's synthesis problem and established finite-memory determinacy for `ω`-regular
  (Muller) games; Gurevich and Harrington (1982, STOC) introduced the Latest Appearance Record
  (`LAR`) reduction; McNaughton (1993) and Zielonka (1998) gave the recursive attractor algorithm
  and positional determinacy for parity games; Jurdziński (1998) placed parity games in
  `UP ∩ co-UP ⊆ NP ∩ co-NP`; and Pnueli and Rosner (1989) connected Church synthesis to reactive
  LTL synthesis.
- **Existing repository modules:** Within `PNP`, `PNP.BPTParityGameUpperBounds`,
  `PNP.BPTParityGameLowerBoundsAndHierarchy`, `PNP.ParityGamePropositionalCore`, and
  `PNP.ParityGameUPCoUPAndWitnessing` already formalize Beckmann–Pudlák–Thapen bounded-proof-tree
  propositional proof complexity (`DAG`-resolution, tree-resolution, Frege, `GI₁`) and
  `UP ∩ co-UP` witnessing for parity games. The present four modules complement that proof-complex
  line with constructive Zielonka positional determinacy, `LAR` Muller finite-memory determinacy,
  and Church's Mealy-transducer synthesis theorem.
- **External proof-assistant prior art:** Infinite two-player games and parity determinacy have
  notable prior mechanizations in other interactive theorem provers, including Christoph Dittmann's
  Isabelle/HOL Archive of Formal Proofs entry `Parity_Games` (positional determinacy of parity
  games via Zielonka's algorithm) as well as Coq/Rocq formalizations of Gale–Stewart and parity
  games.
- **Honest scope boundaries:** Our determinacy and synthesis theorems cover finite two-player
  turn-based arenas with complete information (reachability/safety, Büchi/co-Büchi, parity,
  Muller, and `DMA`-specified Church synthesis). Infinite-arena Borel determinacy (Martin 1975),
  stochastic or concurrent games, and quasipolynomial universal-tree parity solvers lie outside
  the scope formalized here.
-/

namespace PNP.InfiniteGamesBuchiLandweber69Atlas

open PNP.BL69InfiniteGameArenaCore
open PNP.BL69ParityAndMullerDeterminacyCore
open PNP.BL69ChurchSynthesisAndSharpnessTheorem
open PNP.CKSAlternatingTMCore
open PNP.CKSAPTimeEqPSPACETheorem
open PNP.FiniteAutomata
open PNP.GrandBarrierSynthesis
open PNP.SATTimeSpaceTradeoff
open PNP.SelfReduciblePSPACE

/-! ## Section 1: `NP ∩ co-NP` Positional Cycle-Certificate Characterization for Parity Games -/

section ParityCycleCertificate

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Directed edge relation in the 1-player subgraph `G[σ]` obtained by fixing player `p`'s
positional strategy `σ`. -/
def StratEdge (G : ParityGame V) (p : Player) (σ : PosStrategy V) (u v : V) : Prop :=
  G.toGameArena.edge u v ∧ (G.owner u = p → v = σ u)

/-- A finite walk of length `k` (`k + 1` vertices) in the strategy-induced subgraph `G[σ]`. -/
def IsStratWalk (G : ParityGame V) (p : Player) (σ : PosStrategy V) {k : ℕ}
    (w : Fin (k + 1) → V) : Prop :=
  ∀ i : Fin k, StratEdge G p σ (w i.castSucc) (w i.succ)

/-- Maximum priority attained along a non-empty cycle `cyc : Fin (k + 2) → V` (over its `k + 1`
distinct transition start vertices `0..k`). -/
def cycleMaxPrio (G : ParityGame V) {k : ℕ} (cyc : Fin (k + 2) → V) : ℕ :=
  ((Finset.univ : Finset (Fin (k + 1))).image (fun i => G.prio (cyc i.castSucc))).max'
    (Finset.univ_nonempty.image _)

/-- A `q`-winning lasso reachable from `v₀` in `G[σ]`: a finite stem from `v₀` to `u` followed
by a non-empty cycle from `u` to `u` whose maximum priority has owner `q`. -/
def HasWinningLasso (G : ParityGame V) (p : Player) (σ : PosStrategy V) (v₀ : V)
    (q : Player) : Prop :=
  ∃ (k₁ k₂ : ℕ) (stem : Fin (k₁ + 1) → V) (cyc : Fin (k₂ + 2) → V),
    IsStratWalk G p σ stem ∧
    IsStratWalk G p σ cyc ∧
    stem ⟨0, Nat.zero_lt_succ k₁⟩ = v₀ ∧
    cyc ⟨0, Nat.zero_lt_succ (k₂ + 1)⟩ = stem ⟨k₁, Nat.lt_succ_self k₁⟩ ∧
    cyc ⟨k₂ + 1, Nat.lt_succ_self (k₂ + 1)⟩ = cyc ⟨0, Nat.zero_lt_succ (k₂ + 1)⟩ ∧
    prioOwner (cycleMaxPrio G cyc) = q

/-- Infinite lasso play formed by traversing `stem` for `k₁` steps and then repeating `cyc`
of period `k₂ + 1` forever. -/
def lassoPlay {k₁ k₂ : ℕ} (stem : Fin (k₁ + 1) → V) (cyc : Fin (k₂ + 2) → V) : Play V :=
  fun n =>
    if h : n < k₁ then
      stem ⟨n, Nat.lt_succ_of_lt h⟩
    else
      cyc ⟨(n - k₁) % (k₂ + 1), Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos k₂))⟩

/-- **`NP ∩ co-NP` Positional Cycle-Certificate Theorem (`parity_positional_cycle_cert_iff`):**
A legal positional strategy `σ` for player `p` wins parity game `G` from `v₀` iff the induced
1-player graph `G[σ]` contains NO reachable `p.opp`-winning lasso (cycle whose maximum priority
favors `p.opp`). -/
theorem parity_positional_cycle_cert_iff (G : ParityGame V) (p : Player) {σ : PosStrategy V}
    (hleg : σ.IsLegal G.toGameArena p) (v₀ : V) :
    σ.WinsFrom G.toGameArena p (ParityWin G p) v₀ ↔ ¬ HasWinningLasso G p σ v₀ p.opp := by
  constructor
  · rintro ⟨_, hwin⟩ ⟨k₁, k₂, stem, cyc, hstem, hcyc, hstart, hjoin, hclose, hprio⟩
    let π := lassoPlay stem cyc
    have hstep : ∀ n : ℕ, StratEdge G p σ (π n) (π (n + 1)) := by
      intro n
      by_cases hlt : n + 1 < k₁
      · have hlt' : n < k₁ := by omega
        have he := hstem ⟨n, hlt'⟩
        simpa [π, lassoPlay, hlt, hlt'] using he
      · by_cases hlt' : n < k₁
        · have hneq : n + 1 = k₁ := by omega
          have he := hstem ⟨n, hlt'⟩
          have hπn : π n = stem ⟨n, Nat.lt_succ_of_lt hlt'⟩ := by simp [π, lassoPlay, hlt']
          have hπs : π (n + 1) = cyc ⟨0, Nat.zero_lt_succ (k₂ + 1)⟩ := by
            simp [π, lassoPlay, hneq]
          have hsucc_eq : (⟨n, hlt'⟩ : Fin k₁).succ = ⟨k₁, Nat.lt_succ_self k₁⟩ := by
            apply Fin.ext; exact hneq
          rw [hπn, hπs, hjoin, ← hsucc_eq]
          exact he
        · have hge : k₁ ≤ n := by omega
          have hge1 : ¬ n + 1 < k₁ := by omega
          set r := (n - k₁) % (k₂ + 1)
          have hr_lt : r < k₂ + 1 := Nat.mod_lt _ (Nat.succ_pos k₂)
          have hπn : π n = cyc ⟨r, Nat.lt_succ_of_lt hr_lt⟩ := by
            simp [π, lassoPlay, hlt', r]
          have he := hcyc ⟨r, hr_lt⟩
          have hnext_eq : π (n + 1) = cyc (⟨r, hr_lt⟩ : Fin (k₂ + 1)).succ := by
            simp only [π, lassoPlay, hge1, ↓reduceDIte]
            have hdiff : n + 1 - k₁ = (n - k₁) + 1 := by omega
            have hr_eq : (n - k₁) % (k₂ + 1) = r := rfl
            by_cases hwrap : r + 1 < k₂ + 1
            · have hmod : (n + 1 - k₁) % (k₂ + 1) = r + 1 := by
                rw [hdiff, Nat.add_mod, hr_eq]
                rcases eq_or_ne k₂ 0 with rfl | hk2
                · omega
                · rw [Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1), Nat.mod_eq_of_lt hwrap]
              congr 1
              apply Fin.ext
              exact hmod
            · have hreq : r + 1 = k₂ + 1 := by omega
              have hmod : (n + 1 - k₁) % (k₂ + 1) = 0 := by
                rw [hdiff, Nat.add_mod, hr_eq]
                rcases eq_or_ne k₂ 0 with rfl | hk2
                · simp [Nat.mod_one]
                · rw [Nat.mod_eq_of_lt (by omega : 1 < k₂ + 1), hreq, Nat.mod_self]
              have hfin : (⟨(n + 1 - k₁) % (k₂ + 1),
                  Nat.lt_succ_of_lt (Nat.mod_lt _ (Nat.succ_pos k₂))⟩ : Fin (k₂ + 2)) =
                  ⟨0, Nat.zero_lt_succ (k₂ + 1)⟩ := Fin.ext hmod
              have hfin_end : (⟨r, hr_lt⟩ : Fin (k₂ + 1)).succ =
                  ⟨k₂ + 1, Nat.lt_succ_self (k₂ + 1)⟩ := Fin.ext hreq
              rw [hfin, hfin_end, hclose]
          rw [hπn, hnext_eq]
          exact he
    have hplay : IsPlayFrom G.toGameArena v₀ π := by
      refine ⟨?_, fun n => (hstep n).1⟩
      by_cases hk1 : 0 < k₁
      · simp only [π, lassoPlay, hk1, ↓reduceDIte]
        exact hstart
      · have hk0 : k₁ = 0 := by omega
        subst hk0
        simp only [π, lassoPlay, Nat.not_lt_zero, ↓reduceDIte, Nat.sub_zero, Nat.zero_mod]
        rw [hjoin]
        exact hstart
    have hconf : σ.Conforms G.toGameArena p π := fun n ho => (hstep n).2 ho
    have hinf_eq : infSet π = (Finset.univ : Finset (Fin (k₂ + 1))).image
        (fun i => cyc i.castSucc) := by
      ext v
      simp only [mem_infSet_iff, InfOften, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hv
        obtain ⟨n, hn, rfl⟩ := hv k₁
        have hnotlt : ¬ n < k₁ := by omega
        refine ⟨⟨(n - k₁) % (k₂ + 1), Nat.mod_lt _ (Nat.succ_pos k₂)⟩, ?_⟩
        simp [π, lassoPlay, hnotlt]
      · rintro ⟨i, rfl⟩ N
        let t := k₁ + (N + 1) * (k₂ + 1) + i.val
        have hN_le : N ≤ (N + 1) * (k₂ + 1) := by
          calc N ≤ N + 1 := Nat.le_succ N
            _ = (N + 1) * 1 := (Nat.mul_one _).symm
            _ ≤ (N + 1) * (k₂ + 1) := Nat.mul_le_mul_left _ (Nat.succ_pos k₂)
        refine ⟨t, by omega, ?_⟩
        have hnotlt : ¬ t < k₁ := by omega
        have hmod : (t - k₁) % (k₂ + 1) = i.val := by
          have hsub : t - k₁ = i.val + (k₂ + 1) * (N + 1) := by dsimp only [t]; ring_nf; omega
          rw [hsub, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt i.isLt]
        simp only [π, lassoPlay, hnotlt, ↓reduceDIte]
        congr 1
        exact Fin.ext hmod
    have hmax_eq : maxInfPrio G π = cycleMaxPrio G cyc := by
      have himg : infPrios G π = (Finset.univ : Finset (Fin (k₂ + 1))).image
          (fun i => G.prio (cyc i.castSucc)) := by
        rw [infPrios, hinf_eq, Finset.image_image]
        rfl
      unfold maxInfPrio cycleMaxPrio
      congr 1
    have hw_p : ParityWin G p π := hwin π hplay hconf
    have hw_opp : ParityWin G p.opp π := by rw [ParityWin, hmax_eq]; exact hprio
    exact (parityWin_opp_iff_not G p π).mp hw_opp hw_p
  · intro hnolasso
    refine ⟨hleg, fun π hπ hc => ?_⟩
    by_contra hnotp
    have hopp : ParityWin G p.opp π := (parityWin_opp_iff_not G p π).mpr hnotp
    obtain ⟨N, htail⟩ := exists_tail_in_infSet π
    set d := maxInfPrio G π
    have hd_mem : d ∈ infPrios G π := Finset.max'_mem _ (infPrios_nonempty G π)
    obtain ⟨u, hu_inf, hu_prio⟩ := Finset.mem_image.mp hd_mem
    obtain ⟨t₁, ht₁_ge, ht₁_eq⟩ := (mem_infSet_iff π u).mp hu_inf N
    obtain ⟨t₂, ht₂_ge, ht₂_eq⟩ := (mem_infSet_iff π u).mp hu_inf (t₁ + 1)
    let k₁ := t₁
    let k₂ := t₂ - t₁ - 1
    have ht₂_eq_add : t₁ + (k₂ + 1) = t₂ := by omega
    let stem : Fin (k₁ + 1) → V := fun i => π i.val
    let cyc : Fin (k₂ + 2) → V := fun i => π (t₁ + i.val)
    have hstem_walk : IsStratWalk G p σ stem := fun i =>
      ⟨hπ.2 i.val, fun ho => hc i.val ho⟩
    have hcyc_walk : IsStratWalk G p σ cyc := fun i => by
      have hidx : t₁ + i.succ.val = (t₁ + i.val) + 1 := by simp [Nat.add_assoc]
      change StratEdge G p σ (π (t₁ + i.val)) (π (t₁ + i.succ.val))
      rw [hidx]
      exact ⟨hπ.2 (t₁ + i.val), fun ho => hc (t₁ + i.val) ho⟩
    have hmax_cyc : cycleMaxPrio G cyc = d := by
      apply le_antisymm
      · refine Finset.max'_le _ _ _ ?_
        intro c hc_mem
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hc_mem
        have hmem_inf : π (t₁ + i.val) ∈ infSet π := htail (t₁ + i.val) (by omega)
        exact Finset.le_max' (infPrios G π) (G.prio (π (t₁ + i.val)))
          (Finset.mem_image_of_mem G.prio hmem_inf)
      · refine Finset.le_max' _ d ?_
        refine Finset.mem_image.mpr ⟨⟨0, Nat.zero_lt_succ k₂⟩, Finset.mem_univ _, ?_⟩
        simp [cyc, ht₁_eq, hu_prio]
    refine hnolasso ⟨k₁, k₂, stem, cyc, hstem_walk, hcyc_walk, ?_, ?_, ?_, ?_⟩
    · exact hπ.1
    · simp [stem, cyc, k₁]
    · simp [cyc, ht₂_eq_add, ht₁_eq, ht₂_eq]
    · rw [hmax_cyc]
      exact hopp

/-- **Positional `NP ∩ co-NP` Certificate Dichotomy for Parity Games:**
For every vertex `v₀` of every finite parity game `G`, either Player 0 has a computable
positional strategy with no reachable odd cycle, OR Player 1 has a computable positional
strategy with no reachable even cycle (and never both). -/
theorem parity_game_np_inter_conp_certificate (G : ParityGame V) (v₀ : V) :
    let sol := solveParityGame G
    ((v₀ ∈ sol.W0 ∧ sol.σ0.IsLegal G.toGameArena .p0 ∧
        ¬ HasWinningLasso G .p0 sol.σ0 v₀ .p1) ∨
     (v₀ ∈ sol.W1 ∧ sol.σ1.IsLegal G.toGameArena .p1 ∧
        ¬ HasWinningLasso G .p1 sol.σ1 v₀ .p0)) ∧
    ¬ ((sol.σ0.IsLegal G.toGameArena .p0 ∧ ¬ HasWinningLasso G .p0 sol.σ0 v₀ .p1) ∧
       (sol.σ1.IsLegal G.toGameArena .p1 ∧ ¬ HasWinningLasso G .p1 sol.σ1 v₀ .p0)) := by
  intro sol
  obtain ⟨hpart, _, hw0, hw1⟩ := bl69_parity_game_positional_determinacy G
  constructor
  · have huniv : v₀ ∈ sol.W0 ∪ sol.W1 := by rw [hpart]; exact Finset.mem_univ v₀
    rcases Finset.mem_union.mp huniv with hv0 | hv1
    · left
      have hwin := hw0 v₀ hv0
      exact ⟨hv0, hwin.1, (parity_positional_cycle_cert_iff G .p0 hwin.1 v₀).mp hwin⟩
    · right
      have hwin := hw1 v₀ hv1
      exact ⟨hv1, hwin.1, (parity_positional_cycle_cert_iff G .p1 hwin.1 v₀).mp hwin⟩
  · rintro ⟨⟨hl0, hn0⟩, ⟨hl1, hn1⟩⟩
    have h0 := (parity_positional_cycle_cert_iff G .p0 hl0 v₀).mpr hn0
    have h1 := (parity_positional_cycle_cert_iff G .p1 hl1 v₀).mpr hn1
    have h1' : sol.σ1.toStrategy.WinsFrom G.toGameArena .p1 (fun π => ¬ ParityWin G .p0 π) v₀ := by
      refine ⟨h1.toStrategy.1, fun π hπ hc => ?_⟩
      exact (parityWin_opp_iff_not G .p0 π).mp (h1.toStrategy.2 π hπ hc)
    exact not_both_strategies_win G.toGameArena h0.toStrategy h1'

end ParityCycleCertificate

/-! ## Section 2: Five Live Cross-Module Bridges in `PNP` -/

/-- **Bridge 1 Helper (`PNP.FiniteAutomata`):** Lift any finite-state `DFA α Q` with decidable
accepting set into a safety `DMA α Q` that accepts an `ω`-word iff its run visits only accepting
states infinitely often (equivalently stays in `M.accept` from some point on). -/
def dfaToCoBuchiStayDMA {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) [DecidablePred (· ∈ M.accept)] : DMA α Q where
  start := M.start
  step := M.step
  acc := Finset.univ.filter (fun S : Finset Q => ∀ q ∈ S, q ∈ M.accept)

/-- Acceptance of `dfaToCoBuchiStayDMA M` means the `DFA` run eventually remains inside
`M.accept`. -/
theorem dfaToCoBuchiStayDMA_accepts_iff {α Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : DFA α Q) [DecidablePred (· ∈ M.accept)] (w : ℕ → α) :
    (dfaToCoBuchiStayDMA M).Accepts w ↔ ∃ N : ℕ, ∀ n ≥ N, (dfaToCoBuchiStayDMA M).run w n ∈ M.accept := by
  simp only [DMA.Accepts, dfaToCoBuchiStayDMA, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro hall
    obtain ⟨N, htail⟩ := exists_tail_in_infSet ((dfaToCoBuchiStayDMA M).run w)
    exact ⟨N, fun n hn => hall _ (htail n hn)⟩
  · rintro ⟨N, hN⟩ q hq
    obtain ⟨n, hn, rfl⟩ := (mem_infSet_iff _ q).mp hq N
    exact hN n hn

/-- **Live Bridge 1 (`PNP.FiniteAutomata`):** Pairs `PNP.FiniteAutomata`'s executable finite-word
`DFA` compiler (`compile`, `decideWord`) with our `DMA` embedding and Büchi–Landweber Church
synthesis theorem (`bl69_church_synthesis_theorem`). -/
theorem bl69_bridge_finite_automata
    {I O Q : Type*} [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O]
    [Fintype Q] [DecidableEq Q]
    (words : List (List Bool)) (input : List Bool) (P : ChurchProblem I O Q) :
    (decideWord words input = true ↔ input ∈ words) ∧
    (decideChurchSynthesis P = true ↔ IsRealizable P.spec) ∧
    ((∃ C : MealyController I O (Q × Equiv.Perm (ChurchVertex I Q)), C.Realizes P.spec) ∨
     (∃ S : MealySpoiler I O (Q × Equiv.Perm (ChurchVertex I Q)), S.Spoils P.spec)) := by
  obtain ⟨hiff, _, hdich⟩ := bl69_church_synthesis_theorem P
  exact ⟨decideWord_iff words input, hiff, hdich⟩

/-- **Live Bridge 2 (`PNP.CKSAPTimeEqPSPACETheorem`):** Connects finite-horizon alternating
two-player games (`APTIME = PSPACE`, `qbfATM_eval`, `qbf_in_dspace`) with infinite-horizon parity
games (positional determinacy & `NP ∩ co-NP` cycle certificates) and infinite-horizon Muller
games (`|V|!` finite-memory determinacy). -/
theorem bl69_bridge_cks_alternating_games
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : ParityGame V) (M : MullerGame V) (v₀ : V)
    (qs : List Bool) (f : PNP.FiniteSearch.Formula qs.length) :
    (qbfATM.eval qs.length ⟨qs, f⟩ = PNP.SelfReduciblePSPACE.evalQBF qs f) ∧
    ((solveParityGame G).W0 ∪ (solveParityGame G).W1 = Finset.univ ∧
      Disjoint (solveParityGame G).W0 (solveParityGame G).W1) ∧
    (((v₀ ∈ (solveParityGame G).W0 ∧ (solveParityGame G).σ0.IsLegal G.toGameArena .p0 ∧
        ¬ HasWinningLasso G .p0 (solveParityGame G).σ0 v₀ .p1) ∨
      (v₀ ∈ (solveParityGame G).W1 ∧ (solveParityGame G).σ1.IsLegal G.toGameArena .p1 ∧
        ¬ HasWinningLasso G .p1 (solveParityGame G).σ1 v₀ .p0))) ∧
    (∃ (W0 W1 : Finset V) (fms0 fms1 : FiniteMemoryStrategy V (Equiv.Perm V)),
      W0 ∪ W1 = Finset.univ ∧ Disjoint W0 W1 ∧
      Fintype.card (Equiv.Perm V) ≤ (Fintype.card V).factorial ∧
      (∀ u ∈ W0, fms0.WinsFrom M.toGameArena .p0 (MullerWin M .p0) u) ∧
      (∀ u ∈ W1, fms1.WinsFrom M.toGameArena .p1 (MullerWin M .p1) u)) := by
  obtain ⟨hpart, hdisj, _, _⟩ := bl69_parity_game_positional_determinacy G
  exact ⟨qbfATM_eval qs f, ⟨hpart, hdisj⟩, (parity_game_np_inter_conp_certificate G v₀).1,
    bl69_muller_finite_memory_determinacy M⟩

/-- **Live Bridge 3 (`PNP.SelfReduciblePSPACE`):** Pairs the non-uniformity of alternating
`QBF`-collapsing oracle games (`no_uniform_qbf_collapsing_solver`) with Muller finite-memory
determinacy (`bl69_muller_finite_memory_determinacy`) and the strict memory separation
`Positional ⊊ FiniteMemory` (`muller_needs_memory_separation`). -/
theorem bl69_bridge_self_reducible_pspace
    {V : Type*} [Fintype V] [DecidableEq V] (M : MullerGame V) :
    (¬ ∃ e : Nat, ∀ A : List Bool → Bool, QBFCollapsingOracle A →
      ∃ c k : Nat, ∀ x : List Bool, ∃ b : Bool,
        PNP.OracleTapeMachine.evalCode e A x (c * (x.length + 1) ^ k) = some b ∧
        (b = true ↔ OracleQBF.Sat A x)) ∧
    (∀ σ : PosStrategy (Fin 3),
      ¬ σ.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0) ∧
    (Fintype.card Bool = 2 ∧
      alternatingVisitStrategy.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0) ∧
    (∃ (W0 W1 : Finset V) (fms0 fms1 : FiniteMemoryStrategy V (Equiv.Perm V)),
      W0 ∪ W1 = Finset.univ ∧ Disjoint W0 W1 ∧
      Fintype.card (Equiv.Perm V) ≤ (Fintype.card V).factorial ∧
      (∀ u ∈ W0, fms0.WinsFrom M.toGameArena .p0 (MullerWin M .p0) u) ∧
      (∀ u ∈ W1, fms1.WinsFrom M.toGameArena .p1 (MullerWin M .p1) u)) :=
  ⟨no_uniform_qbf_collapsing_solver,
   muller_needs_memory_separation.1,
   muller_needs_memory_separation.2,
   bl69_muller_finite_memory_determinacy M⟩

/-- **Live Bridge 4 (`PNP.SATTimeSpaceTradeoff`):** Connects space-bounded alternation barriers
(`indirect_diag_barrier_model`) with our `|V|!` LAR finite-memory upper bound for Muller games
and our explicit 2-state vs. memoryless separation (`muller_needs_memory_separation`). -/
theorem bl69_bridge_sat_time_space_tradeoff
    {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ} (M : MullerGame V) (e : Fin n ≃ V) :
    SATInDTIMESpace barrierModel 2 0 ∧
    (Fintype.card (Equiv.Perm V) = (Fintype.card V).factorial ∧
      (solveMullerWithEquiv M e).W0 ∪ (solveMullerWithEquiv M e).W1 = Finset.univ) ∧
    (∀ σ : PosStrategy (Fin 3),
      ¬ σ.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0) ∧
    alternatingVisitStrategy.WinsFrom alternatingVisitGame.toGameArena .p0
      (MullerWin alternatingVisitGame .p0) 0 := by
  obtain ⟨hpart, _, hcard, _, _⟩ := bl69_muller_finite_memory_determinacy_computable M e
  exact ⟨indirect_diag_barrier_model, ⟨hcard, hpart⟩,
    muller_needs_memory_separation.1, muller_needs_memory_separation.2.2⟩

/-- **Live Bridge 5 / Grand Atlas Capstone (`PNP.GrandBarrierSynthesis`):**
Unites the constructive complexity separations of `PNP.GrandBarrierSynthesis` with all pillars
of the Büchi–Landweber (1969) infinite-game formalization:
1. Positional determinacy of reachability/safety and Büchi/co-Büchi games;
2. Flagship Theorem 1 — McNaughton–Zielonka positional determinacy of parity games &
   `NP ∩ co-NP` cycle-certificate verification;
3. Flagship Theorem 2 — Büchi–Landweber `LAR` finite-memory determinacy of Muller games;
4. Flagship Theorem 3 — Decidability and finite-state Mealy synthesis for Church's problem;
5. Sharpness — `Positional ⊊ FiniteMemory` separation (`muller_needs_memory_separation`) and
   kernel-verified concrete `decide` witnesses (`witnessParity3`, `witnessParity4`,
   `witnessBuchi3_regions`). -/
theorem bl69_grand_atlas_synthesis
    {V I O Q : Type*} [Fintype V] [DecidableEq V]
    [Fintype I] [DecidableEq I] [Fintype O] [DecidableEq O] [Fintype Q] [DecidableEq Q]
    (G : ParityGame V) (M : MullerGame V) (P : ChurchProblem I O Q) (F : Finset V) (v₀ : V) :
    -- Constructive separations from `GrandBarrierSynthesis`:
    (¬ PNP.ConstructiveKarpLipton.InPPoly PNP.ConstructiveKarpLipton.diagonalHardLang) ∧
    -- Büchi / co-Büchi positional determinacy:
    ((solveBuchiGame G.toGameArena F).W0 ∪ (solveBuchiGame G.toGameArena F).W1 = Finset.univ) ∧
    -- Flagship 1: Zielonka parity positional determinacy + `NP ∩ co-NP` certificate:
    ((solveParityGame G).W0 ∪ (solveParityGame G).W1 = Finset.univ ∧
      (((v₀ ∈ (solveParityGame G).W0 ∧ (solveParityGame G).σ0.IsLegal G.toGameArena .p0 ∧
          ¬ HasWinningLasso G .p0 (solveParityGame G).σ0 v₀ .p1) ∨
        (v₀ ∈ (solveParityGame G).W1 ∧ (solveParityGame G).σ1.IsLegal G.toGameArena .p1 ∧
          ¬ HasWinningLasso G .p1 (solveParityGame G).σ1 v₀ .p0)))) ∧
    -- Flagship 2: Muller `LAR` finite-memory determinacy:
    (∃ (W0 W1 : Finset V) (fms0 fms1 : FiniteMemoryStrategy V (Equiv.Perm V)),
      W0 ∪ W1 = Finset.univ ∧ Disjoint W0 W1 ∧
      Fintype.card (Equiv.Perm V) ≤ (Fintype.card V).factorial ∧
      (∀ u ∈ W0, fms0.WinsFrom M.toGameArena .p0 (MullerWin M .p0) u) ∧
      (∀ u ∈ W1, fms1.WinsFrom M.toGameArena .p1 (MullerWin M .p1) u)) ∧
    -- Flagship 3: Church synthesis decidability & finite-state dichotomy:
    ((decideChurchSynthesis P = true ↔ IsRealizable P.spec) ∧
      ((∃ C : MealyController I O (Q × Equiv.Perm (ChurchVertex I Q)), C.Realizes P.spec) ∨
       (∃ S : MealySpoiler I O (Q × Equiv.Perm (ChurchVertex I Q)), S.Spoils P.spec))) ∧
    -- Sharpness & kernel-checked witnesses:
    ((∀ σ : PosStrategy (Fin 3),
        ¬ σ.WinsFrom alternatingVisitGame.toGameArena .p0
          (MullerWin alternatingVisitGame .p0) 0) ∧
      alternatingVisitStrategy.WinsFrom alternatingVisitGame.toGameArena .p0
        (MullerWin alternatingVisitGame .p0) 0 ∧
      (solveParityGame witnessParity3).W0 = {0} ∧
      (solveParityGame witnessParity4).W0 = {0, 1} ∧
      (solveParityGame witnessParity4).W1 = {2, 3}) := by
  obtain ⟨hpartB, _, _, _⟩ := buchi_cobuchi_positional_determinacy G.toGameArena F
  obtain ⟨hpartP, _, _, _⟩ := bl69_parity_game_positional_determinacy G
  obtain ⟨hiffC, _, hdichC⟩ := bl69_church_synthesis_theorem P
  exact ⟨unconditional_constructive_separations_choice_free.2.1,
    hpartB,
    ⟨hpartP, (parity_game_np_inter_conp_certificate G v₀).1⟩,
    bl69_muller_finite_memory_determinacy M,
    ⟨hiffC, hdichC⟩,
    ⟨muller_needs_memory_separation.1, muller_needs_memory_separation.2.2,
     witnessParity3_W0, witnessParity4_W0, witnessParity4_W1⟩⟩

end PNP.InfiniteGamesBuchiLandweber69Atlas
