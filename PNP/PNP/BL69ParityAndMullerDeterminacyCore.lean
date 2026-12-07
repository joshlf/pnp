/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
import Mathlib.GroupTheory.Perm.Basic
import PNP.BL69InfiniteGameArenaCore

/-!
# Parity-Game Positional Determinacy (Zielonka) and Muller Finite-Memory Determinacy (LAR)

This module establishes the two central determinacy theorems behind Büchi and Landweber's
landmark paper *"Solving sequential conditions by finite-state strategies"*, *Transactions of the
American Mathematical Society* **138**:295–311 (1969), `doi:10.1090/s0002-9947-1969-0280205-0`,
incorporating the modern McNaughton–Zielonka (1993, 1998) recursive attractor algorithm for parity
games and the Gurevich–Harrington (1982) Latest Appearance Record (`LAR`) reduction for Muller
games.

## Main Contents

1. **Parity Games & Zielonka's Recursive Attractor Solver (`ParityGame`, `solveParityGame`):**
   - Concrete finite parity games `ParityGame V` extending `GameArena V` with priority function
     `prio : V → ℕ`; Player 0 wins iff the maximum infinitely-often priority `maxInfPrio G π` is
     even, and Player 1 wins iff it is odd.
   - Computable Zielonka recursive attractor solver `solveParityOn` / `solveParityGame` with
     explicit well-founded recursion on `A.card`.
   - **Flagship Theorem 1 (`bl69_parity_game_positional_determinacy`):** Every finite parity game
     partitions `Finset.univ = W₀ ⊔ W₁` with computable positional winning strategies `σ₀` and
     `σ₁` for both players.
2. **Muller Games & Latest Appearance Record (`LAR`) Reduction (`MullerGame`, `larParityGame`):**
   - Concrete finite Muller games `MullerGame V` with acceptance family `acc : Finset (Finset V)`
     where Player 0 wins iff `infSet π ∈ G.acc`.
   - Explicit move-to-front permutation update `larUpdate` on `Equiv.Perm V` and product parity
     arena `larParityGame G e : ParityGame (V × Equiv.Perm V)`.
   - Exact LAR invariant and parity-Muller correspondence (`larLiftPlay_parityWin_iff`): the
     lifted play satisfies the LAR parity condition iff the base play satisfies the Muller
     condition.
   - **Flagship Theorem 2 (`bl69_muller_finite_memory_determinacy`):** Every finite Muller game
     partitions `Finset.univ = W₀ ⊔ W₁` with finite-memory winning strategies of memory size
     `Fintype.card (Equiv.Perm V) = (Fintype.card V).factorial` for both players, together with a
     100% computable solver `solveMullerWithEquiv` given any enumeration `e : Fin n ≃ V`.
-/

namespace PNP.BL69ParityAndMullerDeterminacyCore

open PNP.BL69InfiniteGameArenaCore

/-! ## Section 1: Parity Games and Winning Conditions -/

/-- A finite two-player parity game over vertex type `V`, extending `GameArena V` with a natural
number priority assignment `prio : V → ℕ`. -/
structure ParityGame (V : Type*) [Fintype V] [DecidableEq V] extends GameArena V where
  -- Priority (color) assigned to each vertex.
  prio : V → ℕ

/-- The player favored by priority `c`: Player 0 for even priorities, Player 1 for odd priorities. -/
def prioOwner (c : ℕ) : Player :=
  if c % 2 = 0 then .p0 else .p1

/-- `prioOwner c = .p0` iff `c` is even. -/
theorem prioOwner_eq_p0_iff (c : ℕ) : prioOwner c = .p0 ↔ c % 2 = 0 := by
  unfold prioOwner
  split_ifs with h
  · simp [h]
  · simp [h]

/-- `prioOwner c = .p1` iff `c` is odd. -/
theorem prioOwner_eq_p1_iff (c : ℕ) : prioOwner c = .p1 ↔ c % 2 = 1 := by
  unfold prioOwner
  split_ifs with h
  · constructor
    · intro h0; cases h0
    · intro h1; omega
  · constructor
    · intro _; omega
    · intro _; rfl

/-- `prioOwner` maps `2 * k` to `.p0`. -/
@[simp] theorem prioOwner_two_mul (k : ℕ) : prioOwner (2 * k) = .p0 := by
  rw [prioOwner_eq_p0_iff]
  omega

/-- `prioOwner` maps `2 * k + 1` to `.p1`. -/
@[simp] theorem prioOwner_two_mul_add_one (k : ℕ) : prioOwner (2 * k + 1) = .p1 := by
  rw [prioOwner_eq_p1_iff]
  omega

section ParityCore

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of priorities occurring infinitely often along play `π`. -/
noncomputable def infPrios (G : ParityGame V) (π : Play V) : Finset ℕ :=
  (infSet π).image G.prio

/-- Every infinite play visits at least one priority infinitely often. -/
theorem infPrios_nonempty (G : ParityGame V) (π : Play V) : (infPrios G π).Nonempty :=
  (infSet_nonempty π).image G.prio

/-- The maximum priority occurring infinitely often along play `π`. -/
noncomputable def maxInfPrio (G : ParityGame V) (π : Play V) : ℕ :=
  (infPrios G π).max' (infPrios_nonempty G π)

/-- Parity winning condition for player `p`: the maximum infinitely-often priority has parity
owned by `p`. -/
def ParityWin (G : ParityGame V) (p : Player) (π : Play V) : Prop :=
  prioOwner (maxInfPrio G π) = p

/-- Player 0 wins a parity play iff `maxInfPrio G π` is even. -/
theorem parityWin_p0_iff (G : ParityGame V) (π : Play V) :
    ParityWin G .p0 π ↔ Even (maxInfPrio G π) := by
  rw [ParityWin, prioOwner_eq_p0_iff, Nat.even_iff]

/-- Player 1 wins a parity play iff `maxInfPrio G π` is odd. -/
theorem parityWin_p1_iff (G : ParityGame V) (π : Play V) :
    ParityWin G .p1 π ↔ Odd (maxInfPrio G π) := by
  rw [ParityWin, prioOwner_eq_p1_iff, Nat.odd_iff]

/-- The parity winning conditions of `p` and `p.opp` are exact complements. -/
theorem parityWin_opp_iff_not (G : ParityGame V) (p : Player) (π : Play V) :
    ParityWin G p.opp π ↔ ¬ ParityWin G p π := by
  unfold ParityWin
  exact Player.ne_iff_eq_opp.symm

/-- Shifting a play by a finite prefix preserves `maxInfPrio`. -/
theorem maxInfPrio_shift (G : ParityGame V) (π : Play V) (k : ℕ) :
    maxInfPrio G (fun n => π (k + n)) = maxInfPrio G π := by
  have hEq : infPrios G (fun n => π (k + n)) = infPrios G π := by
    simp [infPrios, infSet_shift]
  unfold maxInfPrio
  congr 1

/-- Shifting a play by a finite prefix preserves `ParityWin`. -/
theorem parityWin_shift (G : ParityGame V) (p : Player) (π : Play V) (k : ℕ) :
    ParityWin G p (fun n => π (k + n)) ↔ ParityWin G p π := by
  rw [ParityWin, ParityWin, maxInfPrio_shift]

/-- Characterization of `maxInfPrio G π = d`: every infinitely-often vertex has priority `≤ d`,
and at least one infinitely-often vertex achieves priority `d`. -/
theorem maxInfPrio_eq_of_le_and_mem (G : ParityGame V) (π : Play V) {d : ℕ}
    (hle : ∀ v ∈ infSet π, G.prio v ≤ d)
    (hmem : ∃ v ∈ infSet π, G.prio v = d) :
    maxInfPrio G π = d := by
  apply le_antisymm
  · refine Finset.max'_le _ _ _ ?_
    intro c hc
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hc
    exact hle v hv
  · obtain ⟨v, hv, hvd⟩ := hmem
    refine Finset.le_max' _ _ ?_
    exact Finset.mem_image.mpr ⟨v, hv, hvd⟩

/-- If a play stays in a set `A` of priority at most `d` and visits priority `d` infinitely often,
then `maxInfPrio G π = d` and `prioOwner d` wins. -/
theorem parityWin_of_le_and_infOften_eq (G : ParityGame V) {A : Finset V} {π : Play V} {d : ℕ}
    (hA : ∀ n : ℕ, π n ∈ A)
    (hbound : ∀ v ∈ A, G.prio v ≤ d)
    (hinf : ∀ N : ℕ, ∃ n ≥ N, G.prio (π n) = d) :
    ParityWin G (prioOwner d) π := by
  have hmax : maxInfPrio G π = d := by
    apply maxInfPrio_eq_of_le_and_mem
    · intro v hv
      obtain ⟨n, _, rfl⟩ := (mem_infSet_iff π v).mp hv 0
      exact hbound (π n) (hA n)
    · obtain ⟨N, htail⟩ := exists_tail_in_infSet π
      obtain ⟨n, hn, hd⟩ := hinf N
      exact ⟨π n, htail n hn, hd⟩
  rw [ParityWin, hmax]

/-! ## Section 2: Zielonka's Recursive Attractor Solver and Positional Determinacy -/

end ParityCore

section ParitySolutionOps

variable {V : Type*}

/-- Output bundle of the Zielonka parity-game solver: a partition `W0 ⊔ W1` with positional
winning strategies `σ0` (for Player 0) and `σ1` (for Player 1). -/
structure ParitySolution (V : Type*) where
  -- Winning region for Player 0 (Even).
  W0 : Finset V
  -- Winning region for Player 1 (Odd).
  W1 : Finset V
  -- Positional winning strategy for Player 0 on `W0`.
  σ0 : PosStrategy V
  -- Positional winning strategy for Player 1 on `W1`.
  σ1 : PosStrategy V

/-- Extract player `p`'s winning region from a `ParitySolution`. -/
def ParitySolution.winSet (sol : ParitySolution V) : Player → Finset V
  | .p0 => sol.W0
  | .p1 => sol.W1

/-- Extract player `p`'s positional strategy from a `ParitySolution`. -/
def ParitySolution.strat (sol : ParitySolution V) : Player → PosStrategy V
  | .p0 => sol.σ0
  | .p1 => sol.σ1

/-- Construct a `ParitySolution` symmetrically from player `p`'s region/strategy and `p.opp`'s
region/strategy. -/
def ParitySolution.mkFor (p : Player) (Wp Wopp : Finset V) (σp σopp : PosStrategy V) :
    ParitySolution V :=
  match p with
  | .p0 => ⟨Wp, Wopp, σp, σopp⟩
  | .p1 => ⟨Wopp, Wp, σopp, σp⟩

/-- `mkFor` stores `Wp` in player `p`'s winning region slot. -/
@[simp] theorem ParitySolution.winSet_mkFor_self (p : Player) (Wp Wopp : Finset V)
    (σp σopp : PosStrategy V) :
    (ParitySolution.mkFor p Wp Wopp σp σopp).winSet p = Wp := by
  cases p <;> rfl

/-- `mkFor` stores `Wopp` in `p.opp`'s winning region slot. -/
@[simp] theorem ParitySolution.winSet_mkFor_opp (p : Player) (Wp Wopp : Finset V)
    (σp σopp : PosStrategy V) :
    (ParitySolution.mkFor p Wp Wopp σp σopp).winSet p.opp = Wopp := by
  cases p <;> rfl

/-- `mkFor` stores `σp` in player `p`'s strategy slot. -/
@[simp] theorem ParitySolution.strat_mkFor_self (p : Player) (Wp Wopp : Finset V)
    (σp σopp : PosStrategy V) :
    (ParitySolution.mkFor p Wp Wopp σp σopp).strat p = σp := by
  cases p <;> rfl

/-- `mkFor` stores `σopp` in `p.opp`'s strategy slot. -/
@[simp] theorem ParitySolution.strat_mkFor_opp (p : Player) (Wp Wopp : Finset V)
    (σp σopp : PosStrategy V) :
    (ParitySolution.mkFor p Wp Wopp σp σopp).strat p.opp = σopp := by
  cases p <;> rfl

end ParitySolutionOps

section ZielonkaSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Symmetry helper: a partition and winning invariant for `(p, p.opp)` yields the canonical
`(p0, p1)` invariant. -/
theorem paritySolution_invariant_of_player (G : ParityGame V) (A : Finset V) (p : Player)
    (sol : ParitySolution V)
    (hpart : sol.winSet p ∪ sol.winSet p.opp = A)
    (hdisj : Disjoint (sol.winSet p) (sol.winSet p.opp))
    (hwinp : (sol.strat p).WinsOnRegion G.toGameArena A p (ParityWin G p) (sol.winSet p))
    (hwinopp : (sol.strat p.opp).WinsOnRegion G.toGameArena A p.opp
      (ParityWin G p.opp) (sol.winSet p.opp)) :
    sol.W0 ∪ sol.W1 = A ∧
    Disjoint sol.W0 sol.W1 ∧
    sol.σ0.WinsOnRegion G.toGameArena A .p0 (ParityWin G .p0) sol.W0 ∧
    sol.σ1.WinsOnRegion G.toGameArena A .p1 (ParityWin G .p1) sol.W1 := by
  cases p with
  | p0 => exact ⟨hpart, hdisj, hwinp, hwinopp⟩
  | p1 =>
      exact ⟨by rw [Finset.union_comm]; exact hpart, hdisj.symm, hwinopp, hwinp⟩

/-- Converse symmetry helper: extract `(p, p.opp)` invariants from a `(p0, p1)` invariant. -/
theorem paritySolution_invariant_to_player (G : ParityGame V) (A : Finset V) (p : Player)
    (sol : ParitySolution V)
    (h : sol.W0 ∪ sol.W1 = A ∧
      Disjoint sol.W0 sol.W1 ∧
      sol.σ0.WinsOnRegion G.toGameArena A .p0 (ParityWin G .p0) sol.W0 ∧
      sol.σ1.WinsOnRegion G.toGameArena A .p1 (ParityWin G .p1) sol.W1) :
    sol.winSet p ∪ sol.winSet p.opp = A ∧
    Disjoint (sol.winSet p) (sol.winSet p.opp) ∧
    (sol.strat p).WinsOnRegion G.toGameArena A p (ParityWin G p) (sol.winSet p) ∧
    (sol.strat p.opp).WinsOnRegion G.toGameArena A p.opp
      (ParityWin G p.opp) (sol.winSet p.opp) := by
  rcases h with ⟨hpart, hdisj, h0, h1⟩
  cases p with
  | p0 => exact ⟨hpart, hdisj, h0, h1⟩
  | p1 => exact ⟨by rw [Finset.union_comm]; exact hpart, hdisj.symm, h1, h0⟩

/-- **Winning Region Closure Lemma:** Given a positional solution on sub-arena `A` where `p`
wins on `W_p` with `σ_p` and `p.opp` wins on `W_opp` with `σ_opp` (`W_p ∪ W_opp = A`), once a
play in `A` enters `W_opp` and conforms to `σ_opp`, neither player can move it into `W_p`. -/
theorem parity_winRegion_closed (G : ParityGame V) {A Wp Wopp : Finset V} {p : Player}
    {σp σopp : PosStrategy V}
    (hpart : Wp ∪ Wopp = A)
    (hwinp : σp.WinsOnRegion G.toGameArena A p (ParityWin G p) Wp)
    (hwinopp : σopp.WinsOnRegion G.toGameArena A p.opp (ParityWin G p.opp) Wopp) :
    (∀ v ∈ Wopp, G.owner v = p → ∀ w ∈ G.moves v ∩ A, w ∈ Wopp) ∧
    (∀ v ∈ Wopp, G.owner v = p.opp → σopp v ∈ Wopp) := by
  let σ0 : PosStrategy V := match p with | .p0 => σp | .p1 => σopp
  let σ1 : PosStrategy V := match p with | .p0 => σopp | .p1 => σp
  have hσ0_leg : σ0.IsLegalOn G.toGameArena A .p0 := by
    cases p with
    | p0 => exact hwinp.1
    | p1 => exact hwinopp.1
  have hσ1_leg : σ1.IsLegalOn G.toGameArena A .p1 := by
    cases p with
    | p0 => exact hwinopp.1
    | p1 => exact hwinp.1
  have hstep_stay : ∀ v ∈ Wopp, ∀ w ∈ G.moves v ∩ A,
      (G.owner v = p.opp → w = σopp v) → w ∈ Wopp := by
    intro v hv w hw hconf
    have hwA : w ∈ A := (Finset.mem_inter.mp hw).2
    rw [← hpart] at hwA
    rcases Finset.mem_union.mp hwA with hwP | hwOpp
    · exfalso
      let πtail : Play V := inducedPosPlay G.toGameArena σ0 σ1 w
      let π : Play V := fun n => match n with | 0 => v | k + 1 => πtail k
      have hvA : v ∈ A := by rw [← hpart]; exact Finset.mem_union_right _ hv
      have htail_play : IsPlayIn G.toGameArena A w πtail :=
        inducedPosPlay_isPlayIn G.toGameArena hσ0_leg hσ1_leg (Finset.mem_inter.mp hw).2
      have hπ_play : IsPlayIn G.toGameArena A v π := by
        refine ⟨⟨rfl, fun n => ?_⟩, fun n => ?_⟩
        · cases n with
          | zero => exact (Finset.mem_inter.mp hw).1
          | succ k => exact htail_play.1.2 k
        · cases n with
          | zero => exact hvA
          | succ k => exact htail_play.2 k
      have htail_conf_p : σp.Conforms G.toGameArena p πtail := by
        cases p with
        | p0 => exact inducedPosPlay_conforms_p0 G.toGameArena σ0 σ1 w
        | p1 => exact inducedPosPlay_conforms_p1 G.toGameArena σ0 σ1 w
      have htail_conf_opp : σopp.Conforms G.toGameArena p.opp πtail := by
        cases p with
        | p0 => exact inducedPosPlay_conforms_p1 G.toGameArena σ0 σ1 w
        | p1 => exact inducedPosPlay_conforms_p0 G.toGameArena σ0 σ1 w
      have hπ_conf_opp : σopp.Conforms G.toGameArena p.opp π := by
        intro n ho
        cases n with
        | zero => exact hconf ho
        | succ k => exact htail_conf_opp k ho
      have hw_p : ParityWin G p πtail := hwinp.2 w hwP πtail htail_play htail_conf_p
      have hw_opp : ParityWin G p.opp π := hwinopp.2 v hv π hπ_play hπ_conf_opp
      have hshift : ParityWin G p π := by
        have hEq : (fun k => π (1 + k)) = πtail := by
          funext k
          simp [π, Nat.add_comm]
        rw [← parityWin_shift G p π 1, hEq]
        exact hw_p
      exact (parityWin_opp_iff_not G p π).mp hw_opp hshift
    · exact hwOpp
  refine ⟨fun v hv ho w hw => hstep_stay v hv w hw (fun hopp =>
    absurd (ho.symm.trans hopp) (Player.ne_opp p)), fun v hv ho => ?_⟩
  have hvA : v ∈ A := by rw [← hpart]; exact Finset.mem_union_right _ hv
  have hleg := hwinopp.1 v hvA ho
  exact hstep_stay v hv (σopp v) (Finset.mem_inter.mpr hleg) (fun _ => rfl)

/-- Fuel-indexed structurally recursive McNaughton–Zielonka attractor solver for parity games on
sub-arena `A` (kernel-reducible for `decide`/`rfl` witnesses). -/
def solveParityFuel (G : ParityGame V) : ℕ → Finset V → ParitySolution V
  | 0, _ => ⟨∅, ∅, id, id⟩
  | fuel + 1, A =>
      if hA : A.Nonempty then
        let d := (A.image G.prio).max' (hA.image G.prio)
        let p := prioOwner d
        let D := A.filter (fun v => G.prio v = d)
        let X := attractorOn G.toGameArena A p D
        let sub1 := solveParityFuel G fuel (A \ X)
        let Wopp1 := sub1.winSet p.opp ∩ A
        if Wopp1.Nonempty then
          let Y := attractorOn G.toGameArena A p.opp Wopp1
          let sub2 := solveParityFuel G fuel (A \ Y)
          ParitySolution.mkFor p
            (sub2.winSet p)
            (sub2.winSet p.opp ∪ Y)
            (fun v => if v ∈ A \ Y then sub2.strat p v else G.toGameArena.pickMoveIn A v)
            (fun v =>
              if v ∈ Wopp1 then sub1.strat p.opp v
              else if v ∈ Y then attrStrategyOn G.toGameArena A p.opp Wopp1 v
              else sub2.strat p.opp v)
        else
          ParitySolution.mkFor p
            A
            ∅
            (fun v =>
              if v ∈ A \ X then sub1.strat p v
              else if v ∈ D then G.toGameArena.pickMoveIn A v
              else attrStrategyOn G.toGameArena A p D v)
            (fun v => G.toGameArena.pickMoveIn A v)
      else
        ⟨∅, ∅, id, id⟩

/-- Computable McNaughton–Zielonka recursive attractor solver for parity games on sub-arena `A`. -/
def solveParityOn (G : ParityGame V) (A : Finset V) : ParitySolution V :=
  solveParityFuel G A.card A

/-- Global Zielonka parity-game solver on `Finset.univ`. -/
def solveParityGame (G : ParityGame V) : ParitySolution V :=
  solveParityOn G Finset.univ

/-- Correctness of Zielonka's solver `solveParityFuel` on every sub-arena `A` with `A.card ≤ k`. -/
theorem solveParityFuel_spec (G : ParityGame V) :
    ∀ (k : ℕ) (A : Finset V), A.card ≤ k → IsSubarena G.toGameArena A →
      let sol := solveParityFuel G k A
      sol.W0 ∪ sol.W1 = A ∧
      Disjoint sol.W0 sol.W1 ∧
      sol.σ0.WinsOnRegion G.toGameArena A .p0 (ParityWin G .p0) sol.W0 ∧
      sol.σ1.WinsOnRegion G.toGameArena A .p1 (ParityWin G .p1) sol.W1 := by
  intro k
  induction k with
  | zero =>
      intro A hcard _
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hA_empty
      refine ⟨by simp [solveParityFuel], by simp [solveParityFuel],
        ⟨fun v hv => absurd hv (Finset.notMem_empty v),
         fun v hv => absurd hv (Finset.notMem_empty v)⟩,
        ⟨fun v hv => absurd hv (Finset.notMem_empty v),
         fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
  | succ k ih =>
      intro A hcard hA_sub
      dsimp only [solveParityFuel]
      by_cases hA : A.Nonempty
      · simp only [hA, ↓reduceDIte]
        set d := (A.image G.prio).max' (hA.image G.prio)
        set p := prioOwner d
        set D := A.filter (fun v => G.prio v = d)
        set X := attractorOn G.toGameArena A p D
        set A1 := A \ X
        have hd_bound : ∀ v ∈ A, G.prio v ≤ d := fun v hv =>
          Finset.le_max' (A.image G.prio) (G.prio v) (Finset.mem_image_of_mem G.prio hv)
        have hD_sub : D ⊆ A := Finset.filter_subset _ A
        have hD_ne : D.Nonempty := by
          obtain ⟨v, hvA, hvd⟩ := Finset.mem_image.mp (Finset.max'_mem _ (hA.image G.prio))
          exact ⟨v, Finset.mem_filter.mpr ⟨hvA, hvd⟩⟩
        have hD_sub_X : D ⊆ X := target_subset_attractorOn G.toGameArena p hD_sub
        have hX_sub : X ⊆ A := attractorOn_subset G.toGameArena A p D
        have htrap1 : IsTrapOn G.toGameArena A p A1 := sdiff_attractorOn_isTrapOn G.toGameArena p D
        have hA1_sub : IsSubarena G.toGameArena A1 := htrap1.isSubarena hA_sub
        have hcard1 : A1.card ≤ k := by
          obtain ⟨v, hvD⟩ := hD_ne
          have hvA : v ∈ A := hD_sub hvD
          have hvX : v ∈ X := hD_sub_X hvD
          have hlt : A1.card < A.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
              have : v ∈ A1 := heq.symm ▸ hvA
              exact (Finset.mem_sdiff.mp this).2 hvX⟩)
          omega
        set sub1 := solveParityFuel G k A1
        obtain ⟨hpart1, hdisj1, hwinp1, hwinopp1⟩ :=
          paritySolution_invariant_to_player G A1 p sub1 (ih A1 hcard1 hA1_sub)
        have hWopp1_sub_A1 : sub1.winSet p.opp ⊆ A1 := by
          rw [← hpart1]; exact Finset.subset_union_right
        have hWopp1_inter : sub1.winSet p.opp ∩ A = sub1.winSet p.opp :=
          Finset.inter_eq_left.mpr (hWopp1_sub_A1.trans Finset.sdiff_subset)
        by_cases hW : (sub1.winSet p.opp ∩ A).Nonempty
        · -- Branch 2: `Wopp1` is non-empty
          simp only [hW, ↓reduceIte]
          set Wopp1 := sub1.winSet p.opp ∩ A
          set Y := attractorOn G.toGameArena A p.opp Wopp1
          set A2 := A \ Y
          have hWopp1_eq : Wopp1 = sub1.winSet p.opp := hWopp1_inter
          have hWopp1_sub_Y : Wopp1 ⊆ Y :=
            target_subset_attractorOn G.toGameArena p.opp Finset.inter_subset_right
          have hY_sub : Y ⊆ A := attractorOn_subset G.toGameArena A p.opp Wopp1
          have htrap2 : IsTrapOn G.toGameArena A p.opp A2 :=
            sdiff_attractorOn_isTrapOn G.toGameArena p.opp Wopp1
          have hA2_sub : IsSubarena G.toGameArena A2 := htrap2.isSubarena hA_sub
          have hcard2 : A2.card ≤ k := by
            obtain ⟨u, hu⟩ := hW
            have huA : u ∈ A := (Finset.mem_inter.mp hu).2
            have huY : u ∈ Y := hWopp1_sub_Y hu
            have hlt : A2.card < A.card := Finset.card_lt_card
              (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
                have : u ∈ A2 := heq.symm ▸ huA
                exact (Finset.mem_sdiff.mp this).2 huY⟩)
            omega
          set sub2 := solveParityFuel G k A2
          obtain ⟨hpart2, hdisj2, hwinp2, hwinopp2⟩ :=
            paritySolution_invariant_to_player G A2 p sub2 (ih A2 hcard2 hA2_sub)
          have hWp2_sub : sub2.winSet p ⊆ A2 := by rw [← hpart2]; exact Finset.subset_union_left
          have hWopp2_sub : sub2.winSet p.opp ⊆ A2 := by
            rw [← hpart2]; exact Finset.subset_union_right
          have hclosed1 := parity_winRegion_closed G hpart1 hwinp1 hwinopp1
          apply paritySolution_invariant_of_player G A p
          · simp only [ParitySolution.winSet_mkFor_self, ParitySolution.winSet_mkFor_opp]
            ext v
            simp only [Finset.mem_union]
            constructor
            · rintro (hv | hv | hv)
              · exact (Finset.mem_sdiff.mp (hWp2_sub hv)).1
              · exact (Finset.mem_sdiff.mp (hWopp2_sub hv)).1
              · exact hY_sub hv
            · intro hv
              by_cases hvY : v ∈ Y
              · exact Or.inr (Or.inr hvY)
              · have hvA2 : v ∈ A2 := Finset.mem_sdiff.mpr ⟨hv, hvY⟩
                rw [← hpart2] at hvA2
                rcases Finset.mem_union.mp hvA2 with hp2 | hopp2
                · exact Or.inl hp2
                · exact Or.inr (Or.inl hopp2)
          · simp only [ParitySolution.winSet_mkFor_self, ParitySolution.winSet_mkFor_opp]
            refine Finset.disjoint_union_right.mpr ⟨hdisj2, ?_⟩
            exact Finset.disjoint_left.mpr (fun v hv hvY => (Finset.mem_sdiff.mp (hWp2_sub hv)).2 hvY)
          · simp only [ParitySolution.winSet_mkFor_self, ParitySolution.strat_mkFor_self]
            refine ⟨?_, ?_⟩
            · intro v hv ho
              dsimp only
              split_ifs with hvA2
              · obtain ⟨hm, hmA2⟩ := hwinp2.1 v hvA2 ho
                exact ⟨hm, (Finset.mem_sdiff.mp hmA2).1⟩
              · exact G.toGameArena.pickMoveIn_subarena hA_sub hv
            · intro v₀ hv₀ π hπ hc
              have hstayA2 : ∀ n : ℕ, π n ∈ A2 := by
                intro n
                induction n with
                | zero => rw [hπ.1.1]; exact hWp2_sub hv₀
                | succ n ihn =>
                    rcases Player.eq_or_eq_opp (G.owner (π n)) p with ho | ho
                    · rw [hc n ho]
                      change (if π n ∈ A2 then sub2.strat p (π n)
                        else G.toGameArena.pickMoveIn A (π n)) ∈ A2
                      simp only [ihn, ↓reduceIte]
                      exact (hwinp2.1 (π n) ihn ho).2
                    · exact htrap2.2.1 (π n) ihn ho (π (n + 1))
                        (Finset.mem_inter.mpr ⟨hπ.1.2 n, hπ.2 (n + 1)⟩)
              have hc2 : (sub2.strat p).Conforms G.toGameArena p π := by
                intro n ho
                have hstep := hc n ho
                change π (n + 1) = (if π n ∈ A2 then sub2.strat p (π n)
                  else G.toGameArena.pickMoveIn A (π n)) at hstep
                simp only [hstayA2 n, ↓reduceIte] at hstep
                exact hstep
              exact hwinp2.2 v₀ hv₀ π ⟨hπ.1, hstayA2⟩ hc2
          · simp only [ParitySolution.winSet_mkFor_opp, ParitySolution.strat_mkFor_opp]
            refine ⟨?_, ?_⟩
            · intro v hv ho
              dsimp only
              split_ifs with hvW hvY
              · have hvA1 : v ∈ A1 := hWopp1_sub_A1 (hWopp1_eq ▸ hvW)
                obtain ⟨hm, hmA1⟩ := hwinopp1.1 v hvA1 ho
                exact ⟨hm, (Finset.mem_sdiff.mp hmA1).1⟩
              · exact attrStrategyOn_isLegalOn G.toGameArena hA_sub p.opp Wopp1 v hv ho
              · have hvA2 : v ∈ A2 := Finset.mem_sdiff.mpr ⟨hv, hvY⟩
                obtain ⟨hm, hmA2⟩ := hwinopp2.1 v hvA2 ho
                exact ⟨hm, (Finset.mem_sdiff.mp hmA2).1⟩
            · intro v₀ hv₀ π hπ hc
              by_cases hev : ∃ m : ℕ, π m ∈ Y
              · obtain ⟨m, hm⟩ := hev
                have hreach : ∃ t ≥ m, π t ∈ Wopp1 := by
                  suffices hs : ∀ r : ℕ, ∀ t : ℕ, π t ∈ Y →
                      attrRankOn G.toGameArena A p.opp Wopp1 (π t) ≤ r →
                      ∃ u ≥ t, π u ∈ Wopp1 by
                    exact hs (attrRankOn G.toGameArena A p.opp Wopp1 (π m)) m hm (Nat.le_refl _)
                  intro r
                  induction r with
                  | zero =>
                      intro t ht hr
                      have hr0 : attrRankOn G.toGameArena A p.opp Wopp1 (π t) = 0 :=
                        Nat.eq_zero_of_le_zero hr
                      have hmem := (attrRankOn_eq_zero_iff G.toGameArena A p.opp Wopp1 ht).mp hr0
                      exact ⟨t, Nat.le_refl t, (Finset.mem_inter.mp hmem).1⟩
                  | succ r ihr =>
                      intro t ht hr
                      by_cases htW : π t ∈ Wopp1
                      · exact ⟨t, Nat.le_refl t, htW⟩
                      · have hstep := attrStrategyOn_step_rank G.toGameArena p.opp Wopp1 ht htW
                          (Finset.mem_inter.mpr ⟨hπ.1.2 t, hπ.2 (t + 1)⟩)
                          (fun ho => by
                            have h1 := hc t ho
                            change π (t + 1) = (if π t ∈ Wopp1 then sub1.strat p.opp (π t)
                              else if π t ∈ Y then attrStrategyOn G.toGameArena A p.opp Wopp1 (π t)
                              else sub2.strat p.opp (π t)) at h1
                            simp only [htW, ht, ↓reduceIte] at h1
                            exact h1)
                        obtain ⟨u, hu, huW⟩ := ihr (t + 1) hstep.1 (by omega)
                        exact ⟨u, by omega, huW⟩
                obtain ⟨t, _, htW⟩ := hreach
                have hstayW : ∀ j : ℕ, π (t + j) ∈ sub1.winSet p.opp := by
                  intro j
                  induction j with
                  | zero => simpa [hWopp1_eq] using htW
                  | succ j ihj =>
                      rw [← Nat.add_assoc]
                      have hA1j : π (t + j) ∈ A1 := hWopp1_sub_A1 ihj
                      rcases Player.eq_or_eq_opp (G.owner (π (t + j))) p with ho | ho
                      · have hnextA1 : π (t + j + 1) ∈ A1 :=
                          htrap1.2.1 (π (t + j)) hA1j ho (π (t + j + 1))
                            (Finset.mem_inter.mpr ⟨hπ.1.2 (t + j), hπ.2 (t + j + 1)⟩)
                        exact hclosed1.1 (π (t + j)) ihj ho (π (t + j + 1))
                          (Finset.mem_inter.mpr ⟨hπ.1.2 (t + j), hnextA1⟩)
                      · have h1 := hc (t + j) ho
                        have hmemW : π (t + j) ∈ Wopp1 := hWopp1_eq.symm ▸ ihj
                        change π (t + j + 1) = (if π (t + j) ∈ Wopp1 then
                          sub1.strat p.opp (π (t + j))
                          else if π (t + j) ∈ Y then
                            attrStrategyOn G.toGameArena A p.opp Wopp1 (π (t + j))
                          else sub2.strat p.opp (π (t + j))) at h1
                        simp only [hmemW, ↓reduceIte] at h1
                        rw [h1]
                        exact hclosed1.2 (π (t + j)) ihj ho
                have hplay1 : IsPlayIn G.toGameArena A1 (π t) (fun j => π (t + j)) :=
                  ⟨hπ.1.shift t, fun j => hWopp1_sub_A1 (hstayW j)⟩
                have hc1 : (sub1.strat p.opp).Conforms G.toGameArena p.opp (fun j => π (t + j)) := by
                  intro j ho
                  have h1 := hc (t + j) ho
                  have hmemW : π (t + j) ∈ Wopp1 := hWopp1_eq.symm ▸ hstayW j
                  change π (t + j + 1) = (if π (t + j) ∈ Wopp1 then
                    sub1.strat p.opp (π (t + j))
                    else if π (t + j) ∈ Y then
                      attrStrategyOn G.toGameArena A p.opp Wopp1 (π (t + j))
                    else sub2.strat p.opp (π (t + j))) at h1
                  simp only [hmemW, ↓reduceIte] at h1
                  simpa [Nat.add_assoc] using h1
                have hw_shift := hwinopp1.2 (π t) (by simpa using hstayW 0)
                  (fun j => π (t + j)) hplay1 hc1
                exact (parityWin_shift G p.opp π t).mp hw_shift
              · push Not at hev
                have hstayA2 : ∀ n : ℕ, π n ∈ A2 := fun n => Finset.mem_sdiff.mpr ⟨hπ.2 n, hev n⟩
                have hv₀W : v₀ ∈ sub2.winSet p.opp := by
                  rcases Finset.mem_union.mp hv₀ with h2 | hY
                  · exact h2
                  · exact absurd (by rwa [← hπ.1.1] at hY) (hev 0)
                have hc2 : (sub2.strat p.opp).Conforms G.toGameArena p.opp π := by
                  intro n ho
                  have hnY : π n ∉ Y := hev n
                  have hnW : π n ∉ Wopp1 := fun hw => hnY (hWopp1_sub_Y hw)
                  have h1 := hc n ho
                  change π (n + 1) = (if π n ∈ Wopp1 then sub1.strat p.opp (π n)
                    else if π n ∈ Y then attrStrategyOn G.toGameArena A p.opp Wopp1 (π n)
                    else sub2.strat p.opp (π n)) at h1
                  simp only [hnW, hnY, ↓reduceIte] at h1
                  exact h1
                exact hwinopp2.2 v₀ hv₀W π ⟨hπ.1, hstayA2⟩ hc2
        · -- Branch 1: `Wopp1` is empty, so `p` wins all of `A1` and hence all of `A`
          simp only [hW, ↓reduceIte]
          have hWopp1_empty : sub1.winSet p.opp = ∅ := by
            rw [← hWopp1_inter]
            exact Finset.not_nonempty_iff_eq_empty.mp hW
          have hWp1_all : sub1.winSet p = A1 := by
            simpa [hWopp1_empty] using hpart1
          apply paritySolution_invariant_of_player G A p
          · simp
          · simp
          · simp only [ParitySolution.winSet_mkFor_self, ParitySolution.strat_mkFor_self]
            refine ⟨?_, ?_⟩
            · intro v hv ho
              dsimp only
              split_ifs with hvA1 hvD
              · obtain ⟨hm, hmA1⟩ := hwinp1.1 v hvA1 ho
                exact ⟨hm, (Finset.mem_sdiff.mp hmA1).1⟩
              · exact G.toGameArena.pickMoveIn_subarena hA_sub hv
              · exact attrStrategyOn_isLegalOn G.toGameArena hA_sub p D v hv ho
            · intro v₀ _ π hπ hc
              by_cases hinfX : ∀ N : ℕ, ∃ n ≥ N, π n ∈ X
              · -- Visiting `X` infinitely often forces visits to `D` infinitely often
                apply parityWin_of_le_and_infOften_eq G hπ.2 hd_bound
                intro N
                obtain ⟨m, hm, hmX⟩ := hinfX N
                have hreachD : ∃ t ≥ m, π t ∈ D := by
                  suffices hs : ∀ r : ℕ, ∀ t : ℕ, π t ∈ X →
                      attrRankOn G.toGameArena A p D (π t) ≤ r → ∃ u ≥ t, π u ∈ D by
                    exact hs (attrRankOn G.toGameArena A p D (π m)) m hmX (Nat.le_refl _)
                  intro r
                  induction r with
                  | zero =>
                      intro t ht hr
                      have hr0 : attrRankOn G.toGameArena A p D (π t) = 0 :=
                        Nat.eq_zero_of_le_zero hr
                      have hmem := (attrRankOn_eq_zero_iff G.toGameArena A p D ht).mp hr0
                      exact ⟨t, Nat.le_refl t, (Finset.mem_inter.mp hmem).1⟩
                  | succ r ihr =>
                      intro t ht hr
                      by_cases htD : π t ∈ D
                      · exact ⟨t, Nat.le_refl t, htD⟩
                      · have htnotA1 : π t ∉ A1 := fun h => (Finset.mem_sdiff.mp h).2 ht
                        have hstep := attrStrategyOn_step_rank G.toGameArena p D ht htD
                          (Finset.mem_inter.mpr ⟨hπ.1.2 t, hπ.2 (t + 1)⟩)
                          (fun ho => by
                            have h1 := hc t ho
                            change π (t + 1) = (if π t ∈ A1 then sub1.strat p (π t)
                              else if π t ∈ D then G.toGameArena.pickMoveIn A (π t)
                              else attrStrategyOn G.toGameArena A p D (π t)) at h1
                            simp only [htnotA1, htD, ↓reduceIte] at h1
                            exact h1)
                        obtain ⟨u, hu, huD⟩ := ihr (t + 1) hstep.1 (by omega)
                        exact ⟨u, by omega, huD⟩
                obtain ⟨t, ht, htD⟩ := hreachD
                exact ⟨t, by omega, (Finset.mem_filter.mp htD).2⟩
              · -- Eventually stays in `A1 = W_p1`, so `sub1.strat p` wins
                push Not at hinfX
                obtain ⟨N, hN⟩ := hinfX
                have hplay1 : IsPlayIn G.toGameArena A1 (π N) (fun j => π (N + j)) :=
                  ⟨hπ.1.shift N, fun j => Finset.mem_sdiff.mpr ⟨hπ.2 (N + j), hN (N + j) (by omega)⟩⟩
                have hc1 : (sub1.strat p).Conforms G.toGameArena p (fun j => π (N + j)) := by
                  intro j ho
                  have hjA1 : π (N + j) ∈ A1 := hplay1.2 j
                  have h1 := hc (N + j) ho
                  change π (N + j + 1) = (if π (N + j) ∈ A1 then sub1.strat p (π (N + j))
                    else if π (N + j) ∈ D then G.toGameArena.pickMoveIn A (π (N + j))
                    else attrStrategyOn G.toGameArena A p D (π (N + j))) at h1
                  simp only [hjA1, ↓reduceIte] at h1
                  simpa [Nat.add_assoc] using h1
                have hmemWp1 : π N ∈ sub1.winSet p := by
                  rw [hWp1_all]
                  exact hplay1.2 0
                exact (parityWin_shift G p π N).mp (hwinp1.2 (π N) hmemWp1 _ hplay1 hc1)
          · simp only [ParitySolution.winSet_mkFor_opp, ParitySolution.strat_mkFor_opp]
            exact ⟨fun v hv _ => G.toGameArena.pickMoveIn_subarena hA_sub hv,
              fun v hv => absurd hv (Finset.notMem_empty v)⟩
      · simp only [hA, ↓reduceDIte]
        have hA_empty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA
        subst hA_empty
        refine ⟨by simp, by simp,
          ⟨fun v hv => absurd hv (Finset.notMem_empty v),
           fun v hv => absurd hv (Finset.notMem_empty v)⟩,
          ⟨fun v hv => absurd hv (Finset.notMem_empty v),
           fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩

/-- Correctness of Zielonka's solver `solveParityOn` on every sub-arena `A`. -/
theorem solveParityOn_spec (G : ParityGame V) (A : Finset V) (hA : IsSubarena G.toGameArena A) :
    let sol := solveParityOn G A
    sol.W0 ∪ sol.W1 = A ∧
    Disjoint sol.W0 sol.W1 ∧
    sol.σ0.WinsOnRegion G.toGameArena A .p0 (ParityWin G .p0) sol.W0 ∧
    sol.σ1.WinsOnRegion G.toGameArena A .p1 (ParityWin G .p1) sol.W1 :=
  solveParityFuel_spec G A.card A (Nat.le_refl _) hA

/-- **Flagship Theorem 1 (McNaughton–Zielonka Positional Determinacy of Parity Games):**
For every finite parity game `G`, the computable recursive attractor solver `solveParityGame G`
partitions `Finset.univ` into disjoint winning regions `W₀ ⊔ W₁` with computable positional
winning strategies `σ₀` (for Player 0) and `σ₁` (for Player 1). -/
theorem bl69_parity_game_positional_determinacy (G : ParityGame V) :
    let sol := solveParityGame G
    sol.W0 ∪ sol.W1 = Finset.univ ∧
    Disjoint sol.W0 sol.W1 ∧
    (∀ v₀ ∈ sol.W0, sol.σ0.WinsFrom G.toGameArena .p0 (ParityWin G .p0) v₀) ∧
    (∀ v₀ ∈ sol.W1, sol.σ1.WinsFrom G.toGameArena .p1 (ParityWin G .p1) v₀) := by
  intro sol
  obtain ⟨hpart, hdisj, hwin0, hwin1⟩ :=
    solveParityOn_spec G Finset.univ (isSubarena_univ G.toGameArena)
  refine ⟨hpart, hdisj, ?_, ?_⟩
  · intro v₀ hv₀
    exact ⟨(PosStrategy.isLegalOn_univ_iff G.toGameArena .p0 sol.σ0).mp hwin0.1,
      fun π hπ hc => hwin0.2 v₀ hv₀ π ((isPlayIn_univ_iff G.toGameArena v₀ π).mpr hπ) hc⟩
  · intro v₀ hv₀
    exact ⟨(PosStrategy.isLegalOn_univ_iff G.toGameArena .p1 sol.σ1).mp hwin1.1,
      fun π hπ hc => hwin1.2 v₀ hv₀ π ((isPlayIn_univ_iff G.toGameArena v₀ π).mpr hπ) hc⟩

end ZielonkaSolver

/-! ## Section 3: Muller Games and the Latest Appearance Record (`LAR`) Reduction -/

/-- A finite two-player Muller game over vertex type `V`, extending `GameArena V` with an
explicit finite family `acc : Finset (Finset V)` of accepting infinity sets for Player 0. -/
structure MullerGame (V : Type*) [Fintype V] [DecidableEq V] extends GameArena V where
  -- Accepting family of infinitely-often visited vertex sets for Player 0.
  acc : Finset (Finset V)

section LARPrimitives

/-- Forward move-to-front cycle on `Fin n` taking `0 ↦ h`, shifting `1..h` down by 1, and fixing
indices strictly above `h`. -/
def larCycleFn {n : ℕ} (h : Fin n) (i : Fin n) : Fin n :=
  if _h0 : i.val = 0 then h
  else if hle : i.val ≤ h.val then ⟨i.val - 1, by omega⟩
  else i

/-- Inverse move-to-front cycle on `Fin n` taking `h ↦ 0`, shifting `0..h-1` up by 1, and fixing
indices strictly above `h`. -/
def larCycleInvFn {n : ℕ} (h : Fin n) (i : Fin n) : Fin n :=
  if _heq : i.val = h.val then ⟨0, by omega⟩
  else if hlt : i.val < h.val then ⟨i.val + 1, by omega⟩
  else i

/-- The move-to-front permutation on `Fin n` that brings index `h` to position `0`. -/
def larMoveToFront {n : ℕ} (h : Fin n) : Equiv.Perm (Fin n) where
  toFun := larCycleFn h
  invFun := larCycleInvFn h
  left_inv i := by
    apply Fin.ext
    unfold larCycleFn larCycleInvFn
    by_cases h0 : i.val = 0
    · simp [h0]
    · by_cases hle : i.val ≤ h.val
      · have hlt : i.val - 1 < h.val := by omega
        have hne : i.val - 1 ≠ h.val := by omega
        simp [h0, hle, hne, hlt]
        omega
      · have hne : i.val ≠ h.val := by omega
        have hnlt : ¬ i.val < h.val := by omega
        simp [h0, hle, hne, hnlt]
  right_inv i := by
    apply Fin.ext
    unfold larCycleFn larCycleInvFn
    by_cases heq : i.val = h.val
    · simp [heq]
    · by_cases hlt : i.val < h.val
      · have hle : i.val + 1 ≤ h.val := by omega
        simp [heq, hlt, hle]
      · have hne0 : i.val ≠ 0 := by omega
        have hnle : ¬ i.val ≤ h.val := by omega
        simp [heq, hlt, hne0, hnle]

/-- At index `0`, `larMoveToFront h` evaluates to `h`. -/
theorem larMoveToFront_zero {n : ℕ} (h : Fin n) (i : Fin n) (hi : i.val = 0) :
    larMoveToFront h i = h := by
  change larCycleFn h i = h
  unfold larCycleFn
  simp [hi]

/-- For `0 < i ≤ h`, `larMoveToFront h i` shifts down to `i - 1`. -/
theorem larMoveToFront_mid {n : ℕ} (h : Fin n) (i : Fin n) (h0 : 0 < i.val) (hle : i.val ≤ h.val) :
    (larMoveToFront h i).val = i.val - 1 := by
  change (larCycleFn h i).val = i.val - 1
  unfold larCycleFn
  have hne : i.val ≠ 0 := by omega
  simp [hne, hle]

/-- For `h < i`, `larMoveToFront h` fixes `i`. -/
theorem larMoveToFront_high {n : ℕ} (h : Fin n) (i : Fin n) (hgt : h.val < i.val) :
    larMoveToFront h i = i := by
  change larCycleFn h i = i
  unfold larCycleFn
  have hne : i.val ≠ 0 := by omega
  have hnle : ¬ i.val ≤ h.val := by omega
  simp [hne, hnle]

end LARPrimitives

section LAREquivOps

variable {V : Type*}

/-- Position `h : Fin n` of vertex `v` in LAR permutation `r : Equiv.Perm V` relative to
enumeration `e : Fin n ≃ V` (so `r (e h) = v`). -/
def larPos {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) : Fin n :=
  e.symm (r.symm v)

/-- Defining identity of `larPos`: index `larPos e r v` holds vertex `v`. -/
@[simp] theorem larPos_spec {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) :
    r (e (larPos e r v)) = v := by
  simp [larPos]

/-- Uniqueness of `larPos`: if `r (e i) = v`, then `larPos e r v = i`. -/
theorem larPos_eq_of_apply {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) {i : Fin n} {v : V}
    (h : r (e i) = v) : larPos e r v = i := by
  rw [← h, larPos]
  simp

/-- Move-to-front LAR update: moves `v` to index `0`, shifts earlier entries right by 1, and
leaves entries strictly after `v` untouched. -/
def larUpdate {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) : Equiv.Perm V :=
  r * Equiv.permCongr e (larMoveToFront (larPos e r v))

/-- Action of `larUpdate` on index `i : Fin n`. -/
theorem larUpdate_apply_e {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) (i : Fin n) :
    (larUpdate e r v) (e i) = r (e (larMoveToFront (larPos e r v) i)) := by
  simp [larUpdate, Equiv.Perm.mul_apply, Equiv.permCongr_apply]

/-- After `larUpdate e r v`, position `0` holds `v`. -/
theorem larUpdate_zero {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) (i : Fin n)
    (hi : i.val = 0) :
    (larUpdate e r v) (e i) = v := by
  rw [larUpdate_apply_e, larMoveToFront_zero _ i hi, larPos_spec]

/-- After `larUpdate e r v`, positions `0 < i ≤ larPos e r v` shift from `i - 1`. -/
theorem larUpdate_mid {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) (i : Fin n)
    (h0 : 0 < i.val) (hle : i.val ≤ (larPos e r v).val) :
    (larUpdate e r v) (e i) = r (e ⟨i.val - 1, by omega⟩) := by
  rw [larUpdate_apply_e]
  have hm := larMoveToFront_mid (larPos e r v) i h0 hle
  congr 2
  exact Fin.ext hm

/-- After `larUpdate e r v`, positions strictly above `larPos e r v` remain unchanged. -/
theorem larUpdate_high {n : ℕ} (e : Fin n ≃ V) (r : Equiv.Perm V) (v : V) (i : Fin n)
    (hgt : (larPos e r v).val < i.val) :
    (larUpdate e r v) (e i) = r (e i) := by
  rw [larUpdate_apply_e, larMoveToFront_high _ i hgt]

/-- The set of the first `k` most recently visited vertices in LAR permutation `r`. -/
def larPrefix {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r : Equiv.Perm V) (k : ℕ) : Finset V :=
  (Finset.univ.filter (fun i : Fin n => i.val < k)).image (fun i => r (e i))

/-- Membership characterization of `larPrefix e r k`. -/
theorem mem_larPrefix_iff {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r : Equiv.Perm V) (k : ℕ)
    (v : V) :
    v ∈ larPrefix e r k ↔ (larPos e r v).val < k := by
  unfold larPrefix
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hik, rfl⟩
    rwa [larPos_eq_of_apply e r rfl]
  · intro hlt
    exact ⟨larPos e r v, hlt, larPos_spec e r v⟩

/-- `larPrefix e r 0` is empty. -/
@[simp] theorem larPrefix_zero {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r : Equiv.Perm V) :
    larPrefix e r 0 = ∅ := by
  ext v
  simp [mem_larPrefix_iff]

/-- One-step LAR prefix invariance when the newly visited vertex `v` is already inside the prefix
of length `k`. -/
theorem larPrefix_larUpdate_of_mem {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r : Equiv.Perm V)
    (k : ℕ) {v : V} (hv : v ∈ larPrefix e r k) :
    larPrefix e (larUpdate e r v) k = larPrefix e r k := by
  have hh : (larPos e r v).val < k := (mem_larPrefix_iff e r k v).mp hv
  ext u
  simp only [larPrefix, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hik, rfl⟩
    by_cases h0 : i.val = 0
    · rw [larUpdate_zero e r v i h0]
      exact ⟨larPos e r v, hh, larPos_spec e r v⟩
    · by_cases hle : i.val ≤ (larPos e r v).val
      · rw [larUpdate_mid e r v i (by omega) hle]
        exact ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, rfl⟩
      · rw [larUpdate_high e r v i (by omega)]
        exact ⟨i, hik, rfl⟩
  · rintro ⟨j, hjk, rfl⟩
    by_cases heq : j.val = (larPos e r v).val
    · have hj_eq : j = larPos e r v := Fin.ext heq
      subst hj_eq
      refine ⟨⟨0, by omega⟩, by dsimp only; omega, ?_⟩
      rw [larUpdate_zero e r v ⟨0, by omega⟩ rfl, larPos_spec]
    · by_cases hlt : j.val < (larPos e r v).val
      · refine ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
        rw [larUpdate_mid e r v ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
        simp
      · refine ⟨j, hjk, ?_⟩
        exact larUpdate_high e r v j (by omega)

/-- One-step LAR prefix growth when the newly visited vertex `v` is outside the prefix of length
`k`: the prefix of length `k + 1` becomes `insert v (larPrefix e r k)`. -/
theorem larPrefix_larUpdate_of_notMem {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r : Equiv.Perm V)
    (k : ℕ) {v : V} (hv : v ∉ larPrefix e r k) :
    larPrefix e (larUpdate e r v) (k + 1) = insert v (larPrefix e r k) := by
  have hh : k ≤ (larPos e r v).val := by
    have h := (mem_larPrefix_iff e r k v).not.mp hv
    omega
  ext u
  simp only [Finset.mem_insert, larPrefix, Finset.mem_image, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hik, rfl⟩
    by_cases h0 : i.val = 0
    · left
      exact larUpdate_zero e r v i h0
    · right
      rw [larUpdate_mid e r v i (by omega) (by omega)]
      exact ⟨⟨i.val - 1, by omega⟩, by dsimp only; omega, rfl⟩
  · rintro (hu | ⟨j, hjk, rfl⟩)
    · rw [hu]
      refine ⟨⟨0, by omega⟩, by dsimp only; omega, ?_⟩
      exact larUpdate_zero e r v ⟨0, by omega⟩ rfl
    · refine ⟨⟨j.val + 1, by omega⟩, by dsimp only; omega, ?_⟩
      rw [larUpdate_mid e r v ⟨j.val + 1, by omega⟩ (by dsimp only; omega) (by dsimp only; omega)]
      simp

/-- LAR permutation trajectory along play `π` starting from initial permutation `r₀`. -/
def larRun {n : ℕ} (e : Fin n ≃ V) (r₀ : Equiv.Perm V) (π : Play V) : ℕ → Equiv.Perm V
  | 0 => r₀
  | t + 1 => larUpdate e (larRun e r₀ π t) (π t)

/-- Pull back a positional strategy on `larParityGame G e` into a finite-memory strategy on `G`
with memory state space `Equiv.Perm V` (of exact size `(Fintype.card V).factorial`). -/
def larPullbackStrategy {n : ℕ} (e : Fin n ≃ V) (σ : PosStrategy (V × Equiv.Perm V)) :
    FiniteMemoryStrategy V (Equiv.Perm V) where
  init := 1
  update := fun r v => larUpdate e r v
  next := fun r v => (σ (v, r)).1

/-- The memory run of `larPullbackStrategy e σ` equals `larRun e 1 π`. -/
theorem larPullbackStrategy_memRun {n : ℕ} (e : Fin n ≃ V) (σ : PosStrategy (V × Equiv.Perm V))
    (π : Play V) (t : ℕ) :
    (larPullbackStrategy e σ).memRun π t = larRun e 1 π t := by
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [FiniteMemoryStrategy.memRun, ih]
      rfl

/-- Finite-window prefix invariant: after visiting the set `S(m) = {π(N₀), ..., π(N₀ + m - 1)}`,
the first `|S(m)|` entries of `larRun e r₀ π (N₀ + m)` equal `S(m)` exactly. -/
theorem larRun_window_prefix {n : ℕ} [DecidableEq V] (e : Fin n ≃ V) (r₀ : Equiv.Perm V)
    (π : Play V) (N₀ m : ℕ) :
    let S := (Finset.range m).image (fun j => π (N₀ + j))
    larPrefix e (larRun e r₀ π (N₀ + m)) S.card = S := by
  induction m with
  | zero =>
      simp
  | succ m ih =>
      dsimp only at ih ⊢
      set S := (Finset.range m).image (fun j => π (N₀ + j))
      have hS_succ : (Finset.range (m + 1)).image (fun j => π (N₀ + j)) =
          insert (π (N₀ + m)) S := by
        rw [Finset.range_add_one, Finset.image_insert]
      rw [hS_succ, ← Nat.add_assoc, larRun]
      by_cases hmem : π (N₀ + m) ∈ S
      · rw [Finset.insert_eq_of_mem hmem]
        have hmemP : π (N₀ + m) ∈ larPrefix e (larRun e r₀ π (N₀ + m)) S.card := by
          rwa [ih]
        rw [larPrefix_larUpdate_of_mem e _ S.card hmemP, ih]
      · rw [Finset.card_insert_of_notMem hmem]
        have hnotP : π (N₀ + m) ∉ larPrefix e (larRun e r₀ π (N₀ + m)) S.card := by
          rwa [ih]
        rw [larPrefix_larUpdate_of_notMem e _ S.card hnotP, ih]

end LAREquivOps

section MullerAndLAR

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Muller winning condition for player `p`: Player 0 wins iff `infSet π ∈ G.acc`, and Player 1
wins iff `infSet π ∉ G.acc`. -/
def MullerWin (G : MullerGame V) (p : Player) (π : Play V) : Prop :=
  match p with
  | .p0 => infSet π ∈ G.acc
  | .p1 => infSet π ∉ G.acc

/-- The Muller winning conditions of `p` and `p.opp` are exact complements. -/
theorem mullerWin_opp_iff_not (G : MullerGame V) (p : Player) (π : Play V) :
    MullerWin G p.opp π ↔ ¬ MullerWin G p π := by
  cases p <;> simp [MullerWin, Player.opp]

/-- The LAR parity priority of product vertex `(v, r)`: hit position `h = larPos e r v` produces
even priority `2 * (h + 1)` if `larPrefix e r (h + 1) ∈ G.acc` and odd priority `2 * (h + 1) + 1`
otherwise. -/
def larPrio {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) (vr : V × Equiv.Perm V) : ℕ :=
  let h := larPos e vr.2 vr.1
  if larPrefix e vr.2 (h.val + 1) ∈ G.acc then 2 * (h.val + 1) else 2 * (h.val + 1) + 1

/-- Constructive LAR product parity game `V × Equiv.Perm V` reducing Muller game `G` to a finite
parity game. -/
def larParityGame {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) : ParityGame (V × Equiv.Perm V) where
  owner := fun vr => G.owner vr.1
  movesList := fun vr => (G.movesList vr.1).map (fun w => (w, larUpdate e vr.2 vr.1))
  movesList_nonempty := fun vr => by
    simp [G.movesList_nonempty vr.1]
  prio := larPrio G e

/-- Edge characterization of `larParityGame G e`. -/
theorem larParityGame_edge_iff {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V)
    (u w : V) (r r' : Equiv.Perm V) :
    (larParityGame G e).toGameArena.edge (u, r) (w, r') ↔
      G.toGameArena.edge u w ∧ r' = larUpdate e r u := by
  simp only [GameArena.edge, GameArena.mem_moves_iff, larParityGame, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro ⟨w', hw', rfl, rfl⟩
    exact ⟨hw', rfl⟩
  · rintro ⟨hw, rfl⟩
    exact ⟨w, hw, rfl, rfl⟩

/-- Lifted play in `larParityGame G e` associated with base play `π` and initial permutation `r₀`. -/
def larLiftPlay {n : ℕ} (e : Fin n ≃ V) (r₀ : Equiv.Perm V) (π : Play V) :
    Play (V × Equiv.Perm V) :=
  fun t => (π t, larRun e r₀ π t)

/-- Lifting a valid play in `G` yields a valid play in `larParityGame G e`. -/
theorem larLiftPlay_isPlayFrom {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) (r₀ : Equiv.Perm V)
    {v₀ : V} {π : Play V} (hπ : IsPlayFrom G.toGameArena v₀ π) :
    IsPlayFrom (larParityGame G e).toGameArena (v₀, r₀) (larLiftPlay e r₀ π) := by
  refine ⟨by simp [larLiftPlay, larRun, hπ.1], fun t => ?_⟩
  rw [larLiftPlay, larLiftPlay, larParityGame_edge_iff]
  exact ⟨hπ.2 t, rfl⟩

/-- **Fundamental LAR Stabilization Lemma:** Beyond a finite threshold `N₁`, the prefix of
length `|infSet π|` in `larRun e r₀ π t` equals `infSet π` at every step `t ≥ N₁`. -/
theorem larRun_eventually_prefix_eq_infSet {n : ℕ} (e : Fin n ≃ V) (r₀ : Equiv.Perm V)
    (π : Play V) :
    ∃ N₁ : ℕ, ∀ t ≥ N₁, larPrefix e (larRun e r₀ π t) (infSet π).card = infSet π := by
  obtain ⟨N₀, htail⟩ := exists_tail_in_infSet π
  have hhit : ∀ v ∈ infSet π, ∃ t ≥ N₀, π t = v := fun v hv => (mem_infSet_iff π v).mp hv N₀
  let witness : V → ℕ := fun v => if h : v ∈ infSet π then Classical.choose (hhit v h) else N₀
  let N₁ : ℕ := max N₀ ((infSet π).sup witness + 1)
  refine ⟨N₁, fun t ht => ?_⟩
  have hm_ge : N₀ ≤ t := le_trans (le_max_left _ _) ht
  set m := t - N₀
  have ht_eq : N₀ + m = t := Nat.add_sub_cancel' hm_ge
  have hS_eq : (Finset.range m).image (fun j => π (N₀ + j)) = infSet π := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hv
      exact htail (N₀ + j) (Nat.le_add_right N₀ j)
    · intro v hv
      have hw_le : witness v ≤ (infSet π).sup witness := Finset.le_sup (f := witness) hv
      have hspec := Classical.choose_spec (hhit v hv)
      have hw_eq : witness v = Classical.choose (hhit v hv) := by simp [witness, hv]
      have hgeN0 : N₀ ≤ witness v := by rw [hw_eq]; exact hspec.1
      have hlt_t : witness v < t := by
        have h1 : (infSet π).sup witness + 1 ≤ N₁ := le_max_right _ _
        omega
      refine Finset.mem_image.mpr ⟨witness v - N₀, Finset.mem_range.mpr (by omega), ?_⟩
      rw [Nat.add_sub_cancel' hgeN0, hw_eq]
      exact hspec.2
  have hinv := larRun_window_prefix e r₀ π N₀ m
  rw [ht_eq, hS_eq] at hinv
  exact hinv

/-- **Fundamental LAR Parity–Muller Correspondence:**
For any base play `π` and any initial permutation `r₀`, the lifted play `larLiftPlay e r₀ π`
satisfies the parity condition of `larParityGame G e` for player `p` iff `π` satisfies the
Muller condition of `G` for player `p`. -/
theorem larLiftPlay_parityWin_iff {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) (r₀ : Equiv.Perm V)
    (p : Player) (π : Play V) :
    ParityWin (larParityGame G e) p (larLiftPlay e r₀ π) ↔ MullerWin G p π := by
  obtain ⟨N₀, htail⟩ := exists_tail_in_infSet π
  obtain ⟨N₁, hstab⟩ := larRun_eventually_prefix_eq_infSet e r₀ π
  set N := max N₀ N₁
  set k := (infSet π).card
  have hk_pos : 0 < k := Finset.card_pos.mpr (infSet_nonempty π)
  have hk_le : k ≤ n := by
    have hcardV : Fintype.card V = n := by
      simpa using (Fintype.card_congr e).symm
    have hleV : k ≤ Fintype.card V := Finset.card_le_univ (infSet π)
    omega
  let targetPrio : ℕ := if infSet π ∈ G.acc then 2 * k else 2 * k + 1
  have hmax : maxInfPrio (larParityGame G e) (larLiftPlay e r₀ π) = targetPrio := by
    apply maxInfPrio_eq_of_le_and_mem
    · intro vr hvr
      obtain ⟨t, ht, hEq⟩ := (mem_infSet_iff (larLiftPlay e r₀ π) vr).mp hvr N
      have hvr_eq : vr = (π t, larRun e r₀ π t) := hEq.symm
      rw [hvr_eq]
      have htN0 : N₀ ≤ t := le_trans (le_max_left _ _) ht
      have htN1 : N₁ ≤ t := le_trans (le_max_right _ _) ht
      have hmemI : π t ∈ infSet π := htail t htN0
      have hpref : larPrefix e (larRun e r₀ π t) k = infSet π := hstab t htN1
      have hpos_lt : (larPos e (larRun e r₀ π t) (π t)).val < k := by
        rw [← mem_larPrefix_iff, hpref]
        exact hmemI
      change larPrio G e (π t, larRun e r₀ π t) ≤ targetPrio
      unfold larPrio
      dsimp only
      set h := larPos e (larRun e r₀ π t) (π t)
      by_cases htop : h.val + 1 = k
      · rw [htop, hpref]
      · dsimp only [targetPrio]
        split_ifs <;> omega
    · -- Show that `targetPrio` is achieved infinitely often, hence by some vertex in `infSet`
      have hinf_top : ∀ M : ℕ, ∃ t ≥ M, larPrio G e (larLiftPlay e r₀ π t) = targetPrio := by
        intro M
        set T := max M N
        have hTN1 : N₁ ≤ T := le_trans (le_max_right N₀ N₁) (le_max_right M N)
        let idxTop : Fin n := ⟨k - 1, by omega⟩
        let x : V := (larRun e r₀ π T) (e idxTop)
        have hx_inf : x ∈ infSet π := by
          rw [← hstab T hTN1]
          exact Finset.mem_image.mpr ⟨idxTop, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, by dsimp only [idxTop]; omega⟩, rfl⟩
        have hex_hit : ∃ d : ℕ, π (T + d) = x := by
          obtain ⟨t, ht, htx⟩ := (mem_infSet_iff π x).mp hx_inf T
          exact ⟨t - T, by rwa [Nat.add_sub_cancel' ht]⟩
        let d0 := Nat.find hex_hit
        have hd0_hit : π (T + d0) = x := Nat.find_spec hex_hit
        have hstay_top : ∀ j ≤ d0, (larRun e r₀ π (T + j)) (e idxTop) = x := by
          intro j hj
          induction j with
          | zero => simp [x]
          | succ j ihj =>
              have hj_lt : j < d0 := by omega
              have hneq : π (T + j) ≠ x := Nat.find_min hex_hit hj_lt
              have hTjN0 : N₀ ≤ T + j := by
                have := le_max_left N₀ N₁
                have := le_max_right M N
                omega
              have hTjN1 : N₁ ≤ T + j := by
                have := le_max_right N₀ N₁
                have := le_max_right M N
                omega
              have hmemI : π (T + j) ∈ infSet π := htail (T + j) hTjN0
              have hpos_lt_k : (larPos e (larRun e r₀ π (T + j)) (π (T + j))).val < k := by
                rw [← mem_larPrefix_iff, hstab (T + j) hTjN1]
                exact hmemI
              have hpos_ne : larPos e (larRun e r₀ π (T + j)) (π (T + j)) ≠ idxTop := by
                intro heq
                have := larPos_spec e (larRun e r₀ π (T + j)) (π (T + j))
                rw [heq, ihj (by omega)] at this
                exact hneq this.symm
              have hpos_lt_top : (larPos e (larRun e r₀ π (T + j)) (π (T + j))).val < idxTop.val := by
                have hne_val : (larPos e (larRun e r₀ π (T + j)) (π (T + j))).val ≠ idxTop.val :=
                  fun hv => hpos_ne (Fin.ext hv)
                dsimp only [idxTop] at hne_val ⊢
                omega
              rw [← Nat.add_assoc, larRun, larUpdate_high e _ _ idxTop hpos_lt_top]
              exact ihj (by omega)
        refine ⟨T + d0, le_trans (le_max_left M N) (Nat.le_add_right T d0), ?_⟩
        have hpos_eq : larPos e (larRun e r₀ π (T + d0)) (π (T + d0)) = idxTop := by
          apply larPos_eq_of_apply
          rw [hstay_top d0 (Nat.le_refl _), hd0_hit]
        have hTN1' : N₁ ≤ T + d0 := le_trans hTN1 (Nat.le_add_right T d0)
        unfold larPrio larLiftPlay
        dsimp only
        rw [hpos_eq]
        have hidx_succ : idxTop.val + 1 = k := by dsimp only [idxTop]; omega
        rw [hidx_succ, hstab (T + d0) hTN1']
      obtain ⟨M, hM⟩ := exists_tail_in_infSet (larLiftPlay e r₀ π)
      obtain ⟨t, ht, htprio⟩ := hinf_top M
      exact ⟨larLiftPlay e r₀ π t, hM t ht, htprio⟩
  rw [ParityWin, hmax]
  cases p with
  | p0 =>
      dsimp only [targetPrio, MullerWin]
      split_ifs with hacc
      · simp [hacc]
      · simp [hacc]
  | p1 =>
      dsimp only [targetPrio, MullerWin]
      split_ifs with hacc
      · simp [hacc]
      · simp [hacc]

/-- Pulling back a winning positional strategy on `larParityGame G e` from `(v₀, 1)` yields a
winning finite-memory strategy for the Muller game `G` from `v₀`. -/
theorem larPullbackStrategy_winsFrom {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) {p : Player}
    {σ : PosStrategy (V × Equiv.Perm V)} {v₀ : V}
    (hwin : σ.WinsFrom (larParityGame G e).toGameArena p (ParityWin (larParityGame G e) p) (v₀, 1)) :
    (larPullbackStrategy e σ).WinsFrom G.toGameArena p (MullerWin G p) v₀ := by
  refine ⟨?_, ?_⟩
  · intro r v ho
    have hleg := hwin.1 (v, r) ho
    have hed := (larParityGame_edge_iff G e v (σ (v, r)).1 r (σ (v, r)).2).mp hleg
    exact hed.1
  · intro π hπ hc
    have hlift_play : IsPlayFrom (larParityGame G e).toGameArena (v₀, 1) (larLiftPlay e 1 π) :=
      larLiftPlay_isPlayFrom G e 1 hπ
    have hlift_conf : σ.Conforms (larParityGame G e).toGameArena p (larLiftPlay e 1 π) := by
      intro t ho
      have hleg := hwin.1 (π t, larRun e 1 π t) ho
      have hed := (larParityGame_edge_iff G e (π t) (σ (π t, larRun e 1 π t)).1
        (larRun e 1 π t) (σ (π t, larRun e 1 π t)).2).mp hleg
      have h1 : π (t + 1) = (σ (π t, larRun e 1 π t)).1 := by
        have := hc t ho
        rwa [larPullbackStrategy_memRun] at this
      apply Prod.ext
      · exact h1
      · change larUpdate e (larRun e 1 π t) (π t) = (σ (π t, larRun e 1 π t)).2
        exact hed.2.symm
    have hpar := hwin.2 (larLiftPlay e 1 π) hlift_play hlift_conf
    exact (larLiftPlay_parityWin_iff G e 1 p π).mp hpar

/-- Output bundle of the computable LAR Muller-game solver. -/
structure MullerSolution (V : Type*) where
  -- Winning region for Player 0 (`infSet π ∈ G.acc`).
  W0 : Finset V
  -- Winning region for Player 1 (`infSet π ∉ G.acc`).
  W1 : Finset V
  -- Finite-memory winning strategy for Player 0 of memory `Equiv.Perm V`.
  fms0 : FiniteMemoryStrategy V (Equiv.Perm V)
  -- Finite-memory winning strategy for Player 1 of memory `Equiv.Perm V`.
  fms1 : FiniteMemoryStrategy V (Equiv.Perm V)

/-- Computable Muller-game solver via LAR reduction to Zielonka's parity solver, parameterized
by an explicit enumeration `e : Fin n ≃ V`. -/
def solveMullerWithEquiv {n : ℕ} (G : MullerGame V) (e : Fin n ≃ V) : MullerSolution V :=
  let sol := solveParityGame (larParityGame G e)
  { W0 := Finset.univ.filter (fun v => (v, (1 : Equiv.Perm V)) ∈ sol.W0)
    W1 := Finset.univ.filter (fun v => (v, (1 : Equiv.Perm V)) ∈ sol.W1)
    fms0 := larPullbackStrategy e sol.σ0
    fms1 := larPullbackStrategy e sol.σ1 }

/-- **Computable Büchi–Landweber Finite-Memory Determinacy of Muller Games:**
Given any enumeration `e : Fin n ≃ V`, `solveMullerWithEquiv G e` computably partitions
`Finset.univ = W₀ ⊔ W₁` and synthesizes explicit finite-memory winning strategies of memory size
`Fintype.card (Equiv.Perm V) = (Fintype.card V).factorial` for both players. -/
theorem bl69_muller_finite_memory_determinacy_computable {n : ℕ} (G : MullerGame V)
    (e : Fin n ≃ V) :
    let sol := solveMullerWithEquiv G e
    sol.W0 ∪ sol.W1 = Finset.univ ∧
    Disjoint sol.W0 sol.W1 ∧
    Fintype.card (Equiv.Perm V) = (Fintype.card V).factorial ∧
    (∀ v₀ ∈ sol.W0, sol.fms0.WinsFrom G.toGameArena .p0 (MullerWin G .p0) v₀) ∧
    (∀ v₀ ∈ sol.W1, sol.fms1.WinsFrom G.toGameArena .p1 (MullerWin G .p1) v₀) := by
  intro sol
  obtain ⟨hpart, hdisj, hwin0, hwin1⟩ := bl69_parity_game_positional_determinacy (larParityGame G e)
  refine ⟨?_, ?_, Fintype.card_perm, ?_, ?_⟩
  · ext v
    simp only [sol, solveMullerWithEquiv, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]
    have hmem : (v, (1 : Equiv.Perm V)) ∈
        (solveParityGame (larParityGame G e)).W0 ∪ (solveParityGame (larParityGame G e)).W1 := by
      rw [hpart]
      exact Finset.mem_univ _
    exact Finset.mem_union.mp hmem
  · refine Finset.disjoint_left.mpr fun v hv0 hv1 => ?_
    have h0 := (Finset.mem_filter.mp hv0).2
    have h1 := (Finset.mem_filter.mp hv1).2
    exact Finset.disjoint_left.mp hdisj h0 h1
  · intro v₀ hv₀
    exact larPullbackStrategy_winsFrom G e (hwin0 (v₀, 1) (Finset.mem_filter.mp hv₀).2)
  · intro v₀ hv₀
    exact larPullbackStrategy_winsFrom G e (hwin1 (v₀, 1) (Finset.mem_filter.mp hv₀).2)

/-- **Flagship Theorem 2 (Büchi–Landweber Finite-Memory Determinacy of Muller Games):**
In every finite two-player Muller game `G`, the vertex set partitions into disjoint winning
regions `W₀ ⊔ W₁` with finite-memory winning strategies of memory size
`≤ (Fintype.card V).factorial` (specifically `M = Equiv.Perm V`, `|M| = |V|!`) for both players. -/
theorem bl69_muller_finite_memory_determinacy (G : MullerGame V) :
    ∃ (W0 W1 : Finset V) (fms0 fms1 : FiniteMemoryStrategy V (Equiv.Perm V)),
      W0 ∪ W1 = Finset.univ ∧
      Disjoint W0 W1 ∧
      Fintype.card (Equiv.Perm V) ≤ (Fintype.card V).factorial ∧
      (∀ v₀ ∈ W0, fms0.WinsFrom G.toGameArena .p0 (MullerWin G .p0) v₀) ∧
      (∀ v₀ ∈ W1, fms1.WinsFrom G.toGameArena .p1 (MullerWin G .p1) v₀) := by
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let sol := solveMullerWithEquiv G e
  obtain ⟨hpart, hdisj, hcard, hw0, hw1⟩ := bl69_muller_finite_memory_determinacy_computable G e
  exact ⟨sol.W0, sol.W1, sol.fms0, sol.fms1, hpart, hdisj, le_of_eq hcard, hw0, hw1⟩

end MullerAndLAR

end PNP.BL69ParityAndMullerDeterminacyCore
