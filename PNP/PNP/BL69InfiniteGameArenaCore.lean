/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Find

/-!
# Infinite Game Arenas, Attractors, Reachability/Safety, and Büchi/co-Büchi Determinacy

This module lays the game-theoretic foundation for our formalization of J. Richard Büchi and
Lawrence H. Landweber, *"Solving sequential conditions by finite-state strategies"*, *Transactions
of the American Mathematical Society* **138**:295–311 (1969),
`doi:10.1090/s0002-9947-1969-0280205-0`.

## Main Contents

1. **Finite Two-Player Game Arenas & Plays (`GameArena`, `Play`, `infSet`):**
   - Two-player turn-based finite arenas `GameArena V` with vertex ownership `owner : V → Player`,
     computable non-empty outgoing move lists `movesList : V → List V`, edge sets `moves v`, and
     sub-arena closure `IsSubarena G A`.
   - Infinite plays `Play V := ℕ → V`, infinitely-often visited sets `infSet π : Finset V`, and
     finite pigeonhole lemmas (`infSet_nonempty`, `exists_tail_in_infSet`, `infSet_shift`).
2. **Strategy Hierarchy (`PosStrategy` ⊆ `FiniteMemoryStrategy` ⊆ `Strategy`):**
   - General history-dependent strategies `Strategy V`, positional (memoryless) strategies
     `PosStrategy V`, and finite-state Mealy transducer strategies `FiniteMemoryStrategy V M`.
   - Induced plays (`inducedPlay`, `inducedPosPlay`), soundness of mutual exclusion
     (`not_both_strategies_win`), and exact conformance-preserving embeddings across the hierarchy.
3. **Attractor Operator & Traps (`attractorOn`, `IsTrapOn`, `attrStrategyOn`, `trapStrategyOn`):**
   - Computable monotone fixed-point iteration `attractorOn G A p T` reaching its fixed point in
     at most `A.card` steps (`attractorOn_fixpoint`).
   - Exact trap duality (`sdiff_attractorOn_isTrapOn`), sub-arena inheritance (`IsTrapOn.isSubarena`),
     computable trap-staying strategies (`trapStrategyOn_stays`), and computable rank-decreasing
     attractor strategies (`attrStrategyOn_reaches`).
4. **Positional Determinacy of Reachability/Safety & Büchi/co-Büchi Games:**
   - `reachability_safety_positional_determinacy`: `V = W₀ ⊔ W₁` with computable positional
     winning strategies for Player 0 (reachability) and Player 1 (safety).
   - `buchi_cobuchi_positional_determinacy`: recursive nested-attractor solver `solveBuchiGame`
     partitioning `V = W₀ ⊔ W₁` with computable positional winning strategies for Player 0 (Büchi)
     and Player 1 (co-Büchi).
-/

namespace PNP.BL69InfiniteGameArenaCore

/-! ## Section 1: Players and Finite Game Arenas -/

/-- The two players in a turn-based infinite game: Player 0 (`p0`, Even/System) and Player 1
(`p1`, Odd/Environment). -/
inductive Player : Type
  | p0
  | p1
  deriving DecidableEq, Repr

/-- Explicit `Fintype` instance for `Player`. -/
instance : Fintype Player where
  elems := {.p0, .p1}
  complete p := by cases p <;> simp

/-- The opponent of a player. -/
def Player.opp : Player → Player
  | .p0 => .p1
  | .p1 => .p0

/-- Taking the opponent twice returns the original player. -/
@[simp] theorem Player.opp_opp (p : Player) : p.opp.opp = p := by
  cases p <;> rfl

/-- No player equals their own opponent. -/
theorem Player.opp_ne (p : Player) : p.opp ≠ p := by
  cases p <;> decide

/-- A player is not equal to their opponent. -/
theorem Player.ne_opp (p : Player) : p ≠ p.opp := by
  cases p <;> decide

/-- Two players are distinct iff one is the opponent of the other. -/
theorem Player.ne_iff_eq_opp {p q : Player} : p ≠ q ↔ p = q.opp := by
  cases p <;> cases q <;> decide

/-- Every player is either `p` or `p.opp`. -/
theorem Player.eq_or_eq_opp (q p : Player) : q = p ∨ q = p.opp := by
  cases p <;> cases q <;> decide

/-- A finite two-player turn-based game arena over vertex type `V`, with computable non-empty
outgoing move lists so every vertex has at least one legal move. -/
structure GameArena (V : Type*) [Fintype V] [DecidableEq V] where
  -- Player controlling each vertex.
  owner : V → Player
  -- Computable list of outgoing neighbor vertices from each vertex.
  movesList : V → List V
  -- Totality: every vertex has at least one legal outgoing move.
  movesList_nonempty : ∀ v : V, movesList v ≠ []

section ArenaBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The finite set of outgoing neighbors of `v` in `G`. -/
def GameArena.moves (G : GameArena V) (v : V) : Finset V :=
  (G.movesList v).toFinset

/-- Directed edge relation `u → v` in `G`. -/
def GameArena.edge (G : GameArena V) (u v : V) : Prop :=
  v ∈ G.moves u

/-- Decidability of the edge relation `G.edge u v`. -/
instance (G : GameArena V) (u v : V) : Decidable (G.edge u v) :=
  inferInstanceAs (Decidable (v ∈ G.moves u))

/-- Membership in `G.moves u` matches membership in `G.movesList u`. -/
theorem GameArena.mem_moves_iff (G : GameArena V) (u v : V) :
    v ∈ G.moves u ↔ v ∈ G.movesList u :=
  List.mem_toFinset

/-- Every vertex in `G` has a non-empty outgoing move set. -/
theorem GameArena.moves_nonempty (G : GameArena V) (v : V) : (G.moves v).Nonempty := by
  have hne := G.movesList_nonempty v
  cases h : G.movesList v with
  | nil => exact absurd h hne
  | cons w ws =>
      refine ⟨w, ?_⟩
      rw [GameArena.mem_moves_iff, h]
      simp

/-- A subset `A ⊆ V` is a sub-arena of `G` if every vertex in `A` has at least one outgoing move
staying inside `A`. -/
def IsSubarena (G : GameArena V) (A : Finset V) : Prop :=
  ∀ v ∈ A, (G.moves v ∩ A).Nonempty

/-- The full vertex set `Finset.univ` is always a sub-arena. -/
theorem isSubarena_univ (G : GameArena V) : IsSubarena G Finset.univ := by
  intro v _
  obtain ⟨w, hw⟩ := G.moves_nonempty v
  exact ⟨w, Finset.mem_inter.mpr ⟨hw, Finset.mem_univ w⟩⟩

/-- The empty set is vacuously a sub-arena. -/
theorem isSubarena_empty (G : GameArena V) : IsSubarena G ∅ := by
  intro v hv
  exact absurd hv (Finset.notMem_empty v)

/-- Computable move selector choosing the first legal move from `v` that lands in `S`, falling
back to the head of `G.movesList v` if none exists. -/
def GameArena.pickMoveIn (G : GameArena V) (S : Finset V) (v : V) : V :=
  match (G.movesList v).find? (fun w => decide (w ∈ S)) with
  | some w => w
  | none => (G.movesList v).head (G.movesList_nonempty v)

/-- `G.pickMoveIn S v` is always a legal outgoing move from `v`. -/
theorem GameArena.pickMoveIn_mem_moves (G : GameArena V) (S : Finset V) (v : V) :
    G.pickMoveIn S v ∈ G.moves v := by
  unfold GameArena.pickMoveIn
  cases h : (G.movesList v).find? (fun w => decide (w ∈ S)) with
  | some w =>
      rw [GameArena.mem_moves_iff]
      exact List.mem_of_find?_eq_some h
  | none =>
      rw [GameArena.mem_moves_iff]
      exact List.head_mem (G.movesList_nonempty v)

/-- Whenever `v` has at least one legal move into `S`, `G.pickMoveIn S v` lands in `G.moves v ∩ S`. -/
theorem GameArena.pickMoveIn_mem_inter (G : GameArena V) {S : Finset V} {v : V}
    (hne : (G.moves v ∩ S).Nonempty) :
    G.pickMoveIn S v ∈ G.moves v ∩ S := by
  unfold GameArena.pickMoveIn
  cases h : (G.movesList v).find? (fun w => decide (w ∈ S)) with
  | some w =>
      have hw_mem : w ∈ G.moves v := (G.mem_moves_iff v w).mpr (List.mem_of_find?_eq_some h)
      have hdec : decide (w ∈ S) = true :=
        @List.find?_some V (fun x => decide (x ∈ S)) w (G.movesList v) h
      have hw_S : w ∈ S := of_decide_eq_true hdec
      exact Finset.mem_inter.mpr ⟨hw_mem, hw_S⟩
  | none =>
      obtain ⟨w, hw⟩ := hne
      have hw_l : w ∈ G.movesList v := (G.mem_moves_iff v w).mp (Finset.mem_inter.mp hw).1
      have hw_S : w ∈ S := (Finset.mem_inter.mp hw).2
      have hfalse := List.find?_eq_none.mp h w hw_l
      simp [hw_S] at hfalse

/-- If `v ∈ A` in a sub-arena `A`, `G.pickMoveIn A v` is a legal move staying inside `A`. -/
theorem GameArena.pickMoveIn_subarena (G : GameArena V) {A : Finset V} (hA : IsSubarena G A)
    {v : V} (hv : v ∈ A) :
    G.pickMoveIn A v ∈ G.moves v ∧ G.pickMoveIn A v ∈ A :=
  Finset.mem_inter.mp (G.pickMoveIn_mem_inter (hA v hv))

/-! ## Section 2: Infinite Plays and Infinitely-Often Visited Vertices -/

/-- An infinite play over vertex type `V`. -/
abbrev Play (V : Type*) := ℕ → V

/-- `π` is a valid infinite play in `G` starting at `v₀`. -/
def IsPlayFrom (G : GameArena V) (v₀ : V) (π : Play V) : Prop :=
  π 0 = v₀ ∧ ∀ n : ℕ, G.edge (π n) (π (n + 1))

/-- `π` is a valid infinite play in `G` starting at `v₀` and remaining inside `A` at every step. -/
def IsPlayIn (G : GameArena V) (A : Finset V) (v₀ : V) (π : Play V) : Prop :=
  IsPlayFrom G v₀ π ∧ ∀ n : ℕ, π n ∈ A

/-- Any play from `v₀` is a play in `Finset.univ`. -/
theorem isPlayIn_univ_iff (G : GameArena V) (v₀ : V) (π : Play V) :
    IsPlayIn G Finset.univ v₀ π ↔ IsPlayFrom G v₀ π := by
  simp [IsPlayIn]

/-- Shifting a play in `A` by `k` steps produces a play in `A` starting at `π k`. -/
theorem IsPlayIn.shift {G : GameArena V} {A : Finset V} {v₀ : V} {π : Play V}
    (hπ : IsPlayIn G A v₀ π) (k : ℕ) :
    IsPlayIn G A (π k) (fun n => π (k + n)) := by
  refine ⟨⟨by simp, fun n => ?_⟩, fun n => hπ.2 (k + n)⟩
  simpa [Nat.add_assoc] using hπ.1.2 (k + n)

/-- Shifting a play in `G` by `k` steps produces a play in `G` starting at `π k`. -/
theorem IsPlayFrom.shift {G : GameArena V} {v₀ : V} {π : Play V}
    (hπ : IsPlayFrom G v₀ π) (k : ℕ) :
    IsPlayFrom G (π k) (fun n => π (k + n)) := by
  refine ⟨by simp, fun n => ?_⟩
  simpa [Nat.add_assoc] using hπ.2 (k + n)

end ArenaBasics

section InfSetBasics

variable {V : Type*} [Fintype V]

/-- Vertex `v` is visited infinitely often along play `π`. -/
def InfOften (π : Play V) (v : V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, π n = v

/-- The finite set of vertices visited infinitely often along play `π`. -/
noncomputable def infSet (π : Play V) : Finset V :=
  @Finset.filter V (fun v => InfOften π v) (Classical.decPred _) Finset.univ

/-- Membership characterization of `infSet π`. -/
theorem mem_infSet_iff (π : Play V) (v : V) : v ∈ infSet π ↔ InfOften π v := by
  simp [infSet]

/-- Every infinite play over a finite vertex type visits some vertex infinitely often
(infinite pigeonhole principle). -/
theorem infSet_nonempty (π : Play V) : (infSet π).Nonempty := by
  by_contra hne
  have hnot : ∀ v : V, ∃ N : ℕ, ∀ n ≥ N, π n ≠ v := by
    intro v
    have hv : v ∉ infSet π := fun h => hne ⟨v, h⟩
    rw [mem_infSet_iff, InfOften] at hv
    push Not at hv
    exact hv
  choose bound hbound using hnot
  let M : ℕ := Finset.univ.sup bound
  have hle : bound (π M) ≤ M := Finset.le_sup (f := bound) (Finset.mem_univ (π M))
  exact hbound (π M) M hle rfl

/-- Beyond some finite time threshold `N`, an infinite play over a finite vertex type visits
only vertices belonging to `infSet π`. -/
theorem exists_tail_in_infSet (π : Play V) : ∃ N : ℕ, ∀ n ≥ N, π n ∈ infSet π := by
  classical
  have hfin : ∀ v : V, v ∉ infSet π → ∃ N : ℕ, ∀ n ≥ N, π n ≠ v := by
    intro v hv
    rw [mem_infSet_iff, InfOften] at hv
    push Not at hv
    exact hv
  let bound : V → ℕ := fun v =>
    if h : v ∉ infSet π then Classical.choose (hfin v h) else 0
  refine ⟨Finset.univ.sup bound, fun n hn => ?_⟩
  by_contra hmem
  have hle : bound (π n) ≤ Finset.univ.sup bound :=
    Finset.le_sup (f := bound) (Finset.mem_univ (π n))
  have hspec := Classical.choose_spec (hfin (π n) hmem)
  have hbn : bound (π n) = Classical.choose (hfin (π n) hmem) := by
    simp [bound, hmem]
  exact hspec n (by omega) rfl

/-- If `π` eventually stays inside `S`, then `infSet π ⊆ S`. -/
theorem infSet_subset_of_eventually_mem {π : Play V} {S : Finset V} {N : ℕ}
    (hS : ∀ n ≥ N, π n ∈ S) : infSet π ⊆ S := by
  intro v hv
  obtain ⟨n, hn, rfl⟩ := (mem_infSet_iff π v).mp hv N
  exact hS n hn

/-- Shifting a play by a finite prefix preserves `infSet`. -/
theorem infSet_shift (π : Play V) (k : ℕ) : infSet (fun n => π (k + n)) = infSet π := by
  ext v
  simp only [mem_infSet_iff, InfOften]
  constructor
  · intro h N
    obtain ⟨n, hn, hv⟩ := h N
    exact ⟨k + n, by omega, hv⟩
  · intro h N
    obtain ⟨n, hn, hv⟩ := h (k + N)
    exact ⟨n - k, by omega, by rwa [Nat.add_sub_cancel' (by omega)]⟩

end InfSetBasics

/-! ## Section 3: General, Positional, and Finite-Memory Strategies -/

section PlayPrefixBasics

variable {V : Type*}

/-- The finite prefix `[π 0, π 1, ..., π (n - 1)]` of a play `π`. -/
def playPrefix (π : Play V) (n : ℕ) : List V :=
  List.ofFn (fun i : Fin n => π i.val)

/-- Length of `playPrefix π n`. -/
@[simp] theorem playPrefix_length (π : Play V) (n : ℕ) : (playPrefix π n).length = n := by
  simp [playPrefix]

/-- `playPrefix π 0` is empty. -/
@[simp] theorem playPrefix_zero (π : Play V) : playPrefix π 0 = [] := rfl

/-- `playPrefix π (n + 1)` appends `π n` to `playPrefix π n`. -/
theorem playPrefix_succ (π : Play V) (n : ℕ) :
    playPrefix π (n + 1) = playPrefix π n ++ [π n] := by
  apply List.ext_getElem
  · simp [playPrefix]
  · intro i h1 h2
    simp only [playPrefix, List.length_ofFn] at h1
    simp only [playPrefix, List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · simp
    · have hieq : i = n := by omega
      subst hieq
      simp

end PlayPrefixBasics

section StrategyBasics

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A general history-dependent strategy receives the prior history `hist` and current vertex `v`,
and outputs the next vertex. -/
abbrev Strategy (V : Type*) := List V → V → V

/-- A general strategy is legal for player `p` in `G` if every move from a `p`-vertex is an edge. -/
def Strategy.IsLegal (G : GameArena V) (p : Player) (σ : Strategy V) : Prop :=
  ∀ hist : List V, ∀ v : V, G.owner v = p → G.edge v (σ hist v)

/-- Play `π` conforms to general strategy `σ` for player `p`. -/
def Strategy.Conforms (G : GameArena V) (p : Player) (σ : Strategy V) (π : Play V) : Prop :=
  ∀ n : ℕ, G.owner (π n) = p → π (n + 1) = σ (playPrefix π n) (π n)

/-- General strategy `σ` wins winning condition `W` for player `p` from `v₀`. -/
def Strategy.WinsFrom (G : GameArena V) (p : Player) (W : Play V → Prop) (v₀ : V)
    (σ : Strategy V) : Prop :=
  σ.IsLegal G p ∧ ∀ π : Play V, IsPlayFrom G v₀ π → σ.Conforms G p π → W π

/-- Auxiliary state `(history, currentVertex)` used to construct the unique play induced by two
general strategies `σ₀` (for `p0`) and `σ₁` (for `p1`). -/
def inducedPlayState (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) : ℕ → List V × V
  | 0 => ([], v₀)
  | n + 1 =>
      let st := inducedPlayState G σ₀ σ₁ v₀ n
      let nxt := if G.owner st.2 = .p0 then σ₀ st.1 st.2 else σ₁ st.1 st.2
      (st.1 ++ [st.2], nxt)

/-- The unique infinite play starting at `v₀` induced by general strategies `σ₀` (for `p0`)
and `σ₁` (for `p1`). -/
def inducedPlay (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) : Play V :=
  fun n => (inducedPlayState G σ₀ σ₁ v₀ n).2

/-- The accumulated history of `inducedPlayState` matches `playPrefix (inducedPlay ...)`. -/
theorem inducedPlayState_fst (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) (n : ℕ) :
    (inducedPlayState G σ₀ σ₁ v₀ n).1 = playPrefix (inducedPlay G σ₀ σ₁ v₀) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [inducedPlayState, playPrefix_succ, inducedPlay]
      rw [ih]

/-- Step equation for `inducedPlay`. -/
theorem inducedPlay_succ (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) (n : ℕ) :
    inducedPlay G σ₀ σ₁ v₀ (n + 1) =
      if G.owner (inducedPlay G σ₀ σ₁ v₀ n) = .p0 then
        σ₀ (playPrefix (inducedPlay G σ₀ σ₁ v₀) n) (inducedPlay G σ₀ σ₁ v₀ n)
      else
        σ₁ (playPrefix (inducedPlay G σ₀ σ₁ v₀) n) (inducedPlay G σ₀ σ₁ v₀ n) := by
  simp only [inducedPlay, inducedPlayState]
  rw [inducedPlayState_fst]
  rfl

/-- `inducedPlay` is a valid play from `v₀` when both strategies are legal. -/
theorem inducedPlay_isPlayFrom (G : GameArena V) {σ₀ σ₁ : Strategy V}
    (h₀ : σ₀.IsLegal G .p0) (h₁ : σ₁.IsLegal G .p1) (v₀ : V) :
    IsPlayFrom G v₀ (inducedPlay G σ₀ σ₁ v₀) := by
  refine ⟨rfl, fun n => ?_⟩
  rw [inducedPlay_succ]
  split_ifs with ho
  · exact h₀ _ _ ho
  · exact h₁ _ _ (Player.ne_iff_eq_opp.mp ho)

/-- `inducedPlay` conforms to `σ₀` for `p0`. -/
theorem inducedPlay_conforms_p0 (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) :
    σ₀.Conforms G .p0 (inducedPlay G σ₀ σ₁ v₀) := by
  intro n ho
  rw [inducedPlay_succ]
  simp [ho]

/-- `inducedPlay` conforms to `σ₁` for `p1`. -/
theorem inducedPlay_conforms_p1 (G : GameArena V) (σ₀ σ₁ : Strategy V) (v₀ : V) :
    σ₁.Conforms G .p1 (inducedPlay G σ₀ σ₁ v₀) := by
  intro n ho
  have hne : G.owner (inducedPlay G σ₀ σ₁ v₀ n) ≠ .p0 := by rw [ho]; decide
  rw [inducedPlay_succ]
  simp [hne]

/-- Soundness of game exclusion: Player 0 and Player 1 cannot simultaneously have winning
general strategies for complementary objectives from the same starting vertex `v₀`. -/
theorem not_both_strategies_win (G : GameArena V) {W : Play V → Prop} {v₀ : V}
    {σ₀ σ₁ : Strategy V}
    (h₀ : σ₀.WinsFrom G .p0 W v₀)
    (h₁ : σ₁.WinsFrom G .p1 (fun π => ¬ W π) v₀) : False := by
  let π := inducedPlay G σ₀ σ₁ v₀
  have hplay : IsPlayFrom G v₀ π := inducedPlay_isPlayFrom G h₀.1 h₁.1 v₀
  have hw₀ : W π := h₀.2 π hplay (inducedPlay_conforms_p0 G σ₀ σ₁ v₀)
  have hw₁ : ¬ W π := h₁.2 π hplay (inducedPlay_conforms_p1 G σ₀ σ₁ v₀)
  exact hw₁ hw₀

/-- A positional (memoryless) strategy selects the next vertex solely from the current vertex. -/
abbrev PosStrategy (V : Type*) := V → V

/-- Embed a positional strategy into general history-dependent strategies. -/
def PosStrategy.toStrategy (σ : PosStrategy V) : Strategy V :=
  fun _ v => σ v

/-- A positional strategy is legal on sub-arena `A` for player `p` if every move from a
`p`-vertex in `A` is an edge staying inside `A`. -/
def PosStrategy.IsLegalOn (G : GameArena V) (A : Finset V) (p : Player) (σ : PosStrategy V) :
    Prop :=
  ∀ v ∈ A, G.owner v = p → G.edge v (σ v) ∧ σ v ∈ A

/-- A positional strategy is globally legal for player `p` in `G`. -/
def PosStrategy.IsLegal (G : GameArena V) (p : Player) (σ : PosStrategy V) : Prop :=
  ∀ v : V, G.owner v = p → G.edge v (σ v)

/-- Global legality equals legality on `Finset.univ`. -/
theorem PosStrategy.isLegalOn_univ_iff (G : GameArena V) (p : Player) (σ : PosStrategy V) :
    σ.IsLegalOn G Finset.univ p ↔ σ.IsLegal G p := by
  simp [PosStrategy.IsLegalOn, PosStrategy.IsLegal]

/-- Play `π` conforms to positional strategy `σ` for player `p`. -/
def PosStrategy.Conforms (G : GameArena V) (p : Player) (σ : PosStrategy V) (π : Play V) : Prop :=
  ∀ n : ℕ, G.owner (π n) = p → π (n + 1) = σ (π n)

/-- Conformance to `σ` is preserved under shifting `π` by `k` steps. -/
theorem PosStrategy.Conforms.shift {G : GameArena V} {p : Player} {σ : PosStrategy V} {π : Play V}
    (hc : σ.Conforms G p π) (k : ℕ) :
    σ.Conforms G p (fun n => π (k + n)) := by
  intro n ho
  simpa [Nat.add_assoc] using hc (k + n) ho

/-- Positional conformance coincides with general conformance of `σ.toStrategy`. -/
theorem PosStrategy.conforms_toStrategy_iff (G : GameArena V) (p : Player) (σ : PosStrategy V)
    (π : Play V) :
    σ.toStrategy.Conforms G p π ↔ σ.Conforms G p π :=
  Iff.rfl

/-- Positional strategy `σ` wins `W` for player `p` on region `R` inside sub-arena `A`. -/
def PosStrategy.WinsOnRegion (G : GameArena V) (A : Finset V) (p : Player) (W : Play V → Prop)
    (R : Finset V) (σ : PosStrategy V) : Prop :=
  σ.IsLegalOn G A p ∧ ∀ v₀ ∈ R, ∀ π : Play V, IsPlayIn G A v₀ π → σ.Conforms G p π → W π

/-- Positional strategy `σ` wins `W` for player `p` from `v₀` in the full arena `G`. -/
def PosStrategy.WinsFrom (G : GameArena V) (p : Player) (W : Play V → Prop) (v₀ : V)
    (σ : PosStrategy V) : Prop :=
  σ.IsLegal G p ∧ ∀ π : Play V, IsPlayFrom G v₀ π → σ.Conforms G p π → W π

/-- A positional winning strategy yields a general winning strategy. -/
theorem PosStrategy.WinsFrom.toStrategy {G : GameArena V} {p : Player} {W : Play V → Prop}
    {v₀ : V} {σ : PosStrategy V} (h : σ.WinsFrom G p W v₀) :
    σ.toStrategy.WinsFrom G p W v₀ :=
  ⟨fun _ v ho => h.1 v ho, fun π hπ hc => h.2 π hπ hc⟩

/-- The unique infinite play induced by two positional strategies `σ₀` (for `p0`) and `σ₁`
(for `p1`) starting at `v₀`. -/
def inducedPosPlay (G : GameArena V) (σ₀ σ₁ : PosStrategy V) (v₀ : V) : Play V
  | 0 => v₀
  | n + 1 =>
      let v := inducedPosPlay G σ₀ σ₁ v₀ n
      if G.owner v = .p0 then σ₀ v else σ₁ v

/-- `inducedPosPlay` stays inside `A` and is a valid play in `A` when `σ₀, σ₁` are legal on `A`. -/
theorem inducedPosPlay_isPlayIn (G : GameArena V) {A : Finset V} {σ₀ σ₁ : PosStrategy V}
    (h₀ : σ₀.IsLegalOn G A .p0) (h₁ : σ₁.IsLegalOn G A .p1) {v₀ : V} (hv₀ : v₀ ∈ A) :
    IsPlayIn G A v₀ (inducedPosPlay G σ₀ σ₁ v₀) := by
  have hmem : ∀ n : ℕ, inducedPosPlay G σ₀ σ₁ v₀ n ∈ A := by
    intro n
    induction n with
    | zero => exact hv₀
    | succ n ih =>
        dsimp only [inducedPosPlay]
        split_ifs with ho
        · exact (h₀ _ ih ho).2
        · exact (h₁ _ ih (Player.ne_iff_eq_opp.mp ho)).2
  refine ⟨⟨rfl, fun n => ?_⟩, hmem⟩
  dsimp only [inducedPosPlay]
  split_ifs with ho
  · exact (h₀ _ (hmem n) ho).1
  · exact (h₁ _ (hmem n) (Player.ne_iff_eq_opp.mp ho)).1

/-- `inducedPosPlay` conforms to `σ₀` for `p0`. -/
theorem inducedPosPlay_conforms_p0 (G : GameArena V) (σ₀ σ₁ : PosStrategy V) (v₀ : V) :
    σ₀.Conforms G .p0 (inducedPosPlay G σ₀ σ₁ v₀) := by
  intro n ho
  dsimp only [inducedPosPlay]
  simp [ho]

/-- `inducedPosPlay` conforms to `σ₁` for `p1`. -/
theorem inducedPosPlay_conforms_p1 (G : GameArena V) (σ₀ σ₁ : PosStrategy V) (v₀ : V) :
    σ₁.Conforms G .p1 (inducedPosPlay G σ₀ σ₁ v₀) := by
  intro n ho
  dsimp only [inducedPosPlay]
  have hne : G.owner (inducedPosPlay G σ₀ σ₁ v₀ n) ≠ .p0 := by rw [ho]; decide
  simp [hne]

end StrategyBasics

section FiniteMemoryCore

variable {V : Type*}

/-- A finite-state (finite-memory Mealy transducer) strategy with memory state space `M`, initial
memory state `init`, transition function `update : M → V → M`, and move function
`next : M → V → V`. -/
structure FiniteMemoryStrategy (V M : Type*) where
  -- Initial memory state at step 0.
  init : M
  -- Memory transition updated upon visiting a vertex `v`.
  update : M → V → M
  -- Next-vertex decision function given current memory `m` and vertex `v`.
  next : M → V → V

/-- Memory state sequence of a finite-memory strategy `fms` along an infinite play `π`. -/
def FiniteMemoryStrategy.memRun {M : Type*} (fms : FiniteMemoryStrategy V M) (π : Play V) :
    ℕ → M
  | 0 => fms.init
  | n + 1 => fms.update (fms.memRun π n) (π n)

/-- `memRun` equals folding `fms.update` over `playPrefix π n`. -/
theorem FiniteMemoryStrategy.memRun_eq_foldl {M : Type*} (fms : FiniteMemoryStrategy V M)
    (π : Play V) (n : ℕ) :
    fms.memRun π n = (playPrefix π n).foldl fms.update fms.init := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [FiniteMemoryStrategy.memRun, playPrefix_succ, List.foldl_append, List.foldl_cons,
        List.foldl_nil, ← ih]

end FiniteMemoryCore

section ArenaDeterminacy

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite-memory strategy is legal for player `p` in `G` if `fms.next m v` is always a legal
edge whenever `v` is owned by `p`. -/
def FiniteMemoryStrategy.IsLegal {M : Type*} (G : GameArena V) (p : Player)
    (fms : FiniteMemoryStrategy V M) : Prop :=
  ∀ m : M, ∀ v : V, G.owner v = p → G.edge v (fms.next m v)

/-- Play `π` conforms to finite-memory strategy `fms` for player `p`. -/
def FiniteMemoryStrategy.Conforms {M : Type*} (G : GameArena V) (p : Player)
    (fms : FiniteMemoryStrategy V M) (π : Play V) : Prop :=
  ∀ n : ℕ, G.owner (π n) = p → π (n + 1) = fms.next (fms.memRun π n) (π n)

/-- Finite-memory strategy `fms` wins `W` for player `p` from `v₀`. -/
def FiniteMemoryStrategy.WinsFrom {M : Type*} (G : GameArena V) (p : Player)
    (W : Play V → Prop) (v₀ : V) (fms : FiniteMemoryStrategy V M) : Prop :=
  fms.IsLegal G p ∧ ∀ π : Play V, IsPlayFrom G v₀ π → fms.Conforms G p π → W π

/-- Convert a finite-memory strategy into a general history-dependent strategy. -/
def FiniteMemoryStrategy.toStrategy {M : Type*} (fms : FiniteMemoryStrategy V M) : Strategy V :=
  fun hist v => fms.next (hist.foldl fms.update fms.init) v

/-- Finite-memory conformance coincides with general conformance of `fms.toStrategy`. -/
theorem FiniteMemoryStrategy.conforms_toStrategy_iff {M : Type*} (G : GameArena V) (p : Player)
    (fms : FiniteMemoryStrategy V M) (π : Play V) :
    fms.toStrategy.Conforms G p π ↔ fms.Conforms G p π := by
  constructor <;> intro h n ho
  · have hn := h n ho
    rwa [FiniteMemoryStrategy.toStrategy, ← fms.memRun_eq_foldl π n] at hn
  · rw [FiniteMemoryStrategy.toStrategy, ← fms.memRun_eq_foldl π n]
    exact h n ho

/-- A winning finite-memory strategy induces a winning general strategy. -/
theorem FiniteMemoryStrategy.WinsFrom.toStrategy {M : Type*} {G : GameArena V} {p : Player}
    {W : Play V → Prop} {v₀ : V} {fms : FiniteMemoryStrategy V M}
    (h : fms.WinsFrom G p W v₀) :
    fms.toStrategy.WinsFrom G p W v₀ :=
  ⟨fun hist v ho => h.1 (hist.foldl fms.update fms.init) v ho,
   fun π hπ hc => h.2 π hπ ((fms.conforms_toStrategy_iff G p π).mp hc)⟩

/-- Every positional strategy is a 1-state (`Unit`-memory) finite-memory strategy. -/
def PosStrategy.toFiniteMemory (σ : PosStrategy V) : FiniteMemoryStrategy V Unit where
  init := ()
  update := fun _ _ => ()
  next := fun _ v => σ v

/-- A winning positional strategy is a 1-state winning finite-memory strategy. -/
theorem PosStrategy.WinsFrom.toFiniteMemory {G : GameArena V} {p : Player} {W : Play V → Prop}
    {v₀ : V} {σ : PosStrategy V} (h : σ.WinsFrom G p W v₀) :
    σ.toFiniteMemory.WinsFrom G p W v₀ :=
  ⟨fun _ v ho => h.1 v ho, fun π hπ hc => h.2 π hπ hc⟩

/-! ## Section 4: The Attractor Operator and Trap Invariants -/

/-- One step of the `p`-attractor operator restricted to sub-arena `A`: adds all vertices `v ∈ A`
from which `p` can force entry into `X` in one move (either `owner v = p` with a move into `X`,
or `owner v = p.opp` with all moves in `A` landing in `X`). -/
def attrStepOn (G : GameArena V) (A : Finset V) (p : Player) (X : Finset V) : Finset V :=
  X ∪ A.filter (fun v =>
    (G.owner v = p ∧ ∃ w ∈ G.moves v ∩ A, w ∈ X) ∨
    (G.owner v = p.opp ∧ ∀ w ∈ G.moves v ∩ A, w ∈ X))

/-- `k`-fold iteration of `attrStepOn G A p` starting from `T ∩ A`. -/
def attrIterOn (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) : ℕ → Finset V
  | 0 => T ∩ A
  | k + 1 => attrStepOn G A p (attrIterOn G A p T k)

/-- The exact `p`-attractor of `T` inside sub-arena `A`, computed in `A.card` iterations. -/
def attractorOn (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) : Finset V :=
  attrIterOn G A p T A.card

/-- The global `p`-attractor of `T` in `G`. -/
def attractor (G : GameArena V) (p : Player) (T : Finset V) : Finset V :=
  attractorOn G Finset.univ p T

/-- `X` is always a subset of `attrStepOn G A p X`. -/
theorem subset_attrStepOn (G : GameArena V) (A : Finset V) (p : Player) (X : Finset V) :
    X ⊆ attrStepOn G A p X :=
  Finset.subset_union_left

/-- `attrStepOn G A p` preserves subsets of `A`. -/
theorem attrStepOn_subset (G : GameArena V) {A X : Finset V} (p : Player) (hX : X ⊆ A) :
    attrStepOn G A p X ⊆ A := by
  refine Finset.union_subset hX ?_
  exact Finset.filter_subset _ A

/-- `attrStepOn G A p` is monotone in `X`. -/
theorem attrStepOn_mono (G : GameArena V) (A : Finset V) (p : Player) {X Y : Finset V}
    (hXY : X ⊆ Y) : attrStepOn G A p X ⊆ attrStepOn G A p Y := by
  intro v hv
  rcases Finset.mem_union.mp hv with hvX | hvF
  · exact Finset.mem_union_left _ (hXY hvX)
  · refine Finset.mem_union_right _ ?_
    rw [Finset.mem_filter] at hvF ⊢
    refine ⟨hvF.1, ?_⟩
    rcases hvF.2 with ⟨ho, w, hw, hwX⟩ | ⟨ho, hall⟩
    · exact Or.inl ⟨ho, w, hw, hXY hwX⟩
    · exact Or.inr ⟨ho, fun w hw => hXY (hall w hw)⟩

/-- Every `attrIterOn` stage stays inside `A`. -/
theorem attrIterOn_subset (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) (k : ℕ) :
    attrIterOn G A p T k ⊆ A := by
  induction k with
  | zero => exact Finset.inter_subset_right
  | succ k ih => exact attrStepOn_subset G p ih

/-- `attractorOn G A p T` is a subset of `A`. -/
theorem attractorOn_subset (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) :
    attractorOn G A p T ⊆ A :=
  attrIterOn_subset G A p T A.card

/-- `attrIterOn` is monotone in the iteration count `k`. -/
theorem attrIterOn_mono (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V)
    {k m : ℕ} (hkm : k ≤ m) :
    attrIterOn G A p T k ⊆ attrIterOn G A p T m := by
  induction hkm with
  | refl => exact Finset.Subset.rfl
  | step _ ih => exact ih.trans (subset_attrStepOn G A p _)

/-- `T ∩ A` is contained in `attractorOn G A p T`. -/
theorem target_inter_subset_attractorOn (G : GameArena V) (A : Finset V) (p : Player)
    (T : Finset V) :
    T ∩ A ⊆ attractorOn G A p T :=
  attrIterOn_mono G A p T (Nat.zero_le A.card)

/-- If `T ⊆ A`, then `T ⊆ attractorOn G A p T`. -/
theorem target_subset_attractorOn (G : GameArena V) {A T : Finset V} (p : Player) (hT : T ⊆ A) :
    T ⊆ attractorOn G A p T := by
  have h := target_inter_subset_attractorOn G A p T
  rwa [Finset.inter_eq_left.mpr hT] at h

/-- If `attrIterOn` stabilizes at step `k`, it remains identical at all later steps `k + m`. -/
theorem attrIterOn_stable (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) {k : ℕ}
    (hfix : attrIterOn G A p T (k + 1) = attrIterOn G A p T k) (m : ℕ) :
    attrIterOn G A p T (k + m) = attrIterOn G A p T k := by
  induction m with
  | zero => rfl
  | succ m ih =>
      rw [← Nat.add_assoc, attrIterOn, ih]
      exact hfix

/-- If `attrIterOn` has not stabilized by step `k`, its cardinality is at least `k`. -/
theorem card_attrIterOn_ge_of_not_stable (G : GameArena V) (A : Finset V) (p : Player)
    (T : Finset V) (k : ℕ)
    (hns : ∀ j < k, attrIterOn G A p T (j + 1) ≠ attrIterOn G A p T j) :
    k ≤ (attrIterOn G A p T k).card := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
      have hk : k ≤ (attrIterOn G A p T k).card := ih (fun j hj => hns j (Nat.lt_succ_of_lt hj))
      have hsub : attrIterOn G A p T k ⊆ attrIterOn G A p T (k + 1) := subset_attrStepOn G A p _
      have hne : attrIterOn G A p T k ≠ attrIterOn G A p T (k + 1) :=
        Ne.symm (hns k (Nat.lt_succ_self k))
      have hlt : (attrIterOn G A p T k).card < (attrIterOn G A p T (k + 1)).card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
      omega

/-- Fixed-point theorem: `attractorOn G A p T` is an exact fixed point of `attrStepOn G A p`. -/
theorem attractorOn_fixpoint (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) :
    attrStepOn G A p (attractorOn G A p T) = attractorOn G A p T := by
  by_cases hst : ∃ j ≤ A.card, attrIterOn G A p T (j + 1) = attrIterOn G A p T j
  · obtain ⟨j, hj, hfix⟩ := hst
    have h1 : attrIterOn G A p T A.card = attrIterOn G A p T j := by
      have := attrIterOn_stable G A p T hfix (A.card - j)
      rwa [Nat.add_sub_cancel' hj] at this
    have h2 : attrIterOn G A p T (A.card + 1) = attrIterOn G A p T j := by
      have := attrIterOn_stable G A p T hfix (A.card - j + 1)
      have heq : j + (A.card - j + 1) = A.card + 1 := by omega
      rwa [heq] at this
    simpa [attractorOn, attrIterOn, h1] using h2
  · push Not at hst
    have hge : A.card + 1 ≤ (attrIterOn G A p T (A.card + 1)).card :=
      card_attrIterOn_ge_of_not_stable G A p T (A.card + 1) (fun j hj => hst j (Nat.lt_succ_iff.mp hj))
    have hle : (attrIterOn G A p T (A.card + 1)).card ≤ A.card :=
      Finset.card_le_card (attrIterOn_subset G A p T (A.card + 1))
    omega

/-- Closure of `attractorOn` under `p`-owned vertices with a move into the attractor. -/
theorem mem_attractorOn_of_owner_eq (G : GameArena V) {A T : Finset V} {p : Player} {v w : V}
    (hv : v ∈ A) (ho : G.owner v = p) (hw : w ∈ G.moves v ∩ A) (hwA : w ∈ attractorOn G A p T) :
    v ∈ attractorOn G A p T := by
  rw [← attractorOn_fixpoint G A p T]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, Or.inl ⟨ho, w, hw, hwA⟩⟩)

/-- Closure of `attractorOn` under `p.opp`-owned vertices all of whose moves in `A` enter the
attractor. -/
theorem mem_attractorOn_of_owner_opp (G : GameArena V) {A T : Finset V} {p : Player} {v : V}
    (hv : v ∈ A) (ho : G.owner v = p.opp)
    (hall : ∀ w ∈ G.moves v ∩ A, w ∈ attractorOn G A p T) :
    v ∈ attractorOn G A p T := by
  rw [← attractorOn_fixpoint G A p T]
  exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, Or.inr ⟨ho, hall⟩⟩)

/-- A subset `B ⊆ A` is a `p`-trap inside `A` if `p` cannot escape `B` (all `p`-moves inside `A`
stay in `B`) while `p.opp` can always stay in `B` (every `p.opp`-vertex in `B` has a move in `B`). -/
def IsTrapOn (G : GameArena V) (A : Finset V) (p : Player) (B : Finset V) : Prop :=
  B ⊆ A ∧
  (∀ v ∈ B, G.owner v = p → ∀ w ∈ G.moves v ∩ A, w ∈ B) ∧
  (∀ v ∈ B, G.owner v = p.opp → ∃ w ∈ G.moves v ∩ A, w ∈ B)

/-- A global `p`-trap in `G`. -/
def IsTrap (G : GameArena V) (p : Player) (B : Finset V) : Prop :=
  IsTrapOn G Finset.univ p B

/-- The complement `A \ attractorOn G A p T` is always a `p`-trap inside `A`. -/
theorem sdiff_attractorOn_isTrapOn (G : GameArena V) {A : Finset V} (p : Player) (T : Finset V) :
    IsTrapOn G A p (A \ attractorOn G A p T) := by
  refine ⟨Finset.sdiff_subset, ?_, ?_⟩
  · intro v hv ho w hw
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
    have hvnot : v ∉ attractorOn G A p T := (Finset.mem_sdiff.mp hv).2
    refine Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, fun hwA => ?_⟩
    exact hvnot (mem_attractorOn_of_owner_eq G hvA ho hw hwA)
  · intro v hv ho
    have hvA : v ∈ A := (Finset.mem_sdiff.mp hv).1
    have hvnot : v ∉ attractorOn G A p T := (Finset.mem_sdiff.mp hv).2
    by_contra hno
    push Not at hno
    have hall : ∀ w ∈ G.moves v ∩ A, w ∈ attractorOn G A p T := by
      intro w hw
      by_contra hw'
      exact hno w hw (Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hw).2, hw'⟩)
    exact hvnot (mem_attractorOn_of_owner_opp G hvA ho hall)

/-- Every `p`-trap inside a sub-arena `A` is itself a sub-arena. -/
theorem IsTrapOn.isSubarena {G : GameArena V} {A B : Finset V} {p : Player}
    (hA : IsSubarena G A) (hB : IsTrapOn G A p B) : IsSubarena G B := by
  intro v hv
  rcases Player.eq_or_eq_opp (G.owner v) p with ho | ho
  · obtain ⟨w, hw⟩ := hA v (hB.1 hv)
    exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hB.2.1 v hv ho w hw⟩⟩
  · obtain ⟨w, hw, hwB⟩ := hB.2.2 v hv ho
    exact ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1, hwB⟩⟩

/-- Computable positional trap-staying strategy for `p.opp` on a `p`-trap `B` inside `A`: inside
`B`, stay in `B`; outside `B`, pick any legal move inside `A`. -/
def trapStrategyOn (G : GameArena V) (A B : Finset V) : PosStrategy V :=
  fun v => if v ∈ B then G.pickMoveIn B v else G.pickMoveIn A v

/-- `trapStrategyOn G A B` is legal on `A` for `p.opp` when `B` is a `p`-trap in sub-arena `A`. -/
theorem trapStrategyOn_isLegalOn (G : GameArena V) {A B : Finset V} {p : Player}
    (hA : IsSubarena G A) (hB : IsTrapOn G A p B) :
    (trapStrategyOn G A B).IsLegalOn G A p.opp := by
  intro v hv ho
  unfold trapStrategyOn
  split_ifs with hvB
  · have hsub : IsSubarena G B := hB.isSubarena hA
    obtain ⟨hm, hmemB⟩ := G.pickMoveIn_subarena hsub hvB
    exact ⟨hm, hB.1 hmemB⟩
  · exact G.pickMoveIn_subarena hA hv

/-- Any play in `A` starting in a `p`-trap `B` and conforming to `trapStrategyOn G A B` for
`p.opp` stays inside `B` forever. -/
theorem trapStrategyOn_stays (G : GameArena V) {A B : Finset V} {p : Player}
    (hA : IsSubarena G A) (hB : IsTrapOn G A p B)
    {v₀ : V} (hv₀ : v₀ ∈ B) {π : Play V} (hπ : IsPlayIn G A v₀ π)
    (hc : (trapStrategyOn G A B).Conforms G p.opp π) :
    ∀ n : ℕ, π n ∈ B := by
  intro n
  induction n with
  | zero => rwa [hπ.1.1]
  | succ n ih =>
      rcases Player.eq_or_eq_opp (G.owner (π n)) p with ho | ho
      · exact hB.2.1 (π n) ih ho (π (n + 1)) (Finset.mem_inter.mpr ⟨hπ.1.2 n, hπ.2 (n + 1)⟩)
      · rw [hc n ho]
        unfold trapStrategyOn
        simp only [ih, ↓reduceIte]
        exact (G.pickMoveIn_subarena (hB.isSubarena hA) ih).2

/-- Auxiliary recursion finding the smallest `k ≤ limit` with `v ∈ attrIterOn G A p T k`. -/
def attrRankAux (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) (v : V) : ℕ → ℕ
  | 0 => 0
  | k + 1 =>
      let r := attrRankAux G A p T v k
      if v ∈ attrIterOn G A p T r then r else k + 1

/-- Computable attractor rank of `v`: the least `k ≤ A.card` with `v ∈ attrIterOn G A p T k`
(when `v ∈ attractorOn G A p T`). -/
def attrRankOn (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) (v : V) : ℕ :=
  attrRankAux G A p T v A.card

/-- Upper bound `attrRankAux ... k ≤ k`. -/
theorem attrRankAux_le (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) (v : V)
    (k : ℕ) : attrRankAux G A p T v k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl 0
  | succ k ih =>
      unfold attrRankAux
      dsimp only
      split_ifs
      · exact Nat.le_succ_of_le ih
      · exact Nat.le_refl _

/-- If `v ∈ attrIterOn G A p T k`, then `v ∈ attrIterOn G A p T (attrRankAux ... k)` and no
strictly smaller index contains `v`. -/
theorem attrRankAux_spec (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) (v : V)
    (k : ℕ) (hv : v ∈ attrIterOn G A p T k) :
    v ∈ attrIterOn G A p T (attrRankAux G A p T v k) ∧
    ∀ j < attrRankAux G A p T v k, v ∉ attrIterOn G A p T j := by
  induction k with
  | zero =>
      exact ⟨hv, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | succ k ih =>
      unfold attrRankAux
      dsimp only
      split_ifs with hmem
      · have hle : attrRankAux G A p T v k ≤ k := attrRankAux_le G A p T v k
        have hvk : v ∈ attrIterOn G A p T k := attrIterOn_mono G A p T hle hmem
        exact ih hvk
      · refine ⟨hv, fun j hj => ?_⟩
        intro hvj
        have hjk : j ≤ k := Nat.lt_succ_iff.mp hj
        have hvk : v ∈ attrIterOn G A p T k := attrIterOn_mono G A p T hjk hvj
        exact hmem (ih hvk).1

/-- Membership in `attractorOn` is witnessed at `attrRankOn`, and `attrRankOn` is minimal. -/
theorem attrRankOn_spec (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) {v : V}
    (hv : v ∈ attractorOn G A p T) :
    v ∈ attrIterOn G A p T (attrRankOn G A p T v) ∧
    ∀ j < attrRankOn G A p T v, v ∉ attrIterOn G A p T j :=
  attrRankAux_spec G A p T v A.card hv

/-- `attrRankOn = 0` for vertices in `T ∩ A`. -/
theorem attrRankOn_eq_zero_iff (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V)
    {v : V} (hv : v ∈ attractorOn G A p T) :
    attrRankOn G A p T v = 0 ↔ v ∈ T ∩ A := by
  have ⟨hmem, hmin⟩ := attrRankOn_spec G A p T hv
  constructor
  · intro hz
    rwa [hz, attrIterOn] at hmem
  · intro hvT
    by_contra hnz
    exact hmin 0 (Nat.pos_of_ne_zero hnz) hvT

/-- Computable positional attractor strategy for player `p` on sub-arena `A` targeting `T`:
at `v ∈ attractorOn G A p T \ T`, steps to a neighbor in `A` of strictly smaller attractor rank;
elsewhere picks any legal move in `A`. -/
def attrStrategyOn (G : GameArena V) (A : Finset V) (p : Player) (T : Finset V) : PosStrategy V :=
  fun v =>
    if v ∈ attractorOn G A p T ∧ v ∉ T then
      let r := attrRankOn G A p T v
      G.pickMoveIn (A ∩ attrIterOn G A p T (r - 1)) v
    else
      G.pickMoveIn A v

/-- `attrStrategyOn G A p T` is legal on sub-arena `A` for player `p`. -/
theorem attrStrategyOn_isLegalOn (G : GameArena V) {A : Finset V} (hA : IsSubarena G A)
    (p : Player) (T : Finset V) :
    (attrStrategyOn G A p T).IsLegalOn G A p := by
  intro v hv ho
  unfold attrStrategyOn
  split_ifs with hcond
  · dsimp only
    rcases hcond with ⟨hvAttr, hvnotT⟩
    have hrank := attrRankOn_spec G A p T hvAttr
    set r := attrRankOn G A p T v
    have hr_pos : 0 < r := by
      by_contra hz
      have h0 : r = 0 := Nat.eq_zero_of_not_pos hz
      have hvTA := (attrRankOn_eq_zero_iff G A p T hvAttr).mp h0
      exact hvnotT (Finset.mem_inter.mp hvTA).1
    obtain ⟨r', hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
    have hmem_succ : v ∈ attrStepOn G A p (attrIterOn G A p T r') := by
      rw [hr_eq] at hrank
      exact hrank.1
    have hnot_prev : v ∉ attrIterOn G A p T r' := hrank.2 r' (by omega)
    have hfilt := (Finset.mem_union.mp hmem_succ).resolve_left hnot_prev
    have hdisj := (Finset.mem_filter.mp hfilt).2
    have hex : ∃ w ∈ G.moves v ∩ A, w ∈ attrIterOn G A p T r' := by
      rcases hdisj with ⟨_, h⟩ | ⟨hopp, _⟩
      · exact h
      · exact absurd (ho.symm.trans hopp) (Player.ne_opp p)
    obtain ⟨w, hw, hwprev⟩ := hex
    have hne : (G.moves v ∩ (A ∩ attrIterOn G A p T r')).Nonempty :=
      ⟨w, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).1,
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hw).2, hwprev⟩⟩⟩
    have hpick := G.pickMoveIn_mem_inter hne
    have hsub : r - 1 = r' := by omega
    rw [hsub]
    exact ⟨(Finset.mem_inter.mp hpick).1, (Finset.mem_inter.mp (Finset.mem_inter.mp hpick).2).1⟩
  · exact G.pickMoveIn_subarena hA hv

/-- One-step rank descent for `attrStrategyOn`: from any `v ∈ attractorOn G A p T \ T`, any
legal move in `A` conforming to `attrStrategyOn` for `p` stays in `attractorOn` and strictly
decreases `attrRankOn`. -/
theorem attrStrategyOn_step_rank (G : GameArena V) {A : Finset V} (p : Player) (T : Finset V)
    {v w : V} (hvAttr : v ∈ attractorOn G A p T) (hvnotT : v ∉ T)
    (hw : w ∈ G.moves v ∩ A)
    (hconf : G.owner v = p → w = attrStrategyOn G A p T v) :
    w ∈ attractorOn G A p T ∧ attrRankOn G A p T w < attrRankOn G A p T v := by
  have hrank := attrRankOn_spec G A p T hvAttr
  set r := attrRankOn G A p T v
  have hr_pos : 0 < r := by
    by_contra hz
    have h0 : r = 0 := Nat.eq_zero_of_not_pos hz
    have hvTA := (attrRankOn_eq_zero_iff G A p T hvAttr).mp h0
    exact hvnotT (Finset.mem_inter.mp hvTA).1
  obtain ⟨r', hr_eq⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr_pos)
  have hmem_succ : v ∈ attrStepOn G A p (attrIterOn G A p T r') := by
    rw [hr_eq] at hrank
    exact hrank.1
  have hnot_prev : v ∉ attrIterOn G A p T r' :=
    hrank.2 r' (by omega)
  have hfilt := (Finset.mem_union.mp hmem_succ).resolve_left hnot_prev
  have hdisj := (Finset.mem_filter.mp hfilt).2
  have hw_prev : w ∈ attrIterOn G A p T r' := by
    rcases Player.eq_or_eq_opp (G.owner v) p with ho | ho
    · have hw_eq : w = attrStrategyOn G A p T v := hconf ho
      have hex : ∃ u ∈ G.moves v ∩ A, u ∈ attrIterOn G A p T r' := by
        rcases hdisj with ⟨_, h⟩ | ⟨hopp, _⟩
        · exact h
        · exact absurd (ho.symm.trans hopp) (Player.ne_opp p)
      obtain ⟨u, hu, huprev⟩ := hex
      have hne : (G.moves v ∩ (A ∩ attrIterOn G A p T r')).Nonempty :=
        ⟨u, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).1,
          Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2, huprev⟩⟩⟩
      have hpick := G.pickMoveIn_mem_inter hne
      rw [hw_eq]
      unfold attrStrategyOn
      have hcond : v ∈ attractorOn G A p T ∧ v ∉ T := ⟨hvAttr, hvnotT⟩
      simp only [hcond]
      have hsub : r - 1 = r' := by omega
      change G.pickMoveIn (A ∩ attrIterOn G A p T (r - 1)) v ∈ attrIterOn G A p T r'
      rw [hsub]
      exact (Finset.mem_inter.mp (Finset.mem_inter.mp hpick).2).2
    · rcases hdisj with ⟨hp, _⟩ | ⟨_, hall⟩
      · exact absurd (ho.symm.trans hp) (Player.opp_ne p)
      · exact hall w hw
  have hr'_le : r' ≤ A.card := by
    have := attrRankAux_le G A p T v A.card
    change r ≤ A.card at this
    omega
  have hwAttr : w ∈ attractorOn G A p T := attrIterOn_mono G A p T hr'_le hw_prev
  refine ⟨hwAttr, ?_⟩
  by_contra hge
  have hlt : r' < attrRankOn G A p T w := by omega
  exact (attrRankOn_spec G A p T hwAttr).2 r' hlt hw_prev

/-- **Attractor Reaching Theorem:** From any vertex `v₀ ∈ attractorOn G A p T`, every play in `A`
conforming to `attrStrategyOn G A p T` reaches `T ∩ A` within at most `attrRankOn G A p T v₀`
steps while remaining inside `attractorOn G A p T` up to that hit. -/
theorem attrStrategyOn_reaches (G : GameArena V) {A : Finset V} (p : Player) (T : Finset V)
    {v₀ : V} (hv₀ : v₀ ∈ attractorOn G A p T) {π : Play V} (hπ : IsPlayIn G A v₀ π)
    (hc : (attrStrategyOn G A p T).Conforms G p π) :
    ∃ n ≤ attrRankOn G A p T v₀, π n ∈ T ∩ A ∧ ∀ j ≤ n, π j ∈ attractorOn G A p T := by
  suffices h : ∀ k : ℕ, ∀ (v₀ : V), v₀ ∈ attractorOn G A p T → attrRankOn G A p T v₀ ≤ k →
      ∀ (π : Play V), IsPlayIn G A v₀ π → (attrStrategyOn G A p T).Conforms G p π →
      ∃ n ≤ attrRankOn G A p T v₀, π n ∈ T ∩ A ∧ ∀ j ≤ n, π j ∈ attractorOn G A p T by
    exact h (attrRankOn G A p T v₀) v₀ hv₀ (Nat.le_refl _) π hπ hc
  intro k
  induction k with
  | zero =>
      intro v₀ hv₀ hr π hπ _
      have hr0 : attrRankOn G A p T v₀ = 0 := Nat.eq_zero_of_le_zero hr
      refine ⟨0, Nat.zero_le _, ?_, fun j hj => ?_⟩
      · rw [hπ.1.1]
        exact (attrRankOn_eq_zero_iff G A p T hv₀).mp hr0
      · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
        rw [hj0, hπ.1.1]
        exact hv₀
  | succ k ih =>
      intro v₀ hv₀ hr π hπ hc
      by_cases hvT : v₀ ∈ T
      · refine ⟨0, Nat.zero_le _, ?_, fun j hj => ?_⟩
        · rw [hπ.1.1]
          exact Finset.mem_inter.mpr ⟨hvT, attractorOn_subset G A p T hv₀⟩
        · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
          rw [hj0, hπ.1.1]
          exact hv₀
      · have hstep : π 1 ∈ attractorOn G A p T ∧
            attrRankOn G A p T (π 1) < attrRankOn G A p T v₀ :=
          attrStrategyOn_step_rank G p T hv₀ hvT
            (by rw [← hπ.1.1]; exact Finset.mem_inter.mpr ⟨hπ.1.2 0, hπ.2 1⟩)
            (fun ho => by
              have := hc 0 (by rwa [hπ.1.1])
              simpa [hπ.1.1] using this)
        have hπ1 : IsPlayIn G A (π 1) (fun n => π (1 + n)) := hπ.shift 1
        have hc1 : (attrStrategyOn G A p T).Conforms G p (fun n => π (1 + n)) := hc.shift 1
        obtain ⟨n, hn_le, hn_hit, hn_stay⟩ :=
          ih (π 1) hstep.1 (by omega) (fun n => π (1 + n)) hπ1 hc1
        refine ⟨n + 1, by omega, ?_, fun j hj => ?_⟩
        · simpa [Nat.add_comm] using hn_hit
        · cases j with
          | zero => rw [hπ.1.1]; exact hv₀
          | succ j =>
              simpa [Nat.add_comm] using hn_stay j (Nat.le_of_succ_le_succ hj)

/-! ## Section 5: Positional Determinacy of Reachability and Safety Games -/

/-- Reachability winning condition: the play visits `T` at least once. -/
def ReachWin (T : Finset V) (π : Play V) : Prop :=
  ∃ n : ℕ, π n ∈ T

/-- Safety winning condition: the play remains inside `S` at every step. -/
def SafetyWin (S : Finset V) (π : Play V) : Prop :=
  ∀ n : ℕ, π n ∈ S

/-- Safety on `Finset.univ \ T` is the exact negation of reachability of `T`. -/
theorem safetyWin_compl_iff_not_reachWin (T : Finset V) (π : Play V) :
    SafetyWin (Finset.univ \ T) π ↔ ¬ ReachWin T π := by
  simp [SafetyWin, ReachWin]

/-- **Positional Determinacy of Reachability and Safety Games:**
In any finite game arena `G` with reachability target `T`, the vertex set partitions into
`W₀ = attractor G .p0 T` and `W₁ = Finset.univ \ W₀` with computable positional winning
strategies `σ₀` (reaching `T`) and `σ₁` (staying forever outside `T`). -/
theorem reachability_safety_positional_determinacy (G : GameArena V) (T : Finset V) :
    let W₀ := attractor G .p0 T
    let W₁ := Finset.univ \ W₀
    let σ₀ := attrStrategyOn G Finset.univ .p0 T
    let σ₁ := trapStrategyOn G Finset.univ W₁
    W₀ ∪ W₁ = Finset.univ ∧
    Disjoint W₀ W₁ ∧
    (∀ v₀ ∈ W₀, σ₀.WinsFrom G .p0 (ReachWin T) v₀) ∧
    (∀ v₀ ∈ W₁, σ₁.WinsFrom G .p1 (SafetyWin (Finset.univ \ T)) v₀) := by
  intro W₀ W₁ σ₀ σ₁
  have htrap : IsTrapOn G Finset.univ .p0 W₁ := sdiff_attractorOn_isTrapOn G .p0 T
  refine ⟨?_, Finset.disjoint_sdiff, ?_, ?_⟩
  · ext v
    simp [W₁]
  · intro v₀ hv₀
    refine ⟨(PosStrategy.isLegalOn_univ_iff G .p0 σ₀).mp
      (attrStrategyOn_isLegalOn G (isSubarena_univ G) .p0 T), ?_⟩
    intro π hπ hc
    obtain ⟨n, _, hhit, _⟩ :=
      attrStrategyOn_reaches G .p0 T hv₀ ((isPlayIn_univ_iff G v₀ π).mpr hπ) hc
    exact ⟨n, (Finset.mem_inter.mp hhit).1⟩
  · intro v₀ hv₀
    refine ⟨(PosStrategy.isLegalOn_univ_iff G .p1 σ₁).mp
      (trapStrategyOn_isLegalOn G (isSubarena_univ G) htrap), ?_⟩
    intro π hπ hc n
    have hstay := trapStrategyOn_stays G (isSubarena_univ G) htrap hv₀
      ((isPlayIn_univ_iff G v₀ π).mpr hπ) hc n
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hT => ?_⟩
    have hmemW₀ : π n ∈ W₀ :=
      target_inter_subset_attractorOn G Finset.univ .p0 T
        (Finset.mem_inter.mpr ⟨hT, Finset.mem_univ _⟩)
    exact (Finset.mem_sdiff.mp hstay).2 hmemW₀

/-! ## Section 6: Positional Determinacy of Büchi and co-Büchi Games -/

end ArenaDeterminacy

section BuchiBasics

variable {V : Type*}

/-- Büchi winning condition: `F` is visited infinitely often. -/
def BuchiWin (F : Finset V) (π : Play V) : Prop :=
  ∀ N : ℕ, ∃ n ≥ N, π n ∈ F

/-- co-Büchi winning condition: `F` is visited only finitely often. -/
def CoBuchiWin (F : Finset V) (π : Play V) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, π n ∉ F

/-- `CoBuchiWin F` is the exact negation of `BuchiWin F`. -/
theorem coBuchiWin_iff_not_buchiWin (F : Finset V) (π : Play V) :
    CoBuchiWin F π ↔ ¬ BuchiWin F π := by
  simp [CoBuchiWin, BuchiWin]

end BuchiBasics

section BuchiInfSet

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Büchi winning is equivalent to `(infSet π ∩ F).Nonempty`. -/
theorem buchiWin_iff_infSet_inter_nonempty (F : Finset V) (π : Play V) :
    BuchiWin F π ↔ (infSet π ∩ F).Nonempty := by
  constructor
  · intro h
    obtain ⟨N, htail⟩ := exists_tail_in_infSet π
    obtain ⟨n, hn, hF⟩ := h N
    exact ⟨π n, Finset.mem_inter.mpr ⟨htail n hn, hF⟩⟩
  · rintro ⟨v, hv⟩ N
    obtain ⟨hvinf, hvF⟩ := Finset.mem_inter.mp hv
    obtain ⟨n, hn, rfl⟩ := (mem_infSet_iff π v).mp hvinf N
    exact ⟨n, hn, hvF⟩

/-- Both `BuchiWin` and `CoBuchiWin` are prefix-independent. -/
theorem buchiWin_shift (F : Finset V) (π : Play V) (k : ℕ) :
    BuchiWin F (fun n => π (k + n)) ↔ BuchiWin F π := by
  rw [buchiWin_iff_infSet_inter_nonempty, buchiWin_iff_infSet_inter_nonempty, infSet_shift]

/-- `CoBuchiWin` is prefix-independent. -/
theorem coBuchiWin_shift (F : Finset V) (π : Play V) (k : ℕ) :
    CoBuchiWin F (fun n => π (k + n)) ↔ CoBuchiWin F π := by
  rw [coBuchiWin_iff_not_buchiWin, coBuchiWin_iff_not_buchiWin, buchiWin_shift]

end BuchiInfSet

section BuchiSolver

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Output bundle of the recursive Büchi / co-Büchi positional game solver. -/
structure BuchiSolution (V : Type*) where
  -- Winning region for Player 0 (Büchi).
  W0 : Finset V
  -- Winning region for Player 1 (co-Büchi).
  W1 : Finset V
  -- Positional winning strategy for Player 0 on `W0`.
  σ0 : PosStrategy V
  -- Positional winning strategy for Player 1 on `W1`.
  σ1 : PosStrategy V

/-- Fuel-indexed structurally recursive nested-attractor solver for Büchi / co-Büchi games on
sub-arena `A` (kernel-reducible for `decide`/`rfl` witnesses). -/
def solveBuchiFuel (G : GameArena V) : ℕ → Finset V → Finset V → BuchiSolution V
  | 0, _, _ => ⟨∅, ∅, id, id⟩
  | fuel + 1, A, F =>
      let R := attractorOn G A .p0 (F ∩ A)
      let B := A \ R
      if B.Nonempty then
        let C := attractorOn G A .p1 B
        let sub := solveBuchiFuel G fuel (A \ C) F
        { W0 := sub.W0
          W1 := sub.W1 ∪ C
          σ0 := fun v => if v ∈ A \ C then sub.σ0 v else G.pickMoveIn A v
          σ1 := fun v =>
            if v ∈ B then trapStrategyOn G A B v
            else if v ∈ C then attrStrategyOn G A .p1 B v
            else sub.σ1 v }
      else
        { W0 := A
          W1 := ∅
          σ0 := attrStrategyOn G A .p0 (F ∩ A)
          σ1 := fun v => G.pickMoveIn A v }

/-- Computable recursive nested-attractor solver for Büchi / co-Büchi games on sub-arena `A`. -/
def solveBuchiOn (G : GameArena V) (A : Finset V) (F : Finset V) : BuchiSolution V :=
  solveBuchiFuel G A.card A F

/-- Global Büchi / co-Büchi solver on `Finset.univ`. -/
def solveBuchiGame (G : GameArena V) (F : Finset V) : BuchiSolution V :=
  solveBuchiOn G Finset.univ F

/-- Correctness invariant of `solveBuchiFuel` on any sub-arena `A` with `A.card ≤ k`. -/
theorem solveBuchiFuel_spec (G : GameArena V) (F : Finset V) :
    ∀ (k : ℕ) (A : Finset V), A.card ≤ k → IsSubarena G A →
      let sol := solveBuchiFuel G k A F
      sol.W0 ∪ sol.W1 = A ∧
      Disjoint sol.W0 sol.W1 ∧
      sol.σ0.WinsOnRegion G A .p0 (BuchiWin F) sol.W0 ∧
      sol.σ1.WinsOnRegion G A .p1 (CoBuchiWin F) sol.W1 := by
  intro k
  induction k with
  | zero =>
      intro A hcard _
      have hA_empty : A = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hA_empty
      refine ⟨by simp [solveBuchiFuel], by simp [solveBuchiFuel],
        ⟨fun v hv => absurd hv (Finset.notMem_empty v),
         fun v hv => absurd hv (Finset.notMem_empty v)⟩,
        ⟨fun v hv => absurd hv (Finset.notMem_empty v),
         fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
  | succ k ih =>
      intro A hcard hA
      dsimp only [solveBuchiFuel]
      set R := attractorOn G A .p0 (F ∩ A)
      set B := A \ R
      by_cases hB : B.Nonempty
      · simp only [hB, ↓reduceIte]
        set C := attractorOn G A .p1 B
        set A' := A \ C
        have hBC : B ⊆ C := target_subset_attractorOn G .p1 Finset.sdiff_subset
        have hC_sub : C ⊆ A := attractorOn_subset G A .p1 B
        have htrapB : IsTrapOn G A .p0 B := sdiff_attractorOn_isTrapOn G .p0 (F ∩ A)
        have htrapA' : IsTrapOn G A .p1 A' := sdiff_attractorOn_isTrapOn G .p1 B
        have hA'_sub : IsSubarena G A' := htrapA'.isSubarena hA
        have hcard' : A'.card ≤ k := by
          obtain ⟨b, hb⟩ := hB
          have hbA : b ∈ A := (Finset.mem_sdiff.mp hb).1
          have hbC : b ∈ C := hBC hb
          have hlt : A'.card < A.card := Finset.card_lt_card
            (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, fun heq => by
              have : b ∈ A' := heq.symm ▸ hbA
              exact (Finset.mem_sdiff.mp this).2 hbC⟩)
          omega
        obtain ⟨hpart, hdisj, hwin0, hwin1⟩ := ih A' hcard' hA'_sub
        set sub := solveBuchiFuel G k A' F
        have hW0_sub : sub.W0 ⊆ A' := by rw [← hpart]; exact Finset.subset_union_left
        have hW1_sub : sub.W1 ⊆ A' := by rw [← hpart]; exact Finset.subset_union_right
        refine ⟨?_, ?_, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
        · ext v
          simp only [Finset.mem_union]
          constructor
          · rintro (hv | hv | hv)
            · exact (Finset.mem_sdiff.mp (hW0_sub hv)).1
            · exact (Finset.mem_sdiff.mp (hW1_sub hv)).1
            · exact hC_sub hv
          · intro hv
            by_cases hvC : v ∈ C
            · exact Or.inr (Or.inr hvC)
            · have hvA' : v ∈ A' := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
              rw [← hpart] at hvA'
              rcases Finset.mem_union.mp hvA' with h0 | h1
              · exact Or.inl h0
              · exact Or.inr (Or.inl h1)
        · refine Finset.disjoint_union_right.mpr ⟨hdisj, ?_⟩
          exact Finset.disjoint_left.mpr (fun v hv0 hvC => (Finset.mem_sdiff.mp (hW0_sub hv0)).2 hvC)
        · intro v hv ho
          dsimp only
          split_ifs with hvA'
          · obtain ⟨hm, hmA'⟩ := hwin0.1 v hvA' ho
            exact ⟨hm, (Finset.mem_sdiff.mp hmA').1⟩
          · exact G.pickMoveIn_subarena hA hv
        · intro v₀ hv₀ π hπ hc
          have hstay : ∀ n : ℕ, π n ∈ A' := by
            intro n
            induction n with
            | zero => rw [hπ.1.1]; exact hW0_sub hv₀
            | succ n ihn =>
                rcases Player.eq_or_eq_opp (G.owner (π n)) .p0 with ho | ho
                · rw [hc n ho]
                  dsimp only
                  simp only [ihn, ↓reduceIte]
                  exact (hwin0.1 (π n) ihn ho).2
                · exact htrapA'.2.1 (π n) ihn ho (π (n + 1))
                    (Finset.mem_inter.mpr ⟨hπ.1.2 n, hπ.2 (n + 1)⟩)
          have hc_sub : sub.σ0.Conforms G .p0 π := by
            intro n ho
            have := hc n ho
            dsimp only at this
            simp only [hstay n, ↓reduceIte] at this
            exact this
          exact hwin0.2 v₀ hv₀ π ⟨hπ.1, hstay⟩ hc_sub
        · intro v hv ho
          dsimp only
          split_ifs with hvB hvC
          · exact trapStrategyOn_isLegalOn G hA htrapB v hv ho
          · exact attrStrategyOn_isLegalOn G hA .p1 B v hv ho
          · have hvA' : v ∈ A' := Finset.mem_sdiff.mpr ⟨hv, hvC⟩
            obtain ⟨hm, hmA'⟩ := hwin1.1 v hvA' ho
            exact ⟨hm, (Finset.mem_sdiff.mp hmA').1⟩
        · intro v₀ hv₀ π hπ hc
          by_cases hev : ∃ m : ℕ, π m ∈ C
          · obtain ⟨m, hm⟩ := hev
            have hstayB : ∀ t : ℕ, π t ∈ B → ∀ j : ℕ, π (t + j) ∈ B := by
              intro t ht j
              induction j with
              | zero => simpa using ht
              | succ j ihj =>
                  rw [← Nat.add_assoc]
                  rcases Player.eq_or_eq_opp (G.owner (π (t + j))) .p0 with ho | ho
                  · exact htrapB.2.1 (π (t + j)) ihj ho (π (t + j + 1))
                      (Finset.mem_inter.mpr ⟨hπ.1.2 (t + j), hπ.2 (t + j + 1)⟩)
                  · rw [hc (t + j) ho]
                    dsimp only
                    simp only [ihj, ↓reduceIte]
                    unfold trapStrategyOn
                    simp only [ihj, ↓reduceIte]
                    exact (G.pickMoveIn_subarena (htrapB.isSubarena hA) ihj).2
            have hreach : ∃ t ≥ m, π t ∈ B := by
              suffices hs : ∀ d : ℕ, ∀ t : ℕ, π t ∈ C → attrRankOn G A .p1 B (π t) ≤ d →
                  ∃ u ≥ t, π u ∈ B by
                exact hs (attrRankOn G A .p1 B (π m)) m hm (Nat.le_refl _)
              intro d
              induction d with
              | zero =>
                  intro t ht hr
                  have hr0 : attrRankOn G A .p1 B (π t) = 0 := Nat.eq_zero_of_le_zero hr
                  have hBA := (attrRankOn_eq_zero_iff G A .p1 B ht).mp hr0
                  exact ⟨t, Nat.le_refl t, (Finset.mem_inter.mp hBA).1⟩
              | succ d ihd =>
                  intro t ht hr
                  by_cases htB : π t ∈ B
                  · exact ⟨t, Nat.le_refl t, htB⟩
                  · have hstep := attrStrategyOn_step_rank G .p1 B ht htB
                      (Finset.mem_inter.mpr ⟨hπ.1.2 t, hπ.2 (t + 1)⟩)
                      (fun ho => by
                        have := hc t ho
                        dsimp only at this
                        simp only [htB, ht, ↓reduceIte] at this
                        exact this)
                    obtain ⟨u, hu, huB⟩ := ihd (t + 1) hstep.1 (by omega)
                    exact ⟨u, by omega, huB⟩
            obtain ⟨t, _, htB⟩ := hreach
            refine ⟨t, fun n hn hF => ?_⟩
            have hnB : π n ∈ B := by
              have := hstayB t htB (n - t)
              rwa [Nat.add_sub_cancel' hn] at this
            have hnR : π n ∈ R :=
              target_inter_subset_attractorOn G A .p0 (F ∩ A)
                (Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hF, hπ.2 n⟩, hπ.2 n⟩)
            exact (Finset.mem_sdiff.mp hnB).2 hnR
          · push Not at hev
            have hstayA' : ∀ n : ℕ, π n ∈ A' := fun n => Finset.mem_sdiff.mpr ⟨hπ.2 n, hev n⟩
            have hv₀W1 : v₀ ∈ sub.W1 := by
              rcases Finset.mem_union.mp hv₀ with h1 | hC
              · exact h1
              · exact absurd (by rwa [← hπ.1.1] at hC) (hev 0)
            have hc_sub : sub.σ1.Conforms G .p1 π := by
              intro n ho
              have hnC : π n ∉ C := hev n
              have hnB : π n ∉ B := fun hb => hnC (hBC hb)
              have := hc n ho
              dsimp only at this
              simp only [hnB, hnC, ↓reduceIte] at this
              exact this
            exact hwin1.2 v₀ hv₀W1 π ⟨hπ.1, hstayA'⟩ hc_sub
      · simp only [hB, ↓reduceIte]
        have hRA : R = A := by
          apply Finset.Subset.antisymm (attractorOn_subset G A .p0 (F ∩ A))
          intro v hv
          by_contra hvR
          exact hB ⟨v, Finset.mem_sdiff.mpr ⟨hv, hvR⟩⟩
        refine ⟨by simp, by simp, ⟨attrStrategyOn_isLegalOn G hA .p0 (F ∩ A), ?_⟩,
          ⟨fun v hv _ => G.pickMoveIn_subarena hA hv,
           fun v hv => absurd hv (Finset.notMem_empty v)⟩⟩
        intro v₀ hv₀ π hπ hc N
        have hπN : IsPlayIn G A (π N) (fun n => π (N + n)) := hπ.shift N
        have hcN : (attrStrategyOn G A .p0 (F ∩ A)).Conforms G .p0 (fun n => π (N + n)) := hc.shift N
        have hmemR : π N ∈ R := by rw [hRA]; exact hπ.2 N
        obtain ⟨n, _, hhit, _⟩ := attrStrategyOn_reaches G .p0 (F ∩ A) hmemR hπN hcN
        exact ⟨N + n, Nat.le_add_right N n, (Finset.mem_inter.mp (Finset.mem_inter.mp hhit).1).1⟩

/-- Correctness invariant of `solveBuchiOn` on any sub-arena `A`. -/
theorem solveBuchiOn_spec (G : GameArena V) (F : Finset V) (A : Finset V) (hA : IsSubarena G A) :
    let sol := solveBuchiOn G A F
    sol.W0 ∪ sol.W1 = A ∧
    Disjoint sol.W0 sol.W1 ∧
    sol.σ0.WinsOnRegion G A .p0 (BuchiWin F) sol.W0 ∧
    sol.σ1.WinsOnRegion G A .p1 (CoBuchiWin F) sol.W1 :=
  solveBuchiFuel_spec G F A.card A (Nat.le_refl _) hA

/-- **Positional Determinacy of Büchi and co-Büchi Games:**
In any finite game arena `G` with Büchi target `F`, `solveBuchiGame G F` partitions `Finset.univ`
into `W₀ ⊔ W₁` with computable positional winning strategies for Player 0 (visiting `F` infinitely
often) and Player 1 (visiting `F` only finitely often). -/
theorem buchi_cobuchi_positional_determinacy (G : GameArena V) (F : Finset V) :
    let sol := solveBuchiGame G F
    sol.W0 ∪ sol.W1 = Finset.univ ∧
    Disjoint sol.W0 sol.W1 ∧
    (∀ v₀ ∈ sol.W0, sol.σ0.WinsFrom G .p0 (BuchiWin F) v₀) ∧
    (∀ v₀ ∈ sol.W1, sol.σ1.WinsFrom G .p1 (CoBuchiWin F) v₀) := by
  intro sol
  obtain ⟨hpart, hdisj, hwin0, hwin1⟩ :=
    solveBuchiOn_spec G F Finset.univ (isSubarena_univ G)
  refine ⟨hpart, hdisj, ?_, ?_⟩
  · intro v₀ hv₀
    exact ⟨(PosStrategy.isLegalOn_univ_iff G .p0 sol.σ0).mp hwin0.1,
      fun π hπ hc => hwin0.2 v₀ hv₀ π ((isPlayIn_univ_iff G v₀ π).mpr hπ) hc⟩
  · intro v₀ hv₀
    exact ⟨(PosStrategy.isLegalOn_univ_iff G .p1 sol.σ1).mp hwin1.1,
      fun π hπ hc => hwin1.2 v₀ hv₀ π ((isPlayIn_univ_iff G v₀ π).mpr hπ) hc⟩

end BuchiSolver

end PNP.BL69InfiniteGameArenaCore
