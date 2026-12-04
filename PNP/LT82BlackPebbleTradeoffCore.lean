/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SuperconcentratorGraphCore

/-!
# Black-Pebble Game, Interval Accounting, and Canonical DAG Families (Lengauer–Tarjan 1982)

This module formalizes the foundational black-pebble game framework and canonical graph families of
Thomas Lengauer and Robert E. Tarjan (*Asymptotically tight bounds on time-space trade-offs in a
pebble game*, *J. ACM* 29(4):1087–1130, 1982, `doi:10.1145/322344.322354`):

1. **Concrete Bounded-Indegree DAGs (`LTDAG n`) and Black-Pebble Strategies (`Section 1`):**
   - `LTDAG n`: topologically ordered DAGs on `Fin n` with explicit indegree bound `indegreeBound`
     and duplicate-free predecessor lists, together with canonical embeddings `LTDAG.toIdxDAG` and
     `IODAG.toLTDAG` bridging directly to `PNP.SuperconcentratorGraphCore`.
   - `PebCfg n := Finset (Fin n)`, single-pebble moves `PebMoveKind n` (`place` and `remove`),
     valid pebbling strategies `PebStrategy G targets`, exact space `pebSpace` (`max_t |C_t|`),
     and exact time `pebTime` (total number of placements).
   - Compositional move-list execution (`execMoves`, `ValidMoves`, `maxCard`, `countPlaces`,
     `visited`) with an exact framing theorem (`ValidMoves.union_frame`) and conversion
     `validMoves_toPebStrategy` for building constructive pebbling upper bounds cleanly.
2. **Time–Space Interval Accounting and Universal Path-Flow Lemma (`Section 2`):**
   - `PebInterval`, `intervalPlacements`, and exact additivity across pairwise disjoint time
     intervals (`sum_intervalPlacements_le`), plus fixed-budget interval partitioning
     (`partition_by_placement_budget`).
   - Directed vertex paths `VertexPath G` and the **Universal Path-Flow / Unpebbled-Input Lemma**
     (`interval_must_touch_all_inputs_or_flow`): during any interval `[t₁, t₂]` in which `k` target
     vertices are pebbled, if at most `s` pebbles lie on the graph at `t₁`, then among any `k`
     pairwise vertex-disjoint directed paths to those targets at least `k - s` paths are pebble-free
     at `t₁`, forcing at least `k - s` distinct input endpoints to be newly placed during
     `[t₁, t₂)`.
3. **Canonical DAG Families (`Section 3`):**
   - **Chain DAG (`chainDAG N`):** `N`-vertex directed path of indegree `≤ 1`.
   - **Bit-Reversal Function & Graph (`bitRev m`, `bitRevGraph m`):** `2 · 2^m`-vertex DAG with
     indegree `≤ 2`, input path `0 → 1 → ⋯ → 2^m - 1`, output path `2^m → ⋯ → 2·2^m - 1`, and
     bit-reversal cross-edges `(bitRev m j, 2^m + j)`, together with the dyadic split identity
     `bitRev_split` and involution `bitRev_involutive`.
   - **Stacked Superconcentrators (`stackedSuperconc H r`):** `r` sequential layers of any
     `IODAG m` (`H`), with `indegreeBound = 2`, size `r * H.size`, layer-wise `SubDAG` embeddings
     `layerSubDAG H r ℓ`, and instantiations `valiantStackedSuperconc r m` (linear size
     `≤ 512 * r * m` via `PNP.SuperconcentratorGraphCore.valiantSC`) and
     `completeBipStackedSuperconc r m` (via `completeBipIODAG`).

## References

- Thomas Lengauer and Robert Endre Tarjan (1982), *Asymptotically tight bounds on time-space
  trade-offs in a pebble game*, Journal of the ACM 29(4), 1087–1130
  (`doi:10.1145/322344.322354`).
- Leslie G. Valiant (1976), *Graph-theoretic properties in computational complexity*, J. Comput.
  Syst. Sci. 13(3), 278–285.
- Nicholas Pippenger (1977), *Superconcentrators*, SIAM J. Comput. 6(2), 298–304.
-/

namespace PNP

namespace LT82BlackPebbleTradeoffCore

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.SuperconcentratorGraphCore

/-! ## Section 1: Concrete Bounded-Indegree DAGs and Black-Pebble Strategies -/

/-- A concrete topologically ordered DAG on `Fin n` with bounded indegree `indegreeBound` and
duplicate-free predecessor lists. -/
structure LTDAG (n : Nat) where
  -- Predecessor list of each vertex.
  preds : Fin n → List (Fin n)
  -- Acyclicity via strict topological ordering on `Fin n`.
  acyclic : ∀ v : Fin n, ∀ u ∈ preds v, u.val < v.val
  -- Uniform upper bound on vertex indegree.
  indegreeBound : Nat
  -- Every vertex has at most `indegreeBound` predecessors.
  indegree_le : ∀ v : Fin n, (preds v).length ≤ indegreeBound
  -- Predecessor lists contain no duplicates.
  preds_nodup : ∀ v : Fin n, (preds v).Nodup

/-- View an `LTDAG n` as an `IdxDAG` (bridging to `PNP.SuperconcentratorGraphCore`). -/
def LTDAG.toIdxDAG {n : Nat} (G : LTDAG n) : IdxDAG where
  size := n
  preds := fun v =>
    if h : v < n then (G.preds ⟨v, h⟩).map Fin.val else []
  pred_lt := by
    intro v hv u hu
    simp only [hv, ↓reduceDIte, List.mem_map] at hu
    obtain ⟨u', hu', rfl⟩ := hu
    exact G.acyclic ⟨v, hv⟩ u' hu'

/-- Membership in `(G.toIdxDAG).preds v.val` corresponds exactly to `G.preds v`. -/
theorem LTDAG.mem_toIdxDAG_preds {n : Nat} (G : LTDAG n) (v : Fin n) (u : Nat) :
    u ∈ G.toIdxDAG.preds v.val ↔ ∃ u' : Fin n, u' ∈ G.preds v ∧ u'.val = u := by
  simp only [LTDAG.toIdxDAG, v.isLt, ↓reduceDIte, List.mem_map]

/-- Convert an `IODAG m` (from `PNP.SuperconcentratorGraphCore`) into an `LTDAG H.size` with
indegree bound `2`. -/
def iodagToLTDAG {m : Nat} (H : IODAG m) : LTDAG H.size where
  preds := fun v =>
    (H.preds v.val).pmap (fun u hu => ⟨u, lt_trans hu v.isLt⟩)
      (fun u hu => H.pred_lt v.val v.isLt u hu)
  acyclic := by
    intro v u hu
    simp only [List.mem_pmap] at hu
    obtain ⟨a, ha, rfl⟩ := hu
    exact H.pred_lt v.val v.isLt a ha
  indegreeBound := 2
  indegree_le := by
    intro v
    rw [List.length_pmap]
    exact H.fanin_le v.val
  preds_nodup := by
    intro v
    exact (H.preds_nodup v.val).pmap (fun _ _ _ _ h => Fin.mk.inj h)

/-- A black-pebble configuration on `Fin n` is the finite set of currently pebbled vertices. -/
abbrev PebCfg (n : Nat) := Finset (Fin n)

/-- A single-pebble move on `Fin n`: either placing a pebble on `v` or removing one from `v`. -/
inductive PebMoveKind (n : Nat) where
  -- Place a black pebble on vertex `v`.
  | place (v : Fin n)
  -- Remove a black pebble from vertex `v`.
  | remove (v : Fin n)
  deriving DecidableEq

/-- Indicator returning `true` iff a move is a placement. -/
def PebMoveKind.isPlace {n : Nat} : PebMoveKind n → Bool
  | .place _ => true
  | .remove _ => false

/-- Deterministic configuration update produced by executing a single move. -/
def applyMove {n : Nat} (C : PebCfg n) : PebMoveKind n → PebCfg n
  | .place v => insert v C
  | .remove v => C.erase v

/-- Precondition for a move to be valid in `G` from configuration `C`: placing on `v` requires all
predecessors of `v` to carry pebbles in `C`; removing is always permitted. -/
def validMove {n : Nat} (G : LTDAG n) (C : PebCfg n) : PebMoveKind n → Prop
  | .place v => ∀ u ∈ G.preds v, u ∈ C
  | .remove _ => True

/-- Combined move validity and state transition relation for a single black-pebble step. -/
def PebMoveValid {n : Nat} (G : LTDAG n) (C : PebCfg n) (mv : PebMoveKind n)
    (C' : PebCfg n) : Prop :=
  validMove G C mv ∧ C' = applyMove C mv

/-- A complete black-pebble strategy on `G : LTDAG n` pebbling every vertex in `targets`, starting
from the empty configuration. -/
structure PebStrategy {n : Nat} (G : LTDAG n) (targets : Finset (Fin n)) where
  -- Total number of elementary steps (`cfg` is indexed by `0, …, len`).
  len : Nat
  -- Move performed at each step `t : Fin len`.
  moves : Fin len → PebMoveKind n
  -- Pebble configuration at each time step `t`.
  cfg : Nat → PebCfg n
  -- Initial configuration has no pebbles.
  init_empty : cfg 0 = ∅
  -- Every step `t < len` obeys the black-pebble rules.
  step_valid : ∀ t (ht : t < len), PebMoveValid G (cfg t) (moves ⟨t, ht⟩) (cfg (t + 1))
  -- Every target vertex carries a pebble at some time `t ≤ len`.
  targets_pebbled : ∀ w ∈ targets, ∃ t ≤ len, w ∈ cfg t

/-- Exact space `pebSpace S` of a black-pebble strategy: the maximum number of pebbles
simultaneously on the graph across all time steps `0 ≤ t ≤ S.len`. -/
def pebSpace {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) : Nat :=
  ((Finset.range (S.len + 1)).image (fun t => (S.cfg t).card)).max' (by
    refine ⟨(S.cfg 0).card, Finset.mem_image.mpr ⟨0, ?_, rfl⟩⟩
    exact Finset.mem_range.mpr (Nat.zero_lt_succ _))

/-- Every configuration `S.cfg t` (`t ≤ S.len`) has cardinality at most `pebSpace S`. -/
theorem card_cfg_le_pebSpace {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {t : Nat} (ht : t ≤ S.len) :
    (S.cfg t).card ≤ pebSpace S := by
  unfold pebSpace
  apply Finset.le_max'
  exact Finset.mem_image.mpr ⟨t, Finset.mem_range.mpr (by omega), rfl⟩

/-- Upper bound criterion for `pebSpace S`. -/
theorem pebSpace_le_iff {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (s : Nat) :
    pebSpace S ≤ s ↔ ∀ t ≤ S.len, (S.cfg t).card ≤ s := by
  constructor
  · intro hs t ht
    exact le_trans (card_cfg_le_pebSpace S ht) hs
  · intro h
    unfold pebSpace
    apply Finset.max'_le
    intro c hc
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hc
    exact h t (by have := Finset.mem_range.mp ht; omega)

/-- Exact time `pebTime S` of a black-pebble strategy: the total number of placement moves. -/
def pebTime {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) : Nat :=
  (Finset.univ.filter (fun t : Fin S.len => (S.moves t).isPlace = true)).card

/-- Boolean predicate indicating whether step `t` is an in-bounds placement move of `S`. -/
def isPlaceAt {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t : Nat) : Bool :=
  if h : t < S.len then (S.moves ⟨t, h⟩).isPlace else false

/-- Number of placement steps occurring within the half-open time interval `[t₁, t₂)`. -/
def intervalPlacements {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t₁ t₂ : Nat) : Nat :=
  ((Finset.Ico t₁ t₂).filter (fun t => isPlaceAt S t = true)).card

/-- On `[0, S.len)`, `intervalPlacements` equals `pebTime S`. -/
theorem intervalPlacements_full {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) :
    intervalPlacements S 0 S.len = pebTime S := by
  unfold intervalPlacements pebTime
  refine Finset.card_bij (fun t ht => ⟨t, (Finset.mem_Ico.mp (Finset.mem_filter.mp ht).1).2⟩)
    ?_ ?_ ?_
  · intro t ht
    obtain ⟨hIco, hpred⟩ := Finset.mem_filter.mp ht
    have hlt : t < S.len := (Finset.mem_Ico.mp hIco).2
    simp only [isPlaceAt, hlt, ↓reduceDIte] at hpred
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpred⟩
  · intro t₁ _ t₂ _ heq
    exact congrArg Fin.val heq
  · intro t ht
    have hpred := (Finset.mem_filter.mp ht).2
    refine ⟨t.val, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨Nat.zero_le _, t.isLt⟩, ?_⟩, ?_⟩
    · simp only [isPlaceAt, t.isLt, ↓reduceDIte]
      exact hpred
    · exact Fin.eta t _

/-- `intervalPlacements` is monotone under interval enlargement. -/
theorem intervalPlacements_mono {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {a₁ b₁ a₂ b₂ : Nat} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    intervalPlacements S a₁ b₁ ≤ intervalPlacements S a₂ b₂ := by
  unfold intervalPlacements
  apply Finset.card_le_card
  intro t ht
  obtain ⟨hIco, hpred⟩ := Finset.mem_filter.mp ht
  obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hIco
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, hpred⟩

/-- Any single step places at most one new vertex: if `v` is absent at `t` and present at `t + 1`,
then `S.moves ⟨t, ht⟩ = .place v` and every predecessor of `v` was pebbled at `t`. -/
theorem move_eq_place_of_newly_placed {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {t : Nat} (ht : t < S.len) {v : Fin n}
    (hnot : v ∉ S.cfg t) (hmem : v ∈ S.cfg (t + 1)) :
    S.moves ⟨t, ht⟩ = .place v ∧ ∀ u ∈ G.preds v, u ∈ S.cfg t := by
  obtain ⟨hval, heq⟩ := S.step_valid t ht
  rw [heq] at hmem
  cases hm : S.moves ⟨t, ht⟩ with
  | place w =>
      rw [hm] at hval hmem
      simp only [applyMove, Finset.mem_insert] at hmem
      rcases hmem with rfl | hwt
      · exact ⟨rfl, hval⟩
      · exact absurd hwt hnot
  | remove w =>
      rw [hm] at hmem
      simp only [applyMove, Finset.mem_erase] at hmem
      exact absurd hmem.2 hnot

/-- Project a `PebStrategy G targets` to a `SuperconcentratorGraphCore.PebSeq G.toIdxDAG`. -/
def PebStrategy.toPebSeq {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) : PebSeq G.toIdxDAG where
  len := S.len
  cfg := fun t => (S.cfg t).image Fin.val
  step_valid := by
    intro t ht
    obtain ⟨hval, heq⟩ := S.step_valid t ht
    cases hm : S.moves ⟨t, ht⟩ with
    | remove w =>
        left
        rw [heq, hm]
        intro x hx
        simp only [applyMove, Finset.mem_image, Finset.mem_erase] at hx ⊢
        obtain ⟨u, ⟨_, hu⟩, rfl⟩ := hx
        exact ⟨u, hu, rfl⟩
    | place w =>
        right
        rw [heq, hm]
        rw [hm] at hval
        refine ⟨w.val, w.isLt, ?_, ?_⟩
        · intro x hx
          simp only [applyMove, Finset.mem_image, Finset.mem_insert] at hx
          obtain ⟨u, hu, rfl⟩ := hx
          rcases hu with rfl | hu'
          · exact Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨u, hu', rfl⟩)
        · intro u hu
          rw [G.mem_toIdxDAG_preds] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          exact Finset.mem_image.mpr ⟨u', hval u' hu', rfl⟩

/-- The cardinality of `S.toPebSeq.cfg t` equals `(S.cfg t).card`. -/
theorem PebStrategy.toPebSeq_card {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t : Nat) :
    (S.toPebSeq.cfg t).card = (S.cfg t).card := by
  exact Finset.card_image_of_injective _ Fin.val_injective

/-- Membership in `S.toPebSeq.cfg t` for `v : Fin n` coincides with `v ∈ S.cfg t`. -/
theorem PebStrategy.mem_toPebSeq_iff {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t : Nat) (v : Fin n) :
    v.val ∈ S.toPebSeq.cfg t ↔ v ∈ S.cfg t := by
  simp only [PebStrategy.toPebSeq, Finset.mem_image]
  constructor
  · rintro ⟨u, hu, heq⟩
    have : u = v := Fin.ext heq
    rwa [← this]
  · intro hv
    exact ⟨v, hv, rfl⟩

/-! ### Compositional Move-List Execution and Framing Lemma -/

/-- Execute a list of moves starting from configuration `C`. -/
def execMoves {n : Nat} : PebCfg n → List (PebMoveKind n) → PebCfg n
  | C, [] => C
  | C, m :: ms => execMoves (applyMove C m) ms

/-- Validity predicate for a list of moves executed from configuration `C` on `G`. -/
def ValidMoves {n : Nat} (G : LTDAG n) : PebCfg n → List (PebMoveKind n) → Prop
  | _, [] => True
  | C, m :: ms => validMove G C m ∧ ValidMoves G (applyMove C m) ms

/-- Peak pebble count attained during execution of `ms` starting from `C` (inclusive of `C`). -/
def maxCard {n : Nat} : PebCfg n → List (PebMoveKind n) → Nat
  | C, [] => C.card
  | C, m :: ms => max C.card (maxCard (applyMove C m) ms)

/-- Total number of placement moves in a move list `ms`. -/
def countPlaces {n : Nat} (ms : List (PebMoveKind n)) : Nat :=
  (ms.filter PebMoveKind.isPlace).length

/-- Predicate stating that vertex `v` is pebbled at some configuration along the execution of `ms`
from `C` (inclusive of `C`). -/
def visited {n : Nat} : PebCfg n → List (PebMoveKind n) → Fin n → Prop
  | C, [], v => v ∈ C
  | C, m :: ms, v => v ∈ C ∨ visited (applyMove C m) ms v

/-- Executing concatenated move lists composes `execMoves`. -/
theorem execMoves_append {n : Nat} (C : PebCfg n) (ms₁ ms₂ : List (PebMoveKind n)) :
    execMoves C (ms₁ ++ ms₂) = execMoves (execMoves C ms₁) ms₂ := by
  induction ms₁ generalizing C with
  | nil => rfl
  | cons m ms ih => exact ih (applyMove C m)

/-- Validity of concatenated move lists. -/
theorem ValidMoves.append {n : Nat} {G : LTDAG n} {C : PebCfg n}
    {ms₁ ms₂ : List (PebMoveKind n)}
    (h₁ : ValidMoves G C ms₁) (h₂ : ValidMoves G (execMoves C ms₁) ms₂) :
    ValidMoves G C (ms₁ ++ ms₂) := by
  induction ms₁ generalizing C with
  | nil => exact h₂
  | cons m ms ih => exact ⟨h₁.1, ih h₁.2 h₂⟩

/-- Peak pebble count over concatenated move lists. -/
theorem maxCard_append {n : Nat} (C : PebCfg n) (ms₁ ms₂ : List (PebMoveKind n)) :
    maxCard C (ms₁ ++ ms₂) = max (maxCard C ms₁) (maxCard (execMoves C ms₁) ms₂) := by
  induction ms₁ generalizing C with
  | nil =>
      simp only [List.nil_append, execMoves, maxCard]
      have hle : C.card ≤ maxCard C ms₂ := by
        cases ms₂ with
        | nil => exact le_refl _
        | cons m ms => exact le_max_left _ _
      exact (Nat.max_eq_right hle).symm
  | cons m ms ih =>
      simp only [List.cons_append, execMoves, maxCard]
      rw [ih (applyMove C m), Nat.max_assoc]

/-- Placement count is additive under list concatenation. -/
theorem countPlaces_append {n : Nat} (ms₁ ms₂ : List (PebMoveKind n)) :
    countPlaces (ms₁ ++ ms₂) = countPlaces ms₁ + countPlaces ms₂ := by
  simp only [countPlaces, List.filter_append, List.length_append]

/-- Visited vertices under concatenation. -/
theorem visited_append {n : Nat} (C : PebCfg n) (ms₁ ms₂ : List (PebMoveKind n)) (v : Fin n) :
    visited C (ms₁ ++ ms₂) v ↔ visited C ms₁ v ∨ visited (execMoves C ms₁) ms₂ v := by
  induction ms₁ generalizing C with
  | nil =>
      simp only [List.nil_append, execMoves, visited]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · cases ms₂ with
          | nil => exact h
          | cons _ _ => exact Or.inl h
        · exact h
  | cons m ms ih =>
      simp only [List.cons_append, execMoves, visited]
      rw [ih (applyMove C m), or_assoc]

/-- Starting configuration membership implies `visited`. -/
theorem visited_of_mem_start {n : Nat} {C : PebCfg n} {ms : List (PebMoveKind n)} {v : Fin n}
    (hv : v ∈ C) : visited C ms v := by
  cases ms with
  | nil => exact hv
  | cons _ _ => exact Or.inl hv

/-- Ending configuration membership implies `visited`. -/
theorem visited_of_mem_end {n : Nat} {C : PebCfg n} {ms : List (PebMoveKind n)} {v : Fin n}
    (hv : v ∈ execMoves C ms) : visited C ms v := by
  induction ms generalizing C with
  | nil => exact hv
  | cons m ms ih => exact Or.inr (ih hv)

/-- Predicate asserting that no move in `ms` removes any vertex of `K`. -/
def PreservesSet {n : Nat} (K : PebCfg n) (ms : List (PebMoveKind n)) : Prop :=
  ∀ v : Fin n, PebMoveKind.remove v ∈ ms → v ∉ K

/-- `PreservesSet` is closed under list concatenation. -/
theorem PreservesSet.append {n : Nat} {K : PebCfg n} {ms₁ ms₂ : List (PebMoveKind n)}
    (h₁ : PreservesSet K ms₁) (h₂ : PreservesSet K ms₂) : PreservesSet K (ms₁ ++ ms₂) := by
  intro v hv
  rcases List.mem_append.mp hv with h | h
  · exact h₁ v h
  · exact h₂ v h

/-- Single-step commutation of `applyMove` with a preserved frame set `K`. -/
theorem applyMove_union_frame {n : Nat} (K C : PebCfg n) (m : PebMoveKind n)
    (hpres : ∀ v, m = .remove v → v ∉ K) :
    applyMove (K ∪ C) m = K ∪ applyMove C m := by
  cases m with
  | place v =>
      ext x
      simp only [applyMove, Finset.mem_insert, Finset.mem_union]
      tauto
  | remove v =>
      have hvK : v ∉ K := hpres v rfl
      ext x
      simp only [applyMove, Finset.mem_erase, Finset.mem_union]
      constructor
      · rintro ⟨hne, hxK | hxC⟩
        · exact Or.inl hxK
        · exact Or.inr ⟨hne, hxC⟩
      · rintro (hxK | ⟨hne, hxC⟩)
        · exact ⟨fun h => hvK (h ▸ hxK), Or.inl hxK⟩
        · exact ⟨hne, Or.inr hxC⟩

/-- **Compositional Framing Lemma (`ValidMoves.union_frame`):**
If `ms` is valid from `C` and never removes any vertex in `K`, then `ms` remains valid from
`K ∪ C`, ends at `K ∪ execMoves C ms`, increases peak pebble count by at most `K.card`, and
preserves all visited vertices. -/
theorem ValidMoves.union_frame {n : Nat} {G : LTDAG n} {K C : PebCfg n}
    {ms : List (PebMoveKind n)}
    (hval : ValidMoves G C ms) (hpres : PreservesSet K ms) :
    ValidMoves G (K ∪ C) ms ∧
    execMoves (K ∪ C) ms = K ∪ execMoves C ms ∧
    maxCard (K ∪ C) ms ≤ K.card + maxCard C ms ∧
    (∀ v, visited C ms v → visited (K ∪ C) ms v) := by
  induction ms generalizing C with
  | nil =>
      refine ⟨trivial, rfl, ?_, fun v hv => Finset.mem_union_right K hv⟩
      exact Finset.card_union_le K C
  | cons m ms ih =>
      have hpres_m : ∀ v, m = .remove v → v ∉ K := fun v hm =>
        hpres v (by simp [hm])
      have hpres_ms : PreservesSet K ms := fun v hv =>
        hpres v (List.mem_cons_of_mem m hv)
      have hval_m : validMove G (K ∪ C) m := by
        cases m with
        | place v => exact fun u hu => Finset.mem_union_right K (hval.1 u hu)
        | remove _ => trivial
      have hcomm := applyMove_union_frame K C m hpres_m
      obtain ⟨hval_tl, hexec_tl, hmax_tl, hvis_tl⟩ := ih hval.2 hpres_ms
      refine ⟨⟨hval_m, ?_⟩, ?_, ?_, ?_⟩
      · rw [hcomm]; exact hval_tl
      · simp only [execMoves, hcomm]; exact hexec_tl
      · simp only [maxCard, hcomm]
        have h1 : (K ∪ C).card ≤ K.card + C.card := Finset.card_union_le K C
        omega
      · intro v hv
        simp only [visited, hcomm] at hv ⊢
        rcases hv with hC | htl
        · exact Or.inl (Finset.mem_union_right K hC)
        · exact Or.inr (hvis_tl v htl)

/-- Prefix cardinality bound for `execMoves` along `ms.take t`. -/
theorem card_execMoves_take_le_maxCard {n : Nat} (C : PebCfg n) (ms : List (PebMoveKind n))
    (t : Nat) :
    (execMoves C (ms.take t)).card ≤ maxCard C ms := by
  induction ms generalizing C t with
  | nil => simp [execMoves, maxCard]
  | cons m ms ih =>
      cases t with
      | zero => simp only [List.take_zero, execMoves, maxCard]; exact le_max_left _ _
      | succ t' =>
          simp only [List.take_succ_cons, execMoves, maxCard]
          exact le_trans (ih (applyMove C m) t') (le_max_right _ _)

/-- Step transition along `ms.take t`. -/
theorem valid_step_execMoves_take {n : Nat} {G : LTDAG n} {C : PebCfg n}
    {ms : List (PebMoveKind n)} (hval : ValidMoves G C ms) (t : Nat) (ht : t < ms.length) :
    PebMoveValid G (execMoves C (ms.take t)) (ms[t]'ht) (execMoves C (ms.take (t + 1))) := by
  induction ms generalizing C t with
  | nil => cases ht
  | cons m ms ih =>
      cases t with
      | zero =>
          simp only [List.take_zero, List.take_succ_cons, execMoves, List.getElem_cons_zero]
          exact ⟨hval.1, rfl⟩
      | succ t' =>
          simp only [List.take_succ_cons, execMoves, List.getElem_cons_succ]
          exact ih hval.2 t' (by simpa using ht)

/-- Witness extraction from `visited`: if `visited C ms v`, then `v ∈ execMoves C (ms.take t)` for
some `t ≤ ms.length`. -/
theorem exists_take_of_visited {n : Nat} {C : PebCfg n} {ms : List (PebMoveKind n)} {v : Fin n}
    (hv : visited C ms v) :
    ∃ t ≤ ms.length, v ∈ execMoves C (ms.take t) := by
  induction ms generalizing C with
  | nil => exact ⟨0, le_refl 0, hv⟩
  | cons m ms ih =>
      rcases hv with hC | htl
      · exact ⟨0, Nat.zero_le _, hC⟩
      · obtain ⟨t, ht, hmem⟩ := ih htl
        exact ⟨t + 1, Nat.succ_le_succ ht, hmem⟩

/-- Placement count via `Fin ms.length` filter equals `countPlaces ms`. -/
theorem card_fin_filter_isPlace_eq_countPlaces {n : Nat} (ms : List (PebMoveKind n)) :
    (Finset.univ.filter (fun t : Fin ms.length => (ms[t.val]'t.isLt).isPlace = true)).card =
      countPlaces ms := by
  induction ms with
  | nil => simp [countPlaces]
  | cons m ms ih =>
      unfold countPlaces
      rw [List.filter_cons]
      let l := m :: ms
      have hsplit :
          (Finset.univ.filter (fun t : Fin l.length => (l[t.val]'t.isLt).isPlace = true)).card =
          (if m.isPlace = true then 1 else 0) +
          (Finset.univ.filter (fun t : Fin ms.length =>
            (ms[t.val]'t.isLt).isPlace = true)).card := by
        let S := Finset.univ.filter (fun t : Fin l.length => (l[t.val]'t.isLt).isPlace = true)
        let S0 := S.filter (fun t => t.val = 0)
        let Spos := S.filter (fun t => t.val ≠ 0)
        have hpart : S.card = S0.card + Spos.card := by
          have hunion : S = S0 ∪ Spos := by
            ext t
            simp only [S0, Spos, Finset.mem_union, Finset.mem_filter]
            by_cases h0 : t.val = 0 <;> tauto
          have hdisj : Disjoint S0 Spos := by
            rw [Finset.disjoint_left]
            intro t h1 h2
            exact (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
          rw [hunion, Finset.card_union_of_disjoint hdisj]
        rw [hpart]
        have hS0 : S0.card = if m.isPlace = true then 1 else 0 := by
          by_cases hm : m.isPlace = true
          · simp only [hm, ↓reduceIte]
            have hEq : S0 = {⟨0, Nat.zero_lt_succ _⟩} := by
              ext t
              simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
              constructor
              · rintro ⟨_, h0⟩; exact Fin.ext h0
              · rintro rfl; exact ⟨hm, rfl⟩
            rw [hEq, Finset.card_singleton]
          · rw [ite_eq_right_iff.mpr (fun h => absurd h hm)]
            have hEq : S0 = ∅ := by
              ext t
              simp only [S0, S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
                iff_false]
              rintro ⟨h1, h0⟩
              have ht0 : t = ⟨0, Nat.zero_lt_succ _⟩ := Fin.ext h0
              subst ht0
              exact hm h1
            rw [hEq, Finset.card_empty]
        have hSpos : Spos.card = (Finset.univ.filter (fun t : Fin ms.length =>
            (ms[t.val]'t.isLt).isPlace = true)).card := by
          refine Finset.card_bij (fun t ht => ⟨t.val - 1, ?_⟩) ?_ ?_ ?_
          · have hne : t.val ≠ 0 := (Finset.mem_filter.mp ht).2
            have hlt : t.val < ms.length + 1 := t.isLt
            omega
          · intro t ht
            obtain ⟨htS, hne⟩ := Finset.mem_filter.mp ht
            have hpl := (Finset.mem_filter.mp htS).2
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            have hk : t.val - 1 < ms.length := by have := t.isLt; simp [l] at this; omega
            have hget : l[t.val]'t.isLt = ms[t.val - 1]'hk := by
              have hEq : t.val = (t.val - 1) + 1 := by omega
              conv => lhs; congr; rfl; rw [hEq]
              rfl
            simpa [hget] using hpl
          · intro t₁ ht₁ t₂ ht₂ heq
            have hne₁ : t₁.val ≠ 0 := (Finset.mem_filter.mp ht₁).2
            have hne₂ : t₂.val ≠ 0 := (Finset.mem_filter.mp ht₂).2
            have hv : t₁.val - 1 = t₂.val - 1 := congrArg Fin.val heq
            exact Fin.ext (by omega)
          · intro k hk
            have hpl := (Finset.mem_filter.mp hk).2
            refine ⟨⟨k.val + 1, Nat.succ_lt_succ k.isLt⟩, ?_, Fin.ext (by simp)⟩
            exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpl⟩, by simp⟩
        rw [hS0, hSpos]
      change (Finset.univ.filter (fun t : Fin l.length => (l[t.val]'t.isLt).isPlace = true)).card = _
      rw [hsplit, ih]
      unfold countPlaces
      cases hm : m.isPlace <;> simp [Nat.add_comm]

/-- Convert a verified move list `ms` from `∅` into a concrete `PebStrategy G targets` with
`pebSpace ≤ maxCard ∅ ms` and `pebTime = countPlaces ms`. -/
def validMoves_toPebStrategy {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (ms : List (PebMoveKind n)) (hval : ValidMoves G ∅ ms)
    (htarg : ∀ w ∈ targets, visited ∅ ms w) : PebStrategy G targets where
  len := ms.length
  moves := fun t => ms[t.val]'t.isLt
  cfg := fun t => execMoves ∅ (ms.take t)
  init_empty := rfl
  step_valid := fun t ht => valid_step_execMoves_take hval t ht
  targets_pebbled := fun w hw => exists_take_of_visited (htarg w hw)

/-- Space bound for `validMoves_toPebStrategy`. -/
theorem validMoves_toPebStrategy_space_le {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (ms : List (PebMoveKind n)) (hval : ValidMoves G ∅ ms)
    (htarg : ∀ w ∈ targets, visited ∅ ms w) :
    pebSpace (validMoves_toPebStrategy ms hval htarg) ≤ maxCard ∅ ms := by
  rw [pebSpace_le_iff]
  intro t _
  exact card_execMoves_take_le_maxCard ∅ ms t

/-- Exact time of `validMoves_toPebStrategy`. -/
theorem validMoves_toPebStrategy_time_eq {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (ms : List (PebMoveKind n)) (hval : ValidMoves G ∅ ms)
    (htarg : ∀ w ∈ targets, visited ∅ ms w) :
    pebTime (validMoves_toPebStrategy ms hval htarg) = countPlaces ms := by
  exact card_fin_filter_isPlace_eq_countPlaces ms

/-! ## Section 2: Time–Space Interval Accounting and Universal Path-Flow Lemma -/

/-- A contiguous time interval `[start, stop]` inside a pebbling strategy of length `len`. -/
structure PebInterval (len : Nat) where
  -- Left endpoint of the interval.
  start : Nat
  -- Right endpoint of the interval.
  stop : Nat
  -- Non-degeneracy `start ≤ stop`.
  start_le_stop : start ≤ stop
  -- Interval lies within `[0, len]`.
  stop_le_len : stop ≤ len

/-- Placement count of a `PebInterval`. -/
def PebInterval.placements {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (I : PebInterval S.len) : Nat :=
  intervalPlacements S I.start I.stop

/-- **Additivity of placement counts over pairwise disjoint subintervals.**
If `a i ≤ b i`, all intervals `[a i, b i)` lie inside `[t₁, t₂)`, and they are pairwise disjoint,
then the sum of their `intervalPlacements` is at most `intervalPlacements S t₁ t₂`. -/
theorem sum_intervalPlacements_le {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {ι : Type} [DecidableEq ι] (idx : Finset ι)
    (a b : ι → Nat) {t₁ t₂ : Nat}
    (hsub : ∀ i ∈ idx, t₁ ≤ a i ∧ b i ≤ t₂)
    (hdisj : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j → Disjoint (Finset.Ico (a i) (b i))
      (Finset.Ico (a j) (b j))) :
    ∑ i ∈ idx, intervalPlacements S (a i) (b i) ≤ intervalPlacements S t₁ t₂ := by
  have hdisjF : ∀ i ∈ idx, ∀ j ∈ idx, i ≠ j →
      Disjoint ((Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true))
        ((Finset.Ico (a j) (b j)).filter (fun t => isPlaceAt S t = true)) := by
    intro i hi j hj hne
    exact (hdisj i hi j hj hne).mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
  have hunion_sub :
      idx.biUnion (fun i => (Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true)) ⊆
      (Finset.Ico t₁ t₂).filter (fun t => isPlaceAt S t = true) := by
    intro t ht
    obtain ⟨i, hi, htF⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨htIco, htP⟩ := Finset.mem_filter.mp htF
    obtain ⟨ha, hb⟩ := Finset.mem_Ico.mp htIco
    obtain ⟨h1, h2⟩ := hsub i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨by omega, by omega⟩, htP⟩
  calc ∑ i ∈ idx, intervalPlacements S (a i) (b i)
      = (idx.biUnion (fun i =>
          (Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true))).card := by
          rw [Finset.card_biUnion hdisjF]; rfl
    _ ≤ ((Finset.Ico t₁ t₂).filter (fun t => isPlaceAt S t = true)).card :=
        Finset.card_le_card hunion_sub
    _ = intervalPlacements S t₁ t₂ := rfl

/-- Monotone chain of endpoints gives pairwise disjoint half-open intervals whose placement counts
sum to at most `intervalPlacements S t₁ t₂`. -/
theorem sum_chain_intervalPlacements_le {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {k : Nat} (a b : Nat → Nat) {t₁ t₂ : Nat}
    (hbounds : ∀ i < k, t₁ ≤ a i ∧ a i ≤ b i ∧ b i ≤ t₂)
    (hchain : ∀ i, i + 1 < k → b i ≤ a (i + 1)) :
    ∑ i ∈ Finset.range k, intervalPlacements S (a i) (b i) ≤ intervalPlacements S t₁ t₂ := by
  have hmono : ∀ i j, i < j → j < k → b i ≤ a j := by
    intro i j hij hjk
    induction j with
    | zero => omega
    | succ j ih =>
        by_cases hEq : i = j
        · subst hEq; exact hchain i hjk
        · have hle := ih (by omega) (by omega)
          have hbj := (hbounds j (by omega)).2.1
          have hch := hchain j hjk
          omega
  apply sum_intervalPlacements_le S (Finset.range k) a b
  · intro i hi
    have hi' := Finset.mem_range.mp hi
    exact ⟨(hbounds i hi').1, (hbounds i hi').2.2⟩
  · intro i hi j hj hne
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    rw [Finset.disjoint_left]
    intro x hxi hxj
    obtain ⟨hai, hbi⟩ := Finset.mem_Ico.mp hxi
    obtain ⟨haj, hbj⟩ := Finset.mem_Ico.mp hxj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := hmono i j hlt hj'; omega
    · have := hmono j i hgt hi'; omega

/-- **Fixed-Budget Interval Partition (`partition_by_placement_budget`).**
For any strategy `S` and any positive budget `L > 0`, `[0, S.len]` partitions into
`q = (S.len + L - 1) / L` contiguous `PebInterval`s each spanning at most `L` steps (hence at most
`L` placements), covering all `pebTime S` placements. -/
theorem partition_by_placement_budget {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {L : Nat} (hL : 0 < L) :
    let q := (S.len + L - 1) / L
    ∃ I : Fin q → PebInterval S.len,
      (∀ i : Fin q, (I i).stop - (I i).start ≤ L) ∧
      (∀ i : Fin q, (I i).placements S ≤ L) ∧
      pebTime S = ∑ i : Fin q, (I i).placements S := by
  intro q
  let a : Fin q → Nat := fun i => min (i.val * L) S.len
  let b : Fin q → Nat := fun i => min ((i.val + 1) * L) S.len
  let I : Fin q → PebInterval S.len := fun i =>
    { start := a i
      stop := b i
      start_le_stop := min_le_min_right S.len (Nat.mul_le_mul_right L (Nat.le_succ i.val))
      stop_le_len := min_le_right _ _ }
  refine ⟨I, ?_, ?_, ?_⟩
  · intro i
    dsimp only [I, a, b]
    have hmul : (i.val + 1) * L = i.val * L + L := Nat.succ_mul i.val L
    omega
  · intro i
    dsimp only [PebInterval.placements, intervalPlacements]
    calc ((Finset.Ico (I i).start (I i).stop).filter _).card
        ≤ (Finset.Ico (I i).start (I i).stop).card := Finset.card_filter_le _ _
      _ = (I i).stop - (I i).start := Nat.card_Ico _ _
      _ ≤ L := by
          dsimp only [I, a, b]
          have hmul : (i.val + 1) * L = i.val * L + L := Nat.succ_mul i.val L
          omega
  · rw [← intervalPlacements_full S]
    have hqL : S.len ≤ q * L := by
      dsimp only [q]
      have hdiv := Nat.div_add_mod (S.len + L - 1) L
      have hmod : (S.len + L - 1) % L < L := Nat.mod_lt _ hL
      rw [Nat.mul_comm] at hdiv
      omega
    have hdisj : ∀ i ∈ (Finset.univ : Finset (Fin q)), ∀ j ∈ (Finset.univ : Finset (Fin q)),
        i ≠ j → Disjoint ((Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true))
          ((Finset.Ico (a j) (b j)).filter (fun t => isPlaceAt S t = true)) := by
      intro i _ j _ hne
      rw [Finset.disjoint_left]
      intro x hxi hxj
      obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxi).1
      obtain ⟨h3, h4⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hxj).1
      dsimp only [a, b] at h1 h2 h3 h4
      have hne' : i.val ≠ j.val := fun h => hne (Fin.ext h)
      rcases lt_or_gt_of_ne hne' with hlt | hgt
      · have hle : (i.val + 1) * L ≤ j.val * L := Nat.mul_le_mul_right L hlt
        omega
      · have hle : (j.val + 1) * L ≤ i.val * L := Nat.mul_le_mul_right L hgt
        omega
    have hunion : (Finset.Ico 0 S.len).filter (fun t => isPlaceAt S t = true) =
        Finset.univ.biUnion (fun i : Fin q =>
          (Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨_, htlt⟩, htP⟩
        have hidx_lt : t / L < q := by
          by_contra hge
          have h1 : q ≤ t / L := by omega
          have h2 : q * L ≤ (t / L) * L := Nat.mul_le_mul_right L h1
          have h3 : (t / L) * L ≤ t := by
            have := Nat.div_add_mod t L
            rw [Nat.mul_comm] at this
            omega
          omega
        refine ⟨⟨t / L, hidx_lt⟩, ⟨?_, ?_⟩, htP⟩
        · dsimp only [a]
          have h3 : (t / L) * L ≤ t := by
            have := Nat.div_add_mod t L
            rw [Nat.mul_comm] at this
            omega
          exact le_trans (min_le_left _ _) h3
        · dsimp only [b]
          have h4 : t < (t / L + 1) * L := by
            have hdiv := Nat.div_add_mod t L
            have hmod := Nat.mod_lt t hL
            rw [Nat.succ_mul, Nat.mul_comm]
            omega
          exact lt_min h4 htlt
      · rintro ⟨i, ⟨h1, h2⟩, htP⟩
        dsimp only [a, b] at h1 h2
        exact ⟨⟨Nat.zero_le _, lt_of_lt_of_le h2 (min_le_right _ _)⟩, htP⟩
    change ((Finset.Ico 0 S.len).filter (fun t => isPlaceAt S t = true)).card =
      ∑ i : Fin q, ((Finset.Ico (a i) (b i)).filter (fun t => isPlaceAt S t = true)).card
    rw [hunion, Finset.card_biUnion hdisj]

/-- A vertex `v` is pebbled during `[t₁, t₂]` in strategy `S`. -/
def StratPebbledIn {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t₁ t₂ : Nat) (v : Fin n) : Prop :=
  ∃ t, t₁ ≤ t ∧ t ≤ t₂ ∧ v ∈ S.cfg t

/-- A vertex `v` is newly placed during `[t₁, t₂)` in strategy `S` (absent at `t`, present at
`t + 1`). -/
def StratNewlyPlacedIn {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) (t₁ t₂ : Nat) (v : Fin n) : Prop :=
  ∃ t, t₁ ≤ t ∧ t < t₂ ∧ v ∉ S.cfg t ∧ v ∈ S.cfg (t + 1)

/-- **Distinct newly placed vertices require distinct placement steps:**
any finite set `A` of vertices newly placed during `[t₁, t₂)` (`t₂ ≤ S.len`) satisfies
`A.card ≤ intervalPlacements S t₁ t₂`. -/
theorem card_newlyPlaced_le_intervalPlacements {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {t₁ t₂ : Nat} (ht₂ : t₂ ≤ S.len) (A : Finset (Fin n))
    (hA : ∀ v ∈ A, StratNewlyPlacedIn S t₁ t₂ v) :
    A.card ≤ intervalPlacements S t₁ t₂ := by
  classical
  have hex : ∀ v : Fin n, v ∈ A → ∃ t, t₁ ≤ t ∧ t < t₂ ∧ v ∉ S.cfg t ∧ v ∈ S.cfg (t + 1) :=
    fun v hv => hA v hv
  let f : Fin n → Nat := fun v =>
    if hv : v ∈ A then Classical.choose (hex v hv) else 0
  unfold intervalPlacements
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro v hv
    have hv' : v ∈ A := Finset.mem_coe.mp hv
    have hf : f v = Classical.choose (hex v hv') := by simp only [f, hv', ↓reduceDIte]
    obtain ⟨h1, h2, hnot, hmem⟩ := Classical.choose_spec (hex v hv')
    rw [hf]
    have hlt : Classical.choose (hex v hv') < S.len := by omega
    have hmv := (move_eq_place_of_newly_placed S hlt hnot hmem).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨h1, h2⟩, ?_⟩
    simp only [isPlaceAt, hlt, ↓reduceDIte, hmv, PebMoveKind.isPlace]
  · intro v₁ hv₁ v₂ hv₂ heq
    have hv₁' : v₁ ∈ A := Finset.mem_coe.mp hv₁
    have hv₂' : v₂ ∈ A := Finset.mem_coe.mp hv₂
    have hf₁ : f v₁ = Classical.choose (hex v₁ hv₁') := by simp only [f, hv₁', ↓reduceDIte]
    have hf₂ : f v₂ = Classical.choose (hex v₂ hv₂') := by simp only [f, hv₂', ↓reduceDIte]
    obtain ⟨_, h2₁, hnot₁, hmem₁⟩ := Classical.choose_spec (hex v₁ hv₁')
    obtain ⟨_, h2₂, hnot₂, hmem₂⟩ := Classical.choose_spec (hex v₂ hv₂')
    set t := Classical.choose (hex v₁ hv₁')
    have htEq : Classical.choose (hex v₂ hv₂') = t := by rw [← hf₁, ← hf₂, heq]
    have hlt : t < S.len := by omega
    have hmv₁ := (move_eq_place_of_newly_placed S hlt hnot₁ hmem₁).1
    have hmv₂ := (move_eq_place_of_newly_placed S hlt (htEq ▸ hnot₂) (htEq ▸ hmem₂)).1
    rw [hmv₁] at hmv₂
    exact PebMoveKind.place.inj hmv₂

/-- A concrete directed path in `G : LTDAG n`, represented as a nonempty duplicate-free list of
vertices where each vertex is a predecessor of the next. -/
structure VertexPath {n : Nat} (G : LTDAG n) where
  -- Sequence of vertices along the directed path.
  verts : List (Fin n)
  -- The path has at least one vertex.
  nonempty : verts ≠ []
  -- Consecutive vertices form directed edges of `G`.
  is_edge : ∀ i (hi : i + 1 < verts.length),
    verts[i]'(Nat.lt_of_succ_lt hi) ∈ G.preds (verts[i + 1]'hi)

/-- Start (input) vertex of a `VertexPath`. -/
def VertexPath.first {n : Nat} {G : LTDAG n} (p : VertexPath G) : Fin n :=
  p.verts.head p.nonempty

/-- End (target) vertex of a `VertexPath`. -/
def VertexPath.last {n : Nat} {G : LTDAG n} (p : VertexPath G) : Fin n :=
  p.verts.getLast p.nonempty

/-- The start vertex belongs to `p.verts.toFinset`. -/
theorem VertexPath.first_mem {n : Nat} {G : LTDAG n} (p : VertexPath G) :
    p.first ∈ p.verts.toFinset :=
  List.mem_toFinset.mpr (List.head_mem p.nonempty)

/-- The end vertex belongs to `p.verts.toFinset`. -/
theorem VertexPath.last_mem {n : Nat} {G : LTDAG n} (p : VertexPath G) :
    p.last ∈ p.verts.toFinset :=
  List.mem_toFinset.mpr (List.getLast_mem p.nonempty)

/-- A `VertexPath` avoiding `C` induces `ReachAvoiding G.toIdxDAG (C.image Fin.val)` from its start
vertex to its end vertex. -/
theorem VertexPath.toReachAvoiding {n : Nat} {G : LTDAG n} (p : VertexPath G) (C : PebCfg n)
    (hdisj : Disjoint p.verts.toFinset C) :
    ReachAvoiding G.toIdxDAG (C.image Fin.val) p.first.val p.last.val := by
  have hmem_not : ∀ i (hi : i < p.verts.length),
      (p.verts[i]'hi).val ∉ C.image Fin.val := by
    intro i hi hmem
    obtain ⟨u, huC, huEq⟩ := Finset.mem_image.mp hmem
    have hEq : u = p.verts[i]'hi := Fin.ext huEq
    rw [hEq] at huC
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr (List.getElem_mem hi)) huC
  have hprefix : ∀ i (hi : i < p.verts.length),
      ReachAvoiding G.toIdxDAG (C.image Fin.val) p.first.val (p.verts[i]'hi).val := by
    intro i
    induction i with
    | zero =>
        intro hi
        have hhead : p.verts[0]'hi = p.first := (List.head_eq_getElem_zero p.nonempty).symm
        rw [hhead]
        exact ReachAvoiding.refl p.first.isLt (by rw [← hhead]; exact hmem_not 0 hi)
    | succ i ih =>
        intro hi
        have hi0 : i < p.verts.length := Nat.lt_of_succ_lt hi
        refine ReachAvoiding.step (ih hi0) (p.verts[i + 1]'hi).isLt ?_ (hmem_not (i + 1) hi)
        rw [G.mem_toIdxDAG_preds]
        exact ⟨p.verts[i]'hi0, p.is_edge i hi, rfl⟩
  have hlen_pos : 0 < p.verts.length := List.length_pos_of_ne_nil p.nonempty
  have hlast_lt : p.verts.length - 1 < p.verts.length := by omega
  have hlast_eq : p.verts[p.verts.length - 1]'hlast_lt = p.last :=
    (List.getLast_eq_getElem p.nonempty).symm
  rw [← hlast_eq]
  exact hprefix (p.verts.length - 1) hlast_lt

/-- **Path-Free Pebbling Lemma:** if a directed path `p` from `p.first` to `p.last` carries no
pebbles at time `t₁` and `p.last` is pebbled during `[t₁, t₂]` (`t₂ ≤ S.len`), then `p.first` must
be newly placed during `[t₁, t₂)`. -/
theorem path_free_implies_newlyPlaced {n : Nat} {G : LTDAG n} {targets : Finset (Fin n)}
    (S : PebStrategy G targets) {t₁ t₂ : Nat} (ht₂ : t₂ ≤ S.len)
    (p : VertexPath G) (hdisj : Disjoint p.verts.toFinset (S.cfg t₁))
    (hlast : StratPebbledIn S t₁ t₂ p.last) :
    StratNewlyPlacedIn S t₁ t₂ p.first := by
  have hreach := p.toReachAvoiding (S.cfg t₁) hdisj
  have hpeb : PebbledIn S.toPebSeq t₁ t₂ p.last.val := by
    obtain ⟨t, ht1, ht2, hmem⟩ := hlast
    exact ⟨t, ht1, ht2, (S.mem_toPebSeq_iff t p.last).mpr hmem⟩
  obtain ⟨t, ht1, ht2, hnot, hmem⟩ :=
    newlyPlacedIn_of_reachAvoiding (P := S.toPebSeq) ht₂ hreach hpeb
  exact ⟨t, ht1, ht2, fun h => hnot ((S.mem_toPebSeq_iff t p.first).mpr h),
    (S.mem_toPebSeq_iff (t + 1) p.first).mp hmem⟩

/-- **Universal Path-Flow / Unpebbled-Input Lemma (`interval_must_touch_all_inputs_or_flow`).**
During any time interval `[t₁, t₂]` (`t₂ ≤ S.len`) in which `k` target vertices are pebbled,
given `k` pairwise vertex-disjoint directed paths `P : Fin k → VertexPath G` ending at those `k`
targets, if `|(S.cfg t₁)| ≤ s`, then:
1. at least `k - s` paths are completely free of pebbles at time `t₁`,
2. at least `k - s` distinct input endpoints `(P i).first` are newly placed during `[t₁, t₂)`, and
3. `k - s ≤ intervalPlacements S t₁ t₂`. -/
theorem interval_must_touch_all_inputs_or_flow {n k s : Nat} {G : LTDAG n}
    {targets : Finset (Fin n)} (S : PebStrategy G targets)
    {t₁ t₂ : Nat} (ht₂ : t₂ ≤ S.len)
    (P : Fin k → VertexPath G)
    (hdisj : ∀ i j : Fin k, i ≠ j → Disjoint (P i).verts.toFinset (P j).verts.toFinset)
    (htarg : ∀ i : Fin k, StratPebbledIn S t₁ t₂ (P i).last)
    (hspace : (S.cfg t₁).card ≤ s) :
    ∃ (F : Finset (Fin k)) (I_new : Finset (Fin n)),
      k - s ≤ F.card ∧
      (∀ i ∈ F, Disjoint (P i).verts.toFinset (S.cfg t₁)) ∧
      I_new = F.image (fun i => (P i).first) ∧
      I_new.card = F.card ∧
      (∀ u ∈ I_new, StratNewlyPlacedIn S t₁ t₂ u) ∧
      k - s ≤ intervalPlacements S t₁ t₂ := by
  classical
  let hit : Finset (Fin k) := Finset.univ.filter (fun i => ((S.cfg t₁) ∩ (P i).verts.toFinset).Nonempty)
  let free : Finset (Fin k) := Finset.univ \ hit
  have hhit_le : hit.card ≤ s := by
    have hdisj_hit : ∀ a ∈ hit, ∀ b ∈ hit, a ≠ b →
        Disjoint ((P a).verts.toFinset.image Fin.val) ((P b).verts.toFinset.image Fin.val) := by
      intro a _ b _ hab
      rw [Finset.disjoint_left]
      intro x hxa hxb
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hxa
      obtain ⟨v, hv, hEq⟩ := Finset.mem_image.mp hxb
      have huv : v = u := Fin.ext hEq
      subst huv
      exact Finset.disjoint_left.mp (hdisj a b hab) hu hv
    have hhit_img : ∀ a ∈ hit,
        ((S.cfg t₁).image Fin.val ∩ (P a).verts.toFinset.image Fin.val).Nonempty := by
      intro a ha
      obtain ⟨u, hu⟩ := (Finset.mem_filter.mp ha).2
      obtain ⟨huC, huP⟩ := Finset.mem_inter.mp hu
      exact ⟨u.val, Finset.mem_inter.mpr ⟨Finset.mem_image.mpr ⟨u, huC, rfl⟩,
        Finset.mem_image.mpr ⟨u, huP, rfl⟩⟩⟩
    have hcard := card_inter_biUnion_ge_of_disjoint hit
      (fun a => (P a).verts.toFinset.image Fin.val) ((S.cfg t₁).image Fin.val) hdisj_hit hhit_img
    have hle1 : ((S.cfg t₁).image Fin.val ∩
        hit.biUnion (fun a => (P a).verts.toFinset.image Fin.val)).card ≤
        ((S.cfg t₁).image Fin.val).card := Finset.card_le_card Finset.inter_subset_left
    have hle2 : ((S.cfg t₁).image Fin.val).card = (S.cfg t₁).card :=
      Finset.card_image_of_injective _ Fin.val_injective
    omega
  have hfree_card : k - s ≤ free.card := by
    have hsum := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ hit)
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    change free.card + hit.card = k at hsum
    omega
  have hfree_disj : ∀ i ∈ free, Disjoint (P i).verts.toFinset (S.cfg t₁) := by
    intro i hi
    have hnot_hit : i ∉ hit := (Finset.mem_sdiff.mp hi).2
    rw [Finset.disjoint_left]
    intro v hvP hvC
    apply hnot_hit
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, ⟨v, Finset.mem_inter.mpr ⟨hvC, hvP⟩⟩⟩
  have hfirst_inj : Set.InjOn (fun i : Fin k => (P i).first) (free : Set (Fin k)) := by
    intro i _ j _ heq
    dsimp only at heq
    by_contra hne
    have h1 := (P i).first_mem
    have h2 := (P j).first_mem
    rw [heq] at h1
    exact Finset.disjoint_left.mp (hdisj i j hne) h1 h2
  let I_new := free.image (fun i => (P i).first)
  have hIcard : I_new.card = free.card := Finset.card_image_of_injOn hfirst_inj
  have hInew : ∀ u ∈ I_new, StratNewlyPlacedIn S t₁ t₂ u := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact path_free_implies_newlyPlaced S ht₂ (P i) (hfree_disj i hi) (htarg i)
  have hplace : k - s ≤ intervalPlacements S t₁ t₂ :=
    le_trans (by omega : k - s ≤ I_new.card)
      (card_newlyPlaced_le_intervalPlacements S ht₂ I_new hInew)
  exact ⟨free, I_new, hfree_card, hfree_disj, rfl, hIcard, hInew, hplace⟩

/-! ## Section 3: Canonical DAG Families -/

/-! ### 3.1 Chain DAG (`chainDAG`) -/

/-- The `N`-vertex directed chain `0 → 1 → ⋯ → N - 1`, with indegree bound `1`. -/
def chainDAG (N : Nat) : LTDAG N where
  preds := fun v =>
    if h : 0 < v.val then [⟨v.val - 1, by omega⟩] else []
  acyclic := by
    intro v u hu
    split at hu
    · simp only [List.mem_singleton] at hu
      subst hu
      dsimp only
      omega
    · cases hu
  indegreeBound := 1
  indegree_le := by
    intro v
    split <;> simp
  preds_nodup := by
    intro v
    split <;> simp

/-! ### 3.2 Bit-Reversal Permutation and Bit-Reversal Graph (`bitRevGraph`) -/

/-- `m`-bit reversal `bitRev m x`: reverses the `m` least-significant binary digits of `x`. -/
def bitRev : Nat → Nat → Nat
  | 0, _ => 0
  | m + 1, x => (x % 2) * 2 ^ m + bitRev m (x / 2)

/-- `bitRev m x` always lies strictly below `2 ^ m`. -/
theorem bitRev_lt : ∀ m x : Nat, bitRev m x < 2 ^ m
  | 0, _ => by simp [bitRev]
  | m + 1, x => by
      simp only [bitRev]
      have ih := bitRev_lt m (x / 2)
      have hmod : x % 2 ≤ 1 := by omega
      have hpow : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      rcases Nat.mod_two_eq_zero_or_one x with h0 | h1
      · rw [h0]; omega
      · rw [h1]; omega

/-- `bitRev m x` depends only on `x % 2 ^ m`. -/
theorem bitRev_mod : ∀ m x : Nat, bitRev m (x % 2 ^ m) = bitRev m x
  | 0, _ => rfl
  | m + 1, x => by
      simp only [bitRev]
      have hmod2 : (x % 2 ^ (m + 1)) % 2 = x % 2 := by
        rw [Nat.pow_succ, Nat.mod_mul_left_mod]
      have hdiv2 : (x % 2 ^ (m + 1)) / 2 = (x / 2) % 2 ^ m := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      rw [hmod2, hdiv2, bitRev_mod m (x / 2)]

/-- **Dyadic Split Identity (`bitRev_split`):** for any `r ≤ m`, the `m`-bit reversal decomposes
into the `r`-bit reversal of the low `r` bits shifted left by `m - r`, plus the `(m - r)`-bit
reversal of the high `m - r` bits. -/
theorem bitRev_split : ∀ (r m x : Nat), r ≤ m →
    bitRev m x = bitRev r (x % 2 ^ r) * 2 ^ (m - r) + bitRev (m - r) (x / 2 ^ r)
  | 0, m, x, _ => by simp [bitRev]
  | r + 1, 0, _, h => absurd h (by omega)
  | r + 1, m + 1, x, h => by
      have hrm : r ≤ m := by omega
      have ih := bitRev_split r m (x / 2) hrm
      have hsub : m + 1 - (r + 1) = m - r := by omega
      rw [hsub]
      simp only [bitRev]
      rw [ih]
      have hmod2 : (x % 2 ^ (r + 1)) % 2 = x % 2 := by
        rw [Nat.pow_succ, Nat.mod_mul_left_mod]
      have hdiv2 : (x % 2 ^ (r + 1)) / 2 = (x / 2) % 2 ^ r := by
        rw [Nat.pow_succ', Nat.mod_mul_right_div_self]
      have hdiv_pow : (x / 2) / 2 ^ r = x / 2 ^ (r + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ']
      have hpow_add : 2 ^ r * 2 ^ (m - r) = 2 ^ m := by
        rw [← Nat.pow_add]; congr 1; omega
      rw [hmod2, hdiv2, hdiv_pow, Nat.add_mul, Nat.mul_assoc, hpow_add, Nat.add_assoc]

/-- Stepping `bitRev` by adding a high bit `b * 2 ^ m` (`b < 2`) appends `b` as the LSB. -/
theorem bitRev_add_high_bit : ∀ (m x b : Nat), x < 2 ^ m → b < 2 →
    bitRev (m + 1) (b * 2 ^ m + x) = 2 * bitRev m x + b
  | 0, x, b, hx, hb => by
      have hx0 : x = 0 := by omega
      subst hx0
      simp only [Nat.pow_zero, Nat.mul_one, Nat.add_zero, bitRev]
      have hbm : b % 2 = b := Nat.mod_eq_of_lt hb
      omega
  | m + 1, x, b, hx, hb => by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
      have hxdiv : x / 2 < 2 ^ m := by omega
      have h1 : (b * 2 ^ (m + 1) + x) % 2 = x % 2 := by
        rw [hpow, show b * (2 * 2 ^ m) + x = x + 2 * (b * 2 ^ m) by ring]
        exact Nat.add_mul_mod_self_left x 2 (b * 2 ^ m)
      have h2 : (b * 2 ^ (m + 1) + x) / 2 = b * 2 ^ m + x / 2 := by
        rw [hpow, show b * (2 * 2 ^ m) + x = x + 2 * (b * 2 ^ m) by ring,
          Nat.add_mul_div_left _ _ (by omega)]
        omega
      change ((b * 2 ^ (m + 1) + x) % 2) * 2 ^ (m + 1) +
          bitRev (m + 1) ((b * 2 ^ (m + 1) + x) / 2) =
        2 * ((x % 2) * 2 ^ m + bitRev m (x / 2)) + b
      rw [h1, h2, bitRev_add_high_bit m (x / 2) b hxdiv hb, hpow]
      ring

/-- **`bitRev m` is an involution on `{0, …, 2^m - 1}`.** -/
theorem bitRev_involutive : ∀ (m x : Nat), x < 2 ^ m → bitRev m (bitRev m x) = x
  | 0, x, hx => by simp [bitRev]; omega
  | m + 1, x, hx => by
      have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [Nat.pow_succ']
      have hxdiv : x / 2 < 2 ^ m := by omega
      change bitRev (m + 1) ((x % 2) * 2 ^ m + bitRev m (x / 2)) = x
      rw [bitRev_add_high_bit m (bitRev m (x / 2)) (x % 2) (bitRev_lt m (x / 2))
        (Nat.mod_lt x (by omega))]
      rw [bitRev_involutive m (x / 2) hxdiv]
      omega

/-- **`bitRev m` is injective on `{0, …, 2^m - 1}`.** -/
theorem bitRev_inj {m x y : Nat} (hx : x < 2 ^ m) (hy : y < 2 ^ m)
    (heq : bitRev m x = bitRev m y) : x = y := by
  have h1 := bitRev_involutive m x hx
  have h2 := bitRev_involutive m y hy
  rw [heq] at h1
  omega

/-- Input vertex `i` (`0 ≤ i < 2^m`) of `bitRevGraph m`. -/
def bitRevIn (m : Nat) (i : Fin (2 ^ m)) : Fin (2 * 2 ^ m) :=
  ⟨i.val, by omega⟩

/-- Output vertex `j` (`0 ≤ j < 2^m`) of `bitRevGraph m`. -/
def bitRevOut (m : Nat) (j : Fin (2 ^ m)) : Fin (2 * 2 ^ m) :=
  ⟨2 ^ m + j.val, by omega⟩

/-- Final output (sink) vertex of `bitRevGraph m`: output `2^m - 1`. -/
def bitRevSink (m : Nat) : Fin (2 * 2 ^ m) :=
  bitRevOut m ⟨2 ^ m - 1, Nat.sub_lt (Nat.two_pow_pos m) (by omega)⟩

/-- Set of all `2^m` output vertices of `bitRevGraph m`. -/
def bitRevOutputs (m : Nat) : Finset (Fin (2 * 2 ^ m)) :=
  Finset.univ.image (bitRevOut m)

/-- **Lengauer–Tarjan Bit-Reversal Graph `bitRevGraph m`** (`n = 2^m`, `2n` vertices, indegree
`≤ 2`):
- Input chain `0 → 1 → ⋯ → n - 1` (`preds 0 = []`, `preds (i + 1) = [i]`);
- Output chain `n → n + 1 → ⋯ → 2n - 1` with bit-reversal cross-edges
  `preds n = [bitRev m 0]` and `preds (n + j + 1) = [n + j, bitRev m (j + 1)]`. -/
def bitRevGraph (m : Nat) : LTDAG (2 * 2 ^ m) where
  preds := fun v =>
    let n := 2 ^ m
    if h : v.val < n then
      if h0 : 0 < v.val then [⟨v.val - 1, by omega⟩] else []
    else
      let j := v.val - n
      let br : Fin (2 * 2 ^ m) := ⟨bitRev m j, by have := bitRev_lt m j; omega⟩
      if hj : j = 0 then [br]
      else [⟨v.val - 1, by omega⟩, br]
  acyclic := by
    intro v u hu
    dsimp only at hu
    split at hu
    · split at hu
      · simp only [List.mem_singleton] at hu; subst hu; dsimp only; omega
      · cases hu
    · split at hu
      · simp only [List.mem_singleton] at hu; subst hu
        have := bitRev_lt m (v.val - 2 ^ m)
        dsimp only
        omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl
        · dsimp only; omega
        · have := bitRev_lt m (v.val - 2 ^ m)
          dsimp only
          omega
  indegreeBound := 2
  indegree_le := by
    intro v
    dsimp only
    split
    · split <;> simp
    · split <;> simp
  preds_nodup := by
    intro v
    dsimp only
    split
    · split <;> simp
    · split
      · simp
      · rename_i hlt hj
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        simp only [List.mem_singleton]
        intro heq
        have hval := congrArg Fin.val heq
        dsimp only at hval
        have hbr := bitRev_lt m (v.val - 2 ^ m)
        omega

/-- Predecessor list of input vertex `bitRevIn m i`. -/
theorem bitRevGraph_preds_in (m : Nat) (i : Fin (2 ^ m)) :
    (bitRevGraph m).preds (bitRevIn m i) =
      if h0 : 0 < i.val then [⟨i.val - 1, by omega⟩] else [] := by
  simp only [bitRevGraph, bitRevIn, i.isLt, ↓reduceDIte]

/-- Predecessor list of output vertex `bitRevOut m j`. -/
theorem bitRevGraph_preds_out (m : Nat) (j : Fin (2 ^ m)) :
    (bitRevGraph m).preds (bitRevOut m j) =
      if hj : j.val = 0 then
        [⟨bitRev m j.val, by have := bitRev_lt m j.val; omega⟩]
      else
        [⟨2 ^ m + j.val - 1, by omega⟩, ⟨bitRev m j.val, by have := bitRev_lt m j.val; omega⟩] := by
  have hnotlt : ¬ (2 ^ m + j.val < 2 ^ m) := by omega
  have hsub : 2 ^ m + j.val - 2 ^ m = j.val := by omega
  simp only [bitRevGraph, bitRevOut, hnotlt, ↓reduceDIte, hsub]

/-- Every output `bitRevOut m j` has `bitRevIn m ⟨bitRev m j.val, _⟩` as a predecessor. -/
theorem bitRevIn_mem_preds_out (m : Nat) (j : Fin (2 ^ m)) :
    bitRevIn m ⟨bitRev m j.val, bitRev_lt m j.val⟩ ∈ (bitRevGraph m).preds (bitRevOut m j) := by
  rw [bitRevGraph_preds_out]
  split
  · simp [bitRevIn]
  · simp [bitRevIn]

/-- For `j + 1 < 2^m`, `bitRevOut m j` is a predecessor of `bitRevOut m (j + 1)`. -/
theorem bitRevOut_pred_mem_preds_out (m : Nat) {j : Nat} (hj : j + 1 < 2 ^ m) :
    bitRevOut m ⟨j, by omega⟩ ∈ (bitRevGraph m).preds (bitRevOut m ⟨j + 1, hj⟩) := by
  rw [bitRevGraph_preds_out]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, List.mem_cons]
  left
  ext
  simp [bitRevOut]

/-! ### 3.3 Stacked Superconcentrators (`stackedSuperconc`) -/

/-- Lookup the unique input index `i : Fin m` of `H : IODAG m` with `H.inp i = v`, if any. -/
def findIODAGInp {m : Nat} (H : IODAG m) (v : Nat) : Option (Fin m) :=
  (List.finRange m).find? (fun i => decide (H.inp i = v))

/-- Characterization of `findIODAGInp H v = some i`. -/
theorem findIODAGInp_eq_some_iff {m : Nat} (H : IODAG m) (v : Nat) (i : Fin m) :
    findIODAGInp H v = some i ↔ H.inp i = v := by
  unfold findIODAGInp
  constructor
  · intro h
    have := List.find?_some h
    exact of_decide_eq_true this
  · intro heq
    cases hfind : (List.finRange m).find? (fun j => decide (H.inp j = v)) with
    | none =>
        have hfalse := List.find?_eq_none.mp hfind i (List.mem_finRange i)
        simp [heq] at hfalse
    | some j =>
        have hsome := List.find?_some hfind
        have hj : H.inp j = v := of_decide_eq_true hsome
        have : j = i := H.inp_inj (hj.trans heq.symm)
        rw [this]

/-- If `v` is not an input of `H`, then `findIODAGInp H v = none`. -/
theorem findIODAGInp_eq_none_of_ne {m : Nat} (H : IODAG m) (v : Nat)
    (hne : ∀ i : Fin m, H.inp i ≠ v) : findIODAGInp H v = none := by
  cases h : findIODAGInp H v with
  | none => rfl
  | some i => exact absurd ((findIODAGInp_eq_some_iff H v i).mp h) (hne i)

/-- Predecessor list in `stackedSuperconc H r` for vertex `v < r * H.size`.
For layer `ℓ = v / H.size` and local vertex `localV = v % H.size`:
- if `ℓ > 0` and `localV = H.inp i`, its unique predecessor is layer `ℓ - 1`'s output `H.out i`;
- otherwise, its predecessors are `H.preds localV` shifted by `ℓ * H.size`. -/
def stackedPreds {m : Nat} (H : IODAG m) (r : Nat) (v : Fin (r * H.size)) :
    List (Fin (r * H.size)) :=
  let hHpos : 0 < H.size := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) v.isLt)
  let ℓ := v.val / H.size
  let loc := v.val % H.size
  have hloc : loc < H.size := Nat.mod_lt v.val hHpos
  have hdiv : ℓ * H.size + loc = v.val := by
    have := Nat.div_add_mod v.val H.size
    rw [Nat.mul_comm] at this
    exact this
  if hℓ : 0 < ℓ then
    match findIODAGInp H loc with
    | some i =>
        [⟨(ℓ - 1) * H.size + H.out i, by
          have hout := H.out_lt i
          have h1 : (ℓ - 1) * H.size + H.size = ℓ * H.size := by
            rw [Nat.sub_mul, Nat.one_mul]
            have hle : H.size ≤ ℓ * H.size := Nat.le_mul_of_pos_left H.size hℓ
            omega
          omega⟩]
    | none =>
        (H.preds loc).pmap
          (fun u hu => ⟨ℓ * H.size + u, by omega⟩)
          (fun u hu => H.pred_lt loc hloc u hu)
  else
    (H.preds loc).pmap
      (fun u hu => ⟨ℓ * H.size + u, by omega⟩)
      (fun u hu => H.pred_lt loc hloc u hu)

/-- **Stacked Superconcentrator `stackedSuperconc H r`** (`r` sequential layers of `H : IODAG m`,
total size `r * H.size`, indegree bound `2`). -/
def stackedSuperconc {m : Nat} (H : IODAG m) (r : Nat) : LTDAG (r * H.size) where
  preds := stackedPreds H r
  acyclic := by
    intro v u hu
    have hHpos : 0 < H.size := Nat.pos_of_mul_pos_left (lt_of_le_of_lt (Nat.zero_le _) v.isLt)
    have hdiv : v.val / H.size * H.size + v.val % H.size = v.val := by
      have := Nat.div_add_mod v.val H.size
      rw [Nat.mul_comm] at this
      exact this
    unfold stackedPreds at hu
    dsimp only at hu
    split at hu
    · rename_i hℓ
      split at hu
      · rename_i i _
        simp only [List.mem_singleton] at hu
        subst hu
        have hout := H.out_lt i
        have h1 : (v.val / H.size - 1) * H.size + H.size = v.val / H.size * H.size := by
          rw [Nat.sub_mul, Nat.one_mul]
          have hle : H.size ≤ v.val / H.size * H.size := Nat.le_mul_of_pos_left H.size hℓ
          omega
        dsimp only
        omega
      · simp only [List.mem_pmap] at hu
        obtain ⟨a, ha, rfl⟩ := hu
        have hlt := H.pred_lt (v.val % H.size) (Nat.mod_lt v.val hHpos) a ha
        dsimp only
        omega
    · simp only [List.mem_pmap] at hu
      obtain ⟨a, ha, rfl⟩ := hu
      have hlt := H.pred_lt (v.val % H.size) (Nat.mod_lt v.val hHpos) a ha
      dsimp only
      omega
  indegreeBound := 2
  indegree_le := by
    intro v
    unfold stackedPreds
    dsimp only
    split
    · split
      · simp
      · rw [List.length_pmap]; exact H.fanin_le _
    · rw [List.length_pmap]; exact H.fanin_le _
  preds_nodup := by
    intro v
    unfold stackedPreds
    dsimp only
    split
    · split
      · simp
      · exact (H.preds_nodup _).pmap (fun _ _ _ _ h => by
          have := congrArg Fin.val h; dsimp only at this; omega)
    · exact (H.preds_nodup _).pmap (fun _ _ _ _ h => by
        have := congrArg Fin.val h; dsimp only at this; omega)

/-- Vertex `v` of layer `ℓ` (`ℓ < r`, `v < H.size`) inside `stackedSuperconc H r`. -/
def layerVert {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r)
    (v : Nat) (hv : v < H.size) : Fin (r * H.size) :=
  ⟨ℓ * H.size + v, by
    have h1 : (ℓ + 1) * H.size ≤ r * H.size := Nat.mul_le_mul_right H.size hℓ
    rw [Nat.succ_mul] at h1
    omega⟩

/-- Input `i` of layer `ℓ` in `stackedSuperconc H r`. -/
def layerInp {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (i : Fin m) :
    Fin (r * H.size) :=
  layerVert H ℓ hℓ (H.inp i) (H.inp_lt i)

/-- Output `j` of layer `ℓ` in `stackedSuperconc H r`. -/
def layerOut {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r) (j : Fin m) :
    Fin (r * H.size) :=
  layerVert H ℓ hℓ (H.out j) (H.out_lt j)

/-- Set of all `m` top-layer outputs of `stackedSuperconc H r` (for `r ≥ 1`). -/
def stackedSuperconcOutputs {m : Nat} (H : IODAG m) {r : Nat} (hr : 1 ≤ r) :
    Finset (Fin (r * H.size)) :=
  Finset.univ.image (layerOut H (r - 1) (by omega))

/-- For `ℓ + 1 < r`, the unique predecessor of `layerInp H (ℓ + 1) _ i` is `layerOut H ℓ _ i`. -/
theorem stackedSuperconc_preds_layerInp_succ {m : Nat} (H : IODAG m) {r : Nat}
    (ℓ : Nat) (hℓ1 : ℓ + 1 < r) (i : Fin m) :
    (stackedSuperconc H r).preds (layerInp H (ℓ + 1) hℓ1 i) =
      [layerOut H ℓ (by omega) i] := by
  have hHpos : 0 < H.size := lt_of_le_of_lt (Nat.zero_le _) (H.inp_lt i)
  have hdiv : ((ℓ + 1) * H.size + H.inp i) / H.size = ℓ + 1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hHpos, Nat.div_eq_of_lt (H.inp_lt i), Nat.zero_add]
  have hmod : ((ℓ + 1) * H.size + H.inp i) % H.size = H.inp i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (H.inp_lt i)]
  have hfind : findIODAGInp H (H.inp i) = some i :=
    (findIODAGInp_eq_some_iff H (H.inp i) i).mpr rfl
  change stackedPreds H r (layerInp H (ℓ + 1) hℓ1 i) = _
  unfold stackedPreds
  simp only [layerInp, layerVert, hdiv, hmod, Nat.zero_lt_succ, ↓reduceDIte, hfind,
    Nat.add_sub_cancel, layerOut]

/-- For layer `0`, every `layerInp H 0 _ i` is a source (`preds = []`). -/
theorem stackedSuperconc_preds_layerInp_zero {m : Nat} (H : IODAG m) {r : Nat}
    (h0 : 0 < r) (i : Fin m) :
    (stackedSuperconc H r).preds (layerInp H 0 h0 i) = [] := by
  have hHpos : 0 < H.size := lt_of_le_of_lt (Nat.zero_le _) (H.inp_lt i)
  have hdiv : (0 * H.size + H.inp i) / H.size = 0 := by
    simp [Nat.div_eq_of_lt (H.inp_lt i)]
  have hmod : (0 * H.size + H.inp i) % H.size = H.inp i := by
    simp [Nat.mod_eq_of_lt (H.inp_lt i)]
  change stackedPreds H r (layerInp H 0 h0 i) = []
  unfold stackedPreds
  simp only [layerInp, layerVert, hdiv, hmod, Nat.lt_irrefl, ↓reduceDIte, H.inp_source i,
    List.pmap_nil]

/-- **Layer `SubDAG` Embedding (`layerSubDAG`):**
Each layer `ℓ < r` embeds as an edge-preserving `SubDAG H (stackedSuperconc H r).toIdxDAG`,
enabling direct application of `superconcentrator_pebbling_bottleneck`. -/
def layerSubDAG {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r) :
    SubDAG H (stackedSuperconc H r).toIdxDAG where
  map := fun v => ℓ * H.size + v
  map_lt := fun v hv => by
    change ℓ * H.size + v < r * H.size
    have h1 : (ℓ + 1) * H.size ≤ r * H.size := Nat.mul_le_mul_right H.size hℓ
    rw [Nat.succ_mul] at h1
    omega
  map_inj := fun _ _ _ _ heq => by omega
  map_edge := by
    intro v hv u hu
    have hHpos : 0 < H.size := lt_of_le_of_lt (Nat.zero_le _) hv
    have hvlt : ℓ * H.size + v < r * H.size := by
      have h1 : (ℓ + 1) * H.size ≤ r * H.size := Nat.mul_le_mul_right H.size hℓ
      rw [Nat.succ_mul] at h1
      omega
    have hnot_inp : ∀ i : Fin m, H.inp i ≠ v := by
      intro i hi
      rw [← hi, H.inp_source i] at hu
      cases hu
    have hfind : findIODAGInp H v = none := findIODAGInp_eq_none_of_ne H v hnot_inp
    have hdiv : (ℓ * H.size + v) / H.size = ℓ := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hHpos, Nat.div_eq_of_lt hv, Nat.zero_add]
    have hmod : (ℓ * H.size + v) % H.size = v := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hv]
    rw [(stackedSuperconc H r).mem_toIdxDAG_preds ⟨ℓ * H.size + v, hvlt⟩]
    refine ⟨⟨ℓ * H.size + u, by have := H.pred_lt v hv u hu; omega⟩, ?_, rfl⟩
    change _ ∈ stackedPreds H r ⟨ℓ * H.size + v, hvlt⟩
    unfold stackedPreds
    simp only [hdiv, hmod]
    split
    · rw [hfind]
      exact List.mem_pmap.mpr ⟨u, hu, rfl⟩
    · exact List.mem_pmap.mpr ⟨u, hu, rfl⟩

/-- `layerInp` is injective in `i : Fin m`. -/
theorem layerInp_inj {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r) :
    Function.Injective (layerInp H ℓ hℓ) := by
  intro i₁ i₂ heq
  have hval := congrArg Fin.val heq
  dsimp only [layerInp, layerVert] at hval
  exact H.inp_inj (by omega)

/-- `layerOut` is injective in `j : Fin m`. -/
theorem layerOut_inj {m : Nat} (H : IODAG m) {r : Nat} (ℓ : Nat) (hℓ : ℓ < r) :
    Function.Injective (layerOut H ℓ hℓ) := by
  intro j₁ j₂ heq
  have hval := congrArg Fin.val heq
  dsimp only [layerOut, layerVert] at hval
  exact H.out_inj (by omega)

/-- **Valiant–Pippenger Linear-Size Stacked Superconcentrator (`valiantStackedSuperconc r m`):**
stacks `r` copies of the unconditional linear-size fan-in-2 superconcentrator `valiantSC m` from
`PNP.SuperconcentratorGraphCore`. -/
noncomputable def valiantStackedSuperconc (r m : Nat) : LTDAG (r * (valiantSC m).size) :=
  stackedSuperconc (valiantSC m) r

/-- Total vertex count of `valiantStackedSuperconc r m` is at most `512 * r * m`. -/
theorem valiantStackedSuperconc_size_le (r m : Nat) :
    r * (valiantSC m).size ≤ 512 * r * m := by
  have h := valiantSC_size_le m
  calc r * (valiantSC m).size
      ≤ r * (512 * m) := Nat.mul_le_mul_left r h
    _ = 512 * r * m := by ring

/-- **Complete-Bipartite Stacked Superconcentrator (`completeBipStackedSuperconc r m`):**
stacks `r` copies of the explicit computable fan-in-2 superconcentrator `completeBipIODAG m`
(of size `m + m * m` per layer). -/
def completeBipStackedSuperconc (r m : Nat) : LTDAG (r * (completeBipIODAG m).size) :=
  stackedSuperconc (completeBipIODAG m) r

end LT82BlackPebbleTradeoffCore

end PNP
