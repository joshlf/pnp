/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.HPV77ComputationDAGPebbleCore
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Hopcroft–Paul–Valiant (1977) `O(n / log n)` Black-Pebble Upper Bound

This module proves the flagship graph-pebbling theorem of John Hopcroft, Wolfgang Paul, and
Leslie Valiant, *On Time Versus Space*, *Journal of the ACM* **24**(2):332–337 (1977),
`doi:10.1145/322003.322015` (FOCS 1975, `doi:10.1109/sfcs.1975.23`): every `n`-vertex DAG of
constant maximum in-degree `d ≥ 2` can be black-pebbled using at most `C_d · n / log₂ n`
pebbles, with an explicit constant `C_d` and zero `log log n` slack.

The proof is organized into three sections:

1. **Subgraph Lifting and Two-Strategy Cut Combinators (Section 1):**
   Given a topological cut `k ≤ n` splitting `G` into `G₁ = G.lowerSubDAG k hk` (`m₁` edges),
   `G₂ = G.upperSubDAG k hk` (`m₂` edges), and `c = (G.crossEdges k).card` crossing edges
   (`m₁ + m₂ + c = m`), we construct two exact pebbling strategies for any vertex `v` in `G₂`:
   - **Strategy 1 (`pebble_via_pinned_cut`):** Pebble every vertex of `G.cutBoundary k` inside
     `G₁` and keep the boundary pinned while executing `G₂`'s trace, using at most
     `c + max p₁ p₂` pebbles.
   - **Strategy 2 (`pebble_via_recompute_cut`):** Execute `G₂`'s trace without pinning the
     boundary, recomputing each needed `≤ d` cross-predecessor inside `G₁` on demand, using at
     most `p₁ + p₂ + d` pebbles.
2. **Rational Potential `hpvPhi` and Exact Log-Ratio Bounds (Section 2):**
   With `hpvLog m := max 1 (Nat.log 2 m)` and `hpvPhi m := (m : ℚ) / (hpvLog m : ℚ)`, we prove
   all exact algebraic inequalities governing the three inductive regimes (small cut `c`, tiny
   upper piece `m₂ ≤ m / 16`, and large cut with `m₂ > m / 16`), relying only on elementary
   `Nat.log 2` and `ℚ` arithmetic.
3. **Unconditional HPV77 `O(n / log n)` Theorem & Recursion Depth (Section 3):**
   Strong induction on `m = G.edgeCount` yields `hpv77_edge_pebbling_ub`
   (`maxPebbles ≤ 128 * d * hpvPhi G.edgeCount + 1`), which immediately implies the vertex-count
   form `hpv77_vertex_pebbling_ub` (`maxPebbles ≤ (256 * d^2 + 1) * n / log₂ n` for all `n ≥ 2`),
   multi-output pebbling (`hpv77_pebble_all_outputs`), and the `O(log n)` recursion-depth bound
   (`hpvRecursionDepth_le`) needed for the `O((log T)^2)` control stack in the Turing-machine
   simulation.
-/

namespace PNP.HPV77SublinearPebbleStrategyCore

open PNP.HPV77ComputationDAGPebbleCore

/-! ## Section 1: Subgraph Lifting and Two-Strategy Cut Combinators -/

/-- Lift a single `PebbleMove` along a vertex map `f : Fin m → Fin n`. -/
def mapMove {m n : ℕ} (f : Fin m → Fin n) : PebbleMove m → PebbleMove n
  | .place v => .place (f v)
  | .remove v => .remove (f v)

/-- Lift a move sequence along a vertex map `f : Fin m → Fin n`. -/
def mapMoves {m n : ℕ} (f : Fin m → Fin n) (ms : List (PebbleMove m)) : List (PebbleMove n) :=
  ms.map (mapMove f)

/-- `mapMove` commutes with `applyMove` under `Finset.image` when `f` is injective. -/
theorem applyMove_image {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (S : PebbleConfig m) (mv : PebbleMove m) :
    applyMove (S.image f) (mapMove f mv) = (applyMove S mv).image f := by
  cases mv with
  | place v =>
    simp only [mapMove, applyMove, Finset.image_insert]
  | remove v =>
    simp only [mapMove, applyMove]
    ext y
    simp only [Finset.mem_erase, Finset.mem_image]
    constructor
    · rintro ⟨hyne, x, hx, rfl⟩
      exact ⟨x, ⟨fun hEq => hyne (congrArg f hEq), hx⟩, rfl⟩
    · rintro ⟨x, ⟨hxne, hx⟩, rfl⟩
      exact ⟨fun hEq => hxne (hf hEq), x, hx, rfl⟩

/-- `mapMoves` commutes with `runMoves` under `Finset.image` when `f` is injective. -/
theorem runMoves_mapMoves {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (S : PebbleConfig m) (ms : List (PebbleMove m)) :
    runMoves (S.image f) (mapMoves f ms) = (runMoves S ms).image f := by
  induction ms generalizing S with
  | nil => rfl
  | cons mv ms ih =>
    simp only [mapMoves, List.map_cons, runMoves, applyMove_image hf]
    exact ih (applyMove S mv)

/-- `mapMoves` preserves `peakPebbles` exactly when `f` is injective. -/
theorem peakPebbles_mapMoves {m n : ℕ} {f : Fin m → Fin n} (hf : Function.Injective f)
    (S : PebbleConfig m) (ms : List (PebbleMove m)) :
    peakPebbles (S.image f) (mapMoves f ms) = peakPebbles S ms := by
  induction ms generalizing S with
  | nil =>
    simp only [mapMoves, List.map_nil, peakPebbles, Finset.card_image_of_injective S hf]
  | cons mv ms ih =>
    simp only [mapMoves, List.map_cons, peakPebbles, Finset.card_image_of_injective S hf,
      applyMove_image hf]
    congr 1
    exact ih (applyMove S mv)

/-- Lifting valid moves from `G.lowerSubDAG k hk` to `G` preserves validity. -/
theorem validMoves_liftLower {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n)
    (S : PebbleConfig k) (ms : List (PebbleMove k))
    (hval : validMoves (G.lowerSubDAG k hk) S ms) :
    validMoves G (S.image (BoundedDAG.liftLower hk)) (mapMoves (BoundedDAG.liftLower hk) ms) := by
  induction ms generalizing S with
  | nil => trivial
  | cons mv ms ih =>
    rcases hval with ⟨hmv, hrest⟩
    refine ⟨?_, ?_⟩
    · cases mv with
      | remove _ => trivial
      | place v =>
        intro u hu
        have hlt : u.val < k := Nat.lt_trans (G.acyclic _ u hu) v.isLt
        let u' : Fin k := ⟨u.val, hlt⟩
        have hu' : u' ∈ (G.lowerSubDAG k hk).preds v := by
          rw [BoundedDAG.mem_lowerSubDAG_preds]
          exact hu
        exact Finset.mem_image.mpr ⟨u', hmv hu', Fin.ext rfl⟩
    · rw [applyMove_image (BoundedDAG.liftLower_injective hk)]
      exact ih (applyMove S mv) hrest

/-- Lift a `PebbleTrace` of `u` in `G.lowerSubDAG k hk` directly to a `PebbleTrace` of
`liftLower hk u` in `G` with identical peak pebble count. -/
def liftLowerTrace {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n) {u : Fin k}
    (tr : PebbleTrace (G.lowerSubDAG k hk) u) :
    PebbleTrace G (BoundedDAG.liftLower hk u) where
  moves := mapMoves (BoundedDAG.liftLower hk) tr.moves
  valid := by
    have h := validMoves_liftLower G hk ∅ tr.moves tr.valid
    simpa only [Finset.image_empty] using h
  final_eq := by
    have h := runMoves_mapMoves (BoundedDAG.liftLower_injective hk) ∅ tr.moves
    rw [Finset.image_empty, tr.final_eq, Finset.image_singleton] at h
    exact h

/-- `liftLowerTrace` preserves `maxPebbles` exactly. -/
theorem liftLowerTrace_maxPebbles {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n) {u : Fin k}
    (tr : PebbleTrace (G.lowerSubDAG k hk) u) :
    (liftLowerTrace G hk tr).maxPebbles = tr.maxPebbles := by
  unfold PebbleTrace.maxPebbles liftLowerTrace
  have h := peakPebbles_mapMoves (BoundedDAG.liftLower_injective hk) ∅ tr.moves
  simpa only [Finset.image_empty] using h

/-- Every valid `PebbleTrace` has `maxPebbles ≥ 1` (since the final configuration `{v}` has
cardinality `1`). -/
theorem maxPebbles_pos {n d : ℕ} {G : BoundedDAG n d} {v : Fin n} (tr : PebbleTrace G v) :
    1 ≤ tr.maxPebbles := by
  have h := runMoves_card_le_peakPebbles ∅ tr.moves
  rw [tr.final_eq, Finset.card_singleton] at h
  exact h

/-- Lifting valid moves from `G.upperSubDAG k hk` to `G` while keeping the entire cut boundary
`B = (G.cutBoundary k).image (liftLower hk)` pinned preserves validity. -/
theorem validMoves_liftUpper_with_boundary {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n)
    (S : PebbleConfig (n - k)) (ms : List (PebbleMove (n - k)))
    (hval : validMoves (G.upperSubDAG k hk) S ms) :
    let B := (G.cutBoundary k).image (BoundedDAG.liftLower hk)
    validMoves G (S.image (BoundedDAG.liftUpper hk) ∪ B)
      (pinMoves B (mapMoves (BoundedDAG.liftUpper hk) ms)) := by
  intro B
  induction ms generalizing S with
  | nil => trivial
  | cons mv ms ih =>
    rcases hval with ⟨hmv, hrest⟩
    cases mv with
    | place v =>
      simp only [mapMoves, List.map_cons, mapMove, pinMoves, validMoves]
      refine ⟨?_, ?_⟩
      · intro u hu
        simp only [Finset.mem_union]
        by_cases huk : u.val < k
        · right
          refine Finset.mem_image.mpr ⟨⟨u.val, huk⟩, ?_, Fin.ext rfl⟩
          rw [BoundedDAG.mem_cutBoundary_iff G k hk]
          exact ⟨v, hu⟩
        · left
          have hult := u.isLt
          refine Finset.mem_image.mpr ⟨⟨u.val - k, by omega⟩, hmv ?_, Fin.ext (by simp [BoundedDAG.liftUpper]; omega)⟩
          rw [BoundedDAG.mem_upperSubDAG_preds]
          have huEq : BoundedDAG.liftUpper hk ⟨u.val - k, by omega⟩ = u :=
            Fin.ext (by simp [BoundedDAG.liftUpper]; omega)
          rw [huEq]
          exact hu
      · have hstep : applyMove (S.image (BoundedDAG.liftUpper hk) ∪ B)
            (.place (BoundedDAG.liftUpper hk v)) =
            (applyMove S (.place v)).image (BoundedDAG.liftUpper hk) ∪ B := by
          simp only [applyMove, Finset.image_insert]
          exact (Finset.insert_union _ _ _).symm
        rw [hstep]
        exact ih (applyMove S (.place v)) hrest
    | remove v =>
      simp only [mapMoves, List.map_cons, mapMove, pinMoves]
      have hnotB : BoundedDAG.liftUpper hk v ∉ B := by
        intro hmem
        rcases Finset.mem_image.mp hmem with ⟨u, _, hEq⟩
        have hval := congrArg Fin.val hEq
        simp only [BoundedDAG.liftLower, BoundedDAG.liftUpper] at hval
        omega
      rw [ite_eq_right_iff.mpr fun h => absurd h hnotB]
      refine ⟨trivial, ?_⟩
      have hstep : applyMove (S.image (BoundedDAG.liftUpper hk) ∪ B)
          (.remove (BoundedDAG.liftUpper hk v)) =
          (applyMove S (.remove v)).image (BoundedDAG.liftUpper hk) ∪ B := by
        simp only [applyMove]
        ext x
        simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨hne, ⟨u, hu, rfl⟩ | hxB⟩
          · exact Or.inl ⟨u, ⟨fun hEq => hne (congrArg (BoundedDAG.liftUpper hk) hEq), hu⟩, rfl⟩
          · exact Or.inr hxB
        · rintro (⟨u, ⟨hne, hu⟩, rfl⟩ | hxB)
          · exact ⟨fun hEq => hne (BoundedDAG.liftUpper_injective hk hEq), Or.inl ⟨u, hu, rfl⟩⟩
          · exact ⟨fun hEq => hnotB (hEq ▸ hxB), Or.inr hxB⟩
      rw [hstep]
      exact ih (applyMove S (.remove v)) hrest

/-- **Strategy 1 (Pinned Cut Boundary):**
Given pebbling traces of peak `≤ p₁` in `G.lowerSubDAG k hk` for every boundary vertex
`b ∈ G.cutBoundary k` and a trace of peak `≤ p₂` in `G.upperSubDAG k hk` for `v`, there exists a
valid `PebbleTrace G (liftUpper hk v)` with peak at most `(G.crossEdges k).card + max p₁ p₂`. -/
theorem pebble_via_pinned_cut {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n)
    (v : Fin (n - k)) (p₁ p₂ : ℕ)
    (hlower : ∀ u : Fin k, ∃ tr : PebbleTrace (G.lowerSubDAG k hk) u, tr.maxPebbles ≤ p₁)
    (hupper : ∃ tr : PebbleTrace (G.upperSubDAG k hk) v, tr.maxPebbles ≤ p₂) :
    ∃ tr : PebbleTrace G (BoundedDAG.liftUpper hk v),
      tr.maxPebbles ≤ (G.crossEdges k).card + max p₁ p₂ := by
  obtain ⟨tr₂, htr₂⟩ := hupper
  have hp2_pos : 1 ≤ p₂ := le_trans (maxPebbles_pos tr₂) htr₂
  let B : PebbleConfig n := (G.cutBoundary k).image (BoundedDAG.liftLower hk)
  -- Phase 1: Pebble every vertex of `B` inside `G₁`, leaving `B` pinned.
  have hbuildB : ∀ L : List (Fin k),
      ∃ ms : List (PebbleMove n),
        validMoves G ∅ ms ∧
        runMoves ∅ ms = L.toFinset.image (BoundedDAG.liftLower hk) ∧
        peakPebbles ∅ ms ≤ L.toFinset.card + p₁ := by
    intro L
    induction L with
    | nil =>
      exact ⟨[], trivial, by simp [runMoves], by simp [peakPebbles]⟩
    | cons b bs ih =>
      obtain ⟨ms₀, hval₀, hrun₀, hpk₀⟩ := ih
      by_cases hb : b ∈ bs.toFinset
      · refine ⟨ms₀, hval₀, ?_, ?_⟩
        · rw [hrun₀, List.toFinset_cons, Finset.insert_eq_of_mem hb]
        · rw [List.toFinset_cons, Finset.insert_eq_of_mem hb]; exact hpk₀
      · obtain ⟨trb, htrb⟩ := hlower b
        let trbG := liftLowerTrace G hk trb
        let P : PebbleConfig n := bs.toFinset.image (BoundedDAG.liftLower hk)
        let ms := ms₀ ++ pinMoves P trbG.moves
        have hPcard : P.card = bs.toFinset.card :=
          Finset.card_image_of_injective _ (BoundedDAG.liftLower_injective hk)
        have hval : validMoves G ∅ ms := by
          rw [validMoves_append]
          refine ⟨hval₀, ?_⟩
          rw [hrun₀]
          have hv := validMoves_pinMoves G P ∅ trbG.moves trbG.valid
          simpa only [Finset.empty_union] using hv
        have hrun : runMoves ∅ ms = (b :: bs).toFinset.image (BoundedDAG.liftLower hk) := by
          rw [runMoves_append, hrun₀]
          have hr := runMoves_pinMoves P ∅ trbG.moves
          rw [Finset.empty_union, trbG.final_eq] at hr
          rw [hr, List.toFinset_cons, Finset.image_insert]
          ext x; simp [P]
        have hpk : peakPebbles ∅ ms ≤ (b :: bs).toFinset.card + p₁ := by
          rw [peakPebbles_append, hrun₀]
          have hp2 : peakPebbles P (pinMoves P trbG.moves) ≤ P.card + peakPebbles ∅ trbG.moves := by
            have h := peakPebbles_pinMoves_le P ∅ trbG.moves
            simpa only [Finset.empty_union] using h
          have hmaxEq : peakPebbles ∅ trbG.moves = trb.maxPebbles :=
            liftLowerTrace_maxPebbles G hk trb
          have hcard : (b :: bs).toFinset.card = bs.toFinset.card + 1 := by
            rw [List.toFinset_cons, Finset.card_insert_of_notMem hb]
          rw [hcard]
          refine max_le (by omega) ?_
          change peakPebbles P (pinMoves P trbG.moves) ≤ bs.toFinset.card + 1 + p₁
          omega
        exact ⟨ms, hval, hrun, hpk⟩
  let bList := (G.cutBoundary k).sort (· ≤ ·)
  obtain ⟨ms₁, hval₁, hrun₁, hpk₁⟩ := hbuildB bList
  have hbListEq : bList.toFinset = G.cutBoundary k := by ext x; simp [bList]
  have hrun₁' : runMoves ∅ ms₁ = B := by rw [hrun₁, hbListEq]
  have hBcard : B.card ≤ (G.crossEdges k).card := by
    calc B.card = (G.cutBoundary k).card :=
          Finset.card_image_of_injective _ (BoundedDAG.liftLower_injective hk)
      _ ≤ (G.crossEdges k).card := G.cutBoundary_card_le_crossEdges k
  -- Phase 2: Run `tr₂` on `upperSubDAG` with `B` pinned.
  let ms₂ := pinMoves B (mapMoves (BoundedDAG.liftUpper hk) tr₂.moves)
  have hval₂ : validMoves G B ms₂ := by
    have h := validMoves_liftUpper_with_boundary G hk ∅ tr₂.moves tr₂.valid
    simpa only [Finset.image_empty, Finset.empty_union] using h
  have hrun₂ : runMoves B ms₂ = {BoundedDAG.liftUpper hk v} ∪ B := by
    have hr := runMoves_pinMoves B ∅ (mapMoves (BoundedDAG.liftUpper hk) tr₂.moves)
    rw [Finset.empty_union] at hr
    rw [hr]
    have hm := runMoves_mapMoves (BoundedDAG.liftUpper_injective hk) ∅ tr₂.moves
    rw [Finset.image_empty, tr₂.final_eq, Finset.image_singleton] at hm
    rw [hm]
  have hpk₂ : peakPebbles B ms₂ ≤ B.card + p₂ := by
    dsimp only [ms₂]
    have hp := peakPebbles_pinMoves_le B ∅ (mapMoves (BoundedDAG.liftUpper hk) tr₂.moves)
    rw [Finset.empty_union] at hp
    have hm := peakPebbles_mapMoves (BoundedDAG.liftUpper_injective hk) ∅ tr₂.moves
    rw [Finset.image_empty] at hm
    rw [hm] at hp
    have htr2' : peakPebbles ∅ tr₂.moves ≤ p₂ := htr₂
    omega
  -- Phase 3: Clear `B`, leaving `{liftUpper hk v}`.
  let ms₃ := clearExcept ({BoundedDAG.liftUpper hk v} ∪ B) {BoundedDAG.liftUpper hk v}
  let ms := ms₁ ++ ms₂ ++ ms₃
  have hval : validMoves G ∅ ms := by
    rw [validMoves_append, validMoves_append]
    refine ⟨⟨hval₁, by rw [hrun₁']; exact hval₂⟩, ?_⟩
    rw [runMoves_append, hrun₁', hrun₂]
    exact validMoves_clearExcept G _ _
  have hfinal : runMoves ∅ ms = {BoundedDAG.liftUpper hk v} := by
    rw [runMoves_append, runMoves_append, hrun₁', hrun₂]
    rw [runMoves_clearExcept]
    ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_singleton]
    tauto
  refine ⟨⟨ms, hval, hfinal⟩, ?_⟩
  unfold PebbleTrace.maxPebbles
  rw [peakPebbles_append, peakPebbles_append, runMoves_append, hrun₁', hrun₂]
  have hpk₁' : peakPebbles ∅ ms₁ ≤ (G.crossEdges k).card + max p₁ p₂ := by
    rw [hbListEq] at hpk₁
    have := G.cutBoundary_card_le_crossEdges k
    omega
  have hpk₂' : peakPebbles B ms₂ ≤ (G.crossEdges k).card + max p₁ p₂ := by omega
  have hpk₃' : peakPebbles ({BoundedDAG.liftUpper hk v} ∪ B) ms₃ ≤
      (G.crossEdges k).card + max p₁ p₂ := by
    dsimp only [ms₃]
    have hc := peakPebbles_clearExcept_le ({BoundedDAG.liftUpper hk v} ∪ B) {BoundedDAG.liftUpper hk v}
    have hu : ({BoundedDAG.liftUpper hk v} ∪ B).card ≤ 1 + B.card := by
      calc ({BoundedDAG.liftUpper hk v} ∪ B).card
          ≤ ({BoundedDAG.liftUpper hk v} : Finset (Fin n)).card + B.card := Finset.card_union_le _ _
        _ = 1 + B.card := by simp
    omega
  exact max_le (max_le hpk₁' hpk₂') hpk₃'

/-- **Strategy 2 (Recompute Across the Cut Without Pinning):**
Given pebbling traces of peak `≤ p₁` in `G.lowerSubDAG k hk` for every `u : Fin k` and a trace
of peak `≤ p₂` in `G.upperSubDAG k hk` for `v`, there exists a valid
`PebbleTrace G (liftUpper hk v)` with peak at most `p₁ + p₂ + d`. -/
theorem pebble_via_recompute_cut {n d k : ℕ} (G : BoundedDAG n d) (hk : k ≤ n)
    (v : Fin (n - k)) (p₁ p₂ : ℕ)
    (hlower : ∀ u : Fin k, ∃ tr : PebbleTrace (G.lowerSubDAG k hk) u, tr.maxPebbles ≤ p₁)
    (hupper : ∃ tr : PebbleTrace (G.upperSubDAG k hk) v, tr.maxPebbles ≤ p₂) :
    ∃ tr : PebbleTrace G (BoundedDAG.liftUpper hk v),
      tr.maxPebbles ≤ p₁ + p₂ + d := by
  obtain ⟨tr₂, htr₂⟩ := hupper
  -- Helper: given a pinned upper config `P₀` (`P₀.card ≤ p₂`) and a list `L` of lower vertices
  -- (`L.toFinset.card ≤ d`), build a valid move sequence from `P₀` to `P₀ ∪ L.toFinset.image liftLower`
  -- with peak `≤ p₁ + p₂ + d`.
  have hbuildL : ∀ (P₀ : PebbleConfig n) (L : List (Fin k)),
      P₀.card ≤ p₂ → L.toFinset.card ≤ d →
      ∃ ms : List (PebbleMove n),
        validMoves G P₀ ms ∧
        runMoves P₀ ms = P₀ ∪ L.toFinset.image (BoundedDAG.liftLower hk) ∧
        peakPebbles P₀ ms ≤ p₁ + p₂ + d := by
    intro P₀ L hP₀ hLd
    induction L with
    | nil =>
      exact ⟨[], trivial, by simp [runMoves], by simp [peakPebbles]; omega⟩
    | cons u us ih =>
      have hus_le : us.toFinset.card ≤ d := by
        have hsub : us.toFinset ⊆ (u :: us).toFinset := by
          intro x hx; rw [List.toFinset_cons]; exact Finset.mem_insert_of_mem hx
        exact le_trans (Finset.card_le_card hsub) hLd
      obtain ⟨ms₀, hval₀, hrun₀, hpk₀⟩ := ih hus_le
      by_cases hu : u ∈ us.toFinset
      · refine ⟨ms₀, hval₀, ?_, hpk₀⟩
        rw [hrun₀, List.toFinset_cons, Finset.insert_eq_of_mem hu]
      · obtain ⟨tru, htru⟩ := hlower u
        let truG := liftLowerTrace G hk tru
        let P := P₀ ∪ us.toFinset.image (BoundedDAG.liftLower hk)
        let ms := ms₀ ++ pinMoves P truG.moves
        have hcard_u : (u :: us).toFinset.card = us.toFinset.card + 1 := by
          rw [List.toFinset_cons, Finset.card_insert_of_notMem hu]
        have hPcard : P.card ≤ p₂ + us.toFinset.card := by
          calc P.card ≤ P₀.card + (us.toFinset.image (BoundedDAG.liftLower hk)).card :=
                Finset.card_union_le _ _
            _ = P₀.card + us.toFinset.card := by
                rw [Finset.card_image_of_injective _ (BoundedDAG.liftLower_injective hk)]
            _ ≤ p₂ + us.toFinset.card := Nat.add_le_add_right hP₀ _
        have hval : validMoves G P₀ ms := by
          rw [validMoves_append]
          refine ⟨hval₀, ?_⟩
          rw [hrun₀]
          have hv := validMoves_pinMoves G P ∅ truG.moves truG.valid
          simpa only [Finset.empty_union] using hv
        have hrun : runMoves P₀ ms = P₀ ∪ (u :: us).toFinset.image (BoundedDAG.liftLower hk) := by
          rw [runMoves_append, hrun₀]
          have hr := runMoves_pinMoves P ∅ truG.moves
          rw [Finset.empty_union, truG.final_eq] at hr
          rw [hr, List.toFinset_cons, Finset.image_insert]
          ext x; simp only [P, Finset.mem_union, Finset.mem_singleton, Finset.mem_insert]; tauto
        have hpk : peakPebbles P₀ ms ≤ p₁ + p₂ + d := by
          rw [peakPebbles_append, hrun₀]
          have hp2 : peakPebbles P (pinMoves P truG.moves) ≤ P.card + peakPebbles ∅ truG.moves := by
            have h := peakPebbles_pinMoves_le P ∅ truG.moves
            simpa only [Finset.empty_union] using h
          have hmaxEq : peakPebbles ∅ truG.moves = tru.maxPebbles :=
            liftLowerTrace_maxPebbles G hk tru
          refine max_le hpk₀ ?_
          change peakPebbles P (pinMoves P truG.moves) ≤ p₁ + p₂ + d
          omega
        exact ⟨ms, hval, hrun, hpk⟩
  -- Simulate any valid move sequence `ms` on `upperSubDAG` starting from `S`.
  have hsim : ∀ (S : PebbleConfig (n - k)) (ms : List (PebbleMove (n - k))),
      validMoves (G.upperSubDAG k hk) S ms →
      peakPebbles S ms ≤ p₂ →
      ∃ ms' : List (PebbleMove n),
        validMoves G (S.image (BoundedDAG.liftUpper hk)) ms' ∧
        runMoves (S.image (BoundedDAG.liftUpper hk)) ms' =
          (runMoves S ms).image (BoundedDAG.liftUpper hk) ∧
        peakPebbles (S.image (BoundedDAG.liftUpper hk)) ms' ≤ p₁ + p₂ + d := by
    intro S ms
    induction ms generalizing S with
    | nil =>
      intro _ hpk
      refine ⟨[], trivial, rfl, ?_⟩
      simp only [peakPebbles, Finset.card_image_of_injective _ (BoundedDAG.liftUpper_injective hk)]
      have hScard : S.card ≤ p₂ := hpk
      omega
    | cons mv ms ih =>
      intro hval hpk
      rcases hval with ⟨hmv, hrest⟩
      have hScard : S.card ≤ p₂ := le_trans (Nat.le_max_left _ _) hpk
      have hpk_rest : peakPebbles (applyMove S mv) ms ≤ p₂ :=
        le_trans (Nat.le_max_right _ _) hpk
      obtain ⟨ms_tail, hval_tail, hrun_tail, hpk_tail⟩ := ih (applyMove S mv) hrest hpk_rest
      cases mv with
      | remove w =>
        let mv' : PebbleMove n := .remove (BoundedDAG.liftUpper hk w)
        have hstep : applyMove (S.image (BoundedDAG.liftUpper hk)) mv' =
            (applyMove S (.remove w)).image (BoundedDAG.liftUpper hk) :=
          applyMove_image (BoundedDAG.liftUpper_injective hk) S (.remove w)
        refine ⟨mv' :: ms_tail, ⟨trivial, by rw [hstep]; exact hval_tail⟩, ?_, ?_⟩
        · simp only [runMoves, hstep, hrun_tail]
        · simp only [peakPebbles, Finset.card_image_of_injective _ (BoundedDAG.liftUpper_injective hk),
            hstep]
          exact max_le (by omega) hpk_tail
      | place w =>
        let P₀ := S.image (BoundedDAG.liftUpper hk)
        have hP₀card : P₀.card ≤ p₂ := by
          rw [Finset.card_image_of_injective _ (BoundedDAG.liftUpper_injective hk)]; exact hScard
        let lowPreds : Finset (Fin k) :=
          ((G.preds (BoundedDAG.liftUpper hk w)).filter fun u => u.val < k).attach.image fun u =>
            ⟨u.val.val, by have hp := u.property; rw [Finset.mem_filter] at hp; exact hp.2⟩
        have hlowCard : lowPreds.card ≤ d := by
          calc lowPreds.card
              ≤ ((G.preds (BoundedDAG.liftUpper hk w)).filter fun u => u.val < k).attach.card :=
                Finset.card_image_le
            _ = ((G.preds (BoundedDAG.liftUpper hk w)).filter fun u => u.val < k).card :=
                Finset.card_attach
            _ ≤ (G.preds (BoundedDAG.liftUpper hk w)).card := Finset.card_filter_le _ _
            _ ≤ d := G.indeg_le _
        let L := lowPreds.sort (· ≤ ·)
        have hLeq : L.toFinset = lowPreds := by ext x; simp [L]
        obtain ⟨ms_pre, hval_pre, hrun_pre, hpk_pre⟩ := hbuildL P₀ L hP₀card (by rw [hLeq]; exact hlowCard)
        let C₁ := P₀ ∪ lowPreds.image (BoundedDAG.liftLower hk)
        have hrun_pre' : runMoves P₀ ms_pre = C₁ := by rw [hrun_pre, hLeq]
        have hw_valid : G.preds (BoundedDAG.liftUpper hk w) ⊆ C₁ := by
          intro u hu
          simp only [C₁, Finset.mem_union]
          by_cases huk : u.val < k
          · right
            refine Finset.mem_image.mpr ⟨⟨u.val, huk⟩, ?_, Fin.ext rfl⟩
            simp only [lowPreds, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists,
              Finset.mem_filter]
            exact ⟨u, ⟨hu, huk⟩, rfl⟩
          · left
            have hult := u.isLt
            refine Finset.mem_image.mpr
              ⟨⟨u.val - k, by omega⟩, hmv ?_, Fin.ext (by simp [BoundedDAG.liftUpper]; omega)⟩
            rw [BoundedDAG.mem_upperSubDAG_preds]
            have huEq : BoundedDAG.liftUpper hk ⟨u.val - k, by omega⟩ = u :=
              Fin.ext (by simp [BoundedDAG.liftUpper]; omega)
            rw [huEq]
            exact hu
        let target := insert (BoundedDAG.liftUpper hk w) P₀
        have htargetEq : target = (applyMove S (.place w)).image (BoundedDAG.liftUpper hk) := by
          simp only [target, P₀, applyMove, Finset.image_insert]
        have htargetCard : target.card ≤ p₂ := by
          rw [htargetEq, Finset.card_image_of_injective _ (BoundedDAG.liftUpper_injective hk)]
          exact le_trans (card_le_peakPebbles _ _) hpk_rest
        have hC₁insCard : (insert (BoundedDAG.liftUpper hk w) C₁).card ≤ p₂ + d := by
          have heq : insert (BoundedDAG.liftUpper hk w) C₁ =
              target ∪ lowPreds.image (BoundedDAG.liftLower hk) := by
            ext x; simp only [C₁, target, Finset.mem_insert, Finset.mem_union]; tauto
          rw [heq]
          calc (target ∪ lowPreds.image (BoundedDAG.liftLower hk)).card
              ≤ target.card + (lowPreds.image (BoundedDAG.liftLower hk)).card :=
                Finset.card_union_le _ _
            _ = target.card + lowPreds.card := by
                rw [Finset.card_image_of_injective _ (BoundedDAG.liftLower_injective hk)]
            _ ≤ p₂ + d := Nat.add_le_add htargetCard hlowCard
        have hC₁card : C₁.card ≤ p₂ + d := by
          calc C₁.card ≤ P₀.card + (lowPreds.image (BoundedDAG.liftLower hk)).card :=
                Finset.card_union_le _ _
            _ = P₀.card + lowPreds.card := by
                rw [Finset.card_image_of_injective _ (BoundedDAG.liftLower_injective hk)]
            _ ≤ p₂ + d := Nat.add_le_add hP₀card hlowCard
        let ms_clr := clearExcept (insert (BoundedDAG.liftUpper hk w) C₁) target
        let ms_step := ms_pre ++ [.place (BoundedDAG.liftUpper hk w)] ++ ms_clr
        have hstep_valid : validMoves G P₀ ms_step := by
          rw [validMoves_append, validMoves_append]
          refine ⟨⟨hval_pre, ?_⟩, ?_⟩
          · rw [hrun_pre']
            exact ⟨hw_valid, trivial⟩
          · rw [runMoves_append, hrun_pre']
            exact validMoves_clearExcept G _ _
        have hstep_run : runMoves P₀ ms_step = target := by
          rw [runMoves_append, runMoves_append, hrun_pre']
          simp only [runMoves, applyMove]
          rw [runMoves_clearExcept]
          ext x
          simp only [target, C₁, Finset.mem_inter, Finset.mem_insert, Finset.mem_union]
          tauto
        have hstep_pk : peakPebbles P₀ ms_step ≤ p₁ + p₂ + d := by
          rw [peakPebbles_append, peakPebbles_append, runMoves_append, hrun_pre']
          simp only [runMoves, applyMove]
          have hp_place : peakPebbles C₁ [.place (BoundedDAG.liftUpper hk w)] ≤ p₁ + p₂ + d := by
            simp only [peakPebbles, applyMove]
            exact max_le (by omega) (by omega)
          have hp_clr : peakPebbles (insert (BoundedDAG.liftUpper hk w) C₁) ms_clr ≤ p₁ + p₂ + d := by
            dsimp only [ms_clr]
            have := peakPebbles_clearExcept_le (insert (BoundedDAG.liftUpper hk w) C₁) target
            omega
          exact max_le (max_le hpk_pre hp_place) hp_clr
        refine ⟨ms_step ++ ms_tail, ?_, ?_, ?_⟩
        · rw [validMoves_append]
          exact ⟨hstep_valid, by rw [hstep_run, htargetEq]; exact hval_tail⟩
        · rw [runMoves_append, hstep_run, htargetEq, hrun_tail]; rfl
        · rw [peakPebbles_append, hstep_run, htargetEq]
          exact max_le hstep_pk hpk_tail
  obtain ⟨ms', hval', hrun', hpk'⟩ := hsim ∅ tr₂.moves tr₂.valid htr₂
  rw [Finset.image_empty] at hval' hrun' hpk'
  rw [tr₂.final_eq, Finset.image_singleton] at hrun'
  exact ⟨⟨ms', hval', hrun'⟩, hpk'⟩

/-! ## Section 2: Rational Potential `hpvPhi` and Exact Log-Ratio Bounds -/

/-- Clamped integer base-2 logarithm `max 1 (Nat.log 2 m)` (always `≥ 1`). -/
def hpvLog (m : ℕ) : ℕ := max 1 (Nat.log 2 m)

/-- Exact rational pebbling potential `m / max 1 (Nat.log 2 m)`. -/
def hpvPhi (m : ℕ) : ℚ := (m : ℚ) / (hpvLog m : ℚ)

/-- `hpvLog m ≥ 1` for every `m`. -/
theorem hpvLog_pos (m : ℕ) : 0 < hpvLog m := by
  unfold hpvLog; omega

/-- `hpvLog` is monotone. -/
theorem hpvLog_mono {a b : ℕ} (h : a ≤ b) : hpvLog a ≤ hpvLog b := by
  unfold hpvLog
  have := Nat.log_mono_right (b := 2) h
  omega

/-- For `m ≥ 2`, `hpvLog m = Nat.log 2 m`. -/
theorem hpvLog_eq_log {m : ℕ} (hm : 2 ≤ m) : hpvLog m = Nat.log 2 m := by
  unfold hpvLog
  have h1 : 1 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) (by simpa using hm)
  omega

/-- Elementary exponential growth: `32 * q + 16 ≤ 2 ^ q` for all `q ≥ 9`. -/
theorem two_pow_ge_linear_9 : ∀ q : ℕ, 9 ≤ q → 32 * q + 16 ≤ 2 ^ q := by
  intro q hq
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    omega

/-- For all `L ≥ 18`, `16 * L ≤ 2 ^ (L / 2)`. -/
theorem two_pow_half_ge_16_mul {L : ℕ} (hL : 18 ≤ L) : 16 * L ≤ 2 ^ (L / 2) := by
  have hq : 9 ≤ L / 2 := by omega
  have h := two_pow_ge_linear_9 (L / 2) hq
  have hrem : L ≤ 2 * (L / 2) + 1 := by omega
  omega

/-- Elementary exponential growth: `256 * L * L ≤ 2 ^ L` for all `L ≥ 18`. -/
theorem two_pow_ge_256_sq : ∀ L : ℕ, 18 ≤ L → 256 * L * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have hsq : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    have : 256 * (k + 1) * (k + 1) ≤ 2 * (256 * k * k) := by nlinarith
    omega

/-- For all `L ≥ 4`, `L * L ≤ 2 ^ L`. -/
theorem two_pow_ge_sq : ∀ L : ℕ, 4 ≤ L → L * L ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [Nat.pow_succ]
    have : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    omega

/-- Helper: dividing a nonnegative rational by a rational `≥ 1` does not increase it. -/
private theorem rat_div_le_self {a b : ℚ} (ha : 0 ≤ a) (hb : 1 ≤ b) : a / b ≤ a := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- Helper: transporting a `PebbleTrace` across a vertex equality preserves `maxPebbles`. -/
private theorem maxPebbles_eq_rec {n d : ℕ} {G : BoundedDAG n d} {v w : Fin n} (h : v = w)
    (tr : PebbleTrace G v) : (h ▸ tr).maxPebbles = tr.maxPebbles := by
  subst h; rfl

/-- Helper: if `(x : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1` with `b > 0`, then `x ≤ a / b + 1`. -/
private theorem nat_le_div_add_one_of_rat_le {x a b : ℕ} (hb : 0 < b)
    (h : (x : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1) : x ≤ a / b + 1 := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmul : (x : ℚ) * (b : ℚ) ≤ (a : ℚ) + (b : ℚ) := by
    have h1 := mul_le_mul_of_nonneg_right h (le_of_lt hbq)
    have h2 : ((a : ℚ) / (b : ℚ) + 1) * (b : ℚ) = (a : ℚ) + (b : ℚ) := by field_simp
    linarith
  have hnat : x * b ≤ a + b := by exact_mod_cast hmul
  have hdiv : (a + b) / b = a / b + 1 := Nat.add_div_right a hb
  rw [← hdiv]
  exact (Nat.le_div_iff_mul_le hb).mpr hnat

/-- Helper: `((a / b + 1 : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1` for `b > 0`. -/
private theorem nat_div_add_one_le_rat {a b : ℕ} (hb : 0 < b) :
    ((a / b + 1 : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) + 1 := by
  have hbq : (0 : ℚ) < (b : ℚ) := by exact_mod_cast hb
  have hmul : (a / b) * b ≤ a := Nat.div_mul_le_self a b
  have hq : ((a / b : ℕ) : ℚ) * (b : ℚ) ≤ (a : ℚ) := by exact_mod_cast hmul
  have hdiv : ((a / b : ℕ) : ℚ) ≤ (a : ℚ) / (b : ℚ) := (le_div_iff₀ hbq).mpr hq
  push_cast
  linarith

/-- If `Nat.log 2 m ≥ 18`, then `(m : ℚ) / (Nat.log 2 m : ℚ) ^ 2 ≥ 256`. -/
theorem m_div_log_sq_ge_256 {m : ℕ} (hL : 18 ≤ Nat.log 2 m) :
    (256 : ℚ) ≤ (m : ℚ) / ((Nat.log 2 m : ℚ) ^ 2) := by
  have hm0 : m ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  set L := Nat.log 2 m
  have hm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
  have h256 : 256 * L * L ≤ m := le_trans (two_pow_ge_256_sq L hL) hm
  have hLpos : (0 : ℚ) < (L : ℚ) ^ 2 := by positivity
  rw [le_div_iff₀ hLpos]
  have hcast : (256 * L * L : ℕ) ≤ m := h256
  have hq : ((256 * L * L : ℕ) : ℚ) ≤ (m : ℚ) := by exact_mod_cast hcast
  push_cast at hq
  linarith

/-- If `2 * a ≥ m` and `Nat.log 2 m ≥ 18`, then `Nat.log 2 a ≥ Nat.log 2 m - 1`. -/
theorem log_ge_sub_one_of_half {a m : ℕ} (hL : 18 ≤ Nat.log 2 m) (ha : m ≤ 2 * a) :
    Nat.log 2 m - 1 ≤ Nat.log 2 a := by
  have hm0 : m ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  set L := Nat.log 2 m
  have hm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
  have hpow : 2 ^ (L - 1) ≤ a := by
    have : 2 * 2 ^ (L - 1) = 2 ^ L := by
      have : L = (L - 1) + 1 := by omega
      conv_rhs => rw [this, Nat.pow_succ, Nat.mul_comm]
    omega
  exact Nat.le_log_of_pow_le (by omega) hpow

/-- If `16 * a ≥ m` and `Nat.log 2 m ≥ 18`, then `Nat.log 2 a ≥ Nat.log 2 m - 4`. -/
theorem log_ge_sub_four_of_sixteenth {a m : ℕ} (hL : 18 ≤ Nat.log 2 m) (ha : m ≤ 16 * a) :
    Nat.log 2 m - 4 ≤ Nat.log 2 a := by
  have hm0 : m ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
  set L := Nat.log 2 m
  have hm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
  have hpow : 2 ^ (L - 4) ≤ a := by
    have : 16 * 2 ^ (L - 4) = 2 ^ L := by
      have : L = (L - 4) + 4 := by omega
      conv_rhs => rw [this, Nat.pow_add]
      norm_num
      ring
    omega
  exact Nat.le_log_of_pow_le (by omega) hpow

/-- Lower half potential bound: if `Nat.log 2 m ≥ 18`, `m ≤ 2 * m₁`, and `4 * m₁ ≤ 3 * m`, then
`hpvPhi m₁ ≤ (4 / 5) * hpvPhi m`. -/
theorem hpvPhi_lower_le_four_fifths {m m₁ : ℕ} (hL : 18 ≤ Nat.log 2 m)
    (hlo : m ≤ 2 * m₁) (hhi : 4 * m₁ ≤ 3 * m) :
    hpvPhi m₁ ≤ (4 / 5 : ℚ) * hpvPhi m := by
  set L := Nat.log 2 m
  have hL1 : L - 1 ≤ hpvLog m₁ := by
    have := log_ge_sub_one_of_half hL hlo
    unfold hpvLog; omega
  have hLm : hpvLog m = L := by unfold hpvLog; omega
  unfold hpvPhi
  rw [hLm]
  have hpos1 : (0 : ℚ) < (hpvLog m₁ : ℚ) := by exact_mod_cast hpvLog_pos m₁
  have hposL : (0 : ℚ) < (L : ℚ) := by positivity
  have hL1q : ((L : ℚ) - 1) ≤ (hpvLog m₁ : ℚ) := by
    have : (L - 1 : ℕ) ≤ hpvLog m₁ := hL1
    have hq : ((L - 1 : ℕ) : ℚ) ≤ (hpvLog m₁ : ℚ) := by exact_mod_cast this
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hhiq : (4 : ℚ) * (m₁ : ℚ) ≤ 3 * (m : ℚ) := by exact_mod_cast hhi
  have hLq : (18 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hstep1 : (m₁ : ℚ) / (hpvLog m₁ : ℚ) ≤ (m₁ : ℚ) / ((L : ℚ) - 1) := by
    apply div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hL1q
  have hstep2 : (m₁ : ℚ) / ((L : ℚ) - 1) ≤ (4 / 5 : ℚ) * ((m : ℚ) / (L : ℚ)) := by
    rw [div_le_iff₀ (by linarith : (0 : ℚ) < (L : ℚ) - 1)]
    have hmul : (4 / 5 : ℚ) * ((m : ℚ) / (L : ℚ)) * ((L : ℚ) - 1) =
        ((m : ℚ) * (4 * ((L : ℚ) - 1))) / (5 * (L : ℚ)) := by ring
    rw [hmul, le_div_iff₀ (by positivity : (0 : ℚ) < 5 * (L : ℚ))]
    nlinarith
  exact le_trans hstep1 hstep2

/-- Small-top potential bound: if `Nat.log 2 m ≥ 18` and `16 * m₂ ≤ m`, then
`hpvPhi m₂ ≤ (1 / 7) * hpvPhi m`. -/
theorem hpvPhi_small_le_one_seventh {m m₂ : ℕ} (hL : 18 ≤ Nat.log 2 m) (hhi : 16 * m₂ ≤ m) :
    hpvPhi m₂ ≤ (1 / 7 : ℚ) * hpvPhi m := by
  set L := Nat.log 2 m
  have hLm : hpvLog m = L := by unfold hpvLog; omega
  unfold hpvPhi
  rw [hLm]
  have hpos2 : (0 : ℚ) < (hpvLog m₂ : ℚ) := by exact_mod_cast hpvLog_pos m₂
  have hposL : (0 : ℚ) < (L : ℚ) := by positivity
  by_cases htiny : 16 * L * m₂ ≤ m
  · have h1 : (m₂ : ℚ) / (hpvLog m₂ : ℚ) ≤ (m₂ : ℚ) := by
      have hge1 : (1 : ℚ) ≤ (hpvLog m₂ : ℚ) := by exact_mod_cast hpvLog_pos m₂
      exact rat_div_le_self (Nat.cast_nonneg _) hge1
    have h2 : (m₂ : ℚ) ≤ (1 / 7 : ℚ) * ((m : ℚ) / (L : ℚ)) := by
      have hq : (16 : ℚ) * (L : ℚ) * (m₂ : ℚ) ≤ (m : ℚ) := by exact_mod_cast htiny
      rw [show (1 / 7 : ℚ) * ((m : ℚ) / (L : ℚ)) = (m : ℚ) / (7 * (L : ℚ)) by ring]
      rw [le_div_iff₀ (by positivity : (0 : ℚ) < 7 * (L : ℚ))]
      nlinarith
    exact le_trans h1 h2
  · have hm0 : m ≠ 0 := by intro h0; subst h0; exact absurd hL (by decide)
    have hm : 2 ^ L ≤ m := Nat.pow_log_le_self 2 hm0
    have hhalf := two_pow_half_ge_16_mul hL
    have hm2_pow : 2 ^ (L / 2) ≤ m₂ := by
      have hsplit : 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := by
        rw [← Nat.pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hgt : m < 16 * L * m₂ := by omega
      have hlt : 2 ^ (L / 2) * 2 ^ (L / 2) < 2 ^ (L / 2) * m₂ := by
        calc 2 ^ (L / 2) * 2 ^ (L / 2) ≤ 2 ^ L := hsplit
          _ ≤ m := hm
          _ < 16 * L * m₂ := hgt
          _ ≤ 2 ^ (L / 2) * m₂ := Nat.mul_le_mul_right m₂ hhalf
      exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_left hlt)
    have hL2 : L / 2 ≤ hpvLog m₂ := by
      have := Nat.le_log_of_pow_le (by omega) hm2_pow
      unfold hpvLog; omega
    have h7L : 7 * L ≤ 16 * hpvLog m₂ := by omega
    have h7Lq : (7 : ℚ) * (L : ℚ) ≤ 16 * (hpvLog m₂ : ℚ) := by exact_mod_cast h7L
    have hhiq : (16 : ℚ) * (m₂ : ℚ) ≤ (m : ℚ) := by exact_mod_cast hhi
    rw [div_le_iff₀ hpos2]
    have hmul : (1 / 7 : ℚ) * ((m : ℚ) / (L : ℚ)) * (hpvLog m₂ : ℚ) =
        ((m : ℚ) * (hpvLog m₂ : ℚ)) / (7 * (L : ℚ)) := by ring
    rw [hmul, le_div_iff₀ (by positivity : (0 : ℚ) < 7 * (L : ℚ))]
    nlinarith

/-- Upper-part potential bound: if `Nat.log 2 m ≥ 18` and `16 * m₂ ≤ 5 * m`, then
`hpvPhi m₂ ≤ (4 / 5) * hpvPhi m`. -/
theorem hpvPhi_top_le_four_fifths {m m₂ : ℕ} (hL : 18 ≤ Nat.log 2 m) (hhi : 16 * m₂ ≤ 5 * m) :
    hpvPhi m₂ ≤ (4 / 5 : ℚ) * hpvPhi m := by
  by_cases hsm : 16 * m₂ ≤ m
  · have h1 := hpvPhi_small_le_one_seventh hL hsm
    have hnn : (0 : ℚ) ≤ hpvPhi m := div_nonneg (Nat.cast_nonneg _) (by positivity)
    linarith
  · have hge : m ≤ 16 * m₂ := by omega
    set L := Nat.log 2 m
    have hL2 : L - 4 ≤ hpvLog m₂ := by
      have := log_ge_sub_four_of_sixteenth hL hge
      unfold hpvLog; omega
    have hLm : hpvLog m = L := by unfold hpvLog; omega
    unfold hpvPhi
    rw [hLm]
    have hpos2 : (0 : ℚ) < (hpvLog m₂ : ℚ) := by exact_mod_cast hpvLog_pos m₂
    have hposL : (0 : ℚ) < (L : ℚ) := by positivity
    have hL2q : (L : ℚ) - 4 ≤ (hpvLog m₂ : ℚ) := by
      have hq : ((L - 4 : ℕ) : ℚ) ≤ (hpvLog m₂ : ℚ) := by exact_mod_cast hL2
      have hsub : ((L - 4 : ℕ) : ℚ) = (L : ℚ) - 4 := by
        rw [Nat.cast_sub (by omega)]; norm_num
      linarith
    have hhiq : (16 : ℚ) * (m₂ : ℚ) ≤ 5 * (m : ℚ) := by exact_mod_cast hhi
    have hLq : (18 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
    have hstep1 : (m₂ : ℚ) / (hpvLog m₂ : ℚ) ≤ (m₂ : ℚ) / ((L : ℚ) - 4) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hL2q
    have hstep2 : (m₂ : ℚ) / ((L : ℚ) - 4) ≤ (4 / 5 : ℚ) * ((m : ℚ) / (L : ℚ)) := by
      rw [div_le_iff₀ (by linarith : (0 : ℚ) < (L : ℚ) - 4)]
      have hmul : (4 / 5 : ℚ) * ((m : ℚ) / (L : ℚ)) * ((L : ℚ) - 4) =
          ((m : ℚ) * (4 * ((L : ℚ) - 4))) / (5 * (L : ℚ)) := by ring
      rw [hmul, le_div_iff₀ (by positivity : (0 : ℚ) < 5 * (L : ℚ))]
      nlinarith
    exact le_trans hstep1 hstep2

/-- Case 3 sum-of-potentials bound: when `Nat.log 2 m ≥ 18`, `m₁ + m₂ + c = m`,
`m / 2 ≤ m₁ ≤ 3 m / 4`, and `m / 16 ≤ m₂ ≤ 5 m / 16`, we have
`hpvPhi m₁ + hpvPhi m₂ ≤ hpvPhi m - (c : ℚ) / L + 3 * (m : ℚ) / L^2`. -/
theorem hpvPhi_sum_case3 {m m₁ m₂ c : ℕ} (hL : 18 ≤ Nat.log 2 m)
    (hsum : m₁ + m₂ + c = m)
    (h1lo : m ≤ 2 * m₁) (h1hi : 4 * m₁ ≤ 3 * m)
    (h2lo : m ≤ 16 * m₂) (h2hi : 16 * m₂ ≤ 5 * m) :
    hpvPhi m₁ + hpvPhi m₂ ≤
      hpvPhi m - (c : ℚ) / (Nat.log 2 m : ℚ) + 3 * (m : ℚ) / ((Nat.log 2 m : ℚ) ^ 2) := by
  set L := Nat.log 2 m
  have hLm : hpvLog m = L := by unfold hpvLog; omega
  have hL1 : L - 1 ≤ hpvLog m₁ := by
    have := log_ge_sub_one_of_half hL h1lo
    unfold hpvLog; omega
  have hL2 : L - 4 ≤ hpvLog m₂ := by
    have := log_ge_sub_four_of_sixteenth hL h2lo
    unfold hpvLog; omega
  have hLq : (18 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL
  have hL1q : (L : ℚ) - 1 ≤ (hpvLog m₁ : ℚ) := by
    have hq : ((L - 1 : ℕ) : ℚ) ≤ (hpvLog m₁ : ℚ) := by exact_mod_cast hL1
    have hsub : ((L - 1 : ℕ) : ℚ) = (L : ℚ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have hL2q : (L : ℚ) - 4 ≤ (hpvLog m₂ : ℚ) := by
    have hq : ((L - 4 : ℕ) : ℚ) ≤ (hpvLog m₂ : ℚ) := by exact_mod_cast hL2
    have hsub : ((L - 4 : ℕ) : ℚ) = (L : ℚ) - 4 := by rw [Nat.cast_sub (by omega)]; norm_num
    linarith
  have h1 : hpvPhi m₁ ≤ (m₁ : ℚ) / ((L : ℚ) - 1) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hL1q
  have h2 : hpvPhi m₂ ≤ (m₂ : ℚ) / ((L : ℚ) - 4) :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by linarith) hL2q
  have hsumq : (m₁ : ℚ) + (m₂ : ℚ) + (c : ℚ) = (m : ℚ) := by exact_mod_cast hsum
  have h1hiq : (4 : ℚ) * (m₁ : ℚ) ≤ 3 * (m : ℚ) := by exact_mod_cast h1hi
  have h2hiq : (16 : ℚ) * (m₂ : ℚ) ≤ 5 * (m : ℚ) := by exact_mod_cast h2hi
  have hLpos : (0 : ℚ) < (L : ℚ) := by linarith
  have hL1pos : (0 : ℚ) < (L : ℚ) - 1 := by linarith
  have hL4pos : (0 : ℚ) < (L : ℚ) - 4 := by linarith
  have hterm1 : (m₁ : ℚ) / ((L : ℚ) - 1) - (m₁ : ℚ) / (L : ℚ) ≤
      (1 : ℚ) * (m : ℚ) / ((L : ℚ) ^ 2) := by
    have heq : (m₁ : ℚ) / ((L : ℚ) - 1) - (m₁ : ℚ) / (L : ℚ) =
        (m₁ : ℚ) / ((L : ℚ) * ((L : ℚ) - 1)) := by field_simp; ring
    rw [heq, div_le_div_iff₀ (mul_pos hLpos hL1pos) (sq_pos_of_pos hLpos)]
    have h4 : (m₁ : ℚ) * (L : ℚ) ≤ (m : ℚ) * ((L : ℚ) - 1) := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (le_of_lt hLpos)
    linarith
  have hterm2 : (m₂ : ℚ) / ((L : ℚ) - 4) - (m₂ : ℚ) / (L : ℚ) ≤
      (2 : ℚ) * (m : ℚ) / ((L : ℚ) ^ 2) := by
    have heq : (m₂ : ℚ) / ((L : ℚ) - 4) - (m₂ : ℚ) / (L : ℚ) =
        4 * (m₂ : ℚ) / ((L : ℚ) * ((L : ℚ) - 4)) := by field_simp; ring
    rw [heq, div_le_div_iff₀ (mul_pos hLpos hL4pos) (sq_pos_of_pos hLpos)]
    have h4 : 4 * (m₂ : ℚ) * (L : ℚ) ≤ 2 * (m : ℚ) * ((L : ℚ) - 4) := by nlinarith
    have := mul_le_mul_of_nonneg_right h4 (le_of_lt hLpos)
    linarith
  have hmain : (m₁ : ℚ) / (L : ℚ) + (m₂ : ℚ) / (L : ℚ) =
      hpvPhi m - (c : ℚ) / (L : ℚ) := by
    unfold hpvPhi
    rw [hLm]
    field_simp
    linarith
  have h12 : (1 : ℚ) * (m : ℚ) / ((L : ℚ) ^ 2) + (2 : ℚ) * (m : ℚ) / ((L : ℚ) ^ 2) =
      3 * (m : ℚ) / ((L : ℚ) ^ 2) := by ring
  linarith

/-- Converting edge potential `hpvPhi m` (with `m ≤ d * n`, `d ≥ 2`) to vertex potential
`hpvPhi n`: `hpvPhi m ≤ 2 * d * hpvPhi n`. -/
theorem hpvPhi_edge_le_vertex {m n d : ℕ} (hd : 2 ≤ d) (hmn : m ≤ d * n) :
    hpvPhi m ≤ (2 * d : ℚ) * hpvPhi n := by
  by_cases hn0 : n = 0
  · subst hn0
    have hm0 : m = 0 := by omega
    subst hm0
    simp [hpvPhi]
  · by_cases hge : n ≤ m
    · have hlog : hpvLog n ≤ hpvLog m := hpvLog_mono hge
      have hposn : (0 : ℚ) < (hpvLog n : ℚ) := by exact_mod_cast hpvLog_pos n
      have hposm : (0 : ℚ) < (hpvLog m : ℚ) := by exact_mod_cast hpvLog_pos m
      have hlogq : (hpvLog n : ℚ) ≤ (hpvLog m : ℚ) := by exact_mod_cast hlog
      have hmnq : (m : ℚ) ≤ (d : ℚ) * (n : ℚ) := by exact_mod_cast hmn
      unfold hpvPhi
      calc (m : ℚ) / (hpvLog m : ℚ)
          ≤ (m : ℚ) / (hpvLog n : ℚ) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) hposn hlogq
        _ ≤ ((d : ℚ) * (n : ℚ)) / (hpvLog n : ℚ) :=
            div_le_div_of_nonneg_right hmnq (le_of_lt hposn)
        _ = (d : ℚ) * ((n : ℚ) / (hpvLog n : ℚ)) := by ring
        _ ≤ (2 * (d : ℚ)) * ((n : ℚ) / (hpvLog n : ℚ)) := by
            have hnn : (0 : ℚ) ≤ (n : ℚ) / (hpvLog n : ℚ) :=
              div_nonneg (Nat.cast_nonneg _) (le_of_lt hposn)
            have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
            nlinarith
    · -- `m < n`: either `hpvLog n ≤ 4`, or `m ≤ n / hpvLog n`, or `m > n / hpvLog n ≥ √n`.
      have hmlt : m < n := by omega
      unfold hpvPhi
      have hposn : (0 : ℚ) < (hpvLog n : ℚ) := by exact_mod_cast hpvLog_pos n
      have hposm : (0 : ℚ) < (hpvLog m : ℚ) := by exact_mod_cast hpvLog_pos m
      have hdq : (2 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      by_cases hLn : Nat.log 2 n < 4
      · have hLle : hpvLog n ≤ 3 := by unfold hpvLog; omega
        have hLleq : (hpvLog n : ℚ) ≤ 3 := by exact_mod_cast hLle
        have hmle : (m : ℚ) / (hpvLog m : ℚ) ≤ (m : ℚ) :=
          rat_div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hpvLog_pos m)
        have hmq : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast (Nat.le_of_lt hmlt)
        have h3 : (n : ℚ) ≤ (2 * (d : ℚ)) * ((n : ℚ) / (hpvLog n : ℚ)) := by
          rw [show (2 * (d : ℚ)) * ((n : ℚ) / (hpvLog n : ℚ)) =
              (2 * (d : ℚ) * (n : ℚ)) / (hpvLog n : ℚ) by ring]
          rw [le_div_iff₀ hposn]
          nlinarith
        exact le_trans (le_trans hmle hmq) h3
      · have hLn4 : 4 ≤ Nat.log 2 n := by omega
        set L := Nat.log 2 n
        have hLneq : hpvLog n = L := by unfold hpvLog; omega
        rw [hLneq]
        by_cases hsm : m * L ≤ n
        · have h1 : (m : ℚ) / (hpvLog m : ℚ) ≤ (m : ℚ) :=
            rat_div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hpvLog_pos m)
          have h2 : (m : ℚ) ≤ (n : ℚ) / (L : ℚ) := by
            rw [le_div_iff₀ (by positivity : (0 : ℚ) < (L : ℚ))]
            exact_mod_cast hsm
          have h3 : (n : ℚ) / (L : ℚ) ≤ (2 * (d : ℚ)) * ((n : ℚ) / (L : ℚ)) := by
            have hnn : (0 : ℚ) ≤ (n : ℚ) / (L : ℚ) := div_nonneg (Nat.cast_nonneg _) (by positivity)
            nlinarith
          exact le_trans (le_trans h1 h2) h3
        · have hn_pow : 2 ^ L ≤ n := Nat.pow_log_le_self 2 hn0
          have hsq : L * L ≤ 2 ^ L := two_pow_ge_sq L hLn4
          have hpow_half : 2 ^ (L / 2) ≤ m := by
            have h1 : 2 ^ (L / 2) * L ≤ 2 ^ L := by
              have ha : L ≤ 2 ^ (L - L / 2) := by
                have hsq2 : L * L ≤ 2 ^ (L - L / 2) * 2 ^ (L - L / 2) := by
                  rw [← Nat.pow_add]
                  exact le_trans hsq (Nat.pow_le_pow_right (by omega) (by omega))
                by_contra hlt
                push Not at hlt
                have := Nat.mul_lt_mul'' hlt hlt
                omega
              calc 2 ^ (L / 2) * L ≤ 2 ^ (L / 2) * 2 ^ (L - L / 2) := Nat.mul_le_mul_left _ ha
                _ = 2 ^ (L / 2 + (L - L / 2)) := (Nat.pow_add _ _ _).symm
                _ = 2 ^ L := by congr 1; omega
            have hlt : 2 ^ (L / 2) * L < m * L := by omega
            exact Nat.le_of_lt (Nat.lt_of_mul_lt_mul_right hlt)
          have hLm : L / 2 ≤ hpvLog m := by
            have := Nat.le_log_of_pow_le (by omega) hpow_half
            unfold hpvLog; omega
          have hL3 : L ≤ 3 * hpvLog m := by omega
          have hL3q : (L : ℚ) ≤ 3 * (hpvLog m : ℚ) := by exact_mod_cast hL3
          have hmq : (m : ℚ) ≤ (n : ℚ) := by exact_mod_cast (Nat.le_of_lt hmlt)
          rw [div_le_iff₀ hposm]
          have hmul : (2 * (d : ℚ)) * ((n : ℚ) / (L : ℚ)) * (hpvLog m : ℚ) =
              (2 * (d : ℚ) * (n : ℚ) * (hpvLog m : ℚ)) / (L : ℚ) := by ring
          rw [hmul, le_div_iff₀ (by positivity : (0 : ℚ) < (L : ℚ))]
          have hstepA : (m : ℚ) * (L : ℚ) ≤ (n : ℚ) * (3 * (hpvLog m : ℚ)) :=
            mul_le_mul hmq hL3q (by positivity) (Nat.cast_nonneg _)
          have hstepB : (3 : ℚ) * ((n : ℚ) * (hpvLog m : ℚ)) ≤
              (2 * (d : ℚ)) * ((n : ℚ) * (hpvLog m : ℚ)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          linarith

/-! ## Section 3: Unconditional HPV77 `O(n / log n)` Black-Pebble Theorem -/

/-- **Flagship Hopcroft–Paul–Valiant (1977) Edge-Form Black-Pebble Upper Bound:**
For every `d ≥ 1`, every `BoundedDAG n d`, and every target vertex `v : Fin n`, there exists a
valid `PebbleTrace G v` whose peak pebble count satisfies
`(tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi G.edgeCount + 1`. -/
theorem hpv77_edge_pebbling_ub {d : ℕ} (hd : 1 ≤ d) :
    ∀ (m : ℕ) {n : ℕ} (G : BoundedDAG n d), G.edgeCount = m →
      ∀ v : Fin n, ∃ tr : PebbleTrace G v,
        (tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro n G hEm v
    let K : ℚ := (128 * d : ℚ)
    have hKge : (128 : ℚ) ≤ K := by
      dsimp only [K]
      have hd1 : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
      linarith
    -- Base regime: `m < 2^18 * d`.
    by_cases hbase : m < 2 ^ 18 * d
    · obtain ⟨tr, htr⟩ := pebble_by_active_vertices G v
      refine ⟨tr, ?_⟩
      rw [hEm] at htr
      by_cases hm0 : m = 0
      · subst hm0
        simp only [hpvPhi, Nat.cast_zero, zero_div, mul_zero, zero_add]
        exact_mod_cast htr
      · have hlog_le : hpvLog m ≤ 128 * d := by
          have hpow_gt : m < 2 ^ (18 + d) := by
            have hdlt : d < 2 ^ d := Nat.lt_two_pow_self
            calc m < 2 ^ 18 * d := hbase
              _ < 2 ^ 18 * 2 ^ d := Nat.mul_lt_mul_of_pos_left hdlt (by positivity)
              _ = 2 ^ (18 + d) := (Nat.pow_add 2 18 d).symm
          have hlt : Nat.log 2 m < 18 + d := Nat.log_lt_of_lt_pow hm0 hpow_gt
          unfold hpvLog; omega
        have hpos : (0 : ℚ) < (hpvLog m : ℚ) := by exact_mod_cast hpvLog_pos m
        have hlogq : (hpvLog m : ℚ) ≤ K := by dsimp only [K]; exact_mod_cast hlog_le
        have hmle : (m : ℚ) ≤ K * hpvPhi m := by
          unfold hpvPhi
          rw [show K * ((m : ℚ) / (hpvLog m : ℚ)) = (K * (m : ℚ)) / (hpvLog m : ℚ) by ring]
          rw [le_div_iff₀ hpos]
          nlinarith
        have htrq : (tr.maxPebbles : ℚ) ≤ (m : ℚ) + 1 := by exact_mod_cast htr
        linarith
    · -- Inductive regime: `m ≥ 2^18 * d`.
      have hm_ge : 2 ^ 18 * d ≤ m := Nat.le_of_not_lt hbase
      have hm_pow : 2 ^ 18 ≤ m := le_trans (Nat.le_mul_of_pos_right (2 ^ 18) hd) hm_ge
      have hL18 : 18 ≤ Nat.log 2 m := Nat.le_log_of_pow_le (by omega) hm_pow
      set L := Nat.log 2 m
      have hLm : hpvLog m = L := by unfold hpvLog; omega
      have hMle : 3 * m / 4 ≤ G.edgeCount := by rw [hEm]; omega
      obtain ⟨k, hk, hm1_hi, hm1_lo_raw⟩ := G.exists_balanced_topo_cut (3 * m / 4) hMle
      set m₁ := (G.lowerSubDAG k hk).edgeCount
      set m₂ := (G.upperSubDAG k hk).edgeCount
      set c := (G.crossEdges k).card
      have hsplit : m₁ + m₂ + c = m := by rw [← hEm]; exact G.edgeCount_split k hk
      have h1hi : 4 * m₁ ≤ 3 * m := by omega
      have h1lo_d : 16 * d ≤ m := by omega
      have h1lo : m ≤ 2 * m₁ := by omega
      have h2hi : 16 * m₂ ≤ 5 * m := by omega
      have hm1_lt : m₁ < m := by omega
      have hm2_lt : m₂ < m := by omega
      -- Target in lower half `G₁`: directly lift trace from `G₁`.
      by_cases hv : v.val < k
      · obtain ⟨tr₁, htr₁⟩ := ih m₁ hm1_lt (G.lowerSubDAG k hk) rfl ⟨v.val, hv⟩
        let tr := liftLowerTrace G hk tr₁
        have hvEq : BoundedDAG.liftLower hk ⟨v.val, hv⟩ = v := Fin.ext rfl
        have htr_eq : tr.maxPebbles = tr₁.maxPebbles := liftLowerTrace_maxPebbles G hk tr₁
        have hphi1 := hpvPhi_lower_le_four_fifths hL18 h1lo h1hi
        have hphim_nn : (0 : ℚ) ≤ hpvPhi m := div_nonneg (Nat.cast_nonneg _) (by positivity)
        have hKnn : (0 : ℚ) ≤ K := by linarith
        have hmul1 : K * hpvPhi m₁ ≤ K * ((4 / 5 : ℚ) * hpvPhi m) :=
          mul_le_mul_of_nonneg_left hphi1 hKnn
        have hbd : (tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
          rw [htr_eq]
          have htr1' : (tr₁.maxPebbles : ℚ) ≤ K * hpvPhi m₁ + 1 := htr₁
          have hKphi : (0 : ℚ) ≤ K * hpvPhi m := mul_nonneg hKnn hphim_nn
          change (tr₁.maxPebbles : ℚ) ≤ K * hpvPhi m + 1
          linarith
        exact ⟨hvEq ▸ tr, by rw [maxPebbles_eq_rec hvEq tr]; exact hbd⟩
      · -- Target in upper half `G₂`.
        have hvlt := v.isLt
        let v₂ : Fin (n - k) := ⟨v.val - k, by omega⟩
        have hvEq : BoundedDAG.liftUpper hk v₂ = v := Fin.ext (by simp [BoundedDAG.liftUpper, v₂]; omega)
        -- Pure `ℕ` upper bounds `p₁`, `p₂` matching `⌊K * hpvPhi m_i + 1⌋`.
        let p₁ : ℕ := (128 * d * m₁) / hpvLog m₁ + 1
        let p₂ : ℕ := (128 * d * m₂) / hpvLog m₂ + 1
        have hlower : ∀ u : Fin k, ∃ tr : PebbleTrace (G.lowerSubDAG k hk) u, tr.maxPebbles ≤ p₁ := by
          intro u
          obtain ⟨tru, htru⟩ := ih m₁ hm1_lt (G.lowerSubDAG k hk) rfl u
          refine ⟨tru, nat_le_div_add_one_of_rat_le (hpvLog_pos m₁) ?_⟩
          have hrew : ((128 * d * m₁ : ℕ) : ℚ) / (hpvLog m₁ : ℚ) + 1 =
              (128 * d : ℚ) * hpvPhi m₁ + 1 := by unfold hpvPhi; push_cast; ring
          linarith
        have hupper : ∃ tr : PebbleTrace (G.upperSubDAG k hk) v₂, tr.maxPebbles ≤ p₂ := by
          obtain ⟨trv, htrv⟩ := ih m₂ hm2_lt (G.upperSubDAG k hk) rfl v₂
          refine ⟨trv, nat_le_div_add_one_of_rat_le (hpvLog_pos m₂) ?_⟩
          have hrew : ((128 * d * m₂ : ℕ) : ℚ) / (hpvLog m₂ : ℚ) + 1 =
              (128 * d : ℚ) * hpvPhi m₂ + 1 := by unfold hpvPhi; push_cast; ring
          linarith
        have hp1_q : (p₁ : ℚ) ≤ K * hpvPhi m₁ + 1 := by
          have h := nat_div_add_one_le_rat (a := 128 * d * m₁) (hpvLog_pos m₁)
          have hrew : ((128 * d * m₁ : ℕ) : ℚ) / (hpvLog m₁ : ℚ) + 1 = K * hpvPhi m₁ + 1 := by
            dsimp only [K]; unfold hpvPhi; push_cast; ring
          linarith
        have hp2_q : (p₂ : ℚ) ≤ K * hpvPhi m₂ + 1 := by
          have h := nat_div_add_one_le_rat (a := 128 * d * m₂) (hpvLog_pos m₂)
          have hrew : ((128 * d * m₂ : ℕ) : ℚ) / (hpvLog m₂ : ℚ) + 1 = K * hpvPhi m₂ + 1 := by
            dsimp only [K]; unfold hpvPhi; push_cast; ring
          linarith
        have hphi1 := hpvPhi_lower_le_four_fifths hL18 h1lo h1hi
        have hphi2 := hpvPhi_top_le_four_fifths hL18 h2hi
        have hphim_nn : (0 : ℚ) ≤ hpvPhi m := div_nonneg (Nat.cast_nonneg _) (by positivity)
        have hKnn : (0 : ℚ) ≤ K := by linarith
        -- Three exhaustive cases:
        -- Case 1: Small cut `c ≤ (K / 10) * hpvPhi m` -> Strategy 1 (`pebble_via_pinned_cut`).
        by_cases hcase1 : (c : ℚ) ≤ (K / 10) * hpvPhi m
        · obtain ⟨tr, htr⟩ := pebble_via_pinned_cut G hk v₂ p₁ p₂ hlower hupper
          have htrq : (tr.maxPebbles : ℚ) ≤ (c : ℚ) + max (p₁ : ℚ) (p₂ : ℚ) := by
            have h1 : (tr.maxPebbles : ℚ) ≤ ((c + max p₁ p₂ : ℕ) : ℚ) := by exact_mod_cast htr
            push_cast at h1
            exact h1
          have hmul1 : K * hpvPhi m₁ ≤ (4 / 5 : ℚ) * K * hpvPhi m := by
            have := mul_le_mul_of_nonneg_left hphi1 hKnn; linarith
          have hmul2 : K * hpvPhi m₂ ≤ (4 / 5 : ℚ) * K * hpvPhi m := by
            have := mul_le_mul_of_nonneg_left hphi2 hKnn; linarith
          have hmax_le : max (p₁ : ℚ) (p₂ : ℚ) ≤ (4 / 5 : ℚ) * K * hpvPhi m + 1 :=
            max_le (by linarith) (by linarith)
          have hbd : (tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
            change (tr.maxPebbles : ℚ) ≤ K * hpvPhi m + 1
            have h9 : (K / 10) * hpvPhi m + (4 / 5 : ℚ) * K * hpvPhi m =
                (9 / 10 : ℚ) * (K * hpvPhi m) := by ring
            have hKphi : (0 : ℚ) ≤ K * hpvPhi m := mul_nonneg hKnn hphim_nn
            linarith
          exact ⟨hvEq ▸ tr, by rw [maxPebbles_eq_rec hvEq tr]; exact hbd⟩
        -- Case 2: Tiny upper half `16 * m₂ ≤ m` -> Strategy 2 (`pebble_via_recompute_cut`).
        · by_cases hcase2 : 16 * m₂ ≤ m
          · obtain ⟨tr, htr⟩ := pebble_via_recompute_cut G hk v₂ p₁ p₂ hlower hupper
            have htrq : (tr.maxPebbles : ℚ) ≤ (p₁ : ℚ) + (p₂ : ℚ) + (d : ℚ) := by
              exact_mod_cast htr
            have hphi2s := hpvPhi_small_le_one_seventh hL18 hcase2
            have h256 := m_div_log_sq_ge_256 hL18
            have hphim_ge : (256 : ℚ) ≤ hpvPhi m := by
              unfold hpvPhi
              rw [hLm]
              have hL18q : (18 : ℚ) ≤ (L : ℚ) := by exact_mod_cast hL18
              have hLge1 : (1 : ℚ) ≤ (L : ℚ) := by linarith
              have hdiv : (m : ℚ) / ((L : ℚ) ^ 2) ≤ (m : ℚ) / (L : ℚ) := by
                rw [sq, ← div_div]
                exact rat_div_le_self (div_nonneg (Nat.cast_nonneg _) (by linarith)) hLge1
              linarith
            have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
            have hmul1 : K * hpvPhi m₁ ≤ (4 / 5 : ℚ) * (K * hpvPhi m) := by
              have := mul_le_mul_of_nonneg_left hphi1 hKnn; linarith
            have hmul2 : K * hpvPhi m₂ ≤ (1 / 7 : ℚ) * (K * hpvPhi m) := by
              have := mul_le_mul_of_nonneg_left hphi2s hKnn; linarith
            have hgap : (d : ℚ) + 1 ≤ (2 / 35 : ℚ) * (K * hpvPhi m) := by
              have h1 : (256 : ℚ) * K ≤ K * hpvPhi m := by
                have := mul_le_mul_of_nonneg_left hphim_ge hKnn; linarith
              have h2 : K = 128 * (d : ℚ) := rfl
              linarith
            have hbd : (tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
              change (tr.maxPebbles : ℚ) ≤ K * hpvPhi m + 1
              linarith
            exact ⟨hvEq ▸ tr, by rw [maxPebbles_eq_rec hvEq tr]; exact hbd⟩
          -- Case 3: Large cut `c > (K / 10) * hpvPhi m` AND `16 * m₂ > m` -> Strategy 2.
          · obtain ⟨tr, htr⟩ := pebble_via_recompute_cut G hk v₂ p₁ p₂ hlower hupper
            have htrq : (tr.maxPebbles : ℚ) ≤ (p₁ : ℚ) + (p₂ : ℚ) + (d : ℚ) := by
              exact_mod_cast htr
            have h2lo : m ≤ 16 * m₂ := by omega
            have hsum3 := hpvPhi_sum_case3 hL18 hsplit h1lo h1hi h2lo h2hi
            have hcgt : (K / 10) * hpvPhi m < (c : ℚ) := lt_of_not_ge hcase1
            have hLpos : (0 : ℚ) < (L : ℚ) := by positivity
            set Q : ℚ := (m : ℚ) / ((L : ℚ) ^ 2)
            have hcdiv : (K / 10) * Q < (c : ℚ) / (L : ℚ) := by
              have h1 : (K / 10) * hpvPhi m / (L : ℚ) < (c : ℚ) / (L : ℚ) :=
                div_lt_div_of_pos_right hcgt hLpos
              have h2 : (K / 10) * hpvPhi m / (L : ℚ) = (K / 10) * Q := by
                dsimp only [Q]; unfold hpvPhi; rw [hLm]; field_simp
              linarith
            have hQ256 : (256 : ℚ) ≤ Q := m_div_log_sq_ge_256 hL18
            have hdq : (1 : ℚ) ≤ (d : ℚ) := by exact_mod_cast hd
            have hKeq : K = 128 * (d : ℚ) := rfl
            -- `K * (K / 10 - 3) ≥ 9 * K = 1152 * d`, and `Q ≥ 256`, so `K * (K / 10 - 3) * Q ≥ d + 1`.
            have hKdiff : (9 : ℚ) * K ≤ K * (K / 10) - 3 * K := by
              have h1 : (9 : ℚ) ≤ K / 10 - 3 := by linarith
              have h2 := mul_le_mul_of_nonneg_left h1 hKnn
              linarith
            have hKdiffQ : (9 : ℚ) * K * 256 ≤ (K * (K / 10) - 3 * K) * Q := by
              have h1 := mul_le_mul_of_nonneg_right hKdiff (by linarith : (0 : ℚ) ≤ Q)
              have h2 := mul_le_mul_of_nonneg_left hQ256 (by linarith : (0 : ℚ) ≤ 9 * K)
              linarith
            have hgap : 3 * K * Q + (d : ℚ) + 1 ≤ K * ((K / 10) * Q) := by linarith
            have h3Q : 3 * (m : ℚ) / ((L : ℚ) ^ 2) = 3 * Q := by dsimp only [Q]; ring
            have hsum3' : hpvPhi m₁ + hpvPhi m₂ ≤ hpvPhi m - (c : ℚ) / (L : ℚ) + 3 * Q := by
              rw [← h3Q]; exact hsum3
            have hsumK : K * (hpvPhi m₁ + hpvPhi m₂) ≤
                K * (hpvPhi m - (c : ℚ) / (L : ℚ) + 3 * Q) :=
              mul_le_mul_of_nonneg_left hsum3' hKnn
            have hKc : K * ((K / 10) * Q) ≤ K * ((c : ℚ) / (L : ℚ)) :=
              mul_le_mul_of_nonneg_left (le_of_lt hcdiv) hKnn
            have hbd : (tr.maxPebbles : ℚ) ≤ (128 * d : ℚ) * hpvPhi m + 1 := by
              change (tr.maxPebbles : ℚ) ≤ K * hpvPhi m + 1
              linarith
            exact ⟨hvEq ▸ tr, by rw [maxPebbles_eq_rec hvEq tr]; exact hbd⟩

/-- Explicit vertex-form constant `hpvVertexConst d = 256 * d^2 + 1`. -/
def hpvVertexConst (d : ℕ) : ℕ := 256 * d * d + 1

/-- **Flagship Hopcroft–Paul–Valiant (1977) Vertex-Form `O(n / log n)` Black-Pebble Upper Bound
(Rational Form):**
For every `d ≥ 2`, every `BoundedDAG n d` with `n ≥ 2`, and every vertex `v : Fin n`, there
exists a valid `PebbleTrace G v` with
`(tr.maxPebbles : ℚ) ≤ (hpvVertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ)`. -/
theorem hpv77_vertex_pebbling_ub_rat {n d : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n)
    (G : BoundedDAG n d) (v : Fin n) :
    ∃ tr : PebbleTrace G v,
      (tr.maxPebbles : ℚ) ≤ (hpvVertexConst d : ℚ) * (n : ℚ) / (Nat.log 2 n : ℚ) := by
  obtain ⟨tr, htr⟩ := hpv77_edge_pebbling_ub (by omega : 1 ≤ d) G.edgeCount G rfl v
  refine ⟨tr, ?_⟩
  have hconv := hpvPhi_edge_le_vertex hd G.edgeCount_le_mul
  have hL : hpvLog n = Nat.log 2 n := hpvLog_eq_log hn
  have hLpos : (0 : ℚ) < (Nat.log 2 n : ℚ) := by
    have : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by omega) (by simpa using hn)
    positivity
  have h1le : (1 : ℚ) ≤ (n : ℚ) / (Nat.log 2 n : ℚ) := by
    rw [le_div_iff₀ hLpos, one_mul]
    have hlt : Nat.log 2 n < n := Nat.log_lt_self 2 (by omega)
    exact_mod_cast (Nat.le_of_lt hlt)
  have hphiEq : hpvPhi n = (n : ℚ) / (Nat.log 2 n : ℚ) := by unfold hpvPhi; rw [hL]
  rw [hphiEq] at hconv
  unfold hpvVertexConst
  push_cast
  have hring : (128 * (d : ℚ)) * ((2 * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ))) =
      (256 * (d : ℚ) * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ)) := by ring
  have hring2 : (256 * (d : ℚ) * (d : ℚ) + 1) * (n : ℚ) / (Nat.log 2 n : ℚ) =
      (256 * (d : ℚ) * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ)) + (n : ℚ) / (Nat.log 2 n : ℚ) := by
    ring
  rw [hring2]
  have hdnn : (0 : ℚ) ≤ 128 * (d : ℚ) := by positivity
  have hmul : (128 * (d : ℚ)) * hpvPhi G.edgeCount ≤
      (128 * (d : ℚ)) * ((2 * (d : ℚ)) * ((n : ℚ) / (Nat.log 2 n : ℚ))) :=
    mul_le_mul_of_nonneg_left hconv hdnn
  linarith

/-- **Integer-Division Form of the HPV77 `O(n / log n)` Black-Pebble Upper Bound (All `n`):**
For every `d ≥ 2`, every `BoundedDAG n d`, and every vertex `v : Fin n`, there exists a valid
`PebbleTrace G v` with `tr.maxPebbles ≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1)`. -/
theorem hpv77_vertex_pebbling_ub {n d : ℕ} (hd : 2 ≤ d) (G : BoundedDAG n d) (v : Fin n) :
    ∃ tr : PebbleTrace G v,
      tr.maxPebbles ≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1) := by
  by_cases hn : 2 ≤ n
  · obtain ⟨tr, htr⟩ := hpv77_vertex_pebbling_ub_rat hd hn G v
    refine ⟨tr, ?_⟩
    set L := Nat.log 2 n
    have hL1 : max 1 L = L := hpvLog_eq_log hn
    rw [hL1]
    have hLpos : 0 < L := by
      have : 1 ≤ L := Nat.le_log_of_pow_le (b := 2) (by omega) (show 2 ^ 1 ≤ n by simpa using hn)
      omega
    have hdiv : n < L * (n / L + 1) := by
      have hdm := Nat.div_add_mod n L
      have hmod := Nat.mod_lt n hLpos
      rw [Nat.mul_add, Nat.mul_one]; omega
    have hLposq : (0 : ℚ) < (L : ℚ) := by positivity
    have hdivq : (n : ℚ) / (L : ℚ) ≤ ((n / L + 1 : ℕ) : ℚ) := by
      rw [div_le_iff₀ hLposq]
      have hq : (n : ℚ) ≤ ((L * (n / L + 1) : ℕ) : ℚ) := by exact_mod_cast (Nat.le_of_lt hdiv)
      push_cast at hq ⊢
      linarith
    have hbound : (tr.maxPebbles : ℚ) ≤ ((hpvVertexConst d * (n / L + 1) : ℕ) : ℚ) := by
      push_cast
      have hCnn : (0 : ℚ) ≤ (hpvVertexConst d : ℚ) := by positivity
      calc (tr.maxPebbles : ℚ)
          ≤ (hpvVertexConst d : ℚ) * (n : ℚ) / (L : ℚ) := htr
        _ = (hpvVertexConst d : ℚ) * ((n : ℚ) / (L : ℚ)) := by ring
        _ ≤ (hpvVertexConst d : ℚ) * (((n / L : ℕ) : ℚ) + 1) := by
            have := mul_le_mul_of_nonneg_left hdivq hCnn
            simpa using this
    exact_mod_cast hbound
  · have hn1 : n = 1 := by have := v.isLt; omega
    subst hn1
    have hpreds : G.preds v = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro u hu
      have := G.acyclic v u hu
      omega
    refine ⟨⟨[.place v], ⟨by simp [validMove, hpreds], trivial⟩, by simp [runMoves, applyMove]⟩, ?_⟩
    unfold PebbleTrace.maxPebbles hpvVertexConst
    simp only [peakPebbles, applyMove, Finset.card_empty]
    have hcard : (insert v (∅ : Finset (Fin 1))).card ≤ 1 := by
      simp
    have : 1 ≤ (256 * d * d + 1) * (1 / max 1 (Nat.log 2 1) + 1) :=
      Nat.mul_pos (by omega) (Nat.succ_pos _)
    omega

/-- **Multi-Output Corollary:** Every `BoundedDAG n d` (`d ≥ 2`) admits a valid move sequence
from `∅` to `∅` that visits (pebbles) every vertex `v ∈ targets` at some intermediate prefix
while maintaining peak pebble usage `≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1)`. -/
theorem hpv77_pebble_all_outputs {n d : ℕ} (hd : 2 ≤ d) (G : BoundedDAG n d) :
    ∀ targets : List (Fin n),
      ∃ ms : List (PebbleMove n),
        validMoves G ∅ ms ∧ runMoves ∅ ms = ∅ ∧
        (∀ v ∈ targets, ∃ t ≤ ms.length, v ∈ runMoves ∅ (ms.take t)) ∧
        peakPebbles ∅ ms ≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1) := by
  intro targets
  induction targets with
  | nil =>
    exact ⟨[], trivial, rfl, fun _ h => by simp at h, Nat.zero_le _⟩
  | cons v vs ih =>
    obtain ⟨ms₀, hval₀, hrun₀, Hvis₀, hpk₀⟩ := ih
    obtain ⟨trv, htrv⟩ := hpv77_vertex_pebbling_ub hd G v
    let ms := ms₀ ++ trv.moves ++ [.remove v]
    have hval : validMoves G ∅ ms := by
      rw [validMoves_append, validMoves_append]
      exact ⟨⟨hval₀, by rw [hrun₀]; exact trv.valid⟩, ⟨trivial, trivial⟩⟩
    have hrun : runMoves ∅ ms = ∅ := by
      rw [runMoves_append, runMoves_append, hrun₀, trv.final_eq]
      simp [runMoves, applyMove]
    have Hvis : ∀ w ∈ v :: vs, ∃ t ≤ ms.length, w ∈ runMoves ∅ (ms.take t) := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hvs
      · refine ⟨ms₀.length + trv.moves.length, by simp [ms], ?_⟩
        have htake : ms.take (ms₀.length + trv.moves.length) = ms₀ ++ trv.moves := by
          dsimp only [ms]
          rw [List.take_left' (by simp)]
        rw [htake, runMoves_append, hrun₀, trv.final_eq]
        exact Finset.mem_singleton_self w
      · obtain ⟨t, ht, hwmem⟩ := Hvis₀ w hvs
        refine ⟨t, by simp [ms]; omega, ?_⟩
        have htake : ms.take t = ms₀.take t := by
          dsimp only [ms]
          rw [List.append_assoc, List.take_append_of_le_length ht]
        rw [htake]
        exact hwmem
    have hpk : peakPebbles ∅ ms ≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1) := by
      rw [peakPebbles_append, peakPebbles_append, runMoves_append, hrun₀, trv.final_eq]
      have hp3 : peakPebbles {v} [.remove v] = 1 := by simp [peakPebbles, applyMove]
      have h1le : 1 ≤ hpvVertexConst d * (n / max 1 (Nat.log 2 n) + 1) := by
        have hpos : 1 ≤ hpvVertexConst d := by unfold hpvVertexConst; omega
        exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _) |> le_trans hpos
      rw [hp3]
      exact max_le (max_le hpk₀ htrv) h1le
    exact ⟨ms, hval, hrun, Hvis, hpk⟩

/-- Recursive call-stack depth bound for the `3/4`-shrinking HPV77 topological-cut recursion:
any recursion where each recursive call shrinks `m` to `m' ≤ 3 * m / 4` has depth at most
`3 * Nat.log 2 (m + 1) + 1` (since `(4 / 3)^3 > 2`). -/
def hpvRecursionDepth : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    have : 3 * (m + 1) / 4 < m + 1 := by omega
    1 + hpvRecursionDepth (3 * (m + 1) / 4)

/-- Quantitative `O(log m)` bound on `hpvRecursionDepth`: for all `m`,
`hpvRecursionDepth m ≤ 3 * Nat.log 2 (m + 1) + 1`. -/
theorem hpvRecursionDepth_le : ∀ m : ℕ, hpvRecursionDepth m ≤ 3 * Nat.log 2 (m + 1) + 1 := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [hpvRecursionDepth]
    | succ m =>
      by_cases hsm : m + 1 < 4
      · rcases m with _ | _ | _ | m
        · have hlog1 : Nat.log 2 2 = 1 := by decide
          have hdep1 : hpvRecursionDepth 1 = 1 := by
            unfold hpvRecursionDepth; simp [hpvRecursionDepth]
          change hpvRecursionDepth 1 ≤ 3 * Nat.log 2 2 + 1
          rw [hdep1, hlog1]
          omega
        · have hlog2 : Nat.log 2 3 = 1 := by decide
          have hdep2 : hpvRecursionDepth 2 = 2 := by
            unfold hpvRecursionDepth; unfold hpvRecursionDepth; simp [hpvRecursionDepth]
          change hpvRecursionDepth 2 ≤ 3 * Nat.log 2 3 + 1
          rw [hdep2, hlog2]
          omega
        · have hlog3 : Nat.log 2 4 = 2 := by decide
          have hdep3 : hpvRecursionDepth 3 = 3 := by
            unfold hpvRecursionDepth; unfold hpvRecursionDepth; unfold hpvRecursionDepth
            simp [hpvRecursionDepth]
          change hpvRecursionDepth 3 ≤ 3 * Nat.log 2 4 + 1
          rw [hdep3, hlog3]
          omega
        · omega
      · -- Three steps shrink `M = m + 1` by `(3/4)^3 = 27/64 < 1/2`, dropping `Nat.log 2 (M + 1)` by ≥ 1.
        set M := m + 1
        set a := 3 * M / 4
        set b := 3 * a / 4
        set c := 3 * b / 4
        have ha_lt : a < M := by omega
        have hb_lt : b < a := by omega
        have hc_lt : c < b := by omega
        have hMpos : 1 ≤ M := by omega
        have hapos : 1 ≤ a := by omega
        have hbpos : 1 ≤ b := by omega
        have hstep1 : hpvRecursionDepth M = 1 + hpvRecursionDepth a := by
          conv_lhs => unfold hpvRecursionDepth
        have hstep2 : hpvRecursionDepth a = 1 + hpvRecursionDepth b := by
          have haEq : a = (a - 1) + 1 := (Nat.sub_add_cancel hapos).symm
          conv_lhs => rw [haEq]; unfold hpvRecursionDepth
          simp only [← haEq]
          rfl
        have hstep3 : hpvRecursionDepth b = 1 + hpvRecursionDepth c := by
          have hbEq : b = (b - 1) + 1 := (Nat.sub_add_cancel hbpos).symm
          conv_lhs => rw [hbEq]; unfold hpvRecursionDepth
          simp only [← hbEq]
          rfl
        have hih := ih c (by omega)
        have hhalf : 2 * (c + 1) ≤ M + 1 := by omega
        have hlog : Nat.log 2 (c + 1) + 1 ≤ Nat.log 2 (M + 1) := by
          have h1 : 2 ^ (Nat.log 2 (c + 1) + 1) ≤ M + 1 := by
            rw [Nat.pow_succ, Nat.mul_comm]
            exact le_trans (Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (Nat.succ_ne_zero c))) hhalf
          exact Nat.le_log_of_pow_le (by omega) h1
        omega

end PNP.HPV77SublinearPebbleStrategyCore
