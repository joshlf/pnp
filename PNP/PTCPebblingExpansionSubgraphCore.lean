/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SuperconcentratorGraphCore

/-!
# Paul–Tarjan–Celoni Recursive Hard-Pebbling DAGs and Interval Accounting

This module constructs the Paul–Tarjan–Celoni (1976/1977) / Gilbert–Tarjan (1978) recursive
hard-to-pebble fan-in-2 DAG family `ptcGraph i`, converts arbitrary fan-in-2 `IODAG`s into
single-sink `PebDAG`s (`iodagToPebDAG`), and proves the inductive black-pebbling interval
accounting theorem (`ptc_interval_lemma`) underlying the `Ω(n / log n)` space lower bound:

1. **Recursive Superconcentrator Stack `ptcGraph i` (`Section 1`):**
   - Base scale `ptcK = 200`, scale parameters `ptcM i = 2 ^ i` and `ptcN i = 200 * 2 ^ i`.
   - `ptcGraph 0 := completeBipIODAG 200` (binarized `K_{200, 200}` of size `40,200`).
   - `ptcGraph (i + 1) := ptcStep (ptcGraph i)` composes four vertex-disjoint blocks:
     `SC_bot = valiantSC (2 * m)`, two copies `G₁, G₂` of `ptcGraph i` wired in series
     (`SC_bot.out[0..m) → G₁.inp`, `(G₁.out, SC_bot.out[m..2m)) → G₂.inp`), and
     `SC_top = valiantSC (2 * m)` (`(G₁.out, G₂.out) → SC_top.inp`).
   - Proves `(ptcGraph i).size ≤ 204800 * (i + 1) * 2 ^ i` (`ptcGraph_size_le`),
     `IsSuperconcentratorCut (ptcGraph i)` (`ptcGraph_isSuperconcentrator`), and disjoint
     `SubDAG` embeddings for all four blocks.
2. **Single-Sink `PebDAG` Embedding (`Section 2`):**
   - `iodagToPebDAG H hn pad : PebDAG` embeds any `H : IODAG n` (`1 ≤ n`) into a fan-in-2
     `PebDAG` with distinct parents (`distinct_parents`) by prepending a dummy source `0`,
     attaching a sink merge comb over all `n` outputs of `H`, and appending `pad` isolated
     source vertices.
   - Proves exact vertex count `1 + H.size + n + pad`, `SubDAG H (pebToIdxDAG (iodagToPebDAG ...))`,
     and that every `BlackPebTrace` pebbles all `n` outputs of `H` (`iodagToPebDAG_all_outputs_pebbled`).
3. **Interval-Partitioning and Main Inductive Pebble-Accounting Lemma (`Section 3`):**
   - `extend_ge_interval` (leftward extension of a high-pebble interval to a bounded left endpoint)
     and `split_three_intervals` (three-way disjoint partitioning at first and last low-pebble
     times).
   - `ptc_interval_lemma`: in any ambient `IdxDAG` containing `ptcGraph i`, if a black pebbling
     interval `[σ, τ]` has `≤ 3 * 2 ^ i` pebbles on `ptcGraph i` at both endpoints `σ` and `τ`
     and pebbles `≥ 80 * 2 ^ i` outputs of `ptcGraph i`, then there is a subinterval
     `[σ₀, τ₀] ⊆ [σ, τ]` throughout which `≥ 2 ^ i` pebbles remain on `ptcGraph i` and at least
     `180 * 2 ^ i` inputs of `ptcGraph i` are newly placed.

## References

- Wolfgang J. Paul, Robert Endre Tarjan, and James R. Celoni (1977), *Space bounds for a game on
  graphs*, Math. Systems Theory 10(1), 239–251 (`doi:10.1007/bf01683275`; STOC 1976, pp. 149–163,
  `doi:10.1145/800113.803643`).
- John R. Gilbert and Robert Endre Tarjan (1978), *Variations of a pebble game on graphs*,
  Technical Report STAN-CS-78-661, Stanford University.
- Jakob Nordström (2015), *New wine into old wineskins: a survey of some pebbling classics with
  supplemental results*, Section 7.
-/

set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false

namespace PNP

namespace PTCPebblingExpansionSubgraphCore

open PNP.BSIWGraphPebblingHardDAGCore
open PNP.GalesiThapenGameUpperBoundsAndSearch
open PNP.SuperconcentratorGraphCore

/-! ## Section 1: The Paul–Tarjan–Celoni Recursive Graph `ptcGraph i` -/

/-- Base superconcentrator width constant `K = 200` for the PTC recursive family. -/
def ptcK : Nat := 200

/-- Pebble lower-bound scale `M(i) = 2 ^ i` at recursion level `i`. -/
def ptcM (i : Nat) : Nat := 2 ^ i

/-- Input/output width `N(i) = 200 * 2 ^ i` defined recursively so `ptcN (i + 1) = 2 * ptcN i`
definitionally. -/
def ptcN : Nat → Nat
  | 0 => ptcK
  | i + 1 => 2 * ptcN i

/-- Closed-form identity `ptcN i = 200 * 2 ^ i`. -/
theorem ptcN_eq (i : Nat) : ptcN i = 200 * 2 ^ i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp only [ptcN, ih, pow_succ]
      ring

/-- Every `ptcN i` is positive (`1 ≤ ptcN i`). -/
theorem ptcN_pos (i : Nat) : 1 ≤ ptcN i := by
  rw [ptcN_eq]
  have := Nat.one_le_two_pow (n := i)
  omega

/-- Predecessor function for the recursive PTC composition step `ptcStep G`, wiring four
vertex-disjoint blocks: `SC_bot = valiantSC (2 * m)`, two copies `G₁, G₂` of `G : IODAG m`,
and `SC_top = valiantSC (2 * m)`. -/
noncomputable def ptcStepPreds {m : Nat} (G : IODAG m) (v : Nat) : List Nat :=
  let SC := valiantSC (2 * m)
  let bS := SC.size
  let gS := G.size
  if v < bS then
    SC.preds v
  else if v < bS + gS then
    match findRecInp G (v - bS) with
    | some r => [SC.out ⟨r.val, by have := r.isLt; omega⟩]
    | none => (G.preds (v - bS)).map (fun u => bS + u)
  else if v < bS + 2 * gS then
    match findRecInp G (v - (bS + gS)) with
    | some r => [bS + G.out r, SC.out ⟨m + r.val, by have := r.isLt; omega⟩]
    | none => (G.preds (v - (bS + gS))).map (fun u => bS + gS + u)
  else if v < 2 * bS + 2 * gS then
    match findRecInp SC (v - (bS + 2 * gS)) with
    | some r =>
        if hr : r.val < m then
          [bS + G.out ⟨r.val, hr⟩]
        else
          [bS + gS + G.out ⟨r.val - m, by have := r.isLt; omega⟩]
    | none => (SC.preds (v - (bS + 2 * gS))).map (fun u => bS + 2 * gS + u)
  else []

/-- **Recursive PTC composition step (`ptcStep G`).**
Given `G : IODAG m`, produces `ptcStep G : IODAG (2 * m)` of size
`2 * (valiantSC (2 * m)).size + 2 * G.size` with layout:
- `[0, bS)`: `SC_bot = valiantSC (2 * m)`,
- `[bS, bS + gS)`: `G₁` (first copy of `G`), with `G₁.inp r` fed by `SC_bot.out r`,
- `[bS + gS, bS + 2 * gS)`: `G₂` (second copy of `G`), with `G₂.inp r` fed by both `G₁.out r`
  and `SC_bot.out (m + r)`,
- `[bS + 2 * gS, 2 * bS + 2 * gS)`: `SC_top = valiantSC (2 * m)`, with `SC_top.inp r` fed by
  `G₁.out r` (for `r < m`) and `G₂.out (r - m)` (for `m ≤ r < 2 * m`). -/
noncomputable def ptcStep {m : Nat} (G : IODAG m) : IODAG (2 * m) where
  size := 2 * (valiantSC (2 * m)).size + 2 * G.size
  preds := ptcStepPreds G
  pred_lt := by
    intro v hv u hu
    unfold ptcStepPreds at hu
    dsimp only at hu
    set SC := valiantSC (2 * m)
    set bS := SC.size
    set gS := G.size
    by_cases h1 : v < bS
    · simp only [h1, ↓reduceIte] at hu
      exact SC.pred_lt v h1 u hu
    by_cases h2 : v < bS + gS
    · simp only [h1, h2, ↓reduceIte] at hu
      cases hf : findRecInp G (v - bS) with
      | some r =>
          rw [hf] at hu
          simp only [List.mem_singleton] at hu
          subst hu
          have := SC.out_lt ⟨r.val, by have := r.isLt; omega⟩
          omega
      | none =>
          rw [hf] at hu
          simp only [List.mem_map] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          have := G.pred_lt (v - bS) (by omega) u' hu'
          omega
    by_cases h3 : v < bS + 2 * gS
    · simp only [h1, h2, h3, ↓reduceIte] at hu
      cases hf : findRecInp G (v - (bS + gS)) with
      | some r =>
          rw [hf] at hu
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · have := G.out_lt r; omega
          · have := SC.out_lt ⟨m + r.val, by have := r.isLt; omega⟩; omega
      | none =>
          rw [hf] at hu
          simp only [List.mem_map] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          have := G.pred_lt (v - (bS + gS)) (by omega) u' hu'
          omega
    · simp only [h1, h2, h3, hv, ↓reduceIte] at hu
      cases hf : findRecInp SC (v - (bS + 2 * gS)) with
      | some r =>
          rw [hf] at hu
          by_cases hr : r.val < m
          · simp only [hr, ↓reduceDIte, List.mem_singleton] at hu
            subst hu
            have := G.out_lt ⟨r.val, hr⟩; omega
          · simp only [hr, ↓reduceDIte, List.mem_singleton] at hu
            subst hu
            have := G.out_lt ⟨r.val - m, by have := r.isLt; omega⟩; omega
      | none =>
          rw [hf] at hu
          simp only [List.mem_map] at hu
          obtain ⟨u', hu', rfl⟩ := hu
          have := SC.pred_lt (v - (bS + 2 * gS)) (by omega) u' hu'
          omega
  fanin_le := by
    intro v
    unfold ptcStepPreds
    dsimp only
    set SC := valiantSC (2 * m)
    set bS := SC.size
    set gS := G.size
    by_cases h1 : v < bS
    · simp only [h1, ↓reduceIte]; exact SC.fanin_le v
    by_cases h2 : v < bS + gS
    · simp only [h1, h2, ↓reduceIte]
      cases findRecInp G (v - bS) with
      | some r => simp
      | none => simp [G.fanin_le]
    by_cases h3 : v < bS + 2 * gS
    · simp only [h1, h2, h3, ↓reduceIte]
      cases findRecInp G (v - (bS + gS)) with
      | some r => simp
      | none => simp [G.fanin_le]
    by_cases h4 : v < 2 * bS + 2 * gS
    · simp only [h1, h2, h3, h4, ↓reduceIte]
      cases findRecInp SC (v - (bS + 2 * gS)) with
      | some r =>
          by_cases hr : r.val < m <;> simp [hr]
      | none => simp [SC.fanin_le]
    · simp [h1, h2, h3, h4]
  preds_nodup := by
    intro v
    unfold ptcStepPreds
    dsimp only
    set SC := valiantSC (2 * m)
    set bS := SC.size
    set gS := G.size
    by_cases h1 : v < bS
    · simp only [h1, ↓reduceIte]; exact SC.preds_nodup v
    by_cases h2 : v < bS + gS
    · simp only [h1, h2, ↓reduceIte]
      cases findRecInp G (v - bS) with
      | some r => simp
      | none => exact (G.preds_nodup _).map (fun _ _ h => by omega)
    by_cases h3 : v < bS + 2 * gS
    · simp only [h1, h2, h3, ↓reduceIte]
      cases findRecInp G (v - (bS + gS)) with
      | some r =>
          rw [List.nodup_cons]
          refine ⟨?_, List.nodup_singleton _⟩
          simp only [List.mem_singleton]
          have := SC.out_lt ⟨m + r.val, by have := r.isLt; omega⟩
          omega
      | none => exact (G.preds_nodup _).map (fun _ _ h => by omega)
    by_cases h4 : v < 2 * bS + 2 * gS
    · simp only [h1, h2, h3, h4, ↓reduceIte]
      cases findRecInp SC (v - (bS + 2 * gS)) with
      | some r =>
          by_cases hr : r.val < m <;> simp [hr]
      | none => exact (SC.preds_nodup _).map (fun _ _ h => by omega)
    · simp [h1, h2, h3, h4]
  inp := fun i => (valiantSC (2 * m)).inp i
  inp_lt := fun i => by have := (valiantSC (2 * m)).inp_lt i; omega
  inp_inj := (valiantSC (2 * m)).inp_inj
  inp_source := fun i => by
    unfold ptcStepPreds
    dsimp only
    have hi := (valiantSC (2 * m)).inp_lt i
    simp only [hi, ↓reduceIte]
    exact (valiantSC (2 * m)).inp_source i
  out := fun j => (valiantSC (2 * m)).size + 2 * G.size + (valiantSC (2 * m)).out j
  out_lt := fun j => by have := (valiantSC (2 * m)).out_lt j; omega
  out_inj := fun j₁ j₂ h => by
    dsimp only at h
    exact (valiantSC (2 * m)).out_inj (by omega)

/-- Subgraph embedding of the bottom superconcentrator `SC_bot` into `ptcStep G`. -/
noncomputable def ptcSubBot {m : Nat} (G : IODAG m) :
    SubDAG (valiantSC (2 * m)) (ptcStep G).toIdxDAG where
  map := fun v => v
  map_lt := fun v hv => by change v < 2 * (valiantSC (2 * m)).size + 2 * G.size; omega
  map_inj := fun _ _ _ _ h => h
  map_edge := fun v hv u hu => by
    change u ∈ ptcStepPreds G v
    unfold ptcStepPreds
    dsimp only
    simp only [hv, ↓reduceIte]
    exact hu

/-- Subgraph embedding of the first copy `G₁` into `ptcStep G`. -/
noncomputable def ptcSubG1 {m : Nat} (G : IODAG m) :
    SubDAG G (ptcStep G).toIdxDAG where
  map := fun v => (valiantSC (2 * m)).size + v
  map_lt := fun v hv => by
    change (valiantSC (2 * m)).size + v < 2 * (valiantSC (2 * m)).size + 2 * G.size; omega
  map_inj := fun _ _ _ _ h => by omega
  map_edge := fun v hv u hu => by
    change (valiantSC (2 * m)).size + u ∈ ptcStepPreds G ((valiantSC (2 * m)).size + v)
    unfold ptcStepPreds
    dsimp only
    set bS := (valiantSC (2 * m)).size
    have h1 : ¬ (bS + v < bS) := by omega
    have h2 : bS + v < bS + G.size := by omega
    simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
    cases hf : findRecInp G v with
    | some r =>
        have hrv := (findRecInp_eq_some_iff G v r).mp hf
        have hsrc := G.inp_source r
        rw [hrv] at hsrc
        rw [hsrc] at hu
        cases hu
    | none => exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-- Subgraph embedding of the second copy `G₂` into `ptcStep G`. -/
noncomputable def ptcSubG2 {m : Nat} (G : IODAG m) :
    SubDAG G (ptcStep G).toIdxDAG where
  map := fun v => (valiantSC (2 * m)).size + G.size + v
  map_lt := fun v hv => by
    change (valiantSC (2 * m)).size + G.size + v < 2 * (valiantSC (2 * m)).size + 2 * G.size
    omega
  map_inj := fun _ _ _ _ h => by omega
  map_edge := fun v hv u hu => by
    change (valiantSC (2 * m)).size + G.size + u ∈
      ptcStepPreds G ((valiantSC (2 * m)).size + G.size + v)
    unfold ptcStepPreds
    dsimp only
    set bS := (valiantSC (2 * m)).size
    have h1 : ¬ (bS + G.size + v < bS) := by omega
    have h2 : ¬ (bS + G.size + v < bS + G.size) := by omega
    have h3 : bS + G.size + v < bS + 2 * G.size := by omega
    simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
    cases hf : findRecInp G v with
    | some r =>
        have hrv := (findRecInp_eq_some_iff G v r).mp hf
        have hsrc := G.inp_source r
        rw [hrv] at hsrc
        rw [hsrc] at hu
        cases hu
    | none => exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-- Subgraph embedding of the top superconcentrator `SC_top` into `ptcStep G`. -/
noncomputable def ptcSubTop {m : Nat} (G : IODAG m) :
    SubDAG (valiantSC (2 * m)) (ptcStep G).toIdxDAG where
  map := fun v => (valiantSC (2 * m)).size + 2 * G.size + v
  map_lt := fun v hv => by
    change (valiantSC (2 * m)).size + 2 * G.size + v < 2 * (valiantSC (2 * m)).size + 2 * G.size
    omega
  map_inj := fun _ _ _ _ h => by omega
  map_edge := fun v hv u hu => by
    change (valiantSC (2 * m)).size + 2 * G.size + u ∈
      ptcStepPreds G ((valiantSC (2 * m)).size + 2 * G.size + v)
    unfold ptcStepPreds
    dsimp only
    set SC := valiantSC (2 * m)
    set bS := SC.size
    have h1 : ¬ (bS + 2 * G.size + v < bS) := by omega
    have h2 : ¬ (bS + 2 * G.size + v < bS + G.size) := by omega
    have h3 : ¬ (bS + 2 * G.size + v < bS + 2 * G.size) := by omega
    have h4 : bS + 2 * G.size + v < 2 * bS + 2 * G.size := by omega
    simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
    cases hf : findRecInp SC v with
    | some r =>
        have hrv := (findRecInp_eq_some_iff SC v r).mp hf
        have hsrc := SC.inp_source r
        rw [hrv] at hsrc
        rw [hsrc] at hu
        cases hu
    | none => exact List.mem_map.mpr ⟨u, hu, rfl⟩

/-- Wiring edge `SC_bot.out r → G₁.inp r` in `ptcStep G`. -/
theorem ptcStep_edge_bot_G1 {m : Nat} (G : IODAG m) (r : Fin m) :
    (ptcSubBot G).map ((valiantSC (2 * m)).out ⟨r.val, by have := r.isLt; omega⟩) ∈
      (ptcStep G).preds ((ptcSubG1 G).map (G.inp r)) := by
  change (valiantSC (2 * m)).out _ ∈ ptcStepPreds G ((valiantSC (2 * m)).size + G.inp r)
  unfold ptcStepPreds
  dsimp only
  set bS := (valiantSC (2 * m)).size
  have hrlt := G.inp_lt r
  have h1 : ¬ (bS + G.inp r < bS) := by omega
  have h2 : bS + G.inp r < bS + G.size := by omega
  simp only [h1, h2, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [(findRecInp_eq_some_iff G (G.inp r) r).mpr rfl]
  simp

/-- Wiring edge `G₁.out r → G₂.inp r` in `ptcStep G`. -/
theorem ptcStep_edge_G1_G2 {m : Nat} (G : IODAG m) (r : Fin m) :
    (ptcSubG1 G).map (G.out r) ∈ (ptcStep G).preds ((ptcSubG2 G).map (G.inp r)) := by
  change (valiantSC (2 * m)).size + G.out r ∈
    ptcStepPreds G ((valiantSC (2 * m)).size + G.size + G.inp r)
  unfold ptcStepPreds
  dsimp only
  set bS := (valiantSC (2 * m)).size
  have hrlt := G.inp_lt r
  have h1 : ¬ (bS + G.size + G.inp r < bS) := by omega
  have h2 : ¬ (bS + G.size + G.inp r < bS + G.size) := by omega
  have h3 : bS + G.size + G.inp r < bS + 2 * G.size := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [(findRecInp_eq_some_iff G (G.inp r) r).mpr rfl]
  simp

/-- Wiring edge `SC_bot.out (m + r) → G₂.inp r` in `ptcStep G`. -/
theorem ptcStep_edge_bot_G2 {m : Nat} (G : IODAG m) (r : Fin m) :
    (ptcSubBot G).map ((valiantSC (2 * m)).out ⟨m + r.val, by have := r.isLt; omega⟩) ∈
      (ptcStep G).preds ((ptcSubG2 G).map (G.inp r)) := by
  change (valiantSC (2 * m)).out _ ∈
    ptcStepPreds G ((valiantSC (2 * m)).size + G.size + G.inp r)
  unfold ptcStepPreds
  dsimp only
  set bS := (valiantSC (2 * m)).size
  have hrlt := G.inp_lt r
  have h1 : ¬ (bS + G.size + G.inp r < bS) := by omega
  have h2 : ¬ (bS + G.size + G.inp r < bS + G.size) := by omega
  have h3 : bS + G.size + G.inp r < bS + 2 * G.size := by omega
  simp only [h1, h2, h3, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [(findRecInp_eq_some_iff G (G.inp r) r).mpr rfl]
  simp

/-- Wiring edge `G₁.out r → SC_top.inp r` in `ptcStep G` (first half `r < m`). -/
theorem ptcStep_edge_G1_top {m : Nat} (G : IODAG m) (r : Fin m) :
    (ptcSubG1 G).map (G.out r) ∈
      (ptcStep G).preds ((ptcSubTop G).map ((valiantSC (2 * m)).inp ⟨r.val, by have := r.isLt; omega⟩)) := by
  let r' : Fin (2 * m) := ⟨r.val, by have := r.isLt; omega⟩
  change (valiantSC (2 * m)).size + G.out r ∈
    ptcStepPreds G ((valiantSC (2 * m)).size + 2 * G.size + (valiantSC (2 * m)).inp r')
  unfold ptcStepPreds
  dsimp only
  set SC := valiantSC (2 * m)
  set bS := SC.size
  have hrlt := SC.inp_lt r'
  have h1 : ¬ (bS + 2 * G.size + SC.inp r' < bS) := by omega
  have h2 : ¬ (bS + 2 * G.size + SC.inp r' < bS + G.size) := by omega
  have h3 : ¬ (bS + 2 * G.size + SC.inp r' < bS + 2 * G.size) := by omega
  have h4 : bS + 2 * G.size + SC.inp r' < 2 * bS + 2 * G.size := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [(findRecInp_eq_some_iff SC (SC.inp r') r').mpr rfl]
  simp [r', r.isLt]

/-- Wiring edge `G₂.out r → SC_top.inp (m + r)` in `ptcStep G` (second half). -/
theorem ptcStep_edge_G2_top {m : Nat} (G : IODAG m) (r : Fin m) :
    (ptcSubG2 G).map (G.out r) ∈
      (ptcStep G).preds ((ptcSubTop G).map
        ((valiantSC (2 * m)).inp ⟨m + r.val, by have := r.isLt; omega⟩)) := by
  let r' : Fin (2 * m) := ⟨m + r.val, by have := r.isLt; omega⟩
  change (valiantSC (2 * m)).size + G.size + G.out r ∈
    ptcStepPreds G ((valiantSC (2 * m)).size + 2 * G.size + (valiantSC (2 * m)).inp r')
  unfold ptcStepPreds
  dsimp only
  set SC := valiantSC (2 * m)
  set bS := SC.size
  have hrlt := SC.inp_lt r'
  have h1 : ¬ (bS + 2 * G.size + SC.inp r' < bS) := by omega
  have h2 : ¬ (bS + 2 * G.size + SC.inp r' < bS + G.size) := by omega
  have h3 : ¬ (bS + 2 * G.size + SC.inp r' < bS + 2 * G.size) := by omega
  have h4 : bS + 2 * G.size + SC.inp r' < 2 * bS + 2 * G.size := by omega
  simp only [h1, h2, h3, h4, ↓reduceIte, Nat.add_sub_cancel_left]
  rw [(findRecInp_eq_some_iff SC (SC.inp r') r').mpr rfl]
  have hnot : ¬ (r'.val < m) := by dsimp only [r']; omega
  simp only [hnot, ↓reduceDIte, List.mem_singleton]
  congr 1; congr 1; ext; dsimp only [r']; omega

/-- Pairwise disjointness of `G₁` and `G₂` vertex sets inside `ptcStep G`. -/
theorem ptcSubG1_disjoint_G2 {m : Nat} (G : IODAG m) :
    Disjoint (ptcSubG1 G).verts (ptcSubG2 G).verts := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  simp only [SubDAG.verts, ptcSubG1, ptcSubG2, Finset.mem_image, Finset.mem_range] at hv1 hv2
  obtain ⟨u₁, hu₁, rfl⟩ := hv1
  obtain ⟨u₂, hu₂, heq⟩ := hv2
  omega

/-- Vertex-set disjointness between `SC_bot`, `G₁`, `G₂`, and `SC_top` inside `ptcStep G`. -/
theorem ptcStep_blocks_disjoint {m : Nat} (G : IODAG m) :
    Disjoint (ptcSubBot G).verts (ptcSubG1 G).verts ∧
    Disjoint (ptcSubBot G).verts (ptcSubG2 G).verts ∧
    Disjoint (ptcSubBot G).verts (ptcSubTop G).verts ∧
    Disjoint (ptcSubG1 G).verts (ptcSubG2 G).verts ∧
    Disjoint (ptcSubG1 G).verts (ptcSubTop G).verts ∧
    Disjoint (ptcSubG2 G).verts (ptcSubTop G).verts := by
  refine ⟨?_, ?_, ?_, ptcSubG1_disjoint_G2 G, ?_, ?_⟩
  all_goals
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    simp only [SubDAG.verts, ptcSubBot, ptcSubG1, ptcSubG2, ptcSubTop, Finset.mem_image,
      Finset.mem_range] at hv1 hv2
    obtain ⟨u₁, hu₁, rfl⟩ := hv1
    obtain ⟨u₂, hu₂, heq⟩ := hv2
    omega

/-- **Superconcentrator preservation across `ptcStep`.**
If `G : IODAG m` satisfies `IsSuperconcentratorCut G`, then `ptcStep G : IODAG (2 * m)` satisfies
`IsSuperconcentratorCut (ptcStep G)`. -/
theorem ptcStep_isSuperconcentrator {m : Nat} (G : IODAG m) (hG : IsSuperconcentratorCut G) :
    IsSuperconcentratorCut (ptcStep G) := by
  classical
  intro A B S hsep
  set SC := valiantSC (2 * m)
  have hSC := valiantSC_isSuperconcentrator (2 * m)
  let φB := ptcSubBot G
  let φ1 := ptcSubG1 G
  let φ2 := ptcSubG2 G
  let φT := ptcSubTop G
  let SB := (Finset.range SC.size).filter (fun x => φB.map x ∈ S)
  let S1 := (Finset.range G.size).filter (fun x => φ1.map x ∈ S)
  let S2 := (Finset.range G.size).filter (fun x => φ2.map x ∈ S)
  let ST := (Finset.range SC.size).filter (fun x => φT.map x ∈ S)
  -- Helper: cardinality of pulled-back cut equals intersection with block vertices.
  have hcard_eq : ∀ {k : Nat} (H : IODAG k) (φ : SubDAG H (ptcStep G).toIdxDAG),
      ((Finset.range H.size).filter (fun x => φ.map x ∈ S)).card = (S ∩ φ.verts).card := by
    intro k H φ
    refine Finset.card_bij (fun x _ => φ.map x) ?_ ?_ ?_
    · intro x hx
      obtain ⟨hxlt, hxS⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_inter.mpr ⟨hxS, Finset.mem_image.mpr ⟨x, hxlt, rfl⟩⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      exact φ.map_inj x₁ x₂
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₁).1)
        (Finset.mem_range.mp (Finset.mem_filter.mp hx₂).1) heq
    · intro v hv
      obtain ⟨hvS, hvV⟩ := Finset.mem_inter.mp hv
      simp only [SubDAG.verts, Finset.mem_image] at hvV
      obtain ⟨x, hxlt, rfl⟩ := hvV
      exact ⟨x, Finset.mem_filter.mpr ⟨hxlt, hvS⟩, rfl⟩
  have hSB_eq : SB.card = (S ∩ φB.verts).card := hcard_eq SC φB
  have hS1_eq : S1.card = (S ∩ φ1.verts).card := hcard_eq G φ1
  have hS2_eq : S2.card = (S ∩ φ2.verts).card := hcard_eq G φ2
  have hST_eq : ST.card = (S ∩ φT.verts).card := hcard_eq SC φT
  obtain ⟨hdB1, hdB2, hdBT, hd12, hd1T, hd2T⟩ := ptcStep_blocks_disjoint G
  have hsum_le : SB.card + S1.card + S2.card + ST.card ≤ S.card := by
    rw [hSB_eq, hS1_eq, hS2_eq, hST_eq]
    have hd1 : Disjoint (S ∩ φB.verts) (S ∩ φ1.verts) :=
      hdB1.mono Finset.inter_subset_right Finset.inter_subset_right
    have hd2 : Disjoint (S ∩ φB.verts ∪ S ∩ φ1.verts) (S ∩ φ2.verts) :=
      Finset.disjoint_union_left.mpr
        ⟨hdB2.mono Finset.inter_subset_right Finset.inter_subset_right,
         hd12.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    have hd3 : Disjoint (S ∩ φB.verts ∪ S ∩ φ1.verts ∪ S ∩ φ2.verts) (S ∩ φT.verts) :=
      Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr
          ⟨hdBT.mono Finset.inter_subset_right Finset.inter_subset_right,
           hd1T.mono Finset.inter_subset_right Finset.inter_subset_right⟩,
         hd2T.mono Finset.inter_subset_right Finset.inter_subset_right⟩
    rw [← Finset.card_union_of_disjoint hd1, ← Finset.card_union_of_disjoint hd2,
      ← Finset.card_union_of_disjoint hd3]
    refine Finset.card_le_card ?_
    intro x hx
    simp only [Finset.mem_union, Finset.mem_inter] at hx
    rcases hx with ((h | h) | h) | h <;> exact h.1
  by_cases hSB_big : min A.card B.card ≤ SB.card
  · omega
  by_cases hST_big : min A.card B.card ≤ ST.card
  · omega
  -- Outputs of `SC_bot` reachable from `A` avoiding `SB`.
  let U : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun r => ∃ a ∈ A, ReachAvoiding SC.toIdxDAG SB (SC.inp a) (SC.out r))
  have hsep_bot : Separates SC.toIdxDAG (A.image SC.inp) ((Finset.univ \ U).image SC.out) SB := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨r, hr, rfl⟩ := hb
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, i, hi, hreach⟩)
  have hU_cut := hSC A (Finset.univ \ U) SB hsep_bot
  have hU_compl : (Finset.univ \ U).card + U.card = 2 * m := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)
  -- Inputs of `SC_top` that can reach `B` avoiding `ST`.
  let V : Finset (Fin (2 * m)) :=
    Finset.univ.filter (fun r => ∃ b ∈ B, ReachAvoiding SC.toIdxDAG ST (SC.inp r) (SC.out b))
  have hsep_top : Separates SC.toIdxDAG ((Finset.univ \ V).image SC.inp) (B.image SC.out) ST := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨r, hr, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    exact (Finset.mem_sdiff.mp hr).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ r, j, hj, hreach⟩)
  have hV_cut := hSC (Finset.univ \ V) B ST hsep_top
  have hV_compl : (Finset.univ \ V).card + V.card = 2 * m := by
    simpa using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  -- Split `U` and `V` into first half (`< m`) and second half (`≥ m`).
  let U1 : Finset (Fin m) := Finset.univ.filter (fun r => ⟨r.val, by have := r.isLt; omega⟩ ∈ U)
  let U2 : Finset (Fin m) := Finset.univ.filter (fun r => ⟨m + r.val, by have := r.isLt; omega⟩ ∈ U)
  let V1 : Finset (Fin m) := Finset.univ.filter (fun r => ⟨r.val, by have := r.isLt; omega⟩ ∈ V)
  let V2 : Finset (Fin m) := Finset.univ.filter (fun r => ⟨m + r.val, by have := r.isLt; omega⟩ ∈ V)
  have hsplit_half : ∀ W : Finset (Fin (2 * m)),
      (Finset.univ.filter (fun r : Fin m => ⟨r.val, by have := r.isLt; omega⟩ ∈ W)).card +
      (Finset.univ.filter (fun r : Fin m => ⟨m + r.val, by have := r.isLt; omega⟩ ∈ W)).card =
      W.card := by
    intro W
    have h1 : (Finset.univ.filter (fun r : Fin m => ⟨r.val, by have := r.isLt; omega⟩ ∈ W)).card =
        (W.filter (fun x : Fin (2 * m) => x.val < m)).card := by
      refine Finset.card_bij (fun r _ => ⟨r.val, by have := r.isLt; omega⟩) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, r.isLt⟩
      · intro r₁ _ r₂ _ h
        have hv : r₁.val = r₂.val := congrArg (fun x : Fin (2 * m) => x.val) h
        exact Fin.ext hv
      · intro x hx
        obtain ⟨hxW, hxm⟩ := Finset.mem_filter.mp hx
        exact ⟨⟨x.val, hxm⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxW⟩, by ext; rfl⟩
    have h2 : (Finset.univ.filter (fun r : Fin m => ⟨m + r.val, by have := r.isLt; omega⟩ ∈ W)).card =
        (W.filter (fun x : Fin (2 * m) => ¬ x.val < m)).card := by
      refine Finset.card_bij (fun r _ => ⟨m + r.val, by have := r.isLt; omega⟩) ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, by dsimp only; omega⟩
      · intro r₁ _ r₂ _ h
        have hv : m + r₁.val = m + r₂.val := congrArg Fin.val h
        exact Fin.ext (by omega)
      · intro x hx
        obtain ⟨hxW, hxm⟩ := Finset.mem_filter.mp hx
        refine ⟨⟨x.val - m, by have := x.isLt; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
        · convert hxW using 1; ext; dsimp only; omega
        · ext; dsimp only; omega
    rw [h1, h2, Finset.card_filter_add_card_filter_not]
  have hU_split : U1.card + U2.card = U.card := hsplit_half U
  have hV_split : V1.card + V2.card = V.card := hsplit_half V
  -- `S1` separates `U1` from `V1` in `G`, and `S2` separates `U2` from `V2` in `G`.
  have hsep1 : Separates G.toIdxDAG (U1.image G.inp) (V1.image G.out) S1 := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨r₁, hr₁, rfl⟩ := ha
    obtain ⟨r₂, hr₂, rfl⟩ := hb
    obtain ⟨_, i, hi, hbot⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).2
    obtain ⟨_, j, hj, htop⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).2
    have p1 := φB.reachAvoiding S hbot
    have p2 := φ1.reachAvoiding S hreach
    have p3 := φT.reachAvoiding S htop
    have e1 := ReachAvoiding.step p1 (φ1.map_lt _ (G.inp_lt r₁)) (ptcStep_edge_bot_G1 G r₁) p2.not_mem.1
    have e2 := ReachAvoiding.step (e1.trans p2)
      (φT.map_lt _ (SC.inp_lt ⟨r₂.val, by have := r₂.isLt; omega⟩)) (ptcStep_edge_G1_top G r₂)
      p3.not_mem.1
    exact hsep _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj) (e2.trans p3)
  have hsep2 : Separates G.toIdxDAG (U2.image G.inp) (V2.image G.out) S2 := by
    intro a ha b hb hreach
    simp only [Finset.mem_image] at ha hb
    obtain ⟨r₁, hr₁, rfl⟩ := ha
    obtain ⟨r₂, hr₂, rfl⟩ := hb
    obtain ⟨_, i, hi, hbot⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr₁).2
    obtain ⟨_, j, hj, htop⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr₂).2
    have p1 := φB.reachAvoiding S hbot
    have p2 := φ2.reachAvoiding S hreach
    have p3 := φT.reachAvoiding S htop
    have e1 := ReachAvoiding.step p1 (φ2.map_lt _ (G.inp_lt r₁)) (ptcStep_edge_bot_G2 G r₁) p2.not_mem.1
    have e2 := ReachAvoiding.step (e1.trans p2)
      (φT.map_lt _ (SC.inp_lt ⟨m + r₂.val, by have := r₂.isLt; omega⟩)) (ptcStep_edge_G2_top G r₂)
      p3.not_mem.1
    exact hsep _ (Finset.mem_image_of_mem _ hi) _ (Finset.mem_image_of_mem _ hj) (e2.trans p3)
  have hS1_ge := hG U1 V1 S1 hsep1
  have hS2_ge := hG U2 V2 S2 hsep2
  have hU1_le : U1.card ≤ m := by
    calc U1.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hU2_le : U2.card ≤ m := by
    calc U2.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hV1_le : V1.card ≤ m := by
    calc V1.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hV2_le : V2.card ≤ m := by
    calc V2.card ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = m := by simp
  have hA_le : A.card ≤ 2 * m := by
    calc A.card ≤ (Finset.univ : Finset (Fin (2 * m))).card :=
          Finset.card_le_card (Finset.subset_univ _)
      _ = 2 * m := by simp
  omega

/-- **Paul–Tarjan–Celoni / Gilbert–Tarjan recursive graph family `ptcGraph i : IODAG (ptcN i)`.**
Base case `i = 0` is `completeBipIODAG 200`; inductive step `i + 1` applies `ptcStep`. -/
noncomputable def ptcGraph : (i : Nat) → IODAG (ptcN i)
  | 0 => completeBipIODAG ptcK
  | i + 1 => ptcStep (ptcGraph i)

/-- Every `ptcGraph i` satisfies the `ptcN i`-superconcentrator cut property. -/
theorem ptcGraph_isSuperconcentrator : ∀ i : Nat, IsSuperconcentratorCut (ptcGraph i)
  | 0 => completeBipIODAG_isSuperconcentrator ptcK
  | i + 1 => ptcStep_isSuperconcentrator (ptcGraph i) (ptcGraph_isSuperconcentrator i)

/-- **Vertex count upper bound for `ptcGraph i`.**
For every `i : Nat`, `(ptcGraph i).size ≤ 204800 * (i + 1) * 2 ^ i`. -/
theorem ptcGraph_size_le : ∀ i : Nat, (ptcGraph i).size ≤ 204800 * (i + 1) * 2 ^ i
  | 0 => by
      change ptcK + ptcK * ptcK ≤ 204800 * 1 * 1
      unfold ptcK
      omega
  | i + 1 => by
      change 2 * (valiantSC (2 * ptcN i)).size + 2 * (ptcGraph i).size ≤
        204800 * (i + 2) * 2 ^ (i + 1)
      have hSC : (valiantSC (2 * ptcN i)).size ≤ 512 * (2 * (200 * 2 ^ i)) := by
        rw [← ptcN_eq i]
        exact valiantSC_size_le (2 * ptcN i)
      have ih := ptcGraph_size_le i
      have hpow : 2 ^ (i + 1) = 2 * 2 ^ i := by rw [pow_succ, mul_comm]
      rw [hpow]
      have hmul : 204800 * (i + 2) * (2 * 2 ^ i) =
          2 * (512 * (2 * (200 * 2 ^ i))) + 2 * (204800 * (i + 1) * 2 ^ i) := by ring
      omega

/-! ## Section 2: Embedding `IODAG` into Single-Sink Fan-in-2 `PebDAG` -/

/-- Total vertex count of `iodagToPebDAG H hn pad`: dummy source `0`, shifted `H`, sink merge
comb of length `n`, and `pad` isolated dummy sources. -/
def iodagPebVerts {n : Nat} (H : IODAG n) (pad : Nat) : Nat :=
  1 + H.size + n + pad

/-- Parent assignment for `iodagToPebDAG H hn pad`, ensuring fan-in `≤ 2` with strictly smaller
distinct parents (`distinct_parents`) at every internal vertex. -/
def iodagToPebParents {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat)
    (v : Fin (iodagPebVerts H pad)) :
    Option (Fin (iodagPebVerts H pad) × Fin (iodagPebVerts H pad)) :=
  if h0 : v.val = 0 then none
  else if hH : v.val < 1 + H.size then
    match H.preds (v.val - 1) with
    | [] => none
    | [u] =>
        if hu : u < v.val - 1 then
          some (⟨0, by unfold iodagPebVerts; omega⟩, ⟨u + 1, by unfold iodagPebVerts; omega⟩)
        else none
    | [u, w] =>
        if huw : u < v.val - 1 ∧ w < v.val - 1 ∧ u ≠ w then
          some (⟨u + 1, by unfold iodagPebVerts; omega⟩, ⟨w + 1, by unfold iodagPebVerts; omega⟩)
        else none
    | _ => none
  else if hS : v.val < 1 + H.size + n then
    let t := v.val - (1 + H.size)
    if ht0 : t = 0 then
      some (⟨0, by unfold iodagPebVerts; omega⟩,
            ⟨1 + H.out ⟨0, hn⟩, by have := H.out_lt ⟨0, hn⟩; unfold iodagPebVerts; omega⟩)
    else
      some (⟨1 + H.size + (t - 1), by unfold iodagPebVerts; omega⟩,
            ⟨1 + H.out ⟨t, by omega⟩, by have := H.out_lt ⟨t, by omega⟩; unfold iodagPebVerts; omega⟩)
  else none

/-- **Convert any `IODAG n` (`1 ≤ n`) plus `pad` isolated source vertices into a single-sink
fan-in-2 `PebDAG`.** -/
def iodagToPebDAG {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat) : PebDAG where
  numVerts := iodagPebVerts H pad
  hasVert := by unfold iodagPebVerts; omega
  sink := ⟨1 + H.size + (n - 1), by unfold iodagPebVerts; omega⟩
  parents := iodagToPebParents H hn pad
  acyclic := by
    intro v u w hp
    unfold iodagToPebParents at hp
    by_cases h0 : v.val = 0
    · simp [h0] at hp
    by_cases hH : v.val < 1 + H.size
    · simp only [h0, hH, ↓reduceDIte] at hp
      cases hpr : H.preds (v.val - 1) with
      | nil => rw [hpr] at hp; cases hp
      | cons a rest =>
          cases rest with
          | nil =>
              rw [hpr] at hp
              by_cases hu : a < v.val - 1
              · simp only [hu, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
                rcases hp with ⟨rfl, rfl⟩
                dsimp only
                exact ⟨by omega, by omega⟩
              · simp [hu] at hp
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  rw [hpr] at hp
                  dsimp only at hp
                  split_ifs at hp with huw
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  dsimp only
                  exact ⟨by omega, by omega⟩
              | cons _ _ => rw [hpr] at hp; cases hp
    by_cases hS : v.val < 1 + H.size + n
    · simp only [h0, hH, hS, ↓reduceDIte] at hp
      by_cases ht0 : v.val - (1 + H.size) = 0
      · simp only [ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have := H.out_lt ⟨0, hn⟩
        dsimp only
        exact ⟨by omega, by omega⟩
      · simp only [ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        have := H.out_lt ⟨v.val - (1 + H.size), by omega⟩
        dsimp only
        exact ⟨by omega, by omega⟩
    · simp [h0, hH, hS] at hp
  distinct_parents := by
    intro v u w hp
    unfold iodagToPebParents at hp
    by_cases h0 : v.val = 0
    · simp [h0] at hp
    by_cases hH : v.val < 1 + H.size
    · simp only [h0, hH, ↓reduceDIte] at hp
      cases hpr : H.preds (v.val - 1) with
      | nil => rw [hpr] at hp; cases hp
      | cons a rest =>
          cases rest with
          | nil =>
              rw [hpr] at hp
              by_cases hu : a < v.val - 1
              · simp only [hu, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
                rcases hp with ⟨rfl, rfl⟩
                intro heq
                have := congrArg Fin.val heq
                dsimp only at this; omega
              · simp [hu] at hp
          | cons b rest2 =>
              cases rest2 with
              | nil =>
                  rw [hpr] at hp
                  dsimp only at hp
                  split_ifs at hp with huw
                  simp only [Option.some.injEq, Prod.mk.injEq] at hp
                  rcases hp with ⟨rfl, rfl⟩
                  intro heq
                  have := congrArg Fin.val heq
                  dsimp only at this; omega
              | cons _ _ => rw [hpr] at hp; cases hp
    by_cases hS : v.val < 1 + H.size + n
    · simp only [h0, hH, hS, ↓reduceDIte] at hp
      by_cases ht0 : v.val - (1 + H.size) = 0
      · simp only [ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        intro heq
        have := congrArg Fin.val heq
        dsimp only at this; omega
      · simp only [ht0, ↓reduceDIte, Option.some.injEq, Prod.mk.injEq] at hp
        rcases hp with ⟨rfl, rfl⟩
        intro heq
        have hval := congrArg Fin.val heq
        have := H.out_lt ⟨v.val - (1 + H.size), by omega⟩
        dsimp only at hval; omega
    · simp [h0, hH, hS] at hp

/-- Canonical `SubDAG` embedding `v ↦ v + 1` of `H : IODAG n` into `pebToIdxDAG (iodagToPebDAG H hn pad)`. -/
def iodagToPebDAG_subDAG {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat) :
    SubDAG H (pebToIdxDAG (iodagToPebDAG H hn pad)) where
  map := fun v => v + 1
  map_lt := fun v hv => by change v + 1 < 1 + H.size + n + pad; omega
  map_inj := fun _ _ _ _ h => by omega
  map_edge := by
    intro v hv u hu
    change u + 1 ∈ pebPreds (iodagToPebDAG H hn pad) (v + 1)
    unfold pebPreds
    have hvlt : v + 1 < iodagPebVerts H pad := by
      unfold iodagPebVerts; omega
    simp only [iodagToPebDAG, hvlt, ↓reduceDIte, iodagToPebParents]
    have h0 : ¬ (v + 1 = 0) := by omega
    have hH : v + 1 < 1 + H.size := by omega
    simp only [h0, hH, ↓reduceDIte, Nat.add_sub_cancel]
    have hlen := H.fanin_le v
    have hnd := H.preds_nodup v
    cases hpr : H.preds v with
    | nil => rw [hpr] at hu; cases hu
    | cons a rest =>
        rw [hpr] at hu hlen hnd
        cases rest with
        | nil =>
            simp only [List.mem_singleton] at hu
            subst hu
            have ha : u < v := H.pred_lt v hv u (by rw [hpr]; exact List.mem_cons_self)
            simp only [ha, ↓reduceDIte]
            exact List.mem_cons_of_mem _ List.mem_cons_self
        | cons b rest2 =>
            cases rest2 with
            | nil =>
                have ha : a < v := H.pred_lt v hv a (by rw [hpr]; exact List.mem_cons_self)
                have hb : b < v := H.pred_lt v hv b
                  (by rw [hpr]; exact List.mem_cons_of_mem _ List.mem_cons_self)
                have hab : a ≠ b := by
                  rw [List.nodup_cons] at hnd
                  intro h; subst h; exact hnd.1 List.mem_cons_self
                have _huw : a < v ∧ b < v ∧ a ≠ b := ⟨ha, hb, hab⟩
                dsimp only
                split_ifs
                simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
                rcases hu with rfl | rfl <;> [exact Or.inl rfl; exact Or.inr rfl]
            | cons _ _ => simp at hlen

/-- In `pebToIdxDAG (iodagToPebDAG H hn pad)`, every shifted output `H.out j + 1` reaches the
designated sink avoiding `∅`. -/
theorem iodagToPebDAG_out_reach_sink {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat)
    (j : Fin n) :
    ReachAvoiding (pebToIdxDAG (iodagToPebDAG H hn pad)) ∅
      (H.out j + 1) (iodagToPebDAG H hn pad).sink.val := by
  let G := pebToIdxDAG (iodagToPebDAG H hn pad)
  have hstep_comb : ∀ (t : Nat) (ht : t < n),
      H.out ⟨t, ht⟩ + 1 ∈ G.preds (1 + H.size + t) := by
    intro t ht
    change _ ∈ pebPreds (iodagToPebDAG H hn pad) (1 + H.size + t)
    unfold pebPreds
    have hlt : 1 + H.size + t < iodagPebVerts H pad := by
      unfold iodagPebVerts; omega
    simp only [iodagToPebDAG, hlt, ↓reduceDIte, iodagToPebParents]
    have h0 : ¬ (1 + H.size + t = 0) := by omega
    have hH : ¬ (1 + H.size + t < 1 + H.size) := by omega
    have hS : 1 + H.size + t < 1 + H.size + n := by omega
    simp only [h0, hH, hS, ↓reduceDIte, Nat.add_sub_cancel_left]
    by_cases ht0 : t = 0
    · subst ht0; simp [Nat.add_comm]
    · simp only [ht0, ↓reduceDIte, List.mem_cons, List.not_mem_nil, or_false]; right; omega
  have hstep_chain : ∀ t : Nat, t + 1 < n →
      1 + H.size + t ∈ G.preds (1 + H.size + (t + 1)) := by
    intro t ht
    change _ ∈ pebPreds (iodagToPebDAG H hn pad) (1 + H.size + (t + 1))
    unfold pebPreds
    have hlt : 1 + H.size + (t + 1) < iodagPebVerts H pad := by
      unfold iodagPebVerts; omega
    simp only [iodagToPebDAG, hlt, ↓reduceDIte, iodagToPebParents]
    have h0 : ¬ (1 + H.size + (t + 1) = 0) := by omega
    have hH : ¬ (1 + H.size + (t + 1) < 1 + H.size) := by omega
    have hS : 1 + H.size + (t + 1) < 1 + H.size + n := by omega
    simp only [h0, hH, hS, ↓reduceDIte, Nat.add_sub_cancel_left]
    have ht0 : ¬ (t + 1 = 0) := by omega
    simp only [ht0, ↓reduceDIte, Nat.add_sub_cancel, List.mem_cons, List.not_mem_nil, or_false,
      true_or]
  have hreach_from : ∀ k, j.val ≤ k → k < n →
      ReachAvoiding G ∅ (H.out j + 1) (1 + H.size + k) := by
    intro k hjk hkn
    induction k with
    | zero =>
        have hj0 : j.val = 0 := by omega
        have hj' : j = ⟨0, hn⟩ := Fin.ext hj0
        subst hj'
        refine ReachAvoiding.step
          (ReachAvoiding.refl (by change H.out ⟨0, hn⟩ + 1 < 1 + H.size + n + pad
                                  have := H.out_lt ⟨0, hn⟩; omega) (by simp))
          (by change 1 + H.size + 0 < 1 + H.size + n + pad; omega)
          (hstep_comb 0 hn) (by simp)
    | succ k ih =>
        by_cases hjk' : j.val = k + 1
        · have hj' : j = ⟨k + 1, hkn⟩ := Fin.ext hjk'
          subst hj'
          refine ReachAvoiding.step
            (ReachAvoiding.refl (by change H.out ⟨k + 1, hkn⟩ + 1 < 1 + H.size + n + pad
                                    have := H.out_lt ⟨k + 1, hkn⟩; omega) (by simp))
            (by change 1 + H.size + (k + 1) < 1 + H.size + n + pad; omega)
            (hstep_comb (k + 1) hkn) (by simp)
        · exact ReachAvoiding.step (ih (by omega) (by omega))
            (by change 1 + H.size + (k + 1) < 1 + H.size + n + pad; omega)
            (hstep_chain k hkn) (by simp)
  exact hreach_from (n - 1) (by have := j.isLt; omega) (by omega)

/-- **Every black pebbling of `iodagToPebDAG H hn pad` pebbles all `n` outputs of `H`.** -/
theorem iodagToPebDAG_all_outputs_pebbled {n : Nat} (H : IODAG n) (hn : 1 ≤ n) (pad : Nat)
    {s : Nat} (tr : BlackPebTrace (iodagToPebDAG H hn pad) s) (j : Fin n) :
    PebbledIn (blackPebTrace_toPebSeq tr) 0 (blackPebTrace_toPebSeq tr).len
      ((iodagToPebDAG_subDAG H hn pad).map (H.out j)) := by
  let P := blackPebTrace_toPebSeq tr
  have hreach := iodagToPebDAG_out_reach_sink H hn pad j
  rw [← blackPebTrace_toPebSeq_init tr] at hreach
  have hsink : PebbledIn P 0 P.len (iodagToPebDAG H hn pad).sink.val :=
    ⟨P.len, Nat.zero_le _, le_rfl, blackPebTrace_toPebSeq_sink tr⟩
  obtain ⟨t, ht0, htlen, _, hmem⟩ := newlyPlacedIn_of_reachAvoiding le_rfl hreach hsink
  exact ⟨t + 1, by omega, by omega, hmem⟩

/-! ## Section 3: Interval-Partitioning Lemmas and Main PTC Inductive Theorem -/

/-- **Leftward extension of a high-pebble interval.**
Given `f : Nat → Nat` with step growth `f (t + 1) ≤ f t + 1`, an enclosing interval `[L, R]`
with `f L < T`, and a subinterval `[a, b] ⊆ [L, R]` where `T ≤ f t` throughout, there exists
`u` with `L < u ≤ a` such that `T ≤ f t` on `[u, b]` and `f u ≤ T`. -/
theorem extend_ge_interval (f : Nat → Nat) (len : Nat)
    (hstep : ∀ t, t < len → f (t + 1) ≤ f t + 1)
    {L a b T : Nat} (hLa : L ≤ a) (hab : a ≤ b) (hb : b ≤ len)
    (hL : f L < T) (hge : ∀ t, a ≤ t → t ≤ b → T ≤ f t) :
    ∃ u, L < u ∧ u ≤ a ∧ f u ≤ T ∧ ∀ t, u ≤ t → t ≤ b → T ≤ f t := by
  -- Induct on `d = a - L`.
  suffices h : ∀ d, ∀ a', L + d = a' → a' ≤ b →
      (∀ t, a' ≤ t → t ≤ b → T ≤ f t) →
      ∃ u, L < u ∧ u ≤ a' ∧ f u ≤ T ∧ ∀ t, u ≤ t → t ≤ b → T ≤ f t from
    h (a - L) a (by omega) hab hge
  intro d
  induction d with
  | zero =>
      intro a' ha' _ hge'
      simp only [Nat.add_zero] at ha'
      subst ha'
      have h1 := hge' L le_rfl (by omega)
      omega
  | succ d ih =>
      intro a' ha' ha'b hge'
      by_cases hprev : T ≤ f (L + d)
      · obtain ⟨u, hLu, hua, hfu, hall⟩ := ih (L + d) rfl (by omega) (fun t ht1 ht2 => by
          by_cases heq : t = L + d
          · subst heq; exact hprev
          · exact hge' t (by omega) ht2)
        exact ⟨u, hLu, by omega, hfu, hall⟩
      · refine ⟨a', by omega, le_rfl, ?_, hge'⟩
        have hst := hstep (L + d) (by omega)
        rw [show L + d + 1 = a' by omega] at hst
        omega

/-- **Three-way interval split at the first and last low-pebble times.**
Given `f : Nat → Nat`, `thresh : Nat`, and `a ≤ b`, either `thresh < f t` on all of `[a, b]`,
or there exist `a ≤ tL ≤ tR ≤ b` with `f tL ≤ thresh`, `f tR ≤ thresh`, `thresh < f t` on
`[a, tL)` and `thresh < f t` on `(tR, b]`. -/
theorem exists_first_last_le (f : Nat → Nat) (thresh : Nat) {a b : Nat} (_hab : a ≤ b) :
    (∀ t, a ≤ t → t ≤ b → thresh < f t) ∨
    ∃ tL tR, a ≤ tL ∧ tL ≤ tR ∧ tR ≤ b ∧ f tL ≤ thresh ∧ f tR ≤ thresh ∧
      (∀ t, a ≤ t → t < tL → thresh < f t) ∧
      (∀ t, tR < t → t ≤ b → thresh < f t) := by
  classical
  let S := (Finset.Icc a b).filter (fun t => f t ≤ thresh)
  by_cases hne : S.Nonempty
  · right
    let tL := S.min' hne
    let tR := S.max' hne
    have hLmem : tL ∈ S := Finset.min'_mem S hne
    have hRmem : tR ∈ S := Finset.max'_mem S hne
    obtain ⟨hL_icc, hL_le⟩ := Finset.mem_filter.mp hLmem
    obtain ⟨hR_icc, hR_le⟩ := Finset.mem_filter.mp hRmem
    obtain ⟨haL, hLb⟩ := Finset.mem_Icc.mp hL_icc
    obtain ⟨haR, hRb⟩ := Finset.mem_Icc.mp hR_icc
    refine ⟨tL, tR, haL, Finset.min'_le S tR hRmem, hRb, hL_le, hR_le, ?_, ?_⟩
    · intro t ht1 ht2
      by_contra hnot
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, by omega⟩, by omega⟩
      have := Finset.min'_le S t hmem
      omega
    · intro t ht1 ht2
      by_contra hnot
      have hmem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ht2⟩, by omega⟩
      have := Finset.le_max' S t hmem
      omega
  · left
    intro t ht1 ht2
    by_contra hnot
    exact hne ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, by omega⟩⟩

/-- **Three-way pigeonhole for pebbled vertices across `[a, tL - 1]`, `[tL, tR]`, and
`[tR + 1, b]`.** -/
theorem split_pebbled_three {G : IdxDAG} {α : Type} [DecidableEq α]
    (P : PebSeq G) (B : Finset α) (node : α → Nat)
    {a tL tR b c1 c2 c3 : Nat} (haL : a ≤ tL) (_hLR : tL ≤ tR) (hRb : tR ≤ b)
    (hB : ∀ x ∈ B, PebbledIn P a b (node x)) (hcard : c1 + c2 + c3 ≤ B.card) :
    (∃ B1 : Finset α, c1 ≤ B1.card ∧ a < tL ∧ ∀ x ∈ B1, PebbledIn P a (tL - 1) (node x)) ∨
    (∃ B2 : Finset α, c2 ≤ B2.card ∧ ∀ x ∈ B2, PebbledIn P tL tR (node x)) ∨
    (∃ B3 : Finset α, c3 ≤ B3.card ∧ tR < b ∧ ∀ x ∈ B3, PebbledIn P (tR + 1) b (node x)) := by
  classical
  let B1 := B.filter (fun x => ∃ t, a ≤ t ∧ t < tL ∧ node x ∈ P.cfg t)
  let B2 := B.filter (fun x => PebbledIn P tL tR (node x))
  let B3 := B.filter (fun x => ∃ t, tR < t ∧ t ≤ b ∧ node x ∈ P.cfg t)
  have hcov : B ⊆ B1 ∪ B2 ∪ B3 := by
    intro x hx
    obtain ⟨t, ht1, ht2, hm⟩ := hB x hx
    by_cases h1 : t < tL
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨hx, t, ht1, h1, hm⟩))
    · by_cases h2 : t ≤ tR
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hx, t, by omega, h2, hm⟩))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, t, by omega, ht2, hm⟩)
  have hsum : B.card ≤ B1.card + B2.card + B3.card := by
    calc B.card ≤ (B1 ∪ B2 ∪ B3).card := Finset.card_le_card hcov
      _ ≤ (B1 ∪ B2).card + B3.card := Finset.card_union_le _ _
      _ ≤ B1.card + B2.card + B3.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
  by_cases hc2 : c2 ≤ B2.card
  · exact Or.inr (Or.inl ⟨B2, hc2, fun x hx => (Finset.mem_filter.mp hx).2⟩)
  by_cases hc1 : c1 ≤ B1.card
  · by_cases hlt : a < tL
    · left
      refine ⟨B1, hc1, hlt, fun x hx => ?_⟩
      obtain ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨t, ht1, by omega, hm⟩
    · have hB1_empty : B1.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hx).2
        omega
      by_cases hc3 : c3 ≤ B3.card
      · by_cases hlt3 : tR < b
        · right; right
          refine ⟨B3, hc3, hlt3, fun x hx => ?_⟩
          obtain ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hx).2
          exact ⟨t, by omega, ht2, hm⟩
        · have hB3_empty : B3.card = 0 := by
            rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro x hx
            obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hx).2
            omega
          omega
      · omega
  · have hc3 : c3 ≤ B3.card := by omega
    by_cases hlt3 : tR < b
    · right; right
      refine ⟨B3, hc3, hlt3, fun x hx => ?_⟩
      obtain ⟨t, ht1, ht2, hm⟩ := (Finset.mem_filter.mp hx).2
      exact ⟨t, by omega, ht2, hm⟩
    · have hB3_empty : B3.card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨t, ht1, ht2, _⟩ := (Finset.mem_filter.mp hx).2
        omega
      omega

/-- Every vertex in `completeBipComb n j` (`n ≥ 1`) has at least one predecessor inside
`completeBipIODAG n`. -/
private theorem completeBipComb_has_pred {n : Nat} (hn : 1 ≤ n) (j : Fin n) {v : Nat}
    (hv : v ∈ completeBipComb n j) :
    ∃ u, u < (completeBipIODAG n).size ∧ u ∈ (completeBipIODAG n).preds v := by
  simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  have hbase_le : n + j.val * n + n ≤ n + n * n := by
    have hj1 : j.val + 1 ≤ n := j.isLt
    have hmul : (j.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n hj1
    have h1 : (j.val + 1) * n = j.val * n + n := by ring
    omega
  have hpr : (completeBipIODAG n).preds (n + j.val * n + t) =
      combPreds (n + j.val * n) (List.range n) t := by
    unfold completeBipIODAG
    dsimp only
    have h1 : ¬ (n + j.val * n + t < n) := by omega
    have h2 : n + j.val * n + t < n + n * n := by omega
    simp only [h1, h2, ↓reduceIte]
    have hsub : n + j.val * n + t - n = j.val * n + t := by omega
    rw [hsub]
    have hdiv : (j.val * n + t) / n = j.val := by
      rw [Nat.mul_comm, Nat.mul_add_div hn, Nat.div_eq_of_lt ht, Nat.add_zero]
    have hmod : (j.val * n + t) % n = t := by
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]
    rw [hdiv, hmod]
  rw [hpr]
  unfold combPreds
  have hlen : t < (List.range n).length := by simp [ht]
  simp only [hlen, ↓reduceDIte]
  by_cases ht0 : t = 0
  · subst ht0
    simp only [↓reduceIte, List.getElem_range, List.mem_singleton]
    exact ⟨0, by change 0 < n + n * n; omega, rfl⟩
  · simp only [ht0, ↓reduceIte, List.getElem_range, List.mem_cons, List.not_mem_nil, or_false]
    exact ⟨t, by change t < n + n * n; omega, Or.inr rfl⟩

/-- **Base case (`i = 0`) of the Paul–Tarjan–Celoni interval-accounting lemma.** -/
theorem ptc_interval_lemma_zero {G : IdxDAG} (φ : SubDAG (ptcGraph 0) G) (P : PebSeq G)
    {σ τ : Nat} (_hστ : σ ≤ τ) (hτ : τ ≤ P.len) (B : Finset (Fin (ptcN 0)))
    (hpebσ : (P.cfg σ ∩ φ.verts).card ≤ 3 * ptcM 0)
    (hBcard : 80 * ptcM 0 ≤ B.card)
    (hB : ∀ j ∈ B, PebbledIn P σ τ (φ.map ((ptcGraph 0).out j))) :
    ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN 0)),
      σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
      (∀ t, σ₀ ≤ t → t ≤ τ₀ → ptcM 0 ≤ (P.cfg t ∩ φ.verts).card) ∧
      180 * ptcM 0 ≤ A.card ∧
      ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph 0).inp r)) := by
  classical
  change (P.cfg σ ∩ φ.verts).card ≤ 3 * 1 at hpebσ
  change 80 * 1 ≤ B.card at hBcard
  -- Pick an output `j ∈ B` whose private merge comb image is disjoint from `P.cfg σ`.
  let combImg (j : Fin ptcK) : Finset Nat := (completeBipComb ptcK j).image φ.map
  have hcomb_sub : ∀ j : Fin ptcK, combImg j ⊆ φ.verts := by
    intro j x hx
    simp only [combImg, completeBipComb, Finset.mem_image, Finset.mem_range] at hx
    obtain ⟨v, ⟨t, ht, rfl⟩, rfl⟩ := hx
    simp only [SubDAG.verts, Finset.mem_image, Finset.mem_range]
    refine ⟨ptcK + j.val * ptcK + t, ?_, rfl⟩
    change ptcK + j.val * ptcK + t < ptcK + ptcK * ptcK
    have hj1 : j.val + 1 ≤ ptcK := j.isLt
    have hmul : (j.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj1
    have h1 : (j.val + 1) * ptcK = j.val * ptcK + ptcK := by ring
    omega
  have hcomb_disj : ∀ j₁ ∈ B, ∀ j₂ ∈ B, j₁ ≠ j₂ → Disjoint (combImg j₁) (combImg j₂) := by
    intro j₁ _ j₂ _ hne
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [combImg, Finset.mem_image] at hx1 hx2
    obtain ⟨v₁, hv₁, rfl⟩ := hx1
    obtain ⟨v₂, hv₂, heq⟩ := hx2
    have hlt1 : v₁ < (ptcGraph 0).size := by
      simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv₁
      obtain ⟨t, ht, rfl⟩ := hv₁
      change ptcK + j₁.val * ptcK + t < ptcK + ptcK * ptcK
      have hj1 : j₁.val + 1 ≤ ptcK := j₁.isLt
      have hmul : (j₁.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj1
      have h1 : (j₁.val + 1) * ptcK = j₁.val * ptcK + ptcK := by ring
      omega
    have hlt2 : v₂ < (ptcGraph 0).size := by
      simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hv₂
      obtain ⟨t, ht, rfl⟩ := hv₂
      change ptcK + j₂.val * ptcK + t < ptcK + ptcK * ptcK
      have hj2 : j₂.val + 1 ≤ ptcK := j₂.isLt
      have hmul : (j₂.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj2
      have h1 : (j₂.val + 1) * ptcK = j₂.val * ptcK + ptcK := by ring
      omega
    have hv_eq : v₁ = v₂ := φ.map_inj v₁ v₂ hlt1 hlt2 heq.symm
    subst hv_eq
    exact Finset.disjoint_left.mp (completeBipComb_disjoint ptcK hne) hv₁ hv₂
  have hex_j : ∃ j ∈ B, Disjoint (P.cfg σ) (combImg j) := by
    by_contra hall
    push Not at hall
    have hhit : ∀ j ∈ B, (P.cfg σ ∩ combImg j).Nonempty := by
      intro j hj
      have hnd := hall j hj
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨x, hx1, hx2⟩ := hnd
      exact ⟨x, Finset.mem_inter.mpr ⟨hx1, hx2⟩⟩
    have hge := card_inter_biUnion_ge_of_disjoint B combImg (P.cfg σ) hcomb_disj hhit
    have hsub : P.cfg σ ∩ B.biUnion combImg ⊆ P.cfg σ ∩ φ.verts := by
      apply Finset.inter_subset_inter_left
      intro x hx
      obtain ⟨j, _, hxj⟩ := Finset.mem_biUnion.mp hx
      exact hcomb_sub j hxj
    have hle := Finset.card_le_card hsub
    omega
  obtain ⟨j, hjB, hjDisj⟩ := hex_j
  obtain ⟨τ₀, hστ₀, hτ₀τ, hjMem⟩ := hB j hjB
  -- Helper: from any `σ₀ ∈ [σ, τ₀]` where `combImg j` is disjoint from `P.cfg σ₀` and
  -- `(P.cfg σ₀ ∩ φ.verts).card ≤ 3`, at least `180` inputs are newly placed in `[σ₀, τ₀)`.
  have hfinish : ∀ σ₀, σ ≤ σ₀ → σ₀ ≤ τ₀ →
      (∀ t, σ₀ ≤ t → t ≤ τ₀ → 1 ≤ (P.cfg t ∩ φ.verts).card) →
      (P.cfg σ₀ ∩ φ.verts).card ≤ 3 → Disjoint (P.cfg σ₀) (combImg j) →
      ∃ A : Finset (Fin (ptcN 0)), 180 ≤ A.card ∧
        ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph 0).inp r)) := by
    intro σ₀ _ hσ₀τ₀ _ hpeb₀ hdisj₀
    let A : Finset (Fin (ptcN 0)) :=
      Finset.univ.filter (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∉ P.cfg σ₀)
    have hA_card : 180 ≤ A.card := by
      let Abad : Finset (Fin (ptcN 0)) :=
        Finset.univ.filter (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∈ P.cfg σ₀)
      have hsplit : A.card + Abad.card = 200 := by
        have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (ptcN 0))))
          (p := fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r) ∉ P.cfg σ₀)
        have h' : Finset.univ.filter
            (fun r : Fin (ptcN 0) => ¬ φ.map ((ptcGraph 0).inp r) ∉ P.cfg σ₀) = Abad := by
          ext r
          simp only [Abad, Finset.mem_filter, Finset.mem_univ, true_and, not_not]
        rw [h'] at h
        have huniv : (Finset.univ : Finset (Fin (ptcN 0))).card = 200 := by
          rw [Finset.card_univ, Fintype.card_fin]; rfl
        exact h.trans huniv
      have hbad_le : Abad.card ≤ (P.cfg σ₀ ∩ φ.verts).card := by
        have hsub : Abad.image (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) ⊆
            P.cfg σ₀ ∩ φ.verts := by
          intro x hx
          obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_inter.mpr ⟨(Finset.mem_filter.mp hr).2,
            Finset.mem_image.mpr ⟨(ptcGraph 0).inp r, Finset.mem_range.mpr ((ptcGraph 0).inp_lt r), rfl⟩⟩
        have hinj : Function.Injective (fun r : Fin (ptcN 0) => φ.map ((ptcGraph 0).inp r)) := by
          intro r₁ r₂ heq
          exact (ptcGraph 0).inp_inj
            (φ.map_inj _ _ ((ptcGraph 0).inp_lt r₁) ((ptcGraph 0).inp_lt r₂) heq)
        have hle := Finset.card_le_card hsub
        rw [Finset.card_image_of_injective _ hinj] at hle
        exact hle
      omega
    refine ⟨A, hA_card, fun r hr => ?_⟩
    have hrS : φ.map ((ptcGraph 0).inp r) ∉ P.cfg σ₀ := (Finset.mem_filter.mp hr).2
    let S_pre := (Finset.range (ptcGraph 0).size).filter (fun x => φ.map x ∈ P.cfg σ₀)
    have hr_pre : (completeBipIODAG ptcK).inp r ∉ S_pre := by
      intro hm; exact hrS (Finset.mem_filter.mp hm).2
    have hcomb_pre : Disjoint S_pre (completeBipComb ptcK j) := by
      rw [Finset.disjoint_left]
      intro v hvS hvC
      exact Finset.disjoint_left.mp hdisj₀ (Finset.mem_filter.mp hvS).2
        (Finset.mem_image_of_mem _ hvC)
    have hreach0 := completeBip_reachAvoiding ptcK S_pre r j hr_pre hcomb_pre
    have hreach := φ.reachAvoiding (P.cfg σ₀) hreach0
    exact newlyPlacedIn_of_reachAvoiding (by omega) hreach ⟨τ₀, hσ₀τ₀, le_rfl, hjMem⟩
  -- Split on whether `(P.cfg t ∩ φ.verts).card` hits `0` during `[σ, τ₀]`.
  let Z := (Finset.Icc σ τ₀).filter (fun t => (P.cfg t ∩ φ.verts).card = 0)
  by_cases hZ : Z.Nonempty
  · let t_z := Z.max' hZ
    have htz_mem : t_z ∈ Z := Finset.max'_mem Z hZ
    obtain ⟨htz_icc, htz_zero⟩ := Finset.mem_filter.mp htz_mem
    obtain ⟨hσtz, htzτ₀⟩ := Finset.mem_Icc.mp htz_icc
    have htz_lt : t_z < τ₀ := by
      by_contra hge
      have heq : t_z = τ₀ := by omega
      rw [heq] at htz_zero
      have hmem_v : φ.map ((ptcGraph 0).out j) ∈ P.cfg τ₀ ∩ φ.verts :=
        Finset.mem_inter.mpr ⟨hjMem,
          Finset.mem_image.mpr ⟨(ptcGraph 0).out j, Finset.mem_range.mpr ((ptcGraph 0).out_lt j), rfl⟩⟩
      have hpos := Finset.card_pos.mpr ⟨_, hmem_v⟩
      omega
    have hge1 : ∀ t, t_z + 1 ≤ t → t ≤ τ₀ → 1 ≤ (P.cfg t ∩ φ.verts).card := by
      intro t ht1 ht2
      by_contra hlt1
      have h0 : (P.cfg t ∩ φ.verts).card = 0 := by omega
      have htZ : t ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, ht2⟩, h0⟩
      have := Finset.le_max' Z t htZ
      omega
    have hstep1 : (P.cfg (t_z + 1) ∩ φ.verts).card ≤ 1 := by
      have := P.card_inter_step_le φ.verts (t := t_z) (by omega)
      omega
    have hdisj1 : Disjoint (P.cfg (t_z + 1)) (combImg j) := by
      rw [Finset.disjoint_left]
      intro x hx1 hxC
      simp only [combImg, Finset.mem_image] at hxC
      obtain ⟨v, hvC, rfl⟩ := hxC
      have hv_not : φ.map v ∉ P.cfg t_z := by
        intro hmem
        have hpos : 0 < (P.cfg t_z ∩ φ.verts).card :=
          Finset.card_pos.mpr ⟨φ.map v, Finset.mem_inter.mpr ⟨hmem, hcomb_sub j
            (Finset.mem_image_of_mem _ hvC)⟩⟩
        omega
      obtain ⟨u, hult, hupr⟩ := completeBipComb_has_pred (n := ptcN 0) (by change 1 ≤ 200; omega) j hvC
      have hvlt : v < (ptcGraph 0).size := by
        simp only [completeBipComb, Finset.mem_image, Finset.mem_range] at hvC
        obtain ⟨t, ht, rfl⟩ := hvC
        change ptcK + j.val * ptcK + t < ptcK + ptcK * ptcK
        have hj1 : j.val + 1 ≤ ptcK := j.isLt
        have hmul : (j.val + 1) * ptcK ≤ ptcK * ptcK := Nat.mul_le_mul_right ptcK hj1
        have h1 : (j.val + 1) * ptcK = j.val * ptcK + ptcK := by ring
        omega
      have hu_mem : φ.map u ∈ P.cfg t_z :=
        P.preds_mem_of_newly_placed (by omega) hv_not hx1 (φ.map u) (φ.map_edge v hvlt u hupr)
      have hu_pos : 0 < (P.cfg t_z ∩ φ.verts).card :=
        Finset.card_pos.mpr ⟨φ.map u, Finset.mem_inter.mpr ⟨hu_mem,
          Finset.mem_image.mpr ⟨u, Finset.mem_range.mpr hult, rfl⟩⟩⟩
      omega
    obtain ⟨A, hAcard, hA⟩ := hfinish (t_z + 1) (by omega) (by omega) hge1 (by omega) hdisj1
    exact ⟨t_z + 1, τ₀, A, by omega, by omega, hτ₀τ, hge1, by simpa [ptcM] using hAcard, hA⟩
  · have hge1 : ∀ t, σ ≤ t → t ≤ τ₀ → 1 ≤ (P.cfg t ∩ φ.verts).card := by
      intro t ht1 ht2
      by_contra hlt1
      exact hZ ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨ht1, ht2⟩, by omega⟩⟩
    obtain ⟨A, hAcard, hA⟩ := hfinish σ le_rfl hστ₀ hge1 (by omega) hjDisj
    exact ⟨σ, τ₀, A, le_rfl, hστ₀, hτ₀τ, hge1, by simpa [ptcM] using hAcard, hA⟩

/-- **Main Paul–Tarjan–Celoni / Gilbert–Tarjan Inductive Interval-Accounting Lemma
(`ptc_interval_lemma`).**
For every level `i : Nat`, ambient `G : IdxDAG`, embedding `φ : SubDAG (ptcGraph i) G`, black
pebbling trace `P : PebSeq G`, and interval `[σ, τ]` (`σ ≤ τ ≤ P.len`):
if at both endpoints `σ` and `τ` there are at most `3 * 2 ^ i` pebbles on `ptcGraph i` and
at least `80 * 2 ^ i` outputs of `ptcGraph i` are pebbled during `[σ, τ]`, then there is a
subinterval `[σ₀, τ₀] ⊆ [σ, τ]` throughout which at least `2 ^ i` pebbles remain on `ptcGraph i`
and at least `180 * 2 ^ i` inputs of `ptcGraph i` are newly placed during `[σ₀, τ₀)`. -/
theorem ptc_interval_lemma : ∀ (i : Nat) {G : IdxDAG} (φ : SubDAG (ptcGraph i) G) (P : PebSeq G)
    {σ τ : Nat}, σ ≤ τ → τ ≤ P.len → ∀ (B : Finset (Fin (ptcN i))),
    (P.cfg σ ∩ φ.verts).card ≤ 3 * ptcM i →
    (P.cfg τ ∩ φ.verts).card ≤ 3 * ptcM i →
    80 * ptcM i ≤ B.card →
    (∀ j ∈ B, PebbledIn P σ τ (φ.map ((ptcGraph i).out j))) →
    ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN i)),
      σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
      (∀ t, σ₀ ≤ t → t ≤ τ₀ → ptcM i ≤ (P.cfg t ∩ φ.verts).card) ∧
      180 * ptcM i ≤ A.card ∧
      ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph i).inp r)) := by
  intro i
  induction i with
  | zero =>
      intro G φ P σ τ hστ hτ B hpebσ _ hBcard hB
      exact ptc_interval_lemma_zero φ P hστ hτ B hpebσ hBcard hB
  | succ i ih =>
      intro G φ P σ τ hστ hτ B hpebσ hpebτ hBcard hB
      classical
      set m := ptcM i
      have hm_pos : 1 ≤ m := Nat.one_le_two_pow
      have hM_succ : ptcM (i + 1) = 2 * m := by
        simp only [ptcM, m, pow_succ, mul_comm]
      have hNi : ptcN i = 200 * m := ptcN_eq i
      have hNi1 : ptcN (i + 1) = 400 * m := by
        change 2 * ptcN i = 400 * m; omega
      rw [hM_succ] at hpebσ hpebτ hBcard ⊢
      -- Composed embeddings of the four disjoint blocks of `ptcGraph (i + 1) = ptcStep (ptcGraph i)`.
      let φB := (ptcSubBot (ptcGraph i)).comp φ
      let φ1 := (ptcSubG1 (ptcGraph i)).comp φ
      let φ2 := (ptcSubG2 (ptcGraph i)).comp φ
      let φT := (ptcSubTop (ptcGraph i)).comp φ
      have hsubB : φB.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
      have hsub1 : φ1.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
      have hsub2 : φ2.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
      have hsubT : φT.verts ⊆ φ.verts := SubDAG.verts_comp_subset _ _
      have hdisj12 : Disjoint φ1.verts φ2.verts := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        simp only [φ1, φ2, SubDAG.verts, SubDAG.comp, Finset.mem_image, Finset.mem_range] at hx1 hx2
        obtain ⟨u₁, hu₁, rfl⟩ := hx1
        obtain ⟨u₂, hu₂, heq⟩ := hx2
        have hlt1 := (ptcSubG1 (ptcGraph i)).map_lt u₁ hu₁
        have hlt2 := (ptcSubG2 (ptcGraph i)).map_lt u₂ hu₂
        have hEq := φ.map_inj _ _ hlt1 hlt2 heq.symm
        exact Finset.disjoint_left.mp (ptcSubG1_disjoint_G2 (ptcGraph i))
          (Finset.mem_image.mpr ⟨u₁, Finset.mem_range.mpr hu₁, rfl⟩)
          (Finset.mem_image.mpr ⟨u₂, Finset.mem_range.mpr hu₂, hEq.symm⟩)
      have hpeb_add12 : ∀ t,
          (P.cfg t ∩ φ1.verts).card + (P.cfg t ∩ φ2.verts).card ≤ (P.cfg t ∩ φ.verts).card := by
        intro t
        have hd : Disjoint (P.cfg t ∩ φ1.verts) (P.cfg t ∩ φ2.verts) :=
          hdisj12.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd]
        exact Finset.card_le_card (Finset.union_subset
          (Finset.inter_subset_inter_left hsub1) (Finset.inter_subset_inter_left hsub2))
      -- Helper 1: Direct bottleneck on `ptcGraph (i + 1)` when `peb(u) ≤ 6 * m` and `≥ 20 * m` outputs.
      have hbot_full : ∀ (u v : Nat) (B' : Finset (Fin (ptcN (i + 1)))),
          σ ≤ u → u ≤ v → v ≤ τ →
          (∀ t, u ≤ t → t ≤ v → 2 * m ≤ (P.cfg t ∩ φ.verts).card) →
          (P.cfg u ∩ φ.verts).card ≤ 6 * m → 20 * m ≤ B'.card →
          (∀ j ∈ B', PebbledIn P u v (φ.map ((ptcGraph (i + 1)).out j))) →
          ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
            σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
            (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.cfg t ∩ φ.verts).card) ∧
            180 * (2 * m) ≤ A.card ∧
            ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
        intro u v B' hσu huv hvτ hge hpebu hB'c hB'
        obtain ⟨A, hA, hAcard⟩ := superconcentrator_pebbling_bottleneck
          (ptcGraph_isSuperconcentrator (i + 1)) φ P (by omega) B' hB' (by omega)
        exact ⟨u, v, A, hσu, huv, hvτ, hge, by omega, hA⟩
      -- Split `[σ, τ]` at the first and last times where `(P.cfg t ∩ φ.verts).card ≤ 2 * m - 1`.
      rcases exists_first_last_le (fun t => (P.cfg t ∩ φ.verts).card) (2 * m - 1) hστ with
        hall_ge | ⟨tF, tL, hσtF, htFtL, htLτ, hpebF, hpebL, hbefore, hafter⟩
      · -- Case I: `2 * m ≤ peb(t)` throughout `[σ, τ]`.
        exact hbot_full σ τ B le_rfl hστ le_rfl (fun t ht1 ht2 => by have := hall_ge t ht1 ht2; omega)
          (by omega) (by omega) hB
      · -- Case II: Three-way split of `B` across `[σ, tF - 1]`, `[tF, tL]`, `[tL + 1, τ]`.
        rcases split_pebbled_three P B (fun j => φ.map ((ptcGraph (i + 1)).out j))
            (c1 := 20 * m) (c2 := 120 * m) (c3 := 20 * m)
            hσtF htFtL htLτ hB (by omega) with
          ⟨B1, hB1c, hσltF, hB1⟩ | ⟨B2, hB2c, hB2⟩ | ⟨B3, hB3c, htLltτ, hB3⟩
        · -- Subcase IIa: `[σ, tF - 1]` pebbles `≥ 20 * m` outputs.
          exact hbot_full σ (tF - 1) B1 le_rfl (by omega) (by omega)
            (fun t ht1 ht2 => by have := hbefore t ht1 (by omega); omega)
            (by omega) hB1c hB1
        · -- Subcase IIc: `[tF, tL]` pebbles `≥ 120 * m` outputs and both endpoints have `< 2 * m`.
          have hpebF_lt : (P.cfg tF ∩ φ.verts).card < 2 * m := by omega
          have hpebL_lt : (P.cfg tL ∩ φ.verts).card < 2 * m := by omega
          -- Helper 2: Given `[c, d] ⊆ [tF, tL]` with `2 * m ≤ peb` and `≥ 180 * m` newly placed
          -- inputs of `G₁`, extend left inside `[tF, tL]` and bottleneck `SC_bot`.
          have hfinish_G1_inps : ∀ (c d : Nat) (A1 : Finset (Fin (ptcN i))),
              tF ≤ c → c ≤ d → d ≤ tL →
              (∀ t, c ≤ t → t ≤ d → 2 * m ≤ (P.cfg t ∩ φ.verts).card) →
              180 * m ≤ A1.card →
              (∀ r ∈ A1, NewlyPlacedIn P c d (φ1.map ((ptcGraph i).inp r))) →
              ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
                σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
                (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.cfg t ∩ φ.verts).card) ∧
                180 * (2 * m) ≤ A.card ∧
                ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
            intro c d A1 htFc hcd hdtL hge hA1c hA1
            obtain ⟨u, htFu, huc, hpebu, hgeu⟩ := extend_ge_interval
              (fun t => (P.cfg t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_step_le φ.verts ht)
              htFc hcd (by omega) hpebF_lt hge
            let Bbot : Finset (Fin (2 * ptcN i)) :=
              A1.image (fun r => ⟨r.val, by have := r.isLt; omega⟩)
            have hBbot_c : Bbot.card = A1.card :=
              Finset.card_image_of_injective _
                (fun r₁ r₂ h => Fin.ext (congrArg (fun x : Fin (2 * ptcN i) => x.val) h))
            have hBbot_peb : ∀ q ∈ Bbot,
                PebbledIn P u d (φB.map ((valiantSC (2 * ptcN i)).out q)) := by
              intro q hq
              simp only [Bbot, Finset.mem_image] at hq
              obtain ⟨r, hr, rfl⟩ := hq
              have hnew : NewlyPlacedIn P u d (φ1.map ((ptcGraph i).inp r)) :=
                (hA1 r hr).mono huc le_rfl
              have hedge : φB.map ((valiantSC (2 * ptcN i)).out ⟨r.val, by have := r.isLt; omega⟩) ∈
                  G.preds (φ1.map ((ptcGraph i).inp r)) :=
                φ.map_edge _ ((ptcSubG1 (ptcGraph i)).map_lt _ ((ptcGraph i).inp_lt r)) _
                  (ptcStep_edge_bot_G1 (ptcGraph i) r)
              exact pebbledIn_pred_of_newlyPlacedIn (by omega) hnew hedge
            have hpebB_u : (P.cfg u ∩ φB.verts).card ≤ 2 * m :=
              le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsubB)) hpebu
            obtain ⟨A, hA, hAcard⟩ := superconcentrator_pebbling_bottleneck
              (valiantSC_isSuperconcentrator (2 * ptcN i)) φB P (by omega) Bbot hBbot_peb
              (by omega)
            have hAc : 180 * (2 * m) ≤ A.card := by omega
            exact ⟨u, d, A, by omega, by omega, by omega, hgeu, hAc, hA⟩
          -- Helper 3: Given `[c, d] ⊆ [tF, tL]` with `2 * m ≤ peb` and `≥ 50 * m` pebbled outputs
          -- of `G₁`, extend left, bottleneck `G₁` to get `≥ 180 * m` inputs of `G₁`, then Helper 2.
          have hfinish_G1_outs : ∀ (c d : Nat) (B1 : Finset (Fin (ptcN i))),
              tF ≤ c → c ≤ d → d ≤ tL →
              (∀ t, c ≤ t → t ≤ d → 2 * m ≤ (P.cfg t ∩ φ.verts).card) →
              50 * m ≤ B1.card →
              (∀ j ∈ B1, PebbledIn P c d (φ1.map ((ptcGraph i).out j))) →
              ∃ σ₀ τ₀ : Nat, ∃ A : Finset (Fin (ptcN (i + 1))),
                σ ≤ σ₀ ∧ σ₀ ≤ τ₀ ∧ τ₀ ≤ τ ∧
                (∀ t, σ₀ ≤ t → t ≤ τ₀ → 2 * m ≤ (P.cfg t ∩ φ.verts).card) ∧
                180 * (2 * m) ≤ A.card ∧
                ∀ r ∈ A, NewlyPlacedIn P σ₀ τ₀ (φ.map ((ptcGraph (i + 1)).inp r)) := by
            intro c d B1 htFc hcd hdtL hge hB1c hB1
            obtain ⟨u, htFu, huc, hpebu, hgeu⟩ := extend_ge_interval
              (fun t => (P.cfg t ∩ φ.verts).card) P.len
              (fun t ht => P.card_inter_step_le φ.verts ht)
              htFc hcd (by omega) hpebF_lt hge
            have hpeb1_u : (P.cfg u ∩ φ1.verts).card ≤ 2 * m :=
              le_trans (Finset.card_le_card (Finset.inter_subset_inter_left hsub1)) hpebu
            obtain ⟨A1, hA1, hA1card⟩ := superconcentrator_pebbling_bottleneck
              (ptcGraph_isSuperconcentrator i) φ1 P (by omega) B1
              (fun j hj => (hB1 j hj).mono huc le_rfl) (by omega)
            exact hfinish_G1_inps u d A1 (by omega) (by omega) hdtL hgeu (by omega) hA1
          -- Step 1 of Subcase IIc: Bottleneck `SC_top` on `[tF, tL]` to force `≥ 80 * m` outputs of `G₂`.
          have hpebT_F : (P.cfg tF ∩ φT.verts).card < 2 * m :=
            lt_of_le_of_lt (Finset.card_le_card (Finset.inter_subset_inter_left hsubT)) hpebF_lt
          have hltB2 : (P.cfg tF ∩ φT.verts).card < B2.card := by omega
          obtain ⟨Atop, hAtop, hAtop_c⟩ := superconcentrator_pebbling_bottleneck
            (valiantSC_isSuperconcentrator (2 * ptcN i)) φT P (by omega) B2 hB2 hltB2
          let B_G2 : Finset (Fin (ptcN i)) :=
            Finset.univ.filter (fun r => ⟨ptcN i + r.val, by have := r.isLt; omega⟩ ∈ Atop)
          have hBG2_c : 80 * m ≤ B_G2.card := by
            let Atop1 := Atop.filter (fun x : Fin (2 * ptcN i) => x.val < ptcN i)
            let Atop2 := Atop.filter (fun x : Fin (2 * ptcN i) => ¬ x.val < ptcN i)
            have hsp : Atop1.card + Atop2.card = Atop.card :=
              Finset.card_filter_add_card_filter_not _
            have hAtop1_le : Atop1.card ≤ ptcN i := by
              have hsub : Atop1.image Fin.val ⊆ Finset.range (ptcN i) := by
                intro v hv
                simp only [Finset.mem_image, Atop1, Finset.mem_filter] at hv
                obtain ⟨x, ⟨_, hlt⟩, rfl⟩ := hv
                exact Finset.mem_range.mpr hlt
              have := Finset.card_le_card hsub
              rw [Finset.card_image_of_injective _ Fin.val_injective, Finset.card_range] at this
              exact this
            have hAtop2_eq : B_G2.card = Atop2.card := by
              refine Finset.card_bij (fun r _ => ⟨ptcN i + r.val, by have := r.isLt; omega⟩) ?_ ?_ ?_
              · intro r hr
                exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).2, by dsimp only; omega⟩
              · intro r₁ _ r₂ _ h; ext; have := congrArg Fin.val h; dsimp only at this; omega
              · intro x hx
                obtain ⟨hxA, hxm⟩ := Finset.mem_filter.mp hx
                refine ⟨⟨x.val - ptcN i, by have := x.isLt; omega⟩,
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
                · convert hxA using 1; ext; dsimp only; omega
                · ext; dsimp only; omega
            omega
          have hBG2_peb : ∀ r ∈ B_G2, PebbledIn P tF tL (φ2.map ((ptcGraph i).out r)) := by
            intro r hr
            have hnew := hAtop _ (Finset.mem_filter.mp hr).2
            have hedge : φ2.map ((ptcGraph i).out r) ∈
                G.preds (φT.map ((valiantSC (2 * ptcN i)).inp
                  ⟨ptcN i + r.val, by have := r.isLt; omega⟩)) :=
              φ.map_edge _ ((ptcSubTop (ptcGraph i)).map_lt _
                ((valiantSC (2 * ptcN i)).inp_lt ⟨ptcN i + r.val, by have := r.isLt; omega⟩)) _
                (ptcStep_edge_G2_top (ptcGraph i) r)
            exact pebbledIn_pred_of_newlyPlacedIn (by omega) hnew hedge
          -- Step 2 of Subcase IIc: Apply IH to `G₂` on `[tF, tL]`.
          have hpeb2_F : (P.cfg tF ∩ φ2.verts).card ≤ 3 * m := by
            have := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.cfg tF) hsub2)
            omega
          have hpeb2_L : (P.cfg tL ∩ φ2.verts).card ≤ 3 * m := by
            have := Finset.card_le_card (Finset.inter_subset_inter_left (s := P.cfg tL) hsub2)
            omega
          obtain ⟨a₁, b₁, A_G2, htFa₁, ha₁b₁, hb₁tL, hge2, hAG2_c, hAG2⟩ :=
            ih φ2 P htFtL (by omega) B_G2 hpeb2_F hpeb2_L hBG2_c hBG2_peb
          -- Newly placed inputs of `G₂` in `[a₁, b₁)` force `≥ 180 * m` outputs of `G₁` in `[a₁, b₁]`.
          have hBG1_peb : ∀ r ∈ A_G2, PebbledIn P a₁ b₁ (φ1.map ((ptcGraph i).out r)) := by
            intro r hr
            have hnew := hAG2 r hr
            have hedge : φ1.map ((ptcGraph i).out r) ∈ G.preds (φ2.map ((ptcGraph i).inp r)) :=
              φ.map_edge _ ((ptcSubG2 (ptcGraph i)).map_lt _ ((ptcGraph i).inp_lt r)) _
                (ptcStep_edge_G1_G2 (ptcGraph i) r)
            exact pebbledIn_pred_of_newlyPlacedIn (by omega) hnew hedge
          -- Step 3 of Subcase IIc: Split `[a₁, b₁]` at first and last times where `peb(G₁, t) ≤ 3 * m`.
          rcases exists_first_last_le (fun t => (P.cfg t ∩ φ1.verts).card) (3 * m) ha₁b₁ with
            hall1 | ⟨t₁, t₂, ha₁t₁, ht₁t₂, ht₂b₁, hpeb1_1, hpeb1_2, hbef1, haft1⟩
          · -- `3 * m < peb(G₁, t)` and `m ≤ peb(G₂, t)` throughout `[a₁, b₁]`.
            exact hfinish_G1_outs a₁ b₁ A_G2 htFa₁ ha₁b₁ hb₁tL
              (fun t ht1 ht2 => by
                have h1 := hall1 t ht1 ht2
                have h2 := hge2 t ht1 ht2
                have hadd := hpeb_add12 t
                omega)
              (by omega) hBG1_peb
          · rcases split_pebbled_three P A_G2 (fun r => φ1.map ((ptcGraph i).out r))
                (c1 := 50 * m) (c2 := 80 * m) (c3 := 50 * m)
                ha₁t₁ ht₁t₂ ht₂b₁ hBG1_peb (by omega) with
              ⟨C1, hC1c, ha₁lt₁, hC1⟩ | ⟨C2, hC2c, hC2⟩ | ⟨C3, hC3c, ht₂ltb₁, hC3⟩
            · -- `[a₁, t₁ - 1]` pebbles `≥ 50 * m` outputs of `G₁` with `3 * m < peb(G₁, t)`.
              exact hfinish_G1_outs a₁ (t₁ - 1) C1 htFa₁ (by omega) (by omega)
                (fun t ht1 ht2 => by
                  have h1 := hbef1 t ht1 (by omega)
                  have h2 := hge2 t ht1 (by omega)
                  have hadd := hpeb_add12 t
                  omega)
                hC1c hC1
            · -- `[t₁, t₂]` pebbles `≥ 80 * m` outputs of `G₁` with `peb(G₁) ≤ 3 * m` at both ends.
              obtain ⟨c, d, A1, ht₁c, hcd, hdt₂, hge1, hA1c, hA1⟩ :=
                ih φ1 P ht₁t₂ (by omega) C2 hpeb1_1 hpeb1_2 hC2c hC2
              exact hfinish_G1_inps c d A1 (by omega) hcd (by omega)
                (fun t ht1 ht2 => by
                  have h1 := hge1 t ht1 ht2
                  have h2 := hge2 t (by omega) (by omega)
                  have hadd := hpeb_add12 t
                  omega)
                hA1c hA1
            · -- `[t₂ + 1, b₁]` pebbles `≥ 50 * m` outputs of `G₁` with `3 * m < peb(G₁, t)`.
              exact hfinish_G1_outs (t₂ + 1) b₁ C3 (by omega) (by omega) hb₁tL
                (fun t ht1 ht2 => by
                  have h1 := haft1 t (by omega) ht2
                  have h2 := hge2 t (by omega) ht2
                  have hadd := hpeb_add12 t
                  omega)
                hC3c hC3
        · -- Subcase IIb: `[tL + 1, τ]` pebbles `≥ 20 * m` outputs.
          have hpebL1 : (P.cfg (tL + 1) ∩ φ.verts).card ≤ 2 * m := by
            have := P.card_inter_step_le φ.verts (t := tL) (by omega)
            omega
          exact hbot_full (tL + 1) τ B3 (by omega) (by omega) le_rfl
            (fun t ht1 ht2 => by have := hafter t (by omega) ht2; omega)
            (by omega) hB3c hB3

end PTCPebblingExpansionSubgraphCore

end PNP
