/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BD22DAGVisitBoundaryCore
import PNP.BD22UniversalBoundaryBoundsCore

/-!
# Bilardi-De Stefani (2022) Core III: Visit-Partition I/O Lower Bounds, Hong-Kung, and Diamond DAGs

This module formalizes Section 5 of Gianfranco Bilardi and Lorenzo De Stefani, *"The DAG Visit
Approach for Pebbling and I/O Lower Bounds"* (*FSTTCS 2022*, LIPIcs Vol. 250, Art. 7, pp. 7:1-7:23,
`https://doi.org/10.4230/LIPIcs.FSTTCS.2022.7`; full version `https://arxiv.org/abs/2210.01897`):

1. **Two-Level Cache Red-Blue I/O Model and Visit-Partition Lower Bound (`Section 1`, Lemma 14 /
   arXiv Lemma 18, Theorem 15 / arXiv Theorem 19):**
   - Inline two-level memory model (`IOStep`, `IOState`, `IOComp G M`) allowing arbitrary
     recomputation, backward visit extraction `extractIOVisit` producing a complete `r`-visit of
     `G.rev` with sentinel timestamp `τ_0 = T` (0-indexed end of computation) under the mandatory
     disjointness guard `Disjoint G.inputs G.outputs`.
   - Dominator/post-dominator duality (`isPostDominator_rev_iff`), segment partitions
     `SegPartition`, entering boundary `enteringBoundary`, and all four inequalities of Lemma 14 /
     Theorem 15 (`ioWrites ≥ W_r`, `ioReads + |O| ≥ W_r + |I|`, `ioReads ≥ R_r`, and the combined
     total I/O bound).
2. **Hong-Kung `S`-Partition Generalization (`Section 2`, Theorem 17 / arXiv Theorem 21):**
   - Full proofs of both omitted monotonicity lemmas (`minPD (insert x U) ≤ minPD U + 1` and
     `sms (insert x U) ≤ sms U + 1`), exact identity `enteringBoundary G (ruleTop G.rev) = minSet`,
     and derivation of `IO(G, M) ≥ M * (hkMinPartition G (2 * M) - 1)` under the mandatory `1 ≤ M`
     guard.
3. **Diamond DAG Separation against Hong-Kung and Matching Tile Algorithm (`Section 3`, Lemma 22,
   Theorem 18 / arXiv Theorem 23, Theorem 24):**
   - `diamondDAG b` on `Fin b × Fin b`: Hong-Kung collapse (`hkMinPartition (diamondDAG b) S = 1`,
     yielding trivial lower bound `0`), Lemma 22 disjoint monotone rays on `2M × 2M` tiles,
     Theorem 23 exact lower bound `ioTotal ≥ 2 * (b / (2 * M)) ^ 2 * M` (hence
     `2 * M * ioTotal ≥ b ^ 2` whenever `2 * M ∣ b`), and Theorem 24 explicit constructive tile
     algorithm `A*` achieving `ioTotal ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2` for `3 ≤ M`.
4. **Counterexample Controls (`Section 4`):**
   - Zero-write witness on `M + 1` isolated vertices (`I ∩ O ≠ ∅`) proving `Disjoint G.inputs G.outputs`
     is necessary in Lemma 14; impossibility of a `0`-partition on a `2`-vertex edge DAG proving
     `1 ≤ M` is necessary in Theorem 17.
-/

set_option autoImplicit false

namespace PNP.BD22VisitPartitionIOTheorem

open scoped BigOperators
open PNP.BD22DAGVisitBoundaryCore
open PNP.BD22UniversalBoundaryBoundsCore

/-! ## Section 1: Two-Level Cache Red-Blue I/O Model and Visit-Partition Lower Bound -/

/-- A single atomic step in the two-level cache (red-blue pebble) I/O model on vertex type `V`. -/
inductive IOStep (V : Type) where
  -- Compute non-input vertex `v` from its predecessors in cache and place `v` in cache.
  | compute (v : V)
  -- Read vertex `v` from slow memory into cache (costs 1 read I/O).
  | read (v : V)
  -- Write vertex `v` from cache into slow memory (costs 1 write I/O).
  | write (v : V)
  -- Discard vertex `v` from cache (free).
  | discard (v : V)
  deriving DecidableEq

/-- Two-level memory configuration: fast cache `cache` (capacity `M`) and unbounded slow memory
`slow`. -/
structure IOState (V : Type) [DecidableEq V] where
  -- Values currently resident in fast cache.
  cache : Finset V
  -- Values currently resident in unbounded slow memory.
  slow : Finset V

private theorem ioState_eq_mk {V : Type} [DecidableEq V] {st : IOState V} {c sl : Finset V}
    (hc : st.cache = c) (hs : st.slow = sl) : st = ⟨c, sl⟩ := by
  cases st; subst hc; subst hs; rfl

/-- Transition function executing one `IOStep`. -/
def applyIOStep {V : Type} [DecidableEq V] (st : IOState V) : IOStep V → IOState V
  | .compute v => ⟨insert v st.cache, st.slow⟩
  | .read v => ⟨insert v st.cache, st.slow⟩
  | .write v => ⟨st.cache, insert v st.slow⟩
  | .discard v => ⟨st.cache.erase v, st.slow⟩

/-- Validity of a single `IOStep` on `G` with cache size `M`. Allows arbitrary recomputation,
re-reading, and re-writing. -/
def validIOStep {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (M : ℕ)
    (st : IOState V) : IOStep V → Prop
  | .compute v => v ∉ G.inputs ∧ G.pre v ⊆ st.cache ∧ (insert v st.cache).card ≤ M
  | .read v => v ∈ st.slow ∧ (insert v st.cache).card ≤ M
  | .write v => v ∈ st.cache
  | .discard _ => True

/-- Initial I/O configuration: empty cache, inputs available in slow memory. -/
def initIOState {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) : IOState V :=
  ⟨∅, G.inputs⟩

/-- Execute a list of I/O steps from state `st`. -/
def runIOSteps {V : Type} [DecidableEq V] : IOState V → List (IOStep V) → IOState V
  | st, [] => st
  | st, s :: ss => runIOSteps (applyIOStep st s) ss

/-- Inductive validity of a list of I/O steps starting from `st`. -/
def validIOSteps {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (M : ℕ) :
    IOState V → List (IOStep V) → Prop
  | _, [] => True
  | st, s :: ss => validIOStep G M st s ∧ validIOSteps G M (applyIOStep st s) ss

/-- Concatenation law for `runIOSteps`. -/
theorem runIOSteps_append {V : Type} [DecidableEq V] (st : IOState V)
    (s₁ s₂ : List (IOStep V)) :
    runIOSteps st (s₁ ++ s₂) = runIOSteps (runIOSteps st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons s ss ih => exact ih (applyIOStep st s)

/-- Concatenation law for `validIOSteps`. -/
theorem validIOSteps_append {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (M : ℕ)
    (st : IOState V) (s₁ s₂ : List (IOStep V)) :
    validIOSteps G M st (s₁ ++ s₂) ↔
      validIOSteps G M st s₁ ∧ validIOSteps G M (runIOSteps st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => simp [validIOSteps, runIOSteps]
  | cons s ss ih => simp only [List.cons_append, validIOSteps, runIOSteps, ih, and_assoc]

/-- State of cache and slow memory just before executing step `t` (`0 ≤ t ≤ steps.length`).
At `t = steps.length`, this is the final state after all steps have executed. -/
def ioStateAt {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (steps : List (IOStep V)) (t : ℕ) : IOState V :=
  runIOSteps (initIOState G) (steps.take t)

/-- One-step recurrence for `ioStateAt`. -/
theorem ioStateAt_succ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (steps : List (IOStep V)) {t : ℕ} (ht : t < steps.length) :
    ioStateAt G steps (t + 1) =
      applyIOStep (ioStateAt G steps t) (steps.get ⟨t, ht⟩) := by
  unfold ioStateAt
  rw [List.take_succ_eq_append_getElem ht, runIOSteps_append]
  rfl

/-- Validity of `steps[t]` at state `ioStateAt G steps t`. -/
theorem validIOStep_at {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M : ℕ}
    {steps : List (IOStep V)} (hval : validIOSteps G M (initIOState G) steps)
    {t : ℕ} (ht : t < steps.length) :
    validIOStep G M (ioStateAt G steps t) (steps.get ⟨t, ht⟩) := by
  have hsplit : steps = steps.take t ++ (steps.get ⟨t, ht⟩ :: steps.drop (t + 1)) := by
    conv_lhs => rw [← List.take_append_drop t steps]
    congr 1
    exact List.drop_eq_getElem_cons ht
  rw [hsplit, validIOSteps_append] at hval
  exact hval.2.1

/-- Cache size invariant: `(ioStateAt G steps t).cache.card ≤ M` at every timestamp `t`. -/
theorem ioStateAt_cache_card_le {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M : ℕ}
    {steps : List (IOStep V)} (hval : validIOSteps G M (initIOState G) steps) :
    ∀ t ≤ steps.length, (ioStateAt G steps t).cache.card ≤ M := by
  intro t
  induction t with
  | zero => intro _; simp [ioStateAt, initIOState, runIOSteps]
  | succ t ih =>
      intro ht
      have hlt : t < steps.length := by omega
      rw [ioStateAt_succ G steps hlt]
      have hstep := validIOStep_at hval hlt
      cases hm : steps.get ⟨t, hlt⟩ with
      | compute v => rw [hm] at hstep; exact hstep.2.2
      | read v => rw [hm] at hstep; exact hstep.2
      | write v => exact ih (by omega)
      | discard v =>
          exact le_trans (Finset.card_erase_le) (ih (by omega))

/-- Slow memory is monotone increasing across steps. -/
theorem ioStateAt_slow_mono {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (steps : List (IOStep V)) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ steps.length) :
    (ioStateAt G steps t₁).slow ⊆ (ioStateAt G steps t₂).slow := by
  induction h12 with
  | refl => exact Finset.Subset.rfl
  | @step m h1m ih =>
      have hmlt : m < steps.length := by omega
      refine Finset.Subset.trans (ih (by omega)) ?_
      rw [ioStateAt_succ G steps hmlt]
      cases steps.get ⟨m, hmlt⟩ <;> simp [applyIOStep]

/-- If `v ∈ slow t` and `v ∉ G.inputs`, then there is an earlier step `t_w < t` executing
`IOStep.write v`. -/
theorem exists_write_of_mem_slow {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (steps : List (IOStep V)) {t : ℕ} (ht : t ≤ steps.length) {v : V}
    (hv_not_in : v ∉ G.inputs) (hv_slow : v ∈ (ioStateAt G steps t).slow) :
    ∃ (tw : ℕ) (htw : tw < t), steps.get ⟨tw, by omega⟩ = .write v := by
  induction t with
  | zero =>
      simp only [ioStateAt, List.take_zero, runIOSteps, initIOState] at hv_slow
      exact absurd hv_slow hv_not_in
  | succ t ih =>
      have hlt : t < steps.length := by omega
      rw [ioStateAt_succ G steps hlt] at hv_slow
      cases hm : steps.get ⟨t, hlt⟩ with
      | compute _ | read _ | discard _ =>
          rw [hm] at hv_slow; obtain ⟨tw, htw, hw⟩ := ih (by omega) hv_slow; exact ⟨tw, by omega, hw⟩
      | write u =>
          rw [hm] at hv_slow
          rcases Finset.mem_insert.mp hv_slow with rfl | hold
          · exact ⟨t, Nat.lt_succ_self t, hm⟩
          · obtain ⟨tw, htw, hw⟩ := ih (by omega) hold; exact ⟨tw, by omega, hw⟩

/-- If `v ∉ cache t₁` and `v ∈ cache t₂` (`t₁ ≤ t₂ ≤ T`), there is an intermediate step
`t ∈ [t₁, t₂)` that executes either `compute v` or `read v`. -/
theorem exists_load_of_cache_gain {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (steps : List (IOStep V)) {t₁ t₂ : ℕ} (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ steps.length) {v : V}
    (hnot : v ∉ (ioStateAt G steps t₁).cache) (hmem : v ∈ (ioStateAt G steps t₂).cache) :
    ∃ (t : ℕ) (ht : t < steps.length), t₁ ≤ t ∧ t < t₂ ∧
      (steps.get ⟨t, ht⟩ = .compute v ∨ steps.get ⟨t, ht⟩ = .read v) := by
  induction h12 with
  | refl => exact absurd hmem hnot
  | @step m h1m ih =>
      have h1m' : t₁ ≤ m := h1m
      have hmlt : m < steps.length := by omega
      rw [ioStateAt_succ G steps hmlt] at hmem
      cases hm : steps.get ⟨m, hmlt⟩ with
      | compute u =>
          rw [hm] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | hold
          · exact ⟨m, hmlt, h1m', Nat.lt_succ_self m, Or.inl hm⟩
          · obtain ⟨t, ht, hlo, hhi, hact⟩ := ih (by omega) hold; exact ⟨t, ht, hlo, by omega, hact⟩
      | read u =>
          rw [hm] at hmem
          rcases Finset.mem_insert.mp hmem with rfl | hold
          · exact ⟨m, hmlt, h1m', Nat.lt_succ_self m, Or.inr hm⟩
          · obtain ⟨t, ht, hlo, hhi, hact⟩ := ih (by omega) hold; exact ⟨t, ht, hlo, by omega, hact⟩
      | write u =>
          rw [hm] at hmem
          obtain ⟨t, ht, hlo, hhi, hact⟩ := ih (by omega) hmem; exact ⟨t, ht, hlo, by omega, hact⟩
      | discard u =>
          rw [hm] at hmem
          obtain ⟨t, ht, hlo, hhi, hact⟩ := ih (by omega) (Finset.mem_of_mem_erase hmem)
          exact ⟨t, ht, hlo, by omega, hact⟩

/-- Indicator for write I/O steps. -/
def isWriteStep {V : Type} : IOStep V → Bool
  | .write _ => true
  | _ => false

/-- Indicator for read I/O steps. -/
def isReadStep {V : Type} : IOStep V → Bool
  | .read _ => true
  | _ => false

/-- Number of write I/O operations executed by `steps`. -/
def ioWrites {V : Type} (steps : List (IOStep V)) : ℕ := (steps.filter isWriteStep).length

/-- Number of read I/O operations executed by `steps`. -/
def ioReads {V : Type} (steps : List (IOStep V)) : ℕ := (steps.filter isReadStep).length

/-- Total number of I/O operations (`ioWrites + ioReads`). -/
def ioTotal {V : Type} (steps : List (IOStep V)) : ℕ := ioWrites steps + ioReads steps

/-- Append additivity for `ioWrites`. -/
theorem ioWrites_append {V : Type} (s₁ s₂ : List (IOStep V)) :
    ioWrites (s₁ ++ s₂) = ioWrites s₁ + ioWrites s₂ := by simp [ioWrites, List.filter_append]

/-- Append additivity for `ioReads`. -/
theorem ioReads_append {V : Type} (s₁ s₂ : List (IOStep V)) :
    ioReads (s₁ ++ s₂) = ioReads s₁ + ioReads s₂ := by simp [ioReads, List.filter_append]

/-- Append additivity for `ioTotal`. -/
theorem ioTotal_append {V : Type} (s₁ s₂ : List (IOStep V)) :
    ioTotal (s₁ ++ s₂) = ioTotal s₁ + ioTotal s₂ := by
  unfold ioTotal; rw [ioWrites_append, ioReads_append]; omega

private theorem ioFilter_eq_card_filter {V : Type} (p : IOStep V → Bool) (steps : List (IOStep V)) :
    (steps.filter p).length = (Finset.univ.filter fun t : Fin steps.length => p (steps.get t) = true).card := by
  induction steps with
  | nil => simp
  | cons s ss ih =>
      rw [List.filter_cons, Finset.card_filter]; dsimp only [List.length_cons]
      rw [Fin.sum_univ_succ, ← Finset.card_filter]
      cases h : p s with
      | true => simp [h, ih, Nat.add_comm]
      | false => simp [h, ih]

/-- Counting write steps via `Fin steps.length` filter. -/
theorem ioWrites_eq_card_filter {V : Type} (steps : List (IOStep V)) :
    ioWrites steps = (Finset.univ.filter fun t : Fin steps.length => isWriteStep (steps.get t) = true).card :=
  ioFilter_eq_card_filter isWriteStep steps

/-- Counting read steps via `Fin steps.length` filter. -/
theorem ioReads_eq_card_filter {V : Type} (steps : List (IOStep V)) :
    ioReads steps = (Finset.univ.filter fun t : Fin steps.length => isReadStep (steps.get t) = true).card :=
  ioFilter_eq_card_filter isReadStep steps

/-- A complete valid I/O computation of DAG `G` with cache size `M`: starts at `(∅, G.inputs)`,
maintains `cache.card ≤ M` at every step, and places all outputs in slow memory at the end. -/
structure IOComp {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (M : ℕ) where
  -- Sequence of atomic I/O steps.
  steps : List (IOStep V)
  -- Every step is valid for cache size `M`.
  valid : validIOSteps G M (initIOState G) steps
  -- All outputs of `G` reside in slow memory upon termination.
  outputs_in_slow : G.outputs ⊆ (ioStateAt G steps steps.length).slow

/-- Write I/O count of an `IOComp`. -/
def IOComp.writes {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M : ℕ}
    (c : IOComp G M) : ℕ := ioWrites c.steps

/-- Read I/O count of an `IOComp`. -/
def IOComp.reads {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M : ℕ}
    (c : IOComp G M) : ℕ := ioReads c.steps

/-- Total I/O count of an `IOComp`. -/
def IOComp.total {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {M : ℕ}
    (c : IOComp G M) : ℕ := ioTotal c.steps

/-- Any non-input vertex present in cache or slow memory at time `t` must have been computed at
some strictly earlier step `tc < t`. -/
theorem exists_compute_of_mem_cache_or_slow {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M : ℕ} (comp : IOComp G M) {w : V} (hw_not_in : w ∉ G.inputs) :
    ∀ (t : ℕ) (ht_le : t ≤ comp.steps.length),
      (w ∈ (ioStateAt G comp.steps t).cache ∨ w ∈ (ioStateAt G comp.steps t).slow) →
      ∃ (tc : ℕ) (htc : tc < t), comp.steps.get ⟨tc, by omega⟩ = .compute w := by
  intro t
  induction t with
  | zero =>
      intro _ h0
      rcases h0 with hc | hs
      · simp [ioStateAt, initIOState, runIOSteps] at hc
      · simp only [ioStateAt, List.take_zero, runIOSteps, initIOState] at hs
        exact absurd hs hw_not_in
  | succ t iht =>
      intro ht_le hor
      have hlt_t : t < comp.steps.length := by omega
      have hstep := validIOStep_at comp.valid hlt_t
      rw [ioStateAt_succ G comp.steps hlt_t] at hor
      cases hm : comp.steps.get ⟨t, hlt_t⟩ with
      | compute x =>
          rw [hm] at hor
          rcases hor with hc | hs
          · rcases Finset.mem_insert.mp hc with rfl | hold
            · exact ⟨t, Nat.lt_succ_self t, hm⟩
            · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inl hold); exact ⟨tc, by omega, hcm⟩
          · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inr hs); exact ⟨tc, by omega, hcm⟩
      | read x =>
          rw [hm] at hor hstep
          rcases hor with hc | hs
          · rcases Finset.mem_insert.mp hc with rfl | hold
            · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inr hstep.1); exact ⟨tc, by omega, hcm⟩
            · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inl hold); exact ⟨tc, by omega, hcm⟩
          · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inr hs); exact ⟨tc, by omega, hcm⟩
      | write x =>
          rw [hm] at hor hstep
          rcases hor with hc | hs
          · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inl hc); exact ⟨tc, by omega, hcm⟩
          · rcases Finset.mem_insert.mp hs with rfl | hold
            · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inl hstep); exact ⟨tc, by omega, hcm⟩
            · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inr hold); exact ⟨tc, by omega, hcm⟩
      | discard x =>
          rw [hm] at hor
          rcases hor with hc | hs
          · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inl (Finset.mem_of_mem_erase hc))
            exact ⟨tc, by omega, hcm⟩
          · obtain ⟨tc, htc, hcm⟩ := iht (by omega) (Or.inr hs); exact ⟨tc, by omega, hcm⟩

/-- Under `Disjoint G.inputs G.outputs`, every vertex `v` of `G` is loaded into cache at some step
(`read v` if `v ∈ G.inputs`, `compute v` if `v ∉ G.inputs`). -/
theorem exists_visitAction_of_ioComp {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M : ℕ} (hdisj : Disjoint G.inputs G.outputs) (comp : IOComp G M) :
    ∀ v : V, ∃ (t : ℕ) (ht : t < comp.steps.length),
      (v ∈ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .read v) ∨
      (v ∉ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .compute v) := by
  have hcache : ∀ v : V, ∃ (t : ℕ) (_ht : t ≤ comp.steps.length), v ∈ (ioStateAt G comp.steps t).cache := by
    have haux : ∀ (d : ℕ) (v : V), Finset.univ.sup G.rank - G.rank v ≤ d →
        ∃ (t : ℕ) (_ht : t ≤ comp.steps.length), v ∈ (ioStateAt G comp.steps t).cache := by
      intro d
      induction d with
      | zero =>
          intro v hv
          have hv_out : v ∈ G.outputs := by
            rw [VisitDAG.mem_outputs]; ext w
            simp only [VisitDAG.mem_suc, Finset.notMem_empty, iff_false]
            intro hvw
            have hlt := G.acyclic v w hvw
            have hle := Finset.le_sup (f := G.rank) (Finset.mem_univ w)
            omega
          have hv_not_in : v ∉ G.inputs := Finset.disjoint_right.mp hdisj hv_out
          obtain ⟨tw, htw, hw⟩ := exists_write_of_mem_slow G comp.steps le_rfl hv_not_in
            (comp.outputs_in_slow hv_out)
          have hval := validIOStep_at comp.valid htw
          rw [hw] at hval
          exact ⟨tw, by omega, hval⟩
      | succ d ih =>
          intro v hv
          by_cases hv_out : v ∈ G.outputs
          · have hv_not_in : v ∉ G.inputs := Finset.disjoint_right.mp hdisj hv_out
            obtain ⟨tw, htw, hw⟩ := exists_write_of_mem_slow G comp.steps le_rfl hv_not_in
              (comp.outputs_in_slow hv_out)
            have hval := validIOStep_at comp.valid htw
            rw [hw] at hval
            exact ⟨tw, by omega, hval⟩
          · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr
              (by simpa [VisitDAG.mem_outputs] using hv_out)
            have hvw : G.edge v w = true := (G.mem_suc v w).mp hw
            have hlt := G.acyclic v w hvw
            have hle := Finset.le_sup (f := G.rank) (Finset.mem_univ w)
            obtain ⟨tw, htw, hw_in_cache⟩ := ih w (by omega)
            have hw_not_in : w ∉ G.inputs := by
              intro hw_in
              have hpre0 := (G.mem_inputs w).mp hw_in
              exact Finset.notMem_empty v (hpre0 ▸ (G.mem_pre v w).mpr hvw)
            obtain ⟨tc, htc, hcm⟩ := exists_compute_of_mem_cache_or_slow comp hw_not_in tw htw (Or.inl hw_in_cache)
            have hval := validIOStep_at comp.valid (by omega : tc < comp.steps.length)
            rw [hcm] at hval
            exact ⟨tc, by omega, hval.2.1 ((G.mem_pre v w).mpr hvw)⟩
    intro v; exact haux (Finset.univ.sup G.rank - G.rank v) v le_rfl
  intro v
  obtain ⟨t0, ht0, hv_cache⟩ := hcache v
  by_cases hvin : v ∈ G.inputs
  · obtain ⟨t, ht, _, _, hact⟩ := exists_load_of_cache_gain G comp.steps (Nat.zero_le t0) ht0
      (by simp [ioStateAt, initIOState, runIOSteps]) hv_cache
    rcases hact with hcomp | hread
    · have hval := validIOStep_at comp.valid ht; rw [hcomp] at hval; exact absurd hvin hval.1
    · exact ⟨t, ht, Or.inl ⟨hvin, hread⟩⟩
  · obtain ⟨tc, htc, hcm⟩ := exists_compute_of_mem_cache_or_slow comp hvin t0 ht0 (Or.inl hv_cache)
    exact ⟨tc, by omega, Or.inr ⟨hvin, hcm⟩⟩

/-- Backward I/O visit extraction step: appends `v` when processing `compute v` (`v ∉ G.inputs`) or
`read v` (`v ∈ G.inputs`), provided `v ∉ vis` and `v` is `r`-enabled in `G.rev` by `vis`. -/
noncomputable def extractIOVisitStep {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (vis : List V) : IOStep V → List V
  | .compute v => by
      classical
      exact if v ∉ G.inputs ∧ v ∉ vis ∧ EnabledBy r vis.toFinset v then vis ++ [v] else vis
  | .read v => by
      classical
      exact if v ∈ G.inputs ∧ v ∉ vis ∧ EnabledBy r vis.toFinset v then vis ++ [v] else vis
  | .write _ => vis
  | .discard _ => vis

/-- Left-fold scanning a reversed list of I/O steps. -/
noncomputable def extractIOVisitAux {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (vis : List V) : List (IOStep V) → List V
  | [] => vis
  | s :: ss => extractIOVisitAux G r (extractIOVisitStep G r vis s) ss

/-- Complete backward visit extraction mapping an I/O step list of `G` to an `r`-visit of `G.rev`. -/
noncomputable def extractIOVisit {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) : List V :=
  extractIOVisitAux G r [] steps.reverse

/-- Partial visited prefix after scanning the last `k` steps of `steps` in reverse. -/
noncomputable def ioVisAfter {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) (k : ℕ) : List V :=
  extractIOVisitAux G r [] (steps.reverse.take k)

/-- Append law for `extractIOVisitAux`. -/
theorem extractIOVisitAux_append {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (vis : List V) (s₁ s₂ : List (IOStep V)) :
    extractIOVisitAux G r vis (s₁ ++ s₂) =
      extractIOVisitAux G r (extractIOVisitAux G r vis s₁) s₂ := by
  induction s₁ generalizing vis with
  | nil => rfl
  | cons s ss ih => exact ih (extractIOVisitStep G r vis s)

/-- `extractIOVisitStep` preserves `IsVisitSeq G.rev r`. -/
theorem extractIOVisitStep_isVisitSeq {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) {vis : List V} (hvis : IsVisitSeq G.rev r vis) (s : IOStep V) :
    IsVisitSeq G.rev r (extractIOVisitStep G r vis s) := by
  cases s with
  | compute v =>
      classical dsimp only [extractIOVisitStep]; split_ifs with h
      · exact isVisitSeq_append_singleton hvis h.2.1 h.2.2
      · exact hvis
  | read v =>
      classical dsimp only [extractIOVisitStep]; split_ifs with h
      · exact isVisitSeq_append_singleton hvis h.2.1 h.2.2
      · exact hvis
  | write _ => exact hvis
  | discard _ => exact hvis

/-- `extractIOVisitAux` preserves `IsVisitSeq G.rev r`. -/
theorem extractIOVisitAux_isVisitSeq {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) {vis : List V} (hvis : IsVisitSeq G.rev r vis) (ss : List (IOStep V)) :
    IsVisitSeq G.rev r (extractIOVisitAux G r vis ss) := by
  induction ss generalizing vis with
  | nil => exact hvis
  | cons s ss ih => exact ih (extractIOVisitStep_isVisitSeq G r hvis s)

/-- `extractIOVisitStep` extends `vis` as a prefix. -/
theorem extractIOVisitStep_prefix {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (vis : List V) (s : IOStep V) :
    vis <+: extractIOVisitStep G r vis s := by
  cases s with
  | compute v => classical dsimp only [extractIOVisitStep]; split_ifs; exact ⟨[v], rfl⟩; exact List.prefix_rfl
  | read v => classical dsimp only [extractIOVisitStep]; split_ifs; exact ⟨[v], rfl⟩; exact List.prefix_rfl
  | write _ => exact List.prefix_rfl
  | discard _ => exact List.prefix_rfl

/-- `extractIOVisitAux` extends `vis` as a prefix. -/
theorem extractIOVisitAux_prefix {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (vis : List V) (ss : List (IOStep V)) :
    vis <+: extractIOVisitAux G r vis ss := by
  induction ss generalizing vis with
  | nil => exact List.prefix_rfl
  | cons s ss ih => exact (extractIOVisitStep_prefix G r vis s).trans (ih _)

/-- `ioVisAfter` is prefix-monotone in `k`. -/
theorem ioVisAfter_prefix_mono {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) :
    ioVisAfter G r steps k₁ <+: ioVisAfter G r steps k₂ := by
  unfold ioVisAfter
  have hsplit : steps.reverse.take k₂ =
      steps.reverse.take k₁ ++ (steps.reverse.take k₂).drop k₁ := by
    conv_lhs => rw [← List.take_append_drop k₁ (steps.reverse.take k₂)]
    rw [List.take_take, Nat.min_eq_left h12]
  rw [hsplit, extractIOVisitAux_append]
  exact extractIOVisitAux_prefix G r _ _

/-- One-step update law for `ioVisAfter`. -/
theorem ioVisAfter_succ {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) {k : ℕ} (hk : k < steps.length) :
    ioVisAfter G r steps (k + 1) =
      extractIOVisitStep G r (ioVisAfter G r steps k)
        (steps.get ⟨steps.length - 1 - k, by omega⟩) := by
  unfold ioVisAfter
  have hk' : k < steps.reverse.length := by simpa using hk
  rw [List.take_succ_eq_append_getElem hk', extractIOVisitAux_append]
  simp only [extractIOVisitAux]
  have hrev : steps.reverse[k]'hk' = steps[steps.length - 1 - k]'(by omega) := List.getElem_reverse hk'
  rw [hrev]; rfl

/-- `ioVisAfter G r steps steps.length = extractIOVisit G r steps`. -/
theorem ioVisAfter_length {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) :
    ioVisAfter G r steps steps.length = extractIOVisit G r steps := by
  unfold ioVisAfter extractIOVisit
  rw [List.take_of_length_le (by simp)]

/-- At each backward step, `ioVisAfter` grows in length by at most `1`. -/
theorem ioVisAfter_length_succ_le {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) {k : ℕ} (hk : k < steps.length) :
    (ioVisAfter G r steps (k + 1)).length ≤ (ioVisAfter G r steps k).length + 1 := by
  rw [ioVisAfter_succ G r steps hk]
  cases steps.get ⟨steps.length - 1 - k, by omega⟩ with
  | compute v => classical dsimp only [extractIOVisitStep]; split_ifs <;> simp
  | read v => classical dsimp only [extractIOVisitStep]; split_ifs <;> simp
  | write _ => exact Nat.le_succ _
  | discard _ => exact Nat.le_succ _

/-- Every vertex in `ioVisAfter G r steps k` was added at a unique step `t ≥ T - k` executing
`read v` (if `v ∈ G.inputs`) or `compute v` (if `v ∉ G.inputs`). -/
theorem exists_step_of_mem_ioVisAfter {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (steps : List (IOStep V)) :
    ∀ {k : ℕ} (_hk : k ≤ steps.length) {v : V},
      v ∈ ioVisAfter G r steps k →
      ∃ (t : ℕ) (ht : t < steps.length),
        steps.length - k ≤ t ∧
        ((v ∈ G.inputs ∧ steps.get ⟨t, ht⟩ = .read v) ∨
          (v ∉ G.inputs ∧ steps.get ⟨t, ht⟩ = .compute v)) ∧
        v ∉ ioVisAfter G r steps (steps.length - 1 - t) ∧
        ioVisAfter G r steps (steps.length - t) =
          ioVisAfter G r steps (steps.length - 1 - t) ++ [v] := by
  intro k hk
  induction k with
  | zero => intro v hv; simp [ioVisAfter, extractIOVisitAux] at hv
  | succ k ih =>
      intro v hv
      have hklt : k < steps.length := by omega
      rw [ioVisAfter_succ G r steps hklt] at hv
      by_cases hprev : v ∈ ioVisAfter G r steps k
      · obtain ⟨t, ht, hge, hact, hnot, happ⟩ := ih (by omega) hprev
        exact ⟨t, ht, by omega, hact, hnot, happ⟩
      · cases hm : steps.get ⟨steps.length - 1 - k, by omega⟩ with
        | write _ => rw [hm] at hv; exact absurd hv hprev
        | discard _ => rw [hm] at hv; exact absurd hv hprev
        | compute u =>
            classical rw [hm] at hv; dsimp only [extractIOVisitStep] at hv
            split_ifs at hv with hcond
            · rcases List.mem_append.mp hv with h1 | h2
              · exact absurd h1 hprev
              · have huv : v = u := List.mem_singleton.mp h2; subst huv
                refine ⟨steps.length - 1 - k, by omega, by omega, Or.inr ⟨hcond.1, hm⟩, ?_, ?_⟩
                · rw [show steps.length - 1 - (steps.length - 1 - k) = k by omega]; exact hprev
                · rw [show steps.length - (steps.length - 1 - k) = k + 1 by omega,
                    show steps.length - 1 - (steps.length - 1 - k) = k by omega,
                    ioVisAfter_succ G r steps hklt, hm]
                  dsimp only [extractIOVisitStep]
                  simp [hcond]
            · exact absurd hv hprev
        | read u =>
            classical rw [hm] at hv; dsimp only [extractIOVisitStep] at hv
            split_ifs at hv with hcond
            · rcases List.mem_append.mp hv with h1 | h2
              · exact absurd h1 hprev
              · have huv : v = u := List.mem_singleton.mp h2; subst huv
                refine ⟨steps.length - 1 - k, by omega, by omega, Or.inl ⟨hcond.1, hm⟩, ?_, ?_⟩
                · rw [show steps.length - 1 - (steps.length - 1 - k) = k by omega]; exact hprev
                · rw [show steps.length - (steps.length - 1 - k) = k + 1 by omega,
                    show steps.length - 1 - (steps.length - 1 - k) = k by omega,
                    ioVisAfter_succ G r steps hklt, hm]
                  dsimp only [extractIOVisitStep]
                  simp [hcond]
            · exact absurd hv hprev

/-- Under `Disjoint G.inputs G.outputs`, `extractIOVisit G r comp.steps` is a complete `r`-visit of
`G.rev`. -/
theorem extractIOVisit_isVisit {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M : ℕ} (hdisj : Disjoint G.inputs G.outputs)
    (r : VisitRule G.rev) (comp : IOComp G M) :
    IsVisit G.rev r (extractIOVisit G r comp.steps) := by
  have hseq : IsVisitSeq G.rev r (extractIOVisit G r comp.steps) :=
    extractIOVisitAux_isVisitSeq G r (isVisitSeq_nil G.rev r) comp.steps.reverse
  have hall : ∀ v : V, v ∈ extractIOVisit G r comp.steps := by
    by_contra hnot
    push Not at hnot
    classical
    -- For every vertex `v`, let `tFirst v` be its earliest visit-action time (`read v` or `compute v`).
    have hex_act := exists_visitAction_of_ioComp hdisj comp
    let tFirst : V → ℕ := fun v => Nat.find (hex_act v)
    let Unvis : Finset V := Finset.univ.filter fun v => v ∉ extractIOVisit G r comp.steps
    obtain ⟨v0, hv0⟩ := hnot
    have hUnvis_ne : Unvis.Nonempty := ⟨v0, Finset.mem_filter.mpr ⟨Finset.mem_univ v0, hv0⟩⟩
    obtain ⟨u, huU, humax⟩ := Finset.exists_max_image Unvis tFirst hUnvis_ne
    have hu_not : u ∉ extractIOVisit G r comp.steps := (Finset.mem_filter.mp huU).2
    obtain ⟨htu, hu_act⟩ := Nat.find_spec (hex_act u)
    change tFirst u < comp.steps.length at htu
    have hnot_en : ¬ EnabledBy r (ioVisAfter G r comp.steps (comp.steps.length - 1 - tFirst u)).toFinset u := by
      intro hen
      have hklt : comp.steps.length - 1 - tFirst u < comp.steps.length := by omega
      have hsucc := ioVisAfter_succ G r comp.steps hklt
      have hidx : comp.steps.length - 1 - (comp.steps.length - 1 - tFirst u) = tFirst u := by omega
      have hnot_prev : u ∉ ioVisAfter G r comp.steps (comp.steps.length - 1 - tFirst u) := fun hm => by
        have h1 := (ioVisAfter_prefix_mono G r comp.steps
          (by omega : comp.steps.length - 1 - tFirst u ≤ comp.steps.length)).subset hm
        rw [ioVisAfter_length] at h1
        exact hu_not h1
      have hu_in_next : u ∈ ioVisAfter G r comp.steps (comp.steps.length - 1 - tFirst u + 1) := by
        rw [hsucc]
        have hstepEq : comp.steps.get ⟨comp.steps.length - 1 - (comp.steps.length - 1 - tFirst u), by omega⟩ =
            comp.steps.get ⟨tFirst u, htu⟩ := by congr 1; exact Fin.ext hidx
        rw [hstepEq]
        rcases hu_act with ⟨huin, hread⟩ | ⟨hunin, hcomp⟩
        · rw [hread]; dsimp only [extractIOVisitStep]
          simp only [huin, hnot_prev, hen, not_false_eq_true, and_self, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton_self u)
        · rw [hcomp]; dsimp only [extractIOVisitStep]
          simp only [hunin, hnot_prev, hen, not_false_eq_true, and_self, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton_self u)
      have hu_in_all := (ioVisAfter_prefix_mono G r comp.steps
        (by omega : comp.steps.length - 1 - tFirst u + 1 ≤ comp.steps.length)).subset hu_in_next
      rw [ioVisAfter_length] at hu_in_all
      exact hu_not hu_in_all
    obtain ⟨Q, hQ⟩ := r.nonempty u
    have hnot_sub : ¬ Q ⊆ (ioVisAfter G r comp.steps (comp.steps.length - 1 - tFirst u)).toFinset :=
      fun hsub => hnot_en ⟨Q, hQ, hsub⟩
    rw [Finset.not_subset] at hnot_sub
    obtain ⟨w, hwQ, hw_not_vis⟩ := hnot_sub
    have hwu_rev : w ∈ G.rev.pre u := r.subset_pre u Q hQ hwQ
    have huw : G.edge u w = true := (G.rev.mem_pre w u).mp hwu_rev
    -- Every `compute w` happens strictly after `tFirst u` (since `u ∈ G.pre w` must be in cache!).
    have hw_not_in : w ∉ G.inputs := by
      intro hwin
      exact Finset.notMem_empty u (((G.mem_inputs w).mp hwin) ▸ (G.mem_pre u w).mpr huw)
    have ht_lt : tFirst u < tFirst w := by
      obtain ⟨htw, hw_act⟩ := Nat.find_spec (hex_act w)
      change tFirst w < comp.steps.length at htw
      have hw_comp : comp.steps.get ⟨tFirst w, htw⟩ = .compute w :=
        hw_act.resolve_left (fun h => hw_not_in h.1) |>.2
      have hvalw := validIOStep_at comp.valid htw
      rw [hw_comp] at hvalw
      have hu_cache : u ∈ (ioStateAt G comp.steps (tFirst w)).cache :=
        hvalw.2.1 ((G.mem_pre u w).mpr huw)
      obtain ⟨t', ht', _, ht'_lt, hact'⟩ := exists_load_of_cache_gain G comp.steps (Nat.zero_le _)
        (Nat.le_of_lt htw) (by simp [ioStateAt, initIOState, runIOSteps]) hu_cache
      have hu_ge : tFirst u ≤ t' := by
        by_cases huin : u ∈ G.inputs
        · rcases hact' with hc | hr
          · have hv' := validIOStep_at comp.valid ht'; rw [hc] at hv'; exact absurd huin hv'.1
          · exact Nat.find_min' (hex_act u) ⟨ht', Or.inl ⟨huin, hr⟩⟩
        · rcases hact' with hc | hr
          · exact Nat.find_min' (hex_act u) ⟨ht', Or.inr ⟨huin, hc⟩⟩
          · have hv' := validIOStep_at comp.valid ht'; rw [hr] at hv'
            obtain ⟨tc, htc, hcm⟩ :=
              exists_compute_of_mem_cache_or_slow comp huin t' (Nat.le_of_lt ht') (Or.inr hv'.1)
            exact le_trans (Nat.find_min' (hex_act u) ⟨by omega, Or.inr ⟨huin, hcm⟩⟩) (Nat.le_of_lt htc)
      omega
    -- By maximality of `u` in `Unvis`, `w` MUST be in `extractIOVisit G r comp.steps`!
    have hw_vis : w ∈ extractIOVisit G r comp.steps := by
      by_contra hw_unvis
      have hle := humax w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw_unvis⟩)
      omega
    rw [← ioVisAfter_length] at hw_vis
    obtain ⟨tw, htw, _, hw_act, _, hw_app⟩ := exists_step_of_mem_ioVisAfter G r comp.steps le_rfl hw_vis
    have htw_ge : tFirst w ≤ tw := Nat.find_min' (hex_act w) ⟨htw, hw_act⟩
    have hw_in_prev : w ∈ ioVisAfter G r comp.steps (comp.steps.length - 1 - tFirst u) := by
      have hw_at : w ∈ ioVisAfter G r comp.steps (comp.steps.length - tw) := by
        rw [hw_app]; exact List.mem_append_right _ (List.mem_singleton_self w)
      exact (ioVisAfter_prefix_mono G r comp.steps (by omega : comp.steps.length - tw ≤
        comp.steps.length - 1 - tFirst u)).subset hw_at
    exact hw_not_vis (List.mem_toFinset.mpr hw_in_prev)
  refine ⟨hseq, ?_⟩
  rw [← List.toFinset_card_of_nodup hseq.1]
  have huniv : (extractIOVisit G r comp.steps).toFinset = Finset.univ := by
    ext v; simp [hall v]
  rw [huniv, Finset.card_univ]

/-- Exact timestamp `τ(g) < T` at which `ψ[g]` is appended during backward visit extraction,
together with monotonicity `g₁ < g₂ → τ(g₂) < τ(g₁)` and prefix alignment. -/
theorem exists_ioVisit_timestamps {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M : ℕ} (hdisj : Disjoint G.inputs G.outputs)
    (r : VisitRule G.rev) (comp : IOComp G M) :
    let ψ := extractIOVisit G r comp.steps
    ∃ (τ : ℕ → ℕ) (hτ_lt : ∀ g < ψ.length, τ g < comp.steps.length),
      (∀ g₁ g₂, g₁ < g₂ → g₂ < ψ.length → τ g₂ < τ g₁) ∧
      (∀ (g : ℕ) (hg : g < ψ.length),
        let v := ψ.get ⟨g, hg⟩
        ((v ∈ G.inputs ∧ comp.steps.get ⟨τ g, hτ_lt g hg⟩ = .read v) ∨
          (v ∉ G.inputs ∧ comp.steps.get ⟨τ g, hτ_lt g hg⟩ = .compute v))) ∧
      (∀ g < ψ.length, ioVisAfter G r comp.steps (comp.steps.length - 1 - τ g) = ψ.take g) ∧
      (∀ g < ψ.length, ioVisAfter G r comp.steps (comp.steps.length - τ g) = ψ.take (g + 1)) := by
  intro ψ
  have hvis := extractIOVisit_isVisit hdisj r comp
  have hex : ∀ (g : ℕ) (hg : g < ψ.length),
      ∃ (t : ℕ) (ht : t < comp.steps.length),
        let v := ψ.get ⟨g, hg⟩
        ((v ∈ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .read v) ∨
          (v ∉ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .compute v)) ∧
        ioVisAfter G r comp.steps (comp.steps.length - 1 - t) = ψ.take g ∧
        ioVisAfter G r comp.steps (comp.steps.length - t) = ψ.take (g + 1) := by
    intro g hg
    let v := ψ.get ⟨g, hg⟩
    have hv_mem : v ∈ ioVisAfter G r comp.steps comp.steps.length := by
      rw [ioVisAfter_length]; exact List.getElem_mem hg
    obtain ⟨t, ht, _, hact, hnot, happ⟩ := exists_step_of_mem_ioVisAfter G r comp.steps le_rfl hv_mem
    have hpre1 : ioVisAfter G r comp.steps (comp.steps.length - 1 - t) <+: ψ := by
      dsimp only [ψ]; rw [← ioVisAfter_length]; exact ioVisAfter_prefix_mono G r comp.steps (by omega)
    have hpre2 : ioVisAfter G r comp.steps (comp.steps.length - t) <+: ψ := by
      dsimp only [ψ]; rw [← ioVisAfter_length]; exact ioVisAfter_prefix_mono G r comp.steps (by omega)
    set m := (ioVisAfter G r comp.steps (comp.steps.length - 1 - t)).length
    have hm_eq : ioVisAfter G r comp.steps (comp.steps.length - 1 - t) = ψ.take m := by
      rcases hpre1 with ⟨rest, hrest⟩
      rw [← hrest, List.take_left]
    have hm1_eq : ioVisAfter G r comp.steps (comp.steps.length - t) = ψ.take (m + 1) := by
      rcases hpre2 with ⟨rest, hrest⟩
      have hlen : (ioVisAfter G r comp.steps (comp.steps.length - t)).length = m + 1 := by
        rw [happ, List.length_append, List.length_singleton]
      rw [← hrest, ← hlen, List.take_left]
    have hmlt : m < ψ.length := by
      have hle := hpre2.length_le; rw [happ, List.length_append, List.length_singleton] at hle; omega
    have hv_at_m : ψ.get ⟨m, hmlt⟩ = v := by
      change ψ[m]'hmlt = v
      have h1 : (ioVisAfter G r comp.steps (comp.steps.length - t))[m]'(by
          rw [happ, List.length_append, List.length_singleton]; exact Nat.lt_succ_self m) = v := by
        simp [happ, m]
      have h2 : (ψ.take (m + 1))[m]'(by rw [List.length_take]; omega) = ψ[m]'hmlt := List.getElem_take
      have hget_eq : ∀ {l₁ l₂ : List V} (heq : l₁ = l₂) (hl : m < l₁.length),
          l₁[m]'hl = l₂[m]'(heq ▸ hl) := fun heq hl => by subst heq; rfl
      exact h2.symm.trans ((hget_eq hm1_eq.symm _).trans h1)
    have hmg : m = g := by
      have hinj := List.nodup_iff_injective_getElem.mp hvis.1.1
      exact congrArg Fin.val (hinj (a₁ := ⟨m, hmlt⟩) (a₂ := ⟨g, hg⟩) hv_at_m)
    subst hmg
    exact ⟨t, ht, hact, hm_eq, hm1_eq⟩
  classical
  let τ : ℕ → ℕ := fun g => if hg : g < ψ.length then (hex g hg).choose else 0
  have hτ_lt : ∀ g < ψ.length, τ g < comp.steps.length := fun g hg => by
    dsimp only [τ]; simp only [hg, ↓reduceDIte]; exact (hex g hg).choose_spec.choose
  have hspec : ∀ (g : ℕ) (hg : g < ψ.length),
      let v := ψ.get ⟨g, hg⟩
      (((v ∈ G.inputs ∧ comp.steps.get ⟨τ g, hτ_lt g hg⟩ = .read v) ∨
        (v ∉ G.inputs ∧ comp.steps.get ⟨τ g, hτ_lt g hg⟩ = .compute v)) ∧
        ioVisAfter G r comp.steps (comp.steps.length - 1 - τ g) = ψ.take g ∧
        ioVisAfter G r comp.steps (comp.steps.length - τ g) = ψ.take (g + 1)) := by
    intro g hg
    have hs := (hex g hg).choose_spec.choose_spec
    have hτ : τ g = (hex g hg).choose := by dsimp only [τ]; simp only [hg, ↓reduceDIte]
    have hfin : (⟨τ g, hτ_lt g hg⟩ : Fin comp.steps.length) =
        ⟨(hex g hg).choose, (hex g hg).choose_spec.choose⟩ := Fin.ext hτ
    refine ⟨?_, hτ ▸ hs.2.1, hτ ▸ hs.2.2⟩
    rw [hfin]; exact hs.1
  refine ⟨τ, hτ_lt, fun g₁ g₂ h12 h2 => ?_, fun g hg => (hspec g hg).1,
    fun g hg => (hspec g hg).2.1, fun g hg => (hspec g hg).2.2⟩
  · by_contra hge; push Not at hge
    have h1 := hτ_lt g₁ (lt_trans h12 h2); have h2' := hτ_lt g₂ h2
    have hpre := ioVisAfter_prefix_mono G r comp.steps
      (by omega : comp.steps.length - τ g₂ ≤ comp.steps.length - τ g₁)
    rw [(hspec g₂ h2).2.2, (hspec g₁ (lt_trans h12 h2)).2.2] at hpre
    have hlen := hpre.length_le
    simp only [List.length_take] at hlen; omega

/-- Dominator set in `G` (Hong-Kung 1981 / BD22 Sec. 5.3): `D` intersects every directed path in `G`
from an input vertex of `G` to a vertex in `U`. -/
def IsDominator {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (U D : Finset V) : Prop :=
  ∀ (p : List V) (a v : V),
    G.IsPath p → p.head? = some a → a ∈ G.inputs → p.getLast? = some v → v ∈ U →
      ∃ w ∈ p, w ∈ D

/-- Post-dominator set in `H` (BD22 Definition 17): `P` intersects every directed path in `H` from
a vertex in `U` to an output vertex of `H`. -/
def IsPostDominator {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V)
    (U P : Finset V) : Prop :=
  ∀ (p : List V) (v o : V),
    H.IsPath p → p.head? = some v → v ∈ U → p.getLast? = some o → o ∈ H.outputs →
      ∃ w ∈ p, w ∈ P

/-- Exact duality between post-dominators in `G.rev` and dominators in `G` (BD22 p. 18). -/
theorem isPostDominator_rev_iff {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (U P : Finset V) :
    IsPostDominator G.rev U P ↔ IsDominator G U P := by
  constructor
  · intro hpd p a v hp hhead ha hlast hv
    have hp_rev : G.rev.IsPath p.reverse := G.isPath_reverse_rev p hp
    have hhead_rev : p.reverse.head? = some v := by rw [List.head?_reverse]; exact hlast
    have hlast_rev : p.reverse.getLast? = some a := by rw [List.getLast?_reverse]; exact hhead
    have ha_out : a ∈ G.rev.outputs := by simpa using ha
    obtain ⟨w, hwp, hwP⟩ := hpd p.reverse v a hp_rev hhead_rev hv hlast_rev ha_out
    exact ⟨w, List.mem_reverse.mp hwp, hwP⟩
  · intro hd p v o hp hhead hv hlast ho
    have hp_rev : G.IsPath p.reverse := by
      have h1 := G.rev.isPath_reverse_rev p hp
      have hrr : G.rev.rev.edge = G.edge := by funext a b; rfl
      have hpath_eq : ∀ (q : List V), G.rev.rev.IsPath q → G.IsPath q := by
        intro q; induction q with
        | nil => intro h; exact h
        | cons x xs ih => cases xs with
          | nil => intro _; trivial
          | cons y ys => intro ⟨hxy, hrest⟩; exact ⟨by rw [← hrr]; exact hxy, ih hrest⟩
      exact hpath_eq p.reverse h1
    have hhead_rev : p.reverse.head? = some o := by rw [List.head?_reverse]; exact hlast
    have hlast_rev : p.reverse.getLast? = some v := by rw [List.getLast?_reverse]; exact hhead
    have ho_in : o ∈ G.inputs := by simpa using ho
    obtain ⟨w, hwp, hwP⟩ := hd p.reverse o v hp_rev hhead_rev ho_in hlast_rev hv
    exact ⟨w, List.mem_reverse.mp hwp, hwP⟩

/-- `U` itself is always a post-dominator of `U`. -/
theorem isPostDominator_self {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V)
    (U : Finset V) : IsPostDominator H U U := fun _ v _ _ hhead hv _ _ =>
  ⟨v, List.mem_of_head? hhead, hv⟩

/-- Minimum cardinality `pd_min(U)` of a post-dominator set of `U` in `H`. -/
noncomputable def minPD {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V)
    (U : Finset V) : ℕ := by
  classical
  exact Nat.find (show ∃ k : ℕ, ∃ P : Finset V, IsPostDominator H U P ∧ P.card ≤ k from
    ⟨U.card, U, isPostDominator_self H U, le_rfl⟩)

/-- Every post-dominator `P` of `U` has cardinality at least `minPD H U`. -/
theorem minPD_le_card {V : Type} [Fintype V] [DecidableEq V] {H : VisitDAG V}
    {U P : Finset V} (hP : IsPostDominator H U P) : minPD H U ≤ P.card := by
  classical exact Nat.find_min' _ ⟨P, hP, le_rfl⟩

/-- Attainment of `minPD H U`: there exists a post-dominator `P` of `U` with `P.card ≤ minPD H U`. -/
theorem exists_minPD {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V) (U : Finset V) :
    ∃ P : Finset V, IsPostDominator H U P ∧ P.card ≤ minPD H U := by
  classical exact Nat.find_spec (show ∃ k : ℕ, ∃ P : Finset V, IsPostDominator H U P ∧ P.card ≤ k from
    ⟨U.card, U, isPostDominator_self H U, le_rfl⟩)

/-- `minPD H ∅ = 0`. -/
theorem minPD_empty {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V) :
    minPD H ∅ = 0 :=
  Nat.eq_zero_of_le_zero (minPD_le_card (P := ∅) fun _ _ _ _ _ hv _ _ => absurd hv (Finset.notMem_empty _))

/-- Monotonicity of `minPD` under subset inclusion. -/
theorem minPD_mono {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V) {U₁ U₂ : Finset V}
    (h12 : U₁ ⊆ U₂) : minPD H U₁ ≤ minPD H U₂ := by
  obtain ⟨P, hP, hcard⟩ := exists_minPD H U₂
  exact le_trans (minPD_le_card fun p v o hp hh hv hl ho => hP p v o hp hh (h12 hv) hl ho) hcard

/-- A segment partition of a length-`n` visit into `k` consecutive nonempty half-open segments
`[cut j, cut (j + 1))` with `0 = cut 0 < cut 1 < ... < cut k = n`. -/
structure SegPartition (n : ℕ) where
  -- Number of segments `k`.
  k : ℕ
  -- Cut-point sequence `cut : Fin (k + 1) → ℕ`.
  cut : Fin (k + 1) → ℕ
  -- First cut is `0`.
  cut_zero : cut ⟨0, Nat.succ_pos k⟩ = 0
  -- Last cut is `n`.
  cut_last : cut ⟨k, Nat.lt_succ_self k⟩ = n
  -- Cuts are strictly increasing.
  strictMono : StrictMono cut

/-- Every cut point of `P : SegPartition n` is at most `n`. -/
theorem SegPartition.cut_le {n : ℕ} (P : SegPartition n) (i : Fin (P.k + 1)) : P.cut i ≤ n :=
  (P.strictMono.monotone (Fin.le_last i)).trans_eq P.cut_last

/-- Vertex finset of the half-open slice `ψ[h .. i)` (`(ψ.drop h).take (i - h)`). -/
def segFinset {V : Type} [DecidableEq V] (ψ : List V) (h i : ℕ) : Finset V :=
  ((ψ.drop h).take (i - h)).toFinset

/-- Membership characterization for `segFinset` on a nodup visit `ψ`. -/
theorem mem_segFinset_iff {V : Type} [DecidableEq V] {ψ : List V} {h i : ℕ}
    (hi : i ≤ ψ.length) (v : V) :
    v ∈ segFinset ψ h i ↔ ∃ (g : ℕ) (hg : g < ψ.length), h ≤ g ∧ g < i ∧ ψ.get ⟨g, hg⟩ = v := by
  unfold segFinset
  rw [List.mem_toFinset]
  constructor
  · intro hm
    obtain ⟨d, hd, hget⟩ := List.getElem_of_mem hm
    have hlen : ((ψ.drop h).take (i - h)).length = min (i - h) (ψ.length - h) := by
      rw [List.length_take, List.length_drop]
    have hlt : h + d < ψ.length := by omega
    refine ⟨h + d, hlt, by omega, by omega, ?_⟩
    change ψ[h + d]'hlt = v
    rw [← List.getElem_drop (i := h) (j := d) (h := by rw [List.length_drop]; omega)]
    rw [← List.getElem_take (h := hd)]
    exact hget
  · rintro ⟨g, hg, hlo, hhi, hget⟩
    have hd : g - h < ((ψ.drop h).take (i - h)).length := by
      rw [List.length_take, List.length_drop]; omega
    have hEq : ((ψ.drop h).take (i - h))[g - h]'hd = v := by
      rw [List.getElem_take, List.getElem_drop]
      have hadd : h + (g - h) = g := by omega
      have hidx : ψ[h + (g - h)]'(by omega) = ψ[g]'hg := by congr 1
      exact hidx.trans hget
    rw [← hEq]; exact List.getElem_mem hd

/-- Segments of a `SegPartition` on a nodup list `ψ` are pairwise disjoint. -/
theorem segFinset_pairwiseDisjoint {V : Type} [DecidableEq V] {ψ : List V}
    (hnd : ψ.Nodup) (P : SegPartition ψ.length) :
    Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.k)) : Set (Fin P.k))
      (fun j => segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) := by
  intro a _ b _ hne
  dsimp only [Function.onFun]; rw [Finset.disjoint_left]
  intro v hva hvb
  have ha_le : P.cut a.succ ≤ ψ.length := P.cut_le a.succ
  have hb_le : P.cut b.succ ≤ ψ.length := P.cut_le b.succ
  obtain ⟨ga, hga, halo, hahi, hgeta⟩ := (mem_segFinset_iff ha_le v).mp hva
  obtain ⟨gb, hgb, hblo, hbhi, hgetb⟩ := (mem_segFinset_iff hb_le v).mp hvb
  have hgab : ga = gb := congrArg Fin.val
    ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨ga, hga⟩) (a₂ := ⟨gb, hgb⟩)
      (hgeta.trans hgetb.symm))
  rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
  · have hcut : P.cut a.succ ≤ P.cut b.castSucc :=
      P.strictMono.monotone (show a.succ ≤ b.castSucc from by change a.val + 1 ≤ b.val; omega)
    omega
  · have hcut : P.cut b.succ ≤ P.cut a.castSucc :=
      P.strictMono.monotone (show b.succ ≤ a.castSucc from by change b.val + 1 ≤ a.val; omega)
    omega

/-- Entering boundary `B_r^{(ent)}(ψ(h .. i]) = (G.outputs ∪ B_r(ψ.take h)) ∩ segFinset ψ h i`
(BD22 Sec. 5.1, where `I_R = G.outputs`). -/
noncomputable def enteringBoundary {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (ψ : List V) (h i : ℕ) : Finset V := by
  classical
  exact (G.outputs ∪ visitBoundary G.rev r (ψ.take h).toFinset) ∩ segFinset ψ h i

/-- Write lower bound `W_r(P, ψ, M) = ∑_{j=0}^{k-1} (|B_r^{(ent)}(seg j)| - M)` (BD22 Eq. 1). -/
noncomputable def writeLB {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (r : VisitRule G.rev) (ψ : List V) (P : SegPartition ψ.length) (M : ℕ) : ℕ :=
  ∑ j : Fin P.k, ((enteringBoundary G r ψ (P.cut j.castSucc) (P.cut j.succ)).card - M)

/-- Read lower bound `R_r(P, ψ, M) = ∑_{j=0}^{k-1} (pd_min(seg j) - M)` (BD22 Eq. 3). -/
noncomputable def readLB {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (ψ : List V) (P : SegPartition ψ.length) (M : ℕ) : ℕ :=
  ∑ j : Fin P.k, (minPD G.rev (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) - M)

/-- **Lemma 14 / arXiv Lemma 18 (Visit Partition Lower Bound, with sentinel `τ_0 = T` and
`Disjoint G.inputs G.outputs`):** For every valid I/O computation `comp` of `G` with cache size `M`,
every visit rule `r` of `G.rev`, and every segment partition `P` of `ψ = extractIOVisit G r comp.steps`:
1. `writeLB G r ψ P M ≤ comp.writes`,
2. `writeLB G r ψ P M + G.inputs.card ≤ comp.reads + G.outputs.card`,
3. `readLB G ψ P M ≤ comp.reads`,
4. `writeLB G r ψ P M + max (readLB G ψ P M) (writeLB G r ψ P M + G.inputs.card - G.outputs.card) ≤ comp.total`. -/
theorem bd22_lem14_visit_partition {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M : ℕ} (hdisj : Disjoint G.inputs G.outputs)
    (r : VisitRule G.rev) (comp : IOComp G M)
    (P : SegPartition (extractIOVisit G r comp.steps).length) :
    let ψ := extractIOVisit G r comp.steps
    let W := writeLB G r ψ P M
    let R := readLB G ψ P M
    W ≤ comp.writes ∧
      W + G.inputs.card ≤ comp.reads + G.outputs.card ∧
      R ≤ comp.reads ∧
      W + max R (W + G.inputs.card - G.outputs.card) ≤ comp.total := by
  intro ψ W R
  have hψ_len_eq : ψ.length = (extractIOVisit G r comp.steps).length := rfl
  have hvis := extractIOVisit_isVisit hdisj r comp
  obtain ⟨τ, hτ_lt, hτ_dec, hτ_act, hτ_pre, hτ_post⟩ := exists_ioVisit_timestamps hdisj r comp
  change ∀ g < ψ.length, τ g < comp.steps.length at hτ_lt
  change ∀ g₁ g₂, g₁ < g₂ → g₂ < ψ.length → τ g₂ < τ g₁ at hτ_dec
  -- Sentinel upper timestamp `τHi h`: `T` when `h = 0`, `τ (h - 1)` when `h > 0`.
  let τHi : ℕ → ℕ := fun h => if h = 0 then comp.steps.length else τ (h - 1)
  have hτHi_le : ∀ h ≤ ψ.length, τHi h ≤ comp.steps.length := fun h hh => by
    dsimp only [τHi]; split_ifs with h0
    · exact le_rfl
    · exact Nat.le_of_lt (hτ_lt (h - 1) (by omega))
  -- Key Case 2 lemma: if `v = ψ[g]` (`h ≤ g < i`) lies in `B_r(ψ.take h)` and `v ∉ cache(τHi h)`,
  -- then `v ∉ G.inputs` and there exists a `read v` step in `[τHi h, T)` (hence also an earlier `write v`).
  have hcase2 : ∀ {h i : ℕ} (_hi : i ≤ ψ.length) {v : V},
      v ∈ visitBoundary G.rev r (ψ.take h).toFinset → v ∈ segFinset ψ h i →
      v ∉ (ioStateAt G comp.steps (τHi h)).cache →
      v ∉ G.inputs ∧ ∃ (tr : ℕ) (htr : tr < comp.steps.length), comp.steps.get ⟨tr, htr⟩ = .read v := by
    intro h i hi v hvB hvSeg hv_off
    obtain ⟨g, hg, hlo, hhi, hv_get⟩ := (mem_segFinset_iff hi v).mp hvSeg
    have hh_pos : 0 < h := by
      by_contra h0; have hh0 : h = 0 := by omega
      rw [hh0, List.take_zero, List.toFinset_nil, mem_visitBoundary] at hvB
      rcases hvB.2 with ⟨Q, _, hQne, hQsub⟩
      obtain ⟨q, hq⟩ := hQne; exact Finset.notMem_empty q (hQsub hq)
    -- Pick enabler `Q ∈ r(v)` with `Q.Nonempty` and `Q ⊆ (ψ.take h).toFinset`, and pick the smallest `f < h`
    -- such that `Q ⊆ (ψ.take (f + 1)).toFinset`.
    rw [mem_visitBoundary] at hvB
    rcases hvB.2 with ⟨Q, hQ, hQne, hQsub⟩
    classical
    have hex_f : ∃ f : ℕ, f < h ∧ Q ⊆ (ψ.take (f + 1)).toFinset := by
      refine ⟨h - 1, by omega, ?_⟩
      rwa [show h - 1 + 1 = h by omega]
    set f := Nat.find hex_f
    obtain ⟨hf_lt, hf_sub⟩ := Nat.find_spec hex_f
    change f < h at hf_lt; change Q ⊆ (ψ.take (f + 1)).toFinset at hf_sub
    have hf_len : f < ψ.length := by omega
    let u := ψ.get ⟨f, hf_len⟩
    have hu_in_Q : u ∈ Q := by
      by_contra hunot
      have hsub_f : Q ⊆ (ψ.take f).toFinset := by
        intro x hx
        have hx1 := List.mem_toFinset.mp (hf_sub hx)
        rw [List.take_succ_eq_append_getElem hf_len] at hx1
        rcases List.mem_append.mp hx1 with h1 | h2
        · exact List.mem_toFinset.mpr h1
        · have hxu : x = u := List.mem_singleton.mp h2; exact absurd (hxu ▸ hx) hunot
      by_cases hf0 : f = 0
      · rw [hf0, List.take_zero, List.toFinset_nil] at hsub_f
        obtain ⟨q, hq⟩ := hQne; exact Finset.notMem_empty q (hsub_f hq)
      · have hmin := Nat.find_min hex_f (show f - 1 < f by omega); push Not at hmin
        have hsub' := hmin (by omega)
        rw [show f - 1 + 1 = f by omega] at hsub'
        exact hsub' hsub_f
    have hvu : G.edge v u = true := (G.rev.mem_pre u v).mp (r.subset_pre v Q hQ hu_in_Q)
    have hu_not_in : u ∉ G.inputs := fun huin =>
      Finset.notMem_empty v (((G.mem_inputs u).mp huin) ▸ (G.mem_pre v u).mpr hvu)
    have hu_comp : comp.steps.get ⟨τ f, hτ_lt f hf_len⟩ = .compute u :=
      (hτ_act f hf_len).resolve_left (fun h => hu_not_in h.1) |>.2
    have hv_in_cache_f : v ∈ (ioStateAt G comp.steps (τ f)).cache := by
      have hval := validIOStep_at comp.valid (hτ_lt f hf_len)
      rw [hu_comp] at hval
      exact hval.2.1 ((G.mem_pre v u).mpr hvu)
    have hτHi_eq : τHi h = τ (h - 1) := by dsimp only [τHi]; simp [show h ≠ 0 by omega]
    have hτHi_le_f : τHi h ≤ τ f := by
      rw [hτHi_eq]
      by_cases hfeq : f = h - 1
      · rw [hfeq]
      · exact Nat.le_of_lt (hτ_dec f (h - 1) (by omega) (by omega))
    have hτg_lt_Hi : τ g < τHi h := by rw [hτHi_eq]; exact hτ_dec (h - 1) g (by omega) hg
    obtain ⟨t, ht, hlo_t, hhi_t, hact_t⟩ := exists_load_of_cache_gain G comp.steps hτHi_le_f
      (Nat.le_of_lt (hτ_lt f hf_len)) hv_off hv_in_cache_f
    -- At step `t`, `τ g < t < τ f`, so `Q ⊆ ψ.take (f + 1) ⊆ ioVisAfter (T - 1 - t)` and `v ∉ ioVisAfter (T - 1 - t)`!
    have hQ_at_t : Q ⊆ (ioVisAfter G r comp.steps (comp.steps.length - 1 - t)).toFinset := by
      have hpre := ioVisAfter_prefix_mono G r comp.steps
        (by omega : comp.steps.length - τ f ≤ comp.steps.length - 1 - t)
      rw [hτ_post f hf_len] at hpre
      exact Finset.Subset.trans hf_sub fun x hx =>
        List.mem_toFinset.mpr (hpre.subset (List.mem_toFinset.mp hx))
    have hv_not_at_t : v ∉ ioVisAfter G r comp.steps (comp.steps.length - 1 - t) := by
      have hpre := ioVisAfter_prefix_mono G r comp.steps
        (by omega : comp.steps.length - 1 - t ≤ comp.steps.length - 1 - τ g)
      rw [hτ_pre g hg] at hpre
      intro hmem
      have hv_tk := hpre.subset hmem
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hv_tk
      have hlen : (ψ.take g).length = min g ψ.length := List.length_take
      have hj_lt_g : j < g := Nat.lt_of_lt_of_le hj (by rw [hlen]; exact Nat.min_le_left _ _)
      have hj_lt : j < ψ.length := lt_trans hj_lt_g hg
      have hEq : ψ[j]'hj_lt = ψ[g]'hg := (List.getElem_take (h := hj)).symm.trans (hgetj.trans hv_get.symm)
      have hjg := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hvis.1.1)
        (a₁ := ⟨j, hj_lt⟩) (a₂ := ⟨g, hg⟩) hEq)
      dsimp only at hjg; omega
    have hcontra_visit : ∀ (hv_trigger : (v ∈ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .read v) ∨
        (v ∉ G.inputs ∧ comp.steps.get ⟨t, ht⟩ = .compute v)), False := by
      intro htr
      have hklt : comp.steps.length - 1 - t < comp.steps.length := by omega
      have hsucc := ioVisAfter_succ G r comp.steps hklt
      have hidx : comp.steps.length - 1 - (comp.steps.length - 1 - t) = t := by omega
      have hstepEq : comp.steps.get ⟨comp.steps.length - 1 - (comp.steps.length - 1 - t), by omega⟩ =
          comp.steps.get ⟨t, ht⟩ := by congr 1; exact Fin.ext hidx
      have hv_in_next : v ∈ ioVisAfter G r comp.steps (comp.steps.length - 1 - t + 1) := by
        rw [hsucc, hstepEq]
        have hen : EnabledBy r (ioVisAfter G r comp.steps (comp.steps.length - 1 - t)).toFinset v :=
          ⟨Q, hQ, hQ_at_t⟩
        rcases htr with ⟨hvin, hread⟩ | ⟨hvnin, hcomp⟩
        · rw [hread]; dsimp only [extractIOVisitStep]
          simp only [hvin, hv_not_at_t, hen, not_false_eq_true, and_self, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton_self v)
        · rw [hcomp]; dsimp only [extractIOVisitStep]
          simp only [hvnin, hv_not_at_t, hen, not_false_eq_true, and_self, ↓reduceIte]
          exact List.mem_append_right _ (List.mem_singleton_self v)
      have hpre := ioVisAfter_prefix_mono G r comp.steps
        (by omega : comp.steps.length - 1 - t + 1 ≤ comp.steps.length - 1 - τ g)
      rw [hτ_pre g hg] at hpre
      have hv_tk := hpre.subset hv_in_next
      obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hv_tk
      have hlen : (ψ.take g).length = min g ψ.length := List.length_take
      have hj_lt_g : j < g := Nat.lt_of_lt_of_le hj (by rw [hlen]; exact Nat.min_le_left _ _)
      have hj_lt : j < ψ.length := lt_trans hj_lt_g hg
      have hEq : ψ[j]'hj_lt = ψ[g]'hg := (List.getElem_take (h := hj)).symm.trans (hgetj.trans hv_get.symm)
      have hjg := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hvis.1.1)
        (a₁ := ⟨j, hj_lt⟩) (a₂ := ⟨g, hg⟩) hEq)
      dsimp only at hjg; omega
    by_cases hvin : v ∈ G.inputs
    · rcases hact_t with hc | hr
      · have hval := validIOStep_at comp.valid ht; rw [hc] at hval; exact absurd hvin hval.1
      · exact False.elim (hcontra_visit (Or.inl ⟨hvin, hr⟩))
    · rcases hact_t with hc | hr
      · exact False.elim (hcontra_visit (Or.inr ⟨hvin, hc⟩))
      · exact ⟨hvin, t, ht, hr⟩
  -- For each segment `j`, let `Eoff j := enteringBoundary(seg j) \ cache(τHi (cut j))`.
  let Eoff : Fin P.k → Finset V := fun j =>
    enteringBoundary G r ψ (P.cut j.castSucc) (P.cut j.succ) \
      (ioStateAt G comp.steps (τHi (P.cut j.castSucc))).cache
  have hEoff_card : ∀ j : Fin P.k,
      (enteringBoundary G r ψ (P.cut j.castSucc) (P.cut j.succ)).card - M ≤ (Eoff j).card := fun j => by
    have hle_c : (ioStateAt G comp.steps (τHi (P.cut j.castSucc))).cache.card ≤ M :=
      ioStateAt_cache_card_le comp.valid _ (hτHi_le _ ((P.strictMono.monotone (Fin.le_last _)).trans_eq P.cut_last))
    have h1 : (enteringBoundary G r ψ (P.cut j.castSucc) (P.cut j.succ)).card ≤
        (Eoff j).card + (ioStateAt G comp.steps (τHi (P.cut j.castSucc))).cache.card := by
      have hsub : enteringBoundary G r ψ (P.cut j.castSucc) (P.cut j.succ) ⊆
          Eoff j ∪ (ioStateAt G comp.steps (τHi (P.cut j.castSucc))).cache := by
        intro x hx; by_cases hc : x ∈ (ioStateAt G comp.steps (τHi (P.cut j.castSucc))).cache
        · exact Finset.mem_union_right _ hc
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hc⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  have hEoff_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.k)) : Set (Fin P.k)) Eoff := by
    intro a _ b _ hne
    dsimp only [Function.onFun]
    exact Disjoint.mono
      (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
      (Finset.Subset.trans Finset.sdiff_subset Finset.inter_subset_right)
      (segFinset_pairwiseDisjoint hvis.1.1 P (Finset.mem_coe.mpr (Finset.mem_univ a))
        (Finset.mem_coe.mpr (Finset.mem_univ b)) hne)
  let Wset : Finset V := Finset.univ.biUnion Eoff
  have hW_le_Wset : W ≤ Wset.card := by
    rw [Finset.card_biUnion hEoff_disj]
    exact Finset.sum_le_sum fun j _ => hEoff_card j
  have hWset_props : ∀ v ∈ Wset,
      v ∉ G.inputs ∧
      (∃ (tw : ℕ) (htw : tw < comp.steps.length), comp.steps.get ⟨tw, htw⟩ = .write v) ∧
      (v ∉ G.outputs → ∃ (tr : ℕ) (htr : tr < comp.steps.length), comp.steps.get ⟨tr, htr⟩ = .read v) := by
    intro v hv
    rcases Finset.mem_biUnion.mp hv with ⟨j, _, hvj⟩
    rcases Finset.mem_sdiff.mp hvj with ⟨hvEnt, hv_off⟩
    rcases Finset.mem_inter.mp hvEnt with ⟨hvU, hvSeg⟩
    have hj_le : P.cut j.succ ≤ ψ.length := P.cut_le j.succ
    by_cases hvO : v ∈ G.outputs
    · have hv_nin : v ∉ G.inputs := Finset.disjoint_right.mp hdisj hvO
      obtain ⟨tw, htw, hw⟩ := exists_write_of_mem_slow G comp.steps le_rfl hv_nin
        (comp.outputs_in_slow hvO)
      exact ⟨hv_nin, ⟨tw, htw, hw⟩, fun h => absurd hvO h⟩
    · have hvB : v ∈ visitBoundary G.rev r (ψ.take (P.cut j.castSucc)).toFinset :=
        (Finset.mem_union.mp hvU).resolve_left hvO
      obtain ⟨hv_nin, tr, htr, hread⟩ := hcase2 hj_le hvB hvSeg hv_off
      have hvalr := validIOStep_at comp.valid htr; rw [hread] at hvalr
      obtain ⟨tw, htw, hw⟩ := exists_write_of_mem_slow G comp.steps (Nat.le_of_lt htr) hv_nin hvalr.1
      exact ⟨hv_nin, ⟨tw, by omega, hw⟩, fun _ => ⟨tr, htr, hread⟩⟩
  -- Bound (1): `W ≤ comp.writes`.
  have hB1 : W ≤ comp.writes := by
    classical
    have hWset_le : Wset.card ≤ comp.writes := by
      by_cases hWemp : Wset = ∅
      · rw [hWemp, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hWemp
        have hTpos : 0 < comp.steps.length := by
          obtain ⟨tw, htw, _⟩ := (hWset_props v0 hv0).2.1; omega
        let fw' : V → Fin comp.steps.length := fun v =>
          if hv : v ∈ Wset then ⟨(hWset_props v hv).2.1.choose, (hWset_props v hv).2.1.choose_spec.choose⟩
          else ⟨0, hTpos⟩
        rw [IOComp.writes, ioWrites_eq_card_filter]
        apply Finset.card_le_card_of_injOn fw'
        · intro v hv
          have hv' : v ∈ Wset := Finset.mem_coe.mp hv
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [fw']; simp only [hv', ↓reduceDIte]
          rw [(hWset_props v hv').2.1.choose_spec.choose_spec]; rfl
        · intro a ha b hb hEq
          have ha' : a ∈ Wset := Finset.mem_coe.mp ha
          have hb' : b ∈ Wset := Finset.mem_coe.mp hb
          have hae := (hWset_props a ha').2.1.choose_spec.choose_spec
          have hbe := (hWset_props b hb').2.1.choose_spec.choose_spec
          have hidx : (⟨(hWset_props a ha').2.1.choose, (hWset_props a ha').2.1.choose_spec.choose⟩ :
              Fin comp.steps.length) =
              ⟨(hWset_props b hb').2.1.choose, (hWset_props b hb').2.1.choose_spec.choose⟩ := by
            dsimp only [fw'] at hEq; simp only [ha', hb', ↓reduceDIte] at hEq; exact hEq
          rw [hidx] at hae
          exact IOStep.write.inj (hae.symm.trans hbe)
    exact le_trans hW_le_Wset hWset_le
  -- Bound (2): `W + |I| ≤ comp.reads + |O|`.
  have hB2 : W + G.inputs.card ≤ comp.reads + G.outputs.card := by
    let Rset : Finset V := (Wset \ G.outputs) ∪ G.inputs
    have hRset_read : ∀ v ∈ Rset,
        ∃ (tr : ℕ) (htr : tr < comp.steps.length), comp.steps.get ⟨tr, htr⟩ = .read v := by
      intro v hv
      rcases Finset.mem_union.mp hv with h1 | h2
      · rcases Finset.mem_sdiff.mp h1 with ⟨hvW, hvO⟩
        exact (hWset_props v hvW).2.2 hvO
      · obtain ⟨t, ht, hact⟩ := exists_visitAction_of_ioComp hdisj comp v
        exact ⟨t, ht, (hact.resolve_right (fun h => h.1 h2)).2⟩
    have hRset_le : Rset.card ≤ comp.reads := by
      by_cases hRemp : Rset = ∅
      · rw [hRemp, Finset.card_empty]; exact Nat.zero_le _
      · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hRemp
        have hTpos : 0 < comp.steps.length := by
          obtain ⟨tr, htr, _⟩ := hRset_read v0 hv0; omega
        classical
        let fr : V → Fin comp.steps.length := fun v =>
          if hv : v ∈ Rset then ⟨(hRset_read v hv).choose, (hRset_read v hv).choose_spec.choose⟩
          else ⟨0, hTpos⟩
        rw [IOComp.reads, ioReads_eq_card_filter]
        apply Finset.card_le_card_of_injOn fr
        · intro v hv
          have hv' : v ∈ Rset := Finset.mem_coe.mp hv
          rw [Finset.mem_coe, Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          dsimp only [fr]; simp only [hv', ↓reduceDIte]
          rw [(hRset_read v hv').choose_spec.choose_spec]; rfl
        · intro a ha b hb hEq
          have ha' : a ∈ Rset := Finset.mem_coe.mp ha
          have hb' : b ∈ Rset := Finset.mem_coe.mp hb
          have hae := (hRset_read a ha').choose_spec.choose_spec
          have hbe := (hRset_read b hb').choose_spec.choose_spec
          have hidx : (⟨(hRset_read a ha').choose, (hRset_read a ha').choose_spec.choose⟩ :
              Fin comp.steps.length) =
              ⟨(hRset_read b hb').choose, (hRset_read b hb').choose_spec.choose⟩ := by
            dsimp only [fr] at hEq; simp only [ha', hb', ↓reduceDIte] at hEq; exact hEq
          rw [hidx] at hae
          exact IOStep.read.inj (hae.symm.trans hbe)
    have hRset_disj : Disjoint (Wset \ G.outputs) G.inputs := by
      rw [Finset.disjoint_left]; intro v hv1 hv2
      exact (hWset_props v (Finset.mem_sdiff.mp hv1).1).1 hv2
    have hRset_card : Rset.card = (Wset \ G.outputs).card + G.inputs.card :=
      Finset.card_union_of_disjoint hRset_disj
    have hW_sub : Wset.card ≤ (Wset \ G.outputs).card + G.outputs.card := by
      have hsub : Wset ⊆ (Wset \ G.outputs) ∪ G.outputs := fun x hx => by
        by_cases ho : x ∈ G.outputs
        · exact Finset.mem_union_right _ ho
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, ho⟩)
      exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
    omega
  -- Bound (3): `R ≤ comp.reads` via pairwise-disjoint time intervals `[τ (i - 1), τHi h)`.
  have hB3 : R ≤ comp.reads := by
    let readIdx : Fin P.k → Finset (Fin comp.steps.length) := fun j =>
      let lo := τ (P.cut j.succ - 1)
      let hi := τHi (P.cut j.castSucc)
      Finset.univ.filter fun t : Fin comp.steps.length =>
        lo ≤ t.val ∧ t.val < hi ∧ isReadStep (comp.steps.get t) = true
    have hseg_pd : ∀ j : Fin P.k,
        minPD G.rev (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) - M ≤ (readIdx j).card := by
      intro j
      have hcut_lt : P.cut j.castSucc < P.cut j.succ :=
        P.strictMono (by change j.val < j.val + 1; omega)
      have hcut_le : P.cut j.succ ≤ ψ.length := P.cut_le j.succ
      let lo := τ (P.cut j.succ - 1)
      let hi := τHi (P.cut j.castSucc)
      have hlo_lt : lo < comp.steps.length := hτ_lt (P.cut j.succ - 1) (by omega)
      have hhi_le : hi ≤ comp.steps.length := hτHi_le _ (by omega)
      classical
      let readVerts : Finset V := Finset.univ.filter fun v =>
        ∃ t ∈ readIdx j, comp.steps.get t = .read v
      let Y : Finset V := (ioStateAt G comp.steps lo).cache ∪ readVerts
      have hY_dom : IsDominator G (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) Y := by
        intro p a v hp hhead ha hlast hv
        by_contra hno
        push Not at hno
        obtain ⟨g, hg, hglo, hghi, hv_get⟩ := (mem_segFinset_iff hcut_le v).mp hv
        have hτg_ge : lo ≤ τ g := by
          dsimp only [lo]
          by_cases hgeq : g = P.cut j.succ - 1
          · rw [hgeq]
          · exact Nat.le_of_lt (hτ_dec g (P.cut j.succ - 1) (by omega) (by omega))
        have hτg_lt_hi : τ g < hi := by
          dsimp only [hi, τHi]; split_ifs with h0
          · exact hτ_lt g hg
          · exact hτ_dec (P.cut j.castSucc - 1) g (by omega) hg
        have hv_mem_p : v ∈ p := List.mem_of_getLast? hlast
        rcases hτ_act g hg with ⟨hvin, hread⟩ | ⟨hvnin, hcomp⟩
        · rw [hv_get] at hread
          have ht_in : ⟨τ g, hτ_lt g hg⟩ ∈ readIdx j := by
            simp only [readIdx, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hτg_ge, hτg_lt_hi, by rw [hread]; rfl⟩
          exact hno v hv_mem_p (Finset.mem_union_right _
            (Finset.mem_filter.mpr ⟨Finset.mem_univ v, ⟨τ g, hτ_lt g hg⟩, ht_in, hread⟩))
        · rw [hv_get] at hcomp
          have hex_c : ∃ t : ℕ, ∃ ht : t < comp.steps.length,
              lo ≤ t ∧ t < hi ∧ ∃ w ∈ p, comp.steps.get ⟨t, ht⟩ = .compute w :=
            ⟨τ g, hτ_lt g hg, hτg_ge, hτg_lt_hi, v, hv_mem_p, hcomp⟩
          set tstar := Nat.find hex_c
          obtain ⟨htstar, htstar_lo, htstar_hi, w, hw_p, hw_comp⟩ := Nat.find_spec hex_c
          change tstar < comp.steps.length at htstar
          change lo ≤ tstar at htstar_lo; change tstar < hi at htstar_hi
          have hvalw := validIOStep_at comp.valid htstar; rw [hw_comp] at hvalw
          -- Since `w ∉ G.inputs` and `p` starts at `a ∈ G.inputs`, `w` has a predecessor `u ∈ p`!
          have hex_pred_p : ∀ (q : List V) (x : V), G.IsPath q → q.head? = some x →
              x ≠ w → w ∈ q → ∃ u ∈ q, G.edge u w = true := by
            intro q; induction q with
            | nil => intro _ hq; exact False.elim hq
            | cons x xs ihq =>
                intro x0 hq hh hne hwq
                simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
                rcases List.mem_cons.mp hwq with rfl | hxs
                · exact absurd rfl hne
                · cases xs with
                  | nil => simp at hxs
                  | cons y ys =>
                      by_cases hyw : y = w
                      · subst hyw; exact ⟨x, List.mem_cons_self .., hq.1⟩
                      · obtain ⟨u, hu, huw⟩ := ihq y hq.2 rfl hyw hxs
                        exact ⟨u, List.mem_cons_of_mem x hu, huw⟩
          have haw : a ≠ w := fun hEq => hvalw.1 (hEq ▸ ha)
          obtain ⟨u, hu_p, huw⟩ := hex_pred_p p a hp hhead haw hw_p
          have hu_notY : u ∉ Y := hno u hu_p
          have hu_not_lo : u ∉ (ioStateAt G comp.steps lo).cache := fun hm =>
            hu_notY (Finset.mem_union_left _ hm)
          have hu_at_tstar : u ∈ (ioStateAt G comp.steps tstar).cache :=
            hvalw.2.1 ((G.mem_pre u w).mpr huw)
          obtain ⟨t', ht', ht'_lo, ht'_lt, hact'⟩ := exists_load_of_cache_gain G comp.steps
            htstar_lo (Nat.le_of_lt htstar) hu_not_lo hu_at_tstar
          rcases hact' with hc' | hr'
          · exact Nat.find_min hex_c ht'_lt ⟨ht', ht'_lo, lt_trans ht'_lt htstar_hi, u, hu_p, hc'⟩
          · have ht'_in : ⟨t', ht'⟩ ∈ readIdx j := by
              simp only [readIdx, Finset.mem_filter, Finset.mem_univ, true_and]
              exact ⟨ht'_lo, lt_trans ht'_lt htstar_hi, by rw [hr']; rfl⟩
            exact hu_notY (Finset.mem_union_right _
              (Finset.mem_filter.mpr ⟨Finset.mem_univ u, ⟨t', ht'⟩, ht'_in, hr'⟩))
      have hpd_le : minPD G.rev (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) ≤ Y.card :=
        minPD_le_card ((isPostDominator_rev_iff G _ Y).mpr hY_dom)
      have hrv_le : readVerts.card ≤ (readIdx j).card := by
        by_cases hemp : readVerts = ∅
        · rw [hemp, Finset.card_empty]; exact Nat.zero_le _
        · obtain ⟨v0, hv0⟩ := Finset.nonempty_iff_ne_empty.mpr hemp
          have ht0 : (Finset.mem_filter.mp hv0).2.choose ∈ readIdx j :=
            (Finset.mem_filter.mp hv0).2.choose_spec.1
          let g : V → Fin comp.steps.length := fun v =>
            if hv : v ∈ readVerts then (Finset.mem_filter.mp hv).2.choose
            else (Finset.mem_filter.mp hv0).2.choose
          apply Finset.card_le_card_of_injOn g
          · intro v hv
            have hv' : v ∈ readVerts := Finset.mem_coe.mp hv
            rw [Finset.mem_coe]; dsimp only [g]; simp only [hv', ↓reduceDIte]
            exact (Finset.mem_filter.mp hv').2.choose_spec.1
          · intro a ha b hb hEq
            have ha' : a ∈ readVerts := Finset.mem_coe.mp ha
            have hb' : b ∈ readVerts := Finset.mem_coe.mp hb
            have hae := (Finset.mem_filter.mp ha').2.choose_spec.2
            have hbe := (Finset.mem_filter.mp hb').2.choose_spec.2
            have hge : (Finset.mem_filter.mp ha').2.choose = (Finset.mem_filter.mp hb').2.choose := by
              dsimp only [g] at hEq; simp only [ha', hb', ↓reduceDIte] at hEq; exact hEq
            rw [hge] at hae; exact IOStep.read.inj (hae.symm.trans hbe)
      have hcache_le : (ioStateAt G comp.steps lo).cache.card ≤ M :=
        ioStateAt_cache_card_le comp.valid lo (Nat.le_of_lt hlo_lt)
      have hY_card : Y.card ≤ (ioStateAt G comp.steps lo).cache.card + readVerts.card :=
        Finset.card_union_le _ _
      omega
    have hread_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin P.k)) : Set (Fin P.k)) readIdx := by
      intro a _ b _ hne
      dsimp only [Function.onFun]; rw [Finset.disjoint_left]
      intro t hta htb
      simp only [readIdx, Finset.mem_filter, Finset.mem_univ, true_and] at hta htb
      rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with hlt | hgt
      · have hcut : P.cut a.succ ≤ P.cut b.castSucc :=
          P.strictMono.monotone (show a.succ ≤ b.castSucc from by change a.val + 1 ≤ b.val; omega)
        have hpos_a : 0 < P.cut a.succ := by
          have := P.strictMono (show (⟨0, Nat.succ_pos P.k⟩ : Fin (P.k + 1)) < a.succ from by
            change 0 < a.val + 1; omega)
          rw [P.cut_zero] at this; exact this
        have hpos_b : 0 < P.cut b.castSucc := lt_of_lt_of_le hpos_a hcut
        have hτb : τHi (P.cut b.castSucc) = τ (P.cut b.castSucc - 1) := by
          dsimp only [τHi]; simp [show P.cut b.castSucc ≠ 0 by omega]
        rw [hτb] at htb
        have hle_τ : τ (P.cut b.castSucc - 1) ≤ τ (P.cut a.succ - 1) := by
          by_cases heq : P.cut a.succ = P.cut b.castSucc
          · rw [heq]
          · have hb_le : P.cut b.castSucc ≤ ψ.length := P.cut_le b.castSucc
            exact Nat.le_of_lt (hτ_dec (P.cut a.succ - 1) (P.cut b.castSucc - 1) (by omega) (by omega))
        omega
      · have hcut : P.cut b.succ ≤ P.cut a.castSucc :=
          P.strictMono.monotone (show b.succ ≤ a.castSucc from by change b.val + 1 ≤ a.val; omega)
        have hpos_b : 0 < P.cut b.succ := by
          have := P.strictMono (show (⟨0, Nat.succ_pos P.k⟩ : Fin (P.k + 1)) < b.succ from by
            change 0 < b.val + 1; omega)
          rw [P.cut_zero] at this; exact this
        have hpos_a : 0 < P.cut a.castSucc := lt_of_lt_of_le hpos_b hcut
        have hτa : τHi (P.cut a.castSucc) = τ (P.cut a.castSucc - 1) := by
          dsimp only [τHi]; simp [show P.cut a.castSucc ≠ 0 by omega]
        rw [hτa] at hta
        have hle_τ : τ (P.cut a.castSucc - 1) ≤ τ (P.cut b.succ - 1) := by
          by_cases heq : P.cut b.succ = P.cut a.castSucc
          · rw [heq]
          · have ha_le : P.cut a.castSucc ≤ ψ.length := P.cut_le a.castSucc
            exact Nat.le_of_lt (hτ_dec (P.cut b.succ - 1) (P.cut a.castSucc - 1) (by omega) (by omega))
        omega
    calc R = ∑ j : Fin P.k, (minPD G.rev (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) - M) := rfl
      _ ≤ ∑ j : Fin P.k, (readIdx j).card := Finset.sum_le_sum fun j _ => hseg_pd j
      _ = (Finset.univ.biUnion readIdx).card := (Finset.card_biUnion hread_disj).symm
      _ ≤ (Finset.univ.filter fun t : Fin comp.steps.length => isReadStep (comp.steps.get t) = true).card := by
          apply Finset.card_le_card; intro t ht
          rcases Finset.mem_biUnion.mp ht with ⟨j, _, htj⟩
          simp only [readIdx, Finset.mem_filter, Finset.mem_univ, true_and] at htj ⊢
          exact htj.2.2
      _ = comp.reads := (ioReads_eq_card_filter comp.steps).symm
  -- Bound (4): immediate combination of (1), (2), and (3).
  refine ⟨hB1, hB2, hB3, ?_⟩
  have htot : comp.total = comp.writes + comp.reads := rfl
  omega

/-- **Theorem 15 / arXiv Theorem 19 (Universal Visit-Partition I/O Lower Bound):**
If every `r`-visit `ψ` of `G.rev` admits a segment partition `P` achieving write lower bound `≥ qW`
and read lower bound `≥ qR`, then every valid I/O computation of `G` with cache size `M` satisfies
all three I/O lower bounds (`writes ≥ qW`, `reads ≥ max qR (qW + |I| - |O|)`, and
`total ≥ qW + max qR (qW + |I| - |O|)`). -/
theorem bd22_thm15_io_lower_bound {V : Type} [Fintype V] [DecidableEq V]
    {G : VisitDAG V} {M qW qR : ℕ} (hdisj : Disjoint G.inputs G.outputs)
    (r : VisitRule G.rev)
    (hpart : ∀ ψ : List V, IsVisit G.rev r ψ →
      ∃ P : SegPartition ψ.length, qW ≤ writeLB G r ψ P M ∧ qR ≤ readLB G ψ P M)
    (comp : IOComp G M) :
    qW ≤ comp.writes ∧
      max qR (qW + G.inputs.card - G.outputs.card) ≤ comp.reads ∧
      qW + max qR (qW + G.inputs.card - G.outputs.card) ≤ comp.total := by
  have hvis := extractIOVisit_isVisit hdisj r comp
  obtain ⟨P, hW, hR⟩ := hpart _ hvis
  obtain ⟨h1, h2, h3, h4⟩ := bd22_lem14_visit_partition hdisj r comp P
  have htot : comp.total = comp.writes + comp.reads := rfl
  refine ⟨le_trans hW h1, ?_, ?_⟩ <;> omega

/-! ## Section 2: Hong-Kung `S`-Partition Generalization (Theorem 17 / arXiv Theorem 21) -/

/-- Minimum set of `U ⊆ V` in `G` (Hong-Kung 1981): vertices in `U` with no outgoing edge into `U`. -/
def minSet {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (U : Finset V) : Finset V :=
  U.filter fun v => ∀ w ∈ U, G.edge v w = false

/-- Size `sms(U)` of the minimum set of `U` in `G`. -/
def sms {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (U : Finset V) : ℕ :=
  (minSet G U).card

/-- `sms G ∅ = 0`. -/
theorem sms_empty {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) : sms G ∅ = 0 := by
  simp [sms, minSet]

/-- Omitted p. 22 Lemma 1 of BD22 Theorem 17 (arXiv Theorem 21):
adding a single vertex `x` increases `minPD H U` by at most `1`. -/
theorem minPD_insert_le {V : Type} [Fintype V] [DecidableEq V] (H : VisitDAG V)
    (U : Finset V) (x : V) : minPD H (insert x U) ≤ minPD H U + 1 := by
  obtain ⟨P, hP, hcard⟩ := exists_minPD H U
  have hPD' : IsPostDominator H (insert x U) (insert x P) := by
    intro p v o hp hhead hv hlast ho
    rcases Finset.mem_insert.mp hv with rfl | hvU
    · exact ⟨v, List.mem_of_head? hhead, Finset.mem_insert_self v P⟩
    · obtain ⟨w, hwp, hwP⟩ := hP p v o hp hhead hvU hlast ho
      exact ⟨w, hwp, Finset.mem_insert_of_mem hwP⟩
  exact le_trans (minPD_le_card hPD') (le_trans (Finset.card_insert_le x P) (Nat.add_le_add_right hcard 1))

/-- Omitted p. 22 Lemma 2 of BD22 Theorem 17 (arXiv Theorem 21):
adding a single vertex `x` increases `sms G U` by at most `1`. -/
theorem sms_insert_le {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (U : Finset V) (x : V) : sms G (insert x U) ≤ sms G U + 1 := by
  have hsub : minSet G (insert x U) ⊆ insert x (minSet G U) := by
    intro v hv
    rcases Finset.mem_filter.mp hv with ⟨hv_in, hno⟩
    rcases Finset.mem_insert.mp hv_in with rfl | hvU
    · exact Finset.mem_insert_self v _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr
        ⟨hvU, fun w hw => hno w (Finset.mem_insert_of_mem hw)⟩)
  exact le_trans (Finset.card_le_card hsub) (Finset.card_insert_le x (minSet G U))

/-- For any topological visit `ψ` of `G.rev`, the entering boundary of every segment `ψ[h .. i)`
equals the Hong-Kung minimum set `minSet G (segFinset ψ h i)` (BD22 p. 21). -/
theorem enteringBoundary_ruleTop_eq_minSet {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) {ψ : List V} (hψ : IsVisit G.rev (ruleTop G.rev) ψ)
    {h i : ℕ} (hi : i ≤ ψ.length) :
    enteringBoundary G (ruleTop G.rev) ψ h i = minSet G (segFinset ψ h i) := by
  ext v
  unfold enteringBoundary minSet
  simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_filter]
  constructor
  · rintro ⟨h1, hvSeg⟩
    refine ⟨hvSeg, fun w hwSeg => ?_⟩
    cases hvw : G.edge v w with
    | false => rfl
    | true =>
        exfalso
        rcases h1 with hvO | hvB
        · exact Finset.notMem_empty w (((G.mem_outputs v).mp hvO) ▸ (G.mem_suc v w).mpr hvw)
        · rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop] at hvB
          have hw_tk : w ∈ (ψ.take h).toFinset := hvB.2.2 ((G.rev.mem_pre w v).mpr hvw)
          obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw_tk)
          obtain ⟨g, hg, hlo, _, hgetg⟩ := (mem_segFinset_iff hi w).mp hwSeg
          have hlen : (ψ.take h).length = min h ψ.length := List.length_take
          have hEq : ψ[j]'(by omega) = ψ[g]'hg := (List.getElem_take (h := hj)).symm.trans (hgetj.trans hgetg.symm)
          have hjg := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
            (a₁ := ⟨j, by omega⟩) (a₂ := ⟨g, hg⟩) hEq)
          dsimp only at hjg; omega
  · rintro ⟨hvSeg, hno⟩
    refine ⟨?_, hvSeg⟩
    by_cases hvO : v ∈ G.outputs
    · exact Or.inl hvO
    · right
      obtain ⟨g, hg, hlo, hhi, hv_get⟩ := (mem_segFinset_iff hi v).mp hvSeg
      rw [mem_visitBoundary, nonemptyEnabledBy_ruleTop]
      refine ⟨?_, ?_, ?_⟩
      · intro hv_tk
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv_tk)
        have hlen : (ψ.take h).length = min h ψ.length := List.length_take
        have hEq : ψ[j]'(by omega) = ψ[g]'hg := (List.getElem_take (h := hj)).symm.trans (hgetj.trans hv_get.symm)
        have hjg := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨g, hg⟩) hEq)
        dsimp only at hjg; omega
      · obtain ⟨w, hw⟩ := Finset.nonempty_iff_ne_empty.mpr (by simpa [VisitDAG.mem_outputs] using hvO)
        exact ⟨w, (G.rev.mem_pre w v).mpr ((G.mem_suc v w).mp hw)⟩
      · intro w hw
        have hvw : G.edge v w = true := (G.rev.mem_pre w v).mp hw
        have hstep := (enabledBy_ruleTop _ _).mp (hψ.1.2 g hg)
        rw [hv_get] at hstep
        have hw_g : w ∈ (ψ.take g).toFinset := hstep hw
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hw_g)
        have hlen : (ψ.take g).length = min g ψ.length := List.length_take
        have hjlt_h : j < h := by
          by_contra hge; push Not at hge
          have hwSeg : w ∈ segFinset ψ h i :=
            (mem_segFinset_iff hi w).mpr ⟨j, by omega, by omega, by omega,
              (List.getElem_take (h := hj)).symm.trans hgetj⟩
          have hf := hno w hwSeg; rw [hvw] at hf; cases hf
        have hlt_tk : j < (ψ.take h).length := by rw [List.length_take]; omega
        have hEq : (ψ.take h)[j]'hlt_tk = w := by
          rw [List.getElem_take]; exact (List.getElem_take (h := hj)).symm.trans hgetj
        rw [List.mem_toFinset, ← hEq]; exact List.getElem_mem hlt_tk

/-- Hong-Kung `S`-partition of DAG `G` (Hong-Kung 1981 / BD22 Sec. 5.3):
a sequence `parts = [V_1, ..., V_k]` of pairwise disjoint sets covering `Finset.univ` such that
each `V_j` has a dominator of size `≤ S` and `sms G V_j ≤ S`, with no edge from a later `V_b` to
an earlier `V_a` (`a < b`). -/
def IsHKPartition {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V) (S : ℕ)
    (parts : List (Finset V)) : Prop :=
  parts.Pairwise Disjoint ∧
  parts.foldr (· ∪ ·) ∅ = Finset.univ ∧
  (∀ U ∈ parts, minPD G.rev U ≤ S) ∧
  (∀ U ∈ parts, sms G U ≤ S) ∧
  (∀ (a b : ℕ) (ha : a < parts.length) (hb : b < parts.length),
    a < b → ∀ u ∈ parts.get ⟨b, hb⟩, ∀ v ∈ parts.get ⟨a, ha⟩, G.edge u v = false)

/-- Every DAG `G` admits an `S`-partition whenever `1 ≤ S` (namely, one singleton per vertex in
topological order). -/
theorem exists_hkPartition {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    {S : ℕ} (hS : 1 ≤ S) : ∃ parts : List (Finset V), IsHKPartition G S parts := by
  obtain ⟨φ, hφ⟩ := exists_top_visit G
  let parts : List (Finset V) := φ.map fun v => ({v} : Finset V)
  refine ⟨parts, ?_, ?_, ?_, ?_, ?_⟩
  · have haux : ∀ l : List V, l.Nodup → (l.map fun v => ({v} : Finset V)).Pairwise Disjoint := by
      intro l; induction l with
      | nil => intro _; simp
      | cons x xs ih =>
          intro hnd; rw [List.nodup_cons] at hnd
          rw [List.map_cons, List.pairwise_cons]
          refine ⟨fun U hU => ?_, ih hnd.2⟩
          rcases List.mem_map.mp hU with ⟨y, hy, rfl⟩
          exact Finset.disjoint_singleton.mpr (fun h => hnd.1 (h ▸ hy))
    exact haux φ hφ.1.1
  · have haux : ∀ l : List V, (l.map fun v => ({v} : Finset V)).foldr (· ∪ ·) ∅ = l.toFinset := by
      intro l; induction l with | nil => rfl | cons x xs ih => simp [ih]
    rw [haux φ, isVisit_toFinset_eq_univ hφ]
  · intro U hU; rcases List.mem_map.mp hU with ⟨v, _, rfl⟩
    exact le_trans (minPD_le_card (isPostDominator_self G.rev {v})) (by simp; exact hS)
  · intro U hU; rcases List.mem_map.mp hU with ⟨v, _, rfl⟩
    have hsub : minSet G {v} ⊆ {v} := Finset.filter_subset _ _
    exact le_trans (Finset.card_le_card hsub) (by simp; exact hS)
  · intro a b ha hb hab u hu v hv
    have ha' : a < φ.length := by simpa [parts] using ha
    have hb' : b < φ.length := by simpa [parts] using hb
    have huEq : u = φ.get ⟨b, hb'⟩ := Finset.mem_singleton.mp (by simpa [parts] using hu)
    have hvEq : v = φ.get ⟨a, ha'⟩ := Finset.mem_singleton.mp (by simpa [parts] using hv)
    cases huv : G.edge u v with
    | false => rfl
    | true =>
        exfalso
        have hstep := (enabledBy_ruleTop _ _).mp (hφ.1.2 a ha')
        rw [← hvEq] at hstep
        have hu_tk : u ∈ (φ.take a).toFinset := hstep ((G.mem_pre u v).mpr huv)
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hu_tk)
        have hlen : (φ.take a).length = min a φ.length := List.length_take
        have hEq : φ[j]'(by omega) = φ[b]'hb' := (List.getElem_take (h := hj)).symm.trans (hgetj.trans huEq)
        have hjb := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hφ.1.1)
          (a₁ := ⟨j, by omega⟩) (a₂ := ⟨b, hb'⟩) hEq)
        dsimp only at hjb; omega

/-- Minimum size `k(G, S)` of an `S`-partition of `G` (for `1 ≤ S`). -/
noncomputable def hkMinPartition {V : Type} [Fintype V] [DecidableEq V] (G : VisitDAG V)
    (S : ℕ) : ℕ := by
  classical
  exact if hS : 1 ≤ S then
    Nat.find (show ∃ k : ℕ, ∃ parts : List (Finset V), IsHKPartition G S parts ∧ parts.length = k from
      ⟨(exists_hkPartition G hS).choose.length, (exists_hkPartition G hS).choose,
        (exists_hkPartition G hS).choose_spec, rfl⟩)
  else 0

/-- Every `S`-partition of `G` (with `1 ≤ S`) has length at least `hkMinPartition G S`. -/
theorem hkMinPartition_le {V : Type} [Fintype V] [DecidableEq V] {G : VisitDAG V} {S : ℕ}
    (hS : 1 ≤ S) {parts : List (Finset V)} (hp : IsHKPartition G S parts) :
    hkMinPartition G S ≤ parts.length := by
  classical
  unfold hkMinPartition; simp only [hS, ↓reduceDIte]
  exact Nat.find_min' _ ⟨parts, hp, rfl⟩

/-- **Theorem 17 / arXiv Theorem 21 (Hong-Kung `S`-Partition Generalization, with mandatory `1 ≤ M`
guard):**
For any DAG `G`, cache size `1 ≤ M`, and any `r^(top)`-visit `ψ` of `G.rev`, there exists a segment
partition `P` of `ψ` such that `writeLB + readLB ≥ M * (hkMinPartition G (2 * M) - 1)`.
Consequently, under `Disjoint G.inputs G.outputs`, every valid I/O computation of `G` satisfies
`M * (hkMinPartition G (2 * M) - 1) ≤ comp.total`. -/
theorem bd22_thm17_hong_kung_generalization {V : Type} [Fintype V] [DecidableEq V]
    (G : VisitDAG V) {M : ℕ} (hM : 1 ≤ M) :
    (∀ ψ : List V, IsVisit G.rev (ruleTop G.rev) ψ →
      ∃ P : SegPartition ψ.length,
        M * (hkMinPartition G (2 * M) - 1) ≤
          writeLB G (ruleTop G.rev) ψ P M + readLB G ψ P M) ∧
    (Disjoint G.inputs G.outputs → ∀ comp : IOComp G M,
      M * (hkMinPartition G (2 * M) - 1) ≤ comp.total) := by
  have hmain : ∀ ψ : List V, IsVisit G.rev (ruleTop G.rev) ψ →
      ∃ P : SegPartition ψ.length,
        M * (hkMinPartition G (2 * M) - 1) ≤
          writeLB G (ruleTop G.rev) ψ P M + readLB G ψ P M := by
    intro ψ hψ
    -- Single greedy step: from any `h < ψ.length`, find `i` (`h < i ≤ ψ.length`) with `max(minPD, sms) ≤ 2M`
    -- and either `i = ψ.length` or `max(minPD, sms) = 2M`.
    have hstep : ∀ h : ℕ, h < ψ.length →
        ∃ i : ℕ, h < i ∧ i ≤ ψ.length ∧
          minPD G.rev (segFinset ψ h i) ≤ 2 * M ∧
          sms G (segFinset ψ h i) ≤ 2 * M ∧
          (i = ψ.length ∨
            minPD G.rev (segFinset ψ h i) = 2 * M ∨ sms G (segFinset ψ h i) = 2 * M) := by
      intro h hh
      let score : ℕ → ℕ := fun t =>
        max (minPD G.rev (segFinset ψ h t)) (sms G (segFinset ψ h t))
      have hscore_h : score h = 0 := by
        have hemp : segFinset ψ h h = ∅ := by simp [segFinset]
        simp [score, hemp, minPD_empty, sms_empty]
      have hscore_step : ∀ t, h ≤ t → t < ψ.length → score (t + 1) ≤ score t + 1 := by
        intro t ht hlt
        have hins : segFinset ψ h (t + 1) = insert (ψ.get ⟨t, hlt⟩) (segFinset ψ h t) := by
          ext x; rw [mem_segFinset_iff (by omega), Finset.mem_insert, mem_segFinset_iff (by omega)]
          constructor
          · rintro ⟨g, hg, hlo, hhi, hget⟩
            by_cases hgt : g = t
            · left; subst hgt; exact hget.symm
            · right; exact ⟨g, hg, hlo, by omega, hget⟩
          · rintro (rfl | ⟨g, hg, hlo, hhi, hget⟩)
            · exact ⟨t, hlt, ht, Nat.lt_succ_self t, rfl⟩
            · exact ⟨g, hg, hlo, by omega, hget⟩
        dsimp only [score]; rw [hins]
        have h1 := minPD_insert_le G.rev (segFinset ψ h t) (ψ.get ⟨t, hlt⟩)
        have h2 := sms_insert_le G (segFinset ψ h t) (ψ.get ⟨t, hlt⟩)
        omega
      by_cases hfull : score ψ.length < 2 * M
      · refine ⟨ψ.length, hh, le_rfl, le_trans (le_max_left _ _) (Nat.le_of_lt hfull),
          le_trans (le_max_right _ _) (Nat.le_of_lt hfull), Or.inl rfl⟩
      · push Not at hfull
        classical
        have hex : ∃ t : ℕ, h ≤ t ∧ t ≤ ψ.length ∧ 2 * M ≤ score t := ⟨ψ.length, Nat.le_of_lt hh, le_rfl, hfull⟩
        set i := Nat.find hex
        obtain ⟨hi_ge, hi_le, hi_sc⟩ := Nat.find_spec hex
        change h ≤ i at hi_ge; change i ≤ ψ.length at hi_le; change 2 * M ≤ score i at hi_sc
        have hi_gt : h < i := by
          by_contra hle; have hEq : i = h := by omega
          rw [hEq, hscore_h] at hi_sc; omega
        have hprev_lt : score (i - 1) < 2 * M := by
          have hmin := Nat.find_min hex (show i - 1 < i by omega)
          push Not at hmin; exact hmin (by omega) (by omega)
        have hsc_le : score i ≤ score (i - 1) + 1 := by
          have := hscore_step (i - 1) (by omega) (by omega)
          rwa [show i - 1 + 1 = i by omega] at this
        have hsc_eq : score i = 2 * M := by omega
        refine ⟨i, hi_gt, hi_le, ?_, ?_, Or.inr ?_⟩
        · have := le_max_left (minPD G.rev (segFinset ψ h i)) (sms G (segFinset ψ h i)); dsimp [score] at hsc_eq; omega
        · have := le_max_right (minPD G.rev (segFinset ψ h i)) (sms G (segFinset ψ h i)); dsimp [score] at hsc_eq; omega
        · dsimp only [score] at hsc_eq
          rcases max_choice (minPD G.rev (segFinset ψ h i)) (sms G (segFinset ψ h i)) with h1 | h2
          · left; omega
          · right; omega
    -- Build the full sequence of cut points starting from any `h ≤ ψ.length` by strong induction on `ψ.length - h`.
    have hbuild : ∀ (rem h : ℕ), ψ.length - h ≤ rem → h ≤ ψ.length →
        ∃ (k : ℕ) (cut : Fin (k + 1) → ℕ),
          cut ⟨0, Nat.succ_pos k⟩ = h ∧
          cut ⟨k, Nat.lt_succ_self k⟩ = ψ.length ∧
          StrictMono cut ∧
          (∀ j : Fin k, minPD G.rev (segFinset ψ (cut j.castSucc) (cut j.succ)) ≤ 2 * M ∧
            sms G (segFinset ψ (cut j.castSucc) (cut j.succ)) ≤ 2 * M) ∧
          (∀ j : Fin k, j.val + 1 < k →
            minPD G.rev (segFinset ψ (cut j.castSucc) (cut j.succ)) = 2 * M ∨
            sms G (segFinset ψ (cut j.castSucc) (cut j.succ)) = 2 * M) := by
      intro rem
      induction rem with
      | zero =>
          intro h hrem hle
          have heq : h = ψ.length := by omega
          refine ⟨0, fun _ => ψ.length, heq.symm, rfl, fun a b hab => by omega,
            fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
      | succ rem ih =>
          intro h hrem hle
          by_cases heq : h = ψ.length
          · refine ⟨0, fun _ => ψ.length, heq.symm, rfl, fun a b hab => by omega,
              fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
          · obtain ⟨i, hhi, hile, hpd_i, hsms_i, hcase⟩ := hstep h (by omega)
            obtain ⟨k, cut, hc0, hck, hsm, hbound, hfull⟩ := ih i (by omega) hile
            let cut' : Fin (k + 1 + 1) → ℕ := fun idx =>
              if h0 : idx.val = 0 then h else cut ⟨idx.val - 1, by omega⟩
            refine ⟨k + 1, cut', by simp [cut'], by simp [cut', hck], ?_, ?_, ?_⟩
            · intro a b hab
              dsimp only [cut']; split_ifs with ha0 hb0
              · omega
              · have h1 : cut ⟨0, Nat.succ_pos k⟩ ≤ cut ⟨b.val - 1, by omega⟩ :=
                  hsm.monotone (by change 0 ≤ b.val - 1; omega)
                rw [hc0] at h1; omega
              · omega
              · exact hsm (by change a.val - 1 < b.val - 1; omega)
            · intro j
              by_cases hj0 : j.val = 0
              · have hcs : cut' j.castSucc = h := by dsimp only [cut']; simp only [Fin.val_castSucc, hj0, ↓reduceDIte]
                have hsc : cut' j.succ = i := by
                  simp only [cut', Fin.val_succ, hj0, zero_add, one_ne_zero, ↓reduceDIte]; exact hc0
                rw [hcs, hsc]; exact ⟨hpd_i, hsms_i⟩
              · have hcs : cut' j.castSucc = cut (⟨j.val - 1, by omega⟩ : Fin k).castSucc := by
                  simp only [cut', Fin.val_castSucc, hj0, ↓reduceDIte]; rfl
                have hsc : cut' j.succ = cut (⟨j.val - 1, by omega⟩ : Fin k).succ := by
                  simp only [cut', Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
                  congr 1; exact Fin.ext (by change j.val + 1 - 1 = (j.val - 1) + 1; omega)
                rw [hcs, hsc]; exact hbound ⟨j.val - 1, by omega⟩
            · intro j hjlt
              by_cases hj0 : j.val = 0
              · have hcs : cut' j.castSucc = h := by dsimp only [cut']; simp only [Fin.val_castSucc, hj0, ↓reduceDIte]
                have hsc : cut' j.succ = i := by
                  simp only [cut', Fin.val_succ, hj0, zero_add, one_ne_zero, ↓reduceDIte]; exact hc0
                rw [hcs, hsc]
                rcases hcase with hil | h2M
                · exfalso
                  have hlt_k : 0 < k := by omega
                  have := hsm (show (⟨0, Nat.succ_pos k⟩ : Fin (k + 1)) < ⟨k, Nat.lt_succ_self k⟩ from hlt_k)
                  rw [hc0, hck] at this; omega
                · exact h2M
              · have hcs : cut' j.castSucc = cut (⟨j.val - 1, by omega⟩ : Fin k).castSucc := by
                  simp only [cut', Fin.val_castSucc, hj0, ↓reduceDIte]; rfl
                have hsc : cut' j.succ = cut (⟨j.val - 1, by omega⟩ : Fin k).succ := by
                  simp only [cut', Fin.val_succ, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte]
                  congr 1; exact Fin.ext (by change j.val + 1 - 1 = (j.val - 1) + 1; omega)
                rw [hcs, hsc]; exact hfull ⟨j.val - 1, by omega⟩ (by dsimp only; omega)
    obtain ⟨k, cut, hc0, hck, hsm, hbound, hfull⟩ := hbuild ψ.length 0 le_rfl (Nat.zero_le _)
    let P : SegPartition ψ.length := ⟨k, cut, hc0, hck, hsm⟩
    -- Reversing the `k` segments produces a valid `2M`-partition of `G`!
    let segOf : Fin P.k → Finset V := fun j => segFinset ψ (P.cut j.castSucc) (P.cut j.succ)
    let parts : List (Finset V) := (List.finRange P.k).reverse.map segOf
    have hparts_len : parts.length = P.k := by simp [parts]
    have hparts_hk : IsHKPartition G (2 * M) parts := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have hnd_rev : (List.finRange P.k).reverse.Nodup :=
          List.nodup_reverse.mpr (List.nodup_finRange P.k)
        have hpw : ∀ l : List (Fin P.k), l.Nodup → (l.map segOf).Pairwise Disjoint := by
          intro l; induction l with
          | nil => intro _; simp
          | cons a as ih =>
              intro hnd; rw [List.nodup_cons] at hnd; rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun U hU => ?_, ih hnd.2⟩
              rcases List.mem_map.mp hU with ⟨b, hb, rfl⟩
              exact segFinset_pairwiseDisjoint hψ.1.1 P (Finset.mem_coe.mpr (Finset.mem_univ a))
                (Finset.mem_coe.mpr (Finset.mem_univ b)) (fun hEq => hnd.1 (hEq ▸ hb))
        exact hpw _ hnd_rev
      · ext x; simp only [Finset.mem_univ, iff_true]
        have hfold_mem : ∀ (l : List (Finset V)), x ∈ l.foldr (· ∪ ·) ∅ ↔ ∃ U ∈ l, x ∈ U := by
          intro l; induction l with
          | nil => simp
          | cons A As ih => simp [ih]
        rw [hfold_mem]
        obtain ⟨g, hg, hgetg⟩ := List.getElem_of_mem (mem_of_isVisit hψ x)
        have hex_j : ∃ j : Fin P.k, P.cut j.castSucc ≤ g ∧ g < P.cut j.succ := by
          have hex_c : ∃ idx : ℕ, ∃ hidx : idx < P.k + 1, g < P.cut ⟨idx, hidx⟩ :=
            ⟨P.k, Nat.lt_succ_self P.k, by rw [P.cut_last]; exact hg⟩
          classical
          set idx := Nat.find hex_c
          obtain ⟨hidx, hlt⟩ := Nat.find_spec hex_c
          change idx < P.k + 1 at hidx; change g < P.cut ⟨idx, hidx⟩ at hlt
          have hpos : 0 < idx := by
            by_contra h0; have hi0 : idx = 0 := by omega
            have hEq : (⟨idx, hidx⟩ : Fin (P.k + 1)) = ⟨0, Nat.succ_pos P.k⟩ := Fin.ext hi0
            rw [hEq, P.cut_zero] at hlt; omega
          have hmin := Nat.find_min hex_c (show idx - 1 < idx by omega); push Not at hmin
          have hle := hmin (by omega)
          refine ⟨⟨idx - 1, by omega⟩, hle, ?_⟩
          have hEq : (⟨idx - 1, by omega⟩ : Fin P.k).succ = ⟨idx, hidx⟩ :=
            Fin.ext (by rw [Fin.val_succ]; dsimp only; omega)
          rwa [hEq]
        obtain ⟨j, hjlo, hjhi⟩ := hex_j
        refine ⟨segOf j, List.mem_map.mpr ⟨j, List.mem_reverse.mpr (List.mem_finRange j), rfl⟩, ?_⟩
        exact (mem_segFinset_iff (P.cut_le j.succ) x).mpr ⟨g, hg, hjlo, hjhi, hgetg⟩
      · intro U hU; rcases List.mem_map.mp hU with ⟨j, _, rfl⟩; exact (hbound j).1
      · intro U hU; rcases List.mem_map.mp hU with ⟨j, _, rfl⟩; exact (hbound j).2
      · intro a b ha hb hab u hu v hv
        have ha' : a < P.k := by simpa [parts] using ha
        have hb' : b < P.k := by simpa [parts] using hb
        have hget_part : ∀ (idx : ℕ) (hidx : idx < parts.length) (hidx' : idx < P.k),
            parts.get ⟨idx, hidx⟩ = segOf ⟨P.k - 1 - idx, by omega⟩ := fun idx hidx hidx' => by
          change parts[idx]'hidx = _
          simp only [parts, List.getElem_map, List.getElem_reverse, List.length_finRange, List.getElem_finRange]
          rfl
        rw [hget_part b hb hb'] at hu; rw [hget_part a ha ha'] at hv
        let jb : Fin P.k := ⟨P.k - 1 - b, by omega⟩
        let ja : Fin P.k := ⟨P.k - 1 - a, by omega⟩
        have hjba : jb < ja := by change P.k - 1 - b < P.k - 1 - a; omega
        obtain ⟨gu, hgu, hulo, huhi, hgetu⟩ := (mem_segFinset_iff (P.cut_le jb.succ) u).mp hu
        obtain ⟨gv, hgv, hvlo, hvhi, hgetv⟩ := (mem_segFinset_iff (P.cut_le ja.succ) v).mp hv
        have hcut_le : P.cut jb.succ ≤ P.cut ja.castSucc :=
          P.strictMono.monotone (show jb.succ ≤ ja.castSucc from by change jb.val + 1 ≤ ja.val; omega)
        cases huv : G.edge u v with
        | false => rfl
        | true =>
            exfalso
            have hstep := (enabledBy_ruleTop _ _).mp (hψ.1.2 gu hgu)
            rw [hgetu] at hstep
            have hv_tk : v ∈ (ψ.take gu).toFinset := hstep ((G.rev.mem_pre v u).mpr huv)
            obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hv_tk)
            have hlen : (ψ.take gu).length = min gu ψ.length := List.length_take
            have hj_lt_gu : j < gu := Nat.lt_of_lt_of_le hj (by rw [hlen]; exact Nat.min_le_left _ _)
            have hj_len : j < ψ.length := lt_trans hj_lt_gu hgu
            have hEq : ψ[j]'hj_len = ψ[gv]'hgv := (List.getElem_take (h := hj)).symm.trans (hgetj.trans hgetv.symm)
            have hjg := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hψ.1.1)
              (a₁ := ⟨j, hj_len⟩) (a₂ := ⟨gv, hgv⟩) hEq)
            dsimp only at hjg
            change gu < P.cut jb.succ at huhi; change P.cut ja.castSucc ≤ gv at hvlo; omega
    have hhk_le : hkMinPartition G (2 * M) ≤ P.k :=
      hparts_len ▸ hkMinPartition_le (by omega) hparts_hk
    refine ⟨P, ?_⟩
    have hsum : (P.k - 1) * M ≤ writeLB G (ruleTop G.rev) ψ P M + readLB G ψ P M := by
      unfold writeLB readLB
      rw [← Finset.sum_add_distrib]
      have hterm : ∀ j : Fin P.k, (if j.val + 1 < P.k then M else 0) ≤
          ((enteringBoundary G (ruleTop G.rev) ψ (P.cut j.castSucc) (P.cut j.succ)).card - M) +
            (minPD G.rev (segFinset ψ (P.cut j.castSucc) (P.cut j.succ)) - M) := by
        intro j
        split_ifs with hjlt
        · rw [enteringBoundary_ruleTop_eq_minSet G hψ (P.cut_le j.succ)]
          rcases hfull j hjlt with hpd | hsms
          · rw [hpd]; omega
          · change (minSet G (segFinset ψ (P.cut j.castSucc) (P.cut j.succ))).card = 2 * M at hsms
            rw [hsms]; omega
        · exact Nat.zero_le _
      have hsum_ite : ∑ j : Fin P.k, (if j.val + 1 < P.k then M else 0) = (P.k - 1) * M := by
        rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
        congr 1
        by_cases hk0 : P.k = 0
        · rw [hk0]; simp
        · have heq : (Finset.univ.filter fun j : Fin P.k => j.val + 1 < P.k) =
              Finset.univ.erase ⟨P.k - 1, by omega⟩ := by
            ext j
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq, Fin.ext_iff, and_true]
            have := j.isLt; omega
          rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [← hsum_ite]
      exact Finset.sum_le_sum fun j _ => hterm j
    calc M * (hkMinPartition G (2 * M) - 1)
        ≤ M * (P.k - 1) := Nat.mul_le_mul_left M (Nat.sub_le_sub_right hhk_le 1)
      _ = (P.k - 1) * M := Nat.mul_comm _ _
      _ ≤ writeLB G (ruleTop G.rev) ψ P M + readLB G ψ P M := hsum
  refine ⟨hmain, fun hdisj comp => ?_⟩
  have hvis := extractIOVisit_isVisit hdisj (ruleTop G.rev) comp
  obtain ⟨P, hP⟩ := hmain _ hvis
  obtain ⟨h1, _, h3, _⟩ := bd22_lem14_visit_partition hdisj (ruleTop G.rev) comp P
  have htot : comp.total = comp.writes + comp.reads := rfl
  omega

/-! ## Section 3: `b × b` Diamond DAG Separation vs. Hong-Kung and Matching Tile Algorithm -/

/-- The `b × b` 2-Diamond DAG on `Fin b × Fin b`: directed edges increment `x` or `y` by `1`
(from bottom-left `(0, 0)` toward top-right `(b - 1, b - 1)`). -/
def diamondDAG (b : ℕ) : VisitDAG (Fin b × Fin b) where
  edge u v := decide ((v.1.val = u.1.val + 1 ∧ v.2.val = u.2.val) ∨
    (v.1.val = u.1.val ∧ v.2.val = u.2.val + 1))
  rank v := v.1.val + v.2.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- Unique input of `diamondDAG b` (`1 ≤ b`) is `(0, 0)`. -/
theorem diamondDAG_inputs {b : ℕ} (hb : 1 ≤ b) :
    (diamondDAG b).inputs = {(⟨0, hb⟩, ⟨0, hb⟩)} := by
  ext v; simp only [VisitDAG.mem_inputs, Finset.mem_singleton]
  constructor
  · intro hpre0
    have hx : v.1.val = 0 := by
      by_contra hne
      let p : Fin b × Fin b := (⟨v.1.val - 1, by omega⟩, v.2)
      exact Finset.notMem_empty p (hpre0 ▸ ((diamondDAG b).mem_pre p v).mpr
        (by simp only [diamondDAG, decide_eq_true_eq, p]; left; exact ⟨by omega, trivial⟩))
    have hy : v.2.val = 0 := by
      by_contra hne
      let p : Fin b × Fin b := (v.1, ⟨v.2.val - 1, by omega⟩)
      exact Finset.notMem_empty p (hpre0 ▸ ((diamondDAG b).mem_pre p v).mpr
        (by simp only [diamondDAG, decide_eq_true_eq, p]; right; exact ⟨trivial, by omega⟩))
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  · rintro rfl; ext u
    simp only [VisitDAG.mem_pre, diamondDAG, decide_eq_true_eq, Finset.notMem_empty, iff_false]
    omega

/-- Unique output of `diamondDAG b` (`1 ≤ b`) is `(b - 1, b - 1)`. -/
theorem diamondDAG_outputs {b : ℕ} (hb : 1 ≤ b) :
    (diamondDAG b).outputs = {(⟨b - 1, by omega⟩, ⟨b - 1, by omega⟩)} := by
  ext v; simp only [VisitDAG.mem_outputs, Finset.mem_singleton]
  constructor
  · intro hsuc0
    have hx : v.1.val = b - 1 := by
      by_contra hne
      have hvlt := v.1.isLt
      let w : Fin b × Fin b := (⟨v.1.val + 1, by omega⟩, v.2)
      exact Finset.notMem_empty w (hsuc0 ▸ ((diamondDAG b).mem_suc v w).mpr
        (by simp only [diamondDAG, decide_eq_true_eq]; left; exact ⟨rfl, rfl⟩))
    have hy : v.2.val = b - 1 := by
      by_contra hne
      have hvlt := v.2.isLt
      let w : Fin b × Fin b := (v.1, ⟨v.2.val + 1, by omega⟩)
      exact Finset.notMem_empty w (hsuc0 ▸ ((diamondDAG b).mem_suc v w).mpr
        (by simp only [diamondDAG, decide_eq_true_eq]; right; exact ⟨rfl, rfl⟩))
    exact Prod.ext (Fin.ext hx) (Fin.ext hy)
  · rintro rfl; ext w
    simp only [VisitDAG.mem_suc, diamondDAG, decide_eq_true_eq, Finset.notMem_empty, iff_false]
    have hw1 := w.1.isLt; have hw2 := w.2.isLt; omega

/-- For `2 ≤ b`, `diamondDAG b` has disjoint inputs and outputs. -/
theorem diamondDAG_disjoint_io {b : ℕ} (hb : 2 ≤ b) :
    Disjoint (diamondDAG b).inputs (diamondDAG b).outputs := by
  rw [diamondDAG_inputs (by omega), diamondDAG_outputs (by omega), Finset.disjoint_singleton]
  intro hEq; have := congrArg (fun p : Fin b × Fin b => p.1.val) hEq; dsimp only at this; omega

/-- **Hong-Kung Collapse on the Diamond DAG (BD22 Sec. 5.4):**
For every `1 ≤ b` and `1 ≤ S`, the trivial single-block partition `[Finset.univ]` is a valid
`S`-partition of `diamondDAG b`, so `hkMinPartition (diamondDAG b) S = 1` and Hong-Kung's bound
`M * (k(G, 2M) - 1)` collapses identically to `0`. -/
theorem bd22_diamond_hk_collapse {b S : ℕ} (hb : 1 ≤ b) (hS : 1 ≤ S) :
    IsHKPartition (diamondDAG b) S [Finset.univ] ∧
      hkMinPartition (diamondDAG b) S = 1 := by
  have hpart : IsHKPartition (diamondDAG b) S [Finset.univ] := by
    refine ⟨by simp, by simp, ?_, ?_, fun a b ha hb hab => by simp at ha hb; omega⟩
    · intro U hU; rw [List.mem_singleton.mp hU]
      have hdom : IsDominator (diamondDAG b) Finset.univ {(⟨0, hb⟩, ⟨0, hb⟩)} := by
        intro p a _ _ hhead ha _ _
        rw [diamondDAG_inputs hb, Finset.mem_singleton] at ha
        exact ⟨a, List.mem_of_head? hhead, Finset.mem_singleton.mpr ha⟩
      exact le_trans (minPD_le_card ((isPostDominator_rev_iff _ _ _).mpr hdom)) (by simp; exact hS)
    · intro U hU; rw [List.mem_singleton.mp hU]
      have hsub : minSet (diamondDAG b) Finset.univ ⊆ (diamondDAG b).outputs := by
        intro v hv
        rw [VisitDAG.mem_outputs]; ext w
        simp only [VisitDAG.mem_suc, Finset.notMem_empty, iff_false]
        have hf := (Finset.mem_filter.mp hv).2 w (Finset.mem_univ w)
        rw [hf]; exact Bool.false_ne_true
      rw [diamondDAG_outputs hb] at hsub
      exact le_trans (Finset.card_le_card hsub) (by simp; exact hS)
  refine ⟨hpart, le_antisymm (le_trans (hkMinPartition_le hS hpart) (by simp)) ?_⟩
  classical
  unfold hkMinPartition; simp only [hS, ↓reduceDIte]
  by_contra hlt
  have h0 : Nat.find (show ∃ k, ∃ parts, IsHKPartition (diamondDAG b) S parts ∧ parts.length = k from
      ⟨_, [Finset.univ], hpart, rfl⟩) = 0 := by omega
  obtain ⟨parts, hparts, hlen⟩ := Nat.find_spec
    (show ∃ k, ∃ parts, IsHKPartition (diamondDAG b) S parts ∧ parts.length = k from
      ⟨_, [Finset.univ], hpart, rfl⟩)
  rw [h0] at hlen
  have hnil : parts = [] := List.eq_nil_of_length_eq_zero hlen
  have huniv := hparts.2.1; rw [hnil] at huniv
  exact Finset.notMem_empty (⟨0, hb⟩, ⟨0, hb⟩) (huniv.symm ▸ Finset.mem_univ _)

/-- Reversed `x`-coordinate in `(diamondDAG b).rev` (`rx = b - 1 - x`). -/
def revX {b : ℕ} (v : Fin b × Fin b) : ℕ := b - 1 - v.1.val

/-- Reversed `y`-coordinate in `(diamondDAG b).rev` (`ry = b - 1 - y`). -/
def revY {b : ℕ} (v : Fin b × Fin b) : ℕ := b - 1 - v.2.val

/-- Vertex constructor from reversed coordinates `(rx, ry)` (`rx < b, ry < b`). -/
def ofRev {b : ℕ} (rx ry : ℕ) (hx : rx < b) (hy : ry < b) : Fin b × Fin b :=
  (⟨b - 1 - rx, by omega⟩, ⟨b - 1 - ry, by omega⟩)

/-- `revX` and `revY` invert `ofRev`. -/
theorem revXY_ofRev {b : ℕ} {rx ry : ℕ} (hx : rx < b) (hy : ry < b) :
    revX (ofRev rx ry hx hy) = rx ∧ revY (ofRev rx ry hx hy) = ry := by
  simp only [revX, revY, ofRev]; omega

/-- Extensionality on `Fin b × Fin b` via reversed coordinates `(revX, revY)`. -/
theorem eq_of_revXY_eq {b : ℕ} {u v : Fin b × Fin b}
    (hx : revX u = revX v) (hy : revY u = revY v) : u = v := by
  simp only [revX, revY] at hx hy
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

/-- Edge characterization in `(diamondDAG b).rev` in terms of reversed coordinates `(revX, revY)`:
an edge `u → v` increments either `revX` or `revY` by `+1`. -/
theorem diamondDAG_rev_edge_iff {b : ℕ} (u v : Fin b × Fin b) :
    (diamondDAG b).rev.edge u v = true ↔
      (revX v = revX u + 1 ∧ revY v = revY u) ∨
      (revX v = revX u ∧ revY v = revY u + 1) := by
  simp only [VisitDAG.rev_edge, diamondDAG, decide_eq_true_eq, revX, revY]
  have hu1 := u.1.isLt; have hu2 := u.2.isLt; have hv1 := v.1.isLt; have hv2 := v.2.isLt
  omega

/-- Predicate testing whether vertex `v` belongs to tile `(tx, ty)` of side `s = 2 * M` in
`(diamondDAG b).rev` (`rx ∈ [tx * s, (tx + 1) * s)`, `ry ∈ [ty * s, (ty + 1) * s)`). -/
def inTile (b M : ℕ) (tx ty : ℕ) (v : Fin b × Fin b) : Prop :=
  tx * (2 * M) ≤ revX v ∧ revX v < (tx + 1) * (2 * M) ∧
  ty * (2 * M) ≤ revY v ∧ revY v < (ty + 1) * (2 * M)

/-- Any vertex `v` in tile `(tx, ty)` has exact tile quotients `revX v / (2 * M) = tx` and
`revY v / (2 * M) = ty`. -/
theorem inTile_div_eq {b M tx ty : ℕ} (hM : 1 ≤ M) {v : Fin b × Fin b}
    (hv : inTile b M tx ty v) : revX v / (2 * M) = tx ∧ revY v / (2 * M) = ty := by
  have hs : 0 < 2 * M := by omega
  have h1x : revX v = (2 * M) * tx + (revX v - tx * (2 * M)) := by
    have := hv.1; rw [Nat.mul_comm]; omega
  have h2x : revX v - tx * (2 * M) < 2 * M := by have := hv.2.1; nlinarith
  have h1y : revY v = (2 * M) * ty + (revY v - ty * (2 * M)) := by
    have := hv.2.2.1; rw [Nat.mul_comm]; omega
  have h2y : revY v - ty * (2 * M) < 2 * M := by have := hv.2.2.2; nlinarith
  exact ⟨by rw [h1x, Nat.mul_add_div hs, Nat.div_eq_of_lt h2x, Nat.add_zero],
    by rw [h1y, Nat.mul_add_div hs, Nat.div_eq_of_lt h2y, Nat.add_zero]⟩

/-- Tiled visit rule `r*` on `(diamondDAG b).rev` (BD22 Theorem 23, Figure 5):
inside the `(b / (2M)) × (b / (2M))` grid of `2M × 2M` tiles, non-corner vertices are enabled by
their same-tile predecessors (singleton rule); tile entry corners (`lx = ly = 0`) and vertices
outside the tiled grid are enabled by `{∅}`. -/
def tileRule (b M : ℕ) (hM : 1 ≤ M) : VisitRule (diamondDAG b).rev where
  enablers v :=
    let s := 2 * M
    let m := b / s
    if revX v < m * s ∧ revY v < m * s ∧ ¬ (revX v % s = 0 ∧ revY v % s = 0) then
      (((diamondDAG b).rev.pre v).filter fun p =>
        revX p / s = revX v / s ∧ revY p / s = revY v / s).image fun p => ({p} : Finset _)
    else {∅}
  subset_pre v Q hQ := by
    dsimp only at hQ
    split_ifs at hQ with hcond
    · rcases Finset.mem_image.mp hQ with ⟨p, hp, rfl⟩
      exact Finset.singleton_subset_iff.mpr (Finset.mem_filter.mp hp).1
    · rw [Finset.mem_singleton.mp hQ]; exact Finset.empty_subset _
  nonempty v := by
    dsimp only
    split_ifs with hcond
    · rcases hcond with ⟨hxlt, hylt, hnc⟩
      have hs : 0 < 2 * M := by omega
      have hxb : revX v < b := by simp only [revX]; have := v.1.isLt; omega
      have hyb : revY v < b := by simp only [revY]; have := v.2.isLt; omega
      by_cases hx0 : revX v % (2 * M) = 0
      · have hypos : 0 < revY v % (2 * M) := Nat.pos_of_ne_zero fun h => hnc ⟨hx0, h⟩
        have hy_gt : 0 < revY v := by have := Nat.mod_le (revY v) (2 * M); omega
        let p := ofRev (revX v) (revY v - 1) hxb (by omega)
        have hpxy := revXY_ofRev hxb (by omega : revY v - 1 < b)
        refine ⟨{p}, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩⟩
        · rw [VisitDAG.mem_pre, diamondDAG_rev_edge_iff]; right; rw [hpxy.1, hpxy.2]; exact ⟨rfl, by omega⟩
        · rw [hpxy.1]
        · rw [hpxy.2]
          have hdiv := Nat.div_add_mod (revY v) (2 * M)
          have hq : revY v - 1 = (2 * M) * (revY v / (2 * M)) + (revY v % (2 * M) - 1) := by omega
          have hltm : revY v % (2 * M) - 1 < 2 * M := by have := Nat.mod_lt (revY v) hs; omega
          rw [hq, Nat.mul_add_div hs, Nat.div_eq_of_lt hltm, Nat.add_zero]
      · have hxpos : 0 < revX v % (2 * M) := Nat.pos_of_ne_zero hx0
        have hx_gt : 0 < revX v := by have := Nat.mod_le (revX v) (2 * M); omega
        let p := ofRev (revX v - 1) (revY v) (by omega) hyb
        have hpxy := revXY_ofRev (by omega : revX v - 1 < b) hyb
        refine ⟨{p}, Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩⟩
        · rw [VisitDAG.mem_pre, diamondDAG_rev_edge_iff]; left; rw [hpxy.1, hpxy.2]; exact ⟨by omega, rfl⟩
        · rw [hpxy.1]
          have hdiv := Nat.div_add_mod (revX v) (2 * M)
          have hq : revX v - 1 = (2 * M) * (revX v / (2 * M)) + (revX v % (2 * M) - 1) := by omega
          have hltm : revX v % (2 * M) - 1 < 2 * M := by have := Nat.mod_lt (revX v) hs; omega
          rw [hq, Nat.mul_add_div hs, Nat.div_eq_of_lt hltm, Nat.add_zero]
        · rw [hpxy.2]
    · exact ⟨∅, Finset.mem_singleton_self ∅⟩

/-- Helper: every tile vertex `(tx * s + lx, ty * s + ly)` with `lx, ly < s` and `tx, ty < b / s`
lies in bounds `< b` and has exact tile quotient and remainder. -/
theorem tileVert_props {b M tx ty lx ly : ℕ} (hM : 1 ≤ M)
    (htx : tx < b / (2 * M)) (hty : ty < b / (2 * M)) (hlx : lx < 2 * M) (hly : ly < 2 * M) :
    let s := 2 * M
    tx * s + lx < b ∧ ty * s + ly < b ∧
    (tx * s + lx) / s = tx ∧ (tx * s + lx) % s = lx ∧
    (ty * s + ly) / s = ty ∧ (ty * s + ly) % s = ly := by
  intro s
  have hs : 0 < s := by omega
  have hm_le : (b / s) * s ≤ b := Nat.div_mul_le_self b s
  have htx1 : (tx + 1) * s ≤ (b / s) * s := Nat.mul_le_mul_right s htx
  have hty1 : (ty + 1) * s ≤ (b / s) * s := Nat.mul_le_mul_right s hty
  have hx_lt : tx * s + lx < b := by
    have : tx * s + lx < (tx + 1) * s := by dsimp [s] at hlx ⊢; nlinarith
    omega
  have hy_lt : ty * s + ly < b := by
    have : ty * s + ly < (ty + 1) * s := by dsimp [s] at hly ⊢; nlinarith
    omega
  refine ⟨hx_lt, hy_lt, ?_, ?_, ?_, ?_⟩
  · rw [Nat.mul_comm tx s, Nat.mul_add_div hs, Nat.div_eq_of_lt hlx, Nat.add_zero]
  · rw [Nat.mul_comm tx s, Nat.mul_add_mod, Nat.mod_eq_of_lt hlx]
  · rw [Nat.mul_comm ty s, Nat.mul_add_div hs, Nat.div_eq_of_lt hly, Nat.add_zero]
  · rw [Nat.mul_comm ty s, Nat.mul_add_mod, Nat.mod_eq_of_lt hly]

/-- **Lemma 22 (Disjoint Monotone Rays in a `2M × 2M` Diamond Tile):**
For any `tileRule`-visit `ψ` of `(diamondDAG b).rev` (`1 ≤ M`) and any tile `(tx, ty)` with
`tx, ty < b / (2 * M)`, let `p` be the first step where `ψ` visits a vertex on the tile's
anti-diagonal `lx + ly = 2 * M - 1`. Then `0 < p` and there exists a `2 * M`-element subset
`W ⊆ visitBoundary (diamondDAG b).rev (tileRule b M hM) (ψ.take p).toFinset` consisting entirely
of vertices inside tile `(tx, ty)`. -/
theorem bd22_lem22_diamond_monotone_rays {b M : ℕ} (hM : 1 ≤ M)
    {ψ : List (Fin b × Fin b)} (hψ : IsVisit (diamondDAG b).rev (tileRule b M hM) ψ)
    (tx ty : Fin (b / (2 * M))) :
    ∃ (p : ℕ) (hp : p < ψ.length) (W : Finset (Fin b × Fin b)),
      0 < p ∧
      inTile b M tx.val ty.val (ψ.get ⟨p, hp⟩) ∧
      (∀ (j : ℕ) (hj : j < p), inTile b M tx.val ty.val (ψ.get ⟨j, by omega⟩) →
        revX (ψ.get ⟨j, by omega⟩) % (2 * M) + revY (ψ.get ⟨j, by omega⟩) % (2 * M) ≠ 2 * M - 1) ∧
      W.card = 2 * M ∧
      (∀ w ∈ W, inTile b M tx.val ty.val w) ∧
      W ⊆ visitBoundary (diamondDAG b).rev (tileRule b M hM) (ψ.take p).toFinset := by
  let tv : ∀ lx ly : ℕ, lx < 2 * M → ly < 2 * M → Fin b × Fin b := fun lx ly hlx hly =>
    ofRev (tx.val * (2 * M) + lx) (ty.val * (2 * M) + ly)
      (tileVert_props hM tx.isLt ty.isLt hlx hly).1
      (tileVert_props hM tx.isLt ty.isLt hlx hly).2.1
  have htv_xy : ∀ lx ly hlx hly,
      revX (tv lx ly hlx hly) = tx.val * (2 * M) + lx ∧ revY (tv lx ly hlx hly) = ty.val * (2 * M) + ly :=
    fun lx ly hlx hly => revXY_ofRev _ _
  have htv_tile : ∀ lx ly hlx hly, inTile b M tx.val ty.val (tv lx ly hlx hly) := fun lx ly hlx hly => by
    have hxy := htv_xy lx ly hlx hly
    simp only [inTile, hxy.1, hxy.2, Nat.add_mul, one_mul]
    exact ⟨Nat.le_add_right _ _, by omega, Nat.le_add_right _ _, by omega⟩
  have htv_mod : ∀ lx ly hlx hly,
      revX (tv lx ly hlx hly) / (2 * M) = tx.val ∧ revX (tv lx ly hlx hly) % (2 * M) = lx ∧
      revY (tv lx ly hlx hly) / (2 * M) = ty.val ∧ revY (tv lx ly hlx hly) % (2 * M) = ly := fun lx ly hlx hly => by
    have hxy := htv_xy lx ly hlx hly
    have hp := tileVert_props hM tx.isLt ty.isLt hlx hly
    rw [hxy.1, hxy.2]; exact ⟨hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2⟩
  have hex_diag : ∃ idx : ℕ, ∃ hidx : idx < ψ.length,
      inTile b M tx.val ty.val (ψ.get ⟨idx, hidx⟩) ∧
      revX (ψ.get ⟨idx, hidx⟩) % (2 * M) + revY (ψ.get ⟨idx, hidx⟩) % (2 * M) = 2 * M - 1 := by
    let w0 := tv (2 * M - 1) 0 (by omega) (by omega)
    obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (mem_of_isVisit hψ w0)
    refine ⟨idx, hidx, ?_, ?_⟩
    · change inTile b M tx.val ty.val (ψ[idx]'hidx)
      rw [hget]; exact htv_tile (2 * M - 1) 0 (by omega) (by omega)
    · change revX (ψ[idx]'hidx) % (2 * M) + revY (ψ[idx]'hidx) % (2 * M) = 2 * M - 1
      rw [hget]; dsimp only [w0]; have hm := htv_mod (2 * M - 1) 0 (by omega) (by omega); omega
  classical
  set p := Nat.find hex_diag
  obtain ⟨hp, hp_tile, hp_diag⟩ := Nat.find_spec hex_diag
  change p < ψ.length at hp
  change inTile b M tx.val ty.val (ψ.get ⟨p, hp⟩) at hp_tile
  change revX (ψ.get ⟨p, hp⟩) % (2 * M) + revY (ψ.get ⟨p, hp⟩) % (2 * M) = 2 * M - 1 at hp_diag
  set S := (ψ.take p).toFinset
  have hno_diag : ∀ lx ly (hlx : lx < 2 * M) (hly : ly < 2 * M),
      lx + ly = 2 * M - 1 → tv lx ly hlx hly ∉ S := by
    intro lx ly hlx hly hsum hmem
    obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
    have hlen : (ψ.take p).length = min p ψ.length := List.length_take
    have hmin := Nat.find_min hex_diag (show j < p by omega); push Not at hmin
    have hEq : ψ.get ⟨j, by omega⟩ = tv lx ly hlx hly := (List.getElem_take (h := hj)).symm.trans hgetj
    have hm := htv_mod lx ly hlx hly
    exact hmin (by omega) (hEq ▸ htv_tile lx ly hlx hly) (by rw [hEq, hm.2.1, hm.2.2.2]; exact hsum)
  have htile_en : ∀ {u v : Fin b × Fin b},
      inTile b M tx.val ty.val u → inTile b M tx.val ty.val v →
      (diamondDAG b).rev.edge u v = true →
      u ∈ S → v ∉ S → v ∈ visitBoundary (diamondDAG b).rev (tileRule b M hM) S := by
    intro u v hu hv huv huS hvnot
    rw [mem_visitBoundary]
    refine ⟨hvnot, {u}, ?_, Finset.singleton_nonempty u, Finset.singleton_subset_iff.mpr huS⟩
    obtain ⟨hv_divX, hv_divY⟩ := inTile_div_eq hM hv
    obtain ⟨hu_divX, hu_divY⟩ := inTile_div_eq hM hu
    have hne0 : ¬ (revX v % (2 * M) = 0 ∧ revY v % (2 * M) = 0) := by
      rintro ⟨hx0, hy0⟩
      have hxv : revX v = tx.val * (2 * M) := by
        have := Nat.div_add_mod (revX v) (2 * M); rw [hv_divX, hx0] at this; linarith
      have hyv : revY v = ty.val * (2 * M) := by
        have := Nat.div_add_mod (revY v) (2 * M); rw [hv_divY, hy0] at this; linarith
      have hed := (diamondDAG_rev_edge_iff u v).mp huv
      have := hu.1; have := hu.2.2.1; omega
    have hltX : revX v < (b / (2 * M)) * (2 * M) := lt_of_lt_of_le hv.2.1 (Nat.mul_le_mul_right (2 * M) tx.isLt)
    have hltY : revY v < (b / (2 * M)) * (2 * M) := lt_of_lt_of_le hv.2.2.2 (Nat.mul_le_mul_right (2 * M) ty.isLt)
    dsimp only [tileRule]
    split_ifs with hc
    · exact Finset.mem_image.mpr ⟨u, Finset.mem_filter.mpr
        ⟨((diamondDAG b).rev.mem_pre u v).mpr huv, hu_divX.trans hv_divX.symm, hu_divY.trans hv_divY.symm⟩, rfl⟩
    · exact absurd ⟨hltX, hltY, hne0⟩ hc
  let lxStar := revX (ψ.get ⟨p, hp⟩) % (2 * M)
  let lyStar := revY (ψ.get ⟨p, hp⟩) % (2 * M)
  have hstar_eq : tv lxStar lyStar (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) = ψ.get ⟨p, hp⟩ := by
    obtain ⟨hp_divX, hp_divY⟩ := inTile_div_eq hM hp_tile
    have hlx_lt : lxStar < 2 * M := Nat.mod_lt _ (by omega)
    have hly_lt : lyStar < 2 * M := Nat.mod_lt _ (by omega)
    apply eq_of_revXY_eq
    · rw [(htv_xy lxStar lyStar hlx_lt hly_lt).1]
      have h1 := Nat.div_add_mod (revX (ψ.get ⟨p, hp⟩)) (2 * M)
      rw [hp_divX, Nat.mul_comm] at h1; dsimp [lxStar]; omega
    · rw [(htv_xy lxStar lyStar hlx_lt hly_lt).2]
      have h2 := Nat.div_add_mod (revY (ψ.get ⟨p, hp⟩)) (2 * M)
      rw [hp_divY, Nat.mul_comm] at h2; dsimp [lyStar]; omega
  have hpath : ∃ (px py : ℕ → ℕ) (hsum : ∀ t ≤ 2 * M - 1, px t + py t = t),
      px (2 * M - 1) = lxStar ∧ py (2 * M - 1) = lyStar ∧
      (∀ (t : ℕ) (ht : t < 2 * M - 1),
        tv (px t) (py t) (by have := hsum t (by omega); omega) (by have := hsum t (by omega); omega) ∈ S) ∧
      (∀ t < 2 * M - 1, (px (t + 1) = px t + 1 ∧ py (t + 1) = py t) ∨
        (px (t + 1) = px t ∧ py (t + 1) = py t + 1)) := by
    have hback : ∀ d : ℕ, d ≤ 2 * M - 1 →
        ∃ (px py : ℕ → ℕ),
          (∀ t, 2 * M - 1 - d ≤ t → t ≤ 2 * M - 1 → px t + py t = t) ∧
          px (2 * M - 1) = lxStar ∧ py (2 * M - 1) = lyStar ∧
          (∀ t, 2 * M - 1 - d ≤ t → t < 2 * M - 1 →
            ∃ (hlx : px t < 2 * M) (hly : py t < 2 * M), tv (px t) (py t) hlx hly ∈ S) ∧
          (∀ t, 2 * M - 1 - d ≤ t → t < 2 * M - 1 →
            (px (t + 1) = px t + 1 ∧ py (t + 1) = py t) ∨
            (px (t + 1) = px t ∧ py (t + 1) = py t + 1)) := by
      intro d
      induction d with
      | zero =>
          intro _
          refine ⟨fun _ => lxStar, fun _ => lyStar, fun t hlo hhi => by dsimp only [lxStar, lyStar]; omega,
            rfl, rfl, fun t hlo hhi => by omega, fun t hlo hhi => by omega⟩
      | succ d ih =>
          intro hd
          obtain ⟨px, py, hsum, hpx_end, hpy_end, hinS, hstep⟩ := ih (by omega)
          let t0 := 2 * M - 1 - d
          have ht0_pos : 0 < t0 := Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self d) hd)
          have ht0_lt : t0 < 2 * M :=
            lt_of_le_of_lt (Nat.sub_le (2 * M - 1) d) (Nat.sub_lt (by omega) Nat.zero_lt_one)
          have hsum0 : px t0 + py t0 = t0 := hsum t0 le_rfl (Nat.sub_le _ _)
          have hpx_lt : px t0 < 2 * M := by linarith
          have hpy_lt : py t0 < 2 * M := by linarith
          let u := tv (px t0) (py t0) hpx_lt hpy_lt
          have hu_in_le : ∃ (idx : ℕ) (hidx : idx ≤ p) (hidx' : idx < ψ.length), ψ.get ⟨idx, hidx'⟩ = u := by
            by_cases hd0 : d = 0
            · have ht0_eq : t0 = 2 * M - 1 := by dsimp only [t0]; rw [hd0, Nat.sub_zero]
              refine ⟨p, le_rfl, hp, ?_⟩
              rw [← hstar_eq]; apply eq_of_revXY_eq <;>
                simp only [u, (htv_xy _ _ _ _).1, (htv_xy _ _ _ _).2, ht0_eq, hpx_end, hpy_end]
            · obtain ⟨hlx, hly, huS⟩ := hinS t0 le_rfl (Nat.sub_lt (by omega) (Nat.pos_of_ne_zero hd0))
              obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem (List.mem_toFinset.mp huS)
              have hlen : (ψ.take p).length = min p ψ.length := List.length_take
              have hidx_lt_p : idx < p := Nat.lt_of_lt_of_le hidx (by rw [hlen]; exact Nat.min_le_left _ _)
              refine ⟨idx, le_of_lt hidx_lt_p, lt_trans hidx_lt_p hp,
                (List.getElem_take (h := hidx)).symm.trans (hget.trans ?_)⟩
              apply eq_of_revXY_eq <;> simp only [u, (htv_xy _ _ _ _).1, (htv_xy _ _ _ _).2]
          obtain ⟨idx, hidx_le, hidx_lt, hget_u⟩ := hu_in_le
          have hen_u := hψ.1.2 idx hidx_lt
          rw [hget_u] at hen_u
          rcases hen_u with ⟨Q, hQ, hQsub⟩
          have hu_mod := htv_mod (px t0) (py t0) hpx_lt hpy_lt
          have hu_tile := htv_tile (px t0) (py t0) hpx_lt hpy_lt
          have hcond : revX u < (b / (2 * M)) * (2 * M) ∧ revY u < (b / (2 * M)) * (2 * M) ∧
              ¬ (revX u % (2 * M) = 0 ∧ revY u % (2 * M) = 0) :=
            ⟨lt_of_lt_of_le hu_tile.2.1 (Nat.mul_le_mul_right (2 * M) tx.isLt),
             lt_of_lt_of_le hu_tile.2.2.2 (Nat.mul_le_mul_right (2 * M) ty.isLt),
             fun h => by rw [hu_mod.2.1, hu_mod.2.2.2] at h; rw [h.1, h.2] at hsum0
                         exact Nat.ne_of_gt ht0_pos hsum0.symm⟩
          simp only [tileRule, hcond] at hQ
          rcases Finset.mem_image.mp hQ with ⟨w, hw_filt, rfl⟩
          rcases Finset.mem_filter.mp hw_filt with ⟨hw_pre, hw_dx, hw_dy⟩
          have hw_edge := (diamondDAG_rev_edge_iff w u).mp (((diamondDAG b).rev.mem_pre w u).mp hw_pre)
          have hw_in_S : w ∈ S := by
            have hw_tk := hQsub (Finset.mem_singleton_self w)
            have hpre := List.take_prefix idx (ψ.take p)
            rw [List.take_take, Nat.min_eq_left hidx_le] at hpre
            exact List.mem_toFinset.mpr (hpre.subset (List.mem_toFinset.mp hw_tk))
          have hw_xy_mod : revX w = tx.val * (2 * M) + revX w % (2 * M) ∧
              revY w = ty.val * (2 * M) + revY w % (2 * M) := by
            have h1 := Nat.div_add_mod (revX w) (2 * M); rw [hw_dx, hu_mod.1, Nat.mul_comm] at h1
            have h2 := Nat.div_add_mod (revY w) (2 * M); rw [hw_dy, hu_mod.2.2.1, Nat.mul_comm] at h2
            exact ⟨h1.symm, h2.symm⟩
          have hu_xy := htv_xy (px t0) (py t0) hpx_lt hpy_lt
          have hstep_w : (px t0 = revX w % (2 * M) + 1 ∧ py t0 = revY w % (2 * M)) ∨
              (px t0 = revX w % (2 * M) ∧ py t0 = revY w % (2 * M) + 1) := by
            rw [hu_xy.1, hu_xy.2, hw_xy_mod.1, hw_xy_mod.2] at hw_edge; omega
          let px' : ℕ → ℕ := fun t => if t = 2 * M - 1 - (d + 1) then revX w % (2 * M) else px t
          let py' : ℕ → ℕ := fun t => if t = 2 * M - 1 - (d + 1) then revY w % (2 * M) else py t
          have hne_end : 2 * M - 1 ≠ 2 * M - 1 - (d + 1) :=
            Nat.ne_of_gt (Nat.sub_lt (by omega) (Nat.succ_pos d))
          have ht_add : 2 * M - 1 - (d + 1) + 1 = t0 := by
            change 2 * M - 1 - (d + 1) + 1 = 2 * M - 1 - d
            rw [Nat.sub_add_eq, Nat.sub_add_cancel ht0_pos]
          refine ⟨px', py', fun t hlo hhi => ?_, ?_, ?_, fun t hlo hhi => ?_, fun t hlo hhi => ?_⟩
          · dsimp only [px', py']; split_ifs with heq
            · have hsum_w : revX w % (2 * M) + revY w % (2 * M) + 1 = t0 := by
                rcases hstep_w with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> linarith
              rw [heq]; linarith
            · exact hsum t (by change t0 ≤ t; omega) hhi
          · simp only [px', hne_end, ↓reduceIte]; exact hpx_end
          · simp only [py', hne_end, ↓reduceIte]; exact hpy_end
          · by_cases heq : t = 2 * M - 1 - (d + 1)
            · have hpx_t : px' t = revX w % (2 * M) := by simp [px', heq]
              have hpy_t : py' t = revY w % (2 * M) := by simp [py', heq]
              have hpx_lt' : px' t < 2 * M := by rw [hpx_t]; exact Nat.mod_lt _ (by omega)
              have hpy_lt' : py' t < 2 * M := by rw [hpy_t]; exact Nat.mod_lt _ (by omega)
              refine ⟨hpx_lt', hpy_lt', ?_⟩
              have htv_eq : tv (px' t) (py' t) hpx_lt' hpy_lt' = w := by
                apply eq_of_revXY_eq
                · exact (htv_xy (px' t) (py' t) hpx_lt' hpy_lt').1.trans (hpx_t ▸ hw_xy_mod.1.symm)
                · exact (htv_xy (px' t) (py' t) hpx_lt' hpy_lt').2.trans (hpy_t ▸ hw_xy_mod.2.symm)
              exact htv_eq ▸ hw_in_S
            · simp only [px', py', heq, ↓reduceIte]
              exact hinS t (by change t0 ≤ t; omega) hhi
          · by_cases heq : t = 2 * M - 1 - (d + 1)
            · subst heq
              have hne_t0 : t0 ≠ 2 * M - 1 - (d + 1) := by linarith
              simp only [px', py', ↓reduceIte, ht_add, hne_t0]; exact hstep_w
            · have hne1 : t + 1 ≠ 2 * M - 1 - (d + 1) := by omega
              simp only [px', py', heq, hne1, ↓reduceIte]; exact hstep t (by change t0 ≤ t; omega) hhi
    obtain ⟨px, py, hsum, hpx_end, hpy_end, hinS, hstep⟩ := hback (2 * M - 1) le_rfl
    have h0le : ∀ t, 2 * M - 1 - (2 * M - 1) ≤ t := fun t => by rw [Nat.sub_self]; exact Nat.zero_le t
    refine ⟨px, py, fun t ht => hsum t (h0le t) ht, hpx_end, hpy_end, fun t ht => ?_,
      fun t ht => hstep t (h0le t) ht⟩
    obtain ⟨hlx, hly, hm⟩ := hinS t (h0le t) ht
    convert hm using 1
  obtain ⟨px, py, hsum, hpx_end, hpy_end, hpath_S, hpath_step⟩ := hpath
  have hp_pos : 0 < p := by
    by_contra h0; have hp0 : p = 0 := by omega
    have h0S := hpath_S 0 (by omega)
    simp [S, hp0] at h0S
  have hpx_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ 2 * M - 1 → px t₁ ≤ px t₂ := by
    intro t₁ t₂ h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step m h1m ih =>
        have h1m' : t₁ ≤ m := h1m
        intro hm1
        have hm_lt : m < 2 * M - 1 := by omega
        have hih := ih (by omega)
        change px t₁ ≤ px (m + 1)
        rcases hpath_step m hm_lt with ⟨h1, _⟩ | ⟨h1, _⟩ <;> omega
  have hpy_mono : ∀ t₁ t₂, t₁ ≤ t₂ → t₂ ≤ 2 * M - 1 → py t₁ ≤ py t₂ := by
    intro t₁ t₂ h12
    induction h12 with
    | refl => intro _; exact le_rfl
    | @step m h1m ih =>
        have h1m' : t₁ ≤ m := h1m
        intro hm1
        have hm_lt : m < 2 * M - 1 := by omega
        have hih := ih (by omega)
        change py t₁ ≤ py (m + 1)
        rcases hpath_step m hm_lt with ⟨_, h2⟩ | ⟨_, h2⟩ <;> omega
  have hpx0 : px 0 = 0 := by have := hsum 0 (Nat.zero_le _); omega
  have hpy0 : py 0 = 0 := by have := hsum 0 (Nat.zero_le _); omega
  have hlastX : ∀ k < lxStar, ∃ t < 2 * M - 1, px t = k ∧ px (t + 1) = k + 1 ∧ py (t + 1) = py t := by
    intro k hk
    have hex_t : ∃ t : ℕ, t ≤ 2 * M - 1 ∧ k < px t := ⟨2 * M - 1, le_rfl, by omega⟩
    set t1 := Nat.find hex_t
    obtain ⟨ht1_le, ht1_gt⟩ := Nat.find_spec hex_t
    change t1 ≤ 2 * M - 1 at ht1_le; change k < px t1 at ht1_gt
    have ht1_pos : 0 < t1 := by
      by_contra h0
      have heq : t1 = 0 := by omega
      rw [heq, hpx0] at ht1_gt; omega
    have hprev := Nat.find_min hex_t (show t1 - 1 < t1 by omega); push Not at hprev
    have hpx_le : px (t1 - 1) ≤ k := hprev (by omega)
    rcases hpath_step (t1 - 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show t1 - 1 + 1 = t1 by omega] at h1 h2
      refine ⟨t1 - 1, by omega, by omega, ?_, ?_⟩
      · rw [show t1 - 1 + 1 = t1 by omega]; omega
      · rw [show t1 - 1 + 1 = t1 by omega]; exact h2
    · rw [show t1 - 1 + 1 = t1 by omega] at h1; omega
  have hlastY : ∀ r < lyStar, ∃ t < 2 * M - 1, py t = r ∧ py (t + 1) = r + 1 ∧ px (t + 1) = px t := by
    intro r hr
    have hex_t : ∃ t : ℕ, t ≤ 2 * M - 1 ∧ r < py t := ⟨2 * M - 1, le_rfl, by omega⟩
    set t1 := Nat.find hex_t
    obtain ⟨ht1_le, ht1_gt⟩ := Nat.find_spec hex_t
    change t1 ≤ 2 * M - 1 at ht1_le; change r < py t1 at ht1_gt
    have ht1_pos : 0 < t1 := by
      by_contra h0
      have heq : t1 = 0 := by omega
      rw [heq, hpy0] at ht1_gt; omega
    have hprev := Nat.find_min hex_t (show t1 - 1 < t1 by omega); push Not at hprev
    have hpy_le : py (t1 - 1) ≤ r := hprev (by omega)
    rcases hpath_step (t1 - 1) (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show t1 - 1 + 1 = t1 by omega] at h2; omega
    · rw [show t1 - 1 + 1 = t1 by omega] at h1 h2
      refine ⟨t1 - 1, by omega, by omega, ?_, ?_⟩
      · rw [show t1 - 1 + 1 = t1 by omega]; omega
      · rw [show t1 - 1 + 1 = t1 by omega]; exact h1
  have hwit : ∀ k : Fin (2 * M), ∃ w ∈ visitBoundary (diamondDAG b).rev (tileRule b M hM) S,
      inTile b M tx.val ty.val w ∧
      (k.val < lxStar → revX w % (2 * M) = k.val ∧
        ∃ t < 2 * M - 1, px t = k.val ∧ py t < revY w % (2 * M)) ∧
      (k.val = lxStar → w = ψ.get ⟨p, hp⟩) ∧
      (lxStar < k.val → revY w % (2 * M) = 2 * M - 1 - k.val ∧
        ∃ t < 2 * M - 1, py t = 2 * M - 1 - k.val ∧ px t < revX w % (2 * M)) := by
    intro k
    by_cases hlt : k.val < lxStar
    · obtain ⟨t, ht, hpx_t, _, _⟩ := hlastX k.val hlt
      have hpy_lt : py t < 2 * M - 1 - k.val := by have := hsum t (by omega); omega
      have hex_y : ∃ (y : ℕ) (hy : y < 2 * M), py t < y ∧ y ≤ 2 * M - 1 - k.val ∧
          tv k.val y (by omega) hy ∉ S :=
        ⟨2 * M - 1 - k.val, by omega, hpy_lt, le_rfl,
          hno_diag k.val (2 * M - 1 - k.val) (by omega) (by omega) (by omega)⟩
      set y0 := Nat.find hex_y
      obtain ⟨hy0_lt, hy0_gt, hy0_le, hy0_not⟩ := Nat.find_spec hex_y
      change y0 < 2 * M at hy0_lt; change py t < y0 at hy0_gt; change y0 ≤ 2 * M - 1 - k.val at hy0_le
      have hy0_prev_S : tv k.val (y0 - 1) (by omega) (by omega) ∈ S := by
        by_cases heq : y0 - 1 = py t
        · have hEq : tv k.val (y0 - 1) (by omega) (by omega) =
              tv (px t) (py t) (by have := hsum t (by omega); omega) (by have := hsum t (by omega); omega) := by
            apply eq_of_revXY_eq <;> simp only [(htv_xy _ _ _ _).1, (htv_xy _ _ _ _).2, hpx_t, heq]
          exact hEq ▸ hpath_S t ht
        · have hmin := Nat.find_min hex_y (show y0 - 1 < y0 by omega); push Not at hmin
          exact hmin (by omega) (by omega) (by omega)
      let w := tv k.val y0 (by omega) hy0_lt
      have hwB : w ∈ visitBoundary (diamondDAG b).rev (tileRule b M hM) S :=
        htile_en (htv_tile k.val (y0 - 1) (by omega) (by omega)) (htv_tile k.val y0 (by omega) hy0_lt)
          ((diamondDAG_rev_edge_iff (tv k.val (y0 - 1) (by omega) (by omega)) w).mpr (Or.inr
            ⟨by dsimp only [w]
                rw [(htv_xy k.val (y0 - 1) (by omega) (by omega)).1, (htv_xy k.val y0 (by omega) hy0_lt).1],
             by dsimp only [w]
                rw [(htv_xy k.val (y0 - 1) (by omega) (by omega)).2, (htv_xy k.val y0 (by omega) hy0_lt).2]; omega⟩))
          hy0_prev_S hy0_not
      have hmod := htv_mod k.val y0 (by omega) hy0_lt
      exact ⟨w, hwB, htv_tile k.val y0 (by omega) hy0_lt,
        fun _ => ⟨hmod.2.1, t, ht, hpx_t, by rw [hmod.2.2.2]; exact hy0_gt⟩,
        fun h => by omega, fun h => by omega⟩
    · by_cases heq : k.val = lxStar
      · have hsum_prev := hsum (2 * M - 2) (by omega)
        have hprev_S : tv (px (2 * M - 2)) (py (2 * M - 2)) (by omega) (by omega) ∈ S :=
          hpath_S (2 * M - 2) (by omega)
        have hstep_last := hpath_step (2 * M - 2) (by omega)
        rw [show 2 * M - 2 + 1 = 2 * M - 1 by omega, hpx_end, hpy_end] at hstep_last
        have hedge : (diamondDAG b).rev.edge (tv (px (2 * M - 2)) (py (2 * M - 2)) (by omega) (by omega))
            (ψ.get ⟨p, hp⟩) = true := by
          have hlx_lt : lxStar < 2 * M := Nat.mod_lt _ (by omega)
          have hly_lt : lyStar < 2 * M := Nat.mod_lt _ (by omega)
          rw [← hstar_eq, diamondDAG_rev_edge_iff,
            (htv_xy (px (2 * M - 2)) (py (2 * M - 2)) (by omega) (by omega)).1,
            (htv_xy (px (2 * M - 2)) (py (2 * M - 2)) (by omega) (by omega)).2,
            (htv_xy lxStar lyStar hlx_lt hly_lt).1, (htv_xy lxStar lyStar hlx_lt hly_lt).2]
          rcases hstep_last with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left; exact ⟨by omega, by omega⟩
          · right; exact ⟨by omega, by omega⟩
        have hnotS : ψ.get ⟨p, hp⟩ ∉ S := hstar_eq ▸ hno_diag lxStar lyStar
          (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) hp_diag
        have hwB := htile_en (htv_tile (px (2 * M - 2)) (py (2 * M - 2)) (by omega) (by omega))
          hp_tile hedge hprev_S hnotS
        exact ⟨ψ.get ⟨p, hp⟩, hwB, hp_tile, fun h => by omega, fun _ => rfl, fun h => by omega⟩
      · let r := 2 * M - 1 - k.val
        have hr_lt : r < lyStar := by dsimp only [r, lxStar, lyStar]; omega
        obtain ⟨t, ht, hpy_t, _, _⟩ := hlastY r hr_lt
        have hpx_lt : px t < 2 * M - 1 - r := by have := hsum t (by omega); omega
        have hex_x : ∃ (x : ℕ) (hx : x < 2 * M), px t < x ∧ x ≤ 2 * M - 1 - r ∧
            tv x r hx (by omega) ∉ S :=
          ⟨2 * M - 1 - r, by omega, hpx_lt, le_rfl, hno_diag (2 * M - 1 - r) r (by omega) (by omega) (by omega)⟩
        set x0 := Nat.find hex_x
        obtain ⟨hx0_lt, hx0_gt, hx0_le, hx0_not⟩ := Nat.find_spec hex_x
        change x0 < 2 * M at hx0_lt; change px t < x0 at hx0_gt; change x0 ≤ 2 * M - 1 - r at hx0_le
        have hx0_prev_S : tv (x0 - 1) r (by omega) (by omega) ∈ S := by
          by_cases heqx : x0 - 1 = px t
          · have hEq : tv (x0 - 1) r (by omega) (by omega) =
                tv (px t) (py t) (by have := hsum t (by omega); omega) (by have := hsum t (by omega); omega) := by
              apply eq_of_revXY_eq <;> simp only [(htv_xy _ _ _ _).1, (htv_xy _ _ _ _).2, hpy_t, heqx]
            exact hEq ▸ hpath_S t ht
          · have hmin := Nat.find_min hex_x (show x0 - 1 < x0 by omega); push Not at hmin
            exact hmin (by omega) (by omega) (by omega)
        let w := tv x0 r hx0_lt (by omega)
        have hwB : w ∈ visitBoundary (diamondDAG b).rev (tileRule b M hM) S :=
          htile_en (htv_tile (x0 - 1) r (by omega) (by omega)) (htv_tile x0 r hx0_lt (by omega))
            ((diamondDAG_rev_edge_iff (tv (x0 - 1) r (by omega) (by omega)) w).mpr (Or.inl
              ⟨by dsimp only [w]
                  rw [(htv_xy (x0 - 1) r (by omega) (by omega)).1, (htv_xy x0 r hx0_lt (by omega)).1]; omega,
               by dsimp only [w]
                  rw [(htv_xy (x0 - 1) r (by omega) (by omega)).2, (htv_xy x0 r hx0_lt (by omega)).2]⟩))
            hx0_prev_S hx0_not
        have hmod := htv_mod x0 r hx0_lt (by omega)
        exact ⟨w, hwB, htv_tile x0 r hx0_lt (by omega),
          fun h => by omega, fun h => by omega,
          fun _ => ⟨hmod.2.2.2, t, ht, hpy_t, by rw [hmod.2.1]; exact hx0_gt⟩⟩
  let f : Fin (2 * M) → Fin b × Fin b := fun k => (hwit k).choose
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ hEq
    dsimp only [f] at hEq
    have hs1 := (hwit k₁).choose_spec.2.2
    have hs2 := (hwit k₂).choose_spec.2.2
    rcases lt_trichotomy k₁.val lxStar with h1 | h1 | h1 <;>
    rcases lt_trichotomy k₂.val lxStar with h2 | h2 | h2
    · exact Fin.ext (by rw [← (hs1.1 h1).1, hEq, (hs2.1 h2).1])
    · exfalso; have ha := (hs1.1 h1).1; rw [hEq, hs2.2.1 h2] at ha; dsimp only [lxStar] at h1; omega
    · exfalso
      obtain ⟨hx1, t₁, ht₁, hpx1, hpy1⟩ := hs1.1 h1
      obtain ⟨hy2, t₂, ht₂, hpy2, hpx2⟩ := hs2.2.2 h2
      rw [hEq] at hx1 hpy1
      have hlt12 : t₁ < t₂ := by
        by_contra hge; push Not at hge
        have := hpy_mono t₂ t₁ hge (by omega); omega
      have hlt21 : t₂ < t₁ := by
        by_contra hge; push Not at hge
        have := hpx_mono t₁ t₂ hge (by omega); omega
      omega
    · exfalso; have hb := (hs2.1 h2).1; rw [← hEq, hs1.2.1 h1] at hb; dsimp only [lxStar] at h2; omega
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      have hb := (hs2.2.2 h2).1; rw [← hEq, hs1.2.1 h1] at hb
      have hsum_star : lxStar + lyStar = 2 * M - 1 := hp_diag
      have hadd : lyStar + k₂.val = 2 * M - 1 := by
        change lyStar = 2 * M - 1 - k₂.val at hb
        rw [hb, Nat.sub_add_cancel (Nat.le_sub_one_of_lt k₂.isLt)]
      linarith
    · exfalso
      obtain ⟨hy1, t₁, ht₁, hpy1, hpx1⟩ := hs1.2.2 h1
      obtain ⟨hx2, t₂, ht₂, hpx2, hpy2⟩ := hs2.1 h2
      rw [hEq] at hy1 hpx1
      have hlt12 : t₁ < t₂ := by
        by_contra hge; push Not at hge
        have := hpx_mono t₂ t₁ hge (by omega); omega
      have hlt21 : t₂ < t₁ := by
        by_contra hge; push Not at hge
        have := hpy_mono t₁ t₂ hge (by omega); omega
      omega
    · exfalso
      have ha := (hs1.2.2 h1).1; rw [hEq, hs2.2.1 h2] at ha
      have hsum_star : lxStar + lyStar = 2 * M - 1 := hp_diag
      have hadd : lyStar + k₁.val = 2 * M - 1 := by
        change lyStar = 2 * M - 1 - k₁.val at ha
        rw [ha, Nat.sub_add_cancel (Nat.le_sub_one_of_lt k₁.isLt)]
      linarith
    · have ha := (hs1.2.2 h1).1; have hb := (hs2.2.2 h2).1; rw [hEq] at ha
      have hk1 := k₁.isLt; have hk2 := k₂.isLt; exact Fin.ext (by omega)
  let W : Finset (Fin b × Fin b) := Finset.univ.image f
  refine ⟨p, hp, W, hp_pos, hp_tile, ?_, ?_, ?_, ?_⟩
  · intro j hj htile hdiag
    have hmin := Nat.find_min hex_diag hj; push Not at hmin
    exact hmin (by omega) htile hdiag
  · rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_fin]
  · intro w hw; rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩; exact (hwit k).choose_spec.2.1
  · intro w hw; rcases Finset.mem_image.mp hw with ⟨k, _, rfl⟩; exact (hwit k).choose_spec.1

/-- **Theorem 18 / arXiv Theorem 23 (Exact `b × b` Diamond DAG I/O Lower Bound, repairing FSTTCS
L835 dropped square and arXiv segment indices):**
For every `1 ≤ M`, `2 ≤ b`, and every valid I/O computation `comp` of `diamondDAG b` with cache
size `M`:
- `comp.writes ≥ (b / (2 * M)) ^ 2 * M`,
- `comp.reads ≥ (b / (2 * M)) ^ 2 * M`,
- `comp.total ≥ 2 * (b / (2 * M)) ^ 2 * M`.
In particular, whenever `2 * M ∣ b`, `b ^ 2 ≤ 2 * M * comp.total`. -/
theorem bd22_thm23_diamond_io_lower_bound {b M : ℕ} (hM : 1 ≤ M) (hb : 2 ≤ b)
    (comp : IOComp (diamondDAG b) M) :
    (b / (2 * M)) ^ 2 * M ≤ comp.writes ∧
      (b / (2 * M)) ^ 2 * M ≤ comp.reads ∧
      2 * (b / (2 * M)) ^ 2 * M ≤ comp.total ∧
      (2 * M ∣ b → b ^ 2 ≤ 2 * M * comp.total) := by
  let m := b / (2 * M)
  have hIO_card : (diamondDAG b).inputs.card = 1 ∧ (diamondDAG b).outputs.card = 1 := by
    rw [diamondDAG_inputs (by omega), diamondDAG_outputs (by omega)]; simp
  have hdisj := diamondDAG_disjoint_io hb
  have hpart_all : ∀ ψ : List (Fin b × Fin b), IsVisit (diamondDAG b).rev (tileRule b M hM) ψ →
      ∃ P : SegPartition ψ.length, m ^ 2 * M ≤ writeLB (diamondDAG b) (tileRule b M hM) ψ P M := by
    intro ψ hvis
    let r := tileRule b M hM
    by_cases hm0 : m = 0
    · refine ⟨⟨1, fun i => if i.val = 0 then 0 else ψ.length, by simp, by simp, ?_⟩, by simp [hm0]⟩
      intro a b' hab
      have ha0 : a.val = 0 := by omega
      have hb1 : b'.val = 1 := by omega
      have hlen : 0 < ψ.length := by rw [hvis.2, Fintype.card_prod, Fintype.card_fin]; nlinarith
      simp [ha0, hb1, hlen]
    · have htile_data := fun t : Fin m × Fin m => bd22_lem22_diamond_monotone_rays hM hvis t.1 t.2
      let pOf : Fin m × Fin m → ℕ := fun t => (htile_data t).choose
      let WOf : Fin m × Fin m → Finset (Fin b × Fin b) := fun t => (htile_data t).choose_spec.choose_spec.choose
      have hpOf_lt : ∀ t, pOf t < ψ.length := fun t => (htile_data t).choose_spec.choose
      have hpOf_pos : ∀ t, 0 < pOf t := fun t => (htile_data t).choose_spec.choose_spec.choose_spec.1
      have hpOf_tile : ∀ t, inTile b M t.1.val t.2.val (ψ.get ⟨pOf t, hpOf_lt t⟩) := fun t =>
        (htile_data t).choose_spec.choose_spec.choose_spec.2.1
      have hWOf_card : ∀ t, (WOf t).card = 2 * M := fun t =>
        (htile_data t).choose_spec.choose_spec.choose_spec.2.2.2.1
      have hWOf_tile : ∀ t w, w ∈ WOf t → inTile b M t.1.val t.2.val w := fun t =>
        (htile_data t).choose_spec.choose_spec.choose_spec.2.2.2.2.1
      have hWOf_B : ∀ t, WOf t ⊆ visitBoundary (diamondDAG b).rev r (ψ.take (pOf t)).toFinset := fun t =>
        (htile_data t).choose_spec.choose_spec.choose_spec.2.2.2.2.2
      have htile_disj : ∀ t₁ t₂ : Fin m × Fin m, t₁ ≠ t₂ →
          ∀ w, inTile b M t₁.1.val t₁.2.val w → ¬ inTile b M t₂.1.val t₂.2.val w := by
        intro t₁ t₂ hne w h1 h2
        obtain ⟨h1x, h1y⟩ := inTile_div_eq hM h1
        obtain ⟨h2x, h2y⟩ := inTile_div_eq hM h2
        exact hne (Prod.ext (Fin.ext (h1x.symm.trans h2x)) (Fin.ext (h1y.symm.trans h2y)))
      have hpOf_inj : Function.Injective pOf := fun t₁ t₂ hEq => by
        by_contra hne
        have h1 := hpOf_tile t₁; have h2 := hpOf_tile t₂
        have hgetEq : ψ.get ⟨pOf t₁, hpOf_lt t₁⟩ = ψ.get ⟨pOf t₂, hpOf_lt t₂⟩ := by
          congr 1; exact Fin.ext hEq
        rw [hgetEq] at h1
        exact htile_disj t₁ t₂ hne _ h1 h2
      let pSet : Finset ℕ := Finset.univ.image pOf
      have hpSet_card : pSet.card = m ^ 2 := by
        rw [Finset.card_image_of_injective _ hpOf_inj, Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
        ring
      let pSorted : List ℕ := pSet.sort (· ≤ ·)
      have hpSorted_len : pSorted.length = m ^ 2 := by
        rw [Finset.length_sort, hpSet_card]
      have hpSorted_lt_chain : ∀ (a b' : ℕ) (ha : a < pSorted.length) (hb' : b' < pSorted.length),
          a < b' → pSorted[a]'ha < pSorted[b']'hb' := by
        have hpw_le := Finset.pairwise_sort pSet (· ≤ ·)
        have hnd := Finset.sort_nodup pSet (· ≤ ·)
        intro a b' ha hb' hab
        have hle : pSorted[a]'ha ≤ pSorted[b']'hb' := List.pairwise_iff_getElem.mp hpw_le a b' ha hb' hab
        have hne : pSorted[a]'ha ≠ pSorted[b']'hb' := fun hEq => by
          have := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨a, ha⟩) (a₂ := ⟨b', hb'⟩) hEq)
          dsimp only at this; omega
        omega
      have hpSorted_mem : ∀ (j : ℕ) (hj : j < pSorted.length),
          0 < pSorted[j]'hj ∧ pSorted[j]'hj < ψ.length := fun j hj => by
        have hmem : pSorted[j]'hj ∈ pSet := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hj)
        rcases Finset.mem_image.mp hmem with ⟨t, _, hEq⟩
        rw [← hEq]; exact ⟨hpOf_pos t, hpOf_lt t⟩
      have hψ_pos : 0 < ψ.length := by rw [hvis.2, Fintype.card_prod, Fintype.card_fin]; nlinarith
      let cut : Fin (m ^ 2 + 1 + 1) → ℕ := fun idx =>
        if h0 : idx.val = 0 then 0
        else if hlast : idx.val = m ^ 2 + 1 then ψ.length
        else pSorted[idx.val - 1]'(by omega)
      have hcut_sm : StrictMono cut := by
        intro a b' hab
        dsimp only [cut]
        split_ifs with ha0 hb0 haL hbL
        · omega
        · exact hψ_pos
        · exact (hpSorted_mem (b'.val - 1) (by omega)).1
        · omega
        · omega
        · omega
        · omega
        · exact (hpSorted_mem (a.val - 1) (by omega)).2
        · exact hpSorted_lt_chain (a.val - 1) (b'.val - 1) (by omega) (by omega) (by omega)
      let P : SegPartition ψ.length := ⟨m ^ 2 + 1, cut, by simp [cut], by simp [cut], hcut_sm⟩
      have hW_disj : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin m × Fin m)) : Set (Fin m × Fin m)) WOf := by
        intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]; rw [Finset.disjoint_left]
        intro w hw1 hw2; exact htile_disj t₁ t₂ hne w (hWOf_tile t₁ w hw1) (hWOf_tile t₂ w hw2)
      let Wtot : Finset (Fin b × Fin b) := Finset.univ.biUnion WOf
      have hWtot_card : Wtot.card = m ^ 2 * (2 * M) := by
        rw [Finset.card_biUnion hW_disj]
        calc ∑ t : Fin m × Fin m, (WOf t).card
            = ∑ _t : Fin m × Fin m, (2 * M) := Finset.sum_congr rfl fun t _ => hWOf_card t
          _ = m ^ 2 * (2 * M) := by
              simp [Finset.sum_const, Fintype.card_prod, Fintype.card_fin, smul_eq_mul, pow_two]
      let tailSegs : Finset (Fin P.k) := Finset.univ.filter fun j : Fin P.k => 0 < j.val
      have htail_card : tailSegs.card = m ^ 2 := by
        have heq : tailSegs = Finset.univ.erase ⟨0, Nat.succ_pos _⟩ := by
          ext j; simp only [tailSegs, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase,
            ne_eq, Fin.ext_iff, and_true]
          omega
        rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        dsimp only [P]; omega
      have hWtot_sub : Wtot ⊆ tailSegs.biUnion (fun j =>
          enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)) := by
        intro w hw
        rcases Finset.mem_biUnion.mp hw with ⟨t, _, hwt⟩
        have hwB := hWOf_B t hwt
        obtain ⟨g, hg, hgetg⟩ := List.getElem_of_mem (mem_of_isVisit hvis w)
        have hp_le_g : pOf t ≤ g := by
          by_contra hlt; push Not at hlt
          have hmem : w ∈ (ψ.take (pOf t)).toFinset := by
            rw [List.mem_toFinset]
            have hg' : g < (ψ.take (pOf t)).length := by rw [List.length_take]; omega
            have hEq : (ψ.take (pOf t))[g]'hg' = w := by rw [List.getElem_take]; exact hgetg
            rw [← hEq]; exact List.getElem_mem hg'
          exact ((mem_visitBoundary _ _ _ w).mp hwB).1 hmem
        have hex_c : ∃ idx : ℕ, ∃ hidx : idx < P.k + 1, g < P.cut ⟨idx, hidx⟩ :=
          ⟨P.k, Nat.lt_succ_self P.k, by rw [P.cut_last]; exact hg⟩
        classical
        set idx := Nat.find hex_c
        obtain ⟨hidx, hlt⟩ := Nat.find_spec hex_c
        change idx < P.k + 1 at hidx; change g < P.cut ⟨idx, hidx⟩ at hlt
        have hidx_pos : 0 < idx := by
          by_contra h0; have hi0 : idx = 0 := by omega
          have hEq : (⟨idx, hidx⟩ : Fin (P.k + 1)) = ⟨0, Nat.succ_pos P.k⟩ := Fin.ext hi0
          rw [hEq, P.cut_zero] at hlt; omega
        have hmin := Nat.find_min hex_c (show idx - 1 < idx by omega); push Not at hmin
        have hcut_lo : P.cut ⟨idx - 1, by omega⟩ ≤ g := hmin (by omega)
        let j : Fin P.k := ⟨idx - 1, by omega⟩
        have hj_succ : P.cut j.succ = P.cut ⟨idx, hidx⟩ := by congr 1; exact Fin.ext (by dsimp [j]; omega)
        have hp_in_sort : pOf t ∈ pSorted :=
          (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_image_of_mem pOf (Finset.mem_univ t))
        obtain ⟨a, ha, hgeta⟩ := List.getElem_of_mem hp_in_sort
        have hcut_a : P.cut ⟨a + 1, by dsimp [P]; omega⟩ = pOf t := by
          dsimp only [P, cut]
          simp only [show a + 1 ≠ 0 by omega, show a + 1 ≠ m ^ 2 + 1 by omega, ↓reduceDIte, Nat.add_sub_cancel]
          exact hgeta
        have ha_lt_idx : a + 1 < idx := by
          by_contra hge; push Not at hge
          have hle := P.strictMono.monotone (show (⟨idx, hidx⟩ : Fin (P.k + 1)) ≤ ⟨a + 1, by dsimp [P]; omega⟩ from hge)
          rw [hcut_a] at hle; omega
        have hj_pos : 0 < j.val := by dsimp [j]; omega
        have hp_le_cut : pOf t ≤ P.cut j.castSucc := by
          rw [← hcut_a]
          exact P.strictMono.monotone (show (⟨a + 1, by dsimp [P]; omega⟩ : Fin (P.k + 1)) ≤ j.castSucc from by
            change a + 1 ≤ idx - 1; omega)
        refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_pos⟩, ?_⟩
        unfold enteringBoundary
        refine Finset.mem_inter.mpr ⟨Finset.mem_union_right _ ?_, ?_⟩
        · rw [mem_visitBoundary]
          refine ⟨?_, nonemptyEnabledBy_mono ?_ ((mem_visitBoundary _ _ _ w).mp hwB).2⟩
          · intro hmem
            obtain ⟨i', hi', hgeti'⟩ := List.getElem_of_mem (List.mem_toFinset.mp hmem)
            have hlen : (ψ.take (P.cut j.castSucc)).length = min (P.cut j.castSucc) ψ.length := List.length_take
            have hi'_lt : i' < P.cut j.castSucc := Nat.lt_of_lt_of_le hi' (by rw [hlen]; exact Nat.min_le_left _ _)
            have hi'_len : i' < ψ.length := lt_of_lt_of_le hi'_lt (P.cut_le j.castSucc)
            have hEq : ψ[i']'hi'_len = ψ[g]'hg := (List.getElem_take (h := hi')).symm.trans (hgeti'.trans hgetg.symm)
            have hi'g := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hvis.1.1)
              (a₁ := ⟨i', hi'_len⟩) (a₂ := ⟨g, hg⟩) hEq)
            dsimp only at hi'g; change P.cut j.castSucc ≤ g at hcut_lo; omega
          · intro x hx
            have hpre := List.take_prefix (pOf t) (ψ.take (P.cut j.castSucc))
            rw [List.take_take, Nat.min_eq_left hp_le_cut] at hpre
            exact List.mem_toFinset.mpr (hpre.subset (List.mem_toFinset.mp hx))
        · exact (mem_segFinset_iff (P.cut_le j.succ) w).mpr
            ⟨g, hg, hcut_lo, hj_succ.symm ▸ hlt, hgetg⟩
      have hsum_ent : m ^ 2 * (2 * M) ≤
          ∑ j ∈ tailSegs, (enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card :=
        calc m ^ 2 * (2 * M) = Wtot.card := hWtot_card.symm
          _ ≤ (tailSegs.biUnion fun j =>
                enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card :=
              Finset.card_le_card hWtot_sub
          _ ≤ ∑ j ∈ tailSegs, (enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card :=
              Finset.card_biUnion_le
      have hsum_sub : m ^ 2 * M ≤
          ∑ j ∈ tailSegs, ((enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card - M) := by
        have hadd : ∑ j ∈ tailSegs, (enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card ≤
            (∑ j ∈ tailSegs, ((enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card - M)) +
              m ^ 2 * M := by
          have h1 : ∑ j ∈ tailSegs, (enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card ≤
              ∑ j ∈ tailSegs,
                (((enteringBoundary (diamondDAG b) r ψ (P.cut j.castSucc) (P.cut j.succ)).card - M) + M) :=
            Finset.sum_le_sum fun j _ => by omega
          rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, htail_card] at h1
          exact h1
        have h2M : m ^ 2 * (2 * M) = m ^ 2 * M + m ^ 2 * M := by ring
        linarith
      exact ⟨P, le_trans hsum_sub (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)⟩
  obtain ⟨hW, hR, hT⟩ := bd22_thm15_io_lower_bound (qW := m ^ 2 * M) (qR := 0) hdisj (tileRule b M hM)
    (fun ψ hψ => by obtain ⟨P, hP⟩ := hpart_all ψ hψ; exact ⟨P, hP, Nat.zero_le _⟩) comp
  rw [hIO_card.1, hIO_card.2, Nat.add_sub_cancel] at hR hT
  have hR' : m ^ 2 * M ≤ comp.reads := le_trans (le_max_right _ _) hR
  have hT' : 2 * m ^ 2 * M ≤ comp.total := by
    have : m ^ 2 * M + m ^ 2 * M ≤ comp.total :=
      le_trans (Nat.add_le_add_left (le_max_right _ _) _) hT
    linarith
  refine ⟨hW, hR', hT', fun hdvd => ?_⟩
  have hbm : b = m * (2 * M) := (Nat.div_mul_cancel hdvd).symm
  calc b ^ 2 = (m * (2 * M)) ^ 2 := by rw [hbm]
    _ = 2 * M * (2 * m ^ 2 * M) := by ring
    _ ≤ 2 * M * comp.total := Nat.mul_le_mul_left (2 * M) hT'

/-- Slow-memory invariant for Algorithm `A*` before processing tile `(tx, ty)` of side `s = M - 2`:
`(0, 0)` is in `slow`, and every right-edge, top-edge, or overall-output vertex of every strictly
earlier tile `(tx', ty') <_{lex} (tx, ty)` is in `slow`. -/
def tileSlowInv (b s tx ty : ℕ) (hb : 1 ≤ b) (slow : Finset (Fin b × Fin b)) : Prop :=
  (⟨0, hb⟩, ⟨0, hb⟩) ∈ slow ∧
  ∀ v : Fin b × Fin b,
    (v.1.val / s < tx ∨ (v.1.val / s = tx ∧ v.2.val / s < ty)) →
    (v.1.val % s = s - 1 ∨ v.2.val % s = s - 1 ∨ v = (⟨b - 1, by omega⟩, ⟨b - 1, by omega⟩)) →
    v ∈ slow

/-- Helper for Theorem 24: evaluates a single tile `(tx, ty)` of side `s = M - 2` (`3 ≤ M`, `2 ≤ b`)
starting from `(∅, slow)` satisfying `tileSlowInv`, returning to empty cache `(∅, slow')` with
`tileSlowInv` advanced to `(tx, ty + 1)` and at most `4 * M` total I/Os. -/
theorem diamond_eval_one_tile {b M : ℕ} (hM : 3 ≤ M) (hb : 2 ≤ b)
    (tx ty : ℕ) (slow : Finset (Fin b × Fin b))
    (hinv : tileSlowInv b (M - 2) tx ty (by omega) slow) :
    let s := M - 2
    ∃ steps : List (IOStep (Fin b × Fin b)),
      validIOSteps (diamondDAG b) M ⟨∅, slow⟩ steps ∧
      (runIOSteps ⟨∅, slow⟩ steps).cache = ∅ ∧
      slow ⊆ (runIOSteps ⟨∅, slow⟩ steps).slow ∧
      tileSlowInv b s tx (ty + 1) (by omega) (runIOSteps ⟨∅, slow⟩ steps).slow ∧
      ioTotal steps ≤ 4 * M := by
  intro s
  have hs_pos : 1 ≤ s := by omega
  let x0 := tx * s
  let y0 := ty * s
  by_cases hempty : b ≤ x0 ∨ b ≤ y0
  · refine ⟨[], trivial, rfl, Finset.Subset.rfl, ⟨hinv.1, fun v hv hbd => ?_⟩, Nat.zero_le _⟩
    have hv1 := v.1.isLt; have hv2 := v.2.isLt
    rcases hv with hlt | ⟨heq, hlt⟩
    · exact hinv.2 v (Or.inl hlt) hbd
    · by_cases hty : v.2.val / s < ty
      · exact hinv.2 v (Or.inr ⟨heq, hty⟩) hbd
      · exfalso
        have hq1 : v.1.val / s = tx := heq
        have hq2 : v.2.val / s = ty := by omega
        have hx_ge : x0 ≤ v.1.val := by
          have := Nat.div_mul_le_self v.1.val s; rw [hq1] at this; exact this
        have hy_ge : y0 ≤ v.2.val := by
          have := Nat.div_mul_le_self v.2.val s; rw [hq2] at this; exact this
        omega
  · push Not at hempty
    let w := min s (b - x0)
    let h := min s (b - y0)
    have hw_pos : 1 ≤ w := by dsimp [w]; omega
    have hh_pos : 1 ≤ h := by dsimp [h]; omega
    have hw_le_s : w ≤ s := Nat.min_le_left _ _
    have hh_le_s : h ≤ s := Nat.min_le_left _ _
    have hxw_le : x0 + w ≤ b := by have := Nat.min_le_right s (b - x0); omega
    have hyh_le : y0 + h ≤ b := by have := Nat.min_le_right s (b - y0); omega
    -- Canonical mid-row cache: new row `[0, dx)` at `y0 + dy`, plus old row `[dx, w)` at `y0 + dy - 1`.
    let midCache : ℕ → ℕ → Finset (Fin b × Fin b) := fun dy dx =>
      Finset.univ.filter fun v : Fin b × Fin b =>
        (x0 ≤ v.1.val ∧ v.1.val < x0 + dx ∧ v.2.val = y0 + dy) ∨
        (0 < y0 + dy ∧ x0 + dx ≤ v.1.val ∧ v.1.val < x0 + w ∧ v.2.val = y0 + dy - 1)
    -- Phase 1 (before row 0): load bottom border `y0 - 1` if `ty > 0`.
    have hphase1 : ∃ ss1 : List (IOStep (Fin b × Fin b)),
        validIOSteps (diamondDAG b) M ⟨∅, slow⟩ ss1 ∧
        runIOSteps ⟨∅, slow⟩ ss1 = ⟨midCache 0 0, slow⟩ ∧
        ioReads ss1 ≤ (if ty = 0 then 0 else w) ∧ ioWrites ss1 = 0 := by
      by_cases hty0 : ty = 0
      · refine ⟨[], trivial, ?_, by simp [ioReads, hty0], rfl⟩
        have hemp : midCache 0 0 = ∅ := by
          ext v; simp only [midCache, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.notMem_empty, iff_false, y0, hty0, zero_mul, add_zero]
          omega
        rw [runIOSteps, hemp]
      · have hy0_pos : 0 < y0 := by dsimp [y0]; exact Nat.mul_pos (Nat.pos_of_ne_zero hty0) hs_pos
        have hread_prefix : ∀ k ≤ w, ∃ ss : List (IOStep (Fin b × Fin b)),
            validIOSteps (diamondDAG b) M ⟨∅, slow⟩ ss ∧
            runIOSteps ⟨∅, slow⟩ ss =
              ⟨Finset.univ.filter fun v : Fin b × Fin b =>
                x0 ≤ v.1.val ∧ v.1.val < x0 + k ∧ v.2.val = y0 - 1, slow⟩ ∧
            ioReads ss = k ∧ ioWrites ss = 0 := by
          intro k; induction k with
          | zero =>
              intro _; refine ⟨[], trivial, ?_, rfl, rfl⟩
              have hemp : (Finset.univ.filter fun v : Fin b × Fin b =>
                  x0 ≤ v.1.val ∧ v.1.val < x0 + 0 ∧ v.2.val = y0 - 1) = ∅ := by
                ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              rw [runIOSteps, hemp]
          | succ k ihk =>
              intro hk
              obtain ⟨ss, hval, hrun, hr, hw'⟩ := ihk (by omega)
              let u : Fin b × Fin b := (⟨x0 + k, by omega⟩, ⟨y0 - 1, by omega⟩)
              have hu_slow : u ∈ slow := by
                have hqy : y0 - 1 = s * (ty - 1) + (s - 1) := by
                  dsimp only [y0]
                  conv_lhs => rw [show ty = (ty - 1) + 1 by omega]
                  rw [Nat.add_mul, one_mul, Nat.mul_comm, Nat.add_sub_assoc hs_pos]
                apply hinv.2 u
                · right
                  have hx_div : (x0 + k) / s = tx := by
                    dsimp only [x0]; rw [Nat.mul_comm tx s, Nat.mul_add_div hs_pos,
                      Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  have hy_div : (y0 - 1) / s = ty - 1 := by
                    rw [hqy, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
                  dsimp only [u]; rw [hx_div, hy_div]; exact ⟨rfl, by omega⟩
                · right; left
                  dsimp only [u]; rw [hqy, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
              let cur := Finset.univ.filter fun v : Fin b × Fin b =>
                x0 ≤ v.1.val ∧ v.1.val < x0 + k ∧ v.2.val = y0 - 1
              have hcur_card : cur.card ≤ k := by
                by_cases hk0 : k = 0
                · subst hk0
                  have hemp : cur = ∅ := by
                    ext v; simp only [cur, Finset.mem_filter, Finset.mem_univ, true_and,
                      Finset.notMem_empty, iff_false]; omega
                  rw [hemp, Finset.card_empty]
                · have hle : cur.card ≤ (Finset.univ : Finset (Fin k)).card := by
                    apply Finset.card_le_card_of_injOn (fun v : Fin b × Fin b =>
                      if hlt : v.1.val - x0 < k then (⟨v.1.val - x0, hlt⟩ : Fin k) else ⟨0, by omega⟩)
                    · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
                    · intro a ha b' hb' hEq
                      have ha' := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2
                      have hb'' := (Finset.mem_filter.mp (Finset.mem_coe.mp hb')).2
                      have hlt1 : a.1.val - x0 < k := by omega
                      have hlt2 : b'.1.val - x0 < k := by omega
                      simp only [hlt1, hlt2, ↓reduceDIte] at hEq
                      have h1 := congrArg Fin.val hEq; dsimp only at h1
                      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
                  simpa using hle
              refine ⟨ss ++ [.read u], ?_, ?_, ?_, ?_⟩
              · rw [validIOSteps_append, hrun]
                refine ⟨hval, ⟨hu_slow, ?_⟩, trivial⟩
                exact le_trans (Finset.card_insert_le u cur) (by omega)
              · rw [runIOSteps_append, hrun]; simp only [runIOSteps, applyIOStep]
                congr 1; ext v
                simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, u,
                  Prod.ext_iff, Fin.ext_iff]
                omega
              · rw [ioReads_append, hr]; rfl
              · rw [ioWrites_append, hw']; rfl
        obtain ⟨ss, hval, hrun, hr, hw'⟩ := hread_prefix w le_rfl
        have hmid_eq : (Finset.univ.filter fun v : Fin b × Fin b =>
            x0 ≤ v.1.val ∧ v.1.val < x0 + w ∧ v.2.val = y0 - 1) = midCache 0 0 := by
          ext v; simp only [midCache, Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
          constructor <;> intro hv <;> omega
        rw [hmid_eq] at hrun
        exact ⟨ss, hval, hrun, by simp [hty0, hr], hw'⟩
    -- Single cell step `(dy, dx)`: advance `midCache dy dx` to `midCache dy (dx + 1)`, writing boundary cells.
    have hcell : ∀ (dy dx : ℕ) (hdy : dy < h) (hdx : dx < w) (sl : Finset (Fin b × Fin b)),
        slow ⊆ sl →
        ∃ ss : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨midCache dy dx, sl⟩ ss ∧
          (runIOSteps ⟨midCache dy dx, sl⟩ ss).cache = midCache dy (dx + 1) ∧
          sl ⊆ (runIOSteps ⟨midCache dy dx, sl⟩ ss).slow ∧
          ((dx = w - 1 ∨ dy = h - 1) →
            (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩) ∈ (runIOSteps ⟨midCache dy dx, sl⟩ ss).slow) ∧
          ioReads ss ≤ (if dx = 0 ∧ 0 < tx then 1 else 0) + (if x0 + dx = 0 ∧ y0 + dy = 0 then 1 else 0) ∧
          ioWrites ss ≤ (if dx = w - 1 ∨ dy = h - 1 then 1 else 0) := by
      intro dy dx hdy hdx sl hsl
      let cur := midCache dy dx
      have hcur_card : cur.card ≤ w := by
        have hle : cur.card ≤ (Finset.univ : Finset (Fin w)).card := by
          apply Finset.card_le_card_of_injOn (fun v : Fin b × Fin b =>
            if hlt : v.1.val - x0 < w then (⟨v.1.val - x0, hlt⟩ : Fin w) else ⟨0, hw_pos⟩)
          · intro _ _; exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro u hu v hv hEq
            have hu' := (Finset.mem_filter.mp (Finset.mem_coe.mp hu)).2
            have hv' := (Finset.mem_filter.mp (Finset.mem_coe.mp hv)).2
            have hlt1 : u.1.val - x0 < w := by rcases hu' with h1 | h2 <;> omega
            have hlt2 : v.1.val - x0 < w := by rcases hv' with h1 | h2 <;> omega
            simp only [hlt1, hlt2, ↓reduceDIte] at hEq
            have hvx := congrArg Fin.val hEq; dsimp only at hvx
            rcases hu' with h1 | h2 <;> rcases hv' with h3 | h4 <;>
            exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
        simpa using hle
      let v : Fin b × Fin b := (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩)
      -- Assemble optional left-border read, load/compute `v`, optional discards, optional boundary write.
      let needLeft : Prop := dx = 0 ∧ 0 < tx
      let isOrig : Prop := x0 + dx = 0 ∧ y0 + dy = 0
      let needDown : Prop := 0 < y0 + dy
      let needWrite : Prop := dx = w - 1 ∨ dy = h - 1
      have hleft_step : ∃ ssL : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨cur, sl⟩ ssL ∧
          runIOSteps ⟨cur, sl⟩ ssL =
            ⟨if hL : needLeft then
              insert (⟨x0 - 1, by dsimp [needLeft] at hL; dsimp [x0]; have := Nat.mul_pos hL.2 hs_pos; omega⟩,
                ⟨y0 + dy, by omega⟩) cur else cur, sl⟩ ∧
          ioReads ssL = (if needLeft then 1 else 0) ∧ ioWrites ssL = 0 := by
        by_cases hL : needLeft
        · have hx0_pos : 0 < x0 := Nat.mul_pos hL.2 hs_pos
          let uL : Fin b × Fin b := (⟨x0 - 1, by omega⟩, ⟨y0 + dy, by omega⟩)
          have hqx : x0 - 1 = s * (tx - 1) + (s - 1) := by
            dsimp only [x0]
            conv_lhs => rw [show tx = (tx - 1) + 1 by have := hL.2; omega]
            rw [Nat.add_mul, one_mul, Nat.mul_comm, Nat.add_sub_assoc hs_pos]
          have huL_sl : uL ∈ sl := hsl (by
            apply hinv.2 uL
            · left; dsimp only [uL]; rw [hqx, Nat.mul_add_div hs_pos, Nat.div_eq_of_lt (by omega), Nat.add_zero]
              have := hL.2; omega
            · left; dsimp only [uL]; rw [hqx, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)])
          refine ⟨[.read uL], ⟨⟨huL_sl, le_trans (Finset.card_insert_le uL cur) (by omega)⟩, trivial⟩,
            by rw [runIOSteps, runIOSteps, applyIOStep, dite_eq_left_of_eq_true (eq_true hL)],
            by simp only [ioReads, hL, ↓reduceIte]; rfl, rfl⟩
        · exact ⟨[], trivial, by simp [runIOSteps, hL], by simp [ioReads, hL], rfl⟩
      obtain ⟨ssL, hvalL, hrunL, hrL, hwL⟩ := hleft_step
      let c1 := (runIOSteps ⟨cur, sl⟩ ssL).cache
      have hc1_eq : c1 = if hL : needLeft then
          insert (⟨x0 - 1, by dsimp [needLeft] at hL; dsimp [x0]; have := Nat.mul_pos hL.2 hs_pos; omega⟩,
            ⟨y0 + dy, by omega⟩) cur else cur := congrArg IOState.cache hrunL
      have hs1_eq : (runIOSteps ⟨cur, sl⟩ ssL).slow = sl := congrArg IOState.slow hrunL
      have hc1_card : c1.card ≤ w + 1 := by
        rw [hc1_eq]; split_ifs
        · exact le_trans (Finset.card_insert_le _ cur) (by omega)
        · omega
      -- Step 2: `read v` if `isOrig`, else `compute v`.
      let stepV : IOStep (Fin b × Fin b) := if isOrig then .read v else .compute v
      have hvalV : validIOStep (diamondDAG b) M ⟨c1, sl⟩ stepV := by
        dsimp only [stepV]; split_ifs with hO
        · refine ⟨hsl ?_, le_trans (Finset.card_insert_le v c1) (by omega)⟩
          have hv0 : v = (⟨0, by omega⟩, ⟨0, by omega⟩) := Prod.ext (Fin.ext hO.1) (Fin.ext hO.2)
          rw [hv0]; exact hinv.1
        · refine ⟨?_, ?_, le_trans (Finset.card_insert_le v c1) (by omega)⟩
          · rw [diamondDAG_inputs (by omega), Finset.mem_singleton]
            intro hv0; exact hO ⟨congrArg (fun p : Fin b × Fin b => p.1.val) hv0,
              congrArg (fun p : Fin b × Fin b => p.2.val) hv0⟩
          · intro p hp
            have hed := of_decide_eq_true (((diamondDAG b).mem_pre p v).mp hp)
            rw [hc1_eq]
            rcases hed with ⟨hpx, hpy⟩ | ⟨hpx, hpy⟩
            · dsimp only [v] at hpx hpy
              by_cases hdx0 : dx = 0
              · have htx_pos : 0 < tx := by
                  by_contra h0; have htx0 : tx = 0 := by omega
                  dsimp only [x0] at hpx; rw [htx0, zero_mul] at hpx; omega
                have hL : needLeft := ⟨hdx0, htx_pos⟩
                simp only [hL, ↓reduceDIte]
                exact Finset.mem_insert.mpr (Or.inl (Prod.ext (Fin.ext (by dsimp only; omega))
                  (Fin.ext (by dsimp only; omega))))
              · have hnotL : ¬ needLeft := fun h => hdx0 h.1
                simp only [hnotL, ↓reduceDIte]
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl ⟨by omega, by omega, by omega⟩⟩
            · dsimp only [v] at hpx hpy
              have hp_cur : p ∈ cur := Finset.mem_filter.mpr
                ⟨Finset.mem_univ p, Or.inr ⟨by omega, by omega, by omega, by omega⟩⟩
              split_ifs
              · exact Finset.mem_insert_of_mem hp_cur
              · exact hp_cur
      -- Step 3 & 4: discard optional left-border & old-row cell; Step 5: optional write `v`.
      let dL : List (IOStep (Fin b × Fin b)) :=
        if hL : needLeft then
          [.discard (⟨x0 - 1, by dsimp [needLeft] at hL; dsimp [x0]; have := Nat.mul_pos hL.2 hs_pos; omega⟩,
            ⟨y0 + dy, by omega⟩)] else []
      let dD : List (IOStep (Fin b × Fin b)) :=
        if hD : needDown then
          [.discard (⟨x0 + dx, by omega⟩, ⟨y0 + dy - 1, by dsimp [needDown] at hD; omega⟩)] else []
      let wV : List (IOStep (Fin b × Fin b)) := if needWrite then [.write v] else []
      let ss := ssL ++ [stepV] ++ dL ++ dD ++ wV
      have hstL : runIOSteps ⟨cur, sl⟩ ssL = ⟨c1, sl⟩ := ioState_eq_mk rfl hs1_eq
      have hstV : runIOSteps ⟨cur, sl⟩ (ssL ++ [stepV]) = ⟨insert v c1, sl⟩ := by
        rw [runIOSteps_append, hstL]; dsimp only [stepV]; split_ifs <;> rfl
      have hcache_after_disc : (runIOSteps ⟨cur, sl⟩ (ssL ++ [stepV] ++ dL ++ dD)).cache = midCache dy (dx + 1) := by
        rw [runIOSteps_append, runIOSteps_append, hstV]
        ext z
        simp only [dL, dD, midCache, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hL : needLeft <;> by_cases hD : needDown
        · have hx0_pos : 0 < x0 := Nat.mul_pos hL.2 hs_pos
          simp only [hL, hD, ↓reduceDIte, runIOSteps, applyIOStep, Finset.mem_erase, Finset.mem_insert,
            ne_eq, hc1_eq, cur, midCache, Finset.mem_filter, Finset.mem_univ, true_and, v, Prod.ext_iff, Fin.ext_iff]
          dsimp only [needLeft, needDown] at hL hD; constructor <;> intro hz <;> omega
        · have hx0_pos : 0 < x0 := Nat.mul_pos hL.2 hs_pos
          simp only [hL, hD, ↓reduceDIte, runIOSteps, applyIOStep, Finset.mem_erase, Finset.mem_insert,
            ne_eq, hc1_eq, cur, midCache, Finset.mem_filter, Finset.mem_univ, true_and, v, Prod.ext_iff, Fin.ext_iff]
          dsimp only [needLeft, needDown] at hL hD; constructor <;> intro hz <;> omega
        · simp only [hL, hD, ↓reduceDIte, runIOSteps, applyIOStep, Finset.mem_erase, Finset.mem_insert,
            ne_eq, hc1_eq, cur, midCache, Finset.mem_filter, Finset.mem_univ, true_and, v, Prod.ext_iff, Fin.ext_iff]
          dsimp only [needLeft, needDown] at hL hD; constructor <;> intro hz <;> omega
        · simp only [hL, hD, ↓reduceDIte, runIOSteps, Finset.mem_insert,
            hc1_eq, cur, midCache, Finset.mem_filter, Finset.mem_univ, true_and, v, Prod.ext_iff, Fin.ext_iff]
          dsimp only [needLeft, needDown] at hL hD; constructor <;> intro hz <;> omega
      have hslow_after_disc : (runIOSteps ⟨cur, sl⟩ (ssL ++ [stepV] ++ dL ++ dD)).slow = sl := by
        rw [runIOSteps_append, runIOSteps_append, hstV]; dsimp only [dL, dD]; split_ifs <;> rfl
      have hstDisc : runIOSteps ⟨cur, sl⟩ (ssL ++ [stepV] ++ dL ++ dD) = ⟨midCache dy (dx + 1), sl⟩ :=
        ioState_eq_mk hcache_after_disc hslow_after_disc
      have hv_in_mid : v ∈ midCache dy (dx + 1) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ v, Or.inl ⟨by dsimp [v]; omega, by dsimp [v]; omega, rfl⟩⟩
      refine ⟨ss, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [ss]
        rw [validIOSteps_append, validIOSteps_append, validIOSteps_append, validIOSteps_append]
        refine ⟨⟨⟨⟨hvalL, ?_⟩, ?_⟩, ?_⟩, ?_⟩
        · rw [hstL]; exact ⟨hvalV, trivial⟩
        · dsimp only [dL]; split_ifs; exact ⟨trivial, trivial⟩; trivial
        · dsimp only [dD]; split_ifs; exact ⟨trivial, trivial⟩; trivial
        · dsimp only [wV]; split_ifs with hW
          · rw [hstDisc]; exact ⟨hv_in_mid, trivial⟩
          · trivial
      · dsimp only [ss]; rw [runIOSteps_append, hstDisc]; dsimp only [wV]; split_ifs <;> rfl
      · dsimp only [ss]; rw [runIOSteps_append, hstDisc]
        dsimp only [wV]; split_ifs; exact Finset.subset_insert v sl; exact Finset.Subset.rfl
      · intro hW; change needWrite at hW; dsimp only [ss]; rw [runIOSteps_append, hstDisc]
        dsimp only [wV]; simp only [hW, ↓reduceIte]; exact Finset.mem_insert_self v sl
      · dsimp only [ss]; repeat rw [ioReads_append]
        rw [hrL, show ioReads [stepV] = if isOrig then 1 else 0 from by dsimp only [stepV]; split_ifs <;> rfl,
          show ioReads dL = 0 from by dsimp only [dL]; split_ifs <;> rfl,
          show ioReads dD = 0 from by dsimp only [dD]; split_ifs <;> rfl,
          show ioReads wV = 0 from by dsimp only [wV]; split_ifs <;> rfl]
        dsimp only [needLeft, isOrig]; omega
      · dsimp only [ss]; repeat rw [ioWrites_append]
        rw [hwL, show ioWrites [stepV] = 0 from by dsimp only [stepV]; split_ifs <;> rfl,
          show ioWrites dL = 0 from by dsimp only [dL]; split_ifs <;> rfl,
          show ioWrites dD = 0 from by dsimp only [dD]; split_ifs <;> rfl,
          show ioWrites wV = if needWrite then 1 else 0 from by dsimp only [wV]; split_ifs <;> rfl]
        dsimp only [needWrite]; omega
    -- Sweep one full row `dy < h` (`dx = 0 .. w`).
    have hrow : ∀ (dy : ℕ) (hdy : dy < h) (sl : Finset (Fin b × Fin b)), slow ⊆ sl →
        ∃ ssR : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨midCache dy 0, sl⟩ ssR ∧
          (runIOSteps ⟨midCache dy 0, sl⟩ ssR).cache = midCache (dy + 1) 0 ∧
          sl ⊆ (runIOSteps ⟨midCache dy 0, sl⟩ ssR).slow ∧
          (∀ dx (hdx : dx < w), (dx = w - 1 ∨ dy = h - 1) →
            (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩) ∈ (runIOSteps ⟨midCache dy 0, sl⟩ ssR).slow) ∧
          ioReads ssR ≤ (if 0 < tx then 1 else 0) + (if tx = 0 ∧ y0 + dy = 0 then 1 else 0) ∧
          ioWrites ssR ≤ (if dy = h - 1 then w else 1) := by
      intro dy hdy sl hsl
      have hrow_aux : ∀ k (hk : k ≤ w), ∃ ss : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨midCache dy 0, sl⟩ ss ∧
          (runIOSteps ⟨midCache dy 0, sl⟩ ss).cache = midCache dy k ∧
          sl ⊆ (runIOSteps ⟨midCache dy 0, sl⟩ ss).slow ∧
          (∀ dx (hdx : dx < k), (dx = w - 1 ∨ dy = h - 1) →
            (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩) ∈ (runIOSteps ⟨midCache dy 0, sl⟩ ss).slow) ∧
          ioReads ss ≤ (if 0 < k ∧ 0 < tx then 1 else 0) + (if 0 < k ∧ tx = 0 ∧ y0 + dy = 0 then 1 else 0) ∧
          ioWrites ss ≤ (if dy = h - 1 then k else if k = w then 1 else 0) := by
        intro k; induction k with
        | zero =>
            intro _; exact ⟨[], trivial, rfl, Finset.Subset.rfl, fun _ hlt => by omega,
              by simp [ioReads], by simp [ioWrites]⟩
        | succ k ihk =>
            intro hk
            obtain ⟨ss1, hval1, hc1, hsl1, hbd1, hr1, hw1⟩ := ihk (by omega)
            set sl1 := (runIOSteps ⟨midCache dy 0, sl⟩ ss1).slow
            obtain ⟨ss2, hval2, hc2, hsl2, hbd2, hr2, hw2⟩ := hcell dy k hdy (by omega) sl1 (hsl.trans hsl1)
            have hst1 : runIOSteps ⟨midCache dy 0, sl⟩ ss1 = ⟨midCache dy k, sl1⟩ := ioState_eq_mk hc1 rfl
            refine ⟨ss1 ++ ss2, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · rw [validIOSteps_append, hst1]; exact ⟨hval1, hval2⟩
            · rw [runIOSteps_append, hst1]; exact hc2
            · rw [runIOSteps_append, hst1]; exact hsl1.trans hsl2
            · intro dx hdx hbd
              rw [runIOSteps_append, hst1]
              by_cases hdk : dx = k
              · subst hdk; exact hbd2 hbd
              · exact hsl2 (hbd1 dx (by omega) hbd)
            · rw [ioReads_append]
              by_cases hk0 : k = 0
              · subst hk0; simp only [Nat.lt_irrefl, false_and, ↓reduceIte, add_zero, true_and] at hr1 hr2 ⊢
                have hx0_0 : x0 = 0 ↔ tx = 0 := by
                  dsimp only [x0]; rw [Nat.mul_eq_zero]; exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
                split_ifs at hr2 ⊢ <;> omega
              · simp only [hk0, false_and, ↓reduceIte, zero_add] at hr2
                have hx0k_ne : x0 + k ≠ 0 := by omega
                simp only [hx0k_ne, false_and, ↓reduceIte] at hr2
                split_ifs at hr1 ⊢ <;> omega
            · rw [ioWrites_append]
              split_ifs at hw1 hw2 ⊢ <;> omega
      obtain ⟨ssR, hvalR, hcR, hslR, hbdR, hrR, hwR⟩ := hrow_aux w le_rfl
      have hmid_next : midCache dy w = midCache (dy + 1) 0 := by
        ext v; simp only [midCache, Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
        constructor <;> intro hv <;> omega
      rw [hmid_next] at hcR
      refine ⟨ssR, hvalR, hcR, hslR, hbdR, ?_, ?_⟩
      · split_ifs at hrR ⊢ <;> omega
      · split_ifs at hwR ⊢ <;> omega
    -- Sweep all `h` rows `dy = 0 .. h - 1`.
    have hall_rows : ∀ r (hr : r ≤ h) (sl : Finset (Fin b × Fin b)), slow ⊆ sl →
        ∃ ssA : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨midCache 0 0, sl⟩ ssA ∧
          (runIOSteps ⟨midCache 0 0, sl⟩ ssA).cache = midCache r 0 ∧
          sl ⊆ (runIOSteps ⟨midCache 0 0, sl⟩ ssA).slow ∧
          (∀ dy (hdy : dy < r), ∀ dx (hdx : dx < w), (dx = w - 1 ∨ dy = h - 1) →
            (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩) ∈ (runIOSteps ⟨midCache 0 0, sl⟩ ssA).slow) ∧
          ioReads ssA ≤ (if 0 < tx then r else 0) + (if 0 < r ∧ tx = 0 ∧ ty = 0 then 1 else 0) ∧
          ioWrites ssA ≤ r + (if r = h then w else 0) := by
      intro r; induction r with
      | zero =>
          intro _ sl _
          exact ⟨[], trivial, rfl, Finset.Subset.rfl, fun _ hlt => by omega,
            by simp [ioReads], by simp [ioWrites]⟩
      | succ r ihr =>
          intro hr sl hsl
          obtain ⟨ss1, hval1, hc1, hsl1, hbd1, hr1, hw1⟩ := ihr (by omega) sl hsl
          set sl1 := (runIOSteps ⟨midCache 0 0, sl⟩ ss1).slow
          obtain ⟨ss2, hval2, hc2, hsl2, hbd2, hr2, hw2⟩ := hrow r (by omega) sl1 (hsl.trans hsl1)
          have hst1 : runIOSteps ⟨midCache 0 0, sl⟩ ss1 = ⟨midCache r 0, sl1⟩ := ioState_eq_mk hc1 rfl
          refine ⟨ss1 ++ ss2, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [validIOSteps_append, hst1]; exact ⟨hval1, hval2⟩
          · rw [runIOSteps_append, hst1]; exact hc2
          · rw [runIOSteps_append, hst1]; exact hsl1.trans hsl2
          · intro dy hdy dx hdx hbd
            rw [runIOSteps_append, hst1]
            by_cases hdyr : dy = r
            · subst hdyr; exact hbd2 dx hdx hbd
            · exact hsl2 (hbd1 dy (by omega) dx hdx hbd)
          · rw [ioReads_append]
            have hy0_0 : y0 = 0 ↔ ty = 0 := by
              dsimp only [y0]; rw [Nat.mul_eq_zero]; exact ⟨fun h => h.resolve_right (by omega), Or.inl⟩
            by_cases hr0 : r = 0
            · subst hr0; split_ifs at hr1 hr2 ⊢ <;> omega
            · have hyr_ne : y0 + r ≠ 0 := by omega
              simp only [hyr_ne, and_false, ↓reduceIte, add_zero] at hr2
              split_ifs at hr1 hr2 ⊢ <;> omega
          · rw [ioWrites_append]
            split_ifs at hw1 hw2 ⊢ <;> omega
    -- Phase 3: clear the final row `midCache h 0` to `∅`.
    have hclear : ∀ (sl : Finset (Fin b × Fin b)),
        ∃ ssC : List (IOStep (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨midCache h 0, sl⟩ ssC ∧
          runIOSteps ⟨midCache h 0, sl⟩ ssC = ⟨∅, sl⟩ ∧
          ioReads ssC = 0 ∧ ioWrites ssC = 0 := by
      intro sl
      let ssC : List (IOStep (Fin b × Fin b)) := (midCache h 0).toList.map IOStep.discard
      have haux : ∀ (l : List (Fin b × Fin b)) (c : Finset (Fin b × Fin b)),
          validIOSteps (diamondDAG b) M ⟨c, sl⟩ (l.map IOStep.discard) ∧
          runIOSteps ⟨c, sl⟩ (l.map IOStep.discard) = ⟨c \ l.toFinset, sl⟩ ∧
          ioReads (l.map IOStep.discard) = 0 ∧ ioWrites (l.map IOStep.discard) = 0 := by
        intro l; induction l with
        | nil => intro c; simp [validIOSteps, runIOSteps, ioReads, ioWrites]
        | cons x xs ih =>
            intro c
            obtain ⟨hv, hr, hre, hwr⟩ := ih (c.erase x)
            refine ⟨⟨trivial, hv⟩, ?_, ?_, ?_⟩
            · simp only [List.map_cons, runIOSteps, applyIOStep, hr, List.toFinset_cons]
              congr 1; ext z; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]; tauto
            · simp only [List.map_cons, ioReads, List.filter_cons, isReadStep, Bool.false_eq_true, ↓reduceIte]
              exact hre
            · simp only [List.map_cons, ioWrites, List.filter_cons, isWriteStep, Bool.false_eq_true, ↓reduceIte]
              exact hwr
      obtain ⟨hv, hr, hre, hwr⟩ := haux (midCache h 0).toList (midCache h 0)
      rw [Finset.toList_toFinset, Finset.sdiff_self] at hr
      exact ⟨ssC, hv, hr, hre, hwr⟩
    -- Assemble Phase 1 ++ Rows ++ Phase 3!
    obtain ⟨ss1, hval1, hrun1, hr1, hw1⟩ := hphase1
    obtain ⟨ssA, hvalA, hcA, hslA, hbdA, hrA, hwA⟩ := hall_rows h le_rfl slow Finset.Subset.rfl
    set slFinal := (runIOSteps ⟨midCache 0 0, slow⟩ ssA).slow
    obtain ⟨ssC, hvalC, hrunC, hrC, hwC⟩ := hclear slFinal
    have hstA : runIOSteps ⟨midCache 0 0, slow⟩ ssA = ⟨midCache h 0, slFinal⟩ := ioState_eq_mk hcA rfl
    refine ⟨ss1 ++ ssA ++ ssC, ?_, ?_, ?_, ?_, ?_⟩
    · rw [validIOSteps_append, validIOSteps_append, runIOSteps_append, hrun1, hstA]; exact ⟨⟨hval1, hvalA⟩, hvalC⟩
    · rw [runIOSteps_append, runIOSteps_append, hrun1, hstA, hrunC]
    · rw [runIOSteps_append, runIOSteps_append, hrun1, hstA, hrunC]; exact hslA
    · rw [runIOSteps_append, runIOSteps_append, hrun1, hstA, hrunC]
      refine ⟨hslA hinv.1, fun v hv hbd => ?_⟩
      rcases hv with hlt | ⟨heq, hlt⟩
      · exact hslA (hinv.2 v (Or.inl hlt) hbd)
      · by_cases hty : v.2.val / s < ty
        · exact hslA (hinv.2 v (Or.inr ⟨heq, hty⟩) hbd)
        · have hqy : v.2.val / s = ty := by omega
          have hdivX : v.1.val = x0 + v.1.val % s := by
            have hd := Nat.div_add_mod v.1.val s; rw [heq, Nat.mul_comm] at hd; exact hd.symm
          have hdivY : v.2.val = y0 + v.2.val % s := by
            have hd := Nat.div_add_mod v.2.val s; rw [hqy, Nat.mul_comm] at hd; exact hd.symm
          have hmx_lt := Nat.mod_lt v.1.val hs_pos; have hmy_lt := Nat.mod_lt v.2.val hs_pos
          have hv1 := v.1.isLt; have hv2 := v.2.isLt
          let dx := v.1.val - x0; let dy := v.2.val - y0
          have hdx_lt : dx < w := by dsimp [dx, w]; omega
          have hdy_lt : dy < h := by dsimp [dy, h]; omega
          have hv_eq : v = (⟨x0 + dx, by omega⟩, ⟨y0 + dy, by omega⟩) :=
            Prod.ext (Fin.ext (by dsimp [dx]; omega)) (Fin.ext (by dsimp [dy]; omega))
          have hbd_dxdy : dx = w - 1 ∨ dy = h - 1 := by
            rcases hbd with hmx | hmy | hout
            · left; dsimp [dx, w]; omega
            · right; dsimp [dy, h]; omega
            · left; have hx_out : v.1.val = b - 1 := congrArg (fun p : Fin b × Fin b => p.1.val) hout
              dsimp [dx, w]; omega
          rw [hv_eq]; exact hbdA dy hdy_lt dx hdx_lt hbd_dxdy
    · unfold ioTotal; repeat rw [ioWrites_append]; repeat rw [ioReads_append]
      rw [hw1, hrC, hwC]
      split_ifs at hr1 hrA hwA <;> omega

/-- **Theorem 24 (Constructive Tile Algorithm `A*` Upper Bound on `diamondDAG b`):**
For every `3 ≤ M` and `2 ≤ b`, there exists an explicit valid I/O computation `comp` of
`diamondDAG b` with cache size `M` achieving
`comp.total ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2` (matching Theorem 23 up to a constant factor). -/
theorem bd22_thm24_diamond_tile_upper_bound {b M : ℕ} (hM : 3 ≤ M) (hb : 2 ≤ b) :
    ∃ comp : IOComp (diamondDAG b) M,
      comp.total ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2 := by
  let s := M - 2
  have hs_pos : 1 ≤ s := by omega
  let K := (b + s - 1) / s
  have hKs : b ≤ K * s := by
    have hdiv := Nat.div_add_mod (b + s - 1) s
    have hmod := Nat.mod_lt (b + s - 1) hs_pos
    rw [Nat.mul_comm] at hdiv; dsimp only [K]; omega
  have hKeq : K = (b + M - 3) / (M - 2) := by dsimp [K, s]; congr 1; omega
  -- Evaluate one full column `tx` (`ty = 0 .. K - 1`).
  have hcol : ∀ (tx : ℕ) (slow : Finset (Fin b × Fin b)),
      tileSlowInv b s tx 0 (by omega) slow →
      ∃ ss : List (IOStep (Fin b × Fin b)),
        validIOSteps (diamondDAG b) M ⟨∅, slow⟩ ss ∧
        (runIOSteps ⟨∅, slow⟩ ss).cache = ∅ ∧
        tileSlowInv b s (tx + 1) 0 (by omega) (runIOSteps ⟨∅, slow⟩ ss).slow ∧
        ioTotal ss ≤ 4 * M * K := by
    intro tx slow hinv0
    have hcol_aux : ∀ m ≤ K, ∃ ss : List (IOStep (Fin b × Fin b)),
        validIOSteps (diamondDAG b) M ⟨∅, slow⟩ ss ∧
        (runIOSteps ⟨∅, slow⟩ ss).cache = ∅ ∧
        tileSlowInv b s tx m (by omega) (runIOSteps ⟨∅, slow⟩ ss).slow ∧
        ioTotal ss ≤ 4 * M * m := by
      intro m; induction m with
      | zero => intro _; exact ⟨[], trivial, rfl, hinv0, by simp [ioTotal, ioWrites, ioReads]⟩
      | succ m ihm =>
          intro hm
          obtain ⟨ss1, hval1, hc1, hinv1, htot1⟩ := ihm (by omega)
          set sl1 := (runIOSteps ⟨∅, slow⟩ ss1).slow
          obtain ⟨ss2, hval2, hc2, _, hinv2, htot2⟩ := diamond_eval_one_tile hM hb tx m sl1 hinv1
          have hst1 : runIOSteps ⟨∅, slow⟩ ss1 = ⟨∅, sl1⟩ := ioState_eq_mk hc1 rfl
          refine ⟨ss1 ++ ss2, ?_, ?_, ?_, ?_⟩
          · rw [validIOSteps_append, hst1]; exact ⟨hval1, hval2⟩
          · rw [runIOSteps_append, hst1]; exact hc2
          · rw [runIOSteps_append, hst1]; exact hinv2
          · rw [ioTotal_append, Nat.mul_succ]; omega
    obtain ⟨ss, hval, hc, hinvK, htot⟩ := hcol_aux K le_rfl
    refine ⟨ss, hval, hc, ⟨hinvK.1, fun v hv hbd => ?_⟩, htot⟩
    rcases hv with hlt | ⟨_, hlt0⟩
    · by_cases hlt' : v.1.val / s < tx
      · exact hinvK.2 v (Or.inl hlt') hbd
      · have hq : v.1.val / s = tx := by omega
        have hqy : v.2.val / s < K := by
          have hv2 := v.2.isLt
          exact Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
        exact hinvK.2 v (Or.inr ⟨hq, hqy⟩) hbd
    · exact absurd hlt0 (Nat.not_lt_zero _)
  -- Sweep all `K` columns `tx = 0 .. K - 1`.
  have hgrid : ∀ c ≤ K, ∃ ss : List (IOStep (Fin b × Fin b)),
      validIOSteps (diamondDAG b) M (initIOState (diamondDAG b)) ss ∧
      (runIOSteps (initIOState (diamondDAG b)) ss).cache = ∅ ∧
      tileSlowInv b s c 0 (by omega) (runIOSteps (initIOState (diamondDAG b)) ss).slow ∧
      ioTotal ss ≤ 4 * M * K * c := by
    intro c; induction c with
    | zero =>
        intro _
        refine ⟨[], trivial, rfl, ⟨?_, fun _ hv _ => by
          rcases hv with h | ⟨_, h⟩ <;> exact absurd h (Nat.not_lt_zero _)⟩, by simp [ioTotal, ioWrites, ioReads]⟩
        show (⟨0, by omega⟩, ⟨0, by omega⟩) ∈ (diamondDAG b).inputs
        rw [diamondDAG_inputs (by omega)]; exact Finset.mem_singleton_self _
    | succ c ihc =>
        intro hc
        obtain ⟨ss1, hval1, hc1, hinv1, htot1⟩ := ihc (by omega)
        set sl1 := (runIOSteps (initIOState (diamondDAG b)) ss1).slow
        obtain ⟨ss2, hval2, hc2, hinv2, htot2⟩ := hcol c sl1 hinv1
        have hst1 : runIOSteps (initIOState (diamondDAG b)) ss1 = ⟨∅, sl1⟩ := ioState_eq_mk hc1 rfl
        refine ⟨ss1 ++ ss2, ?_, ?_, ?_, ?_⟩
        · rw [validIOSteps_append, hst1]; exact ⟨hval1, hval2⟩
        · rw [runIOSteps_append, hst1]; exact hc2
        · rw [runIOSteps_append, hst1]; exact hinv2
        · rw [ioTotal_append, Nat.mul_succ]; omega
  obtain ⟨ss, hval, _, hinvK, htot⟩ := hgrid K le_rfl
  have hout : (diamondDAG b).outputs ⊆ (ioStateAt (diamondDAG b) ss ss.length).slow := by
    rw [ioStateAt, List.take_length, diamondDAG_outputs (by omega), Finset.singleton_subset_iff]
    apply hinvK.2 (⟨b - 1, by omega⟩, ⟨b - 1, by omega⟩)
    · left; exact Nat.div_lt_of_lt_mul (by dsimp only; rw [Nat.mul_comm]; omega)
    · right; right; rfl
  refine ⟨⟨ss, hval, hout⟩, ?_⟩
  change ioTotal ss ≤ 4 * M * ((b + M - 3) / (M - 2)) ^ 2
  rw [← hKeq, pow_two, ← mul_assoc]
  exact htot

/-! ## Section 4: Concrete Counterexample Controls for Excluded I/O Edge Cases -/

/-- Edgelist-free isolated-vertex DAG on `Fin n` (`inputs = outputs = Finset.univ`). -/
def isolatedDAG (n : ℕ) : VisitDAG (Fin n) where
  edge _ _ := false
  rank v := v.val
  acyclic _ _ h := by cases h

/-- **Counterexample Control (Lemma 14 requires `Disjoint G.inputs G.outputs`):**
On `isolatedDAG (M + 1)` (`I = O = Finset.univ`, `I ∩ O ≠ ∅`), the empty schedule `[]` is a valid
`IOComp (isolatedDAG (M + 1)) M` with `comp.writes = 0`, whereas the single-segment partition of
the canonical visit has `writeLB = 1 > 0`, refuting Lemma 14 when `Disjoint G.inputs G.outputs` is
dropped. -/
theorem bd22_ctrl_E6_isolated_zero_writes (M : ℕ) :
    ∃ (comp : IOComp (isolatedDAG (M + 1)) M) (ψ : List (Fin (M + 1)))
      (P : SegPartition ψ.length),
      ¬ Disjoint (isolatedDAG (M + 1)).inputs (isolatedDAG (M + 1)).outputs ∧
      IsVisit (isolatedDAG (M + 1)).rev (ruleTop _) ψ ∧
      comp.writes = 0 ∧
      1 ≤ writeLB (isolatedDAG (M + 1)) (ruleTop _) ψ P M := by
  have hin : (isolatedDAG (M + 1)).inputs = Finset.univ := by
    ext v; simp [VisitDAG.mem_inputs, VisitDAG.pre, isolatedDAG]
  have hout : (isolatedDAG (M + 1)).outputs = Finset.univ := by
    ext v; simp [VisitDAG.mem_outputs, VisitDAG.suc, isolatedDAG]
  let comp : IOComp (isolatedDAG (M + 1)) M := ⟨[], trivial, by simp [ioStateAt, initIOState, runIOSteps, hin, hout]⟩
  obtain ⟨ψ, hψ⟩ := exists_top_visit (isolatedDAG (M + 1)).rev
  have hlen : ψ.length = M + 1 := by rw [hψ.2, Fintype.card_fin]
  let P : SegPartition ψ.length := ⟨1, fun i => if i.val = 0 then 0 else ψ.length, by simp, by simp, by
    intro a b hab; dsimp only
    have ha : a.val = 0 := by omega
    have hb : b.val = 1 := by omega
    rw [ha, hb, hlen]; simp⟩
  refine ⟨comp, ψ, P, ?_, hψ, rfl, ?_⟩
  · rw [hin, hout, Finset.disjoint_self_iff_empty]
    intro hemp; exact Finset.notMem_empty (⟨0, Nat.succ_pos M⟩ : Fin (M + 1)) (hemp ▸ Finset.mem_univ _)
  · unfold writeLB
    rw [Fin.sum_univ_one]
    have hseg : segFinset ψ (P.cut (0 : Fin 1).castSucc) (P.cut (0 : Fin 1).succ) = Finset.univ := by
      have h0 : P.cut (0 : Fin 1).castSucc = 0 := rfl
      have h1 : P.cut (0 : Fin 1).succ = ψ.length := rfl
      rw [h0, h1]; unfold segFinset
      simp only [List.drop_zero, Nat.sub_zero, List.take_length, isVisit_toFinset_eq_univ hψ]
    have hent : enteringBoundary (isolatedDAG (M + 1)) (ruleTop _) ψ
        (P.cut (0 : Fin 1).castSucc) (P.cut (0 : Fin 1).succ) = Finset.univ := by
      unfold enteringBoundary; rw [hout, hseg]; ext v; simp
    rw [hent, Finset.card_univ, Fintype.card_fin]; omega

/-- Minimal 2-vertex directed-edge DAG (`0 → 1`) with disjoint inputs `{0}` and outputs `{1}`. -/
def edge2DAG : VisitDAG (Fin 2) where
  edge u v := decide (u.val = 0 ∧ v.val = 1)
  rank v := v.val
  acyclic u v h := by have hp := of_decide_eq_true h; omega

/-- **Counterexample Control (Theorem 17 requires `1 ≤ M`):**
On `edge2DAG` (which satisfies `Disjoint inputs outputs`), every nonempty subset `U` has
`1 ≤ sms edge2DAG U`, so NO `0`-partition (`S = 2 * 0 = 0`) exists at all, proving the `1 ≤ M`
guard is mandatory in Theorem 17. -/
theorem bd22_ctrl_Thm17_M0_no_partition :
    Disjoint edge2DAG.inputs edge2DAG.outputs ∧
      (∀ U : Finset (Fin 2), U.Nonempty → 1 ≤ sms edge2DAG U) ∧
      (∀ parts : List (Finset (Fin 2)), ¬ IsHKPartition edge2DAG 0 parts) := by
  have hdisj : Disjoint edge2DAG.inputs edge2DAG.outputs := by
    rw [Finset.disjoint_left]; intro v hvin hvout
    by_cases hv0 : v.val = 0
    · exact Finset.notMem_empty (⟨1, by decide⟩ : Fin 2)
        (((edge2DAG.mem_outputs v).mp hvout) ▸ ((edge2DAG.mem_suc v _).mpr
          (by simp only [edge2DAG, decide_eq_true_eq, hv0]; exact ⟨trivial, trivial⟩)))
    · exact Finset.notMem_empty (⟨0, by decide⟩ : Fin 2)
        (((edge2DAG.mem_inputs v).mp hvin) ▸ ((edge2DAG.mem_pre _ v).mpr (by simp [edge2DAG]; omega)))
  have hsms : ∀ U : Finset (Fin 2), U.Nonempty → 1 ≤ sms edge2DAG U := by
    intro U hUne
    obtain ⟨v, hvU, hvmax⟩ := edge2DAG.exists_max_rank_mem hUne
    unfold sms minSet
    refine Finset.card_pos.mpr ⟨v, ?_⟩
    simp only [Finset.mem_filter]; refine ⟨hvU, fun w hwU => ?_⟩
    cases hvw : edge2DAG.edge v w with
    | false => rfl
    | true =>
        have hlt := edge2DAG.acyclic v w hvw
        have hle := hvmax w hwU; omega
  refine ⟨hdisj, hsms, fun parts hparts => ?_⟩
  have hmem : (⟨0, by decide⟩ : Fin 2) ∈ parts.foldr (· ∪ ·) ∅ := hparts.2.1.symm ▸ Finset.mem_univ _
  have hfold : ∀ (l : List (Finset (Fin 2))), (⟨0, by decide⟩ : Fin 2) ∈ l.foldr (· ∪ ·) ∅ →
      ∃ U ∈ l, (⟨0, by decide⟩ : Fin 2) ∈ U := by
    intro l; induction l with
    | nil => simp
    | cons A As ih =>
        intro h; simp only [List.foldr_cons, Finset.mem_union] at h
        rcases h with hA | hAs
        · exact ⟨A, List.mem_cons_self .., hA⟩
        · obtain ⟨U, hU, h0U⟩ := ih hAs; exact ⟨U, List.mem_cons_of_mem A hU, h0U⟩
  obtain ⟨U, hU, h0U⟩ := hfold parts hmem
  have hle := hparts.2.2.2.1 U hU
  have hge := hsms U ⟨⟨0, by decide⟩, h0U⟩
  omega

end PNP.BD22VisitPartitionIOTheorem

