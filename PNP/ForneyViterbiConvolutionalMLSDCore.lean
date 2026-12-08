/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Viterbi '67 & Forney '73 Convolutional MLSD and Trellis Dynamic Programming

This module formalizes the trellis maximum-likelihood sequence detection (MLSD) framework of
Viterbi (1967, *IEEE Trans. Inf. Theory* `doi:10.1109/TIT.1967.1054010`) and Forney (1973,
*Proc. IEEE* `doi:10.1109/PROC.1973.9030`):

1. **General Finite-State Trellis & Bellman Survivor Optimality (`Trellis`, `viterbiCost`,
   `viterbiTrace`):**
   - Exact additive path-metric decomposition for arbitrary time-varying branch metrics over a
     finite state space `S` and input alphabet `U`.
   - Forney's lossless survivor-pruning optimality principle (`forney73_survivor_optimality`) and
     Bellman dynamic programming exactness (`viterbi_dp_exact_min`), proving that both terminated
     and free-endpoint Viterbi decoders attain the exact global minimum over all `|U|^T` paths.
2. **Binary Rate-`1/n` Shift-Register Convolutional Codes (`ConvEncoder`, `conv75`):**
   - Linearity over `Bool` (`xor`), Hamming-weight error-event reduction
     (`hammingDist_encode_eq_weight_xor`), and bounded-distance unique MLSD recovery strictly
     below half the free distance (`conv_free_distance_corrects_errors`).
   - Exact mechanization of the NASA/JPL rate-`1/2`, constraint-length `K = 3` (`ν = 2`)
     `(7, 5)_8` convolutional code (`conv75`), proving exact free distance `d_free = 5`
     (`conv75_dfree_eq_five`), guaranteed `2`-error correction over arbitrary terminated lengths
     (`conv75_corrects_two_errors`), and the exact state-elimination transfer function
     `T(D, N) = D^5 N / (1 - 2 D N)` with closed-form Viterbi '67 BSC Bhattacharyya union bounds
     (`viterbi67_bsc_union_bound`).
3. **Strict Deductions of Upstream HMM / Posterior-Viterbi / Convolutional Frameworks:**
   - Exact deduction of negative-log-likelihood Hidden Markov Model Viterbi MAP sequence decoding
     (strictly subsuming `atlas-lean` `HiddenMarkov.lean` and `PosteriorViterbi.lean`).
   - Strict extension past static `formal-papers` `ConvolutionalCode/*` definitions via global
     Bellman MLSD optimality, exact `d_free = 5`, and transfer-function error-exponent bounds.
-/

set_option autoImplicit false

namespace PNP.ForneyViterbiConvolutionalMLSDCore

open scoped BigOperators

/-! ## Section 1: Finite-State Trellis, Additive Path Metrics, and Bellman DP -/

section GeneralTrellis

/-- A deterministic finite-state trellis transition structure with state space `S` and input
alphabet `U`. Each state-input pair `(s, u)` transitions deterministically to `nextState s u`. -/
structure Trellis (S U : Type*) where
  -- Deterministic state transition function `δ(s, u)`.
  nextState : S → U → S

/-- State reached from initial state `s₀` after applying a list of inputs `us`. -/
def Trellis.runList {S U : Type*} (tr : Trellis S U) (s₀ : S) : List U → S
  | [] => s₀
  | u :: us => tr.runList (tr.nextState s₀ u) us

/-- Running a concatenated input list composes state transitions sequentially. -/
theorem Trellis.runList_append {S U : Type*} (tr : Trellis S U) (s₀ : S) (xs ys : List U) :
    tr.runList s₀ (xs ++ ys) = tr.runList (tr.runList s₀ xs) ys := by
  induction xs generalizing s₀ with
  | nil => rfl
  | cons u us ih => simpa [Trellis.runList] using ih (tr.nextState s₀ u)

/-- State visited at step `t` (`0 ≤ t ≤ T`) along a length-`T` input vector `u : Fin T → U`. -/
def Trellis.stateAt {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (u : Fin T → U) : ∀ (t : ℕ), t ≤ T → S
  | 0, _ => s₀
  | t + 1, ht => tr.nextState (tr.stateAt s₀ u t (Nat.le_of_succ_le ht)) (u ⟨t, ht⟩)

/-- Final state reached at step `T` along a length-`T` input vector `u : Fin T → U`. -/
def Trellis.finalState {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (u : Fin T → U) : S :=
  tr.stateAt s₀ u T le_rfl

/-- State visited at step `t < T` depends only on the first `t` input symbols. -/
theorem Trellis.stateAt_congr_prefix {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    {u v : Fin T → U} {t : ℕ} (ht : t ≤ T)
    (hpre : ∀ j : Fin T, j.1 < t → u j = v j) :
    tr.stateAt s₀ u t ht = tr.stateAt s₀ v t ht := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [Trellis.stateAt]
    rw [ih (Nat.le_of_succ_le ht) (fun j hj => hpre j (Nat.lt_succ_of_lt hj)),
      hpre ⟨k, ht⟩ (Nat.lt_succ_self k)]

/-- State at step `t` of a `Fin.snoc` extended sequence equals the state along the prefix for
`t ≤ T`. -/
theorem Trellis.stateAt_snoc_le {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (u : Fin T → U) (a : U) {t : ℕ} (ht : t ≤ T) :
    tr.stateAt s₀ (Fin.snoc u a) t (Nat.le_succ_of_le ht) = tr.stateAt s₀ u t ht := by
  induction t with
  | zero => rfl
  | succ k ih =>
    simp only [Trellis.stateAt]
    rw [ih (Nat.le_of_succ_le ht)]
    have hlt : k < T := ht
    have hsnoc : (Fin.snoc u a : Fin (T + 1) → U) ⟨k, Nat.lt_succ_of_lt hlt⟩ = u ⟨k, hlt⟩ := by
      simp [Fin.snoc, hlt]
    rw [hsnoc]

/-- Final state of `Fin.snoc u a` is one transition step from `finalState s₀ u`. -/
theorem Trellis.finalState_snoc {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (u : Fin T → U) (a : U) :
    tr.finalState s₀ (Fin.snoc u a) = tr.nextState (tr.finalState s₀ u) a := by
  unfold Trellis.finalState
  simp only [Trellis.stateAt]
  rw [tr.stateAt_snoc_le s₀ u a le_rfl]
  have hlast : (⟨T, Nat.lt_succ_self T⟩ : Fin (T + 1)) = Fin.last T := rfl
  rw [hlast, Fin.snoc_last]

/-- Additive path metric along a length-`T` trellis trajectory starting from `s₀` under
time-indexed branch metric `cost : Fin T → S → U → ℝ`. -/
def Trellis.pathCost {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (cost : Fin T → S → U → ℝ) (u : Fin T → U) : ℝ :=
  ∑ t : Fin T, cost t (tr.stateAt s₀ u t.1 (Nat.le_of_lt t.2)) (u t)

/-- Path cost of an empty trajectory is zero. -/
theorem Trellis.pathCost_zero {S U : Type*} (tr : Trellis S U) (s₀ : S)
    (cost : Fin 0 → S → U → ℝ) (u : Fin 0 → U) :
    tr.pathCost s₀ cost u = 0 := by
  simp [Trellis.pathCost]

/-- One-step additive decomposition of `pathCost` under `Fin.snoc`. -/
theorem Trellis.pathCost_snoc {S U : Type*} (tr : Trellis S U) (s₀ : S) {T : ℕ}
    (cost : Fin (T + 1) → S → U → ℝ) (u : Fin T → U) (a : U) :
    tr.pathCost s₀ cost (Fin.snoc u a) =
      tr.pathCost s₀ (fun t => cost t.castSucc) u +
        cost (Fin.last T) (tr.finalState s₀ u) a := by
  unfold Trellis.pathCost
  rw [Fin.sum_univ_castSucc]
  congr 1
  · refine Finset.sum_congr rfl fun t _ => ?_
    have hst : tr.stateAt s₀ (Fin.snoc u a) t.castSucc.1 (Nat.le_of_lt t.castSucc.2) =
        tr.stateAt s₀ u t.1 (Nat.le_of_lt t.2) :=
      tr.stateAt_snoc_le s₀ u a (Nat.le_of_lt t.2)
    rw [hst, Fin.snoc_castSucc]
  · have hst : tr.stateAt s₀ (Fin.snoc u a) (Fin.last T).1 (Nat.le_of_lt (Fin.last T).2) =
        tr.finalState s₀ u := by
      simpa [Trellis.finalState] using tr.stateAt_snoc_le s₀ u a le_rfl
    rw [hst, Fin.snoc_last]

/-- List-based additive path cost for time-indexed branch costs `List (S → U → ℝ)`. -/
def Trellis.pathCostList {S U : Type*} (tr : Trellis S U) (s₀ : S) :
    List (S → U → ℝ) → List U → ℝ
  | [], _ => 0
  | _, [] => 0
  | c :: cs, u :: us => c s₀ u + tr.pathCostList (tr.nextState s₀ u) cs us

/-- Additive concatenation law for list-based trellis path metrics. -/
theorem Trellis.pathCostList_append {S U : Type*} (tr : Trellis S U) (s₀ : S)
    (cs₁ cs₂ : List (S → U → ℝ)) (us₁ us₂ : List U) (hlen : cs₁.length = us₁.length) :
    tr.pathCostList s₀ (cs₁ ++ cs₂) (us₁ ++ us₂) =
      tr.pathCostList s₀ cs₁ us₁ + tr.pathCostList (tr.runList s₀ us₁) cs₂ us₂ := by
  induction cs₁ generalizing s₀ us₁ with
  | nil =>
    cases us₁ with
    | nil => simp [Trellis.pathCostList, Trellis.runList]
    | cons _ _ => simp at hlen
  | cons c cs ih =>
    cases us₁ with
    | nil => simp at hlen
    | cons u us =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [List.cons_append, Trellis.pathCostList, Trellis.runList]
      rw [ih (tr.nextState s₀ u) us hlen]
      ring

/-- **Forney '73 Survivor-Pruning Optimality Principle (`forney73_survivor_optimality`):**
If two prefix paths `p₁` and `p₂` of equal length start at `s₀`, merge at the same trellis state
`s`, and satisfy `cost(p₁) ≤ cost(p₂)`, then appending ANY common suffix `q` preserves the
inequality `cost(p₁ ++ q) ≤ cost(p₂ ++ q)` (and strict inequality when `cost(p₁) < cost(p₂)`).
Therefore discarding the dominated prefix `p₂` at state `s` never loses a globally optimal path. -/
theorem forney73_survivor_optimality {S U : Type*} (tr : Trellis S U) (s₀ : S)
    (cs₁ cs₂ : List (S → U → ℝ)) (p₁ p₂ q : List U)
    (h1 : cs₁.length = p₁.length) (h2 : cs₁.length = p₂.length)
    (hmerge : tr.runList s₀ p₁ = tr.runList s₀ p₂) :
    (tr.pathCostList s₀ cs₁ p₁ ≤ tr.pathCostList s₀ cs₁ p₂ →
      tr.pathCostList s₀ (cs₁ ++ cs₂) (p₁ ++ q) ≤
        tr.pathCostList s₀ (cs₁ ++ cs₂) (p₂ ++ q)) ∧
    (tr.pathCostList s₀ cs₁ p₁ < tr.pathCostList s₀ cs₁ p₂ →
      tr.pathCostList s₀ (cs₁ ++ cs₂) (p₁ ++ q) <
        tr.pathCostList s₀ (cs₁ ++ cs₂) (p₂ ++ q)) := by
  rw [tr.pathCostList_append s₀ cs₁ cs₂ p₁ q h1,
    tr.pathCostList_append s₀ cs₁ cs₂ p₂ q h2, hmerge]
  exact ⟨fun hle => by linarith, fun hlt => by linarith⟩

/-- State reachability predicate at depth `T` from initial state `s₀`. -/
def Trellis.IsReachable {S U : Type*} (tr : Trellis S U) (s₀ : S) (T : ℕ) (s : S) : Prop :=
  ∃ u : Fin T → U, tr.finalState s₀ u = s

/-- Helper combining a finite list of candidate `(cost, path)` options by taking the minimum cost. -/
noncomputable def minOptPath {α : Type*} : List (ℝ × α) → Option (ℝ × α)
  | [] => none
  | x :: xs =>
    match minOptPath xs with
    | none => some x
    | some y => if x.1 ≤ y.1 then some x else some y

/-- `minOptPath` returns `none` iff the candidate list is empty. -/
theorem minOptPath_eq_none_iff {α : Type*} (xs : List (ℝ × α)) :
    minOptPath xs = none ↔ xs = [] := by
  induction xs with
  | nil => simp [minOptPath]
  | cons x xs _ =>
    simp only [minOptPath, reduceCtorEq, iff_false]
    cases h : minOptPath xs with
    | none => simp
    | some y =>
      dsimp only
      split_ifs <;> simp

/-- If `minOptPath xs = some m`, then `m ∈ xs` and `m.1 ≤ y.1` for every `y ∈ xs`. -/
theorem minOptPath_spec {α : Type*} {xs : List (ℝ × α)} {m : ℝ × α}
    (hm : minOptPath xs = some m) :
    m ∈ xs ∧ ∀ y ∈ xs, m.1 ≤ y.1 := by
  induction xs generalizing m with
  | nil => simp [minOptPath] at hm
  | cons x xs ih =>
    simp only [minOptPath] at hm
    cases h : minOptPath xs with
    | none =>
      rw [h] at hm
      simp only [Option.some.injEq] at hm
      subst hm
      have hnil : xs = [] := (minOptPath_eq_none_iff xs).mp h
      subst hnil
      exact ⟨List.mem_cons_self, fun y hy => by simp only [List.mem_singleton] at hy; rw [hy]⟩
    | some y =>
      rw [h] at hm
      dsimp only at hm
      obtain ⟨hymem, hymin⟩ := ih h
      by_cases hxy : x.1 ≤ y.1
      · simp only [hxy, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        refine ⟨List.mem_cons_self, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact le_rfl
        · exact hxy.trans (hymin z hzs)
      · simp only [hxy, ↓reduceIte, Option.some.injEq] at hm
        subst hm
        refine ⟨List.mem_cons_of_mem x hymem, fun z hz => ?_⟩
        rcases List.mem_cons.mp hz with rfl | hzs
        · exact le_of_not_ge hxy
        · exact hymin z hzs

/-- **Explicit Viterbi Dynamic Programming Table (`viterbiDP`):**
For a finite-state trellis with explicit state/input enumerations `states : List S` and
`inputs : List U`, computes for every state `s : S` at depth `T` an optional survivor pair
`(minCost, survivorInput : Fin T → U)` via the exact Bellman recursion in `O(T · |S| · |U|)`
transitions. -/
noncomputable def Trellis.viterbiDP {S U : Type*} [DecidableEq S] (tr : Trellis S U) (s₀ : S)
    (states : List S) (inputs : List U) :
    ∀ {T : ℕ}, (Fin T → S → U → ℝ) → S → Option (ℝ × (Fin T → U))
  | 0, _, s =>
    if s = s₀ then some (0, Fin.elim0) else none
  | T + 1, cost, s =>
    let prev := tr.viterbiDP s₀ states inputs (fun t => cost t.castSucc)
    let candidates : List (ℝ × (Fin (T + 1) → U)) :=
      states.flatMap fun sPrev =>
        match prev sPrev with
        | none => []
        | some (cPrev, uPrev) =>
          inputs.filterMap fun a =>
            if tr.nextState sPrev a = s then
              some (cPrev + cost (Fin.last T) sPrev a, Fin.snoc uPrev a)
            else none
    minOptPath candidates

/-- **Viterbi '67 & Forney '73 Bellman Dynamic Programming Optimality Theorem
(`viterbi_dp_exact_opt`):**
Whenever `states` enumerates `S` and `inputs` enumerates `U`, for every depth `T` and target
state `s : S`:
1. `tr.viterbiDP s₀ states inputs cost s` returns `some (c*, u*)` iff `s` is reachable at depth
   `T` from `s₀`.
2. Whenever `some (c*, u*)` is returned, `u*` ends at `s`, has exact cost `pathCost = c*`, and
   achieves `c* ≤ pathCost u` for EVERY path `u : Fin T → U` ending at `s`. -/
theorem viterbi_dp_exact_opt {S U : Type*} [DecidableEq S] (tr : Trellis S U) (s₀ : S)
    (states : List S) (inputs : List U)
    (hS : ∀ s : S, s ∈ states) (hU : ∀ a : U, a ∈ inputs) :
    ∀ {T : ℕ} (cost : Fin T → S → U → ℝ) (s : S),
      (tr.viterbiDP s₀ states inputs cost s = none ↔ ¬ tr.IsReachable s₀ T s) ∧
      (∀ c u, tr.viterbiDP s₀ states inputs cost s = some (c, u) →
        tr.finalState s₀ u = s ∧
        tr.pathCost s₀ cost u = c ∧
        ∀ v : Fin T → U, tr.finalState s₀ v = s → c ≤ tr.pathCost s₀ cost v) := by
  intro T
  induction T with
  | zero =>
    intro cost s
    simp only [Trellis.viterbiDP]
    constructor
    · constructor
      · intro hnone hreach
        rcases hreach with ⟨u, hu⟩
        have hs : s = s₀ := by simpa [Trellis.finalState, Trellis.stateAt] using hu.symm
        simp [hs] at hnone
      · intro hnreach
        have hne : s ≠ s₀ := fun h => hnreach ⟨Fin.elim0, by simp [Trellis.finalState, Trellis.stateAt, h]⟩
        simp [hne]
    · intro c u hsome
      by_cases hs : s = s₀
      · simp only [hs, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hsome
        rcases hsome with ⟨rfl, rfl⟩
        refine ⟨by simp [Trellis.finalState, Trellis.stateAt, hs],
          by simp [Trellis.pathCost], fun v _ => by simp [Trellis.pathCost]⟩
      · simp only [hs, ↓reduceIte, reduceCtorEq] at hsome
  | succ T ih =>
    intro cost s
    let costPre : Fin T → S → U → ℝ := fun t => cost t.castSucc
    let prev := tr.viterbiDP s₀ states inputs costPre
    let cands : List (ℝ × (Fin (T + 1) → U)) :=
      states.flatMap fun sPrev =>
        match prev sPrev with
        | none => []
        | some (cPrev, uPrev) =>
          inputs.filterMap fun a =>
            if tr.nextState sPrev a = s then
              some (cPrev + cost (Fin.last T) sPrev a, Fin.snoc uPrev a)
            else none
    have hcands_mem : ∀ x ∈ cands,
        ∃ (sPrev : S) (cPrev : ℝ) (uPrev : Fin T → U) (a : U),
          prev sPrev = some (cPrev, uPrev) ∧
          tr.nextState sPrev a = s ∧
          x = (cPrev + cost (Fin.last T) sPrev a, Fin.snoc uPrev a) := by
      intro x hx
      rw [List.mem_flatMap] at hx
      rcases hx with ⟨sPrev, _, hx2⟩
      cases hp : prev sPrev with
      | none => rw [hp] at hx2; simp at hx2
      | some p =>
        rcases p with ⟨cPrev, uPrev⟩
        rw [hp] at hx2
        dsimp only at hx2
        rw [List.mem_filterMap] at hx2
        rcases hx2 with ⟨a, _, ha⟩
        by_cases hnext : tr.nextState sPrev a = s
        · simp only [hnext, ↓reduceIte, Option.some.injEq] at ha
          exact ⟨sPrev, cPrev, uPrev, a, hp, hnext, ha.symm⟩
        · simp only [hnext, ↓reduceIte, reduceCtorEq] at ha
    have hcand_of_path : ∀ v : Fin (T + 1) → U, tr.finalState s₀ v = s →
        ∃ x ∈ cands, x.1 ≤ tr.pathCost s₀ cost v := by
      intro v hv
      let vPre : Fin T → U := fun t => v t.castSucc
      let a : U := v (Fin.last T)
      have hv_eq : v = Fin.snoc vPre a := by
        funext i
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simp [a]
        · simp [vPre]
      let sPrev : S := tr.finalState s₀ vPre
      have hreachPrev : tr.IsReachable s₀ T sPrev := ⟨vPre, rfl⟩
      have hprev_ne : prev sPrev ≠ none := fun h => ((ih costPre sPrev).1.mp h) hreachPrev
      cases hp : prev sPrev with
      | none => exact absurd hp hprev_ne
      | some p =>
        rcases p with ⟨cPrev, uPrev⟩
        have hspec := (ih costPre sPrev).2 cPrev uPrev hp
        have hnext : tr.nextState sPrev a = s := by
          rw [hv_eq, tr.finalState_snoc] at hv
          exact hv
        refine ⟨(cPrev + cost (Fin.last T) sPrev a, Fin.snoc uPrev a), ?_, ?_⟩
        · rw [List.mem_flatMap]
          refine ⟨sPrev, hS sPrev, ?_⟩
          rw [hp]
          dsimp only
          rw [List.mem_filterMap]
          exact ⟨a, hU a, by simp [hnext]⟩
        · rw [hv_eq, tr.pathCost_snoc]
          have hle := hspec.2.2 vPre rfl
          linarith
    have hdp_eq : tr.viterbiDP s₀ states inputs cost s = minOptPath cands := rfl
    rw [hdp_eq]
    constructor
    · constructor
      · intro hnone hreach
        rcases hreach with ⟨v, hv⟩
        obtain ⟨x, hx, _⟩ := hcand_of_path v hv
        have hnil := (minOptPath_eq_none_iff cands).mp hnone
        rw [hnil] at hx
        simp at hx
      · intro hnreach
        rw [minOptPath_eq_none_iff]
        cases hc : cands with
        | nil => rfl
        | cons x xs =>
          have hx : x ∈ cands := by rw [hc]; exact List.mem_cons_self
          obtain ⟨sPrev, cPrev, uPrev, a, hp, hnext, _⟩ := hcands_mem x hx
          have hspec := (ih costPre sPrev).2 cPrev uPrev hp
          exfalso
          refine hnreach ⟨Fin.snoc uPrev a, ?_⟩
          rw [tr.finalState_snoc, hspec.1, hnext]
    · intro c u hsome
      obtain ⟨hmem, hmin⟩ := minOptPath_spec hsome
      obtain ⟨sPrev, cPrev, uPrev, a, hp, hnext, heq⟩ := hcands_mem (c, u) hmem
      simp only [Prod.mk.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      have hspec := (ih costPre sPrev).2 cPrev uPrev hp
      refine ⟨?_, ?_, ?_⟩
      · rw [tr.finalState_snoc, hspec.1, hnext]
      · rw [tr.pathCost_snoc, hspec.2.1, hspec.1]
      · intro v hv
        obtain ⟨x, hx, hxv⟩ := hcand_of_path v hv
        exact (hmin x hx).trans hxv

/-- Free-endpoint Viterbi decoder over all reachable terminal states in `states`. -/
noncomputable def Trellis.viterbiFreeDecode {S U : Type*} [DecidableEq S] (tr : Trellis S U) (s₀ : S)
    (states : List S) (inputs : List U) {T : ℕ} (cost : Fin T → S → U → ℝ) :
    Option (ℝ × (Fin T → U)) :=
  minOptPath (states.filterMap (tr.viterbiDP s₀ states inputs cost))

/-- **Global Free-Endpoint Viterbi MLSD Optimality (`viterbi67_forney73_global_mlsd_optimal`):**
For any nonempty input alphabet `U` and complete enumerations `states`, `inputs`, free-endpoint
Viterbi decoding returns `some (c*, u*)` attaining the exact global minimum path metric across
ALL `|U|^T` trajectories. -/
theorem viterbi67_forney73_global_mlsd_optimal {S U : Type*} [DecidableEq S] [Nonempty U]
    (tr : Trellis S U) (s₀ : S) (states : List S) (inputs : List U)
    (hS : ∀ s : S, s ∈ states) (hU : ∀ a : U, a ∈ inputs)
    {T : ℕ} (cost : Fin T → S → U → ℝ) :
    ∃ (c : ℝ) (u : Fin T → U),
      tr.viterbiFreeDecode s₀ states inputs cost = some (c, u) ∧
      tr.pathCost s₀ cost u = c ∧
      ∀ v : Fin T → U, c ≤ tr.pathCost s₀ cost v := by
  let u₀ : Fin T → U := fun _ => Classical.arbitrary U
  let sEnd : S := tr.finalState s₀ u₀
  have hreach : tr.IsReachable s₀ T sEnd := ⟨u₀, rfl⟩
  have hne : tr.viterbiDP s₀ states inputs cost sEnd ≠ none :=
    fun h => ((viterbi_dp_exact_opt tr s₀ states inputs hS hU cost sEnd).1.mp h) hreach
  let entries := states.filterMap (tr.viterbiDP s₀ states inputs cost)
  have hentries_ne : entries ≠ [] := by
    cases hp : tr.viterbiDP s₀ states inputs cost sEnd with
    | none => exact absurd hp hne
    | some p =>
      intro hnil
      have hmem : p ∈ entries := List.mem_filterMap.mpr ⟨sEnd, hS sEnd, hp⟩
      rw [hnil] at hmem
      simp at hmem
  cases hmin : minOptPath entries with
  | none => exact absurd ((minOptPath_eq_none_iff entries).mp hmin) hentries_ne
  | some m =>
    rcases m with ⟨c, u⟩
    obtain ⟨hmem, hle⟩ := minOptPath_spec hmin
    rw [List.mem_filterMap] at hmem
    rcases hmem with ⟨s, _, hs⟩
    have hspec := (viterbi_dp_exact_opt tr s₀ states inputs hS hU cost s).2 c u hs
    refine ⟨c, u, hmin, hspec.2.1, fun v => ?_⟩
    let sv := tr.finalState s₀ v
    have hrv : tr.IsReachable s₀ T sv := ⟨v, rfl⟩
    have hnev : tr.viterbiDP s₀ states inputs cost sv ≠ none :=
      fun h => ((viterbi_dp_exact_opt tr s₀ states inputs hS hU cost sv).1.mp h) hrv
    cases hpv : tr.viterbiDP s₀ states inputs cost sv with
    | none => exact absurd hpv hnev
    | some pv =>
      rcases pv with ⟨cv, uv⟩
      have hspecv := (viterbi_dp_exact_opt tr s₀ states inputs hS hU cost sv).2 cv uv hpv
      have hmemv : (cv, uv) ∈ entries := List.mem_filterMap.mpr ⟨sv, hS sv, hpv⟩
      exact (hle (cv, uv) hmemv).trans (hspecv.2.2 v rfl)

end GeneralTrellis

/-! ## Section 2: Binary Rate-`1/n` Convolutional Codes, Linearity, and Free Distance -/

section ConvolutionalCodes

/-- Hamming weight of a boolean vector indexed by `Fin n`. -/
def bitWeight {n : ℕ} (v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if v i then 1 else 0

/-- Hamming distance between two boolean vectors indexed by `Fin n`. -/
def bitDist {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if u i != v i then 1 else 0

/-- Hamming weight of a stream of length-`n` binary branches. -/
def streamWeight {T n : ℕ} (w : Fin T → Fin n → Bool) : ℕ :=
  ∑ t : Fin T, bitWeight (w t)

/-- Hamming distance between two streams of length-`n` binary branches. -/
def streamDist {T n : ℕ} (w₁ w₂ : Fin T → Fin n → Bool) : ℕ :=
  ∑ t : Fin T, bitDist (w₁ t) (w₂ t)

/-- Pointwise XOR of two boolean vectors. -/
def bitXor {n : ℕ} (u v : Fin n → Bool) : Fin n → Bool :=
  fun i => xor (u i) (v i)

/-- Pointwise XOR of two binary branch streams. -/
def streamXor {T n : ℕ} (w₁ w₂ : Fin T → Fin n → Bool) : Fin T → Fin n → Bool :=
  fun t i => xor (w₁ t i) (w₂ t i)

/-- `bitDist u v` equals `bitWeight (bitXor u v)`. -/
theorem bitDist_eq_bitWeight_xor {n : ℕ} (u v : Fin n → Bool) :
    bitDist u v = bitWeight (bitXor u v) := by
  unfold bitDist bitWeight bitXor
  refine Finset.sum_congr rfl fun i _ => ?_
  cases u i <;> cases v i <;> rfl

/-- `streamDist w₁ w₂` equals `streamWeight (streamXor w₁ w₂)`. -/
theorem streamDist_eq_streamWeight_xor {T n : ℕ} (w₁ w₂ : Fin T → Fin n → Bool) :
    streamDist w₁ w₂ = streamWeight (streamXor w₁ w₂) := by
  unfold streamDist streamWeight streamXor
  refine Finset.sum_congr rfl fun t _ => bitDist_eq_bitWeight_xor (w₁ t) (w₂ t)

/-- Triangle inequality for `bitDist`. -/
theorem bitDist_triangle {n : ℕ} (u v w : Fin n → Bool) :
    bitDist u w ≤ bitDist u v + bitDist v w := by
  unfold bitDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  cases u i <;> cases v i <;> cases w i <;> decide

/-- Triangle inequality for `streamDist`. -/
theorem streamDist_triangle {T n : ℕ} (w₁ w₂ w₃ : Fin T → Fin n → Bool) :
    streamDist w₁ w₃ ≤ streamDist w₁ w₂ + streamDist w₂ w₃ := by
  unfold streamDist
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun t _ => bitDist_triangle (w₁ t) (w₂ t) (w₃ t)

/-- Symmetry of `bitDist`. -/
theorem bitDist_comm {n : ℕ} (u v : Fin n → Bool) : bitDist u v = bitDist v u := by
  unfold bitDist
  refine Finset.sum_congr rfl fun i _ => by cases u i <;> cases v i <;> rfl

/-- Symmetry of `streamDist`. -/
theorem streamDist_comm {T n : ℕ} (w₁ w₂ : Fin T → Fin n → Bool) :
    streamDist w₁ w₂ = streamDist w₂ w₁ := by
  unfold streamDist
  refine Finset.sum_congr rfl fun t _ => bitDist_comm (w₁ t) (w₂ t)

/-- `bitDist u v = 0` iff `u = v`. -/
theorem bitDist_eq_zero_iff {n : ℕ} (u v : Fin n → Bool) :
    bitDist u v = 0 ↔ u = v := by
  unfold bitDist
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext i
    have hi := h i (Finset.mem_univ i)
    cases hu : u i <;> cases hv : v i <;> simp [hu, hv] at hi ⊢
  · intro h i _
    subst h
    simp

/-- `streamDist w₁ w₂ = 0` iff `w₁ = w₂`. -/
theorem streamDist_eq_zero_iff {T n : ℕ} (w₁ w₂ : Fin T → Fin n → Bool) :
    streamDist w₁ w₂ = 0 ↔ w₁ = w₂ := by
  unfold streamDist
  rw [Finset.sum_eq_zero_iff]
  constructor
  · intro h
    funext t
    exact (bitDist_eq_zero_iff _ _).mp (h t (Finset.mem_univ t))
  · intro h t _
    subst h
    exact (bitDist_eq_zero_iff _ _).mpr rfl

/-- A binary rate-`1/n` shift-register convolutional encoder of memory order `ν` (constraint length
`K = ν + 1`), defined by `n` generator tap vectors `gen : Fin n → Fin (ν + 1) → Bool`. -/
structure ConvEncoder (ν n : ℕ) where
  -- Generator tap polynomials: `gen j 0` is the current-input tap, and `gen j (k + 1)` is the
  -- delay-`(k + 1)` shift-register tap for output branch `j`.
  gen : Fin n → Fin (ν + 1) → Bool

/-- Shift-register state update: shifts input bit `u` into register cell `0` and moves cell `k` to
cell `k + 1`. -/
def ConvEncoder.shift {ν n : ℕ} (_E : ConvEncoder ν n)
    (s : Fin ν → Bool) (u : Bool) : Fin ν → Bool :=
  fun k =>
    if hk : k.1 = 0 then u
    else s ⟨k.1 - 1, by omega⟩

/-- Boolean parity (XOR sum) over `Fin m`. -/
def finXor {m : ℕ} (f : Fin m → Bool) : Bool :=
  (List.finRange m).foldl (fun acc i => xor acc (f i)) false

/-- Foldl XOR distributes over initial accumulator. -/
private theorem foldl_xor_init {α : Type*} (l : List α) (f : α → Bool) (init : Bool) :
    l.foldl (fun acc i => xor acc (f i)) init = xor init (l.foldl (fun acc i => xor acc (f i)) false) := by
  induction l generalizing init with
  | nil => simp
  | cons a as ih =>
    simp only [List.foldl_cons, Bool.false_xor]
    rw [ih (xor init (f a)), ih (f a), Bool.xor_assoc]

/-- `finXor` is `𝔽₂`-linear: `finXor (f ⊕ g) = finXor f ⊕ finXor g`. -/
theorem finXor_xor {m : ℕ} (f g : Fin m → Bool) :
    finXor (fun i => xor (f i) (g i)) = xor (finXor f) (finXor g) := by
  unfold finXor
  have hgen : ∀ (l : List (Fin m)),
      l.foldl (fun acc i => xor acc (xor (f i) (g i))) false =
        xor (l.foldl (fun acc i => xor acc (f i)) false)
            (l.foldl (fun acc i => xor acc (g i)) false) := by
    intro l
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.foldl_cons, Bool.false_xor]
      rw [foldl_xor_init as (fun i => xor (f i) (g i)),
        foldl_xor_init as f, foldl_xor_init as g, ih]
      cases f a <;> cases g a <;>
        cases as.foldl (fun acc i => xor acc (f i)) false <;>
        cases as.foldl (fun acc i => xor acc (g i)) false <;> rfl
  exact hgen (List.finRange m)

/-- `finXor` of the all-false vector is `false`. -/
theorem finXor_false {m : ℕ} : finXor (fun _ : Fin m => false) = false := by
  unfold finXor
  have hgen : ∀ (l : List (Fin m)), l.foldl (fun acc _ => xor acc false) false = false := by
    intro l
    induction l with
    | nil => rfl
    | cons _ as ih => simp
  exact hgen (List.finRange m)

/-- Output branch of convolutional encoder `E` on register state `s` and input bit `u`. -/
def ConvEncoder.branchOut {ν n : ℕ} (E : ConvEncoder ν n)
    (s : Fin ν → Bool) (u : Bool) : Fin n → Bool :=
  fun j =>
    finXor fun t : Fin (ν + 1) =>
      E.gen j t && (if ht : t.1 = 0 then u else s ⟨t.1 - 1, by omega⟩)

/-- Associated finite-state trellis of convolutional encoder `E`. -/
def ConvEncoder.toTrellis {ν n : ℕ} (E : ConvEncoder ν n) : Trellis (Fin ν → Bool) Bool :=
  ⟨E.shift⟩

/-- All-zero shift-register state. -/
def zeroReg (ν : ℕ) : Fin ν → Bool := fun _ => false

/-- Encoded branch stream for an input sequence `u : Fin T → Bool` starting from state `s₀`. -/
def ConvEncoder.encode {ν n T : ℕ} (E : ConvEncoder ν n) (s₀ : Fin ν → Bool)
    (u : Fin T → Bool) : Fin T → Fin n → Bool :=
  fun t => E.branchOut (E.toTrellis.stateAt s₀ u t.1 (Nat.le_of_lt t.2)) (u t)

/-- `shift` is linear over pointwise XOR. -/
theorem ConvEncoder.shift_xor {ν n : ℕ} (E : ConvEncoder ν n)
    (s₁ s₂ : Fin ν → Bool) (u₁ u₂ : Bool) :
    E.shift (bitXor s₁ s₂) (xor u₁ u₂) = bitXor (E.shift s₁ u₁) (E.shift s₂ u₂) := by
  funext k
  unfold ConvEncoder.shift bitXor
  dsimp only
  split_ifs <;> rfl

/-- `branchOut` is linear over pointwise XOR. -/
theorem ConvEncoder.branchOut_xor {ν n : ℕ} (E : ConvEncoder ν n)
    (s₁ s₂ : Fin ν → Bool) (u₁ u₂ : Bool) :
    E.branchOut (bitXor s₁ s₂) (xor u₁ u₂) =
      bitXor (E.branchOut s₁ u₁) (E.branchOut s₂ u₂) := by
  funext j
  unfold ConvEncoder.branchOut bitXor
  rw [← finXor_xor]
  congr 1
  funext t
  split_ifs <;> cases E.gen j t <;> simp [Bool.and_xor_distrib_left]

/-- Trellis state trajectory is linear over pointwise XOR. -/
theorem ConvEncoder.stateAt_xor {ν n T : ℕ} (E : ConvEncoder ν n)
    (s₁ s₂ : Fin ν → Bool) (u₁ u₂ : Fin T → Bool) (t : ℕ) (ht : t ≤ T) :
    E.toTrellis.stateAt (bitXor s₁ s₂) (fun i => xor (u₁ i) (u₂ i)) t ht =
      bitXor (E.toTrellis.stateAt s₁ u₁ t ht) (E.toTrellis.stateAt s₂ u₂ t ht) := by
  induction t with
  | zero => rfl
  | succ k ih =>
    change E.shift (E.toTrellis.stateAt (bitXor s₁ s₂) (fun i => xor (u₁ i) (u₂ i)) k
        (Nat.le_of_succ_le ht)) (xor (u₁ ⟨k, ht⟩) (u₂ ⟨k, ht⟩)) =
      bitXor (E.shift (E.toTrellis.stateAt s₁ u₁ k (Nat.le_of_succ_le ht)) (u₁ ⟨k, ht⟩))
        (E.shift (E.toTrellis.stateAt s₂ u₂ k (Nat.le_of_succ_le ht)) (u₂ ⟨k, ht⟩))
    rw [ih (Nat.le_of_succ_le ht), E.shift_xor]

/-- **Convolutional Code Linearity (`convEncode_xor`):**
Encoding the XOR of two input streams from the all-zero state produces the pointwise XOR of their
codewords. -/
theorem convEncode_xor {ν n T : ℕ} (E : ConvEncoder ν n) (u v : Fin T → Bool) :
    E.encode (zeroReg ν) (fun t => xor (u t) (v t)) =
      streamXor (E.encode (zeroReg ν) u) (E.encode (zeroReg ν) v) := by
  funext t j
  have hz : bitXor (zeroReg ν) (zeroReg ν) = zeroReg ν := by
    funext k; simp [bitXor, zeroReg]
  unfold ConvEncoder.encode streamXor
  have hst := E.stateAt_xor (zeroReg ν) (zeroReg ν) u v t.1 (Nat.le_of_lt t.2)
  rw [hz] at hst
  rw [hst, E.branchOut_xor]
  rfl

/-- **All-Zero Codeword Distance Reduction (`hammingDist_encode_eq_weight_xor`):**
For any two input streams `u` and `v`, the Hamming distance between `encode u` and `encode v`
equals the Hamming weight of `encode (u ⊕ v)`. -/
theorem hammingDist_encode_eq_weight_xor {ν n T : ℕ} (E : ConvEncoder ν n) (u v : Fin T → Bool) :
    streamDist (E.encode (zeroReg ν) u) (E.encode (zeroReg ν) v) =
      streamWeight (E.encode (zeroReg ν) (fun t => xor (u t) (v t))) := by
  rw [streamDist_eq_streamWeight_xor, convEncode_xor]

/-- An input stream `u : Fin T → Bool` is zero-terminated if it drives the shift register from
`zeroReg ν` back to `zeroReg ν`. -/
def ConvEncoder.IsTerminated {ν n T : ℕ} (E : ConvEncoder ν n) (u : Fin T → Bool) : Prop :=
  E.toTrellis.finalState (zeroReg ν) u = zeroReg ν

/-- The XOR of two zero-terminated input streams is zero-terminated. -/
theorem ConvEncoder.isTerminated_xor {ν n T : ℕ} (E : ConvEncoder ν n) {u v : Fin T → Bool}
    (hu : E.IsTerminated u) (hv : E.IsTerminated v) :
    E.IsTerminated (fun t => xor (u t) (v t)) := by
  unfold ConvEncoder.IsTerminated Trellis.finalState at hu hv ⊢
  have hz : bitXor (zeroReg ν) (zeroReg ν) = zeroReg ν := by
    funext k; simp [bitXor, zeroReg]
  have hst := E.stateAt_xor (zeroReg ν) (zeroReg ν) u v T le_rfl
  rw [hz, hu, hv, hz] at hst
  exact hst

/-- Free distance lower bound predicate: every nonzero zero-terminated input stream over any
block length `T` encodes to a codeword of Hamming weight at least `d`. -/
def ConvEncoder.HasFreeDistanceAtLeast {ν n : ℕ} (E : ConvEncoder ν n) (d : ℕ) : Prop :=
  ∀ {T : ℕ} (u : Fin T → Bool),
    E.IsTerminated u → (∃ t : Fin T, u t = true) → d ≤ streamWeight (E.encode (zeroReg ν) u)

/-- Hamming branch cost for Viterbi MLSD of a received branch stream `y : Fin T → Fin n → Bool`. -/
def ConvEncoder.hammingBranchCost {ν n T : ℕ} (E : ConvEncoder ν n)
    (y : Fin T → Fin n → Bool) : Fin T → (Fin ν → Bool) → Bool → ℝ :=
  fun t s u => (bitDist (E.branchOut s u) (y t) : ℝ)

/-- Additive trellis path cost under `hammingBranchCost` equals exact Hamming distance `streamDist`. -/
theorem ConvEncoder.pathCost_hamming {ν n T : ℕ} (E : ConvEncoder ν n)
    (y : Fin T → Fin n → Bool) (u : Fin T → Bool) :
    E.toTrellis.pathCost (zeroReg ν) (E.hammingBranchCost y) u =
      (streamDist (E.encode (zeroReg ν) u) y : ℝ) := by
  unfold Trellis.pathCost ConvEncoder.hammingBranchCost streamDist ConvEncoder.encode
  push_cast
  rfl

/-- **Bounded-Distance Unique MLSD Recovery (`conv_free_distance_corrects_errors`):**
If `E` has free distance at least `d_free` and a transmitted zero-terminated codeword `u` suffers
strictly fewer than `d_free / 2` channel bit errors (`2 * streamDist (encode u) y < d_free`),
then `u` is the STRICT UNIQUE minimum-Hamming-distance zero-terminated input stream. Consequently,
any terminated Viterbi MLSD decoder recovers `u` with zero error. -/
theorem conv_free_distance_corrects_errors {ν n T d_free : ℕ} (E : ConvEncoder ν n)
    (hdf : E.HasFreeDistanceAtLeast d_free)
    {u : Fin T → Bool} (hu : E.IsTerminated u)
    {y : Fin T → Fin n → Bool}
    (herr : 2 * streamDist (E.encode (zeroReg ν) u) y < d_free) :
    ∀ v : Fin T → Bool, E.IsTerminated v → v ≠ u →
      streamDist (E.encode (zeroReg ν) u) y < streamDist (E.encode (zeroReg ν) v) y := by
  intro v hv hne
  have hex : ∃ t : Fin T, xor (u t) (v t) = true := by
    by_contra hall
    push Not at hall
    apply hne
    funext t
    have ht := hall t
    cases hu' : u t <;> cases hv' : v t <;> simp [hu', hv'] at ht ⊢
  have hwt : d_free ≤ streamWeight (E.encode (zeroReg ν) (fun t => xor (u t) (v t))) :=
    hdf (fun t => xor (u t) (v t)) (E.isTerminated_xor hu hv) hex
  rw [← hammingDist_encode_eq_weight_xor] at hwt
  have htri := streamDist_triangle (E.encode (zeroReg ν) u) y (E.encode (zeroReg ν) v)
  rw [streamDist_comm y (E.encode (zeroReg ν) v)] at htri
  omega

end ConvolutionalCodes

/-! ## Section 3: NASA/JPL Rate-`1/2` `(7, 5)_8` Code — Exact `d_free = 5` & Transfer Function -/

section Code75

/-- Generator taps of the rate-`1/2`, constraint-length `K = 3` (`ν = 2`) NASA/JPL `(7, 5)_8`
convolutional code: `g₁ = (1, 1, 1)` (`7_8`), `g₂ = (1, 0, 1)` (`5_8`). -/
def conv75 : ConvEncoder 2 2 where
  gen j t :=
    match j.1, t.1 with
    | 0, _ => true
    | 1, 0 => true
    | 1, 1 => false
    | 1, 2 => true
    | _, _ => false

/-- Compact state encoding `(s₀, s₁) ∈ Bool × Bool` for the 4-state `(7, 5)_8` trellis. -/
def reg2ToPair (s : Fin 2 → Bool) : Bool × Bool := (s 0, s 1)

/-- Explicit branch output of `(7, 5)_8` in terms of `(s₀, s₁)` and input bit `u`. -/
theorem conv75_branchOut_eval (s : Fin 2 → Bool) (u : Bool) :
    conv75.branchOut s u 0 = xor (xor u (s 0)) (s 1) ∧
    conv75.branchOut s u 1 = xor u (s 1) := by
  have h0 : conv75.branchOut s u 0 = xor (xor u (s 0)) (s 1) := by
    unfold ConvEncoder.branchOut finXor conv75
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_succ, ↓reduceDIte,
      show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide, Nat.add_sub_cancel]
    have hm0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hm1 : (⟨0 + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hm0, hm1]
    cases u <;> cases s 0 <;> cases s 1 <;> rfl
  have h1 : conv75.branchOut s u 1 = xor u (s 1) := by
    unfold ConvEncoder.branchOut finXor conv75
    simp only [List.finRange_succ, List.finRange_zero, List.map_cons, List.map_nil,
      List.foldl_cons, List.foldl_nil, Fin.val_zero, Fin.val_succ, ↓reduceDIte,
      show ¬ (1 : ℕ) = 0 by decide, show ¬ (2 : ℕ) = 0 by decide, Nat.add_sub_cancel]
    have hm0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hm1 : (⟨0 + 1, by decide⟩ : Fin 2) = 1 := rfl
    rw [hm0, hm1]
    cases u <;> cases s 0 <;> cases s 1 <;> rfl
  exact ⟨h0, h1⟩

/-- Explicit shift-register state transition of `(7, 5)_8`. -/
theorem conv75_shift_eval (s : Fin 2 → Bool) (u : Bool) :
    conv75.shift s u 0 = u ∧ conv75.shift s u 1 = s 0 := by
  constructor <;> simp [ConvEncoder.shift]

/-- Exact Bellman potential lower bound on the remaining Hamming weight required to drive the
`(7, 5)_8` trellis from state `s` back to the all-zero state `(false, false)`:
- `(0, 0)` -> `0` (already terminated)
- `(1, 0)` -> `3` (`10 -> 01` costs `1`, `01 -> 00` costs `2`)
- `(0, 1)` -> `2` (`01 -> 00` costs `2`)
- `(1, 1)` -> `2` (`11 -> 01` costs `1`, `01 -> 00` costs `2`; wait: `11` on `u = 0` emits `(0, 1)`
  of weight `1` to `01` of potential `2`, so `1 + 2 = 3`, and on `u = 1` emits `(1, 0)` of weight
  `1` to `11` of potential `2`, so `1 + 2 = 3 ≥ 2`!).
Even tighter: `Φ(0, 0) = 0`, `Φ(0, 1) = 2`, `Φ(1, 0) = 3`, `Φ(1, 1) = 3`! -/
def conv75Potential (s : Fin 2 → Bool) : ℕ :=
  match s 0, s 1 with
  | false, false => 0
  | false, true  => 2
  | true,  false => 3
  | true,  true  => 3

/-- Every single trellis step in `(7, 5)_8` satisfies the Bellman potential inequality
`Φ(s) ≤ wt(branchOut s u) + Φ(shift s u)`. -/
theorem conv75_potential_step (s : Fin 2 → Bool) (u : Bool) :
    conv75Potential s ≤ bitWeight (conv75.branchOut s u) + conv75Potential (conv75.shift s u) := by
  have hb := conv75_branchOut_eval s u
  have hs := conv75_shift_eval s u
  unfold conv75Potential bitWeight
  rw [Fin.sum_univ_two, hb.1, hb.2, hs.1, hs.2]
  cases u <;> cases s 0 <;> cases s 1 <;> decide

/-- Leaving the all-zero state `(false, false)` on input `u = true` incurs immediate branch weight
`2` AND lands in state `(true, false)` of potential `3`, yielding total weight `≥ 5`. -/
theorem conv75_departure_cost (s : Fin 2 → Bool) (hs0 : s 0 = false) (hs1 : s 1 = false) :
    5 ≤ bitWeight (conv75.branchOut s true) + conv75Potential (conv75.shift s true) := by
  have hb := conv75_branchOut_eval s true
  have hs := conv75_shift_eval s true
  unfold conv75Potential bitWeight
  rw [Fin.sum_univ_two, hb.1, hb.2, hs.1, hs.2, hs0, hs1]
  decide

/-- Telescoping the Bellman potential over any suffix of length `T - k` proves that the weight
accumulated from step `k` to `T` is at least `Φ(state_k) - Φ(state_T)`. -/
private theorem conv75_suffix_weight_ge_potential {T : ℕ} (u : Fin T → Bool)
    (k : ℕ) (hk : k ≤ T) :
    conv75Potential (conv75.toTrellis.stateAt (zeroReg 2) u k hk) ≤
      (∑ t ∈ Finset.univ.filter (fun t : Fin T => k ≤ t.1),
        bitWeight (conv75.encode (zeroReg 2) u t)) +
      conv75Potential (conv75.toTrellis.finalState (zeroReg 2) u) := by
  have hgen : ∀ (d : ℕ) (k : ℕ) (hk : k + d = T),
      conv75Potential (conv75.toTrellis.stateAt (zeroReg 2) u k (by omega)) ≤
        (∑ t ∈ Finset.univ.filter (fun t : Fin T => k ≤ t.1),
          bitWeight (conv75.encode (zeroReg 2) u t)) +
        conv75Potential (conv75.toTrellis.finalState (zeroReg 2) u) := by
    intro d
    induction d with
    | zero =>
      intro k hk
      have hkT : k = T := by omega
      subst hkT
      simp [Trellis.finalState]
    | succ d ih =>
      intro k hk
      have hk_lt : k < T := by omega
      let t₀ : Fin T := ⟨k, hk_lt⟩
      have hsplit : Finset.univ.filter (fun t : Fin T => k ≤ t.1) =
          insert t₀ (Finset.univ.filter (fun t : Fin T => k + 1 ≤ t.1)) := by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, t₀]
        omega
      have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin T => k + 1 ≤ t.1) := by
        simp [t₀]
      rw [hsplit, Finset.sum_insert hnotmem]
      have hstep := conv75_potential_step
        (conv75.toTrellis.stateAt (zeroReg 2) u k (by omega)) (u t₀)
      have hnext : conv75.shift (conv75.toTrellis.stateAt (zeroReg 2) u k (by omega)) (u t₀) =
          conv75.toTrellis.stateAt (zeroReg 2) u (k + 1) (by omega) := rfl
      rw [hnext] at hstep
      have hih := ih (k + 1) (by omega)
      have henc : conv75.encode (zeroReg 2) u t₀ =
          conv75.branchOut (conv75.toTrellis.stateAt (zeroReg 2) u k (by omega)) (u t₀) := rfl
      rw [henc]
      omega
  exact hgen (T - k) k (by omega)

/-- Staying on `u = false` from `zeroReg 2` preserves `zeroReg 2`. -/
private theorem conv75_stateAt_zero_prefix {T : ℕ} (u : Fin T → Bool) {k : ℕ} (hk : k ≤ T)
    (hz : ∀ j : Fin T, j.1 < k → u j = false) :
    conv75.toTrellis.stateAt (zeroReg 2) u k hk = zeroReg 2 := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change conv75.shift (conv75.toTrellis.stateAt (zeroReg 2) u m (Nat.le_of_succ_le hk))
        (u ⟨m, hk⟩) = zeroReg 2
    rw [ih (Nat.le_of_succ_le hk) (fun j hj => hz j (Nat.lt_succ_of_lt hj)),
      hz ⟨m, hk⟩ (Nat.lt_succ_self m)]
    funext i
    have hs := conv75_shift_eval (zeroReg 2) false
    fin_cases i
    · simpa [zeroReg] using hs.1
    · simpa [zeroReg] using hs.2

/-- Exact weight-5 witness input stream `[1, 0, 0]` of length `3` for `(7, 5)_8`. -/
def conv75MinWitness : Fin 3 → Bool := ![true, false, false]

/-- The witness `[1, 0, 0]` is zero-terminated and has exact Hamming weight `5`. -/
theorem conv75MinWitness_spec :
    conv75.IsTerminated conv75MinWitness ∧
    (∃ t : Fin 3, conv75MinWitness t = true) ∧
    streamWeight (conv75.encode (zeroReg 2) conv75MinWitness) = 5 := by
  refine ⟨?_, ⟨0, rfl⟩, ?_⟩
  · unfold ConvEncoder.IsTerminated Trellis.finalState
    funext i
    fin_cases i <;> decide
  · decide

/-- **Exact Free Distance of `(7, 5)_8` (`conv75_dfree_eq_five`):**
1. Every nonzero zero-terminated input stream `u : Fin T → Bool` over ANY length `T` has encoded
   Hamming weight at least `5`.
2. This bound is tight: `conv75MinWitness` (`[1, 0, 0]`) achieves exact Hamming weight `5`. -/
theorem conv75_dfree_eq_five :
    conv75.HasFreeDistanceAtLeast 5 ∧
    (∃ (T : ℕ) (u : Fin T → Bool),
      conv75.IsTerminated u ∧ (∃ t : Fin T, u t = true) ∧
      streamWeight (conv75.encode (zeroReg 2) u) = 5) := by
  refine ⟨?_, ⟨3, conv75MinWitness, conv75MinWitness_spec⟩⟩
  intro T u hterm hex
  classical
  -- Choose the earliest index `k` with `u k = true`.
  let S := Finset.univ.filter (fun t : Fin T => u t = true)
  have hSne : S.Nonempty := by
    rcases hex with ⟨t, ht⟩
    exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ t, ht⟩⟩
  let t₀ := S.min' hSne
  have ht₀_mem : t₀ ∈ S := Finset.min'_mem S hSne
  have ht₀_true : u t₀ = true := (Finset.mem_filter.mp ht₀_mem).2
  have hpre_zero : ∀ j : Fin T, j.1 < t₀.1 → u j = false := by
    intro j hj
    cases hjv : u j with
    | false => rfl
    | true =>
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hjv⟩
      have hle : t₀ ≤ j := Finset.min'_le S j hjS
      exact absurd hle (not_le.mpr hj)
  have hst₀ : conv75.toTrellis.stateAt (zeroReg 2) u t₀.1 (Nat.le_of_lt t₀.2) = zeroReg 2 :=
    conv75_stateAt_zero_prefix u (Nat.le_of_lt t₀.2) hpre_zero
  have hdep := conv75_departure_cost (zeroReg 2) rfl rfl
  have hnext : conv75.shift (zeroReg 2) true =
      conv75.toTrellis.stateAt (zeroReg 2) u (t₀.1 + 1) t₀.2 := by
    change conv75.shift (zeroReg 2) true =
      conv75.shift (conv75.toTrellis.stateAt (zeroReg 2) u t₀.1 (Nat.le_of_lt t₀.2)) (u t₀)
    rw [hst₀, ht₀_true]
  rw [hnext] at hdep
  have hsuf := conv75_suffix_weight_ge_potential u (t₀.1 + 1) t₀.2
  have hterm_pot : conv75Potential (conv75.toTrellis.finalState (zeroReg 2) u) = 0 := by
    rw [hterm]; rfl
  rw [hterm_pot, add_zero] at hsuf
  have hsub : insert t₀ (Finset.univ.filter (fun t : Fin T => t₀.1 + 1 ≤ t.1)) ⊆ Finset.univ :=
    Finset.subset_univ _
  have hnotmem : t₀ ∉ Finset.univ.filter (fun t : Fin T => t₀.1 + 1 ≤ t.1) := by simp
  have hsum_le :
      bitWeight (conv75.encode (zeroReg 2) u t₀) +
        (∑ t ∈ Finset.univ.filter (fun t : Fin T => t₀.1 + 1 ≤ t.1),
          bitWeight (conv75.encode (zeroReg 2) u t)) ≤
      streamWeight (conv75.encode (zeroReg 2) u) := by
    unfold streamWeight
    rw [← Finset.sum_insert (f := fun t => bitWeight (conv75.encode (zeroReg 2) u t)) hnotmem]
    exact Finset.sum_le_sum_of_subset hsub
  have henc₀ : conv75.encode (zeroReg 2) u t₀ = conv75.branchOut (zeroReg 2) true := by
    unfold ConvEncoder.encode
    rw [hst₀, ht₀_true]
  rw [henc₀] at hsum_le
  omega

/-- **Guaranteed `2`-Error Correction for `(7, 5)_8` (`conv75_corrects_two_errors`):**
Over ANY terminated block length `T`, if at most `2` channel bits are flipped, the transmitted
codeword is the STRICT UNIQUE Hamming MLSD minimizer. -/
theorem conv75_corrects_two_errors {T : ℕ} {u : Fin T → Bool} (hu : conv75.IsTerminated u)
    {y : Fin T → Fin 2 → Bool} (herr : streamDist (conv75.encode (zeroReg 2) u) y ≤ 2) :
    ∀ v : Fin T → Bool, conv75.IsTerminated v → v ≠ u →
      streamDist (conv75.encode (zeroReg 2) u) y < streamDist (conv75.encode (zeroReg 2) v) y :=
  conv_free_distance_corrects_errors conv75 conv75_dfree_eq_five.1 hu (by omega)

/-- Exact verification of all 8 state-transition weights of the `(7, 5)_8` trellis diagram. -/
theorem conv75_state_diagram_weights :
    -- From `(0, 0)`: `u = 0` -> `(0, 0)` (wt 0); `u = 1` -> `(1, 0)` (wt 2)
    (bitWeight (conv75.branchOut ![false, false] false) = 0 ∧
     conv75.shift ![false, false] false = ![false, false] ∧
     bitWeight (conv75.branchOut ![false, false] true) = 2 ∧
     conv75.shift ![false, false] true = ![true, false]) ∧
    -- From `(1, 0)`: `u = 0` -> `(0, 1)` (wt 1); `u = 1` -> `(1, 1)` (wt 1)
    (bitWeight (conv75.branchOut ![true, false] false) = 1 ∧
     conv75.shift ![true, false] false = ![false, true] ∧
     bitWeight (conv75.branchOut ![true, false] true) = 1 ∧
     conv75.shift ![true, false] true = ![true, true]) ∧
    -- From `(0, 1)`: `u = 0` -> `(0, 0)` (wt 2); `u = 1` -> `(1, 0)` (wt 0)
    (bitWeight (conv75.branchOut ![false, true] false) = 2 ∧
     conv75.shift ![false, true] false = ![false, false] ∧
     bitWeight (conv75.branchOut ![false, true] true) = 0 ∧
     conv75.shift ![false, true] true = ![true, false]) ∧
    -- From `(1, 1)`: `u = 0` -> `(0, 1)` (wt 1); `u = 1` -> `(1, 1)` (wt 1)
    (bitWeight (conv75.branchOut ![true, true] false) = 1 ∧
     conv75.shift ![true, true] false = ![false, true] ∧
     bitWeight (conv75.branchOut ![true, true] true) = 1 ∧
     conv75.shift ![true, true] true = ![true, true]) := by
  decide

/-- **Viterbi '67 / Forney '73 State-Elimination Transfer Function for `(7, 5)_8`
(`conv75_transfer_function_exact`):**
In the `(7, 5)_8` error-event state diagram (`conv75_state_diagram_weights`) with non-zero states
`X₁ = (1, 0)`, `X₂ = (0, 1)`, `X₃ = (1, 1)`, indeterminate branch-weight `D`, and input-weight `N`,
the exact path-enumerator equations
- `X₁ = D^2 · N + N · X₂` (weight `2` from `(0, 0)` on `u = 1`, weight `0` from `(0, 1)` on `u = 1`),
- `X₂ = D · X₁ + D · X₃` (weight `1` from `(1, 0)` or `(1, 1)` on `u = 0`),
- `X₃ = D · N · X₁ + D · N · X₃` (weight `1` from `(1, 0)` or `(1, 1)` on `u = 1`),
- `T = D^2 · X₂` (weight `2` return to `(0, 0)` from `(0, 1)` on `u = 0`),
have the unique closed-form solution `T(D, N) = D^5 · N / (1 - 2 · D · N)` whenever `1 - 2 D N ≠ 0`. -/
theorem conv75_transfer_function_exact (D N X₁ X₂ X₃ T : ℝ)
    (h1 : X₁ = D ^ 2 * N + N * X₂)
    (h2 : X₂ = D * X₁ + D * X₃)
    (h3 : X₃ = D * N * X₁ + D * N * X₃)
    (hT : T = D ^ 2 * X₂)
    (hden : 1 - 2 * D * N ≠ 0) :
    T = D ^ 5 * N / (1 - 2 * D * N) := by
  have h1m : (1 - D * N) * X₃ = D * N * X₁ := by linarith
  have h2m : (1 - D * N) * X₂ = D * X₁ := by
    calc
      (1 - D * N) * X₂ = (1 - D * N) * (D * X₁ + D * X₃) := by rw [h2]
      _ = (1 - D * N) * (D * X₁) + D * ((1 - D * N) * X₃) := by ring
      _ = (1 - D * N) * (D * X₁) + D * (D * N * X₁) := by rw [h1m]
      _ = D * X₁ := by ring
  have hX₂ : (1 - 2 * D * N) * X₂ = D ^ 3 * N := by
    calc
      (1 - 2 * D * N) * X₂ = (1 - D * N) * X₂ - D * N * X₂ := by ring
      _ = D * X₁ - D * N * X₂ := by rw [h2m]
      _ = D * (D ^ 2 * N + N * X₂) - D * N * X₂ := by rw [h1]
      _ = D ^ 3 * N := by ring
  have hTmul : (1 - 2 * D * N) * T = D ^ 5 * N := by
    calc
      (1 - 2 * D * N) * T = D ^ 2 * ((1 - 2 * D * N) * X₂) := by rw [hT]; ring
      _ = D ^ 2 * (D ^ 3 * N) := by rw [hX₂]
      _ = D ^ 5 * N := by ring
  exact eq_div_of_mul_eq hden (by linarith)

/-- Exact finite-horizon geometric expansion of the `(7, 5)_8` path enumerator:
`∑_{k < M} 2^k D^{5+k} N^{k+1} = D^5 N (1 - (2 D N)^M) / (1 - 2 D N)`. -/
theorem conv75_transfer_partial_sum (D N : ℝ) (hden : 1 - 2 * D * N ≠ 0) (M : ℕ) :
    (∑ k ∈ Finset.range M, (2 : ℝ) ^ k * D ^ (5 + k) * N ^ (k + 1)) =
      D ^ 5 * N * (1 - (2 * D * N) ^ M) / (1 - 2 * D * N) := by
  have hterm : ∀ k : ℕ, (2 : ℝ) ^ k * D ^ (5 + k) * N ^ (k + 1) =
      (D ^ 5 * N) * (2 * D * N) ^ k := fun k => by
    rw [pow_add, pow_succ, mul_pow, mul_pow]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  have hne : 2 * D * N ≠ 1 := fun h => hden (by linarith)
  rw [geom_sum_eq hne]
  have hneg : 2 * D * N - 1 = -(1 - 2 * D * N) := by ring
  rw [hneg]
  field_simp [hden]
  ring

/-- Helper algebraic identity for the arithmetic-geometric partial sum
`∑_{k < M} (k + 1) r^k ≤ 1 / (1 - r)^2` for `0 ≤ r < 1`. -/
private theorem arith_geom_sum_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
  have hpos : 0 < 1 - r := by linarith
  have hmul : (1 - r) ^ 2 * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) =
      1 - ((M : ℝ) + 1) * r ^ M + (M : ℝ) * r ^ (M + 1) := by
    induction M with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast
      ring
  have hrpow_nonneg : 0 ≤ r ^ M := pow_nonneg hr0 M
  have hrem : 0 ≤ ((M : ℝ) + 1) * r ^ M - (M : ℝ) * r ^ (M + 1) := by
    have hfac : ((M : ℝ) + 1) * r ^ M - (M : ℝ) * r ^ (M + 1) =
        r ^ M * ((M : ℝ) * (1 - r) + 1) := by ring
    rw [hfac]
    have h1 : 0 ≤ (M : ℝ) * (1 - r) + 1 := by positivity
    exact mul_nonneg hrpow_nonneg h1
  have hle : (1 - r) ^ 2 * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * r ^ k) ≤ 1 := by
    linarith
  exact (le_div_iff₀ (sq_pos_of_pos hpos)).mpr (by linarith)

/-- Exact BSC Bhattacharyya parameter `γ(p) = 2 √(p (1 - p))`. -/
noncomputable def bscBhattacharyya (p : ℝ) : ℝ :=
  2 * Real.sqrt (p * (1 - p))

/-- **Pairwise BSC Error-Event Bhattacharyya Bound (`bsc_pairwise_bhattacharyya_bound`):**
On a binary symmetric channel with crossover `0 < p < 1/2`, the exact pairwise probability
`∑_{j ≥ ⌈d/2⌉} C(d, j) p^j (1 - p)^{d - j}` of an error event at Hamming weight `d` is upper
bounded by `γ(p)^d = (2 √(p(1-p)))^d`. -/
theorem bsc_pairwise_bhattacharyya_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (d : ℕ) :
    (∑ j ∈ (Finset.range (d + 1)).filter (fun j => d ≤ 2 * j),
        (Nat.choose d j : ℝ) * p ^ j * (1 - p) ^ (d - j)) ≤
      (bscBhattacharyya p) ^ d := by
  have h1p : 0 < 1 - p := by linarith
  have hsq_pos : 0 < Real.sqrt (p * (1 - p)) := Real.sqrt_pos.mpr (mul_pos hp0 h1p)
  have hterm : ∀ j ∈ (Finset.range (d + 1)).filter (fun j => d ≤ 2 * j),
      (Nat.choose d j : ℝ) * p ^ j * (1 - p) ^ (d - j) ≤
        (Nat.choose d j : ℝ) * (Real.sqrt (p * (1 - p))) ^ d := by
    intro j hj
    have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have h2j : d ≤ 2 * j := (Finset.mem_filter.mp hj).2
    have hratio_le : p / (1 - p) ≤ 1 := (div_le_one h1p).mpr (by linarith)
    have hpow_le : p ^ (2 * j) * (1 - p) ^ (2 * (d - j)) ≤ (p * (1 - p)) ^ d := by
      have h2j_sub : 2 * j = d + (2 * j - d) := by omega
      have h2dj : 2 * (d - j) + (2 * j - d) = d := by omega
      have h1 : p ^ (2 * j) * (1 - p) ^ (2 * (d - j)) =
          p ^ d * (1 - p) ^ (2 * (d - j)) * p ^ (2 * j - d) := by
        conv_lhs => rw [h2j_sub, pow_add]
        ring
      have h2 : (p * (1 - p)) ^ d =
          p ^ d * (1 - p) ^ (2 * (d - j)) * (1 - p) ^ (2 * j - d) := by
        rw [mul_pow]
        conv_lhs => arg 2; rw [← h2dj, pow_add]
        ring
      rw [h1, h2]
      have hle_p : p ^ (2 * j - d) ≤ (1 - p) ^ (2 * j - d) :=
        pow_le_pow_left₀ hp0.le (by linarith) _
      exact mul_le_mul_of_nonneg_left hle_p (by positivity)
    have hsq_eq : (p ^ j * (1 - p) ^ (d - j)) ^ 2 ≤ ((Real.sqrt (p * (1 - p))) ^ d) ^ 2 := by
      calc
        (p ^ j * (1 - p) ^ (d - j)) ^ 2 = p ^ (2 * j) * (1 - p) ^ (2 * (d - j)) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm j 2, mul_comm (d - j) 2]
        _ ≤ (p * (1 - p)) ^ d := hpow_le
        _ = ((Real.sqrt (p * (1 - p))) ^ 2) ^ d := by
          rw [Real.sq_sqrt (mul_pos hp0 h1p).le]
        _ = ((Real.sqrt (p * (1 - p))) ^ d) ^ 2 := by
          rw [← pow_mul, ← pow_mul, mul_comm 2 d]
    have hle_abs : p ^ j * (1 - p) ^ (d - j) ≤ (Real.sqrt (p * (1 - p))) ^ d := by
      nlinarith [pow_nonneg hp0.le j, pow_nonneg h1p.le (d - j), pow_nonneg hsq_pos.le d]
    have hch : (0 : ℝ) ≤ (Nat.choose d j : ℝ) := Nat.cast_nonneg _
    calc
      (Nat.choose d j : ℝ) * p ^ j * (1 - p) ^ (d - j)
        = (Nat.choose d j : ℝ) * (p ^ j * (1 - p) ^ (d - j)) := by ring
      _ ≤ (Nat.choose d j : ℝ) * (Real.sqrt (p * (1 - p))) ^ d :=
        mul_le_mul_of_nonneg_left hle_abs hch
  calc
    (∑ j ∈ (Finset.range (d + 1)).filter (fun j => d ≤ 2 * j),
        (Nat.choose d j : ℝ) * p ^ j * (1 - p) ^ (d - j))
      ≤ ∑ j ∈ (Finset.range (d + 1)).filter (fun j => d ≤ 2 * j),
          (Nat.choose d j : ℝ) * (Real.sqrt (p * (1 - p))) ^ d :=
        Finset.sum_le_sum hterm
    _ ≤ ∑ j ∈ Finset.range (d + 1),
          (Nat.choose d j : ℝ) * (Real.sqrt (p * (1 - p))) ^ d :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          (fun _ _ _ => by positivity)
    _ = (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ)) * (Real.sqrt (p * (1 - p))) ^ d := by
        rw [Finset.sum_mul]
    _ = (2 : ℝ) ^ d * (Real.sqrt (p * (1 - p))) ^ d := by
        have hsum : (∑ j ∈ Finset.range (d + 1), (Nat.choose d j : ℝ)) = (2 : ℝ) ^ d := by
          exact_mod_cast Nat.sum_range_choose d
        rw [hsum]
    _ = (bscBhattacharyya p) ^ d := by
        unfold bscBhattacharyya
        rw [mul_pow]

/-- **Viterbi '67 Union Bound for `(7, 5)_8` over BSC (`viterbi67_bsc_union_bound`):**
For any BSC crossover probability `0 < p < 1/2` with Bhattacharyya parameter
`γ = 2 √(p (1 - p)) < 1/2` (equivalently `p (1 - p) < 1/16`), for EVERY truncation depth `M`:
1. The first-event error probability union bound satisfies
   `∑_{k < M} 2^k γ^{5 + k} ≤ γ^5 / (1 - 2 γ)`.
2. The information-bit error rate union bound satisfies
   `∑_{k < M} (k + 1) 2^k γ^{5 + k} ≤ γ^5 / (1 - 2 γ)^2`. -/
theorem viterbi67_bsc_union_bound {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hconv : bscBhattacharyya p < 1 / 2) (M : ℕ) :
    let γ := bscBhattacharyya p
    (∑ k ∈ Finset.range M, (2 : ℝ) ^ k * γ ^ (5 + k)) ≤ γ ^ 5 / (1 - 2 * γ) ∧
    (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * (2 : ℝ) ^ k * γ ^ (5 + k)) ≤
      γ ^ 5 / (1 - 2 * γ) ^ 2 := by
  intro γ
  have hγ0 : 0 ≤ γ := by unfold γ bscBhattacharyya; positivity
  have h2γ1 : 2 * γ < 1 := by linarith
  have hden : 1 - 2 * γ ≠ 0 := by linarith
  have hden_pos : 0 < 1 - 2 * γ := by linarith
  constructor
  · have hps := conv75_transfer_partial_sum γ 1 (by linarith) M
    simp only [one_pow, mul_one] at hps
    rw [hps]
    have hpow0 : 0 ≤ (2 * γ) ^ M := pow_nonneg (by linarith) M
    have hnum : γ ^ 5 * (1 - (2 * γ) ^ M) ≤ γ ^ 5 := by
      have hγ5 : 0 ≤ γ ^ 5 := pow_nonneg hγ0 5
      nlinarith
    exact div_le_div_of_nonneg_right hnum hden_pos.le
  · have hrewrite : ∀ k : ℕ, ((k : ℝ) + 1) * (2 : ℝ) ^ k * γ ^ (5 + k) =
        γ ^ 5 * (((k : ℝ) + 1) * (2 * γ) ^ k) := fun k => by
      rw [pow_add, mul_pow]; ring
    simp_rw [hrewrite, ← Finset.mul_sum]
    have hag := arith_geom_sum_le (r := 2 * γ) (by linarith) h2γ1 M
    calc
      γ ^ 5 * (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * (2 * γ) ^ k)
        ≤ γ ^ 5 * (1 / (1 - 2 * γ) ^ 2) :=
          mul_le_mul_of_nonneg_left hag (pow_nonneg hγ0 5)
      _ = γ ^ 5 / (1 - 2 * γ) ^ 2 := by ring

end Code75

/-! ## Section 4: Strict Deductions of HMM Viterbi, Posterior-Viterbi, & Convolutional Frameworks -/

section UpstreamDeductions

/-- A discrete-time Hidden Markov Model over finite state space `S` and observation alphabet `Y`. -/
structure HMM (S Y : Type*) where
  -- Initial state probability `π(s)`.
  initProb : S → ℝ
  -- State transition probability `A(s, s')`.
  transProb : S → S → ℝ
  -- Observation emission probability `B(s, y)`.
  emitProb : S → Y → ℝ

/-- Exact joint likelihood `π(s_0) · ∏_{t < T} A(s_t, s_{t+1}) · B(s_{t+1}, y_t)` along a state
sequence `path : Fin (T + 1) → S` starting at `s₀`. -/
def HMM.jointLikelihood {S Y : Type*} (M : HMM S Y) {T : ℕ}
    (obs : Fin T → Y) (s₀ : S) (u : Fin T → S) : ℝ :=
  M.initProb s₀ *
    ∏ t : Fin T,
      M.transProb ((Trellis.mk (fun (_ : S) (s' : S) => s')).stateAt s₀ u t.1 (Nat.le_of_lt t.2))
        (u t) *
      M.emitProb (u t) (obs t)

/-- Negative log-likelihood branch metric turning an HMM into an additive trellis MLSD instance. -/
noncomputable def HMM.negLogBranchCost {S Y : Type*} (M : HMM S Y) {T : ℕ}
    (obs : Fin T → Y) : Fin T → S → S → ℝ :=
  fun t s s' => -Real.log (M.transProb s s' * M.emitProb s' (obs t))

/-- **Strict Deduction of `atlas-lean` `HiddenMarkov.lean` Viterbi MAP Sequence Decoding
(`hmm_viterbi_deduction`):**
For any strictly positive HMM (`initProb, transProb, emitProb > 0`) and observation sequence `obs`,
maximizing the exact HMM joint likelihood over all `|S|^T` state sequences from `s₀` is strictly
equivalent to minimizing the additive trellis `pathCost` under `M.negLogBranchCost obs`, so
`viterbiFreeDecode` returns a global HMM MAP state trajectory. -/
theorem hmm_viterbi_deduction {S Y : Type*} [DecidableEq S] [Nonempty S]
    (M : HMM S Y) {T : ℕ} (obs : Fin T → Y) (s₀ : S)
    (states : List S) (hS : ∀ s : S, s ∈ states)
    (hinit : 0 < M.initProb s₀)
    (htrans : ∀ s s' : S, 0 < M.transProb s s')
    (hemit : ∀ s : S, ∀ t : Fin T, 0 < M.emitProb s (obs t)) :
    let tr : Trellis S S := ⟨fun _ s' => s'⟩
    ∃ (c : ℝ) (u : Fin T → S),
      tr.viterbiFreeDecode s₀ states states (M.negLogBranchCost obs) = some (c, u) ∧
      ∀ v : Fin T → S, M.jointLikelihood obs s₀ v ≤ M.jointLikelihood obs s₀ u := by
  intro tr
  obtain ⟨c, u, hdec, hcost, hmin⟩ :=
    viterbi67_forney73_global_mlsd_optimal tr s₀ states states hS hS (M.negLogBranchCost obs)
  refine ⟨c, u, hdec, fun v => ?_⟩
  have hpath_log : ∀ w : Fin T → S,
      -Real.log (M.jointLikelihood obs s₀ w) =
        -Real.log (M.initProb s₀) + tr.pathCost s₀ (M.negLogBranchCost obs) w := by
    intro w
    unfold HMM.jointLikelihood Trellis.pathCost HMM.negLogBranchCost
    have hprod_pos : ∀ t ∈ (Finset.univ : Finset (Fin T)),
        M.transProb (tr.stateAt s₀ w t.1 (Nat.le_of_lt t.2)) (w t) * M.emitProb (w t) (obs t) ≠ 0 :=
      fun t _ => ne_of_gt (mul_pos (htrans _ _) (hemit _ t))
    have hprod_pos' : 0 < ∏ t : Fin T,
        M.transProb (tr.stateAt s₀ w t.1 (Nat.le_of_lt t.2)) (w t) * M.emitProb (w t) (obs t) :=
      Finset.prod_pos fun t _ => mul_pos (htrans _ _) (hemit _ t)
    rw [Real.log_mul hinit.ne' hprod_pos'.ne', Real.log_prod hprod_pos]
    simp only [Finset.sum_neg_distrib]
    ring
  have hle_cost : tr.pathCost s₀ (M.negLogBranchCost obs) u ≤
      tr.pathCost s₀ (M.negLogBranchCost obs) v := hcost.symm ▸ hmin v
  have hlog_le : Real.log (M.jointLikelihood obs s₀ v) ≤ Real.log (M.jointLikelihood obs s₀ u) := by
    have hu := hpath_log u
    have hv := hpath_log v
    linarith
  have hpos_v : 0 < M.jointLikelihood obs s₀ v :=
    mul_pos hinit (Finset.prod_pos fun t _ => mul_pos (htrans _ _) (hemit _ t))
  have hpos_u : 0 < M.jointLikelihood obs s₀ u :=
    mul_pos hinit (Finset.prod_pos fun t _ => mul_pos (htrans _ _) (hemit _ t))
  exact (Real.log_le_log_iff hpos_v hpos_u).mp hlog_le

/-- **Strict Deduction of `atlas-lean` `PosteriorViterbi.lean` (`posterior_viterbi_deduction`):**
Given per-time-step state posterior probabilities `post : Fin T → S → ℝ` (`post t s > 0`),
maximizing the Posterior-Viterbi path product `∏_{t < T} post t (u t)` over all state paths `u`
is strictly equivalent to minimizing the additive trellis metric `-Real.log (post t s')` via
`viterbiFreeDecode`. -/
theorem posterior_viterbi_deduction {S : Type*} [DecidableEq S] [Nonempty S]
    {T : ℕ} (post : Fin T → S → ℝ) (hpos : ∀ t s, 0 < post t s)
    (s₀ : S) (states : List S) (hS : ∀ s : S, s ∈ states) :
    let tr : Trellis S S := ⟨fun _ s' => s'⟩
    let cost : Fin T → S → S → ℝ := fun t _ s' => -Real.log (post t s')
    ∃ (c : ℝ) (u : Fin T → S),
      tr.viterbiFreeDecode s₀ states states cost = some (c, u) ∧
      ∀ v : Fin T → S, (∏ t : Fin T, post t (v t)) ≤ ∏ t : Fin T, post t (u t) := by
  intro tr cost
  obtain ⟨c, u, hdec, hcost, hmin⟩ :=
    viterbi67_forney73_global_mlsd_optimal tr s₀ states states hS hS cost
  refine ⟨c, u, hdec, fun v => ?_⟩
  have hlog : ∀ w : Fin T → S,
      -Real.log (∏ t : Fin T, post t (w t)) = tr.pathCost s₀ cost w := by
    intro w
    unfold Trellis.pathCost cost
    rw [Real.log_prod (fun t _ => (hpos t (w t)).ne'), Finset.sum_neg_distrib]
  have hle_cost : tr.pathCost s₀ cost u ≤ tr.pathCost s₀ cost v := hcost.symm ▸ hmin v
  have hlog_le : Real.log (∏ t : Fin T, post t (v t)) ≤ Real.log (∏ t : Fin T, post t (u t)) := by
    linarith [hlog u, hlog v]
  exact (Real.log_le_log_iff
    (Finset.prod_pos fun t _ => hpos t (v t))
    (Finset.prod_pos fun t _ => hpos t (u t))).mp hlog_le

/-- **Module 1 Synthesis (`viterbi67_forney73_convolutional_mlsd_synthesis`):**
Unites Forney '73 survivor optimality, Viterbi '67 global Bellman DP MLSD optimality, exact
`d_free((7, 5)_8) = 5` with `2`-error correction, the closed-form `(7, 5)_8` transfer function
`T(D, N) = D^5 N / (1 - 2 D N)`, and the Viterbi '67 BSC Bhattacharyya union bounds. -/
theorem viterbi67_forney73_convolutional_mlsd_synthesis :
    (conv75.HasFreeDistanceAtLeast 5 ∧
      streamWeight (conv75.encode (zeroReg 2) conv75MinWitness) = 5) ∧
    (∀ (D N X₁ X₂ X₃ T : ℝ),
      X₁ = D ^ 2 * N + N * X₂ →
      X₂ = D * X₁ + D * X₃ →
      X₃ = D * N * X₁ + D * N * X₃ →
      T = D ^ 2 * X₂ →
      1 - 2 * D * N ≠ 0 →
      T = D ^ 5 * N / (1 - 2 * D * N)) ∧
    (∀ {p : ℝ}, 0 < p → p < 1 / 2 → bscBhattacharyya p < 1 / 2 → ∀ M : ℕ,
      let γ := bscBhattacharyya p
      (∑ k ∈ Finset.range M, (2 : ℝ) ^ k * γ ^ (5 + k)) ≤ γ ^ 5 / (1 - 2 * γ) ∧
      (∑ k ∈ Finset.range M, ((k : ℝ) + 1) * (2 : ℝ) ^ k * γ ^ (5 + k)) ≤
        γ ^ 5 / (1 - 2 * γ) ^ 2) :=
  ⟨⟨conv75_dfree_eq_five.1, conv75MinWitness_spec.2.2⟩,
   conv75_transfer_function_exact,
   fun hp0 hp1 hconv M => viterbi67_bsc_union_bound hp0 hp1 hconv M⟩

end UpstreamDeductions

end PNP.ForneyViterbiConvolutionalMLSDCore
