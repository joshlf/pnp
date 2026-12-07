/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Boolean Branching Programs, Time-Interval Segmentation, & Embedded Rectangles

This module establishes the deterministic Boolean (2-way) branching program model, normalization
compilers, time-interval segmentation, core/stem/checkpoint calculus, and combinatorial embedded
rectangles for Miklós Ajtai (*A Non-linear Time Lower Bound for Boolean Branching Programs*,
*Theory of Computing* 1(1):149–176, 2005, `doi:10.4086/toc.2005.v001a008`).

## Main Components

1. **Boolean Branching Programs & Normalization (`Section 1`):**
   - `BoolBP n`: deterministic 2-way branching programs on strictly Boolean inputs `Fin n → Bool`
     with finite state space `Fin size`, bounded execution length `length`, and sink outputs.
   - `IsVisible`, `IsUniformLength`, `IsReadK`, and exact equivalence-preserving compilers:
     `addVisibilityPass` (prepends an `n`-step pass accessing all `n` input bits, adding `+ n` to
     both `length` and `size`), `leveled_of_boolBP` (leveled unrolling to exact uniform length
     `T' ≥ length` with `size = (T' + 1) * B.size`), and `normalizeBoolBP` (producing a visible,
     uniform-length program of exact length `M * L`).
2. **Time-Interval Segmentation, Checkpoints, Cores, & Crossings (`Section 2`):**
   - Partitions `M * L` execution steps into `M` consecutive intervals of length `L`, recording
     boundary checkpoint tuples `checkpoints : Fin (M + 1) → Fin B.size` (with pigeonhole
     decomposition `traceClass_pigeonhole` into at most `B.size ^ (M + 1)` classes).
   - Defines `intervalVars`, `register`, `core`, `cross`, `varIntervals`, and `varDegree`, proving
     exact degree-sum bounds (`sum_varDegree_le`), visibility positivity (`varDegree_pos_of_visible`),
     and exact `varIntervals` characterizations of `core` and `cross`.
3. **Stems, Subcube Disjointness, Subpartition Density, & Embedded Rectangles (`Section 3`):**
   - Formalizes `override` and `stemEq`, proving Ajtai's stem-incompatibility lemma
     (`stem_incompatible_of_checkpoints_eq`, Lemma A2), pairwise disjointness of distinct stem
     subcubes (`stem_subcubes_disjoint`), and the strict degree-increment lemma
     (`degree_strict_inc_of_core_hit`) for core hits across disjoint interval sets.
   - Proves the pure-`Nat` subpartition density averaging lemma (`subpartition_density_bound`,
     generalizing Ajtai's Lemma A3) and simultaneous independent substitution invariance
     (`simultaneous_substitution_eval_eq`, Lemma A4), packaging monochromatic combinatorial
     embedded rectangles in `EmbeddedRect`.
-/

set_option autoImplicit false

namespace PNP.Ajtai05BooleanBPCore

open scoped BigOperators

/-! ## Section 1: Boolean Branching Programs & Normalization Compilers -/

/-- A Boolean input assignment on `n` binary variables. -/
abbrev Input (n : Nat) : Type := Fin n → Bool

/-- Advance a state-transition function for `t` steps from initial state `s`. -/
def stepFrom {n S : Nat} (isSink : Fin S → Bool) (var : Fin S → Fin n)
    (next : Fin S → Bool → Fin S) (x : Input n) (s : Fin S) : Nat → Fin S
  | 0 => s
  | t + 1 =>
      let cur := stepFrom isSink var next x s t
      if isSink cur then cur else next cur (x (var cur))

/-- A deterministic Boolean (2-way) branching program on `n` Boolean variables of size `size`
(number of states) and time/length bound `length`. Every input reaches a sink state within
`length` steps. -/
structure BoolBP (n : Nat) where
  -- Number of states (nodes) in the branching program.
  size : Nat
  -- Positivity of the state count (ensures a valid start state).
  size_pos : 0 < size
  -- Upper bound on the number of variable queries along any computation path.
  length : Nat
  -- Unique source (start) state.
  start : Fin size
  -- Indicator of whether a state is a sink (halting) state.
  isSink : Fin size → Bool
  -- Input variable queried at each non-sink state.
  var : Fin size → Fin n
  -- Deterministic transition function on Boolean bit values.
  next : Fin size → Bool → Fin size
  -- Output bit assigned to each sink state.
  out : Fin size → Bool
  -- Every input reaches a sink state within `length` steps.
  halts : ∀ x : Input n, isSink (stepFrom isSink var next x start length) = true

namespace BoolBP

/-- Single-step state transition of `B` on input `x` (sinks are absorbing). -/
def step {n : Nat} (B : BoolBP n) (x : Input n) (s : Fin B.size) : Fin B.size :=
  if B.isSink s then s else B.next s (x (B.var s))

/-- State visited by `B` on input `x` after `t` steps. -/
def stateAt {n : Nat} (B : BoolBP n) (x : Input n) (t : Nat) : Fin B.size :=
  stepFrom B.isSink B.var B.next x B.start t

/-- `stateAt` at time `0` is `B.start`. -/
@[simp] theorem stateAt_zero {n : Nat} (B : BoolBP n) (x : Input n) :
    B.stateAt x 0 = B.start := rfl

/-- `stateAt` recurrence at time `t + 1`. -/
@[simp] theorem stateAt_succ {n : Nat} (B : BoolBP n) (x : Input n) (t : Nat) :
    B.stateAt x (t + 1) = B.step x (B.stateAt x t) := rfl

/-- Once `B` enters a sink state at time `t`, it remains there for all later times `t + d`. -/
theorem stateAt_add_of_isSink {n : Nat} (B : BoolBP n) (x : Input n) {t : Nat}
    (hs : B.isSink (B.stateAt x t) = true) (d : Nat) :
    B.stateAt x (t + d) = B.stateAt x t := by
  induction d with
  | zero => rfl
  | succ d ih =>
      rw [← Nat.add_assoc, stateAt_succ, ih]
      unfold step
      rw [hs]
      rfl

/-- Boolean output produced by `B` on input `x`. -/
def eval {n : Nat} (B : BoolBP n) (x : Input n) : Bool :=
  B.out (B.stateAt x B.length)

/-- Predicate stating that `B` computes Boolean function `f` on all inputs. -/
def Computes {n : Nat} (B : BoolBP n) (f : Input n → Bool) : Prop :=
  ∀ x : Input n, B.eval x = f x

/-- Visibility predicate (Ajtai 2005, Section 5.1): on every input `x`, every input variable
`v : Fin n` is queried at some non-sink step `t < B.length`. -/
def IsVisible {n : Nat} (B : BoolBP n) : Prop :=
  ∀ (x : Input n) (v : Fin n),
    ∃ t < B.length, B.isSink (B.stateAt x t) = false ∧ B.var (B.stateAt x t) = v

/-- Uniform-length predicate (Ajtai 2005, Section 5.1): on every input `x`, every step
`t < B.length` is at a non-sink state, and halting occurs at time `B.length`. -/
def IsUniformLength {n : Nat} (B : BoolBP n) : Prop :=
  ∀ (x : Input n) (t : Nat), t < B.length → B.isSink (B.stateAt x t) = false

/-- Semantic read-`k` predicate: on every input `x`, each variable is queried at most `k` times. -/
def IsReadK {n : Nat} (B : BoolBP n) (k : Nat) : Prop :=
  ∀ (x : Input n) (v : Fin n),
    ((Finset.range B.length).filter
      (fun t => B.isSink (B.stateAt x t) = false ∧ B.var (B.stateAt x t) = v)).card ≤ k

/-- `eval` at any time `T ≥ B.length` agrees with `B.eval`. -/
theorem out_stateAt_ge {n : Nat} (B : BoolBP n) (x : Input n) {T : Nat} (hT : B.length ≤ T) :
    B.out (B.stateAt x T) = B.eval x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hT
  rw [B.stateAt_add_of_isSink x (B.halts x) d]
  rfl

private def visIsSink {n : Nat} (B : BoolBP n) (s : Fin (n + B.size)) : Bool :=
  if h : s.val < n then false else B.isSink ⟨s.val - n, by omega⟩

private def visVar {n : Nat} (B : BoolBP n) (s : Fin (n + B.size)) : Fin n :=
  if h : s.val < n then ⟨s.val, h⟩ else B.var ⟨s.val - n, by omega⟩

private def visNext {n : Nat} (B : BoolBP n) (s : Fin (n + B.size)) (b : Bool) :
    Fin (n + B.size) :=
  if h : s.val < n then
    if h1 : s.val + 1 < n then ⟨s.val + 1, by omega⟩
    else ⟨n + B.start.val, by have := B.start.isLt; omega⟩
  else
    ⟨n + (B.next ⟨s.val - n, by omega⟩ b).val,
      by have := (B.next ⟨s.val - n, by omega⟩ b).isLt; omega⟩

private def visStart {n : Nat} (B : BoolBP n) : Fin (n + B.size) :=
  if h : 0 < n then ⟨0, Nat.add_pos_right n B.size_pos⟩
  else ⟨n + B.start.val, by have := B.start.isLt; omega⟩

private theorem visStepFrom_prefix {n : Nat} (B : BoolBP n) (x : Input n) (t : Nat)
    (ht : t ≤ n) :
    stepFrom (visIsSink B) (visVar B) (visNext B) x (visStart B) t =
      if h : t < n then ⟨t, by omega⟩
      else ⟨n + B.start.val, by have := B.start.isLt; omega⟩ := by
  induction t with
  | zero =>
      simp only [stepFrom, visStart]
  | succ t ih =>
      have ht' : t < n := by omega
      have hih := ih (by omega)
      simp only [stepFrom, hih, ht', ↓reduceDIte]
      have hns : visIsSink B ⟨t, by omega⟩ = false := by
        unfold visIsSink
        simp only [ht', ↓reduceDIte]
      rw [hns]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold visNext
      simp only [ht', ↓reduceDIte]

private theorem visStepFrom_suffix {n : Nat} (B : BoolBP n) (x : Input n) (d : Nat) :
    stepFrom (visIsSink B) (visVar B) (visNext B) x (visStart B) (n + d) =
      ⟨n + (B.stateAt x d).val, by have := (B.stateAt x d).isLt; omega⟩ := by
  induction d with
  | zero =>
      rw [Nat.add_zero, visStepFrom_prefix B x n (Nat.le_refl n)]
      simp only [Nat.lt_irrefl, ↓reduceDIte, stateAt_zero]
  | succ d ih =>
      rw [← Nat.add_assoc]
      simp only [stepFrom, ih, stateAt_succ, step]
      have hge : ¬ (n + (B.stateAt x d).val < n) := by omega
      have hsub : n + (B.stateAt x d).val - n = (B.stateAt x d).val := Nat.add_sub_cancel_left _ _
      have hsink : visIsSink B ⟨n + (B.stateAt x d).val, by have := (B.stateAt x d).isLt; omega⟩ =
          B.isSink (B.stateAt x d) := by
        unfold visIsSink
        simp only [hge, ↓reduceDIte, hsub, Fin.eta]
      rw [hsink]
      by_cases hst : B.isSink (B.stateAt x d) = true
      · simp only [hst, ↓reduceIte]
      · have hst' : B.isSink (B.stateAt x d) = false := Bool.eq_false_iff.mpr hst
        simp only [hst', Bool.false_eq_true, ↓reduceIte]
        have hvar : visVar B ⟨n + (B.stateAt x d).val, by have := (B.stateAt x d).isLt; omega⟩ =
            B.var (B.stateAt x d) := by
          unfold visVar
          simp only [hge, ↓reduceDIte, hsub, Fin.eta]
        rw [hvar]
        unfold visNext
        simp only [hge, ↓reduceDIte, hsub, Fin.eta]

/-- Prepend an `n`-step linear visibility pass reading `x_0, ..., x_{n-1}` before executing `B`.
Increases `length` by `n` and `size` by `n` while preserving `eval` and guaranteeing `IsVisible`. -/
def addVisibilityPass {n : Nat} (B : BoolBP n) : BoolBP n where
  size := n + B.size
  size_pos := Nat.add_pos_right n B.size_pos
  length := n + B.length
  start := visStart B
  isSink := visIsSink B
  var := visVar B
  next := visNext B
  out s := if h : s.val < n then false else B.out ⟨s.val - n, by omega⟩
  halts x := by
    rw [visStepFrom_suffix B x B.length]
    unfold visIsSink
    have hge : ¬ (n + (B.stateAt x B.length).val < n) := by omega
    have hsub : n + (B.stateAt x B.length).val - n = (B.stateAt x B.length).val :=
      Nat.add_sub_cancel_left _ _
    simp only [hge, ↓reduceDIte, hsub, Fin.eta]
    exact B.halts x

/-- `addVisibilityPass` preserves the computed Boolean function identically. -/
theorem addVisibilityPass_eval {n : Nat} (B : BoolBP n) (x : Input n) :
    B.addVisibilityPass.eval x = B.eval x := by
  unfold eval addVisibilityPass stateAt
  dsimp only
  rw [visStepFrom_suffix B x B.length]
  have hge : ¬ (n + (B.stateAt x B.length).val < n) := by omega
  have hsub : n + (B.stateAt x B.length).val - n = (B.stateAt x B.length).val :=
    Nat.add_sub_cancel_left _ _
  simp only [hge, ↓reduceDIte, hsub, Fin.eta]
  rfl

/-- `addVisibilityPass` satisfies `IsVisible`. -/
theorem addVisibilityPass_isVisible {n : Nat} (B : BoolBP n) :
    B.addVisibilityPass.IsVisible := by
  intro x v
  have hlen : B.addVisibilityPass.length = n + B.length := rfl
  refine ⟨v.val, by omega, ?_, ?_⟩
  · change visIsSink B (stepFrom (visIsSink B) (visVar B) (visNext B) x (visStart B) v.val) = false
    rw [visStepFrom_prefix B x v.val (Nat.le_of_lt v.isLt)]
    simp only [v.isLt, ↓reduceDIte]
    unfold visIsSink
    simp only [v.isLt, ↓reduceDIte]
  · change visVar B (stepFrom (visIsSink B) (visVar B) (visNext B) x (visStart B) v.val) = v
    rw [visStepFrom_prefix B x v.val (Nat.le_of_lt v.isLt)]
    simp only [v.isLt, ↓reduceDIte]
    unfold visVar
    simp only [v.isLt, ↓reduceDIte, Fin.eta]

private def levIsSink {n : Nat} (B : BoolBP n) (T : Nat)
    (p : Fin ((T + 1) * B.size)) : Bool :=
  decide (p.val / B.size = T)

private def levVar {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (p : Fin ((T + 1) * B.size)) : Fin n :=
  let s : Fin B.size := ⟨p.val % B.size, Nat.mod_lt _ B.size_pos⟩
  if B.isSink s then ⟨0, hn⟩ else B.var s

private def levNext {n : Nat} (B : BoolBP n) (T : Nat)
    (p : Fin ((T + 1) * B.size)) (b : Bool) : Fin ((T + 1) * B.size) :=
  let lvl := p.val / B.size
  let s : Fin B.size := ⟨p.val % B.size, Nat.mod_lt _ B.size_pos⟩
  if h : lvl < T then
    let s' : Fin B.size := if B.isSink s then s else B.next s b
    ⟨(lvl + 1) * B.size + s'.val, by
      have hs' := s'.isLt
      have hmul : (lvl + 1) * B.size + B.size ≤ (T + 1) * B.size := by
        rw [← Nat.succ_mul]
        exact Nat.mul_le_mul_right B.size (Nat.succ_le_succ (Nat.succ_le_of_lt h))
      omega⟩
  else p

private theorem levStepFrom_eq {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (x : Input n) (t : Nat) (ht : t ≤ T) :
    stepFrom (levIsSink B T) (levVar hn B T) (levNext B T) x
      ⟨B.start.val, by
        have hst := B.start.isLt
        have h1 : B.size ≤ (T + 1) * B.size := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
        omega⟩ t =
      ⟨t * B.size + (B.stateAt x t).val, by
        have hs := (B.stateAt x t).isLt
        have hmul : t * B.size + B.size ≤ (T + 1) * B.size := by
          rw [← Nat.succ_mul]
          exact Nat.mul_le_mul_right B.size (Nat.succ_le_succ ht)
        omega⟩ := by
  induction t with
  | zero =>
      simp only [stepFrom, Nat.zero_mul, Nat.zero_add, stateAt_zero]
  | succ t ih =>
      have ht' : t < T := by omega
      have hih := ih (by omega)
      simp only [stepFrom, hih, stateAt_succ, step]
      have hsLt : (B.stateAt x t).val < B.size := (B.stateAt x t).isLt
      have hdiv : (t * B.size + (B.stateAt x t).val) / B.size = t := by
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.size_pos, Nat.div_eq_of_lt hsLt, Nat.zero_add]
      have hmod : (t * B.size + (B.stateAt x t).val) % B.size = (B.stateAt x t).val := by
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
      have hns : levIsSink B T ⟨t * B.size + (B.stateAt x t).val, by
          have hmul : t * B.size + B.size ≤ (T + 1) * B.size := by
            rw [← Nat.succ_mul]
            exact Nat.mul_le_mul_right B.size (Nat.succ_le_succ (Nat.le_of_lt ht'))
          omega⟩ = false := by
        unfold levIsSink
        dsimp only
        rw [hdiv]
        exact decide_eq_false (Nat.ne_of_lt ht')
      rw [hns]
      simp only [Bool.false_eq_true, ↓reduceIte]
      unfold levNext levVar
      dsimp only
      simp only [hdiv, hmod, ht', ↓reduceDIte, Fin.eta]
      by_cases hst : B.isSink (B.stateAt x t) = true
      · simp only [hst, ↓reduceIte]
      · have hst' : B.isSink (B.stateAt x t) = false := Bool.eq_false_iff.mpr hst
        simp only [hst', Bool.false_eq_true, ↓reduceIte]

/-- Leveled uniform-length compilation of a `BoolBP n` to any target length `T ≥ B.length`
(requires `0 < n` for dummy padding queries after halting). Produces a uniform-length branching
program of exact length `T` and size `(T + 1) * B.size`. -/
def leveled_of_boolBP {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat) (_hT : B.length ≤ T) :
    BoolBP n where
  size := (T + 1) * B.size
  size_pos := Nat.mul_pos (Nat.succ_pos T) B.size_pos
  length := T
  start := ⟨B.start.val, by
    have hst := B.start.isLt
    have h1 : B.size ≤ (T + 1) * B.size := Nat.le_mul_of_pos_left _ (Nat.succ_pos T)
    omega⟩
  isSink := levIsSink B T
  var := levVar hn B T
  next := levNext B T
  out p := B.out ⟨p.val % B.size, Nat.mod_lt _ B.size_pos⟩
  halts x := by
    rw [levStepFrom_eq hn B T x T (Nat.le_refl T)]
    unfold levIsSink
    dsimp only
    have hsLt : (B.stateAt x T).val < B.size := (B.stateAt x T).isLt
    have hdiv : (T * B.size + (B.stateAt x T).val) / B.size = T := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.size_pos, Nat.div_eq_of_lt hsLt, Nat.zero_add]
    rw [hdiv]
    exact decide_eq_true rfl

/-- `leveled_of_boolBP` preserves `eval`. -/
theorem leveled_of_boolBP_eval {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : B.length ≤ T) (x : Input n) :
    (B.leveled_of_boolBP hn T hT).eval x = B.eval x := by
  unfold eval leveled_of_boolBP stateAt
  dsimp only
  rw [levStepFrom_eq hn B T x T (Nat.le_refl T)]
  have hsLt : (B.stateAt x T).val < B.size := (B.stateAt x T).isLt
  have hmod : (T * B.size + (B.stateAt x T).val) % B.size = (B.stateAt x T).val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
  simp only [hmod, Fin.eta]
  exact B.out_stateAt_ge x hT

/-- `leveled_of_boolBP` is uniform-length (`IsUniformLength`). -/
theorem leveled_of_boolBP_isUniformLength {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : B.length ≤ T) :
    (B.leveled_of_boolBP hn T hT).IsUniformLength := by
  intro x t ht
  unfold leveled_of_boolBP stateAt
  dsimp only
  rw [levStepFrom_eq hn B T x t (Nat.le_of_lt ht)]
  unfold levIsSink
  dsimp only
  have hsLt : (B.stateAt x t).val < B.size := (B.stateAt x t).isLt
  have hdiv : (t * B.size + (B.stateAt x t).val) / B.size = t := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ B.size_pos, Nat.div_eq_of_lt hsLt, Nat.zero_add]
  rw [hdiv]
  exact decide_eq_false (Nat.ne_of_lt ht)

/-- `leveled_of_boolBP` preserves `IsVisible`. -/
theorem leveled_of_boolBP_isVisible {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : B.length ≤ T) (hvis : B.IsVisible) :
    (B.leveled_of_boolBP hn T hT).IsVisible := by
  intro x v
  obtain ⟨t, ht, hns, hvar⟩ := hvis x v
  refine ⟨t, Nat.lt_of_lt_of_le ht hT,
    B.leveled_of_boolBP_isUniformLength hn T hT x t (Nat.lt_of_lt_of_le ht hT), ?_⟩
  unfold leveled_of_boolBP stateAt
  dsimp only
  rw [levStepFrom_eq hn B T x t (Nat.le_of_lt (Nat.lt_of_lt_of_le ht hT))]
  unfold levVar
  dsimp only
  have hsLt : (B.stateAt x t).val < B.size := (B.stateAt x t).isLt
  have hmod : (t * B.size + (B.stateAt x t).val) % B.size = (B.stateAt x t).val := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsLt]
  simp only [hmod, Fin.eta, hns, Bool.false_eq_true, ↓reduceIte, hvar]

/-- Full Ajtai (2005, Section 5.1) normalization compiler: given any `BoolBP n` (`0 < n`) and
target length `T ≥ n + B.length`, produces an equivalent `BoolBP n` that is simultaneously
visible (`IsVisible`), uniform-length (`IsUniformLength`) of exact length `T`, and has size
`(T + 1) * (n + B.size)`. -/
def normalizeBoolBP {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) : BoolBP n :=
  B.addVisibilityPass.leveled_of_boolBP hn T hT

/-- `normalizeBoolBP` preserves `eval`. -/
theorem normalizeBoolBP_eval {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) (x : Input n) :
    (B.normalizeBoolBP hn T hT).eval x = B.eval x := by
  unfold normalizeBoolBP
  rw [leveled_of_boolBP_eval hn B.addVisibilityPass T hT x, addVisibilityPass_eval]

/-- `normalizeBoolBP` is visible. -/
theorem normalizeBoolBP_isVisible {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) :
    (B.normalizeBoolBP hn T hT).IsVisible :=
  leveled_of_boolBP_isVisible hn B.addVisibilityPass T hT B.addVisibilityPass_isVisible

/-- `normalizeBoolBP` is uniform-length. -/
theorem normalizeBoolBP_isUniformLength {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) :
    (B.normalizeBoolBP hn T hT).IsUniformLength :=
  leveled_of_boolBP_isUniformLength hn B.addVisibilityPass T hT

/-- Exact size formula of `normalizeBoolBP`. -/
@[simp] theorem normalizeBoolBP_size {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) :
    (B.normalizeBoolBP hn T hT).size = (T + 1) * (n + B.size) := rfl

/-- Exact length formula of `normalizeBoolBP`. -/
@[simp] theorem normalizeBoolBP_length {n : Nat} (hn : 0 < n) (B : BoolBP n) (T : Nat)
    (hT : n + B.length ≤ T) :
    (B.normalizeBoolBP hn T hT).length = T := rfl

end BoolBP

/-! ## Section 2: Time-Interval Segmentation, Checkpoints, Cores, & Crossings -/

/-- Boundary checkpoint state tuple recording `B.stateAt x (m * L)` at all `M + 1` epoch
boundaries `0, L, 2L, ..., M * L`. -/
def checkpoints {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) :
    Fin (M + 1) → Fin B.size :=
  fun m => B.stateAt x (m.val * L)

/-- Set of input variables queried during time interval `m : Fin M` (steps `m * L + j`, `j < L`). -/
def intervalVars {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) (m : Fin M) :
    Finset (Fin n) :=
  (Finset.univ : Finset (Fin L)).image (fun j => B.var (B.stateAt x (m.val * L + j.val)))

/-- Set of input variables accessed during at least one interval in `F ⊆ Fin M` on input `x`
(`register(F, x)` in Ajtai 2005, Section 5.1). -/
def register {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x : Input n) :
    Finset (Fin n) :=
  F.biUnion (intervalVars B M L x)

/-- Set of input variables accessed during `F` and never accessed outside `F` on input `x`
(`core(F, x)` in Ajtai 2005, Section 5.1). -/
def core {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x : Input n) :
    Finset (Fin n) :=
  register B M L F x \ register B M L Fᶜ x

/-- Crossing variable set: variables accessed in both `F₁` and `F₂` and never accessed outside
`F₁ ∪ F₂` on input `x`. -/
def cross {n : Nat} (B : BoolBP n) (M L : Nat) (F₁ F₂ : Finset (Fin M)) (x : Input n) :
    Finset (Fin n) :=
  (register B M L F₁ x ∩ register B M L F₂ x) \ register B M L (F₁ ∪ F₂)ᶜ x

/-- Set of interval indices `m : Fin M` during which variable `v` is accessed on input `x`. -/
def varIntervals {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) (v : Fin n) :
    Finset (Fin M) :=
  Finset.univ.filter (fun m => v ∈ intervalVars B M L x m)

/-- Number of distinct intervals accessing variable `v` on input `x`. -/
def varDegree {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) (v : Fin n) : Nat :=
  (varIntervals B M L x v).card

/-- Each interval of length `L` queries at most `L` distinct variables. -/
theorem intervalVars_card_le {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) (m : Fin M) :
    (intervalVars B M L x m).card ≤ L := by
  unfold intervalVars
  calc
    ((Finset.univ : Finset (Fin L)).image _).card ≤ (Finset.univ : Finset (Fin L)).card :=
      Finset.card_image_le
    _ = L := by simp

/-- Exact double-counting identity: the sum of `varDegree` over all variables equals the sum of
`intervalVars` sizes across all `M` intervals. -/
theorem sum_varDegree_eq_sum_intervalVars {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) :
    (∑ v : Fin n, varDegree B M L x v) = ∑ m : Fin M, (intervalVars B M L x m).card := by
  have h1 : ∀ v : Fin n, varDegree B M L x v =
      ∑ m : Fin M, if v ∈ intervalVars B M L x m then 1 else 0 := by
    intro v
    unfold varDegree varIntervals
    rw [Finset.card_filter]
  have h2 : ∀ m : Fin M, (intervalVars B M L x m).card =
      ∑ v : Fin n, if v ∈ intervalVars B M L x m then 1 else 0 := by
    intro m
    rw [← Finset.card_filter]
    congr 1
    ext v
    simp
  simp_rw [h1, h2]
  exact Finset.sum_comm

/-- Total query-interval degree across all `n` variables is at most `M * L`. -/
theorem sum_varDegree_le {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n) :
    (∑ v : Fin n, varDegree B M L x v) ≤ M * L := by
  rw [sum_varDegree_eq_sum_intervalVars]
  calc
    ∑ m : Fin M, (intervalVars B M L x m).card ≤ ∑ _m : Fin M, L :=
      Finset.sum_le_sum fun m _ => intervalVars_card_le B M L x m
    _ = M * L := by simp

/-- Membership characterization for `register`. -/
theorem mem_register_iff {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M))
    (x : Input n) (v : Fin n) :
    v ∈ register B M L F x ↔ ∃ m ∈ F, v ∈ intervalVars B M L x m :=
  Finset.mem_biUnion

/-- Membership characterization for `varIntervals`. -/
theorem mem_varIntervals_iff {n : Nat} (B : BoolBP n) (M L : Nat) (x : Input n)
    (v : Fin n) (m : Fin M) :
    m ∈ varIntervals B M L x v ↔ v ∈ intervalVars B M L x m := by
  simp [varIntervals]

/-- On a visible program of exact length `M * L` (`0 < L`), every variable is accessed in at least
one interval (`(varIntervals B M L x v).Nonempty`). -/
theorem varIntervals_nonempty_of_visible {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible) (x : Input n) (v : Fin n) :
    (varIntervals B M L x v).Nonempty := by
  obtain ⟨t, ht, _, hvar⟩ := hvis x v
  rw [hlen] at ht
  have hm : t / L < M := (Nat.div_lt_iff_lt_mul hL).mpr ht
  refine ⟨⟨t / L, hm⟩, ?_⟩
  rw [mem_varIntervals_iff]
  unfold intervalVars
  refine Finset.mem_image.mpr ⟨⟨t % L, Nat.mod_lt t hL⟩, Finset.mem_univ _, ?_⟩
  have hdiv : t / L * L + t % L = t := by
    rw [Nat.mul_comm]
    exact Nat.div_add_mod t L
  rw [hdiv, hvar]

/-- Visibility implies every variable has `1 ≤ varDegree B M L x v`. -/
theorem varDegree_pos_of_visible {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible) (x : Input n) (v : Fin n) :
    1 ≤ varDegree B M L x v :=
  Finset.card_pos.mpr (varIntervals_nonempty_of_visible B M L hL hlen hvis x v)

/-- On a visible program, `v ∈ core B M L F x` if and only if every interval accessing `v` lies
in `F`. -/
theorem mem_core_iff_varIntervals_subset {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (F : Finset (Fin M)) (x : Input n) (v : Fin n) :
    v ∈ core B M L F x ↔ varIntervals B M L x v ⊆ F := by
  constructor
  · intro hv m hm
    rw [core, Finset.mem_sdiff] at hv
    rw [mem_varIntervals_iff] at hm
    by_contra hnot
    exact hv.2 ((mem_register_iff B M L Fᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hnot, hm⟩)
  · intro hsub
    rw [core, Finset.mem_sdiff]
    constructor
    · obtain ⟨m, hm⟩ := varIntervals_nonempty_of_visible B M L hL hlen hvis x v
      exact (mem_register_iff B M L F x v).mpr ⟨m, hsub hm, (mem_varIntervals_iff _ _ _ _ _ _).mp hm⟩
    · intro hmem
      obtain ⟨m, hmF, hv⟩ := (mem_register_iff B M L Fᶜ x v).mp hmem
      have hmIn : m ∈ F := hsub ((mem_varIntervals_iff _ _ _ _ _ _).mpr hv)
      exact (Finset.mem_compl.mp hmF) hmIn

/-- For disjoint `F₁, F₂`, `v ∈ cross B M L F₁ F₂ x` if and only if `varIntervals` lies inside
`F₁ ∪ F₂` and intersects both `F₁` and `F₂`. -/
theorem mem_cross_iff_varIntervals {n : Nat} (B : BoolBP n) (M L : Nat)
    (F₁ F₂ : Finset (Fin M)) (hdisj : Disjoint F₁ F₂) (x : Input n) (v : Fin n) :
    v ∈ cross B M L F₁ F₂ x ↔
      varIntervals B M L x v ⊆ F₁ ∪ F₂ ∧
      ¬ (varIntervals B M L x v ⊆ F₁) ∧
      ¬ (varIntervals B M L x v ⊆ F₂) := by
  constructor
  · intro hv
    rw [cross, Finset.mem_sdiff, Finset.mem_inter] at hv
    obtain ⟨⟨hv1, hv2⟩, hv0⟩ := hv
    obtain ⟨m1, hm1, hvm1⟩ := (mem_register_iff B M L F₁ x v).mp hv1
    obtain ⟨m2, hm2, hvm2⟩ := (mem_register_iff B M L F₂ x v).mp hv2
    refine ⟨?_, ?_, ?_⟩
    · intro m hm
      rw [mem_varIntervals_iff] at hm
      by_contra hnot
      exact hv0 ((mem_register_iff B M L (F₁ ∪ F₂)ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hnot, hm⟩)
    · intro hsub
      have h2in1 : m2 ∈ F₁ := hsub ((mem_varIntervals_iff _ _ _ _ _ _).mpr hvm2)
      exact Finset.disjoint_left.mp hdisj h2in1 hm2
    · intro hsub
      have h1in2 : m1 ∈ F₂ := hsub ((mem_varIntervals_iff _ _ _ _ _ _).mpr hvm1)
      exact Finset.disjoint_left.mp hdisj hm1 h1in2
  · rintro ⟨hsub, hnot1, hnot2⟩
    rw [cross, Finset.mem_sdiff, Finset.mem_inter]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have hex : ∃ m ∈ varIntervals B M L x v, m ∉ F₂ := by
        by_contra hall
        push Not at hall
        exact hnot2 hall
      obtain ⟨m, hm, hmNot2⟩ := hex
      have hm1 : m ∈ F₁ := by
        rcases Finset.mem_union.mp (hsub hm) with h1 | h2
        · exact h1
        · exact False.elim (hmNot2 h2)
      exact (mem_register_iff B M L F₁ x v).mpr ⟨m, hm1, (mem_varIntervals_iff _ _ _ _ _ _).mp hm⟩
    · have hex : ∃ m ∈ varIntervals B M L x v, m ∉ F₁ := by
        by_contra hall
        push Not at hall
        exact hnot1 hall
      obtain ⟨m, hm, hmNot1⟩ := hex
      have hm2 : m ∈ F₂ := by
        rcases Finset.mem_union.mp (hsub hm) with h1 | h2
        · exact False.elim (hmNot1 h1)
        · exact h2
      exact (mem_register_iff B M L F₂ x v).mpr ⟨m, hm2, (mem_varIntervals_iff _ _ _ _ _ _).mp hm⟩
    · intro hmem
      obtain ⟨m, hmC, hvm⟩ := (mem_register_iff B M L (F₁ ∪ F₂)ᶜ x v).mp hmem
      exact (Finset.mem_compl.mp hmC) (hsub ((mem_varIntervals_iff _ _ _ _ _ _).mpr hvm))

/-- Cores of disjoint interval sets are disjoint. -/
theorem core_disjoint_of_disjoint {n : Nat} (B : BoolBP n) (M L : Nat)
    {F₁ F₂ : Finset (Fin M)} (hdisj : Disjoint F₁ F₂) (x : Input n) :
    Disjoint (core B M L F₁ x) (core B M L F₂ x) := by
  rw [Finset.disjoint_left]
  intro v hv1 hv2
  rw [core, Finset.mem_sdiff] at hv1 hv2
  obtain ⟨m, hm2, hvm⟩ := (mem_register_iff B M L F₂ x v).mp hv2.1
  have hmNot1 : m ∉ F₁ := Finset.disjoint_right.mp hdisj hm2
  exact hv1.2 ((mem_register_iff B M L F₁ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hmNot1, hvm⟩)

/-- `cross B M L F₁ F₂ x` is disjoint from `core B M L F₁ x`. -/
theorem cross_disjoint_core_left {n : Nat} (B : BoolBP n) (M L : Nat)
    {F₁ F₂ : Finset (Fin M)} (hdisj : Disjoint F₁ F₂) (x : Input n) :
    Disjoint (cross B M L F₁ F₂ x) (core B M L F₁ x) := by
  rw [Finset.disjoint_left]
  intro v hvc hv1
  rw [cross, Finset.mem_sdiff, Finset.mem_inter] at hvc
  rw [core, Finset.mem_sdiff] at hv1
  obtain ⟨m, hm2, hvm⟩ := (mem_register_iff B M L F₂ x v).mp hvc.1.2
  have hmNot1 : m ∉ F₁ := Finset.disjoint_right.mp hdisj hm2
  exact hv1.2 ((mem_register_iff B M L F₁ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hmNot1, hvm⟩)

/-- `cross B M L F₁ F₂ x` is disjoint from `core B M L F₂ x`. -/
theorem cross_disjoint_core_right {n : Nat} (B : BoolBP n) (M L : Nat)
    {F₁ F₂ : Finset (Fin M)} (hdisj : Disjoint F₁ F₂) (x : Input n) :
    Disjoint (cross B M L F₁ F₂ x) (core B M L F₂ x) := by
  rw [Finset.disjoint_left]
  intro v hvc hv2
  rw [cross, Finset.mem_sdiff, Finset.mem_inter] at hvc
  rw [core, Finset.mem_sdiff] at hv2
  obtain ⟨m, hm1, hvm⟩ := (mem_register_iff B M L F₁ x v).mp hvc.1.1
  have hmNot2 : m ∉ F₂ := Finset.disjoint_left.mp hdisj hm1
  exact hv2.2 ((mem_register_iff B M L F₂ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hmNot2, hvm⟩)

/-- Pigeonhole state-sequence decomposition: for any input set `G`, there exists a checkpoint
state tuple `σ : Fin (M + 1) → Fin B.size` whose trace class captures at least
`G.card / B.size ^ (M + 1)` inputs. -/
theorem traceClass_pigeonhole {n : Nat} (B : BoolBP n) (M L : Nat) (G : Finset (Input n)) :
    ∃ σ : Fin (M + 1) → Fin B.size,
      G.card ≤ (G.filter (fun x => checkpoints B M L x = σ)).card * B.size ^ (M + 1) := by
  classical
  have hsum : G.card =
      ∑ σ : Fin (M + 1) → Fin B.size, (G.filter (fun x => checkpoints B M L x = σ)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp
    · intro σ₁ _ σ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (hx1.2.symm.trans hx2.2)
  have hcard : Fintype.card (Fin (M + 1) → Fin B.size) = B.size ^ (M + 1) := by
    simp
  have hne : (Finset.univ : Finset (Fin (M + 1) → Fin B.size)).Nonempty := by
    refine ⟨fun _ => B.start, Finset.mem_univ _⟩
  obtain ⟨σ, _, hmax⟩ := Finset.exists_max_image Finset.univ
    (fun σ => (G.filter (fun x => checkpoints B M L x = σ)).card) hne
  refine ⟨σ, ?_⟩
  calc
    G.card = ∑ τ : Fin (M + 1) → Fin B.size,
        (G.filter (fun x => checkpoints B M L x = τ)).card := hsum
    _ ≤ ∑ _τ : Fin (M + 1) → Fin B.size,
        (G.filter (fun x => checkpoints B M L x = σ)).card :=
      Finset.sum_le_sum fun τ _ => hmax τ (Finset.mem_univ τ)
    _ = (G.filter (fun x => checkpoints B M L x = σ)).card * B.size ^ (M + 1) := by
      simp [Nat.mul_comm]

/-! ## Section 3: Stems, Ajtai's Lemmas A2–A4, & Monochromatic Embedded Rectangles -/

/-- Override input `x` on coordinate set `W` using partial assignment `η : W → Bool`. -/
def override {n : Nat} (x : Input n) (W : Finset (Fin n)) (η : W → Bool) : Input n :=
  fun v => if h : v ∈ W then η ⟨v, h⟩ else x v

/-- `override` returns `η ⟨v, hv⟩` on `v ∈ W`. -/
@[simp] theorem override_mem {n : Nat} (x : Input n) (W : Finset (Fin n)) (η : W → Bool)
    {v : Fin n} (hv : v ∈ W) :
    override x W η v = η ⟨v, hv⟩ := by
  unfold override
  simp only [hv, ↓reduceDIte]

/-- `override` leaves coordinates `v ∉ W` unchanged. -/
@[simp] theorem override_not_mem {n : Nat} (x : Input n) (W : Finset (Fin n)) (η : W → Bool)
    {v : Fin n} (hv : v ∉ W) :
    override x W η v = x v := by
  unfold override
  simp only [hv, ↓reduceDIte]

/-- Stem equivalence: two inputs have the same `F`-core and agree on all coordinates outside the
`F`-core (corresponding to `stem(F, x) = stem(F, y)` in Ajtai 2005, Section 5.1). -/
def stemEq {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x y : Input n) : Prop :=
  core B M L F x = core B M L F y ∧ ∀ v : Fin n, v ∉ core B M L F x → x v = y v

/-- `stemEq` is reflexive. -/
theorem stemEq_refl {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x : Input n) :
    stemEq B M L F x x :=
  ⟨rfl, fun _ _ => rfl⟩

/-- `stemEq` is symmetric. -/
theorem stemEq_symm {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M))
    {x y : Input n} (h : stemEq B M L F x y) :
    stemEq B M L F y x :=
  ⟨h.1.symm, fun v hv => (h.2 v (by rwa [h.1])).symm⟩

/-- `stemEq` is transitive. -/
theorem stemEq_trans {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M))
    {x y z : Input n} (h1 : stemEq B M L F x y) (h2 : stemEq B M L F y z) :
    stemEq B M L F x z :=
  ⟨h1.1.trans h2.1, fun v hv => (h1.2 v hv).trans (h2.2 v (by rwa [← h1.1]))⟩

/-- Interval trace agreement lemma: if `x` and `y` start interval `m` at the same state and agree
on every variable queried by `x` during interval `m`, then they visit identical states throughout
interval `m` (including the exit boundary `m * L + L`) and query the exact same variable set. -/
theorem interval_trace_eq_of_agree {n : Nat} (B : BoolBP n) (M L : Nat)
    (x y : Input n) (m : Fin M)
    (hstart : B.stateAt x (m.val * L) = B.stateAt y (m.val * L))
    (hagree : ∀ v ∈ intervalVars B M L x m, x v = y v) :
    (∀ j ≤ L, B.stateAt x (m.val * L + j) = B.stateAt y (m.val * L + j)) ∧
      intervalVars B M L x m = intervalVars B M L y m := by
  have hst : ∀ j ≤ L, B.stateAt x (m.val * L + j) = B.stateAt y (m.val * L + j) := by
    intro j hj
    induction j with
    | zero => simpa using hstart
    | succ j ih =>
        have hjlt : j < L := by omega
        have hprev := ih (Nat.le_of_lt hjlt)
        rw [← Nat.add_assoc, BoolBP.stateAt_succ, BoolBP.stateAt_succ, hprev]
        unfold BoolBP.step
        rw [← hprev]
        have hmem : B.var (B.stateAt x (m.val * L + j)) ∈ intervalVars B M L x m := by
          unfold intervalVars
          exact Finset.mem_image.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, rfl⟩
        rw [hagree _ hmem]
  refine ⟨hst, ?_⟩
  unfold intervalVars
  ext v
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨j, rfl⟩
  · exact ⟨j, by rw [hst j.val (Nat.le_of_lt j.isLt)]⟩
  · exact ⟨j, by rw [hst j.val (Nat.le_of_lt j.isLt)]⟩

/-- **Ajtai's Stem-Incompatibility Lemma (Ajtai 2005, Lemma A2):**
Suppose `B` is visible with length `M * L` (`0 < L`) and `x, y` share the same boundary
checkpoints. If `x` and `y` agree on the intersection of their `F`-stem domains
(`v ∉ core F x ∧ v ∉ core F y → x v = y v`), then `x` and `y` follow identical traces on every
interval `m ∉ F`, query identical variable sets outside `F`, and have equal `F`-stems. -/
theorem stem_incompatible_of_checkpoints_eq {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (F : Finset (Fin M)) {x y : Input n}
    (hcp : checkpoints B M L x = checkpoints B M L y)
    (hcompat : ∀ v : Fin n, v ∉ core B M L F x → v ∉ core B M L F y → x v = y v) :
    (∀ m : Fin M, m ∉ F →
      (∀ j ≤ L, B.stateAt x (m.val * L + j) = B.stateAt y (m.val * L + j)) ∧
      intervalVars B M L x m = intervalVars B M L y m) ∧
    stemEq B M L F x y := by
  have hout : ∀ m : Fin M, m ∉ F →
      (∀ j ≤ L, B.stateAt x (m.val * L + j) = B.stateAt y (m.val * L + j)) ∧
      intervalVars B M L x m = intervalVars B M L y m := by
    intro m hm
    have hstart : B.stateAt x (m.val * L) = B.stateAt y (m.val * L) := by
      have h0 := congrFun hcp ⟨m.val, Nat.lt_succ_of_lt m.isLt⟩
      exact h0
    have hst : ∀ j ≤ L, B.stateAt x (m.val * L + j) = B.stateAt y (m.val * L + j) := by
      intro j hj
      induction j with
      | zero => simpa using hstart
      | succ j ih =>
          have hjlt : j < L := by omega
          have hprev := ih (Nat.le_of_lt hjlt)
          rw [← Nat.add_assoc, BoolBP.stateAt_succ, BoolBP.stateAt_succ, ← hprev]
          unfold BoolBP.step
          set v := B.var (B.stateAt x (m.val * L + j))
          have hvx : v ∈ intervalVars B M L x m := by
            unfold intervalVars
            exact Finset.mem_image.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, rfl⟩
          have hvy : v ∈ intervalVars B M L y m := by
            unfold intervalVars
            exact Finset.mem_image.mpr ⟨⟨j, hjlt⟩, Finset.mem_univ _, by rw [← hprev]⟩
          have hnx : v ∉ core B M L F x := by
            intro hc
            have hsub := (mem_core_iff_varIntervals_subset B M L hL hlen hvis F x v).mp hc
            exact hm (hsub ((mem_varIntervals_iff B M L x v m).mpr hvx))
          have hny : v ∉ core B M L F y := by
            intro hc
            have hsub := (mem_core_iff_varIntervals_subset B M L hL hlen hvis F y v).mp hc
            exact hm (hsub ((mem_varIntervals_iff B M L y v m).mpr hvy))
          rw [hcompat v hnx hny]
    refine ⟨hst, ?_⟩
    unfold intervalVars
    ext v
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor <;> rintro ⟨j, rfl⟩
    · exact ⟨j, by rw [hst j.val (Nat.le_of_lt j.isLt)]⟩
    · exact ⟨j, by rw [hst j.val (Nat.le_of_lt j.isLt)]⟩
  have hcore : core B M L F x = core B M L F y := by
    ext v
    rw [mem_core_iff_varIntervals_subset B M L hL hlen hvis F x v,
        mem_core_iff_varIntervals_subset B M L hL hlen hvis F y v]
    constructor
    · intro hsub m hm
      by_contra hnot
      have heq := (hout m hnot).2
      rw [mem_varIntervals_iff, ← heq, ← mem_varIntervals_iff] at hm
      exact hnot (hsub hm)
    · intro hsub m hm
      by_contra hnot
      have heq := (hout m hnot).2
      rw [mem_varIntervals_iff, heq, ← mem_varIntervals_iff] at hm
      exact hnot (hsub hm)
  refine ⟨hout, hcore, fun v hv => hcompat v hv (by rwa [← hcore])⟩

/-- Subcube of all inputs extending `x` outside `core B M L F x`. -/
def stemSubcube {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x : Input n) :
    Finset (Input n) :=
  Finset.univ.filter (fun z => ∀ v : Fin n, v ∉ core B M L F x → z v = x v)

/-- The stem subcube of `x` has exact cardinality `2 ^ (core B M L F x).card`. -/
theorem stemSubcube_card {n : Nat} (B : BoolBP n) (M L : Nat) (F : Finset (Fin M)) (x : Input n) :
    (stemSubcube B M L F x).card = 2 ^ (core B M L F x).card := by
  classical
  let W := core B M L F x
  let f : (W → Bool) → Input n := override x W
  have hinj : Function.Injective f := by
    intro η₁ η₂ h
    funext ⟨v, hv⟩
    have hv' := congrFun h v
    simpa [f, override, hv] using hv'
  have himg : (Finset.univ : Finset (W → Bool)).image f = stemSubcube B M L F x := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, stemSubcube, Finset.mem_filter]
    constructor
    · rintro ⟨η, rfl⟩ v hv
      exact override_not_mem x W η hv
    · intro hz
      refine ⟨fun ⟨v, _⟩ => z v, ?_⟩
      funext v
      by_cases hv : v ∈ W
      · simp [f, hv]
      · simp [f, hv, hz v hv]
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_coe]

/-- Distinct `F`-stems inside a single checkpoint class have pairwise disjoint stem subcubes. -/
theorem stem_subcubes_disjoint {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    (F : Finset (Fin M)) {x y : Input n}
    (hcp : checkpoints B M L x = checkpoints B M L y)
    (hne : ¬ stemEq B M L F x y) :
    Disjoint (stemSubcube B M L F x) (stemSubcube B M L F y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  simp only [stemSubcube, Finset.mem_filter, Finset.mem_univ, true_and] at hzx hzy
  have hcompat : ∀ v : Fin n, v ∉ core B M L F x → v ∉ core B M L F y → x v = y v :=
    fun v hnx hny => (hzx v hnx).symm.trans (hzy v hny)
  exact hne (stem_incompatible_of_checkpoints_eq B M L hL hlen hvis F hcp hcompat).2

/-- **Strict Degree-Increment Lemma for Cross-Core Hits:**
If `x` and `y` share checkpoints and `F₁`-stems, `F₁` and `F₂` are disjoint, and a variable
`v ∈ core F₂ x` is accessed in `F₁` on `y`, then on `y`:
1. `v ∈ cross F₁ F₂ y`, and
2. `varDegree B M L x v + 1 ≤ varDegree B M L y v` (strict degree jump!). -/
theorem degree_strict_inc_of_core_hit {n : Nat} (B : BoolBP n) (M L : Nat)
    (hL : 0 < L) (hlen : B.length = M * L) (hvis : B.IsVisible)
    {F₁ F₂ : Finset (Fin M)} (hdisj : Disjoint F₁ F₂)
    {x y : Input n}
    (hcp : checkpoints B M L x = checkpoints B M L y)
    (hstem : stemEq B M L F₁ x y)
    {v : Fin n} (hv2 : v ∈ core B M L F₂ x) (hv1y : v ∈ register B M L F₁ y) :
    v ∈ cross B M L F₁ F₂ y ∧ varDegree B M L x v + 1 ≤ varDegree B M L y v := by
  have hcompat : ∀ w : Fin n, w ∉ core B M L F₁ x → w ∉ core B M L F₁ y → x w = y w :=
    fun w hnx _ => hstem.2 w hnx
  have hout := (stem_incompatible_of_checkpoints_eq B M L hL hlen hvis F₁ hcp hcompat).1
  have hsub2x : varIntervals B M L x v ⊆ F₂ :=
    (mem_core_iff_varIntervals_subset B M L hL hlen hvis F₂ x v).mp hv2
  have hsub_xy : varIntervals B M L x v ⊆ varIntervals B M L y v := by
    intro m hm
    have hm2 : m ∈ F₂ := hsub2x hm
    have hmNot1 : m ∉ F₁ := Finset.disjoint_right.mp hdisj hm2
    rw [mem_varIntervals_iff] at hm ⊢
    rwa [← (hout m hmNot1).2]
  obtain ⟨m1, hm1F1, hvm1⟩ := (mem_register_iff B M L F₁ y v).mp hv1y
  have hm1_in_y : m1 ∈ varIntervals B M L y v := (mem_varIntervals_iff B M L y v m1).mpr hvm1
  have hm1_not_x : m1 ∉ varIntervals B M L x v := fun hm1x =>
    Finset.disjoint_left.mp hdisj hm1F1 (hsub2x hm1x)
  have hssub : varIntervals B M L x v ⊂ varIntervals B M L y v :=
    Finset.ssubset_iff_subset_ne.mpr ⟨hsub_xy, fun heq => hm1_not_x (heq ▸ hm1_in_y)⟩
  have hdeg : varDegree B M L x v + 1 ≤ varDegree B M L y v :=
    Finset.card_lt_card hssub
  refine ⟨?_, hdeg⟩
  rw [mem_cross_iff_varIntervals B M L F₁ F₂ hdisj y v]
  refine ⟨?_, ?_, ?_⟩
  · intro m hm
    by_cases hm1 : m ∈ F₁
    · exact Finset.mem_union_left F₂ hm1
    · rw [mem_varIntervals_iff, ← (hout m hm1).2, ← mem_varIntervals_iff] at hm
      exact Finset.mem_union_right F₁ (hsub2x hm)
  · intro hsub1
    obtain ⟨m2, hm2x⟩ := varIntervals_nonempty_of_visible B M L hL hlen hvis x v
    exact Finset.disjoint_left.mp hdisj (hsub1 (hsub_xy hm2x)) (hsub2x hm2x)
  · intro hsub2
    exact Finset.disjoint_left.mp hdisj hm1F1 (hsub2 hm1_in_y)

/-- **Pure-`Nat` Subpartition Density Averaging Lemma (generalizing Ajtai 2005, Lemma A3):**
Let `H : Finset α` be partitioned by a coarse key `k₁ : α → β₁` whose ambient fiber sets
`W : β₁ → Finset γ` are pairwise disjoint inside `U : Finset γ`, and further refined by a secondary
key `k₂ : α → β₂` taking at most `K` distinct values on each `k₁`-fiber. Then for every `t > 0`,
the set of `x ∈ H` whose `(k₁, k₂)`-fiber has density `< H.card / (t * K * U.card)` inside
`W (k₁ x)` has size at most `H.card / t` (strictly `< H.card` when `t ≥ 1` and `0 < H.card`,
stated in exact multiplication form). -/
theorem subpartition_density_bound {α β₁ β₂ γ : Type*}
    [DecidableEq α] [DecidableEq β₁] [DecidableEq β₂] [DecidableEq γ]
    (H : Finset α) (U : Finset γ)
    (k₁ : α → β₁) (k₂ : α → β₂) (W : β₁ → Finset γ) (K t : Nat)
    (hW_sub : ∀ x ∈ H, W (k₁ x) ⊆ U)
    (hW_disj : ∀ x ∈ H, ∀ y ∈ H, k₁ x ≠ k₁ y → Disjoint (W (k₁ x)) (W (k₁ y)))
    (hK : ∀ b₁ ∈ H.image k₁, ((H.filter (fun x => k₁ x = b₁)).image k₂).card ≤ K) :
    t * (H.filter (fun x =>
        t * K * U.card * (H.filter (fun y => k₁ y = k₁ x ∧ k₂ y = k₂ x)).card <
          H.card * (W (k₁ x)).card)).card ≤ H.card ∧
    (0 < (H.filter (fun x =>
        t * K * U.card * (H.filter (fun y => k₁ y = k₁ x ∧ k₂ y = k₂ x)).card <
          H.card * (W (k₁ x)).card)).card →
      t * (H.filter (fun x =>
        t * K * U.card * (H.filter (fun y => k₁ y = k₁ x ∧ k₂ y = k₂ x)).card <
          H.card * (W (k₁ x)).card)).card < H.card) := by
  classical
  set bad := H.filter (fun x =>
    t * K * U.card * (H.filter (fun y => k₁ y = k₁ x ∧ k₂ y = k₂ x)).card <
      H.card * (W (k₁ x)).card)
  set pairs := bad.image (fun x => (k₁ x, k₂ x))
  have hbad_eq : bad.card =
      ∑ p ∈ pairs, (H.filter (fun y => k₁ y = p.1 ∧ k₂ y = p.2)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext x
      simp only [Finset.mem_biUnion, Finset.mem_filter]
      constructor
      · intro hx
        have hxH : x ∈ H := (Finset.mem_filter.mp hx).1
        exact ⟨(k₁ x, k₂ x), Finset.mem_image.mpr ⟨x, hx, rfl⟩, hxH, rfl, rfl⟩
      · rintro ⟨⟨b₁, b₂⟩, hp, hxH, rfl, rfl⟩
        obtain ⟨z, hzbad, hzpair⟩ := Finset.mem_image.mp hp
        have h1 : k₁ z = k₁ x := (Prod.mk.inj hzpair).1
        have h2 : k₂ z = k₂ x := (Prod.mk.inj hzpair).2
        have hzlt := (Finset.mem_filter.mp hzbad).2
        rw [Finset.mem_filter]
        refine ⟨hxH, ?_⟩
        simpa only [h1, h2] using hzlt
    · intro p₁ _ p₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      exact hne (Prod.ext (hx1.2.1.symm.trans hx2.2.1) (hx1.2.2.symm.trans hx2.2.2))
  have hpair_lt : ∀ p ∈ pairs,
      t * K * U.card * (H.filter (fun y => k₁ y = p.1 ∧ k₂ y = p.2)).card <
        H.card * (W p.1).card := by
    intro p hp
    obtain ⟨x, hxbad, rfl⟩ := Finset.mem_image.mp hp
    exact (Finset.mem_filter.mp hxbad).2
  have hW_sum : (∑ p ∈ pairs, (W p.1).card) ≤ K * U.card := by
    have hsplit : (∑ p ∈ pairs, (W p.1).card) =
        ∑ b₁ ∈ H.image k₁, ∑ p ∈ pairs.filter (fun p => p.1 = b₁), (W b₁).card := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Prod.fst) (t := H.image k₁)]
      · refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.mp hp).2]
      · intro p hp
        obtain ⟨x, hxbad, rfl⟩ := Finset.mem_image.mp hp
        exact Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hxbad).1, rfl⟩
    rw [hsplit]
    have hcard_fib : ∀ b₁ ∈ H.image k₁, (pairs.filter (fun p => p.1 = b₁)).card ≤ K := by
      intro b₁ hb₁
      have hsub : (pairs.filter (fun p => p.1 = b₁)).image Prod.snd ⊆
          (H.filter (fun x => k₁ x = b₁)).image k₂ := by
        intro b₂ hb₂
        obtain ⟨⟨c₁, c₂⟩, hpc, rfl⟩ := Finset.mem_image.mp hb₂
        obtain ⟨hp, hc1⟩ := Finset.mem_filter.mp hpc
        dsimp only at hc1
        subst hc1
        obtain ⟨x, hxbad, hxp⟩ := Finset.mem_image.mp hp
        have hxH : x ∈ H := (Finset.mem_filter.mp hxbad).1
        exact Finset.mem_image.mpr ⟨x, Finset.mem_filter.mpr ⟨hxH, (Prod.mk.inj hxp).1⟩,
          (Prod.mk.inj hxp).2⟩
      have hinj : Set.InjOn Prod.snd (pairs.filter (fun p => p.1 = b₁) : Set (β₁ × β₂)) := by
        intro p₁ hp₁ p₂ hp₂ heq
        have h1 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₁)).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_coe.mp hp₂)).2
        exact Prod.ext (h1.trans h2.symm) heq
      calc
        (pairs.filter (fun p => p.1 = b₁)).card =
            ((pairs.filter (fun p => p.1 = b₁)).image Prod.snd).card :=
          (Finset.card_image_of_injOn hinj).symm
        _ ≤ ((H.filter (fun x => k₁ x = b₁)).image k₂).card := Finset.card_le_card hsub
        _ ≤ K := hK b₁ hb₁
    have hW_tot : (∑ b₁ ∈ H.image k₁, (W b₁).card) ≤ U.card := by
      rw [← Finset.card_biUnion]
      · refine Finset.card_le_card ?_
        intro g hg
        obtain ⟨b₁, hb₁, hgb⟩ := Finset.mem_biUnion.mp hg
        obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp hb₁
        exact hW_sub x hxH hgb
      · intro b₁ hb₁ b₂ hb₂ hne
        dsimp only [Function.onFun]
        obtain ⟨x, hxH, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₁)
        obtain ⟨y, hyH, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hb₂)
        exact hW_disj x hxH y hyH hne
    calc
      (∑ b₁ ∈ H.image k₁, ∑ _p ∈ pairs.filter (fun p => p.1 = b₁), (W b₁).card)
          = ∑ b₁ ∈ H.image k₁, (pairs.filter (fun p => p.1 = b₁)).card * (W b₁).card := by
            refine Finset.sum_congr rfl fun b₁ _ => by simp
      _ ≤ ∑ b₁ ∈ H.image k₁, K * (W b₁).card :=
            Finset.sum_le_sum fun b₁ hb₁ => Nat.mul_le_mul_right _ (hcard_fib b₁ hb₁)
      _ = K * ∑ b₁ ∈ H.image k₁, (W b₁).card := (Finset.mul_sum _ _ _).symm
      _ ≤ K * U.card := Nat.mul_le_mul_left K hW_tot
  have hstrict : 0 < bad.card → t * bad.card < H.card := by
    intro hpos
    have hpne : pairs.Nonempty := (Finset.card_pos.mp hpos).image _
    have hsum_lt : t * K * U.card * bad.card < H.card * (K * U.card) := by
      rw [hbad_eq, Finset.mul_sum]
      calc
        ∑ p ∈ pairs, t * K * U.card * (H.filter (fun y => k₁ y = p.1 ∧ k₂ y = p.2)).card
            < ∑ p ∈ pairs, H.card * (W p.1).card :=
              Finset.sum_lt_sum_of_nonempty hpne hpair_lt
        _ = H.card * ∑ p ∈ pairs, (W p.1).card := (Finset.mul_sum _ _ _).symm
        _ ≤ H.card * (K * U.card) := Nat.mul_le_mul_left H.card hW_sum
    have hrearr : (t * bad.card) * (K * U.card) < H.card * (K * U.card) := by
      have : (t * bad.card) * (K * U.card) = t * K * U.card * bad.card := by ring
      omega
    exact Nat.lt_of_mul_lt_mul_right hrearr
  refine ⟨?_, hstrict⟩
  by_cases hpos : 0 < bad.card
  · exact Nat.le_of_lt (hstrict hpos)
  · have hz : bad.card = 0 := Nat.eq_zero_of_not_pos hpos
    rw [hz, Nat.mul_zero]
    exact Nat.zero_le _

/-- **Ajtai's Simultaneous Independent Substitution Lemma (Ajtai 2005, Lemma A4):**
Suppose `B` has length `M * L`, `F₁` and `F₂` are disjoint interval sets, `W₁ ⊆ core F₁ x` and
`W₂ ⊆ core F₂ x` are disjoint variable sets, `x₁ = override x W₁ η₁` and `x₂ = override x W₂ η₂`
preserve all boundary checkpoints of `x`, `W₂` is disjoint from `register F₁ x₁`, and `W₁` is
disjoint from `register F₂ x₂`. Then `x₁₂ = override x₁ W₂ η₂` has the exact same boundary
checkpoints and output bit as `x`. -/
theorem simultaneous_substitution_eval_eq {n : Nat} (B : BoolBP n) (M L : Nat)
    (hlen : B.length = M * L)
    {F₁ F₂ : Finset (Fin M)}
    {x : Input n} {W₁ W₂ : Finset (Fin n)}
    (hW₁ : W₁ ⊆ core B M L F₁ x) (hW₂ : W₂ ⊆ core B M L F₂ x)
    (η₁ : W₁ → Bool) (η₂ : W₂ → Bool)
    (hcp₁ : checkpoints B M L (override x W₁ η₁) = checkpoints B M L x)
    (hcp₂ : checkpoints B M L (override x W₂ η₂) = checkpoints B M L x)
    (hdisj₁ : Disjoint W₂ (register B M L F₁ (override x W₁ η₁)))
    (hdisj₂ : Disjoint W₁ (register B M L F₂ (override x W₂ η₂))) :
    checkpoints B M L (override (override x W₁ η₁) W₂ η₂) = checkpoints B M L x ∧
    B.eval (override (override x W₁ η₁) W₂ η₂) = B.eval x := by
  set x₁ := override x W₁ η₁
  set x₂ := override x W₂ η₂
  set x₁₂ := override x₁ W₂ η₂
  have hstep : ∀ k ≤ M, B.stateAt x₁₂ (k * L) = B.stateAt x (k * L) := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
        have hklt : k < M := by omega
        have hstart := ih (Nat.le_of_lt hklt)
        let m : Fin M := ⟨k, hklt⟩
        have hmul : (k + 1) * L = m.val * L + L := by
          dsimp [m]
          ring
        rw [hmul]
        by_cases hm1 : m ∈ F₁
        · have hcp_m : B.stateAt x₁ (m.val * L) = B.stateAt x₁₂ (m.val * L) := by
            have h0 := congrFun hcp₁ ⟨k, Nat.lt_succ_of_lt hklt⟩
            exact h0.trans hstart.symm
          have hagree : ∀ v ∈ intervalVars B M L x₁ m, x₁ v = x₁₂ v := by
            intro v hv
            have hvreg : v ∈ register B M L F₁ x₁ :=
              (mem_register_iff B M L F₁ x₁ v).mpr ⟨m, hm1, hv⟩
            have hvNot2 : v ∉ W₂ := Finset.disjoint_right.mp hdisj₁ hvreg
            exact (override_not_mem x₁ W₂ η₂ hvNot2).symm
          have htr := (interval_trace_eq_of_agree B M L x₁ x₁₂ m hcp_m hagree).1 L (Nat.le_refl L)
          have hcp_end := congrFun hcp₁ ⟨k + 1, Nat.succ_le_succ hklt⟩
          have hcp_end' : B.stateAt x₁ (m.val * L + L) = B.stateAt x (m.val * L + L) := by
            simpa [checkpoints, hmul] using hcp_end
          exact htr.symm.trans hcp_end'
        · by_cases hm2 : m ∈ F₂
          · have hcp_m : B.stateAt x₂ (m.val * L) = B.stateAt x₁₂ (m.val * L) := by
              have h0 := congrFun hcp₂ ⟨k, Nat.lt_succ_of_lt hklt⟩
              exact h0.trans hstart.symm
            have hagree : ∀ v ∈ intervalVars B M L x₂ m, x₂ v = x₁₂ v := by
              intro v hv
              have hvreg : v ∈ register B M L F₂ x₂ :=
                (mem_register_iff B M L F₂ x₂ v).mpr ⟨m, hm2, hv⟩
              have hvNot1 : v ∉ W₁ := Finset.disjoint_right.mp hdisj₂ hvreg
              by_cases hv2 : v ∈ W₂
              · simp [x₂, x₁₂, hv2]
              · simp [x₂, x₁₂, x₁, hv2, hvNot1]
            have htr := (interval_trace_eq_of_agree B M L x₂ x₁₂ m hcp_m hagree).1 L (Nat.le_refl L)
            have hcp_end := congrFun hcp₂ ⟨k + 1, Nat.succ_le_succ hklt⟩
            have hcp_end' : B.stateAt x₂ (m.val * L + L) = B.stateAt x (m.val * L + L) := by
              simpa [checkpoints, hmul] using hcp_end
            exact htr.symm.trans hcp_end'
          · have hagree : ∀ v ∈ intervalVars B M L x m, x v = x₁₂ v := by
              intro v hv
              have hvNot1 : v ∉ W₁ := by
                intro hv1
                have hc1 := hW₁ hv1
                rw [core, Finset.mem_sdiff] at hc1
                exact hc1.2 ((mem_register_iff B M L F₁ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hm1, hv⟩)
              have hvNot2 : v ∉ W₂ := by
                intro hv2
                have hc2 := hW₂ hv2
                rw [core, Finset.mem_sdiff] at hc2
                exact hc2.2 ((mem_register_iff B M L F₂ᶜ x v).mpr ⟨m, Finset.mem_compl.mpr hm2, hv⟩)
              simp [x₁₂, x₁, hvNot1, hvNot2]
            exact ((interval_trace_eq_of_agree B M L x x₁₂ m hstart.symm hagree).1 L
              (Nat.le_refl L)).symm
  have hcp_all : checkpoints B M L x₁₂ = checkpoints B M L x := by
    funext m
    exact hstep m.val (Nat.le_of_lt_succ m.isLt)
  refine ⟨hcp_all, ?_⟩
  unfold BoolBP.eval
  rw [hlen]
  exact congrArg B.out (hstep M (Nat.le_refl M))

/-- A combinatorial embedded rectangle inside `{0, 1}^n`: two disjoint coordinate sets `W₁, W₂`,
a fixed background input `base` outside `W₁ ∪ W₂`, and partial-input families `Y₁ ⊆ {0, 1}^{W₁}`
and `Y₂ ⊆ {0, 1}^{W₂}`. -/
structure EmbeddedRect (n : Nat) where
  -- First coordinate subset (`W₁`).
  W₁ : Finset (Fin n)
  -- Second coordinate subset (`W₂`).
  W₂ : Finset (Fin n)
  -- Disjointness of `W₁` and `W₂`.
  disj : Disjoint W₁ W₂
  -- Background input supplying fixed coordinates outside `W₁ ∪ W₂`.
  base : Input n
  -- Family of partial inputs on `W₁`.
  Y₁ : Finset (W₁ → Bool)
  -- Family of partial inputs on `W₂`.
  Y₂ : Finset (W₂ → Bool)

namespace EmbeddedRect

/-- Combine `R.base` with `η₁` on `R.W₁` and `η₂` on `R.W₂`. -/
def evalPoint {n : Nat} (R : EmbeddedRect n) (η₁ : R.W₁ → Bool) (η₂ : R.W₂ → Bool) : Input n :=
  override (override R.base R.W₁ η₁) R.W₂ η₂

/-- Predicate stating that `R` is `b`-monochromatic for Boolean function `f`. -/
def IsMonochromatic {n : Nat} (R : EmbeddedRect n) (f : Input n → Bool) (b : Bool) : Prop :=
  ∀ η₁ ∈ R.Y₁, ∀ η₂ ∈ R.Y₂, f (R.evalPoint η₁ η₂) = b

/-- Predicate stating that every index in `R.W₁` is strictly smaller than every index in `R.W₂`
(Condition (1) of Ajtai 2005, Lemma 3.5). -/
def IsOrdered {n : Nat} (R : EmbeddedRect n) : Prop :=
  ∀ i ∈ R.W₁, ∀ j ∈ R.W₂, i < j

/-- Total number of input points in the embedded rectangle `R.Y₁ × R.Y₂`. -/
def area {n : Nat} (R : EmbeddedRect n) : Nat :=
  R.Y₁.card * R.Y₂.card

/-- Evaluation of `evalPoint` on a coordinate in `R.W₁`. -/
@[simp] theorem evalPoint_mem_left {n : Nat} (R : EmbeddedRect n)
    (η₁ : R.W₁ → Bool) (η₂ : R.W₂ → Bool) {v : Fin n} (hv : v ∈ R.W₁) :
    R.evalPoint η₁ η₂ v = η₁ ⟨v, hv⟩ := by
  unfold evalPoint
  have hv2 : v ∉ R.W₂ := Finset.disjoint_left.mp R.disj hv
  rw [override_not_mem _ _ _ hv2, override_mem _ _ _ hv]

/-- Evaluation of `evalPoint` on a coordinate in `R.W₂`. -/
@[simp] theorem evalPoint_mem_right {n : Nat} (R : EmbeddedRect n)
    (η₁ : R.W₁ → Bool) (η₂ : R.W₂ → Bool) {v : Fin n} (hv : v ∈ R.W₂) :
    R.evalPoint η₁ η₂ v = η₂ ⟨v, hv⟩ := by
  unfold evalPoint
  rw [override_mem _ _ _ hv]

/-- Evaluation of `evalPoint` on a background coordinate outside `R.W₁ ∪ R.W₂`. -/
@[simp] theorem evalPoint_not_mem {n : Nat} (R : EmbeddedRect n)
    (η₁ : R.W₁ → Bool) (η₂ : R.W₂ → Bool) {v : Fin n} (hv1 : v ∉ R.W₁) (hv2 : v ∉ R.W₂) :
    R.evalPoint η₁ η₂ v = R.base v := by
  unfold evalPoint
  rw [override_not_mem _ _ _ hv2, override_not_mem _ _ _ hv1]

end EmbeddedRect

/-- Construct a monochromatic `EmbeddedRect` from a checkpoint trace class satisfying the
core-disjointness hypotheses of Ajtai's Lemma A4 (`simultaneous_substitution_eval_eq`). -/
theorem traceClass_embedded_rectangle {n : Nat} (B : BoolBP n) (M L : Nat)
    (hlen : B.length = M * L)
    {F₁ F₂ : Finset (Fin M)}
    {x : Input n} {W₁ W₂ : Finset (Fin n)} (hWdisj : Disjoint W₁ W₂)
    (hW₁ : W₁ ⊆ core B M L F₁ x) (hW₂ : W₂ ⊆ core B M L F₂ x)
    (Y₁ : Finset (W₁ → Bool)) (Y₂ : Finset (W₂ → Bool))
    (hY₁ : ∀ η₁ ∈ Y₁,
      checkpoints B M L (override x W₁ η₁) = checkpoints B M L x ∧
      Disjoint W₂ (register B M L F₁ (override x W₁ η₁)))
    (hY₂ : ∀ η₂ ∈ Y₂,
      checkpoints B M L (override x W₂ η₂) = checkpoints B M L x ∧
      Disjoint W₁ (register B M L F₂ (override x W₂ η₂))) :
    ({ W₁ := W₁, W₂ := W₂, disj := hWdisj, base := x, Y₁ := Y₁, Y₂ := Y₂ } :
      EmbeddedRect n).IsMonochromatic B.eval (B.eval x) := by
  intro η₁ h1 η₂ h2
  exact (simultaneous_substitution_eval_eq B M L hlen hW₁ hW₂ η₁ η₂
    (hY₁ η₁ h1).1 (hY₂ η₂ h2).1 (hY₁ η₁ h1).2 (hY₂ η₂ h2).2).2

end PNP.Ajtai05BooleanBPCore
