/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BLP15MedianBitCommLowerBoundCore
import PNP.Ajtai05BooleanBPCore
import PNP.YZ24NOERandomizedOBPCore
import PNP.CuttingPlanesWordArith
import PNP.ClockedPratt75PrimalityRepair

/-!
# BLP15 Oblivious Median Time–Space Trade-Offs, NROBP Separation, & Non-Oblivious ROBP Lower Bound

This module formalizes Section 4.4 (`Proposition 4`, `Lemma 5`, `Theorem 6`, `Corollary 7`,
`Lemma 8`, `Lemma 9`, and `Corollary 10`) of Paul Beame, Vincent Liew, and Mihai Pătraşcu,
*Finding the Median (Obliviously) with Bounded Space* (*ICALP 2015*, LNCS 9134,
`https://doi.org/10.1007/978-3-662-47672-7_9`, `https://arxiv.org/abs/1505.00090`), building on
the communication lower bound of `PNP.BLP15MedianBitCommLowerBoundCore` (`Theorem 2`):

1. **Oblivious `D`-Way Branching Programs & Repository Bridges (`Section 1`):**
   - `ObliviousDPBP n D T`: layered width-`size`, length-`T` oblivious `D`-way branching program.
   - Faithful compilation bridges `toAjtaiBoolBP` (for `D = 2` into `PNP.Ajtai05BooleanBPCore.BoolBP`)
     and `toYZ24ObliviousBP` (for `1 ≤ T` into `PNP.YZ24NOERandomizedOBPCore.ObliviousMultiOutBP`).
   - Exact time floor `obliviousDPBP_time_ge_n`: every oblivious `2n`-way branching program computing
     `MedianBit(n)` on distinct inputs queries every coordinate (`Function.Surjective bp.queryIdx`),
     forcing `n ≤ T`.

2. **Segment Coloring (`Proposition 4`) & Even-`N` Reduction (`Lemma 5`, `Section 2`):**
   - Explicit small-case refutation `lemma5_printedN_odd_refutation_14_1`: the printed unrounded
     bound `⌈n / C(4k², 2k)⌉` equals `3` (odd!) at `(n, k) = (14, 1)`, whereas the repaired
     even ceiling `lemma5EvenN n k = 2 * ⌈n / (2 * C(4k², 2k))⌉` equals `4` (even!) and satisfies
     `2 ∣ N`, `2 ∣ (n - N)`, `2 ≤ N ≤ n ≤ C(4k², 2k) * N` for all even `n ≥ 2` and `k ≥ 1`.
   - `proposition4_segment_coloring`: for every `T ≤ k * n` query schedule, produces disjoint
     `A_idx, B_idx` of card `lemma5EvenN n k / 2` and a Boolean layer coloring with at most `4 * k`
     switches separating `A_idx`-queries from `B_idx`-queries.
   - `lemma5_bp_to_roundComm`: even-offset padding `2 * q = n - N` preserves `medianBit` with zero
     parity flip and compiles `bp` into a deterministic `RoundCommProtocol` with at most `4 * k + 1`
     messages, each of at most `max 1 (Nat.clog 2 bp.size)` bits (final message `1` bit).

3. **Main Oblivious Time–Space Trade-Off (`Theorem 6` & `Corollary 7`, `Section 3`):**
   - `theorem6_oblivious_bp_tower_bound` and `theorem6_size_lower_bound`: any oblivious `2n`-way BP
     of width `S` and length `T ≤ k * n` computing `MedianBit(n)` on distinct inputs satisfies
     `n < 2 ^ (4 * k ^ 2) * (stepBound m L) ^ (2 ^ (4 * k + 2))` and
     `((n / 2 ^ (4 * k ^ 2)) ^ (2 ^ (4 * k + 2))⁻¹) / (819200 * L ^ 4) ≤ m` for
     `m = max 1 (Nat.clog 2 S)` and `L = max (8 * k + 3) (Nat.clog 2 n)`.
   - `corollary7_time_loglog_bound` (`T = Ω(n log log_S n)`) and `corollary7_superpoly_of_fixed_k`
     (super-polynomial size for every fixed pass count `k ≥ 1`).

4. **Explicit `O(n^4)` Saturated NROBP & co-NROBP (`Lemma 8`, `Section 4`):**
   - Explicit refutation `lemma8_literal_bound_refutation_all_ones` showing why a naive bound
     `countLt + countEq ≤ (n + 1)/2 + 1` fails on all-equal inputs `(1, 1, 1, 1)`.
   - `medianBitNROBP` with saturated equality counter `e' = min (r - ℓ') (e + 1)` achieves exact
     acceptance on **all** inputs (distinct or with duplicates) in total size `≤ 2 * n ^ 4` for both
     `MedianBit` and `¬MedianBit`, giving the branching-program `P ≠ NP ∩ coNP` separation.

5. **Non-Oblivious ROBP Compression (`Lemma 9`) & `2^{n^{Ω(1)}}` Lower Bound (`Corollary 10`, `Section 5`):**
   - Explicit 4-node refutation `lemma9_path_intersection_refutation` showing path-intersection
     levels collide while path-union `I_v` strictly increases along every edge.
   - `lemma9_nonoblivious_to_oblivious` compiles any `NonObliviousROBP` computing symmetric
     `MedianBit(n)` into a length-`n` `ObliviousDPBP` of identical width `bp.size`, yielding
     `corollary10_nonoblivious_robp_exp_lb` (`m ≥ Ω(n^{1/64} / (log₂ n)^4)`).

6. **Clocked `Type 0` `InBM_P` Verifiers (`Section 6`):**
   - Polynomial-time `BinaryMachine` decision predicates `lemma5EvenCheckW` and `lemma8SatStepCheckW`
     with exact soundness/completeness proofs against the natural-number arithmetic specs.

## Scope & Citations

- **Primary source:** P. Beame, V. Liew, and M. Pătraşcu, *Finding the Median (Obliviously) with
  Bounded Space*, ICALP 2015, LNCS 9134, `https://doi.org/10.1007/978-3-662-47672-7_9`,
  `https://arxiv.org/abs/1505.00090`.
- **Scope fence:** All lower and upper bounds in this module pertain strictly to the formalized
  branching-program, two-party communication, and clocked `BinaryMachine` models. Unrelativized
  `P` versus `NP` remains completely open and neutral.
-/

set_option autoImplicit false

namespace PNP.BLP15ObliviousMedianTradeoffTheorem

open PNP.BLP15RoundElimCorrelatedSamplingCore
open PNP.BLP15MedianBitCommLowerBoundCore
open PNP.CuttingPlanesWordArith
open PNP.ClockedPratt75PrimalityRepair
open PNP.ClockedAlternationCore (bmTuple2 bmTuple3 InBM_P)
open PNP.HeytingRefutationLattice (Word fstWord sndWord pairWord fstWord_pairWord sndWord_pairWord)
open PNP.HeytingFPBinaryBridge (CorePolyTimeFn core_const core_fst core_snd)
open PNP.ClockedDerandCRTYAndLiuPassRepair (bmTuple2_eq_pairWord bmTuple3_eq_pairWord)

/-! ## Section 1: Oblivious `D`-Way Branching Programs, Repository Bridges, & `T ≥ n` -/

section ObliviousDPBPModel

/-- Deterministic layered oblivious `D`-way branching program on `n` inputs over `Fin D`, with
per-layer width `size`, length `T`, fixed query schedule `queryIdx : Fin T → Fin n`, transitions
`step`, and Boolean output map `out` at layer `T`. -/
structure ObliviousDPBP (n D T : Nat) where
  -- Number of states (width) per layer.
  size : Nat
  -- Nonempty state space.
  size_pos : 0 < size
  -- Unique initial state at layer `0`.
  start : Fin size
  -- Fixed input coordinate queried at layer `t`.
  queryIdx : Fin T → Fin n
  -- Layer-`t` deterministic transition on queried symbol `d : Fin D`.
  step : Fin T → Fin size → Fin D → Fin size
  -- Boolean output bit assigned to each state at layer `T`.
  out : Fin size → Bool

/-- State reached by `bp : ObliviousDPBP n D T` on input `x` after `t` layers (clamped after `T`). -/
def ObliviousDPBP.stateAt {n D T : Nat} (bp : ObliviousDPBP n D T) (x : Fin n → Fin D) :
    Nat → Fin bp.size
  | 0 => bp.start
  | t + 1 =>
      if h : t < T then bp.step ⟨t, h⟩ (bp.stateAt x t) (x (bp.queryIdx ⟨t, h⟩))
      else bp.stateAt x t

/-- State reached after `len` layers starting from state `u` at layer `a`. -/
def ObliviousDPBP.stateFrom {n D T : Nat} (bp : ObliviousDPBP n D T) (x : Fin n → Fin D)
    (a : Nat) (u : Fin bp.size) : Nat → Fin bp.size
  | 0 => u
  | len + 1 =>
      let prev := bp.stateFrom x a u len
      if h : a + len < T then bp.step ⟨a + len, h⟩ prev (x (bp.queryIdx ⟨a + len, h⟩)) else prev

/-- Boolean output computed by `bp : ObliviousDPBP n D T` on input `x`. -/
def ObliviousDPBP.eval {n D T : Nat} (bp : ObliviousDPBP n D T) (x : Fin n → Fin D) : Bool :=
  bp.out (bp.stateAt x T)

/-- Shifting identity: `stateFrom x a u (len₁ + len₂)` composes sequentially. -/
theorem ObliviousDPBP.stateFrom_add {n D T : Nat} (bp : ObliviousDPBP n D T) (x : Fin n → Fin D)
    (a : Nat) (u : Fin bp.size) (len₁ len₂ : Nat) :
    bp.stateFrom x a u (len₁ + len₂) = bp.stateFrom x (a + len₁) (bp.stateFrom x a u len₁) len₂ := by
  induction len₂ with
  | zero => rfl
  | succ len₂ ih =>
      rw [← Nat.add_assoc]
      dsimp only [ObliviousDPBP.stateFrom]
      rw [ih]
      have hadd : a + (len₁ + len₂) = a + len₁ + len₂ := by omega
      rw [hadd]

/-- `stateAt x k` coincides with `stateFrom x 0 bp.start k`. -/
theorem ObliviousDPBP.stateAt_eq_stateFrom {n D T : Nat} (bp : ObliviousDPBP n D T)
    (x : Fin n → Fin D) (k : Nat) :
    bp.stateAt x k = bp.stateFrom x 0 bp.start k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [ObliviousDPBP.stateAt, ObliviousDPBP.stateFrom]
      simp only [Nat.zero_add, ih]

/-- Locality of `stateFrom`: if `x` and `y` agree on all coordinates queried during `[a, a + len)`,
then `bp.stateFrom x a u len = bp.stateFrom y a u len`. -/
theorem ObliviousDPBP.stateFrom_eq_of_agree {n D T : Nat} (bp : ObliviousDPBP n D T)
    (x y : Fin n → Fin D) (a : Nat) (u : Fin bp.size) (len : Nat)
    (hagree : ∀ (t : Fin T), a ≤ t.val → t.val < a + len → x (bp.queryIdx t) = y (bp.queryIdx t)) :
    bp.stateFrom x a u len = bp.stateFrom y a u len := by
  induction len with
  | zero => rfl
  | succ len ih =>
      dsimp only [ObliviousDPBP.stateFrom]
      have hprev : bp.stateFrom x a u len = bp.stateFrom y a u len :=
        ih fun t hlo hhi => hagree t hlo (by omega)
      rw [hprev]
      by_cases h : a + len < T
      · simp only [h, ↓reduceDIte]
        rw [hagree ⟨a + len, h⟩ (Nat.le_add_right a len) (by dsimp only; omega)]
      · simp only [h, ↓reduceDIte]

/-- Agreement on all queried coordinates forces identical `eval` outputs. -/
theorem ObliviousDPBP.eval_eq_of_agree {n D T : Nat} (bp : ObliviousDPBP n D T)
    (x y : Fin n → Fin D) (hagree : ∀ t : Fin T, x (bp.queryIdx t) = y (bp.queryIdx t)) :
    bp.eval x = bp.eval y := by
  unfold ObliviousDPBP.eval
  rw [bp.stateAt_eq_stateFrom x T, bp.stateAt_eq_stateFrom y T]
  rw [bp.stateFrom_eq_of_agree x y 0 bp.start T (fun t _ _ => hagree t)]

/-- Convert a Boolean assignment `Fin n → Bool` into `Fin n → Fin 2`. -/
def boolToFin2 {n : Nat} (x : Fin n → Bool) (i : Fin n) : Fin 2 :=
  if x i then ⟨1, by decide⟩ else ⟨0, by decide⟩

/-- Helper step function for compiling `ObliviousDPBP n 2 T` into `Ajtai05BooleanBPCore.BoolBP n`. -/
def toAjtaiNext {n T : Nat} (bp : ObliviousDPBP n 2 T)
    (s : Fin ((T + 1) * bp.size)) (b : Bool) : Fin ((T + 1) * bp.size) :=
  if h : s.val / bp.size < T then
    let u : Fin bp.size := ⟨s.val % bp.size, Nat.mod_lt _ bp.size_pos⟩
    let u' := bp.step ⟨s.val / bp.size, h⟩ u (if b then ⟨1, by decide⟩ else ⟨0, by decide⟩)
    ⟨(s.val / bp.size + 1) * bp.size + u'.val, by
      have h1 : (s.val / bp.size + 1) * bp.size + bp.size ≤ (T + 1) * bp.size := by
        have hle : s.val / bp.size + 2 ≤ T + 1 := by omega
        calc (s.val / bp.size + 1) * bp.size + bp.size
            = (s.val / bp.size + 2) * bp.size := by ring
          _ ≤ (T + 1) * bp.size := Nat.mul_le_mul_right bp.size hle
      have hu' := u'.isLt; omega⟩
  else s

/-- Exact state tracking of `toAjtaiNext` across `t ≤ T` layers. -/
theorem toAjtai_stepFrom {n T : Nat} (bp : ObliviousDPBP n 2 T) (hn : 0 < n)
    (x : Fin n → Bool) (t : Nat) (ht : t ≤ T) :
    (PNP.Ajtai05BooleanBPCore.stepFrom
      (fun s : Fin ((T + 1) * bp.size) => decide (T ≤ s.val / bp.size))
      (fun s : Fin ((T + 1) * bp.size) =>
        if h : s.val / bp.size < T then bp.queryIdx ⟨s.val / bp.size, h⟩ else ⟨0, hn⟩)
      (toAjtaiNext bp) x
      ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_mul_of_pos_left bp.size (Nat.succ_pos T))⟩
      t).val = t * bp.size + (bp.stateAt (boolToFin2 x) t).val := by
  induction t with
  | zero => simp [PNP.Ajtai05BooleanBPCore.stepFrom, ObliviousDPBP.stateAt]
  | succ t ih =>
      have ht' : t < T := by omega
      have hprev := ih (by omega)
      dsimp only [PNP.Ajtai05BooleanBPCore.stepFrom, ObliviousDPBP.stateAt]
      set cur := PNP.Ajtai05BooleanBPCore.stepFrom
        (fun s : Fin ((T + 1) * bp.size) => decide (T ≤ s.val / bp.size))
        (fun s : Fin ((T + 1) * bp.size) =>
          if h : s.val / bp.size < T then bp.queryIdx ⟨s.val / bp.size, h⟩ else ⟨0, hn⟩)
        (toAjtaiNext bp) x
        ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_mul_of_pos_left bp.size (Nat.succ_pos T))⟩ t
      have hu_lt := (bp.stateAt (boolToFin2 x) t).isLt
      have hdiv : cur.val / bp.size = t := by
        rw [hprev, Nat.add_comm, Nat.add_mul_div_right _ _ bp.size_pos, Nat.div_eq_of_lt hu_lt, zero_add]
      have hmod : cur.val % bp.size = (bp.stateAt (boolToFin2 x) t).val := by
        rw [hprev, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu_lt]
      have hns : decide (T ≤ cur.val / bp.size) = false := by rw [hdiv]; exact decide_eq_false (by omega)
      have hlt : cur.val / bp.size < T := by rw [hdiv]; exact ht'
      simp only [hns, Bool.false_eq_true, ↓reduceIte, ht', ↓reduceDIte]
      dsimp only [toAjtaiNext]
      simp only [hlt, ↓reduceDIte]
      have hfin_t : (⟨cur.val / bp.size, hlt⟩ : Fin T) = ⟨t, ht'⟩ := Fin.ext hdiv
      have hfin_u : (⟨cur.val % bp.size, Nat.mod_lt _ bp.size_pos⟩ : Fin bp.size) =
          bp.stateAt (boolToFin2 x) t := Fin.ext hmod
      rw [hfin_t, hfin_u]; dsimp only [boolToFin2]
      exact congrArg (fun z => (z + 1) * bp.size + _) hdiv

/-- Helper sink predicate for `toAjtaiBoolBP`. -/
def toAjtaiIsSink {n T : Nat} (bp : ObliviousDPBP n 2 T) (s : Fin ((T + 1) * bp.size)) : Bool :=
  decide (T ≤ s.val / bp.size)

/-- Helper queried-variable map for `toAjtaiBoolBP`. -/
def toAjtaiVar {n T : Nat} (bp : ObliviousDPBP n 2 T) (hn : 0 < n)
    (s : Fin ((T + 1) * bp.size)) : Fin n :=
  if h : s.val / bp.size < T then bp.queryIdx ⟨s.val / bp.size, h⟩ else ⟨0, hn⟩

/-- Helper start state for `toAjtaiBoolBP`. -/
def toAjtaiStart {n T : Nat} (bp : ObliviousDPBP n 2 T) : Fin ((T + 1) * bp.size) :=
  ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_mul_of_pos_left bp.size (Nat.succ_pos T))⟩

/-- Faithful compilation bridge from `ObliviousDPBP n 2 T` into `PNP.Ajtai05BooleanBPCore.BoolBP n`
of size `(T + 1) * bp.size` and length `T`. -/
def toAjtaiBoolBP {n T : Nat} (bp : ObliviousDPBP n 2 T) (hn : 0 < n) :
    PNP.Ajtai05BooleanBPCore.BoolBP n where
  size := (T + 1) * bp.size
  size_pos := Nat.mul_pos (Nat.succ_pos T) bp.size_pos
  length := T
  start := toAjtaiStart bp
  isSink := toAjtaiIsSink bp
  var := toAjtaiVar bp hn
  next := toAjtaiNext bp
  out := fun s => bp.out ⟨s.val % bp.size, Nat.mod_lt _ bp.size_pos⟩
  halts := fun x => by
    have hT := toAjtai_stepFrom bp hn x T (le_refl T)
    have hu := (bp.stateAt (boolToFin2 x) T).isLt
    have hdiv : (PNP.Ajtai05BooleanBPCore.stepFrom (toAjtaiIsSink bp) (toAjtaiVar bp hn)
        (toAjtaiNext bp) x (toAjtaiStart bp) T).val / bp.size = T := by
      change (PNP.Ajtai05BooleanBPCore.stepFrom
        (fun s : Fin ((T + 1) * bp.size) => decide (T ≤ s.val / bp.size))
        (fun s : Fin ((T + 1) * bp.size) =>
          if h : s.val / bp.size < T then bp.queryIdx ⟨s.val / bp.size, h⟩ else ⟨0, hn⟩)
        (toAjtaiNext bp) x
        ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_mul_of_pos_left bp.size (Nat.succ_pos T))⟩
        T).val / bp.size = T
      rw [hT, Nat.add_comm, Nat.add_mul_div_right _ _ bp.size_pos, Nat.div_eq_of_lt hu, zero_add]
    change decide (T ≤ (PNP.Ajtai05BooleanBPCore.stepFrom (toAjtaiIsSink bp) (toAjtaiVar bp hn)
      (toAjtaiNext bp) x (toAjtaiStart bp) T).val / bp.size) = true
    rw [hdiv]; exact decide_eq_true (le_refl T)

/-- Exact evaluation preservation for `toAjtaiBoolBP`. -/
theorem toAjtaiBoolBP_eval {n T : Nat} (bp : ObliviousDPBP n 2 T) (hn : 0 < n) (x : Fin n → Bool) :
    (toAjtaiBoolBP bp hn).eval x = bp.eval (boolToFin2 x) := by
  unfold PNP.Ajtai05BooleanBPCore.BoolBP.eval PNP.Ajtai05BooleanBPCore.BoolBP.stateAt
    toAjtaiBoolBP ObliviousDPBP.eval
  dsimp only
  have hT := toAjtai_stepFrom bp hn x T (le_refl T)
  have hu := (bp.stateAt (boolToFin2 x) T).isLt
  have hmod : (PNP.Ajtai05BooleanBPCore.stepFrom (toAjtaiIsSink bp) (toAjtaiVar bp hn)
      (toAjtaiNext bp) x (toAjtaiStart bp) T).val % bp.size =
      (bp.stateAt (boolToFin2 x) T).val := by
    change (PNP.Ajtai05BooleanBPCore.stepFrom
      (fun s : Fin ((T + 1) * bp.size) => decide (T ≤ s.val / bp.size))
      (fun s : Fin ((T + 1) * bp.size) =>
        if h : s.val / bp.size < T then bp.queryIdx ⟨s.val / bp.size, h⟩ else ⟨0, hn⟩)
      (toAjtaiNext bp) x
      ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_mul_of_pos_left bp.size (Nat.succ_pos T))⟩
      T).val % bp.size = (bp.stateAt (boolToFin2 x) T).val
    rw [hT, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  congr 1; exact Fin.ext hmod

/-- Faithful compilation bridge from `ObliviousDPBP n D T` (`1 ≤ T`) into
`PNP.YZ24NOERandomizedOBPCore.ObliviousMultiOutBP n (Fin D) Bool T (Nat.clog 2 bp.size)`,
emitting the singleton `{bp.eval x}` on the final layer `T - 1`. -/
def toYZ24ObliviousBP {n D T : Nat} (bp : ObliviousDPBP n D T) :
    PNP.YZ24NOERandomizedOBPCore.ObliviousMultiOutBP n (Fin D) Bool T (Nat.clog 2 bp.size) where
  init := ⟨bp.start.val, lt_of_lt_of_le bp.start.isLt (Nat.le_pow_clog (by decide) bp.size)⟩
  queryIdx := bp.queryIdx
  step := fun t u d =>
    if hu : u.val < bp.size then
      ⟨(bp.step t ⟨u.val, hu⟩ d).val,
        lt_of_lt_of_le (bp.step t ⟨u.val, hu⟩ d).isLt (Nat.le_pow_clog (by decide) bp.size)⟩
    else u
  out := fun t u d =>
    if t.val + 1 = T then
      if hu : u.val < bp.size then {bp.out (bp.step t ⟨u.val, hu⟩ d)} else ∅
    else ∅

/-- Query-index projection for `toYZ24ObliviousBP`. -/
theorem toYZ24ObliviousBP_queryIdx {n D T : Nat} (bp : ObliviousDPBP n D T) (t : Fin T) :
    (toYZ24ObliviousBP bp).queryIdx t = bp.queryIdx t := rfl

/-- Step projection for `toYZ24ObliviousBP` when the state index is within `bp.size`. -/
theorem toYZ24ObliviousBP_step {n D T : Nat} (bp : ObliviousDPBP n D T)
    (t : Fin T) (u : Fin (2 ^ Nat.clog 2 bp.size)) (d : Fin D) (hu : u.val < bp.size) :
    (toYZ24ObliviousBP bp).step t u d =
      ⟨(bp.step t ⟨u.val, hu⟩ d).val,
        lt_of_lt_of_le (bp.step t ⟨u.val, hu⟩ d).isLt (Nat.le_pow_clog (by decide) bp.size)⟩ := by
  dsimp only [toYZ24ObliviousBP]; simp only [hu, ↓reduceDIte]

/-- Output projection for `toYZ24ObliviousBP` on the final step `t.val + 1 = T`. -/
theorem toYZ24ObliviousBP_out {n D T : Nat} (bp : ObliviousDPBP n D T)
    (t : Fin T) (u : Fin (2 ^ Nat.clog 2 bp.size)) (d : Fin D)
    (ht : t.val + 1 = T) (hu : u.val < bp.size) :
    (toYZ24ObliviousBP bp).out t u d = {bp.out (bp.step t ⟨u.val, hu⟩ d)} := by
  dsimp only [toYZ24ObliviousBP]; simp only [ht, ↓reduceIte, hu, ↓reduceDIte]

/-- State-tracking correspondence between `toYZ24ObliviousBP` and `bp.stateAt`. -/
theorem toYZ24ObliviousBP_stateAt {n D T : Nat} (bp : ObliviousDPBP n D T)
    (x : Fin n → Fin D) (k : Nat) :
    (PNP.YZ24NOERandomizedOBPCore.stageStateFrom (toYZ24ObliviousBP bp) x 0
      (toYZ24ObliviousBP bp).init k).val = (bp.stateAt x k).val := by
  induction k with
  | zero => rfl
  | succ k ih =>
      dsimp only [PNP.YZ24NOERandomizedOBPCore.stageStateFrom, ObliviousDPBP.stateAt]
      simp only [Nat.zero_add]
      by_cases hk : k < T
      · simp only [hk, ↓reduceDIte]
        have hu : (PNP.YZ24NOERandomizedOBPCore.stageStateFrom (toYZ24ObliviousBP bp) x 0
            (toYZ24ObliviousBP bp).init k).val < bp.size := by rw [ih]; exact (bp.stateAt x k).isLt
        rw [toYZ24ObliviousBP_step bp _ _ _ hu, toYZ24ObliviousBP_queryIdx]
        have hfin : (⟨(PNP.YZ24NOERandomizedOBPCore.stageStateFrom (toYZ24ObliviousBP bp) x 0
            (toYZ24ObliviousBP bp).init k).val, hu⟩ : Fin bp.size) = bp.stateAt x k := Fin.ext ih
        dsimp only; rw [hfin]
      · simp only [hk, ↓reduceDIte]; exact ih

/-- Exact singleton-output correspondence for `toYZ24ObliviousBP` whenever `1 ≤ T`. -/
theorem toYZ24ObliviousBP_eval {n D T : Nat} (bp : ObliviousDPBP n D T) (hT : 1 ≤ T)
    (x : Fin n → Fin D) :
    (toYZ24ObliviousBP bp).eval x = {bp.eval x} := by
  have hempty : ∀ k < T,
      PNP.YZ24NOERandomizedOBPCore.stageOutLen (toYZ24ObliviousBP bp) x 0
        (toYZ24ObliviousBP bp).init k = ∅ := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
        rw [PNP.YZ24NOERandomizedOBPCore.stageOutLen_succ, ih (by omega), Nat.zero_add]
        have hkT : k < T := by omega
        have hne : k + 1 ≠ T := by omega
        simp only [hkT, ↓reduceDIte, toYZ24ObliviousBP, hne, ↓reduceIte, Finset.empty_union]
  unfold PNP.YZ24NOERandomizedOBPCore.ObliviousMultiOutBP.eval ObliviousDPBP.eval
  have hT_split : PNP.YZ24NOERandomizedOBPCore.stageOutLen (toYZ24ObliviousBP bp) x 0
        (toYZ24ObliviousBP bp).init T =
      PNP.YZ24NOERandomizedOBPCore.stageOutLen (toYZ24ObliviousBP bp) x 0
        (toYZ24ObliviousBP bp).init ((T - 1) + 1) :=
    congrArg (PNP.YZ24NOERandomizedOBPCore.stageOutLen (toYZ24ObliviousBP bp) x 0
      (toYZ24ObliviousBP bp).init) (by omega)
  rw [hT_split, PNP.YZ24NOERandomizedOBPCore.stageOutLen_succ, hempty (T - 1) (by omega),
    Finset.empty_union, Nat.zero_add]
  have hlt : T - 1 < T := by omega
  simp only [hlt, ↓reduceDIte]
  have hlast : (⟨T - 1, hlt⟩ : Fin T).val + 1 = T := by dsimp only; omega
  have hst := toYZ24ObliviousBP_stateAt bp x (T - 1)
  have hu : (PNP.YZ24NOERandomizedOBPCore.stageStateFrom (toYZ24ObliviousBP bp) x 0
      (toYZ24ObliviousBP bp).init (T - 1)).val < bp.size := by rw [hst]; exact (bp.stateAt x (T - 1)).isLt
  rw [toYZ24ObliviousBP_out bp _ _ _ hlast hu, toYZ24ObliviousBP_queryIdx]
  have hfin_u : (⟨(PNP.YZ24NOERandomizedOBPCore.stageStateFrom (toYZ24ObliviousBP bp) x 0
      (toYZ24ObliviousBP bp).init (T - 1)).val, hu⟩ : Fin bp.size) = bp.stateAt x (T - 1) := Fin.ext hst
  rw [hfin_u]
  have hT_state : bp.stateAt x T = bp.stateAt x ((T - 1) + 1) := congrArg (bp.stateAt x) (by omega)
  rw [hT_state]
  dsimp only [ObliviousDPBP.stateAt]
  simp only [hlt, ↓reduceDIte]

/-- **BLP15 Exact Time Floor (`T ≥ n`):**
Every oblivious `2n`-way branching program computing `MedianBit(n)` (even `n ≥ 2`) on all injective
inputs must query every input coordinate (`Function.Surjective bp.queryIdx`), hence `n ≤ T`. -/
theorem obliviousDPBP_time_ge_n {n T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n)
    (bp : ObliviousDPBP n (2 * n) T)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    Function.Surjective bp.queryIdx ∧ n ≤ T := by
  have hsurj : Function.Surjective bp.queryIdx := by
    by_contra hns; unfold Function.Surjective at hns; push Not at hns
    obtain ⟨i₀, hi₀⟩ := hns
    have ⟨h, hh⟩ := hn
    have hcard : Fintype.card {i : Fin n // i ≠ i₀} = n - 1 := by
      have hc := Fintype.card_subtype_compl (fun i : Fin n => i = i₀)
      have hc1 : Fintype.card {i : Fin n // i = i₀} = 1 := Fintype.card_unique
      rw [Fintype.card_fin, hc1] at hc; exact hc
    let e : {i : Fin n // i ≠ i₀} ≃ Fin (n - 1) := Fintype.equivFinOfCardEq hcard
    let otherVal : Fin (n - 1) → Fin (2 * n) := fun j =>
      if j.val < h - 1 then ⟨j.val, by omega⟩ else ⟨j.val + 2, by omega⟩
    let x₀ : Fin n → Fin (2 * n) := fun i =>
      if hi : i = i₀ then ⟨h - 1, by omega⟩ else otherVal (e ⟨i, hi⟩)
    let x₁ : Fin n → Fin (2 * n) := fun i =>
      if hi : i = i₀ then ⟨h, by omega⟩ else otherVal (e ⟨i, hi⟩)
    have hother_inj : Function.Injective otherVal := by
      intro j₁ j₂ heq
      have hv := congrArg Fin.val heq; dsimp only [otherVal] at hv
      by_cases h1 : j₁.val < h - 1 <;> by_cases h2 : j₂.val < h - 1 <;>
        simp only [h1, h2, ↓reduceIte] at hv <;> exact Fin.ext (by omega)
    have hother_ne : ∀ j : Fin (n - 1), (otherVal j).val ≠ h - 1 ∧ (otherVal j).val ≠ h := by
      intro j; dsimp only [otherVal]; split_ifs <;> dsimp only <;> omega
    have hx₀_inj : Function.Injective x₀ := by
      intro i₁ i₂ heq
      have hv := congrArg Fin.val heq; dsimp only [x₀] at hv
      by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceDIte] at hv; exact False.elim ((hother_ne _).1 hv.symm)
      · simp only [h1, h2, ↓reduceDIte] at hv; exact False.elim ((hother_ne _).1 hv)
      · simp only [h1, h2, ↓reduceDIte] at hv
        have := e.injective (hother_inj (Fin.ext hv))
        exact congrArg Subtype.val this
    have hx₁_inj : Function.Injective x₁ := by
      intro i₁ i₂ heq
      have hv := congrArg Fin.val heq; dsimp only [x₁] at hv
      by_cases h1 : i₁ = i₀ <;> by_cases h2 : i₂ = i₀
      · rw [h1, h2]
      · simp only [h1, h2, ↓reduceDIte] at hv; exact False.elim ((hother_ne _).2 hv.symm)
      · simp only [h1, h2, ↓reduceDIte] at hv; exact False.elim ((hother_ne _).2 hv)
      · simp only [h1, h2, ↓reduceDIte] at hv
        have := e.injective (hother_inj (Fin.ext hv))
        exact congrArg Subtype.val this
    have hcnt_other : (Finset.univ.filter fun j : Fin (n - 1) => (otherVal j).val < h - 1).card = h - 1 := by
      have hsub : Finset.univ.filter (fun j : Fin (n - 1) => (otherVal j).val < h - 1) =
          Finset.univ.filter (fun j : Fin (n - 1) => j.val < h - 1) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, otherVal]
        split_ifs <;> dsimp only <;> omega
      rw [hsub]
      calc (Finset.univ.filter (fun j : Fin (n - 1) => j.val < h - 1)).card
          = (Finset.univ : Finset (Fin (h - 1))).card := by
            refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2⟩ : Fin (h - 1)))
              (fun _ _ => Finset.mem_univ _)
              (fun _ _ _ _ heq => Fin.ext (congrArg (Fin.val : Fin (h - 1) → Nat) heq)) ?_
            intro a _; exact ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt⟩, Fin.ext rfl⟩
        _ = h - 1 := by simp
    have hlt_x₀ : countLt x₀ (h - 1) = h - 1 := by
      calc countLt x₀ (h - 1)
          = (Finset.univ.filter fun j : Fin (n - 1) => (otherVal j).val < h - 1).card := by
            unfold countLt
            refine Finset.card_bij (fun i hi => e ⟨i, by
                intro heq; have hm := (Finset.mem_filter.mp hi).2
                subst heq; simp only [x₀, ↓reduceDIte] at hm; omega⟩) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hne : i ≠ i₀ := by intro heq; subst heq; simp only [x₀, ↓reduceDIte] at hi; omega
              simp only [x₀, hne, ↓reduceDIte] at hi; exact hi
            · intro i₁ _ i₂ _ heq; exact congrArg Subtype.val (e.injective heq)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨(e.symm j).1, ?_, by simp⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₀, (e.symm j).2, ↓reduceDIte]
              simpa using hj
        _ = h - 1 := hcnt_other
    have hle_x₀ : countLe x₀ (h - 1) = h := by
      rw [countLe_eq_countLt_add_countEq, hlt_x₀]
      have heq1 : countEq x₀ (h - 1) = 1 := by
        unfold countEq
        have hs : Finset.univ.filter (fun i : Fin n => (x₀ i).val = h - 1) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hi : i = i₀
          · subst hi; simp [x₀]
          · simp only [x₀, hi, ↓reduceDIte, iff_false]; exact (hother_ne _).1
        rw [hs, Finset.card_singleton]
      omega
    have hlt_x₁ : countLt x₁ h = h - 1 := by
      calc countLt x₁ h
          = (Finset.univ.filter fun j : Fin (n - 1) => (otherVal j).val < h - 1).card := by
            unfold countLt
            refine Finset.card_bij (fun i hi => e ⟨i, by
                intro heq; have hm := (Finset.mem_filter.mp hi).2
                subst heq; simp only [x₁, ↓reduceDIte] at hm; omega⟩) ?_ ?_ ?_
            · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
              have hne : i ≠ i₀ := by intro heq; subst heq; simp only [x₁, ↓reduceDIte] at hi; omega
              simp only [x₁, hne, ↓reduceDIte] at hi
              dsimp only [otherVal] at hi ⊢; split_ifs at hi ⊢ <;> dsimp only at hi ⊢ <;> omega
            · intro i₁ _ i₂ _ heq; exact congrArg Subtype.val (e.injective heq)
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              refine ⟨(e.symm j).1, ?_, by simp⟩
              have he_eq : e ⟨(e.symm j).1, (e.symm j).2⟩ = j := by simp
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, x₁, (e.symm j).2, ↓reduceDIte, he_eq]
              dsimp only [otherVal] at hj ⊢; split_ifs at hj ⊢ <;> dsimp only at hj ⊢ <;> omega
        _ = h - 1 := hcnt_other
    have hle_x₁ : countLe x₁ h = h := by
      rw [countLe_eq_countLt_add_countEq, hlt_x₁]
      have heq1 : countEq x₁ h = 1 := by
        unfold countEq
        have hs : Finset.univ.filter (fun i : Fin n => (x₁ i).val = h) = {i₀} := by
          ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
          by_cases hi : i = i₀
          · subst hi; simp [x₁]
          · simp only [x₁, hi, ↓reduceDIte, iff_false]; exact (hother_ne _).2
        rw [hs, Finset.card_singleton]
      omega
    have hm₀ : medianVal n x₀ = h - 1 := by
      unfold medianVal
      rw [orderStatVal_eq_iff (by omega) x₀ (by omega : n / 2 - 1 < n)]
      exact ⟨by omega, by omega, by omega⟩
    have hm₁ : medianVal n x₁ = h := by
      unfold medianVal
      rw [orderStatVal_eq_iff (by omega) x₁ (by omega : n / 2 - 1 < n)]
      exact ⟨by omega, by omega, by omega⟩
    have hagree : ∀ t : Fin T, x₀ (bp.queryIdx t) = x₁ (bp.queryIdx t) := fun t => by
      dsimp only [x₀, x₁]; simp only [hi₀ t, ↓reduceDIte]
    have hev : bp.eval x₀ = bp.eval x₁ := bp.eval_eq_of_agree x₀ x₁ hagree
    rw [hcorr x₀ hx₀_inj, hcorr x₁ hx₁_inj] at hev
    unfold medianBit at hev; rw [hm₀, hm₁] at hev
    have hpar : ((h - 1) % 2 == 1) ≠ (h % 2 == 1) := by
      have : h - 1 + 1 = h := by omega
      cases hmod : h % 2 with
      | zero => have : (h - 1) % 2 = 1 := by omega
                rw [this]; decide
      | succ r => have : r = 0 := by omega
                  subst this; have : (h - 1) % 2 = 0 := by omega
                  rw [this]; decide
    exact hpar hev
  refine ⟨hsurj, ?_⟩
  have hle := Fintype.card_le_of_surjective bp.queryIdx hsurj
  simpa using hle

end ObliviousDPBPModel

/-! ## Section 2: Segment Coloring (`Proposition 4`) & Even-`N` Reduction (`Lemma 5`) -/

section Proposition4AndLemma5

/-- Printed unrounded BLP15 `Lemma 5` subproblem size `⌈n / C(4k², 2k)⌉`, which can be odd even
when `n` is even (e.g., `blp15PrintedN 14 1 = 3`). -/
def blp15PrintedN (n k : Nat) : Nat :=
  (n + (4 * k ^ 2).choose (2 * k) - 1) / (4 * k ^ 2).choose (2 * k)

/-- Repaired even BLP15 `Lemma 5` subproblem size `2 * ⌈n / (2 * C(4k², 2k))⌉`, guaranteeing both
`2 ∣ lemma5EvenN n k` and `2 ∣ (n - lemma5EvenN n k)` for all even `n ≥ 2` and `k ≥ 1`. -/
def lemma5EvenN (n k : Nat) : Nat :=
  2 * ((n + 2 * (4 * k ^ 2).choose (2 * k) - 1) / (2 * (4 * k ^ 2).choose (2 * k)))

/-- Explicit kernel `decide` refutation of the printed odd subproblem size at `(n, k) = (14, 1)`:
`blp15PrintedN 14 1 = 3` (odd), whereas `lemma5EvenN 14 1 = 4` (even). -/
theorem lemma5_printedN_odd_refutation_14_1 :
    blp15PrintedN 14 1 = 3 ∧ ¬(2 ∣ blp15PrintedN 14 1) ∧
    lemma5EvenN 14 1 = 4 ∧ 2 ∣ lemma5EvenN 14 1 := by
  decide

/-- Monotonicity of `m.choose j` for `j ≤ m / 2`: `j₁ ≤ j₂ → 2 * j₂ ≤ m → m.choose j₁ ≤ m.choose j₂`. -/
theorem choose_mono_le_half {m j₁ j₂ : Nat} (hle : j₁ ≤ j₂) (hhalf : 2 * j₂ ≤ m) :
    m.choose j₁ ≤ m.choose j₂ := by
  induction j₂ with
  | zero => have : j₁ = 0 := by omega
            subst this; exact le_refl _
  | succ j ih =>
      by_cases heq : j₁ = j + 1
      · subst heq; exact le_refl _
      · refine le_trans (ih (by omega) (by omega)) ?_
        have hstep := Nat.choose_succ_right_eq m j
        have h1 : j + 1 ≤ m - j := by omega
        have h2 : m.choose j * (j + 1) ≤ m.choose j * (m - j) := Nat.mul_le_mul_left _ h1
        rw [← hstep] at h2
        exact Nat.le_of_mul_le_mul_right h2 (Nat.succ_pos j)

/-- Lower and upper bounds on the binomial denominator `C = (4 * k ^ 2).choose (2 * k)` for `1 ≤ k`:
`6 * k ≤ C` and `C ≤ 2 ^ (4 * k ^ 2)`. -/
theorem choose_4k2_2k_bounds {k : Nat} (hk : 1 ≤ k) :
    6 * k ≤ (4 * k ^ 2).choose (2 * k) ∧ (4 * k ^ 2).choose (2 * k) ≤ 2 ^ (4 * k ^ 2) := by
  refine ⟨?_, ?_⟩
  · by_cases hk1 : k = 1
    · subst hk1; decide
    · have hk2 : 2 ≤ k := by omega
      have hhalf : 2 * (2 * k) ≤ 4 * k ^ 2 := by nlinarith
      have hge := choose_mono_le_half (m := 4 * k ^ 2) (j₁ := 2) (j₂ := 2 * k) (by omega) hhalf
      have hc2 : (4 * k ^ 2).choose 2 = 2 * k ^ 2 * (4 * k ^ 2 - 1) := by
        rw [Nat.choose_two_right]
        have hmul : 4 * k ^ 2 * (4 * k ^ 2 - 1) = 2 * (2 * k ^ 2 * (4 * k ^ 2 - 1)) := by ring
        rw [hmul, Nat.mul_div_cancel_left _ (by decide)]
      have h6 : 6 * k ≤ 2 * k ^ 2 * (4 * k ^ 2 - 1) := by
        let f : Nat := 4 * k ^ 2 - 1
        have h4k2 : 16 ≤ 4 * k ^ 2 := by nlinarith
        have h1 : 15 ≤ f := by dsimp only [f]; omega
        have h2 : 2 * k ≤ 2 * k ^ 2 := by nlinarith
        change 6 * k ≤ 2 * k ^ 2 * f
        nlinarith
      omega
  · have hsum := Nat.sum_range_choose (4 * k ^ 2)
    have hmem : 2 * k ∈ Finset.range (4 * k ^ 2 + 1) := Finset.mem_range.mpr (by nlinarith)
    exact le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hmem) (le_of_eq hsum)

/-- Exact structural specification of `lemma5EvenN n k` for every even `n ≥ 2` and `k ≥ 1`. -/
theorem lemma5EvenN_spec {n k : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k) :
    let N := lemma5EvenN n k
    let C := (4 * k ^ 2).choose (2 * k)
    2 ∣ N ∧ 2 ∣ (n - N) ∧ 2 ≤ N ∧ N ≤ n ∧ n ≤ C * N ∧ n ≤ 2 ^ (4 * k ^ 2) * N := by
  have ⟨hC6, hC2⟩ := choose_4k2_2k_bounds hk
  have hCpos : 1 ≤ (4 * k ^ 2).choose (2 * k) := by omega
  have ⟨q, hq⟩ := hn
  let C := (4 * k ^ 2).choose (2 * k)
  let H := (n + 2 * C - 1) / (2 * C)
  have hH_pos : 1 ≤ H := by
    dsimp only [H]
    rw [Nat.le_div_iff_mul_le (by omega : 0 < 2 * C)]; omega
  have hH_le_q : H ≤ q := by
    dsimp only [H]
    have hlt : n + 2 * C - 1 < (q + 1) * (2 * C) := by
      have : (q + 1) * (2 * C) = 2 * C * q + 2 * C := by ring
      have : 2 * q ≤ 2 * C * q := by nlinarith
      omega
    exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * C)).mpr hlt)
  have hn_le : n ≤ C * (2 * H) := by
    have hdiv := Nat.div_add_mod (n + 2 * C - 1) (2 * C)
    have hmod := Nat.mod_lt (n + 2 * C - 1) (by omega : 0 < 2 * C)
    have hmul : C * (2 * H) = 2 * C * H := by ring
    dsimp only [H] at hmul ⊢; omega
  have hN_eq : lemma5EvenN n k = 2 * H := rfl
  rw [hN_eq]
  refine ⟨⟨H, rfl⟩, ⟨q - H, by omega⟩, by omega, by omega, hn_le, le_trans hn_le (Nat.mul_le_mul_right _ hC2)⟩

/-- Helper extending any subset `S ⊆ univ : Finset (Fin r)` of card `≤ d` (with `d ≤ r`) to a
`d`-element subset `P` containing `S`. -/
theorem exists_superset_card_eq {r d : Nat} (hd : d ≤ r) (S : Finset (Fin r)) (hS : S.card ≤ d) :
    ∃ P : Finset (Fin r), S ⊆ P ∧ P.card = d := by
  have hcompl : d - S.card ≤ (Finset.univ \ S).card := by
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcompl
  refine ⟨S ∪ T, Finset.subset_union_left, ?_⟩
  have hdisj : Disjoint S T := Disjoint.mono_right hTsub disjoint_sdiff_self_right
  rw [Finset.card_union_of_disjoint hdisj, hTcard]; omega

/-- **BLP15 Proposition 4 (Segment Coloring with Repaired Even `N`):**
For any even `n ≥ 2`, `k ≥ 1`, length `T ≤ k * n`, and oblivious query sequence
`queryIdx : Fin T → Fin n`, let `H := lemma5EvenN n k / 2`. Then there exist disjoint index sets
`A_idx, B_idx ⊆ Fin n` of card `H` and a Boolean layer coloring `owner : Fin T → Bool` with at most
`4 * k` switches (`owner t ≠ owner (t + 1)`) such that every query to `A_idx` occurs on `true`
layers and every query to `B_idx` occurs on `false` layers. -/
theorem proposition4_segment_coloring {n k T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hT : T ≤ k * n) (queryIdx : Fin T → Fin n) :
    let H := lemma5EvenN n k / 2
    ∃ (A_idx B_idx : Finset (Fin n)) (owner : Fin T → Bool),
      Disjoint A_idx B_idx ∧ A_idx.card = H ∧ B_idx.card = H ∧
      (Finset.univ.filter fun t : Fin T =>
        ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card ≤ 4 * k ∧
      (∀ t : Fin T, queryIdx t ∈ A_idx → owner t = true) ∧
      (∀ t : Fin T, queryIdx t ∈ B_idx → owner t = false) := by
  classical
  have hspec := lemma5EvenN_spec hn hn2 hk
  let C := (4 * k ^ 2).choose (2 * k)
  have ⟨hC6, _⟩ := choose_4k2_2k_bounds hk
  let H := lemma5EvenN n k / 2
  have h2H : 2 * H = lemma5EvenN n k := by
    have ⟨q, hq⟩ := hspec.1; dsimp only [H]; omega
  have hH_pos : 1 ≤ H := by omega
  have h2H_le : 2 * H ≤ n := by omega
  by_cases hH1 : H = 1
  · -- Case 1 (`H = 1`): averaging yields a coordinate `i₀` queried at most `k` times.
    have hex_i₀ : ∃ i₀ : Fin n, (Finset.univ.filter fun t : Fin T => queryIdx t = i₀).card ≤ k := by
      by_contra hall; push Not at hall
      have hsum : ∑ i : Fin n, (Finset.univ.filter fun t : Fin T => queryIdx t = i).card = T := by
        simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
        calc ∑ t : Fin T, ∑ i : Fin n, (if queryIdx t = i then 1 else 0)
            = ∑ _t : Fin T, 1 := Finset.sum_congr rfl fun t _ => by simp
          _ = T := by simp
      have hlb : (k + 1) * n ≤ ∑ i : Fin n, (Finset.univ.filter fun t : Fin T => queryIdx t = i).card := by
        calc (k + 1) * n = ∑ _i : Fin n, (k + 1) := by simp [Nat.mul_comm]
          _ ≤ _ := Finset.sum_le_sum fun i _ => hall i
      nlinarith
    obtain ⟨i₀, hi₀⟩ := hex_i₀
    have hex_i₁ : ∃ i₁ : Fin n, i₁ ≠ i₀ := by
      have hne : (Finset.univ.erase i₀).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨i₁, hi₁⟩ := hne; exact ⟨i₁, (Finset.mem_erase.mp hi₁).1⟩
    obtain ⟨i₁, hi₁⟩ := hex_i₁
    let owner : Fin T → Bool := fun t => decide (queryIdx t = i₀)
    have hH_val : lemma5EvenN n k / 2 = 1 := hH1
    refine ⟨{i₀}, {i₁}, owner, Finset.disjoint_singleton.mpr hi₁.symm, by rw [Finset.card_singleton, hH_val],
      by rw [Finset.card_singleton, hH_val], ?_,
      fun t ht => by simp only [Finset.mem_singleton] at ht; simp [owner, ht],
      fun t ht => by simp only [Finset.mem_singleton] at ht; simp [owner, ht, hi₁]⟩
    -- Every switch `t` maps injectively into `Q ⊕ Q` where `Q = {t | queryIdx t = i₀}`.
    let Q := Finset.univ.filter fun t : Fin T => queryIdx t = i₀
    let Sw := Finset.univ.filter fun t : Fin T => ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩
    have hsw_le : Sw.card ≤ Q.card + Q.card := by
      have hbij : Sw.card ≤ (Finset.disjSum Q Q).card := by
        refine Finset.card_le_card_of_injOn
          (fun t => if owner t then Sum.inl t else
            if h : t.val + 1 < T then Sum.inr ⟨t.val + 1, h⟩ else Sum.inl t) ?_ ?_
        · intro t ht
          simp only [Finset.mem_coe, Sw, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          obtain ⟨hnext, hne⟩ := ht
          by_cases ho : owner t = true
          · simp only [ho, ↓reduceIte]
            exact Finset.mem_coe.mpr (Finset.mem_disjSum.mpr
              (Or.inl ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true ho⟩, rfl⟩))
          · have ho_f : owner t = false := Bool.eq_false_iff.mpr ho
            have ho_next : owner ⟨t.val + 1, hnext⟩ = true := by
              cases h2 : owner ⟨t.val + 1, hnext⟩
              · rw [ho_f, h2] at hne; exact absurd rfl hne
              · rfl
            simp only [ho_f, Bool.false_eq_true, ↓reduceIte, hnext, ↓reduceDIte]
            exact Finset.mem_coe.mpr (Finset.mem_disjSum.mpr
              (Or.inr ⟨⟨t.val + 1, hnext⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, of_decide_eq_true ho_next⟩, rfl⟩))
        · intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_coe, Sw, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          obtain ⟨hn1, _⟩ := ht₁; obtain ⟨hn2, _⟩ := ht₂
          by_cases h1 : owner t₁ = true <;> by_cases h2 : owner t₂ = true <;>
            simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hn1, hn2, ↓reduceDIte] at heq
          · exact Sum.inl.inj heq
          · cases heq
          · cases heq
          · exact Fin.ext (by have := congrArg Fin.val (Sum.inr.inj heq); dsimp only at this; omega)
      rwa [Finset.card_disjSum] at hbij
    have hQk : Q.card ≤ k := by dsimp only [Q]; exact hi₀
    exact le_trans hsw_le (by omega)
  · -- Case 2 (`2 ≤ H`, so `2 * C < n` and `12 * k < n`).
    have hH2 : 2 ≤ H := by omega
    by_cases hT0 : T = 0
    · subst hT0
      obtain ⟨A_idx, _, hAcard⟩ := Finset.exists_subset_card_eq (show H ≤ (Finset.univ : Finset (Fin n)).card by
        simp; omega)
      have hrem : H ≤ (Finset.univ \ A_idx).card := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, hAcard]; omega
      obtain ⟨B_idx, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hrem
      exact ⟨A_idx, B_idx, fun _ => true, Disjoint.mono_right hBsub disjoint_sdiff_self_right,
        hAcard, hBcard, by simp, fun t => Fin.elim0 t, fun t => Fin.elim0 t⟩
    · have hTpos : 1 ≤ T := by omega
      let r : Nat := 4 * k ^ 2
      have hr_pos : 1 ≤ r := by dsimp only [r]; nlinarith
      have h2k_le_r : 2 * k ≤ r := by dsimp only [r]; nlinarith
      let len : Nat := (T + r - 1) / r
      have hlen_pos : 1 ≤ len := by
        dsimp only [len]; rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]; omega
      have hT_le_rlen : T ≤ r * len := by
        have hdiv := Nat.div_add_mod (T + r - 1) r
        have hmod := Nat.mod_lt (T + r - 1) (by omega : 0 < r)
        dsimp only [len]; omega
      have hrlen_ub : r * len ≤ k * n + r - 1 := by
        have hdiv := Nat.div_mul_le_self (T + r - 1) r
        have hcomm : r * len = len * r := Nat.mul_comm r len
        dsimp only [len] at hcomm ⊢; omega
      let segOf : Fin T → Fin r := fun t =>
        ⟨t.val / len, (Nat.div_lt_iff_lt_mul hlen_pos).mpr (lt_of_lt_of_le t.isLt hT_le_rlen)⟩
      have hseg_mono : ∀ t₁ t₂ : Fin T, t₁.val ≤ t₂.val → (segOf t₁).val ≤ (segOf t₂).val :=
        fun _ _ hle => Nat.div_le_div_right hle
      have hseg_card : ∀ s : Fin r, (Finset.univ.filter fun t : Fin T => segOf t = s).card ≤ len := by
        intro s
        have hbij : (Finset.univ.filter fun t : Fin T => segOf t = s).card ≤
            (Finset.univ : Finset (Fin len)).card := by
          refine Finset.card_le_card_of_injOn (fun t => ⟨t.val % len, Nat.mod_lt _ hlen_pos⟩)
            (fun _ _ => Finset.mem_univ _) ?_
          intro t₁ ht₁ t₂ ht₂ heq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
          have hd1 : t₁.val / len = s.val := congrArg Fin.val ht₁
          have hd2 : t₂.val / len = s.val := congrArg Fin.val ht₂
          have hm : t₁.val % len = t₂.val % len := congrArg Fin.val heq
          have h1 := Nat.div_add_mod t₁.val len
          have h2 := Nat.div_add_mod t₂.val len
          rw [hd1] at h1; rw [hd2] at h2
          exact Fin.ext (by omega)
        simpa using hbij
      let segsOf (i : Fin n) : Finset (Fin r) := (Finset.univ.filter fun t : Fin T => queryIdx t = i).image segOf
      let Light : Finset (Fin n) := Finset.univ.filter fun i : Fin n => (segsOf i).card ≤ 2 * k
      have hLight_card : n / 2 ≤ Light.card := by
        let Heavy : Finset (Fin n) := Finset.univ.filter fun i : Fin n => 2 * k < (segsOf i).card
        have hsum_segs : ∑ i : Fin n, (segsOf i).card ≤ T := by
          calc ∑ i : Fin n, (segsOf i).card
              ≤ ∑ i : Fin n, (Finset.univ.filter fun t : Fin T => queryIdx t = i).card :=
                Finset.sum_le_sum fun i _ => Finset.card_image_le
            _ = T := by
                simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
                calc ∑ t : Fin T, ∑ i : Fin n, (if queryIdx t = i then 1 else 0)
                    = ∑ _t : Fin T, 1 := Finset.sum_congr rfl fun t _ => by simp
                  _ = T := by simp
        have hHeavy_mul : (2 * k + 1) * Heavy.card ≤ k * n := by
          calc (2 * k + 1) * Heavy.card = ∑ _i ∈ Heavy, (2 * k + 1) := by simp [Nat.mul_comm]
            _ ≤ ∑ i ∈ Heavy, (segsOf i).card := Finset.sum_le_sum fun i hi => (Finset.mem_filter.mp hi).2
            _ ≤ ∑ i : Fin n, (segsOf i).card := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
            _ ≤ T := hsum_segs
            _ ≤ k * n := hT
        have hdisj : Disjoint Light Heavy := Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
        have hunion : Light ∪ Heavy = Finset.univ := by
          ext i; simp only [Light, Heavy, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
          omega
        have htot : Light.card + Heavy.card = n := by
          rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
        have ⟨q, hq⟩ := hn
        have hkn : k * n = 2 * k * q := by rw [hq]; ring
        have h2k_le : 2 * k * Heavy.card + Heavy.card ≤ 2 * k * q := by
          have : (2 * k + 1) * Heavy.card = 2 * k * Heavy.card + Heavy.card := by ring
          linarith
        have hH_le_q : Heavy.card ≤ q := by nlinarith
        omega
      let padSeg (i : Fin n) : Finset (Fin r) :=
        if hi : i ∈ Light then
          Classical.choose (exists_superset_card_eq h2k_le_r (segsOf i) (Finset.mem_filter.mp hi).2)
        else Classical.choose (exists_superset_card_eq h2k_le_r ∅ (by simp))
      have hpad_sub : ∀ i ∈ Light, segsOf i ⊆ padSeg i := fun i hi => by
        dsimp only [padSeg]; simp only [hi, ↓reduceDIte]
        exact (Classical.choose_spec (exists_superset_card_eq h2k_le_r (segsOf i) (Finset.mem_filter.mp hi).2)).1
      have hpad_card : ∀ i : Fin n, (padSeg i).card = 2 * k := fun i => by
        dsimp only [padSeg]; split_ifs with hi
        · exact (Classical.choose_spec (exists_superset_card_eq h2k_le_r (segsOf i) (Finset.mem_filter.mp hi).2)).2
        · exact (Classical.choose_spec (exists_superset_card_eq h2k_le_r ∅ (by simp))).2
      let U : Finset (Finset (Fin r)) := Finset.powersetCard (2 * k) Finset.univ
      have hU_card : U.card = C := by
        dsimp only [U, C, r]; rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      -- Pigeonhole over `U` yields a `2k`-subset `Pstar` with fiber of card `≥ H`.
      have hex_P : ∃ Pstar ∈ U, H ≤ (Light.filter fun i => padSeg i = Pstar).card := by
        by_contra hall; push Not at hall
        have hsum : ∑ P ∈ U, (Light.filter fun i => padSeg i = P).card = Light.card := by
          simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
          calc ∑ i ∈ Light, ∑ P ∈ U, (if padSeg i = P then 1 else 0)
              = ∑ _i ∈ Light, 1 := Finset.sum_congr rfl fun i _ => by
                  have hmem : padSeg i ∈ U := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hpad_card i⟩
                  rw [Finset.sum_eq_single (padSeg i)]
                  · simp
                  · intro P _ hne; simp [hne.symm]
                  · intro hnm; exact absurd hmem hnm
            _ = Light.card := by simp
        have hlt : Light.card ≤ C * (H - 1) := by
          rw [← hsum]
          calc ∑ P ∈ U, (Light.filter fun i => padSeg i = P).card
              ≤ ∑ _P ∈ U, (H - 1) := Finset.sum_le_sum fun P hP => Nat.le_sub_one_of_lt (hall P hP)
            _ = C * (H - 1) := by rw [Finset.sum_const, hU_card, smul_eq_mul]
        have ⟨q, hq⟩ := hn
        have hH_ge : C * (H - 1) < q := by
          have hH_def : H = (2 * q + 2 * C - 1) / (2 * C) := by
            dsimp only [H, lemma5EvenN]; rw [hq, Nat.mul_div_cancel_left _ (by decide)]
          have h1 : 2 * C * H ≤ 2 * q + 2 * C - 1 := by
            rw [hH_def]; exact Nat.mul_div_le (2 * q + 2 * C - 1) (2 * C)
          have h2 : 2 * C * (H - 1) + 2 * C = 2 * C * H := by
            rw [← Nat.mul_add_one, Nat.sub_add_cancel hH_pos]
          have hCpos : 1 ≤ C := by omega
          have hassoc : 2 * (C * (H - 1)) = 2 * C * (H - 1) := by ring
          have h3 : 2 * (C * (H - 1)) < 2 * q := by omega
          omega
        omega
      obtain ⟨Pstar, hPstar_mem, hFcard⟩ := hex_P
      have hPstar_card : Pstar.card = 2 * k := (Finset.mem_powersetCard.mp hPstar_mem).2
      obtain ⟨A_idx, hAsub, hAcard⟩ := Finset.exists_subset_card_eq hFcard
      let owner : Fin T → Bool := fun t => decide (segOf t ∈ Pstar)
      -- Count queries during `owner t = true` layers: `< n / 2 + 2 * k`.
      let QA : Finset (Fin n) := (Finset.univ.filter fun t : Fin T => owner t = true).image queryIdx
      have hQA_card : QA.card < n / 2 + 2 * k := by
        have hstep1 : QA.card ≤ (Finset.univ.filter fun t : Fin T => segOf t ∈ Pstar).card := by
          refine le_trans Finset.card_image_le (Finset.card_le_card fun t ht => ?_)
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, owner, decide_eq_true_eq] at ht ⊢; exact ht
        have hstep2 : (Finset.univ.filter fun t : Fin T => segOf t ∈ Pstar).card ≤ 2 * k * len := by
          have hpart : (Finset.univ.filter fun t : Fin T => segOf t ∈ Pstar).card =
              ∑ s ∈ Pstar, (Finset.univ.filter fun t : Fin T => segOf t = s).card := by
            simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun t _ => ?_
            by_cases hm : segOf t ∈ Pstar
            · simp only [hm, ↓reduceIte]
              rw [Finset.sum_eq_single (segOf t)]
              · simp
              · intro s _ hne; simp [hne.symm]
              · intro hnm; exact absurd hm hnm
            · simp only [hm, ↓reduceIte]
              symm; refine Finset.sum_eq_zero fun s hs => ?_
              have hne : segOf t ≠ s := fun heq => hm (heq ▸ hs)
              simp [hne]
          rw [hpart]
          calc ∑ s ∈ Pstar, (Finset.univ.filter fun t : Fin T => segOf t = s).card
              ≤ ∑ _s ∈ Pstar, len := Finset.sum_le_sum fun s _ => hseg_card s
            _ = 2 * k * len := by rw [Finset.sum_const, hPstar_card, smul_eq_mul]
        have hmul_lt : 2 * k * (2 * k * len) < 2 * k * (n / 2 + 2 * k) := by
          have ⟨q, hq⟩ := hn
          have h1 : 2 * k * (2 * k * len) = r * len := by dsimp only [r]; ring
          have hnq : n / 2 = q := by omega
          have h2 : 2 * k * (n / 2 + 2 * k) = k * n + r := by rw [hnq, hq]; dsimp only [r]; ring
          omega
        exact lt_of_le_of_lt (le_trans hstep1 hstep2) (Nat.lt_of_mul_lt_mul_left hmul_lt)
      -- Show `2 * H + 2 * k ≤ n / 2`, guaranteeing enough room for `B_idx` disjoint from `A_idx ∪ QA`.
      have hroom : H ≤ (Finset.univ \ (A_idx ∪ QA)).card := by
        have ⟨q, hq⟩ := hn
        have hC_lt_q : C < q := by
          have hH_def : H = (2 * q + 2 * C - 1) / (2 * C) := by
            dsimp only [H, lemma5EvenN]; rw [hq, Nat.mul_div_cancel_left _ (by decide)]
          by_contra hge; push Not at hge
          have hle1 : H ≤ 1 := by
            rw [hH_def]; exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by omega : 0 < 2 * C)).mpr (by omega))
          omega
        have hCH : C * H ≤ q + C - 1 := by
          have hH_def : H = (2 * q + 2 * C - 1) / (2 * C) := by
            dsimp only [H, lemma5EvenN]; rw [hq, Nat.mul_div_cancel_left _ (by decide)]
          have h1 : 2 * C * H ≤ 2 * q + 2 * C - 1 := by
            rw [hH_def]; exact Nat.mul_div_le (2 * q + 2 * C - 1) (2 * C)
          have hassoc : 2 * C * H = 2 * (C * H) := by ring
          omega
        have h6H : 6 * H ≤ q + C - 1 := le_trans (Nat.mul_le_mul_right H (by omega : 6 ≤ C)) hCH
        have hnq : n / 2 = q := by omega
        have h2H2k : 2 * H + 2 * k ≤ n / 2 := by rw [hnq]; omega
        have hunion_le : (A_idx ∪ QA).card ≤ A_idx.card + QA.card := Finset.card_union_le _ _
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]; omega
      obtain ⟨B_idx, hBsub, hBcard⟩ := Finset.exists_subset_card_eq hroom
      have hdisjAB : Disjoint A_idx B_idx :=
        Disjoint.mono_right (le_trans hBsub (Finset.sdiff_subset_sdiff (le_refl _) Finset.subset_union_left))
          disjoint_sdiff_self_right
      refine ⟨A_idx, B_idx, owner, hdisjAB, hAcard, hBcard, ?_, ?_, ?_⟩
      · -- At most `2 * Pstar.card = 4 * k` switches via injection into `Pstar ⊕ Pstar`.
        let Sw := Finset.univ.filter fun t : Fin T => ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩
        have hsw_le : Sw.card ≤ (Finset.disjSum Pstar Pstar).card := by
          refine Finset.card_le_card_of_injOn
            (fun t => if owner t then Sum.inl (segOf t) else
              if h : t.val + 1 < T then Sum.inr (segOf ⟨t.val + 1, h⟩) else Sum.inl (segOf t)) ?_ ?_
          · intro t ht
            simp only [Finset.mem_coe, Sw, Finset.mem_filter, Finset.mem_univ, true_and] at ht
            obtain ⟨hnext, hne⟩ := ht
            by_cases ho : owner t = true
            · simp only [ho, ↓reduceIte]
              exact Finset.mem_coe.mpr (Finset.mem_disjSum.mpr (Or.inl ⟨segOf t, of_decide_eq_true ho, rfl⟩))
            · have ho_f : owner t = false := Bool.eq_false_iff.mpr ho
              have ho_next : owner ⟨t.val + 1, hnext⟩ = true := by
                cases h2 : owner ⟨t.val + 1, hnext⟩
                · rw [ho_f, h2] at hne; exact absurd rfl hne
                · rfl
              simp only [ho_f, Bool.false_eq_true, ↓reduceIte, hnext, ↓reduceDIte]
              exact Finset.mem_coe.mpr
                (Finset.mem_disjSum.mpr (Or.inr ⟨segOf ⟨t.val + 1, hnext⟩, of_decide_eq_true ho_next, rfl⟩))
          · intro t₁ ht₁ t₂ ht₂ heq
            simp only [Finset.mem_coe, Sw, Finset.mem_filter, Finset.mem_univ, true_and] at ht₁ ht₂
            obtain ⟨hn1, hne1⟩ := ht₁; obtain ⟨hn2, hne2⟩ := ht₂
            by_cases h1 : owner t₁ = true <;> by_cases h2 : owner t₂ = true <;>
              simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, hn1, hn2, ↓reduceDIte] at heq
            · have hseg : segOf t₁ = segOf t₂ := Sum.inl.inj heq
              by_contra hne_t
              rcases lt_or_gt_of_ne (fun hv => hne_t (Fin.ext hv)) with hlt | hgt
              · have hm1 := hseg_mono t₁ ⟨t₁.val + 1, hn1⟩ (Nat.le_succ t₁.val)
                have hm2 := hseg_mono ⟨t₁.val + 1, hn1⟩ t₂ (Nat.succ_le_of_lt hlt)
                have hs : segOf ⟨t₁.val + 1, hn1⟩ = segOf t₁ := Fin.ext (by have := congrArg Fin.val hseg; omega)
                have ho' : owner ⟨t₁.val + 1, hn1⟩ = true := by dsimp only [owner]; rw [hs]; exact h1
                rw [h1, ho'] at hne1; exact hne1 rfl
              · have hm1 := hseg_mono t₂ ⟨t₂.val + 1, hn2⟩ (Nat.le_succ t₂.val)
                have hm2 := hseg_mono ⟨t₂.val + 1, hn2⟩ t₁ (Nat.succ_le_of_lt hgt)
                have hs : segOf ⟨t₂.val + 1, hn2⟩ = segOf t₂ := Fin.ext (by have := congrArg Fin.val hseg; omega)
                have ho' : owner ⟨t₂.val + 1, hn2⟩ = true := by dsimp only [owner]; rw [hs]; exact h2
                rw [h2, ho'] at hne2; exact hne2 rfl
            · cases heq
            · cases heq
            · have hseg : segOf ⟨t₁.val + 1, hn1⟩ = segOf ⟨t₂.val + 1, hn2⟩ := Sum.inr.inj heq
              have h1f : owner t₁ = false := Bool.eq_false_iff.mpr h1
              have h2f : owner t₂ = false := Bool.eq_false_iff.mpr h2
              have ho1n : owner ⟨t₁.val + 1, hn1⟩ = true := by
                cases hv : owner ⟨t₁.val + 1, hn1⟩
                · rw [h1f, hv] at hne1; exact absurd rfl hne1
                · rfl
              have ho2n : owner ⟨t₂.val + 1, hn2⟩ = true := by
                cases hv : owner ⟨t₂.val + 1, hn2⟩
                · rw [h2f, hv] at hne2; exact absurd rfl hne2
                · rfl
              by_contra hne_t
              rcases lt_or_gt_of_ne (fun hv => hne_t (Fin.ext hv)) with hlt | hgt
              · have hm1 := hseg_mono ⟨t₁.val + 1, hn1⟩ t₂ (Nat.succ_le_of_lt hlt)
                have hm2 := hseg_mono t₂ ⟨t₂.val + 1, hn2⟩ (Nat.le_succ t₂.val)
                have hs : segOf t₂ = segOf ⟨t₁.val + 1, hn1⟩ := Fin.ext (by have := congrArg Fin.val hseg; omega)
                have ho' : owner t₂ = true := by dsimp only [owner]; rw [hs]; exact ho1n
                rw [ho'] at h2f; exact Bool.noConfusion h2f
              · have hm1 := hseg_mono ⟨t₂.val + 1, hn2⟩ t₁ (Nat.succ_le_of_lt hgt)
                have hm2 := hseg_mono t₁ ⟨t₁.val + 1, hn1⟩ (Nat.le_succ t₁.val)
                have hs : segOf t₁ = segOf ⟨t₂.val + 1, hn2⟩ := Fin.ext (by have := congrArg Fin.val hseg; omega)
                have ho' : owner t₁ = true := by dsimp only [owner]; rw [hs]; exact ho2n
                rw [ho'] at h1f; exact Bool.noConfusion h1f
        rw [Finset.card_disjSum, hPstar_card] at hsw_le
        exact le_trans hsw_le (by omega)
      · intro t ht
        have hmemF := Finset.mem_filter.mp (hAsub ht)
        have hseg_mem : segOf t ∈ segsOf (queryIdx t) :=
          Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
        have hsub : segsOf (queryIdx t) ⊆ Pstar := by rw [← hmemF.2]; exact hpad_sub _ hmemF.1
        exact decide_eq_true (hsub hseg_mem)
      · intro t ht
        have hnotQA : queryIdx t ∉ QA := by
          have hm := Finset.mem_sdiff.mp (hBsub ht)
          exact fun hq => hm.2 (Finset.mem_union_right _ hq)
        cases ho : owner t
        · rfl
        · exact False.elim (hnotQA (Finset.mem_image.mpr ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩))

/-- Contiguous monochromatic run decomposition of `owner : Fin T → Bool` built right-to-left. -/
def splitRunsAux {T : Nat} (owner : Fin T → Bool) :
    Nat → List (Bool × Nat × Nat) → List (Bool × Nat × Nat)
  | 0, acc => acc
  | t + 1, acc =>
      if ht : t < T then
        let b := owner ⟨t, ht⟩
        match acc with
        | (b', a', len') :: rest =>
            if b = b' then splitRunsAux owner t ((b', t, len' + 1) :: rest)
            else splitRunsAux owner t ((b, t, 1) :: (b', a', len') :: rest)
        | [] => splitRunsAux owner t [(b, t, 1)]
      else splitRunsAux owner t acc

/-- Validity predicate for a contiguous alternating monochromatic run list covering `[k, T)`. -/
def RunsValid {T : Nat} (owner : Fin T → Bool) : Nat → List (Bool × Nat × Nat) → Prop
  | k, [] => k = T
  | k, [(b, a, len)] =>
      a = k ∧ 1 ≤ len ∧ a + len = T ∧
      ∀ (t : Fin T), a ≤ t.val → t.val < a + len → owner t = b
  | k, (b₁, a₁, len₁) :: (b₂, a₂, len₂) :: rest =>
      a₁ = k ∧ 1 ≤ len₁ ∧ b₁ ≠ b₂ ∧ a₁ + len₁ = a₂ ∧
      (∀ (t : Fin T), a₁ ≤ t.val → t.val < a₁ + len₁ → owner t = b₁) ∧
      RunsValid owner a₂ ((b₂, a₂, len₂) :: rest)

/-- Helper proving `k < T` for the head of any non-empty `RunsValid owner k` list. -/
theorem runsValid_head_lt {T : Nat} {owner : Fin T → Bool} {k : Nat}
    {runs : List (Bool × Nat × Nat)} (hval : RunsValid owner k runs) :
    runs ≠ [] → k < T := by
  induction runs generalizing k with
  | nil => intro h; exact absurd rfl h
  | cons hd rest ih =>
      intro _
      rcases hd with ⟨b, a, len⟩
      cases rest with
      | nil => have := hval.1; have := hval.2.1; have := hval.2.2.1; omega
      | cons hd2 rest2 =>
          have hlt2 := ih hval.2.2.2.2.2 (List.cons_ne_nil _ _)
          have := hval.1; have := hval.2.1; have := hval.2.2.2.1; omega

/-- Invariant of `splitRunsAux`: preserves `RunsValid` and bounds `runs.length` by `1 + switches`. -/
theorem splitRunsAux_spec {T : Nat} (owner : Fin T → Bool) (k : Nat) (hk : k ≤ T)
    (acc : List (Bool × Nat × Nat)) (hval : RunsValid owner k acc)
    (hlen : acc.length ≤ (if k = T then 0 else 1) +
      (Finset.univ.filter fun t : Fin T =>
        k ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card) :
    RunsValid owner 0 (splitRunsAux owner k acc) ∧
    (splitRunsAux owner k acc).length ≤ (if 0 = T then 0 else 1) +
      (Finset.univ.filter fun t : Fin T =>
        0 ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card := by
  induction k generalizing acc with
  | zero => exact ⟨hval, hlen⟩
  | succ k ih =>
      have hkT : k < T := by omega
      dsimp only [splitRunsAux]; simp only [hkT, ↓reduceDIte]
      cases acc with
      | nil =>
          have hk1T : k + 1 = T := hval
          refine ih (by omega) [(owner ⟨k, hkT⟩, k, 1)] ?_ ?_
          · exact ⟨rfl, le_refl 1, hk1T, fun t h1 h2 =>
              congrArg owner (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1))⟩
          · have hne0 : k ≠ T := by omega
            simp only [List.length_singleton, hne0, ↓reduceIte]; omega
      | cons hd rest =>
          rcases hd with ⟨b', a', len'⟩
          have hk1_lt : k + 1 < T := runsValid_head_lt hval (List.cons_ne_nil _ _)
          have ha' : a' = k + 1 := by
            cases rest with
            | nil => exact hval.1
            | cons hd2 rest2 => exact hval.1
          subst ha'
          have hlen'_pos : 1 ≤ len' := by
            cases rest with
            | nil => exact hval.2.1
            | cons hd2 rest2 => exact hval.2.1
          have howner_k1 : owner ⟨k + 1, hk1_lt⟩ = b' := by
            cases rest with
            | nil => exact hval.2.2.2 ⟨k + 1, hk1_lt⟩ (le_refl _) (Nat.lt_add_of_pos_right hlen'_pos)
            | cons hd2 rest2 => exact hval.2.2.2.2.1 ⟨k + 1, hk1_lt⟩ (le_refl _) (Nat.lt_add_of_pos_right hlen'_pos)
          have hsub_sw :
              (Finset.univ.filter fun t : Fin T =>
                k + 1 ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩) ⊆
              (Finset.univ.filter fun t : Fin T =>
                k ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩) := by
            intro t ht; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
            exact ⟨by omega, ht.2⟩
          have hcard_le := Finset.card_le_card hsub_sw
          have hne_k1 : k + 1 ≠ T := by omega
          by_cases hbb : owner ⟨k, hkT⟩ = b'
          · simp only [hbb, ↓reduceIte]
            refine ih (by omega) ((b', k, len' + 1) :: rest) ?_ ?_
            · cases rest with
              | nil =>
                  refine ⟨rfl, by omega, by have := hval.2.2.1; omega, fun t h1 h2 => ?_⟩
                  by_cases htk : t.val = k
                  · have : t = ⟨k, hkT⟩ := Fin.ext htk
                    rw [this]; exact hbb
                  · exact hval.2.2.2 t (by omega) (by omega)
              | cons hd2 rest2 =>
                  refine ⟨rfl, by omega, hval.2.2.1, by have := hval.2.2.2.1; omega, fun t h1 h2 => ?_,
                    hval.2.2.2.2.2⟩
                  by_cases htk : t.val = k
                  · have : t = ⟨k, hkT⟩ := Fin.ext htk
                    rw [this]; exact hbb
                  · exact hval.2.2.2.2.1 t (by omega) (by omega)
            · have hne0 : k ≠ T := by omega
              simp only [List.length_cons, hne0, ↓reduceIte] at hlen ⊢
              simp only [hne_k1, ↓reduceIte] at hlen; omega
          · simp only [hbb, ↓reduceIte]
            refine ih (by omega) ((owner ⟨k, hkT⟩, k, 1) :: (b', k + 1, len') :: rest) ?_ ?_
            · exact ⟨rfl, le_refl 1, hbb, by omega,
                fun t h1 h2 => congrArg owner (Fin.ext (Nat.le_antisymm (Nat.lt_succ_iff.mp h2) h1)), hval⟩
            · have hne0 : k ≠ T := by omega
              have hk_mem : ⟨k, hkT⟩ ∈ Finset.univ.filter (fun t : Fin T =>
                  k ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]
                refine ⟨le_refl k, hk1_lt, ?_⟩
                rw [howner_k1]; exact hbb
              have hk_not : ⟨k, hkT⟩ ∉ Finset.univ.filter (fun t : Fin T =>
                  k + 1 ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩) := by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
              have hcard_lt : (Finset.univ.filter fun t : Fin T =>
                    k + 1 ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card + 1 ≤
                  (Finset.univ.filter fun t : Fin T =>
                    k ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card :=
                Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub_sw, fun heq => hk_not (heq ▸ hk_mem)⟩)
              simp only [List.length_cons, hne0, hne_k1, ↓reduceIte] at hlen ⊢; omega

/-- Message budget list generated from a run decomposition: `m` bits for every non-final run and
`1` bit for the final run (or `[]` if `runs = []`). -/
def runBudgets (m : Nat) : List (Bool × Nat × Nat) → List Nat
  | [] => []
  | [_] => [1]
  | _ :: r2 :: rest => m :: runBudgets m (r2 :: rest)

/-- `runBudgets` preserves length, bounds every entry by `m` (when `1 ≤ m`), and ends in `1`. -/
theorem runBudgets_spec {m : Nat} (hm : 1 ≤ m) (runs : List (Bool × Nat × Nat)) :
    (runBudgets m runs).length = runs.length ∧
    (∀ b ∈ runBudgets m runs, b ≤ m) ∧
    (∀ hne : runBudgets m runs ≠ [], 1 ≤ (runBudgets m runs).getLast hne) := by
  induction runs with
  | nil => exact ⟨rfl, fun _ h => by simp [runBudgets] at h, fun h => absurd rfl h⟩
  | cons r1 rest ih =>
      cases rest with
      | nil =>
          refine ⟨rfl, fun b hb => by simp [runBudgets] at hb; omega, fun _ => by simp [runBudgets]⟩
      | cons r2 rest2 =>
          refine ⟨by simp [runBudgets, ih.1], fun b hb => ?_, fun _ => ?_⟩
          · simp only [runBudgets, List.mem_cons] at hb
            rcases hb with hbm | hb'; exact le_of_eq hbm; exact ih.2.1 b hb'
          · have hne' : runBudgets m (r2 :: rest2) ≠ [] := by
              cases rest2 <;> simp [runBudgets]
            simpa [runBudgets, List.getLast_cons hne'] using ih.2.2 hne'

/-- Speaker corresponding to a Boolean layer owner (`true ↦ .alice`, `false ↦ .bob`). -/
def speakerOfBool (b : Bool) : Speaker :=
  if b then .alice else .bob

/-- Recursively simulate `bp` across a valid alternating run list `runs`, given player-local
padding completions `fillA xA` (valid on `owner = true` layers) and `fillB xB` (valid on
`owner = false` layers). -/
def simBPProto {n D T m : Nat} {X Y : Type} (bp : ObliviousDPBP n D T)
    (hm : bp.size ≤ 2 ^ m) (fillA : X → Fin n → Fin D) (fillB : Y → Fin n → Fin D) :
    (runs : List (Bool × Nat × Nat)) → (s : Speaker) → Fin bp.size →
    RoundCommProtocol X Y Bool s (runBudgets m runs)
  | [], s, u => .leaf s (bp.out u)
  | [(b, a, len)], s, u =>
      match s with
      | .alice =>
          .aliceSend 1 []
            (fun x =>
              let v := if b then bp.stateFrom (fillA x) a u len else u
              ⟨if bp.out v then 1 else 0, by split_ifs <;> decide⟩)
            (fun bit => .leaf .bob (bit.val == 1))
      | .bob =>
          .bobSend 1 []
            (fun y =>
              let v := if !b then bp.stateFrom (fillB y) a u len else u
              ⟨if bp.out v then 1 else 0, by split_ifs <;> decide⟩)
            (fun bit => .leaf .alice (bit.val == 1))
  | (b₁, a₁, len₁) :: r2 :: rest, s, u =>
      match s with
      | .alice =>
          .aliceSend m (runBudgets m (r2 :: rest))
            (fun x =>
              let v := if b₁ then bp.stateFrom (fillA x) a₁ u len₁ else u
              ⟨v.val, lt_of_lt_of_le v.isLt hm⟩)
            (fun msg =>
              let u' : Fin bp.size := if h : msg.val < bp.size then ⟨msg.val, h⟩ else bp.start
              simBPProto bp hm fillA fillB (r2 :: rest) .bob u')
      | .bob =>
          .bobSend m (runBudgets m (r2 :: rest))
            (fun y =>
              let v := if !b₁ then bp.stateFrom (fillB y) a₁ u len₁ else u
              ⟨v.val, lt_of_lt_of_le v.isLt hm⟩)
            (fun msg =>
              let u' : Fin bp.size := if h : msg.val < bp.size then ⟨msg.val, h⟩ else bp.start
              simBPProto bp hm fillA fillB (r2 :: rest) .alice u')

/-- Speaker consistency predicate tying the initial speaker `s` to the head run of `runs`. -/
def speakerMatchesRuns (s : Speaker) : List (Bool × Nat × Nat) → Prop
  | [] => True
  | (b, _, _) :: _ => s = speakerOfBool b

/-- Exact evaluation theorem for `simBPProto`: when `fillA x` agrees with `full x y` on all
`owner = true` layers and `fillB y` agrees with `full x y` on all `owner = false` layers,
`simBPProto` computes `bp.out (bp.stateFrom (full x y) k u (T - k))`. -/
theorem simBPProto_eval {n D T m : Nat} {X Y : Type} (bp : ObliviousDPBP n D T)
    (hm : bp.size ≤ 2 ^ m) (owner : Fin T → Bool)
    (fillA : X → Fin n → Fin D) (fillB : Y → Fin n → Fin D) (full : X → Y → Fin n → Fin D)
    (hA : ∀ x y (t : Fin T), owner t = true → fillA x (bp.queryIdx t) = full x y (bp.queryIdx t))
    (hB : ∀ x y (t : Fin T), owner t = false → fillB y (bp.queryIdx t) = full x y (bp.queryIdx t)) :
    ∀ (runs : List (Bool × Nat × Nat)) (k : Nat), RunsValid owner k runs →
      ∀ (s : Speaker), speakerMatchesRuns s runs →
      ∀ (u : Fin bp.size) (x : X) (y : Y),
      (simBPProto bp hm fillA fillB runs s u).eval x y =
        bp.out (bp.stateFrom (full x y) k u (T - k))
  | [], k, hval, s, _, u, x, y => by
      have hk : k = T := hval
      subst hk; simp [simBPProto, RoundCommProtocol.eval, ObliviousDPBP.stateFrom]
  | [(b, a, len)], k, hval, s, hs, u, x, y => by
      rcases hval with ⟨rfl, _, hlen, hown⟩
      have hT : T - a = len := by omega
      rw [hT]; subst hs
      cases b
      · -- `b = false`, speaker `.bob`.
        have hsp : speakerOfBool false = .bob := rfl
        rw [hsp]; dsimp only [simBPProto, RoundCommProtocol.eval]
        have hst : bp.stateFrom (fillB y) a u len = bp.stateFrom (full x y) a u len :=
          bp.stateFrom_eq_of_agree _ _ a u len fun t h1 h2 => hB x y t (hown t h1 h2)
        simp only [Bool.not_false, ↓reduceIte]
        rw [hst]
        cases bp.out (bp.stateFrom (full x y) a u len) <;> rfl
      · -- `b = true`, speaker `.alice`.
        have hsp : speakerOfBool true = .alice := rfl
        rw [hsp]; dsimp only [simBPProto, RoundCommProtocol.eval]
        have hst : bp.stateFrom (fillA x) a u len = bp.stateFrom (full x y) a u len :=
          bp.stateFrom_eq_of_agree _ _ a u len fun t h1 h2 => hA x y t (hown t h1 h2)
        simp only [↓reduceIte]
        rw [hst]
        cases bp.out (bp.stateFrom (full x y) a u len) <;> rfl
  | (b₁, a₁, len₁) :: (b₂, a₂, len₂) :: rest, k, hval, s, hs, u, x, y => by
      rcases hval with ⟨rfl, hlen1, hne, ha2, hown, hval_rest⟩
      have hlt2 := runsValid_head_lt hval_rest (List.cons_ne_nil _ _)
      have hsplit : T - a₁ = len₁ + (T - a₂) := by omega
      rw [hsplit, bp.stateFrom_add]; rw [ha2]
      subst hs
      cases b₁
      · -- `b₁ = false`, so `b₂ = true`.
        have hb2 : b₂ = true := by cases b₂; exact absurd rfl hne; rfl
        subst hb2
        have hsp : speakerOfBool false = .bob := rfl
        rw [hsp]; dsimp only [simBPProto, RoundCommProtocol.eval]
        have hst : bp.stateFrom (fillB y) a₁ u len₁ = bp.stateFrom (full x y) a₁ u len₁ :=
          bp.stateFrom_eq_of_agree _ _ a₁ u len₁ fun t h1 h2 => hB x y t (hown t h1 h2)
        simp only [Bool.not_false, ↓reduceIte]
        rw [hst]
        have hv_lt : (bp.stateFrom (full x y) a₁ u len₁).val < bp.size := (bp.stateFrom _ _ _ _).isLt
        simp only [hv_lt, ↓reduceDIte]
        exact simBPProto_eval bp hm owner fillA fillB full hA hB ((true, a₂, len₂) :: rest) a₂ hval_rest
          .alice rfl (bp.stateFrom (full x y) a₁ u len₁) x y
      · -- `b₁ = true`, so `b₂ = false`.
        have hb2 : b₂ = false := by cases b₂; rfl; exact absurd rfl hne
        subst hb2
        have hsp : speakerOfBool true = .alice := rfl
        rw [hsp]; dsimp only [simBPProto, RoundCommProtocol.eval]
        have hst : bp.stateFrom (fillA x) a₁ u len₁ = bp.stateFrom (full x y) a₁ u len₁ :=
          bp.stateFrom_eq_of_agree _ _ a₁ u len₁ fun t h1 h2 => hA x y t (hown t h1 h2)
        simp only [↓reduceIte]
        rw [hst]
        have hv_lt : (bp.stateFrom (full x y) a₁ u len₁).val < bp.size := (bp.stateFrom _ _ _ _).isLt
        simp only [hv_lt, ↓reduceDIte]
        exact simBPProto_eval bp hm owner fillA fillB full hA hB ((false, a₂, len₂) :: rest) a₂ hval_rest
          .bob rfl (bp.stateFrom (full x y) a₁ u len₁) x y

/-- **BLP15 Lemma 5 (Even-`N` Oblivious BP to Bounded-Round Protocol Reduction):**
Any oblivious `2n`-way branching program `bp` of width `S` and length `T ≤ k * n` computing
`MedianBit(n)` on all distinct inputs compiles into a deterministic `RoundCommProtocol` computing
`balancedMedianBit N hN_ev` on all distinct inputs for `N := lemma5EvenN n k` (even, `2 ≤ N ≤ n`),
with at most `4 * k + 1` messages, each of at most `max 1 (Nat.clog 2 bp.size)` bits (and last
message `≥ 1` bit when nonempty). -/
theorem lemma5_bp_to_roundComm {n k T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hT : T ≤ k * n) (bp : ObliviousDPBP n (2 * n) T)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    let N := lemma5EvenN n k
    let hN_ev : 2 ∣ N := (lemma5EvenN_spec hn hn2 hk).1
    let m := max 1 (Nat.clog 2 bp.size)
    ∃ (s : Speaker) (ms : List Nat)
      (π : RoundCommProtocol (Fin (N / 2) → Fin (2 * N)) (Fin (N / 2) → Fin (2 * N)) Bool s ms),
      ms.length ≤ 4 * k + 1 ∧
      (∀ m_i ∈ ms, m_i ≤ m) ∧
      (∀ hne : ms ≠ [], 1 ≤ ms.getLast hne) ∧
      (∀ xA xB : Fin (N / 2) → Fin (2 * N),
        Function.Injective (joinBalanced N hN_ev xA xB) →
        π.eval xA xB = balancedMedianBit N hN_ev xA xB) := by
  classical
  have hspec := lemma5EvenN_spec hn hn2 hk
  let N := lemma5EvenN n k
  have hN_ev : 2 ∣ N := hspec.1
  have hrem_ev : 2 ∣ (n - N) := hspec.2.1
  have hN2 : 2 ≤ N := hspec.2.2.1
  have hNn : N ≤ n := hspec.2.2.2.1
  let H := N / 2
  have h2H : 2 * H = N := by have ⟨h, hh⟩ := hN_ev; dsimp only [H]; omega
  let q := (n - N) / 2
  have h2q : 2 * q = n - N := by have ⟨r, hr⟩ := hrem_ev; dsimp only [q]; omega
  obtain ⟨A_idx, B_idx, owner, hdisj, hAcard, hBcard, hsw, hownA, hownB⟩ :=
    proposition4_segment_coloring hn hn2 hk hT bp.queryIdx
  let C_rem : Finset (Fin n) := Finset.univ \ (A_idx ∪ B_idx)
  have hCcard : C_rem.card = 2 * q := by
    dsimp only [C_rem]
    rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin,
      Finset.card_union_of_disjoint hdisj, hAcard, hBcard]; omega
  let eA : {i : Fin n // i ∈ A_idx} ≃ Fin H := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hAcard])
  let eB : {i : Fin n // i ∈ B_idx} ≃ Fin H := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hBcard])
  let eC : {i : Fin n // i ∈ C_rem} ≃ Fin (2 * q) := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hCcard])
  let padC (i : Fin n) (hi : i ∈ C_rem) : Fin (2 * n) :=
    if hlt : (eC ⟨i, hi⟩).val < q then ⟨(eC ⟨i, hi⟩).val, by omega⟩
    else ⟨2 * q + 2 * N + ((eC ⟨i, hi⟩).val - q), by have := (eC ⟨i, hi⟩).isLt; omega⟩
  let padInput (xA xB : Fin H → Fin (2 * N)) (i : Fin n) : Fin (2 * n) :=
    if hA : i ∈ A_idx then ⟨2 * q + (xA (eA ⟨i, hA⟩)).val, by have := (xA (eA ⟨i, hA⟩)).isLt; omega⟩
    else if hB : i ∈ B_idx then ⟨2 * q + (xB (eB ⟨i, hB⟩)).val, by have := (xB (eB ⟨i, hB⟩)).isLt; omega⟩
    else padC i (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
      rcases Finset.mem_union.mp hu with ha | hb; exact hA ha; exact hB hb⟩)
  let dummy0 : Fin H → Fin (2 * N) := fun _ => ⟨0, by omega⟩
  let fillA (xA : Fin H → Fin (2 * N)) : Fin n → Fin (2 * n) := padInput xA dummy0
  let fillB (xB : Fin H → Fin (2 * N)) : Fin n → Fin (2 * n) := padInput dummy0 xB
  -- Verify local agreement on `owner = true` / `owner = false` layers.
  have hagreeA : ∀ xA xB (t : Fin T), owner t = true →
      fillA xA (bp.queryIdx t) = padInput xA xB (bp.queryIdx t) := by
    intro xA xB t hot
    dsimp only [fillA, padInput]
    by_cases hA : bp.queryIdx t ∈ A_idx
    · simp only [hA, ↓reduceDIte]
    · have hnotB : bp.queryIdx t ∉ B_idx := fun hB => by
        have := hownB t hB; rw [hot] at this; exact Bool.noConfusion this
      simp only [hA, hnotB, ↓reduceDIte]
  have hagreeB : ∀ xA xB (t : Fin T), owner t = false →
      fillB xB (bp.queryIdx t) = padInput xA xB (bp.queryIdx t) := by
    intro xA xB t hof
    dsimp only [fillB, padInput]
    have hnotA : bp.queryIdx t ∉ A_idx := fun hA => by
      have := hownA t hA; rw [hof] at this; exact Bool.noConfusion this
    simp only [hnotA, ↓reduceDIte]
  -- Build alternating run decomposition of `owner`.
  let runs := splitRunsAux owner T []
  have hruns := splitRunsAux_spec owner T (le_refl T) [] rfl (by simp)
  let m := max 1 (Nat.clog 2 bp.size)
  have hm_ge : bp.size ≤ 2 ^ m :=
    le_trans (Nat.le_pow_clog (by decide) bp.size) (Nat.pow_le_pow_right (by decide) (le_max_right 1 _))
  have hm1 : 1 ≤ m := le_max_left 1 _
  let s0 : Speaker := match runs with | [] => .alice | (b, _, _) :: _ => speakerOfBool b
  let π := simBPProto bp hm_ge fillA fillB runs s0 bp.start
  have hms_spec := runBudgets_spec hm1 runs
  have hms_len : (runBudgets m runs).length ≤ 4 * k + 1 := by
    rw [hms_spec.1]
    have hcard_le : (Finset.univ.filter fun t : Fin T =>
        0 ≤ t.val ∧ ∃ h : t.val + 1 < T, owner t ≠ owner ⟨t.val + 1, h⟩).card ≤ 4 * k := by
      refine le_trans (Finset.card_le_card fun t ht => ?_) hsw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢; exact ht.2
    refine le_trans hruns.2 ?_
    split_ifs <;> omega
  refine ⟨s0, runBudgets m runs, π, hms_len, hms_spec.2.1, hms_spec.2.2, ?_⟩
  intro xA xB hinj
  have hs0_ok : speakerMatchesRuns s0 runs := by
    have haux : ∀ (rs : List (Bool × Nat × Nat)) (s : Speaker),
        s = (match rs with | [] => .alice | (b, _, _) :: _ => speakerOfBool b) →
        speakerMatchesRuns s rs := by
      intro rs s hs; cases rs with
      | nil => trivial
      | cons hd tl => exact hs
    exact haux runs s0 rfl
  have hev : π.eval xA xB = bp.eval (padInput xA xB) := by
    dsimp only [π]
    rw [simBPProto_eval bp hm_ge owner fillA fillB padInput hagreeA hagreeB runs 0 hruns.1 s0 hs0_ok bp.start xA xB]
    rw [Nat.sub_zero, ← bp.stateAt_eq_stateFrom]; rfl
  -- Verify `padInput xA xB` is injective and preserves `medianBit` with even shift `2 * q`.
  have hpad_inj : Function.Injective (padInput xA xB) := by
    intro i₁ i₂ heq
    have hv := congrArg Fin.val heq; dsimp only [padInput] at hv
    have hC_out : ∀ i (hi : i ∈ C_rem), (padC i hi).val < q ∨ 2 * q + 2 * N ≤ (padC i hi).val := by
      intro i hi; dsimp only [padC]; split_ifs <;> dsimp only <;> omega
    by_cases hA1 : i₁ ∈ A_idx <;> by_cases hA2 : i₂ ∈ A_idx
    · simp only [hA1, hA2, ↓reduceDIte] at hv
      have hn1 : (eA ⟨i₁, hA1⟩).val < N := by have := (eA ⟨i₁, hA1⟩).isLt; dsimp only [H] at this; omega
      have hn2 : (eA ⟨i₂, hA2⟩).val < N := by have := (eA ⟨i₂, hA2⟩).isLt; dsimp only [H] at this; omega
      have heqJ : joinBalanced N hN_ev xA xB ⟨(eA ⟨i₁, hA1⟩).val, hn1⟩ =
          joinBalanced N hN_ev xA xB ⟨(eA ⟨i₂, hA2⟩).val, hn2⟩ := by
        dsimp only [joinBalanced]
        have hl1 : (eA ⟨i₁, hA1⟩).val < N / 2 := (eA ⟨i₁, hA1⟩).isLt
        have hl2 : (eA ⟨i₂, hA2⟩).val < N / 2 := (eA ⟨i₂, hA2⟩).isLt
        simp only [hl1, hl2, ↓reduceDIte]
        have hf1 : (⟨(eA ⟨i₁, hA1⟩).val, hl1⟩ : Fin H) = eA ⟨i₁, hA1⟩ := Fin.ext rfl
        have hf2 : (⟨(eA ⟨i₂, hA2⟩).val, hl2⟩ : Fin H) = eA ⟨i₂, hA2⟩ := Fin.ext rfl
        rw [hf1, hf2]; exact Fin.ext (by omega)
      have hidx := congrArg Fin.val (hinj heqJ); dsimp only at hidx
      have h_sub : (⟨i₁, hA1⟩ : {i : Fin n // i ∈ A_idx}) = ⟨i₂, hA2⟩ := eA.injective (Fin.ext hidx)
      exact congrArg Subtype.val h_sub
    · by_cases hB2 : i₂ ∈ B_idx
      · simp only [hA1, hA2, hB2, ↓reduceDIte] at hv
        have hn1 : (eA ⟨i₁, hA1⟩).val < N := by have := (eA ⟨i₁, hA1⟩).isLt; dsimp only [H] at this; omega
        have hn2 : H + (eB ⟨i₂, hB2⟩).val < N := by have := (eB ⟨i₂, hB2⟩).isLt; dsimp only [H] at this; omega
        have heqJ : joinBalanced N hN_ev xA xB ⟨(eA ⟨i₁, hA1⟩).val, hn1⟩ =
            joinBalanced N hN_ev xA xB ⟨H + (eB ⟨i₂, hB2⟩).val, hn2⟩ := by
          dsimp only [joinBalanced]
          have hl1 : (eA ⟨i₁, hA1⟩).val < N / 2 := (eA ⟨i₁, hA1⟩).isLt
          have hnot : ¬(H + (eB ⟨i₂, hB2⟩).val < N / 2) := by dsimp only [H]; omega
          simp only [hl1, hnot, ↓reduceDIte]
          have hf1 : (⟨(eA ⟨i₁, hA1⟩).val, hl1⟩ : Fin H) = eA ⟨i₁, hA1⟩ := Fin.ext rfl
          have hfin : (⟨H + (eB ⟨i₂, hB2⟩).val - N / 2, by
              have := (eB ⟨i₂, hB2⟩).isLt; dsimp only [H] at this; omega⟩ : Fin H) =
              eB ⟨i₂, hB2⟩ := Fin.ext (by dsimp only [H]; omega)
          rw [hf1, hfin]; exact Fin.ext (by omega)
        have hidx := congrArg Fin.val (hinj heqJ); dsimp only at hidx
        have := (eA ⟨i₁, hA1⟩).isLt; dsimp only [H] at this; omega
      · simp only [hA1, hA2, hB2, ↓reduceDIte] at hv
        have hi2 : i₂ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA2 ha; exact hB2 hb⟩
        have ho := hC_out i₂ hi2; have := (xA (eA ⟨i₁, hA1⟩)).isLt; omega
    · by_cases hB1 : i₁ ∈ B_idx
      · simp only [hA1, hB1, hA2, ↓reduceDIte] at hv
        have hn1 : H + (eB ⟨i₁, hB1⟩).val < N := by have := (eB ⟨i₁, hB1⟩).isLt; dsimp only [H] at this; omega
        have hn2 : (eA ⟨i₂, hA2⟩).val < N := by have := (eA ⟨i₂, hA2⟩).isLt; dsimp only [H] at this; omega
        have heqJ : joinBalanced N hN_ev xA xB ⟨H + (eB ⟨i₁, hB1⟩).val, hn1⟩ =
            joinBalanced N hN_ev xA xB ⟨(eA ⟨i₂, hA2⟩).val, hn2⟩ := by
          dsimp only [joinBalanced]
          have hl2 : (eA ⟨i₂, hA2⟩).val < N / 2 := (eA ⟨i₂, hA2⟩).isLt
          have hnot : ¬(H + (eB ⟨i₁, hB1⟩).val < N / 2) := by dsimp only [H]; omega
          simp only [hl2, hnot, ↓reduceDIte]
          have hf2 : (⟨(eA ⟨i₂, hA2⟩).val, hl2⟩ : Fin H) = eA ⟨i₂, hA2⟩ := Fin.ext rfl
          have hfin : (⟨H + (eB ⟨i₁, hB1⟩).val - N / 2, by
              have := (eB ⟨i₁, hB1⟩).isLt; dsimp only [H] at this; omega⟩ : Fin H) =
              eB ⟨i₁, hB1⟩ := Fin.ext (by dsimp only [H]; omega)
          rw [hfin, hf2]; exact Fin.ext (by omega)
        have hidx := congrArg Fin.val (hinj heqJ); dsimp only at hidx
        have := (eA ⟨i₂, hA2⟩).isLt; dsimp only [H] at this; omega
      · simp only [hA1, hB1, hA2, ↓reduceDIte] at hv
        have hi1 : i₁ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA1 ha; exact hB1 hb⟩
        have ho := hC_out i₁ hi1; have := (xA (eA ⟨i₂, hA2⟩)).isLt; omega
    · by_cases hB1 : i₁ ∈ B_idx <;> by_cases hB2 : i₂ ∈ B_idx
      · simp only [hA1, hA2, hB1, hB2, ↓reduceDIte] at hv
        have hn1 : H + (eB ⟨i₁, hB1⟩).val < N := by have := (eB ⟨i₁, hB1⟩).isLt; dsimp only [H] at this; omega
        have hn2 : H + (eB ⟨i₂, hB2⟩).val < N := by have := (eB ⟨i₂, hB2⟩).isLt; dsimp only [H] at this; omega
        have heqJ : joinBalanced N hN_ev xA xB ⟨H + (eB ⟨i₁, hB1⟩).val, hn1⟩ =
            joinBalanced N hN_ev xA xB ⟨H + (eB ⟨i₂, hB2⟩).val, hn2⟩ := by
          dsimp only [joinBalanced]
          have hnot1 : ¬(H + (eB ⟨i₁, hB1⟩).val < N / 2) := by dsimp only [H]; omega
          have hnot2 : ¬(H + (eB ⟨i₂, hB2⟩).val < N / 2) := by dsimp only [H]; omega
          simp only [hnot1, hnot2, ↓reduceDIte]
          have hf1 : (⟨H + (eB ⟨i₁, hB1⟩).val - N / 2, by
              have := (eB ⟨i₁, hB1⟩).isLt; dsimp only [H] at this; omega⟩ : Fin H) =
              eB ⟨i₁, hB1⟩ := Fin.ext (by dsimp only [H]; omega)
          have hf2 : (⟨H + (eB ⟨i₂, hB2⟩).val - N / 2, by
              have := (eB ⟨i₂, hB2⟩).isLt; dsimp only [H] at this; omega⟩ : Fin H) =
              eB ⟨i₂, hB2⟩ := Fin.ext (by dsimp only [H]; omega)
          rw [hf1, hf2]; exact Fin.ext (by omega)
        have hidx := congrArg Fin.val (hinj heqJ); dsimp only at hidx
        have h_sub : (⟨i₁, hB1⟩ : {i : Fin n // i ∈ B_idx}) = ⟨i₂, hB2⟩ :=
          eB.injective (Fin.ext (by dsimp only [H] at hidx; omega))
        exact congrArg Subtype.val h_sub
      · simp only [hA1, hA2, hB1, hB2, ↓reduceDIte] at hv
        have hi2 : i₂ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA2 ha; exact hB2 hb⟩
        have ho := hC_out i₂ hi2; have := (xB (eB ⟨i₁, hB1⟩)).isLt; omega
      · simp only [hA1, hA2, hB1, hB2, ↓reduceDIte] at hv
        have hi1 : i₁ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA1 ha; exact hB1 hb⟩
        have ho := hC_out i₁ hi1; have := (xB (eB ⟨i₂, hB2⟩)).isLt; omega
      · simp only [hA1, hA2, hB1, hB2, ↓reduceDIte] at hv
        have hiC1 : i₁ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA1 ha; exact hB1 hb⟩
        have hiC2 : i₂ ∈ C_rem := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hu => by
          rcases Finset.mem_union.mp hu with ha | hb; exact hA2 ha; exact hB2 hb⟩
        dsimp only [padC] at hv
        split_ifs at hv with hj1 hj2 <;> dsimp only at hv
        · exact congrArg Subtype.val (eC.injective (Fin.ext hv))
        · have := (eC ⟨i₁, hiC1⟩).isLt; omega
        · have := (eC ⟨i₂, hiC2⟩).isLt; omega
        · have h_sub : (⟨i₁, hiC1⟩ : {i : Fin n // i ∈ C_rem}) = ⟨i₂, hiC2⟩ :=
            eC.injective (Fin.ext (by omega))
          exact congrArg Subtype.val h_sub
  -- Prove `medianVal n (padInput xA xB) = 2 * q + medianVal N (joinBalanced N hN_ev xA xB)`.
  let xSub := joinBalanced N hN_ev xA xB
  let v := medianVal N xSub
  have hv_spec := (orderStatVal_eq_iff (by omega : 1 ≤ 2 * N) xSub (by omega : N / 2 - 1 < N) v).mp rfl
  have hcount_gen : ∀ (P : Nat → Prop) [DecidablePred P]
      (hlo : ∀ t < q, P t) (hhi : ∀ t, 2 * q + 2 * N ≤ t → ¬P t),
      (Finset.univ.filter fun i : Fin n => P (padInput xA xB i).val).card =
        q + (Finset.univ.filter fun j : Fin N => P (2 * q + (xSub j).val)).card := by
    intro P _ hlo hhi
    have hsplit : (Finset.univ.filter fun i : Fin n => P (padInput xA xB i).val) =
        (A_idx.filter fun i => P (padInput xA xB i).val) ∪
        (B_idx.filter fun i => P (padInput xA xB i).val) ∪
        (C_rem.filter fun i => P (padInput xA xB i).val) := by
      ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, C_rem, Finset.mem_sdiff]
      tauto
    have hd1 : Disjoint (A_idx.filter fun i => P (padInput xA xB i).val)
        (B_idx.filter fun i => P (padInput xA xB i).val) :=
      Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) hdisj
    have hd2 : Disjoint ((A_idx.filter fun i => P (padInput xA xB i).val) ∪
        (B_idx.filter fun i => P (padInput xA xB i).val))
        (C_rem.filter fun i => P (padInput xA xB i).val) :=
      Disjoint.mono (Finset.union_subset_union (Finset.filter_subset _ _) (Finset.filter_subset _ _))
        (Finset.filter_subset _ _) disjoint_sdiff_self_right
    rw [hsplit, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]
    have hcC : (C_rem.filter fun i => P (padInput xA xB i).val).card = q := by
      have hC_img : C_rem.filter (fun i => P (padInput xA xB i).val) =
          Finset.univ.image (fun a : Fin q => (eC.symm ⟨a.val, by omega⟩).1) := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨hiC, hp⟩
          have hnotA : i ∉ A_idx := fun ha => (Finset.mem_sdiff.mp hiC).2 (Finset.mem_union_left _ ha)
          have hnotB : i ∉ B_idx := fun hb => (Finset.mem_sdiff.mp hiC).2 (Finset.mem_union_right _ hb)
          dsimp only [padInput] at hp; simp only [hnotA, hnotB, ↓reduceDIte] at hp
          dsimp only [padC] at hp
          have hltq : (eC ⟨i, hiC⟩).val < q := by
            by_contra hge; simp only [hge, ↓reduceDIte] at hp; exact hhi _ (by omega) hp
          refine ⟨⟨(eC ⟨i, hiC⟩).val, hltq⟩, ?_⟩
          have : (⟨(eC ⟨i, hiC⟩).val, by omega⟩ : Fin (2 * q)) = eC ⟨i, hiC⟩ := Fin.ext rfl
          rw [this, eC.symm_apply_apply]
        · rintro ⟨a, rfl⟩
          have hiC := (eC.symm ⟨a.val, by omega⟩).2
          have hnotA : (eC.symm ⟨a.val, by omega⟩).1 ∉ A_idx :=
            fun ha => (Finset.mem_sdiff.mp hiC).2 (Finset.mem_union_left _ ha)
          have hnotB : (eC.symm ⟨a.val, by omega⟩).1 ∉ B_idx :=
            fun hb => (Finset.mem_sdiff.mp hiC).2 (Finset.mem_union_right _ hb)
          refine ⟨hiC, ?_⟩
          dsimp only [padInput]; simp only [hnotA, hnotB, ↓reduceDIte]
          dsimp only [padC]; have heq : (eC ⟨(eC.symm ⟨a.val, by omega⟩).1, hiC⟩).val = a.val := by simp
          simp only [heq, a.isLt, ↓reduceDIte]; exact hlo a.val a.isLt
      rw [hC_img, Finset.card_image_of_injective _ (fun a₁ a₂ h => Fin.ext (by
        have := congrArg (Fin.val : Fin (2 * q) → Nat) (eC.symm.injective (Subtype.ext h))
        dsimp only at this; exact this)), Finset.card_univ, Fintype.card_fin]
    have hcAB : (A_idx.filter fun i => P (padInput xA xB i).val).card +
        (B_idx.filter fun i => P (padInput xA xB i).val).card =
        (Finset.univ.filter fun j : Fin N => P (2 * q + (xSub j).val)).card := by
      have hsub_split : (Finset.univ.filter fun j : Fin N => P (2 * q + (xSub j).val)).card =
          (Finset.univ.filter fun a : Fin H => P (2 * q + (xA a).val)).card +
          (Finset.univ.filter fun b : Fin H => P (2 * q + (xB b).val)).card := by
        let sLo := Finset.univ.filter fun j : Fin N => j.val < H ∧ P (2 * q + (xSub j).val)
        let sHi := Finset.univ.filter fun j : Fin N => ¬(j.val < H) ∧ P (2 * q + (xSub j).val)
        have hdisjS : Disjoint sLo sHi := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h2.1 h1.1
        have hunionS : sLo ∪ sHi = Finset.univ.filter fun j : Fin N => P (2 * q + (xSub j).val) := by
          ext j; simp only [sLo, sHi, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
        rw [← hunionS, Finset.card_union_of_disjoint hdisjS]
        congr 1
        · refine Finset.card_bij (fun j hj => (⟨j.val, (Finset.mem_filter.mp hj).2.1⟩ : Fin H)) ?_
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin H → Nat) h)) ?_
          · intro j hj; simp only [sLo, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hlt : j.val < N / 2 := hj.1
            have hp := hj.2; dsimp only [xSub, joinBalanced] at hp
            simp only [hlt, ↓reduceDIte] at hp; exact hp
          · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
            have hlt : a.val < N / 2 := a.isLt
            refine ⟨⟨a.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a.isLt, ?_⟩, Fin.ext rfl⟩
            dsimp only [xSub, joinBalanced]; simp only [hlt, ↓reduceDIte]; exact ha
        · refine Finset.card_bij (fun j hj => (⟨j.val - H, by have := j.isLt; omega⟩ : Fin H)) ?_
            (fun j₁ hj₁ j₂ hj₂ h => by
              have h1 := (Finset.mem_filter.mp hj₁).2.1; have h2 := (Finset.mem_filter.mp hj₂).2.1
              exact Fin.ext (by have := congrArg (Fin.val : Fin H → Nat) h; dsimp only [H] at *; omega)) ?_
          · intro j hj; simp only [sHi, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
            have hnot : ¬(j.val < N / 2) := hj.1
            have hp := hj.2; dsimp only [xSub, joinBalanced] at hp
            simp only [hnot, ↓reduceDIte] at hp
            have hf : (⟨j.val - N / 2, by have := j.isLt; omega⟩ : Fin H) =
                ⟨j.val - H, by have := j.isLt; omega⟩ := Fin.ext rfl
            rwa [hf] at hp
          · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hnot : ¬(H + b.val < H) := by omega
            have hnotN : ¬(H + b.val < N / 2) := by dsimp only [H]; omega
            refine ⟨⟨H + b.val, by have := b.isLt; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot, ?_⟩, Fin.ext (by dsimp only; omega)⟩
            dsimp only [xSub, joinBalanced]; simp only [hnotN, ↓reduceDIte]
            have hfin : (⟨H + b.val - N / 2, by have := b.isLt; dsimp only [H] at this ⊢; omega⟩ : Fin H) = b :=
              Fin.ext (by dsimp only [H]; omega)
            rw [hfin]; exact hb
      rw [hsub_split]; congr 1
      · refine Finset.card_bij (fun i hi => eA ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_
          (fun _ _ _ _ h => congrArg Subtype.val (eA.injective h)) ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hp := hi.2; dsimp only [padInput] at hp; simp only [hi.1, ↓reduceDIte] at hp; exact hp
        · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
          refine ⟨(eA.symm a).1, Finset.mem_filter.mpr ⟨(eA.symm a).2, ?_⟩, by simp⟩
          dsimp only [padInput]; simp only [(eA.symm a).2, ↓reduceDIte]; simpa using ha
      · refine Finset.card_bij (fun i hi => eB ⟨i, (Finset.mem_filter.mp hi).1⟩) ?_
          (fun _ _ _ _ h => congrArg Subtype.val (eB.injective h)) ?_
        · intro i hi; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
          have hnotA : i ∉ A_idx := Finset.disjoint_right.mp hdisj hi.1
          have hp := hi.2; dsimp only [padInput] at hp; simp only [hnotA, hi.1, ↓reduceDIte] at hp; exact hp
        · intro b hb; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          have hnotA : (eB.symm b).1 ∉ A_idx := Finset.disjoint_right.mp hdisj (eB.symm b).2
          refine ⟨(eB.symm b).1, Finset.mem_filter.mpr ⟨(eB.symm b).2, ?_⟩, by simp⟩
          dsimp only [padInput]; simp only [hnotA, (eB.symm b).2, ↓reduceDIte]; simpa using hb
    omega
  have hlt_pad : countLt (padInput xA xB) (2 * q + v) = q + countLt xSub v := by
    unfold countLt
    have h1 := hcount_gen (fun t => t < 2 * q + v) (fun t ht => by omega) (fun t ht => by omega)
    rw [h1]
    exact congrArg (q + Finset.card ·) (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hle_pad : countLe (padInput xA xB) (2 * q + v) = q + countLe xSub v := by
    unfold countLe
    have h1 := hcount_gen (fun t => t ≤ 2 * q + v) (fun t ht => by omega) (fun t ht => by omega)
    rw [h1]
    exact congrArg (q + Finset.card ·) (by ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega)
  have hmed_pad : medianVal n (padInput xA xB) = 2 * q + v := by
    unfold medianVal
    rw [orderStatVal_eq_iff (by omega : 1 ≤ 2 * n) (padInput xA xB) (by omega : n / 2 - 1 < n)]
    refine ⟨by omega, ?_, ?_⟩
    · rw [hlt_pad]; have := hv_spec.2.1; omega
    · rw [hle_pad]; have := hv_spec.2.2; omega
  rw [hev, hcorr _ hpad_inj]
  unfold balancedMedianBit; unfold medianBit
  rw [hmed_pad, Nat.add_comm (2 * q) v]
  exact lsb_add_even v (2 * q) ⟨q, rfl⟩

end Proposition4AndLemma5

/-! ## Section 3: Main Oblivious Time–Space Trade-Off (`Theorem 6` & `Corollary 7`) -/

section Theorem6AndCorollary7

/-- **BLP15 Theorem 6 (Exponential-Tower Bound for Oblivious `2n`-Way BPs):**
For every even `n ≥ 2`, `k ≥ 1`, and `ObliviousDPBP n (2 * n) T` of width `bp.size` and length
`T ≤ k * n` computing `MedianBit(n)` on all distinct inputs, setting
`m := max 1 (Nat.clog 2 bp.size)` and `L := max (8 * k + 3) (Nat.clog 2 n)`, we have:
1. `lemma5EvenN n k < (stepBound m L) ^ (2 ^ (4 * k + 2))`, and
2. `n < 2 ^ (4 * k ^ 2) * (stepBound m L) ^ (2 ^ (4 * k + 2))`. -/
theorem theorem6_oblivious_bp_tower_bound {n k T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hT : T ≤ k * n) (bp : ObliviousDPBP n (2 * n) T)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    let m := max 1 (Nat.clog 2 bp.size)
    let L := max (8 * k + 3) (Nat.clog 2 n)
    lemma5EvenN n k < (stepBound m L) ^ (2 ^ (4 * k + 2)) ∧
    n < 2 ^ (4 * k ^ 2) * (stepBound m L) ^ (2 ^ (4 * k + 2)) := by
  have hspec := lemma5EvenN_spec hn hn2 hk
  let N := lemma5EvenN n k
  have hN_ev : 2 ∣ N := hspec.1
  let m := max 1 (Nat.clog 2 bp.size)
  let L := max (8 * k + 3) (Nat.clog 2 n)
  have hL4 : 4 ≤ L := le_trans (by omega : 4 ≤ 8 * k + 3) (le_max_left _ _)
  have hNL : N ≤ 2 ^ L := le_trans hspec.2.2.2.1
    (le_trans (Nat.le_pow_clog (by decide) n) (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  obtain ⟨s, ms, π, hms_len, hm_all, hlast, hπ⟩ := lemma5_bp_to_roundComm hn hn2 hk hT bp hcorr
  have htL : 2 * ms.length < L := lt_of_lt_of_le (by omega : 2 * ms.length < 8 * k + 3) (le_max_left _ _)
  have htow := theorem2_exact_distinct_tower_bound hL4 hN_ev hNL hm_all hlast htL π hπ
  have hB1 : 1 ≤ stepBound m L := by
    unfold stepBound branchFactor
    have h2 : 1 ≤ max 2 (200 * m * L ^ 2) := le_trans (by decide : 1 ≤ 2) (le_max_left _ _)
    nlinarith
  have hpow_le : (stepBound m L) ^ (2 ^ (ms.length + 1)) ≤ (stepBound m L) ^ (2 ^ (4 * k + 2)) :=
    Nat.pow_le_pow_right hB1 (Nat.pow_le_pow_right (by decide) (by omega))
  have hN_lt : N < (stepBound m L) ^ (2 ^ (4 * k + 2)) := lt_of_lt_of_le htow hpow_le
  refine ⟨hN_lt, lt_of_le_of_lt hspec.2.2.2.2.2 (Nat.mul_lt_mul_of_pos_left hN_lt (Nat.two_pow_pos _))⟩

/-- Exact formula `stepBound m L = 819200 * m * L ^ 4` whenever `1 ≤ m` and `4 ≤ L`. -/
theorem stepBound_eq_819200 {m L : Nat} (hm : 1 ≤ m) (hL : 4 ≤ L) :
    stepBound m L = 819200 * m * L ^ 4 := by
  unfold stepBound branchFactor
  have h2 : 2 ≤ 200 * m * L ^ 2 := by nlinarith
  rw [max_eq_right h2]; ring

/-- **BLP15 Theorem 6 (Explicit Real-Power Space Lower Bound):**
For every even `n ≥ 2`, `k ≥ 1`, and `ObliviousDPBP n (2 * n) T` of length `T ≤ k * n` computing
`MedianBit(n)` on all distinct inputs, the space bound `m = max 1 (Nat.clog 2 bp.size)` satisfies
`((n / 2 ^ (4 * k ^ 2)) ^ (2 ^ (4 * k + 2))⁻¹) / (819200 * L ^ 4) ≤ m`, where
`L = max (8 * k + 3) (Nat.clog 2 n)`. -/
theorem theorem6_size_lower_bound {n k T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hT : T ≤ k * n) (bp : ObliviousDPBP n (2 * n) T)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    let m := max 1 (Nat.clog 2 bp.size)
    let L := max (8 * k + 3) (Nat.clog 2 n)
    ((n : ℝ) / (2 : ℝ) ^ (4 * k ^ 2)) ^ (((2 ^ (4 * k + 2) : Nat) : ℝ)⁻¹) /
        (819200 * (L : ℝ) ^ 4) ≤ (m : ℝ) := by
  let m := max 1 (Nat.clog 2 bp.size)
  let L := max (8 * k + 3) (Nat.clog 2 n)
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hL4 : 4 ≤ L := le_trans (by omega : 4 ≤ 8 * k + 3) (le_max_left _ _)
  have htow := (theorem6_oblivious_bp_tower_bound hn hn2 hk hT bp hcorr).2
  let E : Nat := 2 ^ (4 * k + 2)
  have hE_pos : (0 : ℝ) < (E : ℝ) := by exact_mod_cast Nat.two_pow_pos (4 * k + 2)
  have hB_eq : (stepBound m L : ℝ) = 819200 * (m : ℝ) * (L : ℝ) ^ 4 := by
    exact_mod_cast stepBound_eq_819200 hm1 hL4
  have hratio : (n : ℝ) / (2 : ℝ) ^ (4 * k ^ 2) ≤ ((stepBound m L : ℝ)) ^ E := by
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ (4 * k ^ 2) := by positivity
    rw [div_le_iff₀ h2pos]
    have hR : (n : ℝ) ≤ (2 : ℝ) ^ (4 * k ^ 2) * ((stepBound m L : ℝ)) ^ E := by exact_mod_cast le_of_lt htow
    linarith
  have hpow : ((n : ℝ) / (2 : ℝ) ^ (4 * k ^ 2)) ^ ((E : ℝ)⁻¹) ≤ (stepBound m L : ℝ) := by
    have hle := Real.rpow_le_rpow (by positivity) hratio (inv_nonneg.mpr hE_pos.le)
    rw [← Real.rpow_natCast (stepBound m L : ℝ) E, ← Real.rpow_mul (by positivity),
      mul_inv_cancel₀ hE_pos.ne', Real.rpow_one] at hle
    exact hle
  rw [hB_eq] at hpow
  have hden : (0 : ℝ) < 819200 * (L : ℝ) ^ 4 := by positivity
  rw [div_le_iff₀ hden]; linarith

/-- **BLP15 Corollary 7 (Double-Logarithmic Pass & Time Lower Bound `T = Ω(n log log_S n)`):**
For any even `n ≥ 2`, `k ≥ 1`, and `ObliviousDPBP n (2 * n) T` with `T ≤ k * n` computing
`MedianBit(n)` on distinct inputs, if space `m = max 1 (Nat.clog 2 bp.size)` satisfies
`max (8 * k + 3) (Nat.clog 2 n) ≤ m`, then:
1. `(1 / 4) * Real.logb 2 (Real.logb m (lemma5EvenN n k)) - 3 / 2 ≤ k`, and
2. if additionally `2 ^ (8 * k ^ 2) ≤ n`, then
   `(1 / 4) * Real.logb 2 (Real.logb m n) - 7 / 4 ≤ k`. -/
theorem corollary7_time_loglog_bound {n k T : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n) (hk : 1 ≤ k)
    (hT : T ≤ k * n) (bp : ObliviousDPBP n (2 * n) T)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x)
    (hLm : max (8 * k + 3) (Nat.clog 2 n) ≤ max 1 (Nat.clog 2 bp.size)) :
    let m := max 1 (Nat.clog 2 bp.size)
    (1 / 4 : ℝ) * Real.logb 2 (Real.logb (m : ℝ) (lemma5EvenN n k : ℝ)) - 3 / 2 ≤ (k : ℝ) ∧
    (2 ^ (8 * k ^ 2) ≤ n →
      (1 / 4 : ℝ) * Real.logb 2 (Real.logb (m : ℝ) (n : ℝ)) - 7 / 4 ≤ (k : ℝ)) := by
  let m := max 1 (Nat.clog 2 bp.size)
  let L := max (8 * k + 3) (Nat.clog 2 n)
  let N := lemma5EvenN n k
  have hspec := lemma5EvenN_spec hn hn2 hk
  have hL4 : 4 ≤ L := le_trans (by omega : 4 ≤ 8 * k + 3) (le_max_left _ _)
  have htowN := (theorem6_oblivious_bp_tower_bound hn hn2 hk hT bp hcorr).1
  have hdl := theorem2_double_log_bound (t := 4 * k + 1) hL4 hLm hspec.2.2.1 htowN
  have hpart1 : (1 / 4 : ℝ) * Real.logb 2 (Real.logb (m : ℝ) (N : ℝ)) - 3 / 2 ≤ (k : ℝ) := by
    dsimp only [m, N]
    push_cast at hdl ⊢
    linarith
  refine ⟨hpart1, fun hsmall => ?_⟩
  have hm4 : 4 ≤ m := le_trans hL4 hLm
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hN_sq : (n : ℝ) ≤ (N : ℝ) ^ 2 := by
    have hpow2 : (2 ^ (4 * k ^ 2)) ^ 2 = 2 ^ (8 * k ^ 2) := by
      rw [← Nat.pow_mul, show 4 * k ^ 2 * 2 = 8 * k ^ 2 by ring]
    have hnat : n ≤ N ^ 2 := by
      have h1 : n * n ≤ (2 ^ (4 * k ^ 2) * N) * (2 ^ (4 * k ^ 2) * N) :=
        Nat.mul_le_mul hspec.2.2.2.2.2 hspec.2.2.2.2.2
      have h2 : (2 ^ (4 * k ^ 2) * N) * (2 ^ (4 * k ^ 2) * N) = 2 ^ (8 * k ^ 2) * N ^ 2 := by
        rw [← hpow2]; ring
      rw [h2] at h1
      have h3 : 2 ^ (8 * k ^ 2) * N ^ 2 ≤ n * N ^ 2 := Nat.mul_le_mul_right _ hsmall
      exact Nat.le_of_mul_le_mul_left (le_trans h1 h3) (by omega : 0 < n)
    exact_mod_cast hnat
  have hlog_half : Real.logb (m : ℝ) (n : ℝ) / 2 ≤ Real.logb (m : ℝ) (N : ℝ) := by
    have hle := Real.logb_le_logb_of_le hm_gt1 hn_pos hN_sq
    rw [Real.logb_pow] at hle; push_cast at hle; linarith
  have hlogm_pos : 0 < Real.logb (m : ℝ) (n : ℝ) :=
    Real.logb_pos hm_gt1 (by exact_mod_cast (by omega : 1 < n))
  have hlog2_sub : Real.logb 2 (Real.logb (m : ℝ) (n : ℝ)) - 1 ≤
      Real.logb 2 (Real.logb (m : ℝ) (N : ℝ)) := by
    have hle := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hlog_half
    rw [Real.logb_div hlogm_pos.ne' (by norm_num), Real.logb_self_eq_one (by norm_num)] at hle
    exact hle
  linarith

/-- Elementary exponential-vs-polynomial dominance: for any `B D : Nat`, there exists `K₀` such
that for all `K ≥ K₀`, `B * K ^ D < 2 ^ K`. -/
theorem exists_pow_lt_two_pow (B D : Nat) : ∃ K₀ : Nat, ∀ K ≥ K₀, B * K ^ D < 2 ^ K := by
  let m : Nat := 2 * D + 1
  refine ⟨m * (B + 4 * D + 4), fun K hK => ?_⟩
  let q : Nat := K / m
  have hm_pos : 0 < m := by dsimp only [m]; omega
  have hq_ge : B + 4 * D + 4 ≤ q := by
    dsimp only [q]; rw [Nat.le_div_iff_mul_le hm_pos]; rw [Nat.mul_comm]; exact hK
  have hmq_le : m * q ≤ K := Nat.mul_div_le K m
  have hK_lt_q2 : K < q * q := by
    have hdiv := Nat.div_add_mod K m
    have hmod := Nat.mod_lt K hm_pos
    have h1 : m * (q + 1) ≤ (4 * D + 2) * q := by
      have hm_eq : m = 2 * D + 1 := rfl
      rw [hm_eq]; nlinarith
    have h2 : (4 * D + 2) * q < q * q := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
    have hlt_rem : K < m * (K / m) + m := by
      have hdiv := Nat.div_add_mod K m
      have hmod := Nat.mod_lt K hm_pos
      omega
    have hK_lt_m : K < m * (q + 1) := by dsimp only [q]; rw [Nat.mul_add_one]; exact hlt_rem
    exact lt_trans hK_lt_m (lt_of_le_of_lt h1 h2)
  have hq_lt : q < 2 ^ q := Nat.lt_two_pow_self
  have hK_lt_2q : K < 2 ^ (2 * q) := by
    calc K < q * q := hK_lt_q2
      _ ≤ 2 ^ q * 2 ^ q := Nat.mul_le_mul hq_lt.le hq_lt.le
      _ = 2 ^ (2 * q) := by rw [← Nat.pow_add, show q + q = 2 * q by ring]
  have hKD : K ^ D ≤ 2 ^ (2 * D * q) := by
    calc K ^ D ≤ (2 ^ (2 * q)) ^ D := Nat.pow_le_pow_left hK_lt_2q.le D
      _ = 2 ^ (2 * q * D) := (Nat.pow_mul 2 (2 * q) D).symm
      _ = 2 ^ (2 * D * q) := by congr 1; ring
  have hB_lt : B < 2 ^ q := lt_trans (by omega : B < q) hq_lt
  calc B * K ^ D < 2 ^ q * 2 ^ (2 * D * q) := by
        have hpos : 0 < 2 ^ (2 * D * q) := Nat.two_pow_pos _
        exact lt_of_le_of_lt (Nat.mul_le_mul_left B hKD) (Nat.mul_lt_mul_of_pos_right hB_lt hpos)
    _ = 2 ^ (m * q) := by rw [← Nat.pow_add]; congr 1; dsimp only [m]; ring
    _ ≤ 2 ^ K := Nat.pow_le_pow_right (by decide) hmq_le

/-- **BLP15 Corollary 7 (Super-Polynomial Size for Any Fixed Pass Count `k ≥ 1`):**
For every fixed pass count `k ≥ 1` and polynomial degree `d : Nat`, there exists a threshold `n₀`
such that for all even `n ≥ n₀`, no `ObliviousDPBP n (2 * n) T` with `T ≤ k * n` and width
`bp.size ≤ n ^ d` can compute `MedianBit(n)` on all distinct inputs (contrasting with the
`O(n^4)` nondeterministic ROBP of `Lemma 8`). -/
theorem corollary7_superpoly_of_fixed_k {k : Nat} (hk : 1 ≤ k) (d : Nat) :
    ∃ n₀ : Nat, ∀ {n T : Nat}, 2 ∣ n → n₀ ≤ n → T ≤ k * n →
      ∀ bp : ObliviousDPBP n (2 * n) T,
      (∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) →
      n ^ d < bp.size := by
  let E : Nat := 2 ^ (4 * k + 2)
  let B : Nat := 2 * 2 ^ (4 * k ^ 2) * (819200 * (d + 1)) ^ E
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_two_pow B (5 * E)
  let Kstar := max (max K₀ (8 * k + 3)) 2
  refine ⟨2 ^ Kstar + 1, fun {n T} hn hn_ge hT bp hcorr => ?_⟩
  by_contra hle; push Not at hle
  have hn2 : 2 ≤ n := by
    have : 2 ^ 2 ≤ 2 ^ Kstar := Nat.pow_le_pow_right (by decide) (le_max_right _ _)
    omega
  let K := Nat.clog 2 n
  have hK_ge : Kstar ≤ K := by
    by_contra hlt; push Not at hlt
    have h1 : n ≤ 2 ^ K := Nat.le_pow_clog (by decide) n
    have h2 : 2 ^ K ≤ 2 ^ Kstar := Nat.pow_le_pow_right (by decide) hlt.le
    omega
  have hK_pos : 1 ≤ K := le_trans (by omega : 1 ≤ 2) (le_trans (le_max_right _ _) hK_ge)
  have hK_gt : 2 ^ (K - 1) < n := by
    have h : K - 1 < Nat.clog 2 n ↔ 2 ^ (K - 1) < n := Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)
    exact h.mp (by dsimp only [K]; omega)
  have hL_eq : max (8 * k + 3) K = K := max_eq_right (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_ge)
  have hm_le : max 1 (Nat.clog 2 bp.size) ≤ (d + 1) * K := by
    have hnd : n ^ d ≤ 2 ^ (d * K) := by
      calc n ^ d ≤ (2 ^ K) ^ d := Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) d
        _ = 2 ^ (K * d) := (Nat.pow_mul 2 K d).symm
        _ = 2 ^ (d * K) := by congr 1; ring
    have hcl : Nat.clog 2 bp.size ≤ d * K :=
      le_trans (Nat.clog_mono_right 2 hle)
        ((Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr hnd)
    refine max_le (by nlinarith) (by nlinarith)
  have htow := (theorem6_oblivious_bp_tower_bound hn hn2 hk hT bp hcorr).2
  rw [hL_eq] at htow
  have hm1 : 1 ≤ max 1 (Nat.clog 2 bp.size) := le_max_left 1 _
  have hL4 : 4 ≤ K := le_trans (by omega : 4 ≤ 8 * k + 3)
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hK_ge)
  have hsb : stepBound (max 1 (Nat.clog 2 bp.size)) K ≤ 819200 * (d + 1) * K ^ 5 := by
    rw [stepBound_eq_819200 hm1 hL4]
    calc 819200 * max 1 (Nat.clog 2 bp.size) * K ^ 4
        ≤ 819200 * ((d + 1) * K) * K ^ 4 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hm_le)
      _ = 819200 * (d + 1) * K ^ 5 := by ring
  have hpow : 2 * (2 ^ (4 * k ^ 2) * (stepBound (max 1 (Nat.clog 2 bp.size)) K) ^ E) ≤ B * K ^ (5 * E) := by
    calc 2 * (2 ^ (4 * k ^ 2) * (stepBound (max 1 (Nat.clog 2 bp.size)) K) ^ E)
        ≤ 2 * (2 ^ (4 * k ^ 2) * (819200 * (d + 1) * K ^ 5) ^ E) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsb E))
      _ = 2 * 2 ^ (4 * k ^ 2) * (819200 * (d + 1)) ^ E * (K ^ 5) ^ E := by rw [Nat.mul_pow]; ring
      _ = B * K ^ (5 * E) := by rw [← Nat.pow_mul]
  have hdom := hK₀ K (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hK_ge)
  have h2K : 2 ^ K = 2 * 2 ^ (K - 1) := by
    conv_lhs => rw [show K = (K - 1) + 1 by omega]
    rw [Nat.pow_succ']
  have hlt_n : 2 ^ (4 * k ^ 2) * (stepBound (max 1 (Nat.clog 2 bp.size)) K) ^ E < n := by
    have : 2 * (2 ^ (4 * k ^ 2) * (stepBound (max 1 (Nat.clog 2 bp.size)) K) ^ E) < 2 * 2 ^ (K - 1) := by
      rw [← h2K]; exact lt_of_le_of_lt hpow hdom
    omega
  exact absurd htow (not_lt.mpr hlt_n.le)

end Theorem6AndCorollary7

/-! ## Section 4: Explicit `O(n^4)` Saturated NROBP & co-NROBP (`Lemma 8`) -/

section Lemma8SaturatedNROBP

/-- Explicit kernel `decide` refutation of the literal BLP15 `Lemma 8` equality-counter bound
`countLt + countEq ≤ min n ((n + 1) / 2 + 1)` on the all-ones input `(1, 1, 1, 1)` at `n = 4`. -/
theorem lemma8_literal_bound_refutation_all_ones :
    let x : Fin 4 → Fin 8 := fun _ => ⟨1, by decide⟩
    countLt x 1 + countEq x 1 = 4 ∧ min 4 ((4 + 1) / 2 + 1) = 3 ∧
    min 4 ((4 + 1) / 2 + 1) < countLt x 1 + countEq x 1 := by
  decide

/-- Nondeterministic oblivious read-once `D`-way branching program (`NROBP`) on `n` inputs
reading coordinates `0, 1, ..., n - 1` in fixed order with per-layer width `width`. -/
structure NondetObliviousROBP (n D : Nat) where
  -- Number of states per layer.
  width : Nat
  -- Indicator of valid starting states at layer `0`.
  starts : Fin width → Bool
  -- Nondeterministic transition relation at layer `t` on input symbol `d : Fin D`.
  step : Fin n → Fin width → Fin D → Fin width → Bool
  -- Accepting state indicator at layer `n`.
  accept : Fin width → Bool

/-- Total number of nodes across all `n + 1` layers of an `NROBP`. -/
def NondetObliviousROBP.totalSize {n D : Nat} (bp : NondetObliviousROBP n D) : Nat :=
  (n + 1) * bp.width

/-- Reachability predicate at layer `k` of `bp : NondetObliviousROBP n D` on input `x`. -/
def NondetObliviousROBP.reachAt {n D : Nat} (bp : NondetObliviousROBP n D) (x : Fin n → Fin D) :
    Nat → Fin bp.width → Prop
  | 0, u => bp.starts u = true
  | k + 1, v =>
      if h : k < n then
        ∃ u : Fin bp.width, bp.reachAt x k u ∧ bp.step ⟨k, h⟩ u (x ⟨k, h⟩) v = true
      else bp.reachAt x k v

/-- Acceptance predicate of `bp : NondetObliviousROBP n D` on input `x`. -/
def NondetObliviousROBP.accepts {n D : Nat} (bp : NondetObliviousROBP n D)
    (x : Fin n → Fin D) : Prop :=
  ∃ u : Fin bp.width, bp.reachAt x n u ∧ bp.accept u = true

/-- Prefix strictly-less count `#{i < k | x i < m}` for `Lemma 8` invariant tracking. -/
def prefixLt {n D : Nat} (x : Fin n → Fin D) (k m : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val < m).card

/-- Prefix equality count `#{i < k | x i = m}` for `Lemma 8` invariant tracking. -/
def prefixEq {n D : Nat} (x : Fin n → Fin D) (k m : Nat) : Nat :=
  (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val = m).card

/-- One-step recurrence for `prefixLt`. -/
theorem prefixLt_succ {n D : Nat} (x : Fin n → Fin D) {k : Nat} (hk : k < n) (m : Nat) :
    prefixLt x (k + 1) m = prefixLt x k m + if (x ⟨k, hk⟩).val < m then 1 else 0 := by
  unfold prefixLt
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val < m)
      (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val < m) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : (Finset.univ.filter fun i : Fin n => i.val < k + 1 ∧ (x i).val < m) =
      (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val < m) ∪
      (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val < m) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]; congr 1
  by_cases hlt : (x ⟨k, hk⟩).val < m
  · simp only [hlt, ↓reduceIte]
    have hs : (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val < m) = {⟨k, hk⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Fin.ext h.1
      · rintro rfl; exact ⟨rfl, hlt⟩
    rw [hs, Finset.card_singleton]
  · simp only [hlt, ↓reduceIte]
    have hs : (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val < m) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have : i = ⟨k, hk⟩ := Fin.ext h.1
      subst this; exact hlt h.2
    rw [hs, Finset.card_empty]

/-- One-step recurrence for `prefixEq`. -/
theorem prefixEq_succ {n D : Nat} (x : Fin n → Fin D) {k : Nat} (hk : k < n) (m : Nat) :
    prefixEq x (k + 1) m = prefixEq x k m + if (x ⟨k, hk⟩).val = m then 1 else 0 := by
  unfold prefixEq
  have hdisj : Disjoint
      (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val = m)
      (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val = m) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega
  have hunion : (Finset.univ.filter fun i : Fin n => i.val < k + 1 ∧ (x i).val = m) =
      (Finset.univ.filter fun i : Fin n => i.val < k ∧ (x i).val = m) ∪
      (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val = m) := by
    ext i; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]; omega
  rw [hunion, Finset.card_union_of_disjoint hdisj]; congr 1
  by_cases heq : (x ⟨k, hk⟩).val = m
  · simp only [heq, ↓reduceIte]
    have hs : (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val = m) = {⟨k, hk⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro h; exact Fin.ext h.1
      · rintro rfl; exact ⟨rfl, heq⟩
    rw [hs, Finset.card_singleton]
  · simp only [heq, ↓reduceIte]
    have hs : (Finset.univ.filter fun i : Fin n => i.val = k ∧ (x i).val = m) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro h; have : i = ⟨k, hk⟩ := Fin.ext h.1
      subst this; exact heq h.2
    rw [hs, Finset.card_empty]

/-- Encode a triple `(m, ℓ, e)` with `m < 2 * n`, `ℓ < n / 2`, `e < n / 2 + 1` into a flat state
index in `Fin ((2 * n) * (n / 2) * (n / 2 + 1))`. -/
def nrobpEncode (n m ℓ e : Nat) (hm : m < 2 * n) (hℓ : ℓ < n / 2) (he : e < n / 2 + 1) :
    Fin ((2 * n) * (n / 2) * (n / 2 + 1)) :=
  ⟨(m * (n / 2) + ℓ) * (n / 2 + 1) + e, by
    have h1 : m * (n / 2) + ℓ + 1 ≤ 2 * n * (n / 2) := by
      have h2 : (m + 1) * (n / 2) ≤ 2 * n * (n / 2) := Nat.mul_le_mul_right _ hm
      have h3 : m * (n / 2) + n / 2 = (m + 1) * (n / 2) := by ring
      omega
    have h4 : (m * (n / 2) + ℓ + 1) * (n / 2 + 1) ≤ 2 * n * (n / 2) * (n / 2 + 1) :=
      Nat.mul_le_mul_right _ h1
    have h5 : (m * (n / 2) + ℓ) * (n / 2 + 1) + (n / 2 + 1) =
        (m * (n / 2) + ℓ + 1) * (n / 2 + 1) := by ring
    omega⟩

/-- Decode `m` from a flat `medianBitNROBP` state index. -/
def nrobpDecM (n : Nat) (u : Nat) : Nat := (u / (n / 2 + 1)) / (n / 2)

/-- Decode `ℓ` from a flat `medianBitNROBP` state index. -/
def nrobpDecL (n : Nat) (u : Nat) : Nat := (u / (n / 2 + 1)) % (n / 2)

/-- Decode `e` from a flat `medianBitNROBP` state index. -/
def nrobpDecE (n : Nat) (u : Nat) : Nat := u % (n / 2 + 1)

/-- Round-trip decoding for `nrobpEncode`. -/
theorem nrobpDecode_encode {n m ℓ e : Nat} (hn : 2 ≤ n) (hm : m < 2 * n) (hℓ : ℓ < n / 2)
    (he : e < n / 2 + 1) :
    let u := (nrobpEncode n m ℓ e hm hℓ he).val
    nrobpDecM n u = m ∧ nrobpDecL n u = ℓ ∧ nrobpDecE n u = e := by
  have hr : 0 < n / 2 := by omega
  have hr1 : 0 < n / 2 + 1 := Nat.succ_pos _
  dsimp only
  dsimp only [nrobpEncode, nrobpDecM, nrobpDecL, nrobpDecE]
  have hd1 : ((m * (n / 2) + ℓ) * (n / 2 + 1) + e) / (n / 2 + 1) = m * (n / 2) + ℓ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr1, Nat.div_eq_of_lt he, zero_add]
  have hm1 : ((m * (n / 2) + ℓ) * (n / 2 + 1) + e) % (n / 2 + 1) = e := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he]
  rw [hd1, hm1]
  refine ⟨?_, ?_, rfl⟩
  · rw [Nat.add_comm, Nat.add_mul_div_right _ _ hr, Nat.div_eq_of_lt hℓ, zero_add]
  · rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hℓ]

/-- Surjective reconstruction: every flat state `u` equals `nrobpEncode` of its decoded components. -/
theorem nrobpEncode_decode {n : Nat} (hn : 2 ≤ n) (u : Fin ((2 * n) * (n / 2) * (n / 2 + 1))) :
    ∃ (hm : nrobpDecM n u.val < 2 * n) (hℓ : nrobpDecL n u.val < n / 2)
      (he : nrobpDecE n u.val < n / 2 + 1),
      u = nrobpEncode n (nrobpDecM n u.val) (nrobpDecL n u.val) (nrobpDecE n u.val) hm hℓ he := by
  have hr : 0 < n / 2 := by omega
  have hr1 : 0 < n / 2 + 1 := Nat.succ_pos _
  have hm : nrobpDecM n u.val < 2 * n := by
    dsimp only [nrobpDecM]
    rw [Nat.div_lt_iff_lt_mul hr, Nat.div_lt_iff_lt_mul hr1]
    exact u.isLt
  have hℓ : nrobpDecL n u.val < n / 2 := Nat.mod_lt _ hr
  have he : nrobpDecE n u.val < n / 2 + 1 := Nat.mod_lt _ hr1
  refine ⟨hm, hℓ, he, Fin.ext ?_⟩
  dsimp only [nrobpEncode, nrobpDecM, nrobpDecL, nrobpDecE]
  have h1 := Nat.div_add_mod (u.val / (n / 2 + 1)) (n / 2)
  have h2 := Nat.div_add_mod u.val (n / 2 + 1)
  rw [Nat.mul_comm (u.val / (n / 2 + 1) / (n / 2)) (n / 2), h1,
    Nat.mul_comm (u.val / (n / 2 + 1)) (n / 2 + 1), h2]

/-- **BLP15 Lemma 8 (Explicit Saturated `O(n^4)` NROBP for `MedianBit` & `¬MedianBit`):**
Guesses the median value `m ∈ Fin (2 * n)` with `(m % 2 == 1) = target`, tracks exact `ℓ < n / 2`
and saturated equality count `e = min (n / 2 - ℓ) (prefixEq x k m) ≤ n / 2`, and accepts iff
`ℓ + e = n / 2`. Works identically on distinct inputs and inputs with arbitrary duplicates. -/
def medianBitNROBP (n : Nat) (target : Bool) : NondetObliviousROBP n (2 * n) where
  width := (2 * n) * (n / 2) * (n / 2 + 1)
  starts := fun u =>
    decide (nrobpDecL n u.val = 0 ∧ nrobpDecE n u.val = 0 ∧ (nrobpDecM n u.val % 2 == 1) = target)
  step := fun _t u val v =>
    let r := n / 2
    let m := nrobpDecM n u.val; let ℓ := nrobpDecL n u.val; let e := nrobpDecE n u.val
    let m' := nrobpDecM n v.val; let ℓ' := nrobpDecL n v.val; let e' := nrobpDecE n v.val
    decide (m' = m ∧
      if val.val < m then ℓ + 1 < r ∧ ℓ' = ℓ + 1 ∧ e' = min (r - (ℓ + 1)) e
      else if val.val = m then ℓ' = ℓ ∧ e' = min (r - ℓ) (e + 1)
      else ℓ' = ℓ ∧ e' = e)
  accept := fun u => decide (nrobpDecL n u.val + nrobpDecE n u.val = n / 2)

/-- Exact reachability invariant of `medianBitNROBP` at every layer `k ≤ n`. -/
theorem medianBitNROBP_reachAt_iff {n : Nat} (hn : 2 ≤ n) (target : Bool)
    (x : Fin n → Fin (2 * n)) (k : Nat) (hk : k ≤ n)
    (u : Fin (medianBitNROBP n target).width) :
    (medianBitNROBP n target).reachAt x k u ↔
      (nrobpDecM n u.val % 2 == 1) = target ∧
      prefixLt x k (nrobpDecM n u.val) < n / 2 ∧
      nrobpDecL n u.val = prefixLt x k (nrobpDecM n u.val) ∧
      nrobpDecE n u.val = min (n / 2 - nrobpDecL n u.val) (prefixEq x k (nrobpDecM n u.val)) := by
  induction k generalizing u with
  | zero =>
      dsimp only [NondetObliviousROBP.reachAt, medianBitNROBP]
      simp only [decide_eq_true_eq]
      have hp0 : prefixLt x 0 (nrobpDecM n u.val) = 0 := by unfold prefixLt; simp
      have hq0 : prefixEq x 0 (nrobpDecM n u.val) = 0 := by unfold prefixEq; simp
      rw [hp0, hq0]; constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3, by omega, h1, by omega⟩
      · rintro ⟨h1, _, h3, h4⟩; exact ⟨h3, by omega, h1⟩
  | succ k ih =>
      have hk_lt : k < n := by omega
      dsimp only [NondetObliviousROBP.reachAt]; simp only [hk_lt, ↓reduceDIte]
      have hlt_s := prefixLt_succ x hk_lt (nrobpDecM n u.val)
      have heq_s := prefixEq_succ x hk_lt (nrobpDecM n u.val)
      constructor
      · rintro ⟨w, hw_reach, hstep⟩
        obtain ⟨hpar, hplt, hwl, hwe⟩ := (ih (by omega) w).mp hw_reach
        dsimp only [medianBitNROBP] at hstep; simp only [decide_eq_true_eq] at hstep
        rcases hstep with ⟨hm_eq, hbr⟩
        rw [hm_eq] at hlt_s heq_s ⊢
        by_cases h1 : (x ⟨k, hk_lt⟩).val < nrobpDecM n w.val
        · have hne : (x ⟨k, hk_lt⟩).val ≠ nrobpDecM n w.val := by omega
          simp only [h1, ↓reduceIte] at hbr hlt_s
          simp only [hne, ↓reduceIte] at heq_s
          rcases hbr with ⟨hbound, hl', he'⟩
          refine ⟨hpar, by omega, by omega, ?_⟩
          rw [he', hl', hwe, hwl, heq_s, Nat.add_zero]; omega
        · by_cases h2 : (x ⟨k, hk_lt⟩).val = nrobpDecM n w.val
          · simp only [h1, ↓reduceIte] at hbr hlt_s
            simp only [h2, ↓reduceIte] at hbr heq_s
            rcases hbr with ⟨hl', he'⟩
            refine ⟨hpar, by omega, by omega, ?_⟩
            rw [he', hl', hwe, hwl, heq_s]; omega
          · simp only [h1, h2, ↓reduceIte] at hbr hlt_s heq_s
            rcases hbr with ⟨hl', he'⟩
            refine ⟨hpar, by omega, by omega, ?_⟩
            rw [he', hl', hwe, hwl, heq_s, Nat.add_zero]
      · rintro ⟨hpar, hplt, hul, hue⟩
        obtain ⟨hm_lt, _, _⟩ := nrobpEncode_decode hn u
        let m := nrobpDecM n u.val
        have hplt_prev : prefixLt x k m < n / 2 := by
          have hle_m : prefixLt x k m ≤ prefixLt x (k + 1) (nrobpDecM n u.val) := by
            dsimp only [m]; rw [hlt_s]; split_ifs <;> omega
          omega
        let ℓ0 := prefixLt x k m
        let e0 := min (n / 2 - ℓ0) (prefixEq x k m)
        have he0 : e0 < n / 2 + 1 := by dsimp only [e0]; omega
        let w := nrobpEncode n m ℓ0 e0 hm_lt hplt_prev he0
        have hw_dec := nrobpDecode_encode hn hm_lt hplt_prev he0
        have hwm : nrobpDecM n w.val = m := hw_dec.1
        have hwl : nrobpDecL n w.val = ℓ0 := hw_dec.2.1
        have hwe : nrobpDecE n w.val = e0 := hw_dec.2.2
        refine ⟨w, (ih (by omega) w).mpr ⟨by rw [hwm]; exact hpar,
          by rw [hwm]; exact hplt_prev, by rw [hwm, hwl],
          by rw [hwm, hwl, hwe]⟩, ?_⟩
        dsimp only [medianBitNROBP]; simp only [decide_eq_true_eq]
        rw [hwm, hwl, hwe]
        refine ⟨rfl, ?_⟩
        have hplt_m : prefixLt x (k + 1) m < n / 2 := hplt
        have hul_m : nrobpDecL n u.val = prefixLt x (k + 1) m := hul
        have hue_m : nrobpDecE n u.val = min (n / 2 - nrobpDecL n u.val) (prefixEq x (k + 1) m) := hue
        have hlt_m : prefixLt x (k + 1) m =
            prefixLt x k m + if (x ⟨k, hk_lt⟩).val < m then 1 else 0 := hlt_s
        have heq_m : prefixEq x (k + 1) m =
            prefixEq x k m + if (x ⟨k, hk_lt⟩).val = m then 1 else 0 := heq_s
        by_cases h1 : (x ⟨k, hk_lt⟩).val < m
        · have hne : (x ⟨k, hk_lt⟩).val ≠ m := by omega
          simp only [h1, ↓reduceIte] at hlt_m ⊢
          simp only [hne, ↓reduceIte] at heq_m
          refine ⟨by dsimp only [ℓ0]; omega, by rw [hul_m, hlt_m], ?_⟩
          rw [hue_m, hul_m, hlt_m, heq_m, Nat.add_zero]; dsimp only [ℓ0, e0]; omega
        · by_cases h2 : (x ⟨k, hk_lt⟩).val = m
          · simp only [h1, ↓reduceIte] at hlt_m ⊢
            simp only [h2, ↓reduceIte] at heq_m ⊢
            refine ⟨by rw [hul_m, hlt_m]; dsimp only [ℓ0]; omega, ?_⟩
            rw [hue_m, hul_m, hlt_m, Nat.add_zero, heq_m]; dsimp only [ℓ0, e0]; omega
          · simp only [h1, h2, ↓reduceIte] at hlt_m heq_m ⊢
            refine ⟨by rw [hul_m, hlt_m]; dsimp only [ℓ0]; omega, ?_⟩
            rw [hue_m, hul_m, hlt_m, heq_m, Nat.add_zero, Nat.add_zero]

/-- **BLP15 Lemma 8 (Exact `O(n^4)` Specification for Both `MedianBit` & `¬MedianBit`):**
For every `n ≥ 2` and `target : Bool`, `medianBitNROBP n target` has total size `≤ 2 * n ^ 4` and
accepts input `x : Fin n → Fin (2 * n)` iff `medianBit n x = target` (holding on **all** inputs,
including duplicates). -/
theorem medianBitNROBP_spec {n : Nat} (hn : 2 ≤ n) (target : Bool) :
    (medianBitNROBP n target).totalSize ≤ 2 * n ^ 4 ∧
    ∀ x : Fin n → Fin (2 * n), (medianBitNROBP n target).accepts x ↔ medianBit n x = target := by
  refine ⟨?_, fun x => ?_⟩
  · unfold NondetObliviousROBP.totalSize medianBitNROBP; dsimp only
    have h1 : 2 * n * (n / 2) ≤ n ^ 2 := by
      have : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
      have hmul : 2 * n * (n / 2) = n * (2 * (n / 2)) := by ring
      rw [hmul, sq]; exact Nat.mul_le_mul_left n this
    have h2 : (n + 1) * (n / 2 + 1) ≤ 2 * n ^ 2 := by
      have : n / 2 + 1 ≤ n := by omega
      have h3 : (n + 1) * (n / 2 + 1) ≤ (n + 1) * n := Nat.mul_le_mul_left _ this
      have h4 : (n + 1) * n ≤ 2 * n ^ 2 := by nlinarith
      exact le_trans h3 h4
    calc (n + 1) * (2 * n * (n / 2) * (n / 2 + 1))
        = (2 * n * (n / 2)) * ((n + 1) * (n / 2 + 1)) := by ring
      _ ≤ n ^ 2 * (2 * n ^ 2) := Nat.mul_le_mul h1 h2
      _ = 2 * n ^ 4 := by ring
  · have hlt_eq : ∀ m, prefixLt x n m = countLt x m := fun m => by
      unfold prefixLt countLt; congr 1; ext i; simp
    have heq_eq : ∀ m, prefixEq x n m = countEq x m := fun m => by
      unfold prefixEq countEq; congr 1; ext i; simp
    unfold NondetObliviousROBP.accepts
    constructor
    · rintro ⟨u, hreach, hacc⟩
      obtain ⟨hpar, hplt, hul, hue⟩ := (medianBitNROBP_reachAt_iff hn target x n (le_refl n) u).mp hreach
      dsimp only [medianBitNROBP] at hacc; simp only [decide_eq_true_eq] at hacc
      obtain ⟨hm_lt, _, _⟩ := nrobpEncode_decode hn u
      rw [hlt_eq] at hplt hul; rw [heq_eq] at hue
      have hle_r : n / 2 ≤ countLe x (nrobpDecM n u.val) := by
        rw [countLe_eq_countLt_add_countEq]; omega
      have hmed : medianVal n x = nrobpDecM n u.val := by
        unfold medianVal
        rw [orderStatVal_eq_iff (by omega : 1 ≤ 2 * n) x (by omega : n / 2 - 1 < n)]
        exact ⟨hm_lt, by omega, by omega⟩
      unfold medianBit; rw [hmed]; exact hpar
    · intro hbit
      let m := medianVal n x
      have hm_spec := (orderStatVal_eq_iff (by omega : 1 ≤ 2 * n) x (by omega : n / 2 - 1 < n) m).mp rfl
      have hlt_r : countLt x m < n / 2 := by omega
      have hle_r : n / 2 ≤ countLt x m + countEq x m := by
        rw [← countLe_eq_countLt_add_countEq]; omega
      let e := min (n / 2 - countLt x m) (countEq x m)
      have he_lt : e < n / 2 + 1 := by dsimp only [e]; omega
      let u := nrobpEncode n m (countLt x m) e hm_spec.1 hlt_r he_lt
      have hu_dec := nrobpDecode_encode hn hm_spec.1 hlt_r he_lt
      refine ⟨u, (medianBitNROBP_reachAt_iff hn target x n (le_refl n) u).mpr ?_, ?_⟩
      · rw [hu_dec.1, hu_dec.2.1, hu_dec.2.2, hlt_eq, heq_eq]
        exact ⟨hbit, hlt_r, rfl, rfl⟩
      · dsimp only [medianBitNROBP]; simp only [decide_eq_true_eq]
        rw [hu_dec.2.1, hu_dec.2.2]
        dsimp only [e]; omega

end Lemma8SaturatedNROBP

/-! ## Section 5: Non-Oblivious ROBP Compression (`Lemma 9`) & `2^{n^{Ω(1)}}` Lower Bound (`Corollary 10`) -/

section Lemma9AndCorollary10

/-- Non-oblivious deterministic read-once `D`-way branching program (`ROBP`) on `n` inputs over
`Fin D` with `size` nodes. -/
structure NonObliviousROBP (n D : Nat) where
  -- Total number of nodes.
  size : Nat
  -- Positivity of node count.
  size_pos : 0 < size
  -- Unique start node.
  start : Fin size
  -- Sink-node indicator.
  isSink : Fin size → Bool
  -- Input coordinate queried at each non-sink node.
  var : Fin size → Fin n
  -- Outgoing transition edge on queried symbol `d : Fin D`.
  next : Fin size → Fin D → Fin size
  -- Output bit at each sink node.
  out : Fin size → Bool

/-- Directed syntactic path from node `u` to node `v` recording the list of queried variables. -/
inductive ReachPath {n D : Nat} (bp : NonObliviousROBP n D) :
    Fin bp.size → Fin bp.size → List (Fin n) → Prop
  | nil (u : Fin bp.size) : ReachPath bp u u []
  | cons {u v w : Fin bp.size} (d : Fin D) {p : List (Fin n)} :
      bp.isSink u = false → bp.next u d = v → ReachPath bp v w p → ReachPath bp u w (bp.var u :: p)

/-- Read-once property: no syntactic path from `bp.start` queries any input variable twice. -/
def NonObliviousROBP.IsReadOnce {n D : Nat} (bp : NonObliviousROBP n D) : Prop :=
  ∀ (v : Fin bp.size) (p : List (Fin n)), ReachPath bp bp.start v p → p.Nodup

/-- Append two `ReachPath` derivations. -/
theorem ReachPath.append {n D : Nat} {bp : NonObliviousROBP n D} {u v w : Fin bp.size}
    {p q : List (Fin n)} (hp : ReachPath bp u v p) (hq : ReachPath bp v w q) :
    ReachPath bp u w (p ++ q) := by
  induction hp with
  | nil _ => exact hq
  | cons d hs hnxt _ ih => exact .cons d hs hnxt (ih hq)

/-- State reached by `bp : NonObliviousROBP n D` on input `x` after `k` steps (sinks absorb). -/
def NonObliviousROBP.stateAt {n D : Nat} (bp : NonObliviousROBP n D) (x : Fin n → Fin D) :
    Nat → Fin bp.size
  | 0 => bp.start
  | k + 1 =>
      let u := bp.stateAt x k
      if bp.isSink u then u else bp.next u (x (bp.var u))

/-- Boolean output of `bp : NonObliviousROBP n D` on input `x` after `n` steps. -/
def NonObliviousROBP.eval {n D : Nat} (bp : NonObliviousROBP n D) (x : Fin n → Fin D) : Bool :=
  bp.out (bp.stateAt x n)

/-- Path-union variable set `I_v`: variables queried along *some* syntactic path from `bp.start` to `v`. -/
noncomputable def robpPathUnion {n D : Nat} (bp : NonObliviousROBP n D) (v : Fin bp.size) :
    Finset (Fin n) :=
  letI := Classical.propDecidable
  Finset.univ.filter fun i : Fin n => ∃ p, ReachPath bp bp.start v p ∧ i ∈ p

/-- **Explicit 4-Node Refutation of Path-Intersection Leveling (`Lemma 9`):**
On `n = 3`, `D = 2`, the 4-node read-once BP with edges `v0 → v2`, `v0 → v1 → v2 → v3` satisfies
`I_∩(v1) = {0} = I_∩(v2)` (level collision along edge `v1 → v2`), whereas the path-union sets
`I_∪(v0) = ∅`, `I_∪(v1) = {0}`, `I_∪(v2) = {0, 1}` strictly increase (`0 < 1 < 2`). -/
theorem lemma9_path_intersection_refutation :
    let bp : NonObliviousROBP 3 2 :=
      { size := 4
        size_pos := by decide
        start := ⟨0, by decide⟩
        isSink := fun u => decide (u.val = 3)
        var := fun u => ⟨min u.val 2, by omega⟩
        next := fun u d =>
          if u.val = 0 then (if d.val = 0 then ⟨2, by decide⟩ else ⟨1, by decide⟩)
          else if u.val = 1 then ⟨2, by decide⟩
          else ⟨3, by decide⟩
        out := fun _ => true }
    -- Two paths to `v2`: `[0]` (direct `v0 → v2`) and `[0, 1]` (`v0 → v1 → v2`), so `I_∩(v2) = {0} = I_∩(v1)`.
    ReachPath bp bp.start ⟨1, by decide⟩ [⟨0, by decide⟩] ∧
    ReachPath bp bp.start ⟨2, by decide⟩ [⟨0, by decide⟩] ∧
    ReachPath bp bp.start ⟨2, by decide⟩ [⟨0, by decide⟩, ⟨1, by decide⟩] ∧
    ({⟨0, by decide⟩} : Finset (Fin 3)) ∩ {⟨0, by decide⟩, ⟨1, by decide⟩} = {⟨0, by decide⟩} ∧
    ({⟨0, by decide⟩} : Finset (Fin 3)).card < ({⟨0, by decide⟩, ⟨1, by decide⟩} : Finset (Fin 3)).card := by
  refine ⟨?_, ?_, ?_, by decide, by decide⟩
  · exact ReachPath.cons ⟨1, by decide⟩ rfl rfl (ReachPath.nil _)
  · exact ReachPath.cons ⟨0, by decide⟩ rfl rfl (ReachPath.nil _)
  · exact ReachPath.cons ⟨1, by decide⟩ rfl rfl (ReachPath.cons ⟨0, by decide⟩ rfl rfl (ReachPath.nil _))

/-- On a read-once BP with `0 < D`, any reachable non-sink node `u` satisfies `bp.var u ∉ robpPathUnion bp u`,
and every outgoing edge `u → bp.next u d` strictly increases `(robpPathUnion bp ·).card`. -/
theorem robpPathUnion_step_strict {n D : Nat} (_hD : 0 < D) (bp : NonObliviousROBP n D)
    (hro : bp.IsReadOnce) {u : Fin bp.size} (hreach : ∃ p, ReachPath bp bp.start u p)
    (hns : bp.isSink u = false) (d : Fin D) :
    bp.var u ∉ robpPathUnion bp u ∧
    robpPathUnion bp u ⊆ robpPathUnion bp (bp.next u d) ∧
    bp.var u ∈ robpPathUnion bp (bp.next u d) ∧
    (robpPathUnion bp u).card + 1 ≤ (robpPathUnion bp (bp.next u d)).card ∧
    (robpPathUnion bp u).card < n := by
  classical
  have hnot_mem : bp.var u ∉ robpPathUnion bp u := by
    intro hmem
    simp only [robpPathUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hmem
    obtain ⟨p, hp, hin⟩ := hmem
    have hp' : ReachPath bp bp.start (bp.next u d) (p ++ [bp.var u]) :=
      hp.append (ReachPath.cons d hns rfl (ReachPath.nil _))
    have hnd := hro _ _ hp'
    rw [List.nodup_append] at hnd
    exact hnd.2.2 (bp.var u) hin (bp.var u) (List.mem_singleton.mpr rfl) rfl
  have hsub : robpPathUnion bp u ⊆ robpPathUnion bp (bp.next u d) := by
    intro i hi
    simp only [robpPathUnion, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    obtain ⟨p, hp, hin⟩ := hi
    exact ⟨p ++ [bp.var u], hp.append (ReachPath.cons d hns rfl (ReachPath.nil _)),
      List.mem_append_left _ hin⟩
  have hmem_next : bp.var u ∈ robpPathUnion bp (bp.next u d) := by
    obtain ⟨p, hp⟩ := hreach
    simp only [robpPathUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨p ++ [bp.var u], hp.append (ReachPath.cons d hns rfl (ReachPath.nil _)),
      List.mem_append_right _ (List.mem_singleton.mpr rfl)⟩
  have hcard_lt : (robpPathUnion bp u).card + 1 ≤ (robpPathUnion bp (bp.next u d)).card := by
    have hss : insert (bp.var u) (robpPathUnion bp u) ⊆ robpPathUnion bp (bp.next u d) :=
      Finset.insert_subset_iff.mpr ⟨hmem_next, hsub⟩
    have hc := Finset.card_le_card hss
    rwa [Finset.card_insert_of_notMem hnot_mem] at hc
  have hlt_n : (robpPathUnion bp u).card < n := by
    have hss : insert (bp.var u) (robpPathUnion bp u) ⊆ Finset.univ := Finset.subset_univ _
    have hc := Finset.card_le_card hss
    rw [Finset.card_insert_of_notMem hnot_mem, Finset.card_univ, Fintype.card_fin] at hc; omega
  exact ⟨hnot_mem, hsub, hmem_next, hcard_lt, hlt_n⟩

/-- Uniqueness of the second coordinate in a `List (Fin n × Fin n)` whose first coordinates
are duplicate-free. -/
theorem list_fst_unique {n : Nat} {pairs : List (Fin n × Fin n)}
    (h1 : (pairs.map Prod.fst).Nodup) {a b₁ b₂ : Fin n}
    (hp₁ : (a, b₁) ∈ pairs) (hp₂ : (a, b₂) ∈ pairs) : b₁ = b₂ := by
  induction pairs with
  | nil => cases hp₁
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at h1
      simp only [List.mem_cons] at hp₁ hp₂
      rcases hp₁ with heq1 | htl1 <;> rcases hp₂ with heq2 | htl2
      · exact (Prod.mk.inj (heq1.trans heq2.symm)).2
      · rw [← heq1] at h1; exact False.elim (h1.1 (List.mem_map.mpr ⟨(a, b₂), htl2, rfl⟩))
      · rw [← heq2] at h1; exact False.elim (h1.1 (List.mem_map.mpr ⟨(a, b₁), htl1, rfl⟩))
      · exact ih h1.2 htl1 htl2

/-- Uniqueness of the first coordinate in a `List (Fin n × Fin n)` whose second coordinates
are duplicate-free. -/
theorem list_snd_unique {n : Nat} {pairs : List (Fin n × Fin n)}
    (h2 : (pairs.map Prod.snd).Nodup) {a₁ a₂ b : Fin n}
    (hp₁ : (a₁, b) ∈ pairs) (hp₂ : (a₂, b) ∈ pairs) : a₁ = a₂ := by
  induction pairs with
  | nil => cases hp₁
  | cons hd tl ih =>
      rw [List.map_cons, List.nodup_cons] at h2
      simp only [List.mem_cons] at hp₁ hp₂
      rcases hp₁ with heq1 | htl1 <;> rcases hp₂ with heq2 | htl2
      · exact (Prod.mk.inj (heq1.trans heq2.symm)).1
      · rw [← heq1] at h2; exact False.elim (h2.1 (List.mem_map.mpr ⟨(a₂, b), htl2, rfl⟩))
      · rw [← heq2] at h2; exact False.elim (h2.1 (List.mem_map.mpr ⟨(a₁, b), htl1, rfl⟩))
      · exact ih h2.2 htl1 htl2

/-- Extend an injective list of pairs `(i_j, t_j) : Fin n × Fin n` with pairwise distinct first
coordinates and pairwise distinct second coordinates to a full permutation `σ : Fin n ≃ Fin n`. -/
theorem extend_partial_perm {n : Nat} (pairs : List (Fin n × Fin n))
    (h1 : (pairs.map Prod.fst).Nodup) (h2 : (pairs.map Prod.snd).Nodup) :
    ∃ σ : Fin n ≃ Fin n, ∀ p ∈ pairs, σ p.1 = p.2 := by
  classical
  let A : Finset (Fin n) := (pairs.map Prod.fst).toFinset
  let B : Finset (Fin n) := (pairs.map Prod.snd).toFinset
  have hcardA : A.card = pairs.length := by
    dsimp only [A]; rw [List.toFinset_card_of_nodup h1, List.length_map]
  have hcardB : B.card = pairs.length := by
    dsimp only [B]; rw [List.toFinset_card_of_nodup h2, List.length_map]
  have hcompl_card : Fintype.card {i : Fin n // i ∉ A} = Fintype.card {j : Fin n // j ∉ B} := by
    have hA := Fintype.card_subtype_compl (fun i : Fin n => i ∈ A)
    have hB := Fintype.card_subtype_compl (fun j : Fin n => j ∈ B)
    have hAs : Fintype.card {i : Fin n // i ∈ A} = A.card := Fintype.card_coe A
    have hBs : Fintype.card {j : Fin n // j ∈ B} = B.card := Fintype.card_coe B
    omega
  let eOut : {i : Fin n // i ∉ A} ≃ {j : Fin n // j ∉ B} := Fintype.equivOfCardEq hcompl_card
  have huniqA : ∀ a ∈ A, ∃! b : Fin n, (a, b) ∈ pairs := by
    intro a ha
    have hmem : a ∈ pairs.map Prod.fst := List.mem_toFinset.mp ha
    obtain ⟨⟨a', b⟩, hp, hEq⟩ := List.mem_map.mp hmem
    dsimp only at hEq; subst hEq
    exact ⟨b, hp, fun b' hp' => (list_fst_unique h1 hp hp').symm⟩
  have huniqB : ∀ b ∈ B, ∃! a : Fin n, (a, b) ∈ pairs := by
    intro b hb
    have hmem : b ∈ pairs.map Prod.snd := List.mem_toFinset.mp hb
    obtain ⟨⟨a, b'⟩, hp, hEq⟩ := List.mem_map.mp hmem
    dsimp only at hEq; subst hEq
    exact ⟨a, hp, fun a' hp' => (list_snd_unique h2 hp hp').symm⟩
  let toF (i : Fin n) : Fin n :=
    if hi : i ∈ A then Classical.choose (huniqA i hi) else (eOut ⟨i, hi⟩).1
  let invF (j : Fin n) : Fin n :=
    if hj : j ∈ B then Classical.choose (huniqB j hj) else (eOut.symm ⟨j, hj⟩).1
  have hto_spec : ∀ i (hi : i ∈ A), (i, toF i) ∈ pairs ∧ toF i ∈ B := fun i hi => by
    have hmem : (i, Classical.choose (huniqA i hi)) ∈ pairs := (Classical.choose_spec (huniqA i hi)).1
    have hto : toF i = Classical.choose (huniqA i hi) := by dsimp only [toF]; simp only [hi, ↓reduceDIte]
    rw [hto]; exact ⟨hmem, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
  have hinv_spec : ∀ j (hj : j ∈ B), (invF j, j) ∈ pairs ∧ invF j ∈ A := fun j hj => by
    have hmem : (Classical.choose (huniqB j hj), j) ∈ pairs := (Classical.choose_spec (huniqB j hj)).1
    have hinv : invF j = Classical.choose (huniqB j hj) := by dsimp only [invF]; simp only [hj, ↓reduceDIte]
    rw [hinv]; exact ⟨hmem, List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, hmem, rfl⟩)⟩
  refine ⟨⟨toF, invF, ?_, ?_⟩, ?_⟩
  · intro i
    by_cases hi : i ∈ A
    · have ⟨hmem, hjB⟩ := hto_spec i hi
      dsimp only [invF]; simp only [hjB, ↓reduceDIte]
      exact ((Classical.choose_spec (huniqB (toF i) hjB)).2 i hmem).symm
    · have hto : toF i = (eOut ⟨i, hi⟩).1 := by dsimp only [toF]; simp only [hi, ↓reduceDIte]
      have hnotB : toF i ∉ B := by rw [hto]; exact (eOut ⟨i, hi⟩).2
      dsimp only [invF]; simp only [hnotB, ↓reduceDIte]
      have hfin : (⟨toF i, hnotB⟩ : {j : Fin n // j ∉ B}) = eOut ⟨i, hi⟩ := Subtype.ext hto
      rw [hfin, eOut.symm_apply_apply]
  · intro j
    by_cases hj : j ∈ B
    · have ⟨hmem, hiA⟩ := hinv_spec j hj
      dsimp only [toF]; simp only [hiA, ↓reduceDIte]
      exact ((Classical.choose_spec (huniqA (invF j) hiA)).2 j hmem).symm
    · have hinv : invF j = (eOut.symm ⟨j, hj⟩).1 := by dsimp only [invF]; simp only [hj, ↓reduceDIte]
      have hnotA : invF j ∉ A := by rw [hinv]; exact (eOut.symm ⟨j, hj⟩).2
      dsimp only [toF]; simp only [hnotA, ↓reduceDIte]
      have hfin : (⟨invF j, hnotA⟩ : {i : Fin n // i ∉ A}) = eOut.symm ⟨j, hj⟩ := Subtype.ext hinv
      rw [hfin, eOut.apply_symm_apply]
  · intro ⟨a, b⟩ hp
    have haA : a ∈ A := List.mem_toFinset.mpr (List.mem_map.mpr ⟨(a, b), hp, rfl⟩)
    dsimp only [Equiv.coe_fn_mk, toF]; simp only [haA, ↓reduceDIte]
    exact ((Classical.choose_spec (huniqA a haA)).2 b hp).symm

/-- Direct path-union leveling compiler (`Lemma 9`): turns any `NonObliviousROBP n D` into a
length-`n` `ObliviousDPBP n D n` of **identical width** `bp.size` (leveled total nodes
`(n + 1) * bp.size ≤ 2 * n ^ 2 * bp.size`) with fixed query order `queryIdx t = t`. -/
noncomputable def robpToObliviousBP {n D : Nat} (bp : NonObliviousROBP n D) :
    ObliviousDPBP n D n where
  size := bp.size
  size_pos := bp.size_pos
  start := bp.start
  queryIdx := fun t => t
  step := fun t u val =>
    if bp.isSink u = false ∧ (robpPathUnion bp u).card = t.val then bp.next u val else u
  out := bp.out

/-- Step projection for `robpToObliviousBP`. -/
theorem robpToObliviousBP_step {n D : Nat} (bp : NonObliviousROBP n D)
    (t : Fin n) (u : Fin bp.size) (val : Fin D) :
    (robpToObliviousBP bp).step t u val =
      if bp.isSink u = false ∧ (robpPathUnion bp u).card = t.val then bp.next u val else u := by
  classical
  rfl

/-- **BLP15 Lemma 9 (Non-Oblivious ROBP to Length-`n` Oblivious BP for Symmetric `MedianBit`):**
If a read-once non-oblivious branching program `bp : NonObliviousROBP n (2 * n)` computes
`MedianBit(n)` on all injective inputs (`2 ≤ n`), then `oblivBP := robpToObliviousBP bp` is a
length-`n`, width-`bp.size` oblivious `2n`-way branching program computing `MedianBit(n)` on all
injective inputs (with leveled node count `(n + 1) * bp.size ≤ 2 * n ^ 2 * bp.size`). -/
theorem lemma9_nonoblivious_to_oblivious {n : Nat} (hn2 : 2 ≤ n)
    (bp : NonObliviousROBP n (2 * n)) (hro : bp.IsReadOnce)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    (n + 1) * (robpToObliviousBP bp).size ≤ 2 * n ^ 2 * bp.size ∧
    ∀ x : Fin n → Fin (2 * n), Function.Injective x →
      (robpToObliviousBP bp).eval x = medianBit n x := by
  classical
  refine ⟨by
    have hle : n + 1 ≤ 2 * n ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right bp.size hle, fun x hx => ?_⟩
  let obp := robpToObliviousBP bp
  have hD : 0 < 2 * n := by omega
  -- Trace active transitions of `obp` on `x` up to layer `k ≤ n`, building a `ReachPath` and
  -- partial variable–layer matching `pairs` with strictly increasing layer indices `< k`.
  have htrace : ∀ k ≤ n,
      ∃ (pairs : List (Fin n × Fin n)),
        ReachPath bp bp.start (obp.stateAt x k) (pairs.map Prod.fst) ∧
        (pairs.map Prod.fst).Nodup ∧
        (pairs.map Prod.snd).Nodup ∧
        (∀ p ∈ pairs, p.2.val < k) ∧
        (bp.isSink (obp.stateAt x k) = false → k ≤ (robpPathUnion bp (obp.stateAt x k)).card) ∧
        (∀ (x' : Fin n → Fin (2 * n)),
          (∀ p ∈ pairs, x' p.1 = x p.2) →
          bp.stateAt x' pairs.length = obp.stateAt x k) := by
    intro k hk
    induction k with
    | zero =>
        refine ⟨[], ReachPath.nil bp.start, List.nodup_nil, List.nodup_nil,
          (fun _ h => by cases h), (fun _ => Nat.zero_le _), (fun _ _ => rfl)⟩
    | succ k ih =>
        obtain ⟨pairs, hpath, hnd1, hnd2, hlt_k, hcard_ge, hsim⟩ := ih (by omega)
        have hk_lt : k < n := by omega
        let u : Fin bp.size := obp.stateAt x k
        have hstep_eq : obp.stateAt x (k + 1) =
            if bp.isSink u = false ∧ (robpPathUnion bp u).card = k then
              bp.next u (x ⟨k, hk_lt⟩) else u := by
          dsimp only [ObliviousDPBP.stateAt]
          simp only [hk_lt, ↓reduceDIte]
          exact robpToObliviousBP_step bp ⟨k, hk_lt⟩ u (x ⟨k, hk_lt⟩)
        by_cases hact : bp.isSink u = false ∧ (robpPathUnion bp u).card = k
        · have hnext : obp.stateAt x (k + 1) = bp.next u (x ⟨k, hk_lt⟩) := by
            rw [hstep_eq]; split_ifs; rfl
          rw [hnext]
          have hstrict := robpPathUnion_step_strict hD bp hro ⟨_, hpath⟩ hact.1 (x ⟨k, hk_lt⟩)
          let pnew : Fin n × Fin n := (bp.var u, ⟨k, hk_lt⟩)
          refine ⟨pairs ++ [pnew], ?_, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_append, List.map_singleton]
            exact hpath.append (ReachPath.cons (x ⟨k, hk_lt⟩) hact.1 rfl (ReachPath.nil _))
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hnd1, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton.mp hb] at heq; subst heq
            exact hstrict.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, _, hpath, ha⟩)
          · rw [List.map_append, List.map_singleton, List.nodup_append]
            refine ⟨hnd2, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
            rw [List.mem_singleton.mp hb] at heq
            obtain ⟨q, hq, hq2⟩ := List.mem_map.mp ha
            have := hlt_k q hq
            have hqv := congrArg Fin.val (hq2.trans heq)
            dsimp only [pnew] at hqv; omega
          · intro q hq
            rcases List.mem_append.mp hq with h1 | h2
            · have := hlt_k q h1; omega
            · rw [List.mem_singleton.mp h2]; dsimp only [pnew]; omega
          · intro _; exact le_trans (Nat.succ_le_succ (le_of_eq hact.2.symm)) hstrict.2.2.2.1
          · intro x' hx'
            rw [List.length_append, List.length_singleton]
            dsimp only [NonObliviousROBP.stateAt]
            have hprev := hsim x' fun q hq => hx' q (List.mem_append_left _ hq)
            rw [hprev, hact.1]; simp only [Bool.false_eq_true, ↓reduceIte]
            have hcur := hx' pnew (List.mem_append_right _ (List.mem_singleton.mpr rfl))
            dsimp only [pnew] at hcur; rw [hcur]
        · have hstay : obp.stateAt x (k + 1) = u := by
            rw [hstep_eq]; split_ifs; rfl
          rw [hstay]
          refine ⟨pairs, hpath, hnd1, hnd2, fun q hq => by have := hlt_k q hq; omega, ?_, hsim⟩
          intro hns
          have hge := hcard_ge hns
          have hne : (robpPathUnion bp u).card ≠ k := fun heq => hact ⟨hns, heq⟩
          dsimp only [u] at hne ⊢; omega
  obtain ⟨pairs, hpath, hnd1, hnd2, _, hcard_ge, hsim⟩ := htrace n (le_refl n)
  -- At layer `n`, `obp.stateAt x n` MUST be a sink because any reachable non-sink has `|I_v| < n`.
  have hsink_n : bp.isSink (obp.stateAt x n) = true := by
    cases hs : bp.isSink (obp.stateAt x n)
    · have hge := hcard_ge hs
      have hlt := (robpPathUnion_step_strict hD bp hro ⟨_, hpath⟩ hs ⟨0, hD⟩).2.2.2.2
      omega
    · rfl
  -- Extend `pairs` to a full permutation `σ : Fin n ≃ Fin n`.
  obtain ⟨σ, hσ⟩ := extend_partial_perm pairs hnd1 hnd2
  let x' : Fin n → Fin (2 * n) := fun i => x (σ i)
  have hx'_inj : Function.Injective x' := hx.comp σ.injective
  have hlen_le : pairs.length ≤ n := by
    have h1 : (pairs.map Prod.fst).length ≤ Fintype.card (Fin n) := hnd1.length_le_card
    simpa using h1
  have hstate_at_len : bp.stateAt x' pairs.length = obp.stateAt x n :=
    hsim x' fun p hp => by dsimp only [x']; rw [hσ p hp]
  -- Since `bp.stateAt x' pairs.length` is a sink, it stays absorbing through step `n`.
  have hsink_len : bp.isSink (bp.stateAt x' pairs.length) = true := by
    rw [hstate_at_len]; exact hsink_n
  have habsorb : ∀ d : Nat, bp.stateAt x' (pairs.length + d) = bp.stateAt x' pairs.length := by
    intro d
    induction d with
    | zero => rfl
    | succ d ih =>
        rw [← Nat.add_assoc]; dsimp only [NonObliviousROBP.stateAt]
        rw [ih, hsink_len]; simp only [↓reduceIte]
  have hstate_n : bp.stateAt x' n = obp.stateAt x n := by
    have heq_len : bp.stateAt x' n = bp.stateAt x' pairs.length := by
      calc bp.stateAt x' n = bp.stateAt x' (pairs.length + (n - pairs.length)) :=
              congrArg (bp.stateAt x') (by omega)
        _ = bp.stateAt x' pairs.length := habsorb (n - pairs.length)
    exact heq_len.trans hstate_at_len
  calc obp.eval x = bp.out (obp.stateAt x n) := rfl
    _ = bp.out (bp.stateAt x' n) := congrArg bp.out hstate_n.symm
    _ = bp.eval x' := rfl
    _ = medianBit n x' := hcorr x' hx'_inj
    _ = medianBit n x := medianBit_perm n x σ

/-- **BLP15 Corollary 10 (Exponential `2^{n^{Ω(1)}}` Lower Bound for Non-Oblivious ROBPs):**
Any read-once non-oblivious `2n`-way branching program `bp` computing `MedianBit(n)` (even `n ≥ 2`)
on all distinct inputs satisfies `n < 16 * (stepBound m L) ^ 64` and
`((n / 16) ^ (1 / 64)) / (819200 * L ^ 4) ≤ m`, where `m = max 1 (Nat.clog 2 bp.size)` and
`L = max 11 (Nat.clog 2 n)`, i.e., `bp.size = 2^{Ω(n^{1/64} / (log₂ n)^4)}`. -/
theorem corollary10_nonoblivious_robp_exp_lb {n : Nat} (hn : 2 ∣ n) (hn2 : 2 ≤ n)
    (bp : NonObliviousROBP n (2 * n)) (hro : bp.IsReadOnce)
    (hcorr : ∀ x : Fin n → Fin (2 * n), Function.Injective x → bp.eval x = medianBit n x) :
    let m := max 1 (Nat.clog 2 bp.size)
    let L := max 11 (Nat.clog 2 n)
    n < 16 * (stepBound m L) ^ 64 ∧
    ((n : ℝ) / 16) ^ ((64 : ℝ)⁻¹) / (819200 * (L : ℝ) ^ 4) ≤ (m : ℝ) := by
  have hobliv := (lemma9_nonoblivious_to_oblivious hn2 bp hro hcorr).2
  have htow := (theorem6_oblivious_bp_tower_bound hn hn2 (k := 1) (le_refl 1) (by omega)
    (robpToObliviousBP bp) hobliv).2
  have hsz := theorem6_size_lower_bound hn hn2 (k := 1) (le_refl 1) (by omega)
    (robpToObliviousBP bp) hobliv
  refine ⟨htow, ?_⟩
  have h1 : (2 : ℝ) ^ (4 * 1 ^ 2) = 16 := by norm_num
  have h2 : ((2 ^ (4 * 1 + 2) : Nat) : ℝ) = 64 := by norm_num
  have h3 : 8 * 1 + 3 = 11 := rfl
  rw [h1, h2, h3] at hsz
  exact hsz

end Lemma9AndCorollary10

/-! ## Section 6: Clocked `Type 0` `InBM_P` Decision Verifiers -/

section ClockedBMPVerifiers

/-- Boolean equality test on binary-encoded natural words via `ltNatB`. -/
def eqNatB (a b : Word) : Bool :=
  !(ltNatB a b || ltNatB b a)

/-- Boolean `≤` test on binary-encoded natural words via `ltNatB`. -/
def leNatB (a b : Word) : Bool :=
  !(ltNatB b a)

/-- Exactness of `eqNatB` against decoded equality. -/
theorem eqNatB_iff (a b : Word) : eqNatB a b = true ↔ decodeNatB a = decodeNatB b := by
  unfold eqNatB
  cases h1 : ltNatB a b <;> cases h2 : ltNatB b a
  · have hn1 : ¬(decodeNatB a < decodeNatB b) := by rw [← ltNatB_iff, h1]; decide
    have hn2 : ¬(decodeNatB b < decodeNatB a) := by rw [← ltNatB_iff, h2]; decide
    simp; omega
  · have hn2 : decodeNatB b < decodeNatB a := (ltNatB_iff b a).mp h2
    simp; omega
  · have hn1 : decodeNatB a < decodeNatB b := (ltNatB_iff a b).mp h1
    simp; omega
  · have hn1 : decodeNatB a < decodeNatB b := (ltNatB_iff a b).mp h1
    have hn2 : decodeNatB b < decodeNatB a := (ltNatB_iff b a).mp h2
    simp; omega

/-- Exactness of `leNatB` against decoded inequality. -/
theorem leNatB_iff (a b : Word) : leNatB a b = true ↔ decodeNatB a ≤ decodeNatB b := by
  unfold leNatB
  cases h1 : ltNatB b a
  · have hn1 : ¬(decodeNatB b < decodeNatB a) := by rw [← ltNatB_iff, h1]; decide
    simp; omega
  · have hn1 : decodeNatB b < decodeNatB a := (ltNatB_iff b a).mp h1
    simp; omega

/-- Clocked `CorePolyTimeFn` closure for `eqNatB`. -/
theorem core_eqNatB_of {fa fb : Word → Word} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [eqNatB (fa x) (fb x)]) :=
  (core_notW (core_orW (core_ltNatB_of hfa hfb) (core_ltNatB_of hfb hfa))).of_eq fun _ => rfl

/-- Clocked `CorePolyTimeFn` closure for `leNatB`. -/
theorem core_leNatB_of {fa fb : Word → Word} (hfa : CorePolyTimeFn fa) (hfb : CorePolyTimeFn fb) :
    CorePolyTimeFn (fun x => [leNatB (fa x) (fb x)]) :=
  (core_notW (core_ltNatB_of hfb hfa)).of_eq fun _ => rfl

/-- Clocked `BinaryMachine` verifier for the repaired even-`N` `Lemma 5` relation on encoded
triples `(n, C, h)`: checks canonicality, `1 ≤ h`, `2 * h ≤ n`, and `n ≤ C * (2 * h)`. -/
def lemma5EvenCheckW (pkt : Word) : Bool :=
  let n := fstWord pkt
  let C := fstWord (sndWord pkt)
  let h := sndWord (sndWord pkt)
  let twoH := addNatB h h
  isCanonNatB n && isCanonNatB C && isCanonNatB h &&
    ltNatB [] h && leNatB twoH n && leNatB n (mulNatB C twoH)

/-- Exact `InBM_P` membership of `lemma5EvenCheckW` via `CorePolyTimeFn`. -/
theorem lemma5EvenCheckW_in_BM_P : InBM_P lemma5EvenCheckW := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hn := core_fst
  have hC := core_fst_of core_snd
  have hh := core_snd_of core_snd
  have h2h := core_addNatB_of hh hh
  have hpre := core_andW (core_andW (core_isCanonNatB_of hn) (core_isCanonNatB_of hC))
    (core_isCanonNatB_of hh)
  have hchk := core_andW (core_andW (core_ltNatB_of (core_const []) hh) (core_leNatB_of h2h hn))
    (core_leNatB_of hn (core_mulNatB_of hC h2h))
  exact (core_andW hpre hchk).of_eq fun _ => by
    dsimp only [lemma5EvenCheckW]; simp [Bool.and_assoc]

/-- Exact soundness and completeness of `lemma5EvenCheckW` on encoded `(n, C, h)` triples. -/
theorem lemma5EvenCheckW_iff (n C h : Nat) :
    lemma5EvenCheckW (bmTuple3 (encodeNatB n) (encodeNatB C) (encodeNatB h)) = true ↔
      1 ≤ h ∧ 2 * h ≤ n ∧ n ≤ C * (2 * h) := by
  rw [bmTuple3_eq_pairWord]
  dsimp only [lemma5EvenCheckW]
  simp only [fstWord_pairWord, sndWord_pairWord, isCanonNatB_encodeNatB, Bool.true_and,
    Bool.and_eq_true, ltNatB_iff, leNatB_iff, addNatB_spec, mulNatB_spec, decodeNatB_encodeNatB]
  change (0 < h ∧ h + h ≤ n) ∧ n ≤ C * (h + h) ↔ 1 ≤ h ∧ 2 * h ≤ n ∧ n ≤ C * (2 * h)
  have h2 : h + h = 2 * h := by ring
  rw [h2]; omega

/-- Clocked `BinaryMachine` verifier for a saturated `Lemma 8` NROBP transition
`((r, m), (ℓ, e), (val, ℓ', e'))` checking canonicality, `ℓ < r`, `e ≤ r`, and the exact saturated
update rule (`val < m`, `val = m`, or `m < val`). -/
def lemma8SatStepCheckW (pkt : Word) : Bool :=
  let rm := fstWord pkt
  let le := fstWord (sndWord pkt)
  let nxt := sndWord (sndWord pkt)
  let r := fstWord rm; let m := sndWord rm
  let ℓ := fstWord le; let e := sndWord le
  let val := fstWord nxt; let ℓ' := fstWord (sndWord nxt); let e' := sndWord (sndWord nxt)
  let ℓ1 := addNatB ℓ [true]
  let e1 := addNatB e [true]
  let rem1 := subNatB r ℓ1
  let rem0 := subNatB r ℓ
  let canon := isCanonNatB r && isCanonNatB m && isCanonNatB ℓ && isCanonNatB e &&
    isCanonNatB val && isCanonNatB ℓ' && isCanonNatB e'
  let brLt := ltNatB val m && ltNatB ℓ1 r && eqNatB ℓ' ℓ1 &&
    ((eqNatB e' rem1 && leNatB rem1 e) || (eqNatB e' e && ltNatB e rem1))
  let brEq := eqNatB val m && eqNatB ℓ' ℓ &&
    ((eqNatB e' rem0 && leNatB rem0 e1) || (eqNatB e' e1 && ltNatB e1 rem0))
  let brGt := ltNatB m val && eqNatB ℓ' ℓ && eqNatB e' e
  canon && ltNatB ℓ r && leNatB e r && (brLt || brEq || brGt)

/-- Exact `InBM_P` membership of `lemma8SatStepCheckW` via `CorePolyTimeFn`. -/
theorem lemma8SatStepCheckW_in_BM_P : InBM_P lemma8SatStepCheckW := by
  refine inBM_P_of_corePolyTimeFn ?_
  have hrm := core_fst
  have hle := core_fst_of core_snd
  have hnxt := core_snd_of core_snd
  have hr := core_fst_of hrm; have hm := core_snd_of hrm
  have hℓ := core_fst_of hle; have he := core_snd_of hle
  have hval := core_fst_of hnxt
  have hℓ' := core_fst_of (core_snd_of hnxt); have he' := core_snd_of (core_snd_of hnxt)
  have hℓ1 := core_addNatB_of hℓ (core_const [true])
  have he1 := core_addNatB_of he (core_const [true])
  have hrem1 := core_subNatB_of hr hℓ1
  have hrem0 := core_subNatB_of hr hℓ
  have hcan := core_andW (core_andW (core_andW (core_isCanonNatB_of hr) (core_isCanonNatB_of hm))
      (core_andW (core_isCanonNatB_of hℓ) (core_isCanonNatB_of he)))
    (core_andW (core_isCanonNatB_of hval) (core_andW (core_isCanonNatB_of hℓ') (core_isCanonNatB_of he')))
  have hmin1 := core_orW
    (core_andW (core_eqNatB_of he' hrem1) (core_leNatB_of hrem1 he))
    (core_andW (core_eqNatB_of he' he) (core_ltNatB_of he hrem1))
  have hmin0 := core_orW
    (core_andW (core_eqNatB_of he' hrem0) (core_leNatB_of hrem0 he1))
    (core_andW (core_eqNatB_of he' he1) (core_ltNatB_of he1 hrem0))
  have hbrLt := core_andW (core_andW (core_ltNatB_of hval hm) (core_ltNatB_of hℓ1 hr))
    (core_andW (core_eqNatB_of hℓ' hℓ1) hmin1)
  have hbrEq := core_andW (core_andW (core_eqNatB_of hval hm) (core_eqNatB_of hℓ' hℓ)) hmin0
  have hbrGt := core_andW (core_andW (core_ltNatB_of hm hval) (core_eqNatB_of hℓ' hℓ))
    (core_eqNatB_of he' he)
  have hpre := core_andW (core_andW hcan (core_ltNatB_of hℓ hr)) (core_leNatB_of he hr)
  have hall := core_andW hpre (core_orW (core_orW hbrLt hbrEq) hbrGt)
  exact hall.of_eq fun _ => by
    dsimp only [lemma8SatStepCheckW]; simp [Bool.and_assoc, Bool.or_assoc]

/-- Exact soundness and completeness of `lemma8SatStepCheckW` on encoded transition tuples. -/
theorem lemma8SatStepCheckW_iff (r m ℓ e val ℓ' e' : Nat) :
    lemma8SatStepCheckW
        (bmTuple3 (bmTuple2 (encodeNatB r) (encodeNatB m))
          (bmTuple2 (encodeNatB ℓ) (encodeNatB e))
          (bmTuple3 (encodeNatB val) (encodeNatB ℓ') (encodeNatB e'))) = true ↔
      ℓ < r ∧ e ≤ r ∧
      (if val < m then ℓ + 1 < r ∧ ℓ' = ℓ + 1 ∧ e' = min (r - (ℓ + 1)) e
       else if val = m then ℓ' = ℓ ∧ e' = min (r - ℓ) (e + 1)
       else ℓ' = ℓ ∧ e' = e) := by
  rw [bmTuple3_eq_pairWord, bmTuple2_eq_pairWord, bmTuple2_eq_pairWord, bmTuple3_eq_pairWord]
  dsimp only [lemma8SatStepCheckW]
  simp only [fstWord_pairWord, sndWord_pairWord, isCanonNatB_encodeNatB, Bool.true_and,
    Bool.and_eq_true, Bool.or_eq_true, ltNatB_iff, leNatB_iff, eqNatB_iff,
    addNatB_spec, decodeNatB_encodeNatB]
  have h1 : decodeNatB [true] = 1 := rfl
  rw [h1]
  have hsub0 : ℓ < r → decodeNatB (subNatB (encodeNatB r) (encodeNatB ℓ)) = r - ℓ := fun h => by
    rw [(subNatB_spec (by rw [decodeNatB_encodeNatB, decodeNatB_encodeNatB]; omega)).2.1,
      decodeNatB_encodeNatB, decodeNatB_encodeNatB]
  have hsub1 : ℓ + 1 < r →
      decodeNatB (subNatB (encodeNatB r) (addNatB (encodeNatB ℓ) [true])) = r - (ℓ + 1) := fun h => by
    have hadd := (addNatB_spec (encodeNatB ℓ) [true]).2.1
    rw [(subNatB_spec (by rw [hadd, decodeNatB_encodeNatB, decodeNatB_encodeNatB, h1]; omega)).2.1,
      hadd, decodeNatB_encodeNatB, decodeNatB_encodeNatB, h1]
  constructor
  · rintro ⟨⟨hℓr, her⟩, (⟨⟨⟨hvm, hℓ1r⟩, hℓ'eq⟩, hmin⟩ | ⟨⟨hvm, hℓ'eq⟩, hmin⟩) | ⟨⟨hvm, hℓ'eq⟩, he'eq⟩⟩
    · refine ⟨hℓr, her, ?_⟩
      simp only [hvm, ↓reduceIte, hsub1 hℓ1r] at hmin ⊢
      refine ⟨hℓ1r, hℓ'eq, by rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
    · refine ⟨hℓr, her, ?_⟩
      have hnot : ¬(val < m) := by omega
      simp only [hnot, ↓reduceIte]
      simp only [hvm, ↓reduceIte]
      rw [hsub0 hℓr] at hmin
      exact ⟨hℓ'eq, by rcases hmin with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩
    · refine ⟨hℓr, her, ?_⟩
      have hnot1 : ¬(val < m) := by omega
      have hnot2 : val ≠ m := by omega
      simp only [hnot1, hnot2, ↓reduceIte]; exact ⟨hℓ'eq, he'eq⟩
  · rintro ⟨hℓr, her, hbr⟩
    refine ⟨⟨hℓr, her⟩, ?_⟩
    by_cases h1lt : val < m
    · simp only [h1lt, ↓reduceIte] at hbr
      left; left; refine ⟨⟨⟨h1lt, hbr.1⟩, hbr.2.1⟩, ?_⟩
      rw [hsub1 hbr.1]
      by_cases hc : r - (ℓ + 1) ≤ e
      · left; exact ⟨by omega, hc⟩
      · right; exact ⟨by omega, by omega⟩
    · by_cases h2eq : val = m
      · simp only [h1lt, ↓reduceIte] at hbr
        simp only [h2eq, ↓reduceIte] at hbr
        left; right; refine ⟨⟨h2eq, hbr.1⟩, ?_⟩
        rw [hsub0 hℓr]
        by_cases hc : r - ℓ ≤ e + 1
        · left; exact ⟨by omega, hc⟩
        · right; exact ⟨by omega, by omega⟩
      · simp only [h1lt, h2eq, ↓reduceIte] at hbr
        right; exact ⟨⟨by omega, hbr.1⟩, hbr.2⟩

end ClockedBMPVerifiers

end PNP.BLP15ObliviousMedianTradeoffTheorem
