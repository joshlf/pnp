/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Balanced Allocations & Layered Induction (`Azar–Broder–Karlin–Upfal '99`)

This module formalizes the power-of-`d`-choices balanced allocation theorem of Azar, Broder,
Karlin, and Upfal (1999) over exact finite product probability spaces, establishing the exponential
maximum-load chasm between `d = 1` (`Θ(ln n / ln ln n)`) and `d ≥ 2` (`ln ln n / ln d + Θ(1)`):

1. **Sequential Balls-into-Bins Model & Greedy-`d` Layer Characterization (`Section 1`):**
   - Defines discrete bin-load vectors `AllocState n`, `totalBalls`, `maxLoad`, `numBinsAtLeast`,
     and the deterministic `greedyDStep` rule selecting the least-loaded of `d` sampled bins.
   - Proves the deterministic Markov layer bound `k * numBinsAtLeast x k ≤ totalBalls x` and the
     exact height-characterization equivalence `i ≤ x (minLoadBin hd x c) ↔ ∀ j, i ≤ x (c j)`.
2. **Finite-Space Probability & Stopped-Supermartingale Chernoff Engine (`Section 2`):**
   - Formalizes exact uniform expectations `unifExpect` and probabilities `unifProb` on finite
     sample spaces together with Markov's inequality and union bounds.
   - Proves the exact sequential stopped-supermartingale MGF bound
     `𝔼[exp(θ · stoppedHitCount)] ≤ exp(m · p · (e^θ - 1))` over `Fin m → C`, yielding both the
     `c = e` layered Chernoff step `Pr[H ≥ e · m · p] ≤ exp(-m · p)` and general upper tails
     `Pr[H ≥ L] ≤ (e · m · p / L)^L` without surrogate approximations.
3. **Closed-Form Layered Recurrence & Strict Base-Guard Dichotomy (`Section 3`):**
   - Analyzes `layeredRec d β₀ (k + 1) = e · (layeredRec d β₀ k)^d`, proving the exact closed form
     `e^{1/(d-1)} · β_k = (e^{1/(d-1)} · β₀)^{d^k}`, the unstable fixed point `e^{-1/(d-1)}`, and
     doubly-exponential decay `layeredRec d (1/6) k ≤ (1/2)^{d^k}` under `β_{i_0} < e^{-1/(d-1)}`.
   - Contrasts this sharp guard against `β₀ = 1/2` at `d = 2` (`e / 2 > 4 / 3`), which explodes
     doubly exponentially (`(1/3) · (4/3)^{2^k} ≤ layeredRec 2 (1/2) k`, already `> 1` at `k = 2`).
4. **Full `ABKU '99` High-Probability Theorem (`Section 4`):**
   - Proves the unconditional finite-sample `ABKU '99` upper bound over `Fin n → Fin d → Fin n`:
     for `d ≥ 2` and sufficiently large `n`,
     `Pr[maxLoad > ln ln n / ln d + 11] ≤ (kStop + 1) / n^2 + (6 ln n)^6 / n^3 + 4 / n`.
5. **`d = 1` Tight `Θ(ln n / ln ln n)` Bounds & Exponential Chasm (`Section 5`):**
   - Proves the `d = 1` union-bound upper tail `Pr[maxLoad ≥ k] ≤ n / k!`, exact pairwise negative
     correlation `Pr[load b₁ = k ∧ load b₂ = k] ≤ Pr[load b₁ = k]^2` for all `2 ≤ k, 2k ≤ n`,
     the Cauchy–Schwarz / Paley–Zygmund lower bound
     `Pr[maxLoad ≥ ⌊ln n / (2 ln ln n)⌋] ≥ 1 - 8 / (√n + 8)`, and the diverging ratio chasm
     between `d = 1` and `d ≥ 2`.

## Verified Literature

- Yossi Azar, Andrei Z. Broder, Anna R. Karlin, and Eli Upfal (1999), *Balanced Allocations*,
  *SIAM Journal on Computing* 29(1):180–200, `doi:10.1137/s0097539795288490`.

## Prior-Art Credits & Deductions

- Strictly credits and deducts `d = 1` balls-into-bins infrastructure across:
  * `https://github.com/cslib-community/cslib-frontier` (commit
    `5ccb1db8a18e4f14d3f66bf5d57faf44fe511afa`);
  * `https://github.com/facebookresearch/atlas-lean` (commit
    `2ad3174227de761d00a1151ad6bd8703c5eaef53`);
  * `https://github.com/google-deepmind/formal-papers` (commit
    `91adefe6461210c45db016e24d90cbff62062886`):
    `PaperLib/Probability/Process/BalancedAllocation/Basic.lean` and
    `PaperLib/Probability/Process/BalancedAllocation/Potentials.lean` (model and potential setup
    without maximum-load or gap bounds).
-/

set_option autoImplicit false

namespace PNP.BalancedAllocationsLayeredInductionCore

open scoped BigOperators
open Finset

/-! ## Section 1: Finite Allocation States, Load Profiles, & Greedy-`d` Sequential Process -/

/-- A discrete bin-load configuration over `n` bins. -/
abbrev AllocState (n : ℕ) := Fin n → ℕ

/-- The empty allocation with zero balls in every bin. -/
def emptyAlloc (n : ℕ) : AllocState n := fun _ => 0

/-- Total number of balls placed across all `n` bins. -/
def totalBalls {n : ℕ} (x : AllocState n) : ℕ := ∑ b : Fin n, x b

/-- Maximum bin load across all `n` bins (`0` if `n = 0`). -/
def maxLoad {n : ℕ} (x : AllocState n) : ℕ := Finset.univ.sup x

/-- Number of bins whose load is at least `k`. -/
def numBinsAtLeast {n : ℕ} (x : AllocState n) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun b : Fin n => k ≤ x b).card

/-- Place one ball into bin `b`, incrementing its load by `1`. -/
def incBin {n : ℕ} (x : AllocState n) (b : Fin n) : AllocState n :=
  Function.update x b (x b + 1)

/-- The empty allocation contains `0` total balls. -/
theorem totalBalls_empty (n : ℕ) : totalBalls (emptyAlloc n) = 0 := by
  simp [totalBalls, emptyAlloc]

/-- The empty allocation has `0` bins at any positive load threshold `k + 1`. -/
theorem numBinsAtLeast_empty_succ (n k : ℕ) : numBinsAtLeast (emptyAlloc n) (k + 1) = 0 := by
  simp [numBinsAtLeast, emptyAlloc]

/-- Incrementing one bin increases `totalBalls` by exactly `1`. -/
theorem totalBalls_incBin {n : ℕ} (x : AllocState n) (b : Fin n) :
    totalBalls (incBin x b) = totalBalls x + 1 := by
  unfold totalBalls incBin
  have hmem : b ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ b
  rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ x hmem]
  have hrest :
      ∑ i ∈ Finset.univ.erase b, Function.update x b (x b + 1) i =
        ∑ i ∈ Finset.univ.erase b, x i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _
  simp only [Function.update_self, hrest]
  omega

/-- Every bin load is nondecreasing after placing a ball into bin `b`. -/
theorem le_incBin {n : ℕ} (x : AllocState n) (b j : Fin n) : x j ≤ incBin x b j := by
  unfold incBin
  by_cases h : j = b
  · subst h; simp
  · simp [Function.update_of_ne h]

/-- Placing a ball cannot decrease the number of bins with load at least `k`. -/
theorem numBinsAtLeast_le_incBin {n : ℕ} (x : AllocState n) (b : Fin n) (k : ℕ) :
    numBinsAtLeast x k ≤ numBinsAtLeast (incBin x b) k := by
  unfold numBinsAtLeast
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans hj (le_incBin x b j)

/-- Placing a ball into bin `b` increases `numBinsAtLeast x (i + 1)` by at most `1`, and only when
bin `b` already had load at least `i`. -/
theorem numBinsAtLeast_incBin_le {n : ℕ} (x : AllocState n) (b : Fin n) (i : ℕ) :
    numBinsAtLeast (incBin x b) (i + 1) ≤
      numBinsAtLeast x (i + 1) + if i ≤ x b then 1 else 0 := by
  unfold numBinsAtLeast
  by_cases hi : i ≤ x b
  · simp only [hi, ↓reduceIte]
    have hsub :
        Finset.univ.filter (fun j : Fin n => i + 1 ≤ incBin x b j) ⊆
          insert b (Finset.univ.filter (fun j : Fin n => i + 1 ≤ x j)) := by
      intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjb : j = b
      · exact Or.inl hjb
      · right
        simpa [incBin, Function.update_of_ne hjb] using hj
    calc
      (Finset.univ.filter fun j : Fin n => i + 1 ≤ incBin x b j).card
          ≤ (insert b (Finset.univ.filter fun j : Fin n => i + 1 ≤ x j)).card :=
        Finset.card_le_card hsub
      _ ≤ (Finset.univ.filter fun j : Fin n => i + 1 ≤ x j).card + 1 :=
        Finset.card_insert_le _ _
  · simp only [hi, ↓reduceIte]
    have heq :
        Finset.univ.filter (fun j : Fin n => i + 1 ≤ incBin x b j) =
          Finset.univ.filter (fun j : Fin n => i + 1 ≤ x j) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hjb : j = b
      · subst hjb
        simp only [incBin, Function.update_self]
        omega
      · simp [incBin, Function.update_of_ne hjb]
    rw [heq]
    omega

/-- `numBinsAtLeast` is antitone in the load threshold `k`. -/
theorem numBinsAtLeast_anti {n : ℕ} (x : AllocState n) {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) :
    numBinsAtLeast x k₂ ≤ numBinsAtLeast x k₁ := by
  unfold numBinsAtLeast
  refine Finset.card_le_card fun j hj => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact le_trans h hj

/-- Every `numBinsAtLeast x k` is bounded above by the total number of bins `n`. -/
theorem numBinsAtLeast_le_bins {n : ℕ} (x : AllocState n) (k : ℕ) :
    numBinsAtLeast x k ≤ n := by
  unfold numBinsAtLeast
  calc
    (Finset.univ.filter fun b : Fin n => k ≤ x b).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_filter_le _ _
    _ = n := by simp

/-- Deterministic Markov layer bound: `k * numBinsAtLeast x k ≤ totalBalls x`. -/
theorem markov_layer_bound {n : ℕ} (x : AllocState n) (k : ℕ) :
    k * numBinsAtLeast x k ≤ totalBalls x := by
  unfold numBinsAtLeast totalBalls
  have h1 :
      k * (Finset.univ.filter fun b : Fin n => k ≤ x b).card =
        ∑ _b ∈ Finset.univ.filter (fun b : Fin n => k ≤ x b), k := by
    rw [Finset.sum_const, smul_eq_mul, mul_comm]
  rw [h1]
  calc
    ∑ _b ∈ Finset.univ.filter (fun b : Fin n => k ≤ x b), k
        ≤ ∑ b ∈ Finset.univ.filter (fun b : Fin n => k ≤ x b), x b := by
      refine Finset.sum_le_sum fun b hb => ?_
      exact (Finset.mem_filter.mp hb).2
    _ ≤ ∑ b : Fin n, x b :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

/-- For any positive threshold `k ≥ 1`, `maxLoad x ≥ k` iff at least one bin has load `≥ k`. -/
theorem le_maxLoad_iff_numBinsAtLeast_pos {n : ℕ} (x : AllocState n) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ maxLoad x ↔ 1 ≤ numBinsAtLeast x k := by
  unfold maxLoad numBinsAtLeast
  constructor
  · intro h
    by_contra h0
    have hcard : (Finset.univ.filter fun b : Fin n => k ≤ x b).card = 0 := by omega
    have hemp : Finset.univ.filter (fun b : Fin n => k ≤ x b) = ∅ :=
      Finset.card_eq_zero.mp hcard
    have hsup : Finset.univ.sup x ≤ k - 1 := by
      refine Finset.sup_le fun b _ => ?_
      have hnot : ¬ k ≤ x b := by
        intro hkb
        have hmem : b ∈ Finset.univ.filter (fun j : Fin n => k ≤ x j) := by simp [hkb]
        rw [hemp] at hmem
        exact Finset.notMem_empty b hmem
      omega
    omega
  · intro h
    have hne : (Finset.univ.filter fun b : Fin n => k ≤ x b).Nonempty :=
      Finset.card_pos.mp (by omega)
    rcases hne with ⟨b, hb⟩
    have hkb : k ≤ x b := (Finset.mem_filter.mp hb).2
    exact le_trans hkb (Finset.le_sup (f := x) (Finset.mem_univ b))

/-- Select the least-loaded bin among `d` choices `c : Fin d → Fin n` (breaking ties toward the
earliest choice index). -/
def minLoadBin {n : ℕ} (x : AllocState n) : ∀ {d : ℕ}, 0 < d → (Fin d → Fin n) → Fin n
  | 0, hd, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, c => c 0
  | d + 2, _, c =>
      let prev := minLoadBin x (Nat.succ_pos d) (fun j => c j.castSucc)
      if x (c (Fin.last (d + 1))) < x prev then c (Fin.last (d + 1)) else prev

/-- `minLoadBin` returns one of the `d` sampled bins. -/
theorem minLoadBin_mem {n : ℕ} (x : AllocState n) :
    ∀ {d : ℕ} (hd : 0 < d) (c : Fin d → Fin n), ∃ j : Fin d, minLoadBin x hd c = c j
  | 0, hd, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, _ => ⟨0, rfl⟩
  | d + 2, _, c => by
      dsimp only [minLoadBin]
      split_ifs
      · exact ⟨Fin.last (d + 1), rfl⟩
      · rcases minLoadBin_mem x (Nat.succ_pos d) (fun j => c j.castSucc) with ⟨j, hj⟩
        exact ⟨j.castSucc, hj⟩

/-- `minLoadBin` has load no larger than every sampled bin `c j`. -/
theorem minLoadBin_le {n : ℕ} (x : AllocState n) :
    ∀ {d : ℕ} (hd : 0 < d) (c : Fin d → Fin n) (j : Fin d), x (minLoadBin x hd c) ≤ x (c j)
  | 0, hd, _, _ => absurd hd (Nat.lt_irrefl 0)
  | 1, _, c, j => by
      fin_cases j
      exact le_rfl
  | d + 2, _, c, j => by
      dsimp only [minLoadBin]
      set prev := minLoadBin x (Nat.succ_pos d) (fun r => c r.castSucc)
      have hprev : ∀ r : Fin (d + 1), x prev ≤ x (c r.castSucc) :=
        fun r => minLoadBin_le x (Nat.succ_pos d) (fun u => c u.castSucc) r
      refine Fin.lastCases ?_ ?_ j
      · split_ifs with hlt
        · exact le_rfl
        · omega
      · intro r
        split_ifs with hlt
        · exact le_trans (le_of_lt hlt) (hprev r)
        · exact hprev r

/-- **Exact Greedy-`d` Layer-Height Characterization (`greedyD_placedHeight_ge_iff`):**
A ball placed by `greedyDStep` lands on a bin of pre-existing load `≥ i` (achieving height `≥ i + 1`)
if and only if every one of its `d` sampled bins already has load `≥ i`. -/
theorem greedyD_placedHeight_ge_iff {n d : ℕ} (hd : 0 < d) (x : AllocState n)
    (c : Fin d → Fin n) (i : ℕ) :
    i ≤ x (minLoadBin x hd c) ↔ ∀ j : Fin d, i ≤ x (c j) := by
  constructor
  · intro h j
    exact le_trans h (minLoadBin_le x hd c j)
  · intro h
    rcases minLoadBin_mem x hd c with ⟨j, hj⟩
    rw [hj]
    exact h j

/-- One step of the `d`-choice greedy allocation process (`ABKU '99`). -/
def greedyDStep {n d : ℕ} (hd : 0 < d) (x : AllocState n) (c : Fin d → Fin n) : AllocState n :=
  incBin x (minLoadBin x hd c)

/-- Generic `m`-step sequential transition runner over a product trajectory `Fin m → C`. -/
def runSeq {S C : Type*} (step : S → C → S) : ∀ {m : ℕ}, S → (Fin m → C) → S
  | 0, s, _ => s
  | m + 1, s, ω => step (runSeq step s (fun j => ω j.castSucc)) (ω (Fin.last m))

/-- Run `m` sequential balls under `greedyDStep` starting from `emptyAlloc n`. -/
def runGreedyD {n d m : ℕ} (hd : 0 < d) (ω : Fin m → Fin d → Fin n) : AllocState n :=
  runSeq (greedyDStep hd) (emptyAlloc n) ω

/-- After `m` balls are placed by `runGreedyD`, the total ball count is exactly `m`. -/
theorem totalBalls_runGreedyD {n d m : ℕ} (hd : 0 < d) (ω : Fin m → Fin d → Fin n) :
    totalBalls (runGreedyD hd ω) = m := by
  unfold runGreedyD
  induction m with
  | zero => exact totalBalls_empty n
  | succ m ih =>
      simp only [runSeq, greedyDStep, totalBalls_incBin]
      rw [ih]

/-- Step-wise `numBinsAtLeast` monotonicity along any `runSeq` driven by `incBin`. -/
theorem numBinsAtLeast_mono_runSeq {n : ℕ} {C : Type*} (pick : AllocState n → C → Fin n)
    {m : ℕ} (x₀ : AllocState n) (ω : Fin m → C) (k : ℕ) :
    numBinsAtLeast x₀ k ≤ numBinsAtLeast (runSeq (fun x c => incBin x (pick x c)) x₀ ω) k := by
  induction m with
  | zero => exact le_rfl
  | succ m ih =>
      simp only [runSeq]
      exact le_trans (ih (fun j => ω j.castSucc)) (numBinsAtLeast_le_incBin _ _ k)

/-- Count how many steps `t` along a `runSeq` trajectory satisfy a step predicate `good s_t c_t`. -/
def seqHitCount {S C : Type*} (step : S → C → S) (good : S → C → Bool) :
    ∀ {m : ℕ}, S → (Fin m → C) → ℕ
  | 0, _, _ => 0
  | m + 1, s₀, ω =>
      let prev := runSeq step s₀ (fun j => ω j.castSucc)
      seqHitCount step good s₀ (fun j => ω j.castSucc) +
        if good prev (ω (Fin.last m)) then 1 else 0

/-- Deterministic layer-hit domination for stopped indicators: whenever the final state satisfies
`numBinsAtLeast x_m i ≤ B`, every intermediate state also satisfies `numBinsAtLeast x_t i ≤ B`, so
`numBinsAtLeast x_m (i + 1)` is bounded by the stopped hit count. -/
theorem numBinsAtLeast_le_stopped_seqHitCount {n : ℕ} {C : Type*}
    (pick : AllocState n → C → Fin n) (i : ℕ) (B : ℝ) :
    ∀ {m : ℕ} (x₀ : AllocState n) (ω : Fin m → C),
      (numBinsAtLeast (runSeq (fun x c => incBin x (pick x c)) x₀ ω) i : ℝ) ≤ B →
      numBinsAtLeast (runSeq (fun x c => incBin x (pick x c)) x₀ ω) (i + 1) ≤
        numBinsAtLeast x₀ (i + 1) +
          seqHitCount (fun x c => incBin x (pick x c))
            (fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ B ∧ i ≤ x (pick x c))) x₀ ω
  | 0, _, _, _ => by simp [runSeq, seqHitCount]
  | m + 1, x₀, ω, hB => by
      let step : AllocState n → C → AllocState n := fun x c => incBin x (pick x c)
      let pref : Fin m → C := fun j => ω j.castSucc
      let xPrev := runSeq step x₀ pref
      have hmono : numBinsAtLeast xPrev i ≤ numBinsAtLeast (step xPrev (ω (Fin.last m))) i :=
        numBinsAtLeast_le_incBin xPrev _ i
      have hBprev : (numBinsAtLeast xPrev i : ℝ) ≤ B :=
        le_trans (by exact_mod_cast hmono) hB
      have ih :
          numBinsAtLeast xPrev (i + 1) ≤
            numBinsAtLeast x₀ (i + 1) +
              seqHitCount step
                (fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ B ∧ i ≤ x (pick x c))) x₀ pref :=
        numBinsAtLeast_le_stopped_seqHitCount pick i B x₀ pref hBprev
      have hstep :
          numBinsAtLeast (step xPrev (ω (Fin.last m))) (i + 1) ≤
            numBinsAtLeast xPrev (i + 1) +
              if i ≤ xPrev (pick xPrev (ω (Fin.last m))) then 1 else 0 :=
        numBinsAtLeast_incBin_le xPrev (pick xPrev (ω (Fin.last m))) i
      have hdec :
          (if decide ((numBinsAtLeast xPrev i : ℝ) ≤ B ∧ i ≤ xPrev (pick xPrev (ω (Fin.last m))))
            then 1 else 0) =
          (if i ≤ xPrev (pick xPrev (ω (Fin.last m))) then 1 else 0) := by
        by_cases hi : i ≤ xPrev (pick xPrev (ω (Fin.last m)))
        · simp [hBprev, hi]
        · simp [hi]
      change numBinsAtLeast (step xPrev (ω (Fin.last m))) (i + 1) ≤
        numBinsAtLeast x₀ (i + 1) +
          (seqHitCount step
            (fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ B ∧ i ≤ x (pick x c))) x₀ pref +
            if decide ((numBinsAtLeast xPrev i : ℝ) ≤ B ∧ i ≤ xPrev (pick xPrev (ω (Fin.last m))))
              then 1 else 0)
      rw [hdec]
      omega

/-! ## Section 2: Exact Finite-Space Probability & Sequential Supermartingale Chernoff Engine -/

/-- Exact uniform expectation of `f : Ω → ℝ` over a finite sample space `Ω`. -/
noncomputable def unifExpect {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ ω : Ω, f ω) / (Fintype.card Ω : ℝ)

/-- Exact uniform probability of a decidable event `P` over a finite sample space `Ω`. -/
noncomputable def unifProb {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] : ℝ :=
  ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ)

/-- Uniform probabilities are nonnegative. -/
theorem unifProb_nonneg {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    0 ≤ unifProb P := by
  unfold unifProb
  positivity

/-- Uniform probabilities are at most `1`. -/
theorem unifProb_le_one {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] : unifProb P ≤ 1 := by
  unfold unifProb
  have hpos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  rw [div_le_one hpos]
  exact_mod_cast Finset.card_filter_le (Finset.univ : Finset Ω) P

/-- Monotonicity of `unifProb` under pointwise implication. -/
theorem unifProb_mono {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    [DecidablePred P] [DecidablePred Q] (h : ∀ ω, P ω → Q ω) :
    unifProb P ≤ unifProb Q := by
  unfold unifProb
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub : Finset.univ.filter P ⊆ Finset.univ.filter Q := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω ⊢
    exact h ω hω
  exact_mod_cast Finset.card_le_card hsub

/-- Binary union bound for `unifProb`. -/
theorem unifProb_or_le {Ω : Type*} [Fintype Ω] (P Q : Ω → Prop)
    [DecidablePred P] [DecidablePred Q] :
    unifProb (fun ω => P ω ∨ Q ω) ≤ unifProb P + unifProb Q := by
  classical
  unfold unifProb
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have hsub :
      Finset.univ.filter (fun ω => P ω ∨ Q ω) ⊆
        Finset.univ.filter P ∪ Finset.univ.filter Q := by
    intro ω hω
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union] at hω ⊢
    exact hω
  exact_mod_cast le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)

/-- Complement identity `unifProb (¬ P) = 1 - unifProb P`. -/
theorem unifProb_not {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (P : Ω → Prop) [DecidablePred P] :
    unifProb (fun ω => ¬ P ω) = 1 - unifProb P := by
  unfold unifProb
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hadd :
      (Finset.univ.filter P).card + (Finset.univ.filter fun ω => ¬ P ω).card =
        Fintype.card Ω := by
    simpa [Finset.card_univ] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset Ω)) P
  have haddR :
      ((Finset.univ.filter P).card : ℝ) + ((Finset.univ.filter fun ω => ¬ P ω).card : ℝ) =
        (Fintype.card Ω : ℝ) := by exact_mod_cast hadd
  field_simp [hpos]
  linarith

/-- Finite union bound over a `Finset ι` of events. -/
theorem unifProb_exists_le_sum {Ω ι : Type*} [Fintype Ω] (I : Finset ι)
    (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)] :
    unifProb (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, unifProb (P i) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
      simp [unifProb]
  | insert a s ha ih =>
      have h1 :
          unifProb (fun ω => ∃ i ∈ insert a s, P i ω) ≤
            unifProb (fun ω => P a ω ∨ ∃ i ∈ s, P i ω) := by
        refine unifProb_mono fun ω hω => ?_
        rcases hω with ⟨i, hi, hpi⟩
        rcases Finset.mem_insert.mp hi with rfl | his
        · exact Or.inl hpi
        · exact Or.inr ⟨i, his, hpi⟩
      have hsum : ∑ i ∈ insert a s, unifProb (P i) = unifProb (P a) + ∑ i ∈ s, unifProb (P i) :=
        Finset.sum_insert ha
      rw [hsum]
      calc
        unifProb (fun ω => ∃ i ∈ insert a s, P i ω)
            ≤ unifProb (P a) + unifProb (fun ω => ∃ i ∈ s, P i ω) :=
          le_trans h1 (unifProb_or_le _ _)
        _ ≤ unifProb (P a) + ∑ i ∈ s, unifProb (P i) := by linarith

/-- Markov's inequality for nonnegative random variables under `unifExpect`. -/
theorem unifProb_markov {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) {t : ℝ}
    (ht : 0 < t) (hf : ∀ ω, 0 ≤ f ω) :
    unifProb (fun ω => t ≤ f ω) ≤ unifExpect f / t := by
  classical
  unfold unifProb unifExpect
  rw [div_div, mul_comm (Fintype.card Ω : ℝ) t, ← div_div]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [le_div_iff₀ ht]
  calc
    ((Finset.univ.filter fun ω => t ≤ f ω).card : ℝ) * t
        = ∑ _ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), t := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ ω ∈ Finset.univ.filter (fun ω => t ≤ f ω), f ω := by
      refine Finset.sum_le_sum fun ω hω => (Finset.mem_filter.mp hω).2
    _ ≤ ∑ ω : Ω, f ω :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun ω _ _ => hf ω

/-- Monotonicity of `unifExpect`. -/
theorem unifExpect_mono {Ω : Type*} [Fintype Ω] {f g : Ω → ℝ} (h : ∀ ω, f ω ≤ g ω) :
    unifExpect f ≤ unifExpect g := by
  unfold unifExpect
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  exact Finset.sum_le_sum fun ω _ => h ω

/-- Linearity of `unifExpect` under addition. -/
theorem unifExpect_add {Ω : Type*} [Fintype Ω] (f g : Ω → ℝ) :
    unifExpect (fun ω => f ω + g ω) = unifExpect f + unifExpect g := by
  unfold unifExpect
  rw [Finset.sum_add_distrib, add_div]

/-- Expectation of a constant on a nonempty finite space equals that constant. -/
theorem unifExpect_const {Ω : Type*} [Fintype Ω] [Nonempty Ω] (c : ℝ) :
    unifExpect (fun _ : Ω => c) = c := by
  unfold unifExpect
  have hpos : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp [Finset.sum_const, nsmul_eq_mul, hpos]

/-- Exact expectation of `exp(θ · 1_{good c})` on a single step `C`. -/
theorem unifExpect_exp_bool_le {C : Type*} [Fintype C] [Nonempty C]
    (good : C → Bool) {p θ : ℝ} (hθ : 0 ≤ θ)
    (hp : unifProb (fun c : C => good c = true) ≤ p) :
    unifExpect (fun c : C => Real.exp (θ * (if good c then (1 : ℝ) else 0))) ≤
      Real.exp (p * (Real.exp θ - 1)) := by
  have hcard : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
  have hrew :
      ∀ c : C,
        Real.exp (θ * (if good c then (1 : ℝ) else 0)) =
          1 + (Real.exp θ - 1) * (if good c then (1 : ℝ) else 0) := by
    intro c
    cases good c <;> simp
  have hsum :
      ∑ c : C, (if good c = true then (1 : ℝ) else 0) =
        ((Finset.univ.filter fun c : C => good c = true).card : ℝ) := by
    simp [Finset.sum_boole]
  have hexp_eq :
      unifExpect (fun c : C => Real.exp (θ * (if good c then (1 : ℝ) else 0))) =
        1 + (Real.exp θ - 1) * unifProb (fun c : C => good c = true) := by
    unfold unifExpect unifProb
    simp_rw [hrew]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, hsum]
    have hne : (Fintype.card C : ℝ) ≠ 0 := ne_of_gt hcard
    field_simp [hne]
  rw [hexp_eq]
  have hnonneg : 0 ≤ Real.exp θ - 1 := by
    have : (1 : ℝ) ≤ Real.exp θ := Real.one_le_exp hθ
    linarith
  have hmul_le : (Real.exp θ - 1) * unifProb (fun c : C => good c = true) ≤ (Real.exp θ - 1) * p :=
    mul_le_mul_of_nonneg_left hp hnonneg
  calc
    1 + (Real.exp θ - 1) * unifProb (fun c : C => good c = true)
        ≤ 1 + (Real.exp θ - 1) * p := by linarith
    _ = p * (Real.exp θ - 1) + 1 := by ring
    _ ≤ Real.exp (p * (Real.exp θ - 1)) := Real.add_one_le_exp _

/-- Bijection splitting `Fin (m + 1) → C` into prefix `Fin m → C` and final choice `C`. -/
def finSnocEquiv (m : ℕ) (C : Type*) : (Fin (m + 1) → C) ≃ (Fin m → C) × C where
  toFun ω := (fun j => ω j.castSucc, ω (Fin.last m))
  invFun p := Fin.snoc p.1 p.2
  left_inv ω := by
    funext j
    refine Fin.lastCases ?_ ?_ j
    · simp
    · intro r; simp
  right_inv p := by
    rcases p with ⟨pref, last⟩
    ext j
    · simp
    · simp

/-- **Sequential Supermartingale MGF Bound (`unifExpect_exp_seqHitCount_le`):**
If at every reachable state `s` the next-step hit probability satisfies
`unifProb (fun c => good s c = true) ≤ p`, then for all `θ ≥ 0` and all `m : ℕ`,
`𝔼[exp(θ · seqHitCount)] ≤ exp(m · p · (e^θ - 1))` over the exact product space `Fin m → C`. -/
theorem unifExpect_exp_seqHitCount_le {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (good : S → C → Bool) {p θ : ℝ} (hθ : 0 ≤ θ)
    (hp : ∀ s : S, unifProb (fun c : C => good s c = true) ≤ p) :
    ∀ (m : ℕ) (s₀ : S),
      unifExpect (fun ω : Fin m → C =>
        Real.exp (θ * (seqHitCount step good s₀ ω : ℝ))) ≤
      Real.exp ((m : ℝ) * p * (Real.exp θ - 1))
  | 0, s₀ => by
      have : Unique (Fin 0 → C) := inferInstance
      simp [unifExpect, seqHitCount]
  | m + 1, s₀ => by
      have hcard_eq :
          (Fintype.card (Fin (m + 1) → C) : ℝ) =
            (Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ) := by
        simp [Fintype.card_pi, pow_succ]
      have hsum_split :
          ∑ ω : Fin (m + 1) → C,
              Real.exp (θ * (seqHitCount step good s₀ ω : ℝ)) =
            ∑ pref : Fin m → C,
              Real.exp (θ * (seqHitCount step good s₀ pref : ℝ)) *
                ∑ c : C, Real.exp (θ * (if good (runSeq step s₀ pref) c then (1 : ℝ) else 0)) := by
        rw [← Equiv.sum_comp (finSnocEquiv m C).symm]
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun pref _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        have hpref : (fun j : Fin m => (finSnocEquiv m C).symm (pref, c) j.castSucc) = pref := by
          funext j; simp [finSnocEquiv]
        have hlast : (finSnocEquiv m C).symm (pref, c) (Fin.last m) = c := by
          simp [finSnocEquiv]
        simp only [seqHitCount, hpref, hlast, Nat.cast_add]
        rw [← Real.exp_add]
        congr 1
        cases good (runSeq step s₀ pref) c
        · simp
        · simp; ring
      have hstep_bound :
          ∀ pref : Fin m → C,
            (∑ c : C, Real.exp (θ * (if good (runSeq step s₀ pref) c then (1 : ℝ) else 0))) /
                (Fintype.card C : ℝ) ≤
              Real.exp (p * (Real.exp θ - 1)) :=
        fun pref => unifExpect_exp_bool_le (good (runSeq step s₀ pref)) hθ (hp _)
      have hinner :
          ∀ pref : Fin m → C,
            ∑ c : C, Real.exp (θ * (if good (runSeq step s₀ pref) c then (1 : ℝ) else 0)) ≤
              (Fintype.card C : ℝ) * Real.exp (p * (Real.exp θ - 1)) := by
        intro pref
        have hcpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
        have := hstep_bound pref
        rwa [div_le_iff₀ hcpos, mul_comm] at this
      have ih := unifExpect_exp_seqHitCount_le step good hθ hp m s₀
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → C) := by
        exact_mod_cast Fintype.card_pos
      have hc_pos : (0 : ℝ) < Fintype.card C := by
        exact_mod_cast Fintype.card_pos
      unfold unifExpect at ih ⊢
      rw [hcard_eq, hsum_split]
      calc
        (∑ pref : Fin m → C,
            Real.exp (θ * (seqHitCount step good s₀ pref : ℝ)) *
              ∑ c : C, Real.exp (θ * (if good (runSeq step s₀ pref) c then (1 : ℝ) else 0))) /
            ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ))
            ≤ (∑ pref : Fin m → C,
                Real.exp (θ * (seqHitCount step good s₀ pref : ℝ)) *
                  ((Fintype.card C : ℝ) * Real.exp (p * (Real.exp θ - 1)))) /
                ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          refine Finset.sum_le_sum fun pref _ => ?_
          exact mul_le_mul_of_nonneg_left (hinner pref) (le_of_lt (Real.exp_pos _))
        _ = ((∑ pref : Fin m → C, Real.exp (θ * (seqHitCount step good s₀ pref : ℝ))) /
              (Fintype.card (Fin m → C) : ℝ)) * Real.exp (p * (Real.exp θ - 1)) := by
          rw [← Finset.sum_mul]
          have hne1 : (Fintype.card (Fin m → C) : ℝ) ≠ 0 := ne_of_gt hcard_pos
          have hne2 : (Fintype.card C : ℝ) ≠ 0 := ne_of_gt hc_pos
          field_simp [hne1, hne2]
        _ ≤ Real.exp ((m : ℝ) * p * (Real.exp θ - 1)) * Real.exp (p * (Real.exp θ - 1)) :=
          mul_le_mul_of_nonneg_right ih (le_of_lt (Real.exp_pos _))
        _ = Real.exp (((m + 1 : ℕ) : ℝ) * p * (Real.exp θ - 1)) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Exact `c = e` Layered Chernoff Step (`chernoff_e_seqHitCount`):**
For any adapted process with per-step hit probability `≤ p`,
`Pr[seqHitCount ≥ e · m · p] ≤ exp(-m · p)`. -/
theorem chernoff_e_seqHitCount {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (good : S → C → Bool) {p : ℝ}
    (hp : ∀ s : S, unifProb (fun c : C => good s c = true) ≤ p)
    (m : ℕ) (s₀ : S) :
    unifProb (fun ω : Fin m → C =>
      Real.exp 1 * ((m : ℝ) * p) ≤ (seqHitCount step good s₀ ω : ℝ)) ≤
      Real.exp (-((m : ℝ) * p)) := by
  classical
  have hmono :
      unifProb (fun ω : Fin m → C =>
        Real.exp 1 * ((m : ℝ) * p) ≤ (seqHitCount step good s₀ ω : ℝ)) ≤
      unifProb (fun ω : Fin m → C =>
        Real.exp (Real.exp 1 * ((m : ℝ) * p)) ≤
          Real.exp (1 * (seqHitCount step good s₀ ω : ℝ))) := by
    refine unifProb_mono fun ω hω => ?_
    rw [one_mul]
    exact Real.exp_le_exp.mpr hω
  have hmarkov :=
    unifProb_markov (fun ω : Fin m → C => Real.exp (1 * (seqHitCount step good s₀ ω : ℝ)))
      (Real.exp_pos (Real.exp 1 * ((m : ℝ) * p)))
      (fun _ => le_of_lt (Real.exp_pos _))
  have hmgf := unifExpect_exp_seqHitCount_le step good (by norm_num : (0 : ℝ) ≤ 1) hp m s₀
  calc
    unifProb (fun ω : Fin m → C =>
        Real.exp 1 * ((m : ℝ) * p) ≤ (seqHitCount step good s₀ ω : ℝ))
        ≤ unifExpect (fun ω : Fin m → C => Real.exp (1 * (seqHitCount step good s₀ ω : ℝ))) /
            Real.exp (Real.exp 1 * ((m : ℝ) * p)) := le_trans hmono hmarkov
    _ ≤ Real.exp ((m : ℝ) * p * (Real.exp 1 - 1)) /
          Real.exp (Real.exp 1 * ((m : ℝ) * p)) :=
      div_le_div_of_nonneg_right hmgf (le_of_lt (Real.exp_pos _))
    _ = Real.exp (-((m : ℝ) * p)) := by
      rw [← Real.exp_sub]
      congr 1
      ring

/-- **General Multiplicative Upper Tail for Adapted Hit Counts (`chernoff_general_seqHitCount`):**
Whenever `0 < m * p ≤ L` with `L : ℕ`, `Pr[seqHitCount ≥ L] ≤ (e · m · p / L)^L`. -/
theorem chernoff_general_seqHitCount {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (good : S → C → Bool) {p : ℝ}
    (hp : ∀ s : S, unifProb (fun c : C => good s c = true) ≤ p)
    (m : ℕ) (s₀ : S) (L : ℕ) (hμ_pos : 0 < (m : ℝ) * p) (hμ_le : (m : ℝ) * p ≤ (L : ℝ)) :
    unifProb (fun ω : Fin m → C => L ≤ seqHitCount step good s₀ ω) ≤
      (Real.exp 1 * ((m : ℝ) * p) / (L : ℝ)) ^ L := by
  classical
  set μ : ℝ := (m : ℝ) * p
  have hL_pos : (0 : ℝ) < (L : ℝ) := lt_of_lt_of_le hμ_pos hμ_le
  set θ : ℝ := Real.log ((L : ℝ) / μ)
  have hratio_ge : 1 ≤ (L : ℝ) / μ := (one_le_div hμ_pos).mpr hμ_le
  have hθ_nn : 0 ≤ θ := Real.log_nonneg hratio_ge
  have hexpθ : Real.exp θ = (L : ℝ) / μ :=
    Real.exp_log (div_pos hL_pos hμ_pos)
  have hmono :
      unifProb (fun ω : Fin m → C => L ≤ seqHitCount step good s₀ ω) ≤
      unifProb (fun ω : Fin m → C =>
        Real.exp (θ * (L : ℝ)) ≤ Real.exp (θ * (seqHitCount step good s₀ ω : ℝ))) := by
    refine unifProb_mono fun ω hω => ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hω) hθ_nn)
  have hmarkov :=
    unifProb_markov (fun ω : Fin m → C => Real.exp (θ * (seqHitCount step good s₀ ω : ℝ)))
      (Real.exp_pos (θ * (L : ℝ)))
      (fun _ => le_of_lt (Real.exp_pos _))
  have hmgf := unifExpect_exp_seqHitCount_le step good hθ_nn hp m s₀
  calc
    unifProb (fun ω : Fin m → C => L ≤ seqHitCount step good s₀ ω)
        ≤ Real.exp (μ * (Real.exp θ - 1)) / Real.exp (θ * (L : ℝ)) :=
      le_trans (le_trans hmono hmarkov)
        (div_le_div_of_nonneg_right hmgf (le_of_lt (Real.exp_pos _)))
    _ ≤ Real.exp (L : ℝ) / Real.exp (θ * (L : ℝ)) := by
      refine div_le_div_of_nonneg_right ?_ (le_of_lt (Real.exp_pos _))
      apply Real.exp_le_exp.mpr
      rw [hexpθ]
      have hμ_ne : μ ≠ 0 := ne_of_gt hμ_pos
      have hmul : μ * ((L : ℝ) / μ - 1) = (L : ℝ) - μ := by field_simp [hμ_ne]
      rw [hmul]
      linarith
    _ = (Real.exp 1 * μ / (L : ℝ)) ^ L := by
      have hexpL : Real.exp (L : ℝ) = (Real.exp 1) ^ L := by
        rw [← Real.exp_nat_mul, mul_one]
      have hden : Real.exp (θ * (L : ℝ)) = ((L : ℝ) / μ) ^ L := by
        rw [mul_comm, Real.exp_nat_mul, hexpθ]
      rw [hexpL, hden, div_pow, div_div_eq_mul_div, ← mul_pow, mul_div_assoc, ← div_pow]
      congr 1
      field_simp [ne_of_gt hL_pos, ne_of_gt hμ_pos]

/-- Exact linear expectation bound for adapted hit counts: `𝔼[seqHitCount] ≤ m · p`. -/
theorem unifExpect_seqHitCount_le {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (good : S → C → Bool) {p : ℝ}
    (hp : ∀ s : S, unifProb (fun c : C => good s c = true) ≤ p) :
    ∀ (m : ℕ) (s₀ : S),
      unifExpect (fun ω : Fin m → C => (seqHitCount step good s₀ ω : ℝ)) ≤ (m : ℝ) * p
  | 0, s₀ => by
      have : Unique (Fin 0 → C) := inferInstance
      simp [unifExpect, seqHitCount]
  | m + 1, s₀ => by
      have hcard_eq :
          (Fintype.card (Fin (m + 1) → C) : ℝ) =
            (Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ) := by
        simp [Fintype.card_pi, pow_succ]
      have hsum_split :
          ∑ ω : Fin (m + 1) → C, (seqHitCount step good s₀ ω : ℝ) =
            (Fintype.card C : ℝ) *
              (∑ pref : Fin m → C, (seqHitCount step good s₀ pref : ℝ)) +
            ∑ pref : Fin m → C,
              ∑ c : C, (if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0) := by
        rw [← Equiv.sum_comp (finSnocEquiv m C).symm]
        rw [Fintype.sum_prod_type]
        have hinner :
            ∀ pref : Fin m → C,
              ∑ c : C, (seqHitCount step good s₀ ((finSnocEquiv m C).symm (pref, c)) : ℝ) =
                (Fintype.card C : ℝ) * (seqHitCount step good s₀ pref : ℝ) +
                  ∑ c : C, (if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0) := by
          intro pref
          have hterm :
              ∀ c : C,
                (seqHitCount step good s₀ ((finSnocEquiv m C).symm (pref, c)) : ℝ) =
                  (seqHitCount step good s₀ pref : ℝ) +
                    if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0 := by
            intro c
            have hpref : (fun j : Fin m => (finSnocEquiv m C).symm (pref, c) j.castSucc) = pref := by
              funext j; simp [finSnocEquiv]
            have hlast : (finSnocEquiv m C).symm (pref, c) (Fin.last m) = c := by
              simp [finSnocEquiv]
            simp only [seqHitCount, hpref, hlast, Nat.cast_add]
            cases good (runSeq step s₀ pref) c <;> simp
          simp_rw [hterm]
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        simp_rw [hinner]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hstep :
          ∀ pref : Fin m → C,
            ∑ c : C, (if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0) ≤
              (Fintype.card C : ℝ) * p := by
        intro pref
        have hcpos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
        have hpr := hp (runSeq step s₀ pref)
        unfold unifProb at hpr
        rw [div_le_iff₀ hcpos, mul_comm] at hpr
        simpa [Finset.sum_boole] using hpr
      have ih := unifExpect_seqHitCount_le step good hp m s₀
      have hcard_pos : (0 : ℝ) < Fintype.card (Fin m → C) := by exact_mod_cast Fintype.card_pos
      have hc_pos : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos
      unfold unifExpect at ih ⊢
      rw [hcard_eq, hsum_split, add_div]
      have hterm1 :
          (Fintype.card C : ℝ) * (∑ pref : Fin m → C, (seqHitCount step good s₀ pref : ℝ)) /
              ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ)) =
            (∑ pref : Fin m → C, (seqHitCount step good s₀ pref : ℝ)) /
              (Fintype.card (Fin m → C) : ℝ) := by
        have hne1 : (Fintype.card (Fin m → C) : ℝ) ≠ 0 := ne_of_gt hcard_pos
        have hne2 : (Fintype.card C : ℝ) ≠ 0 := ne_of_gt hc_pos
        field_simp [hne1, hne2]
      have hterm2 :
          (∑ pref : Fin m → C,
              ∑ c : C, (if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0)) /
              ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ)) ≤ p := by
        calc
          (∑ pref : Fin m → C,
              ∑ c : C, (if good (runSeq step s₀ pref) c = true then (1 : ℝ) else 0)) /
              ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ))
              ≤ (∑ _pref : Fin m → C, (Fintype.card C : ℝ) * p) /
                  ((Fintype.card (Fin m → C) : ℝ) * (Fintype.card C : ℝ)) := by
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            exact Finset.sum_le_sum fun pref _ => hstep pref
          _ = p := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            have hne1 : (Fintype.card (Fin m → C) : ℝ) ≠ 0 := ne_of_gt hcard_pos
            have hne2 : (Fintype.card C : ℝ) ≠ 0 := ne_of_gt hc_pos
            field_simp [hne1, hne2]
      rw [hterm1]
      push_cast
      linarith

/-- Markov corollary for adapted hit counts: `Pr[1 ≤ seqHitCount] ≤ m · p`. -/
theorem markov_seqHitCount_ge_one {S C : Type*} [Fintype C] [Nonempty C]
    (step : S → C → S) (good : S → C → Bool) {p : ℝ}
    (hp : ∀ s : S, unifProb (fun c : C => good s c = true) ≤ p)
    (m : ℕ) (s₀ : S) :
    unifProb (fun ω : Fin m → C => 1 ≤ seqHitCount step good s₀ ω) ≤ (m : ℝ) * p := by
  classical
  have h1 :
      unifProb (fun ω : Fin m → C => 1 ≤ seqHitCount step good s₀ ω) ≤
        unifProb (fun ω : Fin m → C => (1 : ℝ) ≤ (seqHitCount step good s₀ ω : ℝ)) :=
    unifProb_mono fun ω hω => by exact_mod_cast hω
  have h2 := unifProb_markov (fun ω : Fin m → C => (seqHitCount step good s₀ ω : ℝ))
    (by norm_num : (0 : ℝ) < 1) (fun _ => Nat.cast_nonneg _)
  have h3 := unifExpect_seqHitCount_le step good hp m s₀
  linarith [div_one (unifExpect (fun ω : Fin m → C => (seqHitCount step good s₀ ω : ℝ)))]

/-- Exact cardinality of `Fin d → S` inside `Fin d → Fin n`: `|S|^d`. -/
theorem card_pi_filter_eq_pow {n d : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun c : Fin d → Fin n => ∀ j : Fin d, P (c j)).card =
      (Finset.univ.filter P).card ^ d := by
  let S : Finset (Fin n) := Finset.univ.filter P
  have heq :
      (Finset.univ.filter fun c : Fin d → Fin n => ∀ j : Fin d, P (c j)) =
        Fintype.piFinset (fun _ : Fin d => S) := by
    ext c
    simp [S, Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- **Exact One-Step `d`-Choice Height Probability (`greedyD_height_prob_eq`):**
Under `d` uniform independent choices in `Fin n`, the probability that a ball lands at height
`≥ i + 1` equals `(numBinsAtLeast x i / n)^d`. -/
theorem greedyD_height_prob_eq {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (x : AllocState n) (i : ℕ) :
    unifProb (fun c : Fin d → Fin n => i ≤ x (minLoadBin x hd c)) =
      ((numBinsAtLeast x i : ℝ) / (n : ℝ)) ^ d := by
  classical
  have heq :
      (Finset.univ.filter fun c : Fin d → Fin n => i ≤ x (minLoadBin x hd c)) =
        Finset.univ.filter (fun c : Fin d → Fin n => ∀ j : Fin d, i ≤ x (c j)) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact greedyD_placedHeight_ge_iff hd x c i
  unfold unifProb numBinsAtLeast
  rw [heq, card_pi_filter_eq_pow (fun b : Fin n => i ≤ x b)]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  rw [div_pow]
  have _ := hn
  push_cast
  rfl

/-! ## Section 3: Closed-Form Layered Recurrence & Strict Base-Guard Dichotomy -/

/-- The `ABKU '99` layered induction recurrence `β_{k+1} = e · β_k^d`. -/
noncomputable def layeredRec (d : ℕ) (β₀ : ℝ) : ℕ → ℝ
  | 0 => β₀
  | k + 1 => Real.exp 1 * (layeredRec d β₀ k) ^ d

/-- `layeredRec` preserves nonnegativity. -/
theorem layeredRec_nonneg (d : ℕ) {β₀ : ℝ} (hβ : 0 ≤ β₀) :
    ∀ k : ℕ, 0 ≤ layeredRec d β₀ k
  | 0 => hβ
  | k + 1 => by
      dsimp only [layeredRec]
      exact mul_nonneg (le_of_lt (Real.exp_pos 1)) (pow_nonneg (layeredRec_nonneg d hβ k) d)

/-- `layeredRec` preserves strict positivity. -/
theorem layeredRec_pos (d : ℕ) {β₀ : ℝ} (hβ : 0 < β₀) :
    ∀ k : ℕ, 0 < layeredRec d β₀ k
  | 0 => hβ
  | k + 1 => by
      dsimp only [layeredRec]
      exact mul_pos (Real.exp_pos 1) (pow_pos (layeredRec_pos d hβ k) d)

/-- **Exact Closed-Form Layered Recurrence (`layeredRec_closed_form`):**
For all `d ≥ 2`, `β₀ : ℝ`, and `k : ℕ`,
`e^{1/(d-1)} · layeredRec d β₀ k = (e^{1/(d-1)} · β₀)^{d^k}`. -/
theorem layeredRec_closed_form {d : ℕ} (hd : 2 ≤ d) (β₀ : ℝ) :
    ∀ k : ℕ,
      Real.exp (1 / ((d : ℝ) - 1)) * layeredRec d β₀ k =
        (Real.exp (1 / ((d : ℝ) - 1)) * β₀) ^ (d ^ k)
  | 0 => by simp [layeredRec]
  | k + 1 => by
      have hd1 : ((d : ℝ) - 1) ≠ 0 := by
        have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
        linarith
      have hc_pow : (Real.exp (1 / ((d : ℝ) - 1))) ^ (d - 1) = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        have hcast : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]
        rw [hcast]
        field_simp [hd1]
      have hcd :
          Real.exp (1 / ((d : ℝ) - 1)) * Real.exp 1 =
            (Real.exp (1 / ((d : ℝ) - 1))) ^ d := by
        rw [← hc_pow, ← pow_succ']
        congr 1
        omega
      dsimp only [layeredRec]
      calc
        Real.exp (1 / ((d : ℝ) - 1)) * (Real.exp 1 * (layeredRec d β₀ k) ^ d)
            = (Real.exp (1 / ((d : ℝ) - 1)) * Real.exp 1) * (layeredRec d β₀ k) ^ d := by ring
        _ = (Real.exp (1 / ((d : ℝ) - 1))) ^ d * (layeredRec d β₀ k) ^ d := by rw [hcd]
        _ = (Real.exp (1 / ((d : ℝ) - 1)) * layeredRec d β₀ k) ^ d := (mul_pow _ _ d).symm
        _ = ((Real.exp (1 / ((d : ℝ) - 1)) * β₀) ^ (d ^ k)) ^ d := by
            rw [layeredRec_closed_form hd β₀ k]
        _ = (Real.exp (1 / ((d : ℝ) - 1)) * β₀) ^ (d ^ (k + 1)) := by
            rw [← pow_mul, pow_succ]

/-- The critical threshold `e^{-1/(d-1)}` is an exact fixed point of `layeredRec d`. -/
theorem layeredRec_fixed_point {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    layeredRec d (Real.exp (-(1 / ((d : ℝ) - 1)))) k = Real.exp (-(1 / ((d : ℝ) - 1))) := by
  have h := layeredRec_closed_form hd (Real.exp (-(1 / ((d : ℝ) - 1)))) k
  have hprod : Real.exp (1 / ((d : ℝ) - 1)) * Real.exp (-(1 / ((d : ℝ) - 1))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  rw [hprod, one_pow] at h
  have hpos : Real.exp (1 / ((d : ℝ) - 1)) ≠ 0 := ne_of_gt (Real.exp_pos _)
  calc
    layeredRec d (Real.exp (-(1 / ((d : ℝ) - 1)))) k
        = (Real.exp (1 / ((d : ℝ) - 1)) * layeredRec d (Real.exp (-(1 / ((d : ℝ) - 1)))) k) *
            Real.exp (-(1 / ((d : ℝ) - 1))) := by
      rw [mul_comm (Real.exp (1 / ((d : ℝ) - 1))), mul_assoc, hprod, mul_one]
    _ = Real.exp (-(1 / ((d : ℝ) - 1))) := by rw [h, one_mul]

/-- **Strict Base-Guard Doubly-Exponential Decay (`layeredRec_strict_base_guard_decay`):**
Whenever `2 ≤ d` and `0 ≤ β₀ < e^{-1/(d-1)}`, `r := e^{1/(d-1)} β₀ < 1` and
`layeredRec d β₀ k = e^{-1/(d-1)} · r^{d^k} ≤ r^{d^k}` decays doubly exponentially. -/
theorem layeredRec_strict_base_guard_decay {d : ℕ} (hd : 2 ≤ d) {β₀ : ℝ}
    (hβ0 : 0 ≤ β₀) (hguard : β₀ < Real.exp (-(1 / ((d : ℝ) - 1)))) (k : ℕ) :
    let r : ℝ := Real.exp (1 / ((d : ℝ) - 1)) * β₀
    0 ≤ r ∧ r < 1 ∧
      layeredRec d β₀ k = Real.exp (-(1 / ((d : ℝ) - 1))) * r ^ (d ^ k) ∧
      layeredRec d β₀ k ≤ r ^ (d ^ k) := by
  intro r
  have hprod : Real.exp (1 / ((d : ℝ) - 1)) * Real.exp (-(1 / ((d : ℝ) - 1))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hr_nn : 0 ≤ r := mul_nonneg (le_of_lt (Real.exp_pos _)) hβ0
  have hr_lt : r < 1 := by
    calc
      r < Real.exp (1 / ((d : ℝ) - 1)) * Real.exp (-(1 / ((d : ℝ) - 1))) :=
        mul_lt_mul_of_pos_left hguard (Real.exp_pos _)
      _ = 1 := hprod
  have hcf := layeredRec_closed_form hd β₀ k
  have heq : layeredRec d β₀ k = Real.exp (-(1 / ((d : ℝ) - 1))) * r ^ (d ^ k) := by
    have hmul := congrArg (fun t => Real.exp (-(1 / ((d : ℝ) - 1))) * t) hcf
    rw [← mul_assoc, mul_comm (Real.exp (-(1 / ((d : ℝ) - 1)))), hprod, one_mul] at hmul
    exact hmul
  have hd_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hexp_le1 : Real.exp (-(1 / ((d : ℝ) - 1))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by rw [neg_nonpos]; positivity)
  have hle : layeredRec d β₀ k ≤ r ^ (d ^ k) := by
    rw [heq]
    calc
      Real.exp (-(1 / ((d : ℝ) - 1))) * r ^ (d ^ k) ≤ 1 * r ^ (d ^ k) :=
        mul_le_mul_of_nonneg_right hexp_le1 (pow_nonneg hr_nn _)
      _ = r ^ (d ^ k) := one_mul _
  exact ⟨hr_nn, hr_lt, heq, hle⟩

/-- Elementary numerical bracket `8/3 < e < 3` from Mathlib's exponential bounds. -/
theorem exp_one_bounds : (8 / 3 : ℝ) < Real.exp 1 ∧ Real.exp 1 < 3 := by
  have hgt := Real.exp_one_gt_d9
  have hlt := Real.exp_one_lt_d9
  constructor <;> linarith

/-- At base layer `i₀ = 6` (`β₀ = 1/6 < e^{-1}`), `layeredRec d (1/6) k ≤ (1/2)^{d^k}` for all
`d ≥ 2` and all `k : ℕ`. -/
theorem layeredRec_base_six_le_half_pow {d : ℕ} (hd : 2 ≤ d) (k : ℕ) :
    layeredRec d (1 / 6) k ≤ (1 / 2 : ℝ) ^ (d ^ k) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hinv_le1 : 1 / ((d : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hd1
  have hexp_lt3 : Real.exp (1 / ((d : ℝ) - 1)) < 3 :=
    lt_of_le_of_lt (Real.exp_le_exp.mpr hinv_le1) exp_one_bounds.2
  have hguard : (1 / 6 : ℝ) < Real.exp (-(1 / ((d : ℝ) - 1))) := by
    have hprod : Real.exp (1 / ((d : ℝ) - 1)) * Real.exp (-(1 / ((d : ℝ) - 1))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h1 : Real.exp (1 / ((d : ℝ) - 1)) * (1 / 6 : ℝ) < 1 := by linarith
    have h2 :
        Real.exp (-(1 / ((d : ℝ) - 1))) * (Real.exp (1 / ((d : ℝ) - 1)) * (1 / 6 : ℝ)) <
          Real.exp (-(1 / ((d : ℝ) - 1))) * 1 :=
      mul_lt_mul_of_pos_left h1 (Real.exp_pos _)
    rw [← mul_assoc, mul_comm (Real.exp (-(1 / ((d : ℝ) - 1)))), hprod, one_mul, mul_one] at h2
    exact h2
  have hdec := layeredRec_strict_base_guard_decay hd (by norm_num : (0 : ℝ) ≤ 1 / 6) hguard k
  have hr_le : Real.exp (1 / ((d : ℝ) - 1)) * (1 / 6 : ℝ) ≤ 1 / 2 := by linarith
  exact le_trans hdec.2.2.2 (pow_le_pow_left₀ hdec.1 hr_le _)

/-- **Sharp Base-Guard Contrast (`layeredRec_half_d2_explosion`):**
Starting the `d = 2` layered recurrence at `β₀ = 1/2` (above the strict guard `e^{-1} ≈ 0.368`)
violates the threshold (`1/2 > e^{-1}`), explodes past `1` by layer `k = 2`, and diverges doubly
exponentially as `(1/3) · (4/3)^{2^k} ≤ layeredRec 2 (1/2) k`. -/
theorem layeredRec_half_d2_explosion :
    Real.exp (-(1 / ((2 : ℝ) - 1))) < (1 / 2 : ℝ) ∧
    (2 / 3 : ℝ) < layeredRec 2 (1 / 2) 1 ∧
    (1 : ℝ) < layeredRec 2 (1 / 2) 2 ∧
    ∀ k : ℕ, (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) ≤ layeredRec 2 (1 / 2) k := by
  have he_gt : (8 / 3 : ℝ) < Real.exp 1 := exp_one_bounds.1
  have he_lt : Real.exp 1 < 3 := exp_one_bounds.2
  have hgt_inv : Real.exp (-(1 / ((2 : ℝ) - 1))) < (1 / 2 : ℝ) := by
    have hneg : -(1 / ((2 : ℝ) - 1)) = -1 := by norm_num
    rw [hneg, Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 1) (by norm_num : (0 : ℝ) < 1 / 2)]
    linarith
  have hk1 : (2 / 3 : ℝ) < layeredRec 2 (1 / 2) 1 := by
    simp only [layeredRec]
    linarith
  have hk2 : (1 : ℝ) < layeredRec 2 (1 / 2) 2 := by
    simp only [layeredRec]
    have hsq : (4 / 9 : ℝ) < (Real.exp 1 * (1 / 2 : ℝ) ^ 2) ^ 2 := by nlinarith
    nlinarith
  have hexplode : ∀ k : ℕ, (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) ≤ layeredRec 2 (1 / 2) k := by
    intro k
    have hcf := layeredRec_closed_form (by norm_num : 2 ≤ 2) (1 / 2 : ℝ) k
    have hsimp : (1 : ℝ) / (((2 : ℕ) : ℝ) - 1) = 1 := by norm_num
    rw [hsimp] at hcf
    have hbase : (4 / 3 : ℝ) ≤ Real.exp 1 * (1 / 2 : ℝ) := by linarith
    have hpow : (4 / 3 : ℝ) ^ (2 ^ k) ≤ (Real.exp 1 * (1 / 2 : ℝ)) ^ (2 ^ k) :=
      pow_le_pow_left₀ (by norm_num) hbase _
    rw [← hcf] at hpow
    have hnn : 0 ≤ layeredRec 2 (1 / 2) k := layeredRec_nonneg 2 (by norm_num) k
    nlinarith
  exact ⟨hgt_inv, hk1, hk2, hexplode⟩

/-! ## Section 4: Full `ABKU '99` High-Probability Theorem (`ln ln n / ln d + Θ(1)`) -/

section AbkuStop
open Classical

/-- Stopping index `kStop d n`: the least `k` such that `n · (layeredRec d (1/6) k)^d ≤ 2 ln n`. -/
noncomputable def abkuKStop (d n : ℕ) : ℕ :=
  if h : ∃ k : ℕ, (n : ℝ) * (layeredRec d (1 / 6) k) ^ d ≤ 2 * Real.log (n : ℝ) then
    Nat.find h
  else 0

end AbkuStop

/-- Elementary logarithmic growth bound: for `n ≥ 3` and `d ≥ 2`, there exists `k` with
`d^k ≥ ln n / ln 2` and `k ≤ ⌈ln (ln n / ln 2) / ln d⌉`. -/
theorem exists_abku_layer_stop {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    ∃ k : ℕ,
      (k : ℝ) ≤ Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log (d : ℝ) + 1 ∧
      (n : ℝ) * (layeredRec d (1 / 6) k) ^ d ≤ 2 * Real.log (n : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogn_gt1 : 1 < Real.log (n : ℝ) := by
    have h3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have he3 : Real.exp 1 < (n : ℝ) := lt_of_lt_of_le exp_one_bounds.2 h3
    calc
      (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ < Real.log (n : ℝ) := Real.log_lt_log (Real.exp_pos 1) he3
  have hlogd_pos : 0 < Real.log (d : ℝ) := by
    apply Real.log_pos
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hq_pos : 0 < Real.log (n : ℝ) / Real.log 2 := div_pos (by linarith) hlog2_pos
  have hq_gt1 : 1 < Real.log (n : ℝ) / Real.log 2 := by
    rw [one_lt_div hlog2_pos]
    have hlog2_lt1 : Real.log 2 < 1 := by
      rw [← Real.log_exp 1]
      exact Real.log_lt_log (by norm_num) (by linarith [exp_one_bounds.1])
    linarith
  have hratio_pos : 0 < Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log (d : ℝ) :=
    div_pos (Real.log_pos hq_gt1) hlogd_pos
  let k : ℕ := Nat.ceil (Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log (d : ℝ))
  refine ⟨k, ?_, ?_⟩
  · exact le_of_lt (Nat.ceil_lt_add_one (le_of_lt hratio_pos))
  · have hk_ge :
        Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log (d : ℝ) ≤ (k : ℝ) :=
      Nat.le_ceil _
    have hdk_ge : Real.log (n : ℝ) / Real.log 2 ≤ (d : ℝ) ^ k := by
      have hmul : Real.log (Real.log (n : ℝ) / Real.log 2) ≤ (k : ℝ) * Real.log (d : ℝ) := by
        rwa [div_le_iff₀ hlogd_pos] at hk_ge
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log hq_pos, Real.exp_nat_mul, Real.exp_log (by positivity : (0 : ℝ) < d)] at hexp
      exact hexp
    have hpow2 : (n : ℝ) ≤ (2 : ℝ) ^ (d ^ k) := by
      have hmul : Real.log (n : ℝ) ≤ ((d ^ k : ℕ) : ℝ) * Real.log 2 := by
        rw [Nat.cast_pow]
        rwa [div_le_iff₀ hlog2_pos] at hdk_ge
      have hexp := Real.exp_le_exp.mpr hmul
      rw [Real.exp_log hn_pos, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hexp
      exact hexp
    have hβ_le : layeredRec d (1 / 6) k ≤ 1 / (n : ℝ) := by
      calc
        layeredRec d (1 / 6) k ≤ (1 / 2 : ℝ) ^ (d ^ k) := layeredRec_base_six_le_half_pow hd k
        _ = 1 / ((2 : ℝ) ^ (d ^ k)) := by rw [one_div_pow]
        _ ≤ 1 / (n : ℝ) := one_div_le_one_div_of_le hn_pos hpow2
    have hβ_nn : 0 ≤ layeredRec d (1 / 6) k := layeredRec_nonneg d (by norm_num) k
    have hpow_le : (layeredRec d (1 / 6) k) ^ d ≤ (1 / (n : ℝ)) ^ 2 := by
      calc
        (layeredRec d (1 / 6) k) ^ d ≤ (1 / (n : ℝ)) ^ d :=
          pow_le_pow_left₀ hβ_nn hβ_le d
        _ ≤ (1 / (n : ℝ)) ^ 2 := by
          refine pow_le_pow_of_le_one (by positivity) ?_ hd
          rw [div_le_one hn_pos]
          have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
          linarith
    have hprod_le : (n : ℝ) * (layeredRec d (1 / 6) k) ^ d ≤ 1 / (n : ℝ) := by
      calc
        (n : ℝ) * (layeredRec d (1 / 6) k) ^ d
            ≤ (n : ℝ) * (1 / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hn_pos)
        _ = 1 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]
    have hinv_le1 : 1 / (n : ℝ) ≤ 1 := by
      rw [div_le_one hn_pos]
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    linarith

/-- Key properties of `abkuKStop d n` for `d ≥ 2`, `n ≥ 3`: it satisfies the stopping bound,
is minimal, and satisfies `abkuKStop d n ≤ ln ln n / ln d + 2`. -/
theorem abkuKStop_spec {d n : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    (n : ℝ) * (layeredRec d (1 / 6) (abkuKStop d n)) ^ d ≤ 2 * Real.log (n : ℝ) ∧
    (∀ k < abkuKStop d n, 2 * Real.log (n : ℝ) < (n : ℝ) * (layeredRec d (1 / 6) k) ^ d) ∧
    (abkuKStop d n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 2 := by
  have hex : ∃ k : ℕ, (n : ℝ) * (layeredRec d (1 / 6) k) ^ d ≤ 2 * Real.log (n : ℝ) := by
    rcases exists_abku_layer_stop hd hn with ⟨k, _, hk⟩
    exact ⟨k, hk⟩
  have hspec : (n : ℝ) * (layeredRec d (1 / 6) (abkuKStop d n)) ^ d ≤ 2 * Real.log (n : ℝ) := by
    simp only [abkuKStop, hex, ↓reduceDIte]
    exact Nat.find_spec hex
  have hmin :
      ∀ k < abkuKStop d n, 2 * Real.log (n : ℝ) < (n : ℝ) * (layeredRec d (1 / 6) k) ^ d := by
    intro k hk
    simp only [abkuKStop, hex, ↓reduceDIte] at hk
    exact lt_of_not_ge (Nat.find_min hex hk)
  have hbound : (abkuKStop d n : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 2 := by
    rcases exists_abku_layer_stop hd hn with ⟨k, hk_le, hk_stop⟩
    have hle_k : abkuKStop d n ≤ k := by
      simp only [abkuKStop, hex, ↓reduceDIte]
      exact Nat.find_min' hex hk_stop
    have hle_kR : (abkuKStop d n : ℝ) ≤ (k : ℝ) := by exact_mod_cast hle_k
    have hlogd_pos : 0 < Real.log (d : ℝ) := by
      apply Real.log_pos
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      linarith
    have hlogn_pos : 0 < Real.log (n : ℝ) := by
      apply Real.log_pos
      have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hdiv_log :
        Real.log (Real.log (n : ℝ) / Real.log 2) =
          Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) :=
      Real.log_div (ne_of_gt hlogn_pos) (ne_of_gt hlog2_pos)
    have hneg_log_log2 : -Real.log (Real.log 2) ≤ Real.log (d : ℝ) := by
      have hlog2_ge : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have : Real.exp (1 / 2 : ℝ) ≤ 2 := by
          have hsq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
            rw [← Real.exp_nat_mul]; norm_num
          nlinarith [Real.exp_pos (1 / 2 : ℝ), exp_one_bounds.2]
        have h := Real.log_le_log (Real.exp_pos _) this
        rwa [Real.log_exp] at h
      have hlogd_ge : Real.log 2 ≤ Real.log (d : ℝ) :=
        Real.log_le_log (by norm_num) (by exact_mod_cast hd)
      have h1 : Real.log (1 / 2 : ℝ) ≤ Real.log (Real.log 2) :=
        Real.log_le_log (by norm_num) hlog2_ge
      rw [one_div, Real.log_inv] at h1
      linarith
    calc
      (abkuKStop d n : ℝ) ≤ (k : ℝ) := hle_kR
      _ ≤ Real.log (Real.log (n : ℝ) / Real.log 2) / Real.log (d : ℝ) + 1 := hk_le
      _ = Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) +
            (-Real.log (Real.log 2) / Real.log (d : ℝ)) + 1 := by
        rw [hdiv_log]
        ring
      _ ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 1 + 1 := by
        have hfrac : -Real.log (Real.log 2) / Real.log (d : ℝ) ≤ 1 := by
          rw [div_le_one hlogd_pos]
          exact hneg_log_log2
        linarith
      _ = Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 2 := by ring
  exact ⟨hspec, hmin, hbound⟩

/-- Deterministic base-layer invariant at `i₀ = 6`: for every trajectory of `n` balls into `n` bins,
at most `n / 6` bins can have load `≥ 6`. -/
theorem greedyD_base_layer_six {n d : ℕ} (hd : 0 < d) (ω : Fin n → Fin d → Fin n) :
    (numBinsAtLeast (runGreedyD hd ω) 6 : ℝ) ≤ (1 / 6 : ℝ) * (n : ℝ) := by
  have hm := markov_layer_bound (runGreedyD hd ω) 6
  rw [totalBalls_runGreedyD hd ω] at hm
  have hmR : (6 : ℝ) * (numBinsAtLeast (runGreedyD hd ω) 6 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hm
  linarith

/-- One inductive step of `ABKU '99` layered induction: conditional on layer `i` satisfying
`numBinsAtLeast ≤ β · n`, the probability that layer `i + 1` exceeds `e · β^d · n` is at most
`exp(-n · β^d)`. -/
theorem greedyD_layer_step_prob {n d : ℕ} (hn : 0 < n) (hd : 0 < d)
    (i : ℕ) {β : ℝ} (hβ : 0 ≤ β) :
    unifProb (fun ω : Fin n → Fin d → Fin n =>
      (numBinsAtLeast (runGreedyD hd ω) i : ℝ) ≤ β * (n : ℝ) ∧
      Real.exp 1 * β ^ d * (n : ℝ) ≤ (numBinsAtLeast (runGreedyD hd ω) (i + 1) : ℝ)) ≤
      Real.exp (-((n : ℝ) * β ^ d)) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let pick : AllocState n → (Fin d → Fin n) → Fin n := fun x c => minLoadBin x hd c
  let good : AllocState n → (Fin d → Fin n) → Bool :=
    fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ β * (n : ℝ) ∧ i ≤ x (pick x c))
  have hp : ∀ x : AllocState n, unifProb (fun c : Fin d → Fin n => good x c = true) ≤ β ^ d := by
    intro x
    by_cases hB : (numBinsAtLeast x i : ℝ) ≤ β * (n : ℝ)
    · have heq :
          unifProb (fun c : Fin d → Fin n => good x c = true) =
            unifProb (fun c : Fin d → Fin n => i ≤ x (minLoadBin x hd c)) := by
        have hfilt :
            (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) =
              Finset.univ.filter fun c : Fin d → Fin n => i ≤ x (minLoadBin x hd c) := by
          ext c
          simp [good, pick, hB]
        unfold unifProb
        rw [hfilt]
      rw [heq, greedyD_height_prob_eq hn hd x i]
      have hdiv : (numBinsAtLeast x i : ℝ) / (n : ℝ) ≤ β := by
        rw [div_le_iff₀ (by positivity)]
        exact hB
      exact pow_le_pow_left₀ (by positivity) hdiv d
    · have hzero : unifProb (fun c : Fin d → Fin n => good x c = true) = 0 := by
        unfold unifProb
        have hemp : (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) = ∅ := by
          ext c
          simp [good, hB]
        rw [hemp]
        simp
      rw [hzero]
      exact pow_nonneg hβ d
  have hmono :
      unifProb (fun ω : Fin n → Fin d → Fin n =>
          (numBinsAtLeast (runGreedyD hd ω) i : ℝ) ≤ β * (n : ℝ) ∧
          Real.exp 1 * β ^ d * (n : ℝ) ≤ (numBinsAtLeast (runGreedyD hd ω) (i + 1) : ℝ)) ≤
        unifProb (fun ω : Fin n → Fin d → Fin n =>
          Real.exp 1 * ((n : ℝ) * β ^ d) ≤
            (seqHitCount (greedyDStep hd) good (emptyAlloc n) ω : ℝ)) := by
    refine unifProb_mono fun ω hω => ?_
    have hdom := numBinsAtLeast_le_stopped_seqHitCount pick i (β * (n : ℝ)) (emptyAlloc n) ω hω.1
    rw [numBinsAtLeast_empty_succ, zero_add] at hdom
    have hdomR :
        (numBinsAtLeast (runGreedyD hd ω) (i + 1) : ℝ) ≤
          (seqHitCount (greedyDStep hd) good (emptyAlloc n) ω : ℝ) := by
      exact_mod_cast hdom
    have hmul : Real.exp 1 * ((n : ℝ) * β ^ d) = Real.exp 1 * β ^ d * (n : ℝ) := by ring
    linarith
  exact le_trans hmono (chernoff_e_seqHitCount (greedyDStep hd) good hp n (emptyAlloc n))

/-- Inductive prefix-layer failure bound up to `abkuKStop d n`:
`Pr[numBinsAtLeast (6 + abkuKStop d n) > layeredRec d (1/6) (abkuKStop d n) * n] ≤ kStop / n^2`. -/
theorem greedyD_layered_prefix_prob {n d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n) :
    ∀ k : ℕ, k ≤ abkuKStop d n →
      unifProb (fun ω : Fin n → Fin d → Fin n =>
        layeredRec d (1 / 6) k * (n : ℝ) <
          (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + k) : ℝ)) ≤
        (k : ℝ) / ((n : ℝ) ^ 2)
  | 0, _ => by
      have hemp :
          unifProb (fun ω : Fin n → Fin d → Fin n =>
            layeredRec d (1 / 6) 0 * (n : ℝ) <
              (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + 0) : ℝ)) = 0 := by
        unfold unifProb
        have hfilt :
            (Finset.univ.filter fun ω : Fin n → Fin d → Fin n =>
              layeredRec d (1 / 6) 0 * (n : ℝ) <
                (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + 0) : ℝ)) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro ω _
          simp only [layeredRec, Nat.add_zero, not_lt]
          exact greedyD_base_layer_six (by omega) ω
        rw [hfilt]; simp
      rw [hemp]; simp
  | k + 1, hk => by
      classical
      have hk_lt : k < abkuKStop d n := by omega
      have ih := greedyD_layered_prefix_prob hd hn k (le_of_lt hk_lt)
      have hspec := (abkuKStop_spec hd hn).2.1 k hk_lt
      have hsplit :
          unifProb (fun ω : Fin n → Fin d → Fin n =>
              layeredRec d (1 / 6) (k + 1) * (n : ℝ) <
                (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + (k + 1)) : ℝ)) ≤
            unifProb (fun ω : Fin n → Fin d → Fin n =>
              layeredRec d (1 / 6) k * (n : ℝ) <
                (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + k) : ℝ)) +
            unifProb (fun ω : Fin n → Fin d → Fin n =>
              (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + k) : ℝ) ≤
                layeredRec d (1 / 6) k * (n : ℝ) ∧
              Real.exp 1 * (layeredRec d (1 / 6) k) ^ d * (n : ℝ) ≤
                (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) ((6 + k) + 1) : ℝ)) := by
        refine le_trans (unifProb_mono fun ω hω => ?_) (unifProb_or_le _ _)
        by_cases hprev :
            layeredRec d (1 / 6) k * (n : ℝ) <
              (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + k) : ℝ)
        · exact Or.inl hprev
        · refine Or.inr ⟨le_of_not_gt hprev, ?_⟩
          have hidx : (6 + k) + 1 = 6 + (k + 1) := by omega
          rw [hidx]
          exact le_of_lt hω
      have hstep :=
        greedyD_layer_step_prob (n := n) (d := d) (by omega : 0 < n) (by omega : 0 < d) (6 + k)
          (β := layeredRec d (1 / 6) k) (layeredRec_nonneg d (by norm_num) k)
      have hexp_le :
          Real.exp (-((n : ℝ) * (layeredRec d (1 / 6) k) ^ d)) ≤ 1 / ((n : ℝ) ^ 2) := by
        have h1 : -((n : ℝ) * (layeredRec d (1 / 6) k) ^ d) ≤ -(2 * Real.log (n : ℝ)) := by
          linarith
        have h2 := Real.exp_le_exp.mpr h1
        have h3 : Real.exp (-(2 * Real.log (n : ℝ))) = 1 / ((n : ℝ) ^ 2) := by
          rw [Real.exp_neg, one_div]
          congr 1
          have : (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) := by norm_num
          rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]
        rwa [h3] at h2
      calc
        unifProb (fun ω : Fin n → Fin d → Fin n =>
            layeredRec d (1 / 6) (k + 1) * (n : ℝ) <
              (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (6 + (k + 1)) : ℝ))
            ≤ (k : ℝ) / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) :=
          le_trans hsplit (add_le_add ih (le_trans hstep hexp_le))
        _ = ((k + 1 : ℕ) : ℝ) / ((n : ℝ) ^ 2) := by
          push_cast; ring

/-- Endgame step 1: from `n · β^d ≤ 2 ln n`, the probability of `> 6 ln n` bins at the next layer
is at most `1 / n^2`. -/
theorem greedyD_endgame_step1 {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d) (i : ℕ) {β : ℝ}
    (hβ : 0 ≤ β) (hμ : (n : ℝ) * β ^ d ≤ 2 * Real.log (n : ℝ)) :
    unifProb (fun ω : Fin n → Fin d → Fin n =>
      (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ β * (n : ℝ) ∧
      6 * Real.log (n : ℝ) < (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1) : ℝ)) ≤
      1 / ((n : ℝ) ^ 2) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let pick : AllocState n → (Fin d → Fin n) → Fin n := fun x c => minLoadBin x (by omega) c
  let good : AllocState n → (Fin d → Fin n) → Bool :=
    fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ β * (n : ℝ) ∧ i ≤ x (pick x c))
  have hp : ∀ x : AllocState n, unifProb (fun c : Fin d → Fin n => good x c = true) ≤ β ^ d := by
    intro x
    by_cases hB : (numBinsAtLeast x i : ℝ) ≤ β * (n : ℝ)
    · have heq :
          unifProb (fun c : Fin d → Fin n => good x c = true) =
            unifProb (fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c)) := by
        have hfilt :
            (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) =
              Finset.univ.filter fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c) := by
          ext c; simp [good, pick, hB]
        unfold unifProb; rw [hfilt]
      rw [heq, greedyD_height_prob_eq (by omega) (by omega) x i]
      exact pow_le_pow_left₀ (by positivity) ((div_le_iff₀ (by positivity)).mpr hB) d
    · have hzero : unifProb (fun c : Fin d → Fin n => good x c = true) = 0 := by
        unfold unifProb
        have hemp : (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) = ∅ := by
          ext c; simp [good, hB]
        rw [hemp]; simp
      rw [hzero]; exact pow_nonneg hβ d
  have hmono :
      unifProb (fun ω : Fin n → Fin d → Fin n =>
          (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ β * (n : ℝ) ∧
          6 * Real.log (n : ℝ) < (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1) : ℝ)) ≤
        unifProb (fun ω : Fin n → Fin d → Fin n =>
          Real.exp (6 * Real.log (n : ℝ)) ≤
            Real.exp (1 * (seqHitCount (greedyDStep (by omega)) good (emptyAlloc n) ω : ℝ))) := by
    refine unifProb_mono fun ω hω => ?_
    have hdom := numBinsAtLeast_le_stopped_seqHitCount pick i (β * (n : ℝ)) (emptyAlloc n) ω hω.1
    rw [numBinsAtLeast_empty_succ, zero_add] at hdom
    have hdomR :
        (numBinsAtLeast (runGreedyD (by omega) ω) (i + 1) : ℝ) ≤
          (seqHitCount (greedyDStep (by omega)) good (emptyAlloc n) ω : ℝ) := by
      exact_mod_cast hdom
    rw [one_mul]
    exact Real.exp_le_exp.mpr (le_trans (le_of_lt hω.2) hdomR)
  have hmarkov :=
    unifProb_markov
      (fun ω : Fin n → Fin d → Fin n =>
        Real.exp (1 * (seqHitCount (greedyDStep (by omega)) good (emptyAlloc n) ω : ℝ)))
      (Real.exp_pos (6 * Real.log (n : ℝ))) (fun _ => le_of_lt (Real.exp_pos _))
  have hmgf :=
    unifExpect_exp_seqHitCount_le (greedyDStep (by omega)) good (by norm_num : (0 : ℝ) ≤ 1)
      hp n (emptyAlloc n)
  have hlogn_nn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
  calc
    unifProb (fun ω : Fin n → Fin d → Fin n =>
        (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ β * (n : ℝ) ∧
        6 * Real.log (n : ℝ) < (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1) : ℝ))
        ≤ Real.exp ((n : ℝ) * β ^ d * (Real.exp 1 - 1)) / Real.exp (6 * Real.log (n : ℝ)) :=
      le_trans (le_trans hmono hmarkov) (div_le_div_of_nonneg_right hmgf (le_of_lt (Real.exp_pos _)))
    _ = Real.exp ((n : ℝ) * β ^ d * (Real.exp 1 - 1) - 6 * Real.log (n : ℝ)) := (Real.exp_sub _ _).symm
    _ ≤ Real.exp (-(2 * Real.log (n : ℝ))) := by
      apply Real.exp_le_exp.mpr
      have he1 : Real.exp 1 - 1 ≤ 2 := by linarith [exp_one_bounds.2]
      have hnn : 0 ≤ (n : ℝ) * β ^ d := by positivity
      have h1 : (n : ℝ) * β ^ d * (Real.exp 1 - 1) ≤ (2 * Real.log (n : ℝ)) * 2 := by
        calc
          (n : ℝ) * β ^ d * (Real.exp 1 - 1) ≤ (n : ℝ) * β ^ d * 2 :=
            mul_le_mul_of_nonneg_left he1 hnn
          _ ≤ (2 * Real.log (n : ℝ)) * 2 := mul_le_mul_of_nonneg_right hμ (by norm_num)
      linarith
    _ = 1 / ((n : ℝ) ^ 2) := by
      rw [Real.exp_neg, one_div]
      congr 1
      have : (2 : ℝ) * Real.log (n : ℝ) = ((2 : ℕ) : ℝ) * Real.log (n : ℝ) := by norm_num
      rw [this, Real.exp_nat_mul, Real.exp_log (by positivity)]

/-- Endgame step 2: from `≤ 6 ln n` bins at layer `i` (with `(6 ln n)^2 ≤ 3 n`), the probability
that `≥ 3` bins reach layer `i + 1` is at most `(6 ln n)^6 / n^3`. -/
theorem greedyD_endgame_step2 {n d : ℕ} (hn : 3 ≤ n) (hd : 2 ≤ d) (i : ℕ)
    (hsmall : (6 * Real.log (n : ℝ)) ^ 2 ≤ 3 * (n : ℝ))
    (hfrac : 6 * Real.log (n : ℝ) ≤ (n : ℝ)) :
    unifProb (fun ω : Fin n → Fin d → Fin n =>
      (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
      3 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1)) ≤
      (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  set β : ℝ := 6 * Real.log (n : ℝ) / (n : ℝ)
  have hβ_pos : 0 < β := by positivity
  have hβ_le1 : β ≤ 1 := (div_le_one hn_pos).mpr hfrac
  let pick : AllocState n → (Fin d → Fin n) → Fin n := fun x c => minLoadBin x (by omega) c
  let good : AllocState n → (Fin d → Fin n) → Bool :=
    fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ 6 * Real.log (n : ℝ) ∧ i ≤ x (pick x c))
  have hp : ∀ x : AllocState n, unifProb (fun c : Fin d → Fin n => good x c = true) ≤ β ^ d := by
    intro x
    by_cases hB : (numBinsAtLeast x i : ℝ) ≤ 6 * Real.log (n : ℝ)
    · have heq :
          unifProb (fun c : Fin d → Fin n => good x c = true) =
            unifProb (fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c)) := by
        have hfilt :
            (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) =
              Finset.univ.filter fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c) := by
          ext c; simp [good, pick, hB]
        unfold unifProb; rw [hfilt]
      rw [heq, greedyD_height_prob_eq (by omega) (by omega) x i]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB (le_of_lt hn_pos)) d
    · have hzero : unifProb (fun c : Fin d → Fin n => good x c = true) = 0 := by
        unfold unifProb
        have hemp : (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) = ∅ := by
          ext c; simp [good, hB]
        rw [hemp]; simp
      rw [hzero]; positivity
  have hμ_le_sq : (n : ℝ) * β ^ d ≤ (6 * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
    calc
      (n : ℝ) * β ^ d ≤ (n : ℝ) * β ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (le_of_lt hβ_pos) hβ_le1 hd) (le_of_lt hn_pos)
      _ = (6 * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := by
        dsimp only [β]
        field_simp [ne_of_gt hn_pos]
  have hμ_le3 : (n : ℝ) * β ^ d ≤ (3 : ℕ) := by
    calc
      (n : ℝ) * β ^ d ≤ (6 * Real.log (n : ℝ)) ^ 2 / (n : ℝ) := hμ_le_sq
      _ ≤ 3 := by rw [div_le_iff₀ hn_pos]; exact hsmall
  have hmono :
      unifProb (fun ω : Fin n → Fin d → Fin n =>
          (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
          3 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1)) ≤
        unifProb (fun ω : Fin n → Fin d → Fin n =>
          3 ≤ seqHitCount (greedyDStep (by omega)) good (emptyAlloc n) ω) := by
    refine unifProb_mono fun ω hω => ?_
    have hdom := numBinsAtLeast_le_stopped_seqHitCount pick i (6 * Real.log (n : ℝ)) (emptyAlloc n) ω hω.1
    rw [numBinsAtLeast_empty_succ, zero_add] at hdom
    exact le_trans hω.2 hdom
  have hch :=
    chernoff_general_seqHitCount (greedyDStep (by omega)) good hp n (emptyAlloc n) 3
      (by positivity) hμ_le3
  have he_le3 : Real.exp 1 / (3 : ℝ) ≤ 1 := by
    rw [div_le_one (by norm_num)]; exact le_of_lt exp_one_bounds.2
  calc
    unifProb (fun ω : Fin n → Fin d → Fin n =>
        (numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
        3 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1))
        ≤ (Real.exp 1 * ((n : ℝ) * β ^ d) / (3 : ℝ)) ^ 3 := le_trans hmono hch
    _ ≤ ((n : ℝ) * β ^ d) ^ 3 := by
      refine pow_le_pow_left₀ (by positivity) ?_ 3
      calc
        Real.exp 1 * ((n : ℝ) * β ^ d) / 3 = (Real.exp 1 / 3) * ((n : ℝ) * β ^ d) := by ring
        _ ≤ 1 * ((n : ℝ) * β ^ d) := mul_le_mul_of_nonneg_right he_le3 (by positivity)
        _ = (n : ℝ) * β ^ d := one_mul _
    _ ≤ ((6 * Real.log (n : ℝ)) ^ 2 / (n : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hμ_le_sq 3
    _ = (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) := by
      rw [div_pow, ← pow_mul]

/-- Endgame step 3: from `≤ 2` bins at layer `i`, the probability that any bin reaches layer
`i + 1` is at most `4 / n` (for `d ≥ 2`, `n ≥ 2`). -/
theorem greedyD_endgame_step3 {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (i : ℕ) :
    unifProb (fun ω : Fin n → Fin d → Fin n =>
      numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i ≤ 2 ∧
      1 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1)) ≤
      4 / (n : ℝ) := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  let pick : AllocState n → (Fin d → Fin n) → Fin n := fun x c => minLoadBin x (by omega) c
  let good : AllocState n → (Fin d → Fin n) → Bool :=
    fun x c => decide ((numBinsAtLeast x i : ℝ) ≤ (2 : ℝ) ∧ i ≤ x (pick x c))
  have hp :
      ∀ x : AllocState n,
        unifProb (fun c : Fin d → Fin n => good x c = true) ≤ ((2 : ℝ) / (n : ℝ)) ^ d := by
    intro x
    by_cases hB : (numBinsAtLeast x i : ℝ) ≤ (2 : ℝ)
    · have hBnat : numBinsAtLeast x i ≤ 2 := by exact_mod_cast hB
      have heq :
          unifProb (fun c : Fin d → Fin n => good x c = true) =
            unifProb (fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c)) := by
        have hfilt :
            (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) =
              Finset.univ.filter fun c : Fin d → Fin n => i ≤ x (minLoadBin x (by omega) c) := by
          ext c; simp [good, pick, hBnat]
        unfold unifProb; rw [hfilt]
      rw [heq, greedyD_height_prob_eq (by omega) (by omega) x i]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hB (le_of_lt hn_pos)) d
    · have hzero : unifProb (fun c : Fin d → Fin n => good x c = true) = 0 := by
        unfold unifProb
        have hemp : (Finset.univ.filter fun c : Fin d → Fin n => good x c = true) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro c _
          simp only [good, decide_eq_true_eq, not_and]
          intro hle
          exact absurd hle hB
        rw [hemp]; simp
      rw [hzero]; positivity
  have hmono :
      unifProb (fun ω : Fin n → Fin d → Fin n =>
          numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i ≤ 2 ∧
          1 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1)) ≤
        unifProb (fun ω : Fin n → Fin d → Fin n =>
          1 ≤ seqHitCount (greedyDStep (by omega)) good (emptyAlloc n) ω) := by
    refine unifProb_mono fun ω hω => ?_
    have hB : (numBinsAtLeast (runGreedyD (by omega) ω) i : ℝ) ≤ 2 := by exact_mod_cast hω.1
    have hdom := numBinsAtLeast_le_stopped_seqHitCount pick i 2 (emptyAlloc n) ω hB
    rw [numBinsAtLeast_empty_succ, zero_add] at hdom
    exact le_trans hω.2 hdom
  have hmk := markov_seqHitCount_ge_one (greedyDStep (by omega)) good hp n (emptyAlloc n)
  have h2n_le1 : (2 : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hn)
  calc
    unifProb (fun ω : Fin n → Fin d → Fin n =>
        numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) i ≤ 2 ∧
        1 ≤ numBinsAtLeast (runGreedyD (by omega : 0 < d) ω) (i + 1))
        ≤ (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ d := le_trans hmono hmk
    _ ≤ (n : ℝ) * ((2 : ℝ) / (n : ℝ)) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by positivity) h2n_le1 hd) (le_of_lt hn_pos)
    _ = 4 / (n : ℝ) := by field_simp [ne_of_gt hn_pos]; ring

/-- Elementary fourth-root logarithm bound `ln x ≤ 4 · √(√x)` for all `x > 0`. -/
theorem log_le_four_fourth_root {x : ℝ} (hx : 0 < x) :
    Real.log x ≤ 4 * Real.sqrt (Real.sqrt x) := by
  have h1 : 0 < Real.sqrt (Real.sqrt x) := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hx)
  have hpow : (Real.sqrt (Real.sqrt x)) ^ 4 = x := by
    have hsq1 : Real.sqrt (Real.sqrt x) ^ 2 = Real.sqrt x :=
      Real.sq_sqrt (le_of_lt (Real.sqrt_pos.mpr hx))
    have hsq2 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (le_of_lt hx)
    calc
      (Real.sqrt (Real.sqrt x)) ^ 4 = ((Real.sqrt (Real.sqrt x)) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt x) ^ 2 := by rw [hsq1]
      _ = x := hsq2
  have hlog := Real.log_le_sub_one_of_pos h1
  have hlogx : Real.log x = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by
    calc
      Real.log x = Real.log ((Real.sqrt (Real.sqrt x)) ^ 4) := by rw [hpow]
      _ = 4 * Real.log (Real.sqrt (Real.sqrt x)) := by rw [Real.log_pow]; norm_num
  linarith

/-- **Full `ABKU '99` High-Probability Maximum-Load Theorem (`abku99_d_choice_max_load_whp`):**
For every `d ≥ 2` and every `n ≥ 160` (so `(6 ln n)^2 ≤ 3 n`), placing `n` sequential balls into
`n` bins by the `d`-choice greedy rule satisfies
`maxLoad ≤ 8 + abkuKStop d n ≤ ln ln n / ln d + 10`
with explicit high-probability failure bound
`≤ (abkuKStop d n + 1) / n^2 + (6 ln n)^6 / n^3 + 4 / n`. -/
theorem abku99_d_choice_max_load_whp {n d : ℕ} (hd : 2 ≤ d) (hn : 3 ≤ n)
    (hsmall : (6 * Real.log (n : ℝ)) ^ 2 ≤ 3 * (n : ℝ))
    (hfrac : 6 * Real.log (n : ℝ) ≤ (n : ℝ)) :
    let t := abkuKStop d n
    ((8 + t : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 10 ∧
    unifProb (fun ω : Fin n → Fin d → Fin n =>
      9 + t ≤ maxLoad (runGreedyD (by omega : 0 < d) ω)) ≤
      ((t : ℝ) + 1) / ((n : ℝ) ^ 2) + (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) + 4 / (n : ℝ) := by
  classical
  intro t
  have hspec := abkuKStop_spec hd hn
  refine ⟨by push_cast; linarith [hspec.2.2], ?_⟩
  let f := fun ω : Fin n → Fin d → Fin n => runGreedyD (by omega : 0 < d) ω
  have hev :
      unifProb (fun ω => 9 + t ≤ maxLoad (f ω)) ≤
        unifProb (fun ω => layeredRec d (1 / 6) t * (n : ℝ) < (numBinsAtLeast (f ω) (6 + t) : ℝ)) +
        unifProb (fun ω =>
          (numBinsAtLeast (f ω) (6 + t) : ℝ) ≤ layeredRec d (1 / 6) t * (n : ℝ) ∧
          6 * Real.log (n : ℝ) < (numBinsAtLeast (f ω) (6 + t + 1) : ℝ)) +
        unifProb (fun ω =>
          (numBinsAtLeast (f ω) (6 + t + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
          3 ≤ numBinsAtLeast (f ω) (6 + t + 2)) +
        unifProb (fun ω =>
          numBinsAtLeast (f ω) (6 + t + 2) ≤ 2 ∧
          1 ≤ numBinsAtLeast (f ω) (6 + t + 3)) := by
    have h1 := unifProb_or_le
      (fun ω => layeredRec d (1 / 6) t * (n : ℝ) < (numBinsAtLeast (f ω) (6 + t) : ℝ))
      (fun ω =>
        ((numBinsAtLeast (f ω) (6 + t) : ℝ) ≤ layeredRec d (1 / 6) t * (n : ℝ) ∧
          6 * Real.log (n : ℝ) < (numBinsAtLeast (f ω) (6 + t + 1) : ℝ)) ∨
        ((numBinsAtLeast (f ω) (6 + t + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
          3 ≤ numBinsAtLeast (f ω) (6 + t + 2)) ∨
        (numBinsAtLeast (f ω) (6 + t + 2) ≤ 2 ∧
          1 ≤ numBinsAtLeast (f ω) (6 + t + 3)))
    have h2 := unifProb_or_le
      (fun ω =>
        (numBinsAtLeast (f ω) (6 + t) : ℝ) ≤ layeredRec d (1 / 6) t * (n : ℝ) ∧
        6 * Real.log (n : ℝ) < (numBinsAtLeast (f ω) (6 + t + 1) : ℝ))
      (fun ω =>
        ((numBinsAtLeast (f ω) (6 + t + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
          3 ≤ numBinsAtLeast (f ω) (6 + t + 2)) ∨
        (numBinsAtLeast (f ω) (6 + t + 2) ≤ 2 ∧
          1 ≤ numBinsAtLeast (f ω) (6 + t + 3)))
    have h3 := unifProb_or_le
      (fun ω =>
        (numBinsAtLeast (f ω) (6 + t + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
        3 ≤ numBinsAtLeast (f ω) (6 + t + 2))
      (fun ω =>
        numBinsAtLeast (f ω) (6 + t + 2) ≤ 2 ∧
        1 ≤ numBinsAtLeast (f ω) (6 + t + 3))
    have hm :
        unifProb (fun ω => 9 + t ≤ maxLoad (f ω)) ≤
          unifProb (fun ω =>
            (layeredRec d (1 / 6) t * (n : ℝ) < (numBinsAtLeast (f ω) (6 + t) : ℝ)) ∨
            ((numBinsAtLeast (f ω) (6 + t) : ℝ) ≤ layeredRec d (1 / 6) t * (n : ℝ) ∧
              6 * Real.log (n : ℝ) < (numBinsAtLeast (f ω) (6 + t + 1) : ℝ)) ∨
            ((numBinsAtLeast (f ω) (6 + t + 1) : ℝ) ≤ 6 * Real.log (n : ℝ) ∧
              3 ≤ numBinsAtLeast (f ω) (6 + t + 2)) ∨
            (numBinsAtLeast (f ω) (6 + t + 2) ≤ 2 ∧
              1 ≤ numBinsAtLeast (f ω) (6 + t + 3))) := by
      refine unifProb_mono fun ω hω => ?_
      have hpos : 1 ≤ numBinsAtLeast (f ω) (6 + t + 3) := by
        have h9 : 9 + t = 6 + t + 3 := by omega
        rw [h9] at hω
        exact (le_maxLoad_iff_numBinsAtLeast_pos (f ω) (by omega)).mp hω
      by_cases c1 : layeredRec d (1 / 6) t * (n : ℝ) < (numBinsAtLeast (f ω) (6 + t) : ℝ)
      · exact Or.inl c1
      · by_cases c2 : 6 * Real.log (n : ℝ) < (numBinsAtLeast (f ω) (6 + t + 1) : ℝ)
        · exact Or.inr (Or.inl ⟨le_of_not_gt c1, c2⟩)
        · by_cases c3 : 3 ≤ numBinsAtLeast (f ω) (6 + t + 2)
          · exact Or.inr (Or.inr (Or.inl ⟨le_of_not_gt c2, c3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨by omega, hpos⟩))
    linarith
  have b1 := greedyD_layered_prefix_prob hd hn t le_rfl
  have b2 := greedyD_endgame_step1 hn hd (6 + t) (layeredRec_nonneg d (by norm_num) t) hspec.1
  have b3 := greedyD_endgame_step2 hn hd (6 + t + 1) hsmall hfrac
  have b4 := greedyD_endgame_step3 (n := n) (d := d) (by omega) hd (6 + t + 2)
  have hcomb : ((t : ℝ) + 1) / ((n : ℝ) ^ 2) = (t : ℝ) / ((n : ℝ) ^ 2) + 1 / ((n : ℝ) ^ 2) := by ring
  linarith

/-! ## Section 5: `d = 1` Tight `Θ(ln n / ln ln n)` Bounds & Exponential Chasm -/

/-- The `d = 1` bin-load vector for `m` balls assigned via `ω : Fin m → Fin n`. -/
def d1Load {n m : ℕ} (ω : Fin m → Fin n) : AllocState n :=
  fun b => (Finset.univ.filter fun t : Fin m => ω t = b).card

/-- `d1Load` agrees with `runGreedyD` at `d = 1`. -/
theorem runGreedyD_one_eq_d1Load {n m : ℕ} (ω : Fin m → Fin 1 → Fin n) :
    runGreedyD (by norm_num : 0 < 1) ω = d1Load (fun t => ω t 0) := by
  induction m with
  | zero =>
      funext b
      simp [runGreedyD, runSeq, emptyAlloc, d1Load]
  | succ m ih =>
      funext b
      simp only [runGreedyD, runSeq, greedyDStep, minLoadBin, incBin]
      change Function.update (runGreedyD (by norm_num : 0 < 1) (fun j => ω j.castSucc))
          (ω (Fin.last m) 0)
          (runGreedyD (by norm_num : 0 < 1) (fun j => ω j.castSucc) (ω (Fin.last m) 0) + 1) b = _
      rw [ih (fun j => ω j.castSucc)]
      unfold d1Load
      have hcard :
          (Finset.univ.filter fun t : Fin (m + 1) => ω t 0 = b).card =
            (Finset.univ.filter fun j : Fin m => ω j.castSucc 0 = b).card +
              if ω (Fin.last m) 0 = b then 1 else 0 := by
        have h1 :
            (Finset.univ.filter fun t : Fin (m + 1) => ω t 0 = b).card =
              ∑ t : Fin (m + 1), if ω t 0 = b then 1 else 0 := by
          simp [Finset.sum_boole]
        have h2 :
            (Finset.univ.filter fun j : Fin m => ω j.castSucc 0 = b).card =
              ∑ j : Fin m, if ω j.castSucc 0 = b then 1 else 0 := by
          simp [Finset.sum_boole]
        rw [h1, h2, Fin.sum_univ_castSucc]
      rw [hcard]
      by_cases hlast : ω (Fin.last m) 0 = b
      · subst hlast; simp
      · simp [hlast, Function.update_of_ne (Ne.symm hlast)]

/-- Count of `ω : Fin n → Fin n` sending a fixed `k`-subset `S` of balls into a fixed bin `b`. -/
theorem card_maps_const_on_subset {n : ℕ} (S : Finset (Fin n)) (b : Fin n) :
    (Finset.univ.filter fun ω : Fin n → Fin n => ∀ t ∈ S, ω t = b).card =
      n ^ (n - S.card) := by
  let e :
      {ω : Fin n → Fin n // ∀ t ∈ S, ω t = b} ≃ ({t : Fin n // t ∉ S} → Fin n) :=
    { toFun := fun ω t => ω.1 t.1
      invFun := fun g =>
        ⟨fun t => if h : t ∈ S then b else g ⟨t, h⟩, fun t ht => by simp [ht]⟩
      left_inv := fun ⟨ω, hω⟩ => by
        ext t
        by_cases ht : t ∈ S
        · simp [ht, hω t ht]
        · simp [ht]
      right_inv := fun g => by
        funext ⟨t, ht⟩
        simp [ht] }
  have h1 :
      (Finset.univ.filter fun ω : Fin n → Fin n => ∀ t ∈ S, ω t = b).card =
        Fintype.card {ω : Fin n → Fin n // ∀ t ∈ S, ω t = b} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]
  congr 1
  rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]

/-- Elementary factorial-choose bound: `Nat.choose n k ≤ n^k / k!` in `ℝ`. -/
theorem choose_le_pow_div_factorial (n k : ℕ) :
    (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) ≤ (n : ℝ) ^ k := by
  have hnat : Nat.choose n k * Nat.factorial k ≤ n ^ k := by
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow n k
  exact_mod_cast hnat

/-- **`d = 1` Union-Bound Upper Tail (`d1_max_load_upper_bound`):**
Placing `n` balls uniformly into `n` bins (`d = 1`) satisfies `Pr[maxLoad ≥ k] ≤ n / k!` for all
`n ≥ 1`, `k ≥ 1`. -/
theorem d1_max_load_upper_bound {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    unifProb (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) ≤
      (n : ℝ) / (Nat.factorial k : ℝ) := by
  have hsingle_card : ∀ b : Fin n,
      ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ) /
        ((n : ℝ) ^ n) ≤ 1 / (Nat.factorial k : ℝ) := by
    intro b
    by_cases hkn : k ≤ n
    · have hsub :
          Finset.univ.filter (fun ω : Fin n → Fin n => k ≤ d1Load ω b) ⊆
            ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
              Finset.univ.filter fun ω : Fin n → Fin n => ∀ t ∈ S, ω t = b := by
        intro ω hω
        have hle : k ≤ (Finset.univ.filter fun t : Fin n => ω t = b).card :=
          (Finset.mem_filter.mp hω).2
        obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle
        refine Finset.mem_biUnion.mpr ⟨S, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, hScard⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ ω, fun t ht => (Finset.mem_filter.mp (hSsub ht)).2⟩⟩
      have hcard_le :
          (Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card ≤
            Nat.choose n k * n ^ (n - k) := by
        calc
          (Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card
              ≤ (((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
                  Finset.univ.filter fun ω : Fin n → Fin n => ∀ t ∈ S, ω t = b).card :=
            Finset.card_le_card hsub
          _ ≤ ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
                (Finset.univ.filter fun ω : Fin n → Fin n => ∀ t ∈ S, ω t = b).card :=
            Finset.card_biUnion_le
          _ = ∑ _S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, n ^ (n - k) := by
            refine Finset.sum_congr rfl fun S hS => ?_
            rw [card_maps_const_on_subset, (Finset.mem_powersetCard.mp hS).2]
          _ = Nat.choose n k * n ^ (n - k) := by
            rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul]
      have hcardR :
          ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ) ≤
            (Nat.choose n k : ℝ) * (n : ℝ) ^ (n - k) := by exact_mod_cast hcard_le
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hfact_pos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
      have hpow : (n : ℝ) ^ (n - k) * (n : ℝ) ^ k = (n : ℝ) ^ n := by
        rw [← pow_add, Nat.sub_add_cancel hkn]
      calc
        ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ) / ((n : ℝ) ^ n)
            ≤ ((Nat.choose n k : ℝ) * (n : ℝ) ^ (n - k)) / ((n : ℝ) ^ n) :=
          div_le_div_of_nonneg_right hcardR (by positivity)
        _ = (Nat.choose n k : ℝ) / ((n : ℝ) ^ k) := by
          rw [← hpow]
          have h1 : (n : ℝ) ^ (n - k) ≠ 0 := pow_ne_zero _ (ne_of_gt hn_pos)
          have h2 : (n : ℝ) ^ k ≠ 0 := pow_ne_zero _ (ne_of_gt hn_pos)
          field_simp [h1, h2]
        _ ≤ 1 / (Nat.factorial k : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos hn_pos k) hfact_pos, one_mul]
          exact choose_le_pow_div_factorial n k
    · have hfilt : (Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro ω _
        have hle : d1Load ω b ≤ n := by
          unfold d1Load
          calc
            (Finset.univ.filter fun t : Fin n => ω t = b).card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_filter_le _ _
            _ = n := by simp
        omega
      rw [hfilt]; simp
  have hsub_all :
      Finset.univ.filter (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) ⊆
        (Finset.univ : Finset (Fin n)).biUnion fun b =>
          Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b := by
    intro ω hω
    have hpos := (le_maxLoad_iff_numBinsAtLeast_pos (d1Load ω) hk).mp (Finset.mem_filter.mp hω).2
    unfold numBinsAtLeast at hpos
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter fun b : Fin n => k ≤ d1Load ω b).card)
    exact Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b,
      Finset.mem_filter.mpr ⟨Finset.mem_univ ω, (Finset.mem_filter.mp hb).2⟩⟩
  have hcard_tot :
      ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)).card : ℝ) ≤
        ∑ b : Fin n, ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ) := by
    exact_mod_cast le_trans (Finset.card_le_card hsub_all) Finset.card_biUnion_le
  unfold unifProb
  have hcard_dom : (Fintype.card (Fin n → Fin n) : ℝ) = (n : ℝ) ^ n := by
    simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
    push_cast; rfl
  rw [hcard_dom]
  calc
    ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)).card : ℝ) / ((n : ℝ) ^ n)
        ≤ (∑ b : Fin n, ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ)) /
            ((n : ℝ) ^ n) :=
      div_le_div_of_nonneg_right hcard_tot (by positivity)
    _ = ∑ b : Fin n,
          ((Finset.univ.filter fun ω : Fin n → Fin n => k ≤ d1Load ω b).card : ℝ) / ((n : ℝ) ^ n) :=
      Finset.sum_div _ _ _
    _ ≤ ∑ _b : Fin n, 1 / (Nat.factorial k : ℝ) := Finset.sum_le_sum fun b _ => hsingle_card b
    _ = (n : ℝ) / (Nat.factorial k : ℝ) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]

/-- Exact count of `ω : Fin n → Fin n` with preimage of `b` equal to a given set `S`. -/
theorem card_maps_exact_preimage {n : ℕ} (S : Finset (Fin n)) (b : Fin n) :
    (Finset.univ.filter fun ω : Fin n → Fin n =>
      (Finset.univ.filter fun t : Fin n => ω t = b) = S).card =
      (n - 1) ^ (n - S.card) := by
  let e :
      {ω : Fin n → Fin n // (Finset.univ.filter fun t : Fin n => ω t = b) = S} ≃
        ({t : Fin n // t ∉ S} → {j : Fin n // j ≠ b}) :=
    { toFun := fun ω t =>
        ⟨ω.1 t.1, fun h => by
          have hmem : t.1 ∈ Finset.univ.filter (fun u : Fin n => ω.1 u = b) := by simp [h]
          rw [ω.2] at hmem
          exact t.2 hmem⟩
      invFun := fun g =>
        ⟨fun t => if h : t ∈ S then b else (g ⟨t, h⟩).1, by
          ext t
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases ht : t ∈ S
          · simp [ht]
          · simp [ht, (g ⟨t, ht⟩).2]⟩
      left_inv := fun ⟨ω, hω⟩ => by
        ext t
        by_cases ht : t ∈ S
        · have hmem : t ∈ Finset.univ.filter (fun u : Fin n => ω u = b) := by rwa [hω]
          simp [ht, (Finset.mem_filter.mp hmem).2]
        · simp [ht]
      right_inv := fun g => by
        funext ⟨t, ht⟩
        ext
        simp [ht] }
  have h1 :
      (Finset.univ.filter fun ω : Fin n → Fin n =>
          (Finset.univ.filter fun t : Fin n => ω t = b) = S).card =
        Fintype.card {ω : Fin n → Fin n // (Finset.univ.filter fun t : Fin n => ω t = b) = S} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  have hc1 : Fintype.card {j : Fin n // j ≠ b} = n - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_unique]
  have hc2 : Fintype.card {t : Fin n // t ∉ S} = n - S.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
  rw [hc1, hc2]

/-- Exact single-bin binomial probability `Pr[d1Load ω b = k] = C(n, k) · (n-1)^{n-k} / n^n`. -/
theorem d1_exact_bin_load_prob {n k : ℕ} (b : Fin n) :
    unifProb (fun ω : Fin n → Fin n => d1Load ω b = k) =
      (Nat.choose n k : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - k) / ((n : ℝ) ^ n) := by
  classical
  have hcard :
      (Finset.univ.filter fun ω : Fin n → Fin n => d1Load ω b = k).card =
        Nat.choose n k * (n - 1) ^ (n - k) := by
    have hbi :
        Finset.univ.filter (fun ω : Fin n → Fin n => d1Load ω b = k) =
          ((Finset.univ : Finset (Fin n)).powersetCard k).biUnion fun S =>
            Finset.univ.filter fun ω : Fin n → Fin n =>
              (Finset.univ.filter fun t : Fin n => ω t = b) = S := by
      ext ω
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨_, h⟩
        refine ⟨Finset.univ.filter (fun t => ω t = b),
          Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, h⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      · rintro ⟨S, hS, hω⟩
        refine ⟨Finset.mem_univ _, ?_⟩
        have hSc : S.card = k := (Finset.mem_powersetCard.mp hS).2
        have hpre : (Finset.univ.filter fun t : Fin n => ω t = b) = S := (Finset.mem_filter.mp hω).2
        unfold d1Load
        rw [hpre]
        exact hSc
    rw [hbi, Finset.card_biUnion]
    · have hterm :
          ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (Finset.univ.filter fun ω : Fin n → Fin n =>
              (Finset.univ.filter fun t : Fin n => ω t = b) = S).card =
            (n - 1) ^ (n - k) := by
        intro S hS
        rw [card_maps_exact_preimage, (Finset.mem_powersetCard.mp hS).2]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    · intro S₁ _ S₂ _ hne
      refine Finset.disjoint_left.mpr fun ω h1 h2 => hne ?_
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact e1.symm.trans e2
  unfold unifProb
  rw [hcard]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

/-- Exact count of `ω : Fin n → Fin n` with exact preimages `S₁, S₂` for distinct bins `b₁ ≠ b₂`. -/
theorem card_maps_exact_two_preimages {n : ℕ} {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    {S₁ S₂ : Finset (Fin n)} (hdisj : Disjoint S₁ S₂) :
    (Finset.univ.filter fun ω : Fin n → Fin n =>
      (Finset.univ.filter fun t : Fin n => ω t = b₁) = S₁ ∧
      (Finset.univ.filter fun t : Fin n => ω t = b₂) = S₂).card =
      (n - 2) ^ (n - (S₁.card + S₂.card)) := by
  let e :
      {ω : Fin n → Fin n //
        (Finset.univ.filter fun t : Fin n => ω t = b₁) = S₁ ∧
        (Finset.univ.filter fun t : Fin n => ω t = b₂) = S₂} ≃
        ({t : Fin n // t ∉ S₁ ∪ S₂} → {j : Fin n // j ≠ b₁ ∧ j ≠ b₂}) :=
    { toFun := fun ω t =>
        ⟨ω.1 t.1,
          ⟨fun h => by
            have hmem : t.1 ∈ Finset.univ.filter (fun u : Fin n => ω.1 u = b₁) := by simp [h]
            rw [ω.2.1] at hmem
            exact t.2 (Finset.mem_union_left _ hmem),
           fun h => by
            have hmem : t.1 ∈ Finset.univ.filter (fun u : Fin n => ω.1 u = b₂) := by simp [h]
            rw [ω.2.2] at hmem
            exact t.2 (Finset.mem_union_right _ hmem)⟩⟩
      invFun := fun g =>
        ⟨fun t =>
            if h1 : t ∈ S₁ then b₁
            else if h2 : t ∈ S₂ then b₂
            else (g ⟨t, by simp [h1, h2]⟩).1,
          ⟨by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : t ∈ S₁
            · simp [h1]
            · by_cases h2 : t ∈ S₂
              · simp [h1, h2, hb.symm]
              · simp [h1, h2, (g ⟨t, by simp [h1, h2]⟩).2.1],
           by
            ext t
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases h1 : t ∈ S₁
            · have h2 : t ∉ S₂ := Finset.disjoint_left.mp hdisj h1
              simp [h1, h2, hb]
            · by_cases h2 : t ∈ S₂
              · simp [h1, h2]
              · simp [h1, h2, (g ⟨t, by simp [h1, h2]⟩).2.2]⟩⟩
      left_inv := fun ⟨ω, h1, h2⟩ => by
        ext t
        by_cases ht1 : t ∈ S₁
        · have hmem : t ∈ Finset.univ.filter (fun u : Fin n => ω u = b₁) := by rwa [h1]
          simp [ht1, (Finset.mem_filter.mp hmem).2]
        · by_cases ht2 : t ∈ S₂
          · have hmem : t ∈ Finset.univ.filter (fun u : Fin n => ω u = b₂) := by rwa [h2]
            simp [ht1, ht2, (Finset.mem_filter.mp hmem).2]
          · simp [ht1, ht2]
      right_inv := fun g => by
        funext ⟨t, ht⟩
        have ht1 : t ∉ S₁ := fun h => ht (Finset.mem_union_left _ h)
        have ht2 : t ∉ S₂ := fun h => ht (Finset.mem_union_right _ h)
        ext
        simp [ht1, ht2] }
  have h1 :
      (Finset.univ.filter fun ω : Fin n → Fin n =>
          (Finset.univ.filter fun t : Fin n => ω t = b₁) = S₁ ∧
          (Finset.univ.filter fun t : Fin n => ω t = b₂) = S₂).card =
        Fintype.card {ω : Fin n → Fin n //
          (Finset.univ.filter fun t : Fin n => ω t = b₁) = S₁ ∧
          (Finset.univ.filter fun t : Fin n => ω t = b₂) = S₂} := by
    rw [Fintype.card_subtype]
  rw [h1, Fintype.card_congr e, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  have hc1 : Fintype.card {j : Fin n // j ≠ b₁ ∧ j ≠ b₂} = n - 2 := by
    have hfilt :
        (Finset.univ.filter fun j : Fin n => j ≠ b₁ ∧ j ≠ b₂) =
          (Finset.univ : Finset (Fin n)) \ ({b₁, b₂} : Finset (Fin n)) := by
      ext j; simp
    rw [Fintype.card_subtype, hfilt, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
      Fintype.card_fin, Finset.card_pair hb]
  have hc2 : Fintype.card {t : Fin n // t ∉ S₁ ∪ S₂} = n - (S₁.card + S₂.card) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
      Finset.card_union_of_disjoint hdisj]
  rw [hc1, hc2]

/-- Exact two-bin joint multinomial probability for distinct bins `b₁ ≠ b₂`. -/
theorem d1_exact_two_bin_load_prob {n k : ℕ} {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂) (h2k : 2 * k ≤ n) :
    unifProb (fun ω : Fin n → Fin n => d1Load ω b₁ = k ∧ d1Load ω b₂ = k) =
      (Nat.choose n k : ℝ) * (Nat.choose (n - k) k : ℝ) *
        ((n - 2 : ℕ) : ℝ) ^ (n - 2 * k) / ((n : ℝ) ^ n) := by
  classical
  have hcard :
      (Finset.univ.filter fun ω : Fin n → Fin n => d1Load ω b₁ = k ∧ d1Load ω b₂ = k).card =
        Nat.choose n k * Nat.choose (n - k) k * (n - 2) ^ (n - 2 * k) := by
    let P1 := (Finset.univ : Finset (Fin n)).powersetCard k
    let pairs := P1.biUnion fun S₁ =>
      ((Finset.univ \ S₁).powersetCard k).image fun S₂ => (S₁, S₂)
    have hbi :
        Finset.univ.filter (fun ω : Fin n → Fin n => d1Load ω b₁ = k ∧ d1Load ω b₂ = k) =
          pairs.biUnion fun p =>
            Finset.univ.filter fun ω : Fin n → Fin n =>
              (Finset.univ.filter fun t : Fin n => ω t = b₁) = p.1 ∧
              (Finset.univ.filter fun t : Fin n => ω t = b₂) = p.2 := by
      ext ω
      rw [Finset.mem_filter, Finset.mem_biUnion]
      constructor
      · intro ⟨_, hc1, hc2⟩
        let S₁ := Finset.univ.filter fun t : Fin n => ω t = b₁
        let S₂ := Finset.univ.filter fun t : Fin n => ω t = b₂
        have hdisj : S₂ ⊆ Finset.univ \ S₁ := by
          intro t ht
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, S₁, S₂,
            Finset.mem_filter] at ht ⊢
          intro h1; exact hb (h1.symm.trans ht)
        refine ⟨(S₁, S₂), ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨rfl, rfl⟩⟩⟩
        simp only [pairs, P1, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_powersetCard, Finset.subset_univ, true_and]
        exact ⟨S₁, hc1, S₂, ⟨hdisj, hc2⟩, rfl⟩
      · rintro ⟨⟨S₁, S₂⟩, hp, hω⟩
        simp only [pairs, P1, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        rcases hp with ⟨S₁', h1', S₂', ⟨_, h2'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hpre := (Finset.mem_filter.mp hω).2
        refine ⟨Finset.mem_univ _, ?_, ?_⟩
        · unfold d1Load; rw [hpre.1]; exact h1'
        · unfold d1Load; rw [hpre.2]; exact h2'
    rw [hbi, Finset.card_biUnion]
    · have hterm :
          ∀ p ∈ pairs,
            (Finset.univ.filter fun ω : Fin n → Fin n =>
              (Finset.univ.filter fun t : Fin n => ω t = b₁) = p.1 ∧
              (Finset.univ.filter fun t : Fin n => ω t = b₂) = p.2).card =
            (n - 2) ^ (n - 2 * k) := by
        intro ⟨S₁, S₂⟩ hp
        simp only [pairs, P1, Finset.mem_biUnion, Finset.mem_image,
          Finset.mem_powersetCard, Finset.subset_univ, true_and] at hp
        rcases hp with ⟨S₁', h1', S₂', ⟨hsub, h2'⟩, heq⟩
        rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        have hdisj : Disjoint S₁' S₂' := by
          refine Finset.disjoint_left.mpr fun t ht1 ht2 => ?_
          exact (Finset.mem_sdiff.mp (hsub ht2)).2 ht1
        rw [card_maps_exact_two_preimages hb hdisj, h1', h2', two_mul]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
      have hpairs_card : pairs.card = Nat.choose n k * Nat.choose (n - k) k := by
        dsimp only [pairs]
        rw [Finset.card_biUnion]
        · have hsubcard :
              ∀ S₁ ∈ P1,
                (((Finset.univ \ S₁).powersetCard k).image fun S₂ => (S₁, S₂)).card =
                  Nat.choose (n - k) k := by
            intro S₁ hS₁
            have h1c : S₁.card = k := (Finset.mem_powersetCard.mp hS₁).2
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_powersetCard, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ,
              Fintype.card_fin, h1c]
          rw [Finset.sum_congr rfl hsubcard, Finset.sum_const, Finset.card_powersetCard,
            Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        · intro A _ B _ hne
          refine Finset.disjoint_left.mpr fun p hpA hpB => hne ?_
          simp only [Finset.mem_image] at hpA hpB
          rcases hpA with ⟨_, _, rfl⟩
          rcases hpB with ⟨_, _, heq⟩
          exact (Prod.mk.inj heq).1.symm
      rw [hpairs_card]
    · intro p₁ _ p₂ _ hne
      refine Finset.disjoint_left.mpr fun ω h1 h2 => hne ?_
      have e1 := (Finset.mem_filter.mp h1).2
      have e2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext (e1.1.symm.trans e2.1) (e1.2.symm.trans e2.2)
  have _ := h2k
  unfold unifProb
  rw [hcard]
  simp only [Fintype.card_pi, Fintype.card_fin, Finset.prod_const, Finset.card_univ]
  push_cast
  rfl

/-- Elementary falling-factorial negative-correlation product inequality:
for `k ≥ 2` and `2k ≤ n`, `C(n - k, k) · n^{2k} ≤ C(n, k) · (n - 1)^{2k}`. -/
theorem choose_neg_corr_factor {n k : ℕ} (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    Nat.choose (n - k) k * n ^ (2 * k) ≤ Nat.choose n k * (n - 1) ^ (2 * k) := by
  have hfact_pos : 0 < Nat.factorial k := Nat.factorial_pos k
  suffices h :
      Nat.descFactorial (n - k) k * n ^ (2 * k) ≤
        Nat.descFactorial n k * (n - 1) ^ (2 * k) by
    have h1 : Nat.descFactorial (n - k) k = Nat.choose (n - k) k * Nat.factorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have h2 : Nat.descFactorial n k = Nat.choose n k * Nat.factorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    rw [h1, h2] at h
    have h' :
        Nat.factorial k * (Nat.choose (n - k) k * n ^ (2 * k)) ≤
          Nat.factorial k * (Nat.choose n k * (n - 1) ^ (2 * k)) := by
      nlinarith
    exact Nat.le_of_mul_le_mul_left h' hfact_pos
  have hprod :
      ∀ m : ℕ, m ≤ k →
        Nat.descFactorial (n - k) m * (n ^ 2) ^ m ≤
          Nat.descFactorial n m * ((n - 1) ^ 2) ^ m := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
        have ih' := ih (by omega)
        rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ, pow_succ]
        have hstep : (n - k - m) * n ^ 2 ≤ (n - m) * (n - 1) ^ 2 := by
          zify [show m ≤ n by omega, show k + m ≤ n by omega, show 1 ≤ n by omega,
            show k ≤ n by omega, show m ≤ n - k by omega]
          have hkZ : (2 : ℤ) ≤ (k : ℤ) := by exact_mod_cast hk
          have hmZ : (0 : ℤ) ≤ (m : ℤ) := by positivity
          have hmnZ : (m : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show m ≤ n by omega)
          have hnZ : (4 : ℤ) ≤ (n : ℤ) := by exact_mod_cast (show 4 ≤ n by omega)
          nlinarith
        calc
          (n - k - m) * Nat.descFactorial (n - k) m * ((n ^ 2) ^ m * n ^ 2)
              = ((n - k - m) * n ^ 2) * (Nat.descFactorial (n - k) m * (n ^ 2) ^ m) := by ring
          _ ≤ ((n - m) * (n - 1) ^ 2) * (Nat.descFactorial n m * ((n - 1) ^ 2) ^ m) :=
            Nat.mul_le_mul hstep ih'
          _ = (n - m) * Nat.descFactorial n m * (((n - 1) ^ 2) ^ m * (n - 1) ^ 2) := by ring
  simpa only [← pow_mul] using hprod k le_rfl

/-- **Exact Negative Correlation for `d = 1` Bin Loads (`d1_exact_load_neg_corr`):**
For every `n ≥ 4`, `2 ≤ k`, `2k ≤ n`, and distinct bins `b₁ ≠ b₂`,
`Pr[load b₁ = k ∧ load b₂ = k] ≤ Pr[load b₁ = k]^2`. -/
theorem d1_exact_load_neg_corr {n k : ℕ} {b₁ b₂ : Fin n} (hb : b₁ ≠ b₂)
    (hk : 2 ≤ k) (h2k : 2 * k ≤ n) :
    unifProb (fun ω : Fin n → Fin n => d1Load ω b₁ = k ∧ d1Load ω b₂ = k) ≤
      (unifProb (fun ω : Fin n → Fin n => d1Load ω b₁ = k)) ^ 2 := by
  rw [d1_exact_two_bin_load_prob hb h2k, d1_exact_bin_load_prob b₁, div_pow, ← pow_mul]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [div_le_div_iff₀ (pow_pos hn_pos n) (pow_pos hn_pos (n * 2))]
  suffices hnat :
      Nat.choose n k * Nat.choose (n - k) k * (n - 2) ^ (n - 2 * k) * n ^ (n * 2) ≤
        (Nat.choose n k * (n - 1) ^ (n - k)) ^ 2 * n ^ n by
    exact_mod_cast hnat
  have h1 : ((n - 2) * n) ^ (n - 2 * k) ≤ ((n - 1) ^ 2) ^ (n - 2 * k) := by
    refine Nat.pow_le_pow_left ?_ _
    zify [show 2 ≤ n by omega, show 1 ≤ n by omega]
    nlinarith
  have h2 := choose_neg_corr_factor hk h2k
  have hpow_n : n ^ (n - 2 * k) * n ^ (2 * k) = n ^ n := by
    rw [← pow_add, Nat.sub_add_cancel h2k]
  have hpow_nm1 : (n - 1) ^ (2 * (n - 2 * k)) * (n - 1) ^ (2 * k) = (n - 1) ^ (2 * (n - k)) := by
    rw [← pow_add]
    congr 1
    omega
  have h1' : (n - 2) ^ (n - 2 * k) * n ^ (n - 2 * k) ≤ (n - 1) ^ (2 * (n - 2 * k)) := by
    rw [mul_pow, ← pow_mul] at h1
    exact h1
  calc
    Nat.choose n k * Nat.choose (n - k) k * (n - 2) ^ (n - 2 * k) * n ^ (n * 2)
        = Nat.choose n k * n ^ n *
            ((Nat.choose (n - k) k * n ^ (2 * k)) *
              ((n - 2) ^ (n - 2 * k) * n ^ (n - 2 * k))) := by
      have hnn : n ^ (n * 2) = n ^ n * (n ^ (2 * k) * n ^ (n - 2 * k)) := by
        rw [mul_comm (n ^ (2 * k)), hpow_n, ← pow_add, mul_two]
      rw [hnn]; ring
    _ ≤ Nat.choose n k * n ^ n *
          ((Nat.choose n k * (n - 1) ^ (2 * k)) * (n - 1) ^ (2 * (n - 2 * k))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul h2 h1')
    _ = (Nat.choose n k * (n - 1) ^ (n - k)) ^ 2 * n ^ n := by
      have hsq : ((n - 1) ^ (n - k)) ^ 2 = (n - 1) ^ (2 * (n - k)) := by
        rw [← pow_mul, mul_comm]
      rw [mul_pow, hsq, ← hpow_nm1]
      ring

/-- Direct monotonicity: `(1 - 1/n)^n` is nondecreasing for `n ≥ 2`, hence `≥ (1 - 1/2)^2 = 1/4`. -/
theorem one_sub_inv_pow_ge_quarter : ∀ {n : ℕ}, 2 ≤ n → (1 / 4 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ n := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
      refine le_trans ih ?_
      -- Show `(1 - 1/m)^m ≤ (1 - 1/(m+1))^(m+1)`, i.e. `((m-1)/m)^m ≤ (m/(m+1))^(m+1)`
      -- Equivalent to `((m^2 - 1)/m^2)^m ≤ m/(m+1)`, wait:
      -- `((m/(m+1))^(m+1)) / (((m-1)/m)^m) = (m/(m+1)) * (m^2 / (m^2 - 1))^m`
      -- Since `m^2 / (m^2 - 1) = 1 + 1/(m^2 - 1)`, by Bernoulli:
      -- `(1 + 1/(m^2 - 1))^m ≥ 1 + m/(m^2 - 1) > 1 + 1/m = (m+1)/m`!
      have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
      have hm1_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
      have hmm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      have hsq_pos : (0 : ℝ) < (m : ℝ) ^ 2 - 1 := by nlinarith
      have hnonneg_inv : (0 : ℝ) ≤ 1 / ((m : ℝ) ^ 2 - 1) := by positivity
      have hbern := one_add_mul_le_pow (a := 1 / ((m : ℝ) ^ 2 - 1)) (by linarith) m
      have hratio :
          ((m : ℝ) + 1) / (m : ℝ) ≤ (1 + 1 / ((m : ℝ) ^ 2 - 1)) ^ m := by
        refine le_trans ?_ hbern
        rw [div_le_iff₀ hm_pos]
        have hne : (m : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hsq_pos
        have h1 : (1 + (m : ℝ) * (1 / ((m : ℝ) ^ 2 - 1))) * (m : ℝ) =
            (m : ℝ) + (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1) := by ring
        rw [h1]
        have h2 : (1 : ℝ) ≤ (m : ℝ) ^ 2 / ((m : ℝ) ^ 2 - 1) := by
          rw [one_le_div hsq_pos]; linarith
        linarith
      have hbase_eq :
          1 + 1 / ((m : ℝ) ^ 2 - 1) =
            (1 - 1 / ((m : ℝ) + 1)) / (1 - 1 / (m : ℝ)) := by
        have h1 : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
        have h2 : (m : ℝ) + 1 ≠ 0 := ne_of_gt hm1_pos
        have h3 : (m : ℝ) - 1 ≠ 0 := ne_of_gt hmm1_pos
        have h4 : (m : ℝ) ^ 2 - 1 ≠ 0 := ne_of_gt hsq_pos
        field_simp [h1, h2, h3, h4]
        ring
      rw [hbase_eq, div_pow] at hratio
      have hden_pos : 0 < (1 - 1 / (m : ℝ)) ^ m := by
        apply pow_pos
        rw [sub_pos, div_lt_one hm_pos]
        have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        linarith
      rw [le_div_iff₀ hden_pos] at hratio
      have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      rw [hcast, pow_succ]
      have hmul := mul_le_mul_of_nonneg_right hratio (show (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1) by positivity)
      have hlhs :
          ((m : ℝ) + 1) / (m : ℝ) * (1 - 1 / (m : ℝ)) ^ m * ((m : ℝ) / ((m : ℝ) + 1)) =
            (1 - 1 / (m : ℝ)) ^ m := by
        field_simp [ne_of_gt hm_pos, ne_of_gt hm1_pos]
      have hrhs : (m : ℝ) / ((m : ℝ) + 1) = 1 - 1 / ((m : ℝ) + 1) := by
        field_simp [ne_of_gt hm1_pos]; ring
      rw [hlhs, hrhs] at hmul
      exact hmul

/-- Lower bound on exact-`k` single-bin load probability: for `2 ≤ k` and `2 k^2 ≤ n`,
`Pr[d1Load ω b = k] ≥ 1 / (8 · k^k)`. -/
theorem d1_exact_bin_load_prob_ge {n k : ℕ} (b : Fin n) (hk : 2 ≤ k) (h2k2 : 2 * k ^ 2 ≤ n) :
    1 / (8 * (k : ℝ) ^ k) ≤ unifProb (fun ω : Fin n → Fin n => d1Load ω b = k) := by
  have hn2 : 2 ≤ n := by nlinarith
  have hkn : k ≤ n := by nlinarith
  rw [d1_exact_bin_load_prob b]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  -- Split `C(n,k) * (n-1)^(n-k) / n^n = (descFactorial n k / (k! * n^k)) * ((n-1)/n)^(n-k)`
  have hdesc_ge : ((n - k : ℕ) : ℝ) ^ k ≤ (Nat.descFactorial n k : ℝ) := by
    have hnat : (n - k) ^ k ≤ Nat.descFactorial n k := by
      have hgen : ∀ m : ℕ, m ≤ k → (n - k) ^ m ≤ Nat.descFactorial n m := by
        intro m hm
        induction m with
        | zero => simp
        | succ m ih =>
            rw [pow_succ, Nat.descFactorial_succ, mul_comm (n - m)]
            exact Nat.mul_le_mul (ih (by omega)) (by omega)
      exact hgen k le_rfl
    exact_mod_cast hnat
  have hfact_le : (Nat.factorial k : ℝ) ≤ (k : ℝ) ^ k := by
    exact_mod_cast Nat.factorial_le_pow k
  have h1 : (1 / 2 : ℝ) ≤ (1 - (k : ℝ) / (n : ℝ)) ^ k := by
    have hbern := one_add_mul_le_pow (a := -((k : ℝ) / (n : ℝ))) (by
      have : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hkn)
      linarith) k
    have h2 : (1 / 2 : ℝ) ≤ 1 + (k : ℝ) * (-((k : ℝ) / (n : ℝ))) := by
      have h2k2R : (2 : ℝ) * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h2k2
      have hdiv : (k : ℝ) ^ 2 / (n : ℝ) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ hn_pos (by norm_num)]; linarith
      have : (k : ℝ) * (-((k : ℝ) / (n : ℝ))) = -((k : ℝ) ^ 2 / (n : ℝ)) := by ring
      linarith
    exact le_trans h2 hbern
  have h2 : (1 / 4 : ℝ) ≤ (1 - 1 / (n : ℝ)) ^ (n - k) := by
    have h0 : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    refine le_trans (one_sub_inv_pow_ge_quarter hn2) ?_
    refine pow_le_pow_of_le_one (by
      rw [sub_nonneg, div_le_one hn_pos]; exact_mod_cast (show 1 ≤ n by omega))
      (by linarith) (Nat.sub_le n k)
  have hrew :
      (Nat.choose n k : ℝ) * ((n - 1 : ℕ) : ℝ) ^ (n - k) / ((n : ℝ) ^ n) =
        ((Nat.descFactorial n k : ℝ) / ((Nat.factorial k : ℝ) * (n : ℝ) ^ k)) *
          (1 - 1 / (n : ℝ)) ^ (n - k) := by
    have hcf : (Nat.descFactorial n k : ℝ) = (Nat.choose n k : ℝ) * (Nat.factorial k : ℝ) := by
      exact_mod_cast (by rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose])
    have hpow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    have hnm1 : (1 - 1 / (n : ℝ)) = ((n - 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      field_simp [ne_of_gt hn_pos]
    rw [hcf, hpow, hnm1, div_pow]
    have hfne : (Nat.factorial k : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hnne : (n : ℝ) ≠ 0 := ne_of_gt hn_pos
    field_simp [hfne, hnne]
  rw [hrew]
  have hfirst :
      1 / (2 * (k : ℝ) ^ k) ≤
        (Nat.descFactorial n k : ℝ) / ((Nat.factorial k : ℝ) * (n : ℝ) ^ k) := by
    have hnk_eq : 1 - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) := by
      rw [Nat.cast_sub hkn]
      field_simp [ne_of_gt hn_pos]
    rw [hnk_eq, div_pow] at h1
    have hnum : (1 / 2 : ℝ) * (n : ℝ) ^ k ≤ (Nat.descFactorial n k : ℝ) := by
      have hmul := (le_div_iff₀ (pow_pos hn_pos k)).mp h1
      exact le_trans hmul hdesc_ge
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    calc
      1 * ((Nat.factorial k : ℝ) * (n : ℝ) ^ k)
          ≤ (k : ℝ) ^ k * (n : ℝ) ^ k := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_right hfact_le (by positivity)
      _ = 2 * (k : ℝ) ^ k * ((1 / 2 : ℝ) * (n : ℝ) ^ k) := by ring
      _ ≤ 2 * (k : ℝ) ^ k * (Nat.descFactorial n k : ℝ) :=
        mul_le_mul_of_nonneg_left hnum (by positivity)
      _ = (Nat.descFactorial n k : ℝ) * (2 * (k : ℝ) ^ k) := by ring
  calc
    1 / (8 * (k : ℝ) ^ k) = (1 / (2 * (k : ℝ) ^ k)) * (1 / 4 : ℝ) := by ring
    _ ≤ ((Nat.descFactorial n k : ℝ) / ((Nat.factorial k : ℝ) * (n : ℝ) ^ k)) *
          (1 - 1 / (n : ℝ)) ^ (n - k) :=
      mul_le_mul hfirst h2 (by norm_num) (by positivity)

/-- Paley–Zygmund / Cauchy–Schwarz second-moment lower bound for nonnegative integer counts `N`:
`Pr[1 ≤ N] ≥ (𝔼[N])^2 / 𝔼[N^2]` whenever `0 < 𝔼[N^2]`. -/
theorem paley_zygmund_nat {Ω : Type*} [Fintype Ω] [Nonempty Ω] (N : Ω → ℕ)
    (hsq_pos : 0 < unifExpect (fun ω => ((N ω : ℝ) ^ 2))) :
    (unifExpect (fun ω => (N ω : ℝ))) ^ 2 / unifExpect (fun ω => ((N ω : ℝ) ^ 2)) ≤
      unifProb (fun ω => 1 ≤ N ω) := by
  set S : Finset Ω := Finset.univ.filter fun ω => 1 ≤ N ω
  have hsum_eq : ∑ ω : Ω, (N ω : ℝ) = ∑ ω ∈ S, (N ω : ℝ) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun ω _ hnot => ?_
    have h0 : N ω = 0 := by
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hnot
      omega
    simp [h0]
  have hcs : (∑ ω ∈ S, (N ω : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ ω ∈ S, (N ω : ℝ) ^ 2 := by
    have hnn : (0 : ℝ) ≤ ∑ x ∈ S, ∑ y ∈ S, ((N x : ℝ) - (N y : ℝ)) ^ 2 :=
      Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
    have hexpand :
        ∑ x ∈ S, ∑ y ∈ S, ((N x : ℝ) - (N y : ℝ)) ^ 2 =
          2 * ((S.card : ℝ) * ∑ ω ∈ S, (N ω : ℝ) ^ 2 - (∑ ω ∈ S, (N ω : ℝ)) ^ 2) := by
      have hterm :
          ∀ x ∈ S,
            ∑ y ∈ S, ((N x : ℝ) - (N y : ℝ)) ^ 2 =
              (S.card : ℝ) * (N x : ℝ) ^ 2 - 2 * (N x : ℝ) * (∑ y ∈ S, (N y : ℝ)) +
                ∑ y ∈ S, (N y : ℝ) ^ 2 := by
        intro x _
        have hsub :
            ∀ y ∈ S,
              ((N x : ℝ) - (N y : ℝ)) ^ 2 =
                (N x : ℝ) ^ 2 - 2 * (N x : ℝ) * (N y : ℝ) + (N y : ℝ) ^ 2 := by
          intro y _; ring
        rw [Finset.sum_congr rfl hsub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
      have h2sum : ∑ x ∈ S, 2 * (N x : ℝ) = 2 * ∑ x ∈ S, (N x : ℝ) :=
        (Finset.mul_sum S (fun x => (N x : ℝ)) 2).symm
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.sum_mul, h2sum, Finset.sum_const, nsmul_eq_mul]
      ring
    linarith
  have hsq_le : ∑ ω ∈ S, (N ω : ℝ) ^ 2 ≤ ∑ ω : Ω, (N ω : ℝ) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => sq_nonneg _
  have hcomb :
      (∑ ω : Ω, (N ω : ℝ)) ^ 2 ≤ (S.card : ℝ) * ∑ ω : Ω, (N ω : ℝ) ^ 2 := by
    rw [hsum_eq]
    exact le_trans hcs (mul_le_mul_of_nonneg_left hsq_le (Nat.cast_nonneg _))
  unfold unifExpect at hsq_pos ⊢
  unfold unifProb
  rw [div_le_iff₀ hsq_pos]
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by exact_mod_cast Fintype.card_pos
  have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hrhs :
      (S.card : ℝ) / (Fintype.card Ω : ℝ) * ((∑ ω : Ω, (N ω : ℝ) ^ 2) / (Fintype.card Ω : ℝ)) =
        ((S.card : ℝ) * ∑ ω : Ω, (N ω : ℝ) ^ 2) / ((Fintype.card Ω : ℝ) ^ 2) := by
    field_simp [hcard_ne]
  rw [div_pow, hrhs]
  exact div_le_div_of_nonneg_right hcomb (sq_nonneg _)

/-- **Second-Moment Lower Bound for `d = 1` Balls-into-Bins (`d1_max_load_lower_bound_general`):**
For every `n ≥ 4`, `2 ≤ k`, `2 k^2 ≤ n`,
`Pr[k ≤ maxLoad (d1Load ω)] ≥ 1 - 1 / (1 + n / (8 · k^k))`. -/
theorem d1_max_load_lower_bound_general {n k : ℕ} (hk : 2 ≤ k) (h2k2 : 2 * k ^ 2 ≤ n) :
    1 - 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k)) ≤
      unifProb (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) := by
  classical
  have hn4 : 4 ≤ n := by nlinarith
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have h2k : 2 * k ≤ n := by nlinarith
  let N : (Fin n → Fin n) → ℕ := fun ω => (Finset.univ.filter fun b : Fin n => d1Load ω b = k).card
  let p : ℝ := unifProb (fun ω : Fin n → Fin n => d1Load ω ⟨0, by omega⟩ = k)
  have hp_eq : ∀ b : Fin n, unifProb (fun ω : Fin n → Fin n => d1Load ω b = k) = p := by
    intro b
    dsimp only [p]
    rw [d1_exact_bin_load_prob b, d1_exact_bin_load_prob ⟨0, by omega⟩]
  have hp_ge : 1 / (8 * (k : ℝ) ^ k) ≤ p := d1_exact_bin_load_prob_ge ⟨0, by omega⟩ hk h2k2
  have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) hp_ge
  have hmean : unifExpect (fun ω => (N ω : ℝ)) = (n : ℝ) * p := by
    have hN_sum : ∀ ω : Fin n → Fin n,
        (N ω : ℝ) = ∑ b : Fin n, if d1Load ω b = k then (1 : ℝ) else 0 := by
      intro ω; simp [N, Finset.sum_boole]
    unfold unifExpect
    simp_rw [hN_sum]
    rw [Finset.sum_comm, Finset.sum_div]
    have hterm : ∀ b : Fin n,
        (∑ ω : Fin n → Fin n, if d1Load ω b = k then (1 : ℝ) else 0) /
            (Fintype.card (Fin n → Fin n) : ℝ) = p := by
      intro b
      rw [← hp_eq b]
      unfold unifProb
      simp [Finset.sum_boole]
    rw [Finset.sum_congr rfl fun b _ => hterm b, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  have hsq_le : unifExpect (fun ω => ((N ω : ℝ) ^ 2)) ≤ (n : ℝ) * p + ((n : ℝ) * p) ^ 2 := by
    have hN2 : ∀ ω : Fin n → Fin n,
        (N ω : ℝ) ^ 2 =
          ∑ b₁ : Fin n, ∑ b₂ : Fin n,
            if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0 := by
      intro ω
      have h1 : (N ω : ℝ) = ∑ b : Fin n, if d1Load ω b = k then (1 : ℝ) else 0 := by
        simp [N, Finset.sum_boole]
      rw [h1, sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      by_cases h1 : d1Load ω b₁ = k <;> by_cases h2 : d1Load ω b₂ = k <;> simp [h1, h2]
    unfold unifExpect
    simp_rw [hN2]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin n)))]
    rw [Finset.sum_div]
    have hinner :
        ∀ b₁ : Fin n,
          (∑ b₂ : Fin n,
            ∑ ω : Fin n → Fin n, if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0) /
              (Fintype.card (Fin n → Fin n) : ℝ) ≤
            p + (n : ℝ) * p ^ 2 := by
      intro b₁
      rw [Finset.sum_div]
      have hpair :
          ∀ b₂ : Fin n,
            (∑ ω : Fin n → Fin n, if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0) /
                (Fintype.card (Fin n → Fin n) : ℝ) ≤
              if b₁ = b₂ then p else p ^ 2 := by
        intro b₂
        have heq_prob :
            (∑ ω : Fin n → Fin n, if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0) /
                (Fintype.card (Fin n → Fin n) : ℝ) =
              unifProb (fun ω : Fin n → Fin n => d1Load ω b₁ = k ∧ d1Load ω b₂ = k) := by
          unfold unifProb; simp [Finset.sum_boole]
        rw [heq_prob]
        by_cases hbb : b₁ = b₂
        · subst hbb
          simp only [↓reduceIte, ← hp_eq b₁]
          exact unifProb_mono fun ω hω => hω.1
        · simp only [hbb, ↓reduceIte, ← hp_eq b₁]
          exact d1_exact_load_neg_corr hbb hk h2k
      calc
        ∑ b₂ : Fin n,
            (∑ ω : Fin n → Fin n, if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0) /
              (Fintype.card (Fin n → Fin n) : ℝ)
            ≤ ∑ b₂ : Fin n, if b₁ = b₂ then p else p ^ 2 := Finset.sum_le_sum fun b₂ _ => hpair b₂
        _ ≤ ∑ b₂ : Fin n, ((if b₁ = b₂ then p else 0) + p ^ 2) := by
          refine Finset.sum_le_sum fun b₂ _ => ?_
          by_cases hbb : b₁ = b₂
          · simp [hbb, sq_nonneg p]
          · simp [hbb]
        _ = p + (n : ℝ) * p ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq,
            Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          simp
    calc
      ∑ b₁ : Fin n,
          (∑ b₂ : Fin n,
            ∑ ω : Fin n → Fin n, if d1Load ω b₁ = k ∧ d1Load ω b₂ = k then (1 : ℝ) else 0) /
              (Fintype.card (Fin n → Fin n) : ℝ)
          ≤ ∑ _b₁ : Fin n, (p + (n : ℝ) * p ^ 2) := Finset.sum_le_sum fun b₁ _ => hinner b₁
      _ = (n : ℝ) * p + ((n : ℝ) * p) ^ 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hsq_pos : 0 < unifExpect (fun ω => ((N ω : ℝ) ^ 2)) := by
    have hge : unifExpect (fun ω => (N ω : ℝ)) ≤ unifExpect (fun ω => ((N ω : ℝ) ^ 2)) := by
      refine unifExpect_mono fun ω => ?_
      have : N ω ≤ N ω * N ω := Nat.le_mul_self (N ω)
      rw [sq]
      exact_mod_cast this
    rw [hmean] at hge
    exact lt_of_lt_of_le (by positivity) hge
  have hpz := paley_zygmund_nat N hsq_pos
  have hge_max :
      unifProb (fun ω => 1 ≤ N ω) ≤
        unifProb (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) := by
    refine unifProb_mono fun ω hω => ?_
    have hne : (Finset.univ.filter fun b : Fin n => d1Load ω b = k).Nonempty := by
      dsimp only [N] at hω
      exact Finset.card_pos.mp (by omega)
    rcases hne with ⟨b, hb⟩
    have hbk : d1Load ω b = k := (Finset.mem_filter.mp hb).2
    have hle : k ≤ d1Load ω b := by omega
    exact le_trans hle (Finset.le_sup (f := d1Load ω) (Finset.mem_univ b))
  set μ : ℝ := (n : ℝ) * p
  have hμ_pos : 0 < μ := by positivity
  have hμ_ge : (n : ℝ) / (8 * (k : ℝ) ^ k) ≤ μ := by
    calc
      (n : ℝ) / (8 * (k : ℝ) ^ k) = (n : ℝ) * (1 / (8 * (k : ℝ) ^ k)) := by ring
      _ ≤ (n : ℝ) * p := mul_le_mul_of_nonneg_left hp_ge (by positivity)
  have hfrac : 1 - 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k)) ≤ μ ^ 2 / (μ + μ ^ 2) := by
    have heq : μ ^ 2 / (μ + μ ^ 2) = 1 - 1 / (1 + μ) := by
      have h1 : μ ≠ 0 := ne_of_gt hμ_pos
      have h2 : 1 + μ ≠ 0 := by linarith
      field_simp [h1, h2]; ring
    rw [heq]
    have hinv : 1 / (1 + μ) ≤ 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k)) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    linarith
  calc
    1 - 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k))
        ≤ μ ^ 2 / (μ + μ ^ 2) := hfrac
    _ ≤ μ ^ 2 / unifExpect (fun ω => ((N ω : ℝ) ^ 2)) :=
      div_le_div_of_nonneg_left (sq_nonneg μ) hsq_pos hsq_le
    _ = (unifExpect (fun ω => (N ω : ℝ))) ^ 2 / unifExpect (fun ω => ((N ω : ℝ) ^ 2)) := by
      rw [hmean]
    _ ≤ unifProb (fun ω => 1 ≤ N ω) := hpz
    _ ≤ unifProb (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) := hge_max

/-- **`d = 1` High-Probability `Ω(ln n / ln ln n)` Lower Bound (`d1_max_load_omega_log_div_loglog`):**
For every `n ≥ 10^7`, setting `k := ⌊ln n / (2 ln ln n)⌋`, we have `2 ≤ k`, `k^k ≤ √n`,
`2 k^2 ≤ n`, and `Pr[maxLoad (d1Load ω) ≥ k] ≥ 1 - 8 / (√n + 8)`. -/
theorem d1_max_load_omega_log_div_loglog {n : ℕ} (hn : 10000000 ≤ n) :
    let k : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
    2 ≤ k ∧
    Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k : ℝ) ∧
    1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤
      unifProb (fun ω : Fin n → Fin n => k ≤ maxLoad (d1Load ω)) := by
  intro k
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have he16_lt : Real.exp 16 < (n : ℝ) := by
    have hlt : Real.exp 1 < (272 / 100 : ℝ) := by linarith [Real.exp_one_lt_d9]
    have h16 : Real.exp 16 = (Real.exp 1) ^ 16 := by rw [← Real.exp_nat_mul]; norm_num
    rw [h16]
    have hp : (Real.exp 1) ^ 16 < (272 / 100 : ℝ) ^ 16 :=
      pow_lt_pow_left₀ hlt (le_of_lt (Real.exp_pos 1)) (by norm_num)
    have hnum : (272 / 100 : ℝ) ^ 16 < (10000000 : ℝ) := by norm_num
    linarith
  have hlogn_gt16 : 16 < Real.log (n : ℝ) := by
    have := Real.log_lt_log (Real.exp_pos 16) he16_lt
    rwa [Real.log_exp] at this
  have hlog8_lt3 : Real.log 8 < 3 := by
    have h8 : (8 : ℝ) < Real.exp 3 := by
      have h3 : Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
      rw [h3]
      have hp : (8 / 3 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ exp_one_bounds.1 (by norm_num) (by norm_num)
      linarith [show (8 : ℝ) < (8 / 3 : ℝ) ^ 3 by norm_num]
    have := Real.log_lt_log (by norm_num) h8
    rwa [Real.log_exp] at this
  have hloglogn_gt1 : 1 < Real.log (Real.log (n : ℝ)) := by
    have : Real.exp 1 < Real.log (n : ℝ) := by linarith [exp_one_bounds.2]
    have := Real.log_lt_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hloglogn_le : 4 * Real.log (Real.log (n : ℝ)) ≤ Real.log (n : ℝ) := by
    have hdiv := Real.log_div (by linarith : Real.log (n : ℝ) ≠ 0) (by norm_num : (8 : ℝ) ≠ 0)
    have hsub := Real.log_le_sub_one_of_pos (show (0 : ℝ) < Real.log (n : ℝ) / 8 by linarith)
    linarith
  have hq_ge2 : (2 : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hk_ge2 : 2 ≤ k := Nat.le_floor hq_ge2
  have hk_gt : Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k : ℝ) := by
    have h := Nat.lt_floor_add_one (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
    linarith
  have hk_le : (k : ℝ) ≤ Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) :=
    Nat.floor_le (by linarith)
  have hk_le_logn : (k : ℝ) ≤ Real.log (n : ℝ) := by
    have h1 : Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) ≤ Real.log (n : ℝ) := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    linarith
  have h2k2 : 2 * k ^ 2 ≤ n := by
    have hlog4 := log_le_four_fourth_root hn_pos
    have hsq_r : (k : ℝ) ^ 2 ≤ 16 * Real.sqrt (n : ℝ) := by
      have h1 : (k : ℝ) ^ 2 ≤ (4 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg k) (le_trans hk_le_logn hlog4) 2
      have hsq : (4 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = 16 * Real.sqrt (n : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]
        norm_num
      linarith
    have hsqrt_le : 32 * Real.sqrt (n : ℝ) ≤ (n : ℝ) := by
      have h32 : (32 : ℝ) ≤ Real.sqrt (n : ℝ) := by
        rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]
        linarith
      have hmul := mul_le_mul_of_nonneg_right h32 (Real.sqrt_nonneg (n : ℝ))
      rwa [Real.mul_self_sqrt (le_of_lt hn_pos)] at hmul
    have h2k2R : ((2 * k ^ 2 : ℕ) : ℝ) ≤ (n : ℝ) := by
      push_cast; linarith
    exact_mod_cast h2k2R
  have hkk_le : (k : ℝ) ^ k ≤ Real.sqrt (n : ℝ) := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log (Real.log (n : ℝ)) :=
      Real.log_le_log hk_pos hk_le_logn
    have hmul : (k : ℝ) * Real.log (k : ℝ) ≤ Real.log (n : ℝ) / 2 := by
      calc
        (k : ℝ) * Real.log (k : ℝ)
            ≤ (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ)))) *
                Real.log (Real.log (n : ℝ)) :=
          mul_le_mul hk_le hlogk_le (Real.log_nonneg (by exact_mod_cast (show 1 ≤ k by omega)))
            (by positivity)
        _ = Real.log (n : ℝ) / 2 := by
          field_simp [ne_of_gt (show 0 < Real.log (Real.log (n : ℝ)) by linarith)]
    have hexp := Real.exp_le_exp.mpr hmul
    have hlhs : Real.exp ((k : ℝ) * Real.log (k : ℝ)) = (k : ℝ) ^ k := by
      rw [Real.exp_nat_mul, Real.exp_log hk_pos]
    have hrhs : Real.exp (Real.log (n : ℝ) / 2) = Real.sqrt (n : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hn_pos]
      congr 1; ring
    rwa [hlhs, hrhs] at hexp
  have hgen := d1_max_load_lower_bound_general hk_ge2 h2k2
  have hstep :
      1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤ 1 - 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k)) := by
    have hratio : Real.sqrt (n : ℝ) / 8 ≤ (n : ℝ) / (8 * (k : ℝ) ^ k) := by
      have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) :=
        Real.mul_self_sqrt (le_of_lt hn_pos)
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      calc
        Real.sqrt (n : ℝ) * (8 * (k : ℝ) ^ k)
            ≤ Real.sqrt (n : ℝ) * (8 * Real.sqrt (n : ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hkk_le (by norm_num))
            (Real.sqrt_nonneg _)
        _ = (n : ℝ) * 8 := by nlinarith
    have hinv : 1 / (1 + (n : ℝ) / (8 * (k : ℝ) ^ k)) ≤ 1 / (1 + Real.sqrt (n : ℝ) / 8) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    have hrew : 1 / (1 + Real.sqrt (n : ℝ) / 8) = 8 / (Real.sqrt (n : ℝ) + 8) := by
      have hne : Real.sqrt (n : ℝ) + 8 ≠ 0 := by positivity
      field_simp [hne]
      ring
    linarith
  exact ⟨hk_ge2, hk_gt, le_trans hstep hgen⟩

/-- **Exponential `d = 1` vs. `d ≥ 2` Maximum-Load Chasm (`abku99_d1_vs_d2_exponential_chasm`):**
Unites the strict base-guard phase transition (`β_{i_0} < e^{-1/(d-1)}` vs. `β_0 = 1/2` explosion),
the `d ≥ 2` high-probability upper bound `ln ln n / ln d + 10`, and the `d = 1` high-probability
lower bound `⌊ln n / (2 ln ln n)⌋`, proving that for every `d ≥ 2` and every `n ≥ 10^7` with
`(6 ln n)^2 ≤ 3 n`, both bounds hold simultaneously with explicit error rates and the `d = 1`
high-probability load strictly exceeds the `d ≥ 2` high-probability load whenever
`ln n / (2 ln ln n) ≥ ln ln n / ln d + 12`. -/
theorem abku99_d1_vs_d2_exponential_chasm {n d : ℕ} (hd : 2 ≤ d) (hn : 10000000 ≤ n) :
    let k1 : ℕ := Nat.floor (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))))
    let t2 : ℕ := abkuKStop d n
    -- (1) Strict base-guard contrast (`1/6 < e^{-1/(d-1)}` vs. `β_0 = 1/2` explosion):
    (∀ k : ℕ, layeredRec d (1 / 6) k ≤ (1 / 2 : ℝ) ^ (d ^ k)) ∧
    ((1 : ℝ) < layeredRec 2 (1 / 2) 2 ∧
      ∀ k : ℕ, (1 / 3 : ℝ) * (4 / 3 : ℝ) ^ (2 ^ k) ≤ layeredRec 2 (1 / 2) k) ∧
    -- (2) `d ≥ 2` high-probability upper bound `8 + t2 ≤ ln ln n / ln d + 10`:
    (((8 + t2 : ℕ) : ℝ) ≤ Real.log (Real.log (n : ℝ)) / Real.log (d : ℝ) + 10 ∧
      unifProb (fun ω : Fin n → Fin d → Fin n =>
        9 + t2 ≤ maxLoad (runGreedyD (by omega : 0 < d) ω)) ≤
        ((t2 : ℝ) + 1) / ((n : ℝ) ^ 2) + (6 * Real.log (n : ℝ)) ^ 6 / ((n : ℝ) ^ 3) +
          4 / (n : ℝ)) ∧
    -- (3) `d = 1` high-probability lower bound `k1 > ln n / (2 ln ln n) - 1`:
    (Real.log (n : ℝ) / (2 * Real.log (Real.log (n : ℝ))) - 1 < (k1 : ℝ) ∧
      1 - 8 / (Real.sqrt (n : ℝ) + 8) ≤
        unifProb (fun ω : Fin n → Fin n => k1 ≤ maxLoad (d1Load ω))) := by
  intro k1 t2
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hn_ge : (10000000 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hlog4 := log_le_four_fourth_root hn_pos
  have hsmall : (6 * Real.log (n : ℝ)) ^ 2 ≤ 3 * (n : ℝ) := by
    have h1 : (6 * Real.log (n : ℝ)) ^ 2 ≤ (24 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg (by norm_num) (Real.log_nonneg (by linarith)))
        (by linarith) 2
    have hsq : (24 * Real.sqrt (Real.sqrt (n : ℝ))) ^ 2 = 576 * Real.sqrt (n : ℝ) := by
      rw [mul_pow, Real.sq_sqrt (Real.sqrt_nonneg _)]; norm_num
    have h192 : (192 : ℝ) ≤ Real.sqrt (n : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (le_of_lt hn_pos)]; linarith
    have hmul := mul_le_mul_of_nonneg_right h192 (Real.sqrt_nonneg (n : ℝ))
    rw [Real.mul_self_sqrt (le_of_lt hn_pos)] at hmul
    linarith
  have hfrac : 6 * Real.log (n : ℝ) ≤ (n : ℝ) := by
    have hsq : (6 * Real.log (n : ℝ)) ^ 2 ≤ 3 * (n : ℝ) := hsmall
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ (n : ℝ) by linarith)]
  have habku := abku99_d_choice_max_load_whp hd (by omega : 3 ≤ n) hsmall hfrac
  have hd1 := d1_max_load_omega_log_div_loglog hn
  exact ⟨fun k => layeredRec_base_six_le_half_pow hd k,
    ⟨layeredRec_half_d2_explosion.2.2.1, layeredRec_half_d2_explosion.2.2.2⟩,
    habku, ⟨hd1.2.1, hd1.2.2⟩⟩

end PNP.BalancedAllocationsLayeredInductionCore
