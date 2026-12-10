/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.NisanZuckermanExtractorCore
import PNP.SchwartzZippelAndPITCore
import Mathlib.Data.Nat.Log

/-!
# `(n, p)`-Non-Occurring Elements (`NOE`) & Randomized Oblivious `BP` Upper Bound (Yu–Zhan, ITCS 2024)

This module formalizes **Section 2** and **Section 3.1** (`Definition 1`, `Lemma 5`, `Lemma 6`,
and the randomized oblivious upper bound of `Theorem 2`) of Huacheng Yu and Wei Zhan,
*Randomized vs. Deterministic Separation in Time-Space Tradeoffs of Multi-Output Functions*,
ITCS 2024 (`https://doi.org/10.4230/LIPIcs.ITCS.2024.99`,
`https://arxiv.org/abs/2306.15817`, `https://eccc.weizmann.ac.il/report/2023/096/`).

Main contents:

1. **Multi-Output Problem `(n, p)-NOE` (`Section 1`):**
   - Defines `freq X c`, `occSet X`, `allFreqMultipleOf p X`, and `noeSet n p X : Finset (Fin n)`.
   - Proves `card_occSet_le_div` (`|occSet X| ≤ n / p`) and `card_noeSet_ge_of_mult`
     (`|noeSet n p X| ≥ n - n / p`) under the `mod p` multiplicity promise.

2. **Finite Layered-DAG `ObliviousMultiOutBP` & `1`-Way `RandObliviousMultiOutBP` (`Section 2`):**
   - Models deterministic oblivious multi-output branching programs directly as finite layered
     DAG transitions over `Fin (2 ^ S)` states and `T` query layers with edge output sets
     (zero Turing-machine tape simulation).
   - Models `1`-way randomized oblivious branching programs via independent per-layer finite
     `Dist` coin tapes (`piDist`) and proves `probEvent_piDist_forall` for exact coordinatewise
     product factorization across independent layers.

3. **Reed–Muller `ZMod p` Linear Sketch (`Lemma 5`, `Section 3`):**
   - Constructs the base-`d` (`d = Nat.sqrt p`, `m = Nat.clog d n`) multivariate monomial sketch
     over `ZMod p` and proves zero false rejections when `∀ c, p ∣ freq X c` plus error bound
     `≤ m * (d - 1) / p ≤ 1 / 2` via `SchwartzZippelAndPITCore.schwartz_zippel_zero_count_le`
     under the explicit guard `m * d ≤ p / 2` (and proves `lemma5_threshold_of_ge_97` showing
     `m * d ≤ p / 2` holds unconditionally for all `p ≥ 97` at `n = p ^ 2`).

4. **Oblivious Coordinate Sampler & Combined `RandOBP` Upper Bound (`Lemma 6`, `Section 4`):**
   - Implements the repaired **`n / p + 1` rounds** oblivious sampler (avoiding the off-by-one
     drop of trailing elements `{c_{n/p} + 1 .. n}` when `X` has `n / p` occurring values)
     with exact rational union bound `(n / p + 1) * (n / p) * (1 - p / n) ^ r ≤ 1 / n`.
   - Composes `K = Nat.clog 2 n` independent passes of `Lemma 5` and `n / p + 1` rounds of
     `Lemma 6` into a single `1`-way `RandObliviousMultiOutBP` achieving space
     `S ≤ 8 * Nat.clog 2 n`, time `T ≤ 13 * max 1 (n / p ^ 2) * n * (Nat.clog 2 n + 1)`, and
     error probability `≤ 2 / n` on every input `X : Fin n → Fin n` (specializing to
     `O(n log n)` time at `n = p ^ 2`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.YZ24NOERandomizedOBPCore

open scoped BigOperators
open PNP.NisanZuckermanExtractorCore
open PNP.SchwartzZippelPIT

/-! ## Section 1: Problem `(n, p)-NOE` (`Definition 1`) -/

section ProblemNOE

/-- Frequency of element `c : Fin n` in input tuple `X : Fin n → Fin n`. -/
def freq {n : Nat} (X : Fin n → Fin n) (c : Fin n) : Nat :=
  (Finset.univ.filter fun i : Fin n => X i = c).card

/-- Sum of frequencies across all domain elements equals `n`. -/
theorem sum_freq_eq {n : Nat} (X : Fin n → Fin n) :
    ∑ c : Fin n, freq X c = n := by
  have h := Finset.card_eq_sum_card_fiberwise (f := X)
    (s := (Finset.univ : Finset (Fin n))) (t := (Finset.univ : Finset (Fin n)))
    (fun i _ => Finset.mem_univ (X i))
  simpa [freq] using h.symm

/-- Set of elements `c : Fin n` occurring at least once in `X`. -/
def occSet {n : Nat} (X : Fin n → Fin n) : Finset (Fin n) :=
  Finset.univ.filter fun c : Fin n => freq X c ≠ 0

/-- Membership in `occSet X` is equivalent to nonzero frequency. -/
@[simp] theorem mem_occSet_iff {n : Nat} (X : Fin n → Fin n) (c : Fin n) :
    c ∈ occSet X ↔ freq X c ≠ 0 := by
  simp [occSet]

/-- Existence of a witness coordinate `i` iff `c ∈ occSet X`. -/
theorem mem_occSet_iff_exists {n : Nat} (X : Fin n → Fin n) (c : Fin n) :
    c ∈ occSet X ↔ ∃ i : Fin n, X i = c := by
  simp [occSet, freq, Finset.card_ne_zero, Finset.filter_nonempty_iff]

/-- Multiplicity promise: every `c : Fin n` occurs a multiple of `p` times in `X`. -/
def allFreqMultipleOf {n : Nat} (p : Nat) (X : Fin n → Fin n) : Prop :=
  ∀ c : Fin n, p ∣ freq X c

/-- Computable decidability instance for `allFreqMultipleOf p X`. -/
instance instDecidableAllFreqMultipleOf {n : Nat} (p : Nat) (X : Fin n → Fin n) :
    Decidable (allFreqMultipleOf p X) :=
  Fintype.decidableForallFintype

/-- Total multi-output function `(n, p)-NOE`: outputs all non-occurring elements when every
element occurs a multiple of `p` times, and `∅` otherwise. -/
def noeSet (n p : Nat) (X : Fin n → Fin n) : Finset (Fin n) :=
  if allFreqMultipleOf p X then Finset.univ.filter (fun c : Fin n => freq X c = 0) else ∅

/-- Membership in `noeSet n p X` under the multiplicity promise. -/
theorem mem_noeSet_iff_of_mult {n p : Nat} {X : Fin n → Fin n}
    (hmult : allFreqMultipleOf p X) (c : Fin n) :
    c ∈ noeSet n p X ↔ freq X c = 0 := by
  simp [noeSet, hmult]

/-- If every occurring element appears at least `p` times (`p > 0`), then `|occSet X| ≤ n / p`. -/
theorem card_occSet_le_div {n p : Nat} (hp : 0 < p) (X : Fin n → Fin n)
    (hocc : ∀ c : Fin n, freq X c = 0 ∨ p ≤ freq X c) :
    (occSet X).card ≤ n / p := by
  refine (Nat.le_div_iff_mul_le hp).mpr ?_
  calc
    (occSet X).card * p
        = ∑ _c ∈ occSet X, p := by simp [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ c ∈ occSet X, freq X c := by
          refine Finset.sum_le_sum fun c hc => ?_
          rcases hocc c with hz | hge
          · exact absurd hz ((mem_occSet_iff X c).mp hc)
          · exact hge
    _ ≤ ∑ c : Fin n, freq X c :=
          Finset.sum_le_sum_of_subset (Finset.subset_univ (occSet X))
    _ = n := sum_freq_eq X

/-- Every input satisfying `allFreqMultipleOf p X` obeys `freq X c = 0 ∨ p ≤ freq X c`. -/
theorem freq_zero_or_ge_of_mult {n p : Nat} {X : Fin n → Fin n}
    (hmult : allFreqMultipleOf p X) (c : Fin n) :
    freq X c = 0 ∨ p ≤ freq X c := by
  by_cases hz : freq X c = 0
  · exact Or.inl hz
  · exact Or.inr (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) (hmult c))

/-- Under `allFreqMultipleOf p X` (`p > 0`), `|noeSet n p X| ≥ n - n / p`. -/
theorem card_noeSet_ge_of_mult {n p : Nat} (hp : 0 < p) (X : Fin n → Fin n)
    (hmult : allFreqMultipleOf p X) :
    n - n / p ≤ (noeSet n p X).card := by
  have hdisj : Disjoint (occSet X) (noeSet n p X) := by
    rw [Finset.disjoint_left]
    intro c hc hnoe
    rw [mem_occSet_iff] at hc
    rw [mem_noeSet_iff_of_mult hmult] at hnoe
    exact hc hnoe
  have hunion : occSet X ∪ noeSet n p X = Finset.univ := by
    ext c
    simp only [Finset.mem_union, Finset.mem_univ, iff_true, mem_occSet_iff,
      mem_noeSet_iff_of_mult hmult]
    exact ne_or_eq (freq X c) 0
  have hsum : (occSet X).card + (noeSet n p X).card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hocc := card_occSet_le_div hp X (freq_zero_or_ge_of_mult hmult)
  omega

end ProblemNOE

/-! ## Section 2: `ObliviousMultiOutBP` & `1`-Way `RandObliviousMultiOutBP` -/

section BranchingProgramModel

/-- Deterministic finite layered-DAG oblivious multi-output branching program over `n` inputs
in `D`, outputs in `Finset R`, `T` query layers, and width `2 ^ S` per layer. -/
structure ObliviousMultiOutBP (n : Nat) (D R : Type) [DecidableEq R] (T S : Nat) where
  -- Unique initial vertex at layer `0`.
  init : Fin (2 ^ S)
  -- Fixed input coordinate queried by every vertex in layer `t`.
  queryIdx : Fin T → Fin n
  -- Transition from layer `t`, state `u`, and queried input symbol `d` to layer `t + 1`.
  step : Fin T → Fin (2 ^ S) → D → Fin (2 ^ S)
  -- Output set emitted along edge `(t, u, d)`.
  out : Fin T → Fin (2 ^ S) → D → Finset R

/-- State reached after `len` steps when starting from state `u` at layer `a` on input `X`. -/
def stageStateFrom {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D)
    (a : Nat) (u : Fin (2 ^ S)) : Nat → Fin (2 ^ S)
  | 0 => u
  | k + 1 =>
      let t := a + k
      let prev := stageStateFrom bp X a u k
      if h : t < T then bp.step ⟨t, h⟩ prev (X (bp.queryIdx ⟨t, h⟩)) else prev

/-- Output elements accumulated during steps `[a, a + len)` starting from state `u` at step `a`. -/
def stageOutLen {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D)
    (a : Nat) (u : Fin (2 ^ S)) : Nat → Finset R
  | 0 => ∅
  | len + 1 =>
      let t := a + len
      let cur := stageStateFrom bp X a u len
      let edgeOut := if h : t < T then bp.out ⟨t, h⟩ cur (X (bp.queryIdx ⟨t, h⟩)) else ∅
      stageOutLen bp X a u len ∪ edgeOut

/-- State reached at step `t` starting from `bp.init` at step `0`. -/
def stateAt {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) (t : Nat) : Fin (2 ^ S) :=
  stageStateFrom bp X 0 bp.init t

/-- One-step recurrence for `stateAt`. -/
theorem stateAt_succ {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) (k : Nat) :
    stateAt bp X (k + 1) =
      if hk : k < T then bp.step ⟨k, hk⟩ (stateAt bp X k) (X (bp.queryIdx ⟨k, hk⟩))
      else stateAt bp X k := by
  unfold stateAt
  dsimp only [stageStateFrom]
  simp only [Nat.zero_add]

/-- One-step recurrence for `stageOutLen`. -/
theorem stageOutLen_succ {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) (a : Nat) (u : Fin (2 ^ S)) (k : Nat) :
    stageOutLen bp X a u (k + 1) =
      stageOutLen bp X a u k ∪
        if hk : a + k < T then
          bp.out ⟨a + k, hk⟩ (stageStateFrom bp X a u k) (X (bp.queryIdx ⟨a + k, hk⟩))
        else ∅ := rfl

/-- Constant `true` event always has probability `1`. -/
theorem probEvent_const_true {α : Type} [Fintype α] (D : Dist α) :
    probEvent D (fun _ => true) = 1 := by
  simp [probEvent, D.sum_one]

/-- Full output set of `bp` on input `X` across all `T` query layers. -/
def ObliviousMultiOutBP.eval {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) : Finset R :=
  stageOutLen bp X 0 bp.init T

/-- Shifting property for `stageStateFrom`. -/
theorem stageStateFrom_add {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D)
    (a : Nat) (u : Fin (2 ^ S)) (len₁ len₂ : Nat) :
    stageStateFrom bp X a u (len₁ + len₂) =
      stageStateFrom bp X (a + len₁) (stageStateFrom bp X a u len₁) len₂ := by
  induction len₂ with
  | zero => rfl
  | succ k ih =>
      rw [Nat.add_succ]
      dsimp only [stageStateFrom]
      rw [ih, Nat.add_assoc]

/-- Relating `stageStateFrom` starting at `stateAt bp X a` to `stateAt bp X (a + len)`. -/
theorem stageStateFrom_stateAt {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) (a len : Nat) :
    stageStateFrom bp X a (stateAt bp X a) len = stateAt bp X (a + len) := by
  unfold stateAt
  nth_rw 1 [← Nat.zero_add a]
  rw [← stageStateFrom_add]

/-- Splitting property for `stageOutLen`. -/
theorem stageOutLen_add {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D)
    (a : Nat) (u : Fin (2 ^ S)) (len₁ len₂ : Nat) :
    stageOutLen bp X a u (len₁ + len₂) =
      stageOutLen bp X a u len₁ ∪
        stageOutLen bp X (a + len₁) (stageStateFrom bp X a u len₁) len₂ := by
  induction len₂ with
  | zero => simp [stageOutLen]
  | succ k ih =>
      rw [Nat.add_succ]
      dsimp only [stageOutLen]
      rw [ih, stageStateFrom_add, Nat.add_assoc, Finset.union_assoc]

/-- Decomposition of `bp.eval X` into the `biUnion` over `l` contiguous stages of length `s`,
provided `T ≤ l * s`. -/
theorem eval_eq_biUnion_stages {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X : Fin n → D) (l s : Nat) (hcov : T ≤ l * s) :
    bp.eval X = Finset.univ.biUnion fun k : Fin l =>
      stageOutLen bp X (k.1 * s) (stateAt bp X (k.1 * s)) s := by
  have hprefix : ∀ q : Nat,
      stageOutLen bp X 0 bp.init (q * s) =
        (Finset.range q).biUnion fun k =>
          stageOutLen bp X (k * s) (stateAt bp X (k * s)) s := by
    intro q
    induction q with
    | zero => simp [stageOutLen]
    | succ q ih =>
        rw [Nat.succ_mul, stageOutLen_add, ih, Finset.range_add_one, Finset.biUnion_insert,
          Finset.union_comm, Nat.zero_add]
        rfl
  have hrem : ∀ a u m, (∀ k < m, T ≤ a + k) → stageOutLen bp X a u m = ∅ := by
    intro a u m hm
    induction m with
    | zero => rfl
    | succ m ih =>
        have h1 := ih (fun k hk => hm k (Nat.lt_succ_of_lt hk))
        have hnot : ¬ (a + m < T) := Nat.not_lt.mpr (hm m (Nat.lt_succ_self m))
        simp [stageOutLen, h1, hnot]
  have heq_len : stageOutLen bp X 0 bp.init (l * s) = bp.eval X := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hcov
    unfold ObliviousMultiOutBP.eval
    rw [hd, stageOutLen_add, Nat.zero_add,
      hrem T (stageStateFrom bp X 0 bp.init T) d (fun k _ => Nat.le_add_right T k),
      Finset.union_empty]
  rw [← heq_len, hprefix l]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, hk, hy⟩; exact ⟨⟨k, hk⟩, hy⟩
  · rintro ⟨k, hy⟩; exact ⟨k.1, k.isLt, hy⟩

/-- Outputs and reached state over `[a, a + len)` depend only on `X` at queried indices. -/
theorem stageState_and_out_congr {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X₁ X₂ : Fin n → D)
    (a len : Nat) (u : Fin (2 ^ S))
    (hagree : ∀ t (ht : t < T), a ≤ t → t < a + len →
      X₁ (bp.queryIdx ⟨t, ht⟩) = X₂ (bp.queryIdx ⟨t, ht⟩)) :
    stageStateFrom bp X₁ a u len = stageStateFrom bp X₂ a u len ∧
      stageOutLen bp X₁ a u len = stageOutLen bp X₂ a u len := by
  induction len with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
      have ih' := ih (fun t ht hlo hhi => hagree t ht hlo (Nat.lt_succ_of_lt hhi))
      constructor
      · dsimp only [stageStateFrom]
        by_cases ht : a + k < T
        · have hx := hagree (a + k) ht (Nat.le_add_right a k) (Nat.lt_succ_self _)
          simp only [ht, ↓reduceDIte, ih'.1, hx]
        · simp only [ht, ↓reduceDIte, ih'.1]
      · dsimp only [stageOutLen]
        rw [ih'.2, ih'.1]
        by_cases ht : a + k < T
        · have hx := hagree (a + k) ht (Nat.le_add_right a k) (Nat.lt_succ_self _)
          simp only [ht, ↓reduceDIte, hx]
        · simp only [ht, ↓reduceDIte]

/-- Output `bp.eval` depends only on `X` at the queried indices `bp.queryIdx t`. -/
theorem eval_congr_on_queries {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (bp : ObliviousMultiOutBP n D R T S) (X₁ X₂ : Fin n → D)
    (hagree : ∀ t : Fin T, X₁ (bp.queryIdx t) = X₂ (bp.queryIdx t)) :
    bp.eval X₁ = bp.eval X₂ :=
  (stageState_and_out_congr bp X₁ X₂ 0 T bp.init fun t ht _ _ => hagree ⟨t, ht⟩).2

/-- Independent product sum identity over `∀ t : Fin T, C t`. -/
theorem sum_univ_pi_prod :
    ∀ {T : Nat} {C : Fin T → Type} [∀ t, Fintype (C t)] (f : ∀ t : Fin T, C t → ℚ),
      (∑ ω : (∀ t : Fin T, C t), ∏ t : Fin T, f t (ω t)) = ∏ t : Fin T, ∑ c : C t, f t c
  | 0, _, _, _ => by
      simp only [Finset.univ_unique, Finset.sum_singleton, Finset.prod_empty, Fin.prod_univ_zero]
  | T + 1, C, _, f => by
      let e : (∀ t : Fin (T + 1), C t) ≃ C 0 × (∀ t : Fin T, C t.succ) :=
        { toFun := fun ω => (ω 0, fun t => ω t.succ)
          invFun := fun p => Fin.cases p.1 p.2
          left_inv := fun ω => by funext t; refine Fin.cases rfl (fun _ => rfl) t
          right_inv := fun ⟨c, g⟩ => by ext <;> rfl }
      rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
      have hbody : ∀ (c : C 0) (g : ∀ t : Fin T, C t.succ),
          (∏ t : Fin (T + 1), f t (e.symm (c, g) t)) =
            f 0 c * ∏ t : Fin T, f t.succ (g t) := by
        intro c g; rw [Fin.prod_univ_succ]; rfl
      simp_rw [hbody, ← Finset.mul_sum, ← Finset.sum_mul]
      rw [sum_univ_pi_prod (T := T) (C := fun t => C t.succ) (fun t => f t.succ), Fin.prod_univ_succ]

/-- Independent product probability distribution across `T` finite coin registers `C t`. -/
def piDist {T : Nat} {C : Fin T → Type} [∀ t, Fintype (C t)]
    (ds : ∀ t : Fin T, Dist (C t)) : Dist (∀ t : Fin T, C t) where
  p ω := ∏ t : Fin T, (ds t).p (ω t)
  nonneg ω := Finset.prod_nonneg fun t _ => (ds t).nonneg (ω t)
  sum_one := by
    rw [sum_univ_pi_prod]
    exact Finset.prod_eq_one fun t _ => (ds t).sum_one

/-- Event probability of a coordinatewise conjunction under `piDist` factors as the exact
product of per-coordinate event probabilities. -/
theorem probEvent_piDist_forall {T : Nat} {C : Fin T → Type} [∀ t, Fintype (C t)]
    (ds : ∀ t : Fin T, Dist (C t)) (P : ∀ t : Fin T, C t → Bool) :
    probEvent (piDist ds) (fun ω => decide (∀ t : Fin T, P t (ω t) = true)) =
      ∏ t : Fin T, probEvent (ds t) (P t) := by
  unfold probEvent piDist
  have hterm : ∀ ω : (∀ t : Fin T, C t),
      (if decide (∀ t : Fin T, P t (ω t) = true) = true then
        ∏ t : Fin T, (ds t).p (ω t) else 0) =
      ∏ t : Fin T, (if P t (ω t) = true then (ds t).p (ω t) else 0) := by
    intro ω
    by_cases h : ∀ t : Fin T, P t (ω t) = true
    · simp only [decide_eq_true h, ↓reduceIte]
      refine (Finset.prod_congr rfl fun t _ => ?_).symm
      simp [h t]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      push Not at h
      obtain ⟨t₀, ht₀⟩ := h
      refine (Finset.prod_eq_zero (Finset.mem_univ t₀) ?_).symm
      simp [ht₀]
  simp_rw [hterm]
  exact sum_univ_pi_prod (fun t c => if P t c = true then (ds t).p c else 0)

/-- Projection of uniform distribution onto first coordinate of a product. -/
theorem probEvent_unifDist_prod_fst {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (E : α → Bool) :
    probEvent (unifDist (α × β)) (fun ab => E ab.1) = probEvent (unifDist α) E := by
  rw [← prodDist_unif]
  unfold probEvent
  rw [Fintype.sum_prod_type]
  calc
    ∑ a : α, ∑ b : β, (if E a = true then (prodDist (unifDist α) (unifDist β)).p (a, b) else 0)
        = ∑ a : α, if E a = true then (unifDist α).p a * ∑ _b : β, (unifDist β).p _b else 0 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            by_cases ha : E a = true
            · simp only [ha, ↓reduceIte, prodDist_apply, ← Finset.mul_sum]
            · simp only [ha, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ a : α, if E a = true then (unifDist α).p a else 0 := by
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [(unifDist β).sum_one, mul_one]

/-- Projection of uniform distribution onto second coordinate of a product. -/
theorem probEvent_unifDist_prod_snd {α β : Type} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (E : β → Bool) :
    probEvent (unifDist (α × β)) (fun ab => E ab.2) = probEvent (unifDist β) E := by
  rw [← prodDist_unif]
  unfold probEvent
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    ∑ b : β, ∑ a : α, (if E b = true then (prodDist (unifDist α) (unifDist β)).p (a, b) else 0)
        = ∑ b : β, if E b = true then (∑ _a : α, (unifDist α).p _a) * (unifDist β).p b else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hb : E b = true
            · simp only [hb, ↓reduceIte, prodDist_apply, ← Finset.sum_mul]
            · simp only [hb, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero]
    _ = ∑ b : β, if E b = true then (unifDist β).p b else 0 := by
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [(unifDist α).sum_one, one_mul]

/-- Transition table for one layer of an oblivious branching program. -/
structure LayerTrans (n : Nat) (D R : Type) (S : Nat) where
  -- Input coordinate queried by every vertex in this layer.
  queryIdx : Fin n
  -- Transition `(u, d) ↦ u'` to next layer.
  step : Fin (2 ^ S) → D → Fin (2 ^ S)
  -- Multi-output elements emitted along edge `(u, d)`.
  out : Fin (2 ^ S) → D → Finset R

/-- `1`-way randomized oblivious multi-output branching program: independent layerwise coin
distributions `coinDist t` determine the layer transition `(queryIdx, step, out)` at step `t`. -/
structure RandObliviousMultiOutBP (n : Nat) (D R : Type) [DecidableEq R] (T S : Nat) where
  -- Initial vertex at layer `0`.
  init : Fin (2 ^ S)
  -- Finite coin type per layer `t`.
  LayerCoin : Fin T → Type
  -- Fintype witnesses for each layer's coin space.
  coinFintype : ∀ t : Fin T, Fintype (LayerCoin t)
  -- Independent distribution for layer `t`'s coins (`1`-way access).
  coinDist : ∀ t : Fin T, Dist (LayerCoin t)
  -- Deterministic layer specification determined solely by layer `t`'s coin.
  layer : ∀ t : Fin T, LayerCoin t → LayerTrans n D R S

/-- Deterministic `ObliviousMultiOutBP` realized by fixing a coin tape `ω`. -/
def RandObliviousMultiOutBP.instantiate {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S)
    (ω : ∀ t : Fin T, rbp.LayerCoin t) : ObliviousMultiOutBP n D R T S where
  init := rbp.init
  queryIdx t := (rbp.layer t (ω t)).queryIdx
  step t := (rbp.layer t (ω t)).step
  out t := (rbp.layer t (ω t)).out

/-- Initial vertex of an instantiated `RandObliviousMultiOutBP`. -/
theorem instantiate_init {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S) (ω : ∀ t : Fin T, rbp.LayerCoin t) :
    (rbp.instantiate ω).init = rbp.init := rfl

/-- Query index at step `t` of an instantiated `RandObliviousMultiOutBP`. -/
theorem instantiate_queryIdx {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S) (ω : ∀ t : Fin T, rbp.LayerCoin t)
    (t : Fin T) :
    (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := rfl

/-- Transition function at step `t` of an instantiated `RandObliviousMultiOutBP`. -/
theorem instantiate_step {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S) (ω : ∀ t : Fin T, rbp.LayerCoin t)
    (t : Fin T) :
    (rbp.instantiate ω).step t = (rbp.layer t (ω t)).step := rfl

/-- Edge output set at step `t` of an instantiated `RandObliviousMultiOutBP`. -/
theorem instantiate_out {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S) (ω : ∀ t : Fin T, rbp.LayerCoin t)
    (t : Fin T) :
    (rbp.instantiate ω).out t = (rbp.layer t (ω t)).out := rfl

/-- Error probability of `rbp` on input `X` against target output set `target`. -/
def RandObliviousMultiOutBP.errProb {n : Nat} {D R : Type} [DecidableEq R] {T S : Nat}
    (rbp : RandObliviousMultiOutBP n D R T S) (X : Fin n → D) (target : Finset R) : ℚ :=
  letI := rbp.coinFintype
  probEvent (piDist rbp.coinDist) fun ω => decide ((rbp.instantiate ω).eval X ≠ target)

/-- Finite union bound over a `Finset ι` for `probEvent`. -/
theorem probEvent_exists_le_sum {α ι : Type} [Fintype α] [DecidableEq ι]
    (D : Dist α) (I : Finset ι) (E : ι → α → Bool) :
    probEvent D (fun ω => decide (∃ i ∈ I, E i ω = true)) ≤ ∑ i ∈ I, probEvent D (E i) := by
  unfold probEvent
  have hpt : ∀ ω : α,
      (if decide (∃ i ∈ I, E i ω = true) = true then D.p ω else 0) ≤
        ∑ i ∈ I, (if E i ω = true then D.p ω else 0) := by
    intro ω
    by_cases h : ∃ i ∈ I, E i ω = true
    · obtain ⟨i₀, hi₀, he₀⟩ := h
      have hex : (∃ i ∈ I, E i ω = true) := ⟨i₀, hi₀, he₀⟩
      simp only [decide_eq_true hex, ↓reduceIte]
      have heq : D.p ω = if E i₀ ω = true then D.p ω else 0 := by simp [he₀]
      nth_rw 1 [heq]
      exact Finset.single_le_sum (f := fun i => if E i ω = true then D.p ω else 0)
        (fun i _ => by by_cases hi : E i ω = true <;> simp [hi, D.nonneg ω]) hi₀
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      exact Finset.sum_nonneg fun i _ => by by_cases hi : E i ω = true <;> simp [hi, D.nonneg ω]
  calc
    ∑ ω : α, (if decide (∃ i ∈ I, E i ω = true) = true then D.p ω else 0)
        ≤ ∑ ω : α, ∑ i ∈ I, (if E i ω = true then D.p ω else 0) := Finset.sum_le_sum fun ω _ => hpt ω
    _ = ∑ i ∈ I, ∑ ω : α, (if E i ω = true then D.p ω else 0) := Finset.sum_comm

end BranchingProgramModel

/-! ## Section 3: Base-`d` Reed–Muller `ZMod p` Linear Sketch (`Lemma 5`, `[E-YZ-2]`) -/

section Lemma5Sketch

/-- Base-`d` digit at position `j` of natural number `x`. -/
def baseDigit (d x j : Nat) : Nat := (x / d ^ j) % d

/-- Each base-`d` digit is strictly less than `d` when `0 < d`. -/
theorem baseDigit_lt {d : Nat} (hd : 0 < d) (x j : Nat) : baseDigit d x j < d :=
  Nat.mod_lt _ hd

/-- Injectivity of `m` base-`d` digits on numbers `< d ^ m`. -/
theorem baseDigit_inj {d : Nat} (hd : 0 < d) :
    ∀ {m x y : Nat}, x < d ^ m → y < d ^ m →
      (∀ j : Fin m, baseDigit d x j.1 = baseDigit d y j.1) → x = y
  | 0, x, y, hx, hy, _ => by simp only [Nat.pow_zero] at hx hy; omega
  | m + 1, x, y, hx, hy, h => by
      have h0 : x % d = y % d := by simpa [baseDigit] using h 0
      have htail : ∀ j : Fin m, baseDigit d (x / d) j.1 = baseDigit d (y / d) j.1 := by
        intro j
        simpa [baseDigit, Nat.div_div_eq_div_mul, Nat.pow_succ'] using h j.succ
      have hpow : d ^ (m + 1) = d * d ^ m := Nat.pow_succ'
      have hx' : x / d < d ^ m := Nat.div_lt_of_lt_mul (hpow ▸ hx)
      have hy' : y / d < d ^ m := Nat.div_lt_of_lt_mul (hpow ▸ hy)
      have hdiv : x / d = y / d := baseDigit_inj hd hx' hy' htail
      have hxsplit := Nat.div_add_mod x d
      have hysplit := Nat.div_add_mod y d
      rw [← hxsplit, ← hysplit, h0, hdiv]

/-- Exponent vector `(Fin m →₀ Nat)` encoding base-`d` digits of `c : Nat`. -/
noncomputable def coordExp (d m c : Nat) : Fin m →₀ Nat :=
  Finsupp.equivFunOnFinite.symm fun j : Fin m => baseDigit d c j.1

/-- Evaluation of `coordExp d m c` at coordinate `j`. -/
@[simp] theorem coordExp_apply (d m c : Nat) (j : Fin m) :
    coordExp d m c j = baseDigit d c j.1 :=
  rfl

/-- `coordExp d m` is injective on `Fin n` whenever `0 < d` and `n ≤ d ^ m`. -/
theorem coordExp_inj {n d m : Nat} (hd : 0 < d) (hm : n ≤ d ^ m) :
    Function.Injective (fun c : Fin n => coordExp d m c.1) := by
  intro c₁ c₂ heq
  apply Fin.ext
  apply baseDigit_inj hd (lt_of_lt_of_le c₁.isLt hm) (lt_of_lt_of_le c₂.isLt hm)
  intro j
  exact congrArg (fun f : Fin m →₀ Nat => f j) heq

/-- Total exponent sum of `coordExp d m c` is at most `m * (d - 1)` when `0 < d`. -/
theorem coordExp_sum_le {d m : Nat} (hd : 0 < d) (c : Nat) :
    (coordExp d m c).sum (fun _ e => e) ≤ m * (d - 1) := by
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc
    ∑ j : Fin m, coordExp d m c j
        ≤ ∑ _j : Fin m, (d - 1) :=
          Finset.sum_le_sum fun j _ => Nat.le_pred_of_lt (baseDigit_lt hd c j.1)
    _ = m * (d - 1) := by simp [Finset.sum_const, nsmul_eq_mul]

/-- Computable monomial evaluation `∏ j, β j ^ baseDigit d c.1 j.1` over `ZMod p`. -/
def evalMonomial {n : Nat} (p d m : Nat) (β : Fin m → ZMod p) (c : Fin n) : ZMod p :=
  ∏ j : Fin m, β j ^ baseDigit d c.1 j.1

/-- Reed–Muller monomial in `MvPolynomial (Fin m) (ZMod p)` for coordinate `c`. -/
noncomputable def monomOfCoord (p d m c : Nat) : MvPolynomial (Fin m) (ZMod p) :=
  MvPolynomial.monomial (coordExp d m c) (1 : ZMod p)

/-- Evaluation of `monomOfCoord` matches computable `evalMonomial`. -/
theorem eval_monomOfCoord {n : Nat} (p d m : Nat) (β : Fin m → ZMod p) (c : Fin n) :
    MvPolynomial.eval β (monomOfCoord p d m c.1) = evalMonomial p d m β c := by
  unfold monomOfCoord evalMonomial
  rw [MvPolynomial.eval_monomial, one_mul, Finsupp.prod_fintype _ _ (fun _ => by simp)]
  rfl

/-- Frequency linear-sketch polynomial `∑ c, (freq X c : ZMod p) • monomOfCoord p d m c.1`. -/
noncomputable def sketchPoly (n p d m : Nat) (X : Fin n → Fin n) :
    MvPolynomial (Fin m) (ZMod p) :=
  ∑ c : Fin n, ((freq X c : Nat) : ZMod p) • monomOfCoord p d m c.1

/-- Evaluating `sketchPoly` at `β` equals the single-pass stream sum `∑ i, evalMonomial β (X i)`. -/
theorem eval_sketchPoly_eq_sum_X {n p d m : Nat} (X : Fin n → Fin n) (β : Fin m → ZMod p) :
    MvPolynomial.eval β (sketchPoly n p d m X) =
      ∑ i : Fin n, evalMonomial p d m β (X i) := by
  unfold sketchPoly
  rw [map_sum]
  have hfreq : ∀ c : Fin n,
      MvPolynomial.eval β (((freq X c : Nat) : ZMod p) • monomOfCoord p d m c.1) =
        ∑ i : Fin n, (if X i = c then evalMonomial p d m β (X i) else 0) := by
    intro c
    rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C, eval_monomOfCoord]
    have hsum : (∑ i : Fin n, if X i = c then evalMonomial p d m β (X i) else 0) =
        ∑ i : Fin n, if X i = c then evalMonomial p d m β c else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs with h
      · rw [h]
      · rfl
    rw [hsum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rfl
  simp_rw [hfreq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Finset.sum_ite_eq']

/-- Total degree of `sketchPoly` is at most `m * (d - 1)`. -/
theorem sketchPoly_totalDegree_le {n p d m : Nat} (hd : 0 < d) (X : Fin n → Fin n) :
    (sketchPoly n p d m X).totalDegree ≤ m * (d - 1) := by
  unfold sketchPoly
  refine le_trans (MvPolynomial.totalDegree_finsetSum _ _) ?_
  refine Finset.sup_le fun c _ => ?_
  refine le_trans (MvPolynomial.totalDegree_smul_le _ _) ?_
  unfold monomOfCoord
  by_cases h1 : (1 : ZMod p) = 0
  · simp [h1]
  · rw [MvPolynomial.totalDegree_monomial _ h1]
    exact coordExp_sum_le hd c.1

/-- Under `allFreqMultipleOf p X`, `sketchPoly` is identically the zero polynomial. -/
theorem sketchPoly_eq_zero_of_mult {n p d m : Nat} {X : Fin n → Fin n}
    (hmult : allFreqMultipleOf p X) :
    sketchPoly n p d m X = 0 := by
  unfold sketchPoly
  refine Finset.sum_eq_zero fun c _ => ?_
  have hz : ((freq X c : Nat) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (freq X c) p).mpr (hmult c)
  simp [hz]

/-- When `¬ allFreqMultipleOf p X` (with `0 < d`, `n ≤ d ^ m`), `sketchPoly` is nonzero. -/
theorem sketchPoly_ne_zero_of_not_mult {n p d m : Nat} (hd : 0 < d) (hm : n ≤ d ^ m)
    {X : Fin n → Fin n} (hnot : ¬ allFreqMultipleOf p X) :
    sketchPoly n p d m X ≠ 0 := by
  unfold allFreqMultipleOf at hnot
  push Not at hnot
  obtain ⟨c₀, hc₀⟩ := hnot
  intro hzero
  have hcoeff : (sketchPoly n p d m X).coeff (coordExp d m c₀.1) = ((freq X c₀ : Nat) : ZMod p) := by
    unfold sketchPoly monomOfCoord
    rw [MvPolynomial.coeff_sum]
    have hterm : ∀ c : Fin n,
        (((freq X c : Nat) : ZMod p) • MvPolynomial.monomial (coordExp d m c.1) (1 : ZMod p)).coeff
          (coordExp d m c₀.1) = if c = c₀ then ((freq X c : Nat) : ZMod p) else 0 := by
      intro c
      rw [MvPolynomial.coeff_smul, smul_eq_mul, MvPolynomial.coeff_monomial]
      by_cases hc : c = c₀
      · subst hc; simp
      · have hne : coordExp d m c.1 ≠ coordExp d m c₀.1 :=
          fun heq => hc (coordExp_inj hd hm heq)
        simp [hne, hc]
    simp_rw [hterm]
    simp
  rw [hzero, AddMonoidAlgebra.coeff_zero] at hcoeff
  exact hc₀ ((ZMod.natCast_eq_zero_iff (freq X c₀) p).mp hcoeff.symm)

/-- **Lemma 5 (Reed–Muller Linear-Sketch Error Bound over `ZMod p`):**
For prime `p` (`[Fact p.Prime]`), `1 < n`, `d = Nat.sqrt p` (`2 ≤ d`), and `m = Nat.clog d n`:
- If `allFreqMultipleOf p X`, the sketch evaluates to `0` for every `β : Fin m → ZMod p`.
- Otherwise, `probEvent (unifDist (Fin m → ZMod p)) (fun β => decide (∑ i, evalMonomial β (X i) = 0))
  ≤ (m * (d - 1) : ℚ) / p` (which is `≤ 1 / 2` whenever `m * d ≤ p / 2`). -/
theorem lemma5_sketch_error_bound {n p : Nat} [Fact p.Prime] (hn : 1 < n)
    (hd : 2 ≤ Nat.sqrt p) (X : Fin n → Fin n) :
    let d := Nat.sqrt p
    let m := Nat.clog d n
    (allFreqMultipleOf p X →
      ∀ β : Fin m → ZMod p, ∑ i : Fin n, evalMonomial p d m β (X i) = 0) ∧
    (¬ allFreqMultipleOf p X →
      probEvent (unifDist (Fin m → ZMod p))
        (fun β => decide (∑ i : Fin n, evalMonomial p d m β (X i) = 0)) ≤
        ((m * (d - 1) : Nat) : ℚ) / (p : ℚ)) := by
  intro d m
  have hp : Nat.Prime p := Fact.out
  have hd_pos : 0 < d := lt_of_lt_of_le (by decide) hd
  have hm_ge : 1 ≤ m := Nat.clog_pos hd hn
  have hm_pow : n ≤ d ^ m := Nat.le_pow_clog hd n
  constructor
  · intro hmult β
    rw [← eval_sketchPoly_eq_sum_X]
    rw [sketchPoly_eq_zero_of_mult hmult, map_zero]
  · intro hnot
    have hP_ne : sketchPoly n p d m X ≠ 0 := sketchPoly_ne_zero_of_not_mult hd_pos hm_pow hnot
    have hsz := schwartz_zippel_zero_count_le (sketchPoly n p d m X) hP_ne
      (Finset.univ : Finset (ZMod p))
    have hdeg := sketchPoly_totalDegree_le (n := n) (p := p) (m := m) hd_pos X
    have hzero_le : (gridZeros (sketchPoly n p d m X) (Finset.univ : Finset (ZMod p))).card ≤
        (m * (d - 1)) * p ^ (m - 1) := by
      refine le_trans hsz ?_
      rw [Finset.card_univ, ZMod.card p]
      exact Nat.mul_le_mul_right _ hdeg
    have hcard_eq :
        ((Finset.univ : Finset (Fin m → ZMod p)).filter
          fun β => ∑ i : Fin n, evalMonomial p d m β (X i) = 0).card =
        (gridZeros (sketchPoly n p d m X) (Finset.univ : Finset (ZMod p))).card := by
      congr 1
      ext β
      simp [mem_gridZeros, eval_sketchPoly_eq_sum_X]
    have hprob_eq :
        probEvent (unifDist (Fin m → ZMod p))
          (fun β => decide (∑ i : Fin n, evalMonomial p d m β (X i) = 0)) =
        (((Finset.univ : Finset (Fin m → ZMod p)).filter
          fun β => ∑ i : Fin n, evalMonomial p d m β (X i) = 0).card : ℚ) /
          ((p ^ m : Nat) : ℚ) := by
      unfold probEvent
      simp only [unifDist_apply, Fintype.card_fun, ZMod.card p, Fintype.card_fin]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter fun β : Fin m → ZMod p =>
          decide (∑ i : Fin n, evalMonomial p d m β (X i) = 0) = true) =
          (Finset.univ.filter fun β : Fin m → ZMod p =>
            ∑ i : Fin n, evalMonomial p d m β (X i) = 0) := by
        ext β; simp
      rw [hfilt, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [hprob_eq, hcard_eq]
    have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp.pos
    have hpm_eq : p ^ m = p * p ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_ge]
      rw [Nat.pow_succ']
    rw [div_le_div_iff₀ (by exact_mod_cast Nat.pow_pos hp.pos) hp_pos]
    calc
      ((gridZeros (sketchPoly n p d m X) (Finset.univ : Finset (ZMod p))).card : ℚ) * (p : ℚ)
          ≤ ((m * (d - 1) * p ^ (m - 1) : Nat) : ℚ) * (p : ℚ) := by
            exact_mod_cast Nat.mul_le_mul_right p hzero_le
      _ = ((m * (d - 1) : Nat) : ℚ) * ((p * p ^ (m - 1) : Nat) : ℚ) := by
            push_cast; ring
      _ = ((m * (d - 1) : Nat) : ℚ) * ((p ^ m : Nat) : ℚ) := by rw [hpm_eq]

/-- When `m * d ≤ p / 2`, the Lemma 5 failure bound `m * (d - 1) / p` is at most `1 / 2`. -/
theorem lemma5_error_le_half {p d m : Nat} (hp : 0 < p) (hm : m * d ≤ p / 2) :
    ((m * (d - 1) : Nat) : ℚ) / (p : ℚ) ≤ (1 / 2 : ℚ) := by
  have hp_pos : (0 : ℚ) < (p : ℚ) := by exact_mod_cast hp
  have h1 : m * (d - 1) ≤ m * d := Nat.mul_le_mul_left m (Nat.sub_le d 1)
  have h2 : 2 * (m * d) ≤ p := by omega
  have h3 : m * (d - 1) * 2 ≤ p := by
    rw [Nat.mul_comm _ 2]
    exact le_trans (Nat.mul_le_mul_left 2 h1) h2
  rw [div_le_div_iff₀ hp_pos (by norm_num)]
  exact_mod_cast (by simpa [one_mul] using h3)

/-- **`[E-YZ-2]` Universal Threshold (`p ≥ 97` at `n = p ^ 2`):**
For EVERY natural number `p ≥ 97`, taking `d = Nat.sqrt p` and `m = Nat.clog d (p ^ 2)` satisfies
`2 ≤ d` and `m * d ≤ p / 2` unconditionally. -/
theorem lemma5_threshold_of_ge_97 {p : Nat} (hp : 97 ≤ p) :
    2 ≤ Nat.sqrt p ∧ Nat.clog (Nat.sqrt p) (p ^ 2) * Nat.sqrt p ≤ p / 2 := by
  set d := Nat.sqrt p
  have hd9 : 9 ≤ d := Nat.le_sqrt.mpr (by omega)
  have hd2 : 2 ≤ d := le_trans (by decide) hd9
  have hlt : p < (d + 1) * (d + 1) := Nat.lt_succ_sqrt p
  have hle_sq : d * d ≤ p := Nat.sqrt_le p
  have hp_le : p ≤ d * d + 2 * d := by
    have : (d + 1) * (d + 1) = d * d + 2 * d + 1 := by ring
    omega
  have hp2_le_d5 : p ^ 2 ≤ d ^ 5 := by
    have h1 : p ^ 2 ≤ (d * d + 2 * d) ^ 2 := Nat.pow_le_pow_left hp_le 2
    have h2 : (d * d + 2 * d) ^ 2 = d ^ 4 + 4 * d ^ 3 + 4 * d ^ 2 := by ring
    have h3 : 4 * d ^ 3 + 4 * d ^ 2 ≤ 8 * d ^ 3 := by
      have : d ^ 2 ≤ d ^ 3 := Nat.pow_le_pow_right (by omega) (by decide)
      omega
    have h4 : 9 * d ^ 4 ≤ d ^ 5 := by
      rw [show d ^ 5 = d * d ^ 4 by ring]
      exact Nat.mul_le_mul_right (d ^ 4) hd9
    have h5 : 8 * d ^ 3 ≤ 8 * d ^ 4 :=
      Nat.mul_le_mul_left 8 (Nat.pow_le_pow_right (by omega) (by decide))
    omega
  have hm_le5 : Nat.clog d (p ^ 2) ≤ 5 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr hp2_le_d5
  refine ⟨hd2, ?_⟩
  by_cases hp100 : p < 100
  · have hd_eq9 : d = 9 := by
      have hup : d < 10 := by
        by_contra hge
        have : 100 ≤ d * d := by nlinarith
        omega
      omega
    have hmul : Nat.clog d (p ^ 2) * d ≤ 45 := by
      rw [hd_eq9] at hm_le5 ⊢
      omega
    omega
  · have hd10 : 10 ≤ d := Nat.le_sqrt.mpr (by omega)
    have hmul : Nat.clog d (p ^ 2) * d ≤ 5 * d := Nat.mul_le_mul_right d hm_le5
    have h10d : 10 * d ≤ d * d := Nat.mul_le_mul_right d hd10
    omega

/-- Computable encoding of a tuple `Fin m → Nat` (`< p`) into `Nat < p ^ m`. -/
def encodeNatTuple (p : Nat) : {m : Nat} → (Fin m → Nat) → Nat
  | 0, _ => 0
  | _ + 1, f => f 0 + p * encodeNatTuple p (Fin.tail f)

/-- Computable decoding from `Nat` back into `Fin m → Nat`. -/
def decodeNatTuple (p : Nat) : (m : Nat) → Nat → (Fin m → Nat)
  | 0, _ => Fin.elim0
  | m + 1, k => Fin.cons (k % p) (decodeNatTuple p m (k / p))

/-- `encodeNatTuple` lands strictly below `p ^ m` when all entries are `< p`. -/
theorem encodeNatTuple_lt {p : Nat} (hp : 0 < p) :
    ∀ {m : Nat} (f : Fin m → Nat), (∀ j, f j < p) → encodeNatTuple p f < p ^ m
  | 0, _, _ => by simp [encodeNatTuple]
  | m + 1, f, hf => by
      dsimp only [encodeNatTuple]
      have htail : encodeNatTuple p (Fin.tail f) < p ^ m :=
        encodeNatTuple_lt hp (Fin.tail f) (fun j => hf j.succ)
      have h0 : f 0 < p := hf 0
      have hmul : p * encodeNatTuple p (Fin.tail f) + p ≤ p * p ^ m := by
        rw [← Nat.mul_add_one]
        exact Nat.mul_le_mul_left p htail
      rw [Nat.pow_succ']
      omega

/-- `decodeNatTuple` is the exact left inverse of `encodeNatTuple` for entries `< p`. -/
theorem decodeNatTuple_encodeNatTuple {p : Nat} (hp : 0 < p) :
    ∀ {m : Nat} (f : Fin m → Nat), (∀ j, f j < p) →
      decodeNatTuple p m (encodeNatTuple p f) = f
  | 0, f, _ => by funext j; exact Fin.elim0 j
  | m + 1, f, hf => by
      dsimp only [encodeNatTuple, decodeNatTuple]
      have hmod : (f 0 + p * encodeNatTuple p (Fin.tail f)) % p = f 0 := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf 0)]
      have hdiv : (f 0 + p * encodeNatTuple p (Fin.tail f)) / p =
          encodeNatTuple p (Fin.tail f) := by
        rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (hf 0), Nat.zero_add]
      rw [hmod, hdiv, decodeNatTuple_encodeNatTuple hp (Fin.tail f) (fun j => hf j.succ)]
      exact Fin.cons_self_tail f

/-- Computable encoding of `(Fin m → ZMod p)` into `Nat < p ^ m`. -/
def encodeZModTuple {p m : Nat} (β : Fin m → ZMod p) : Nat :=
  encodeNatTuple p (fun j => (β j).val)

/-- Computable decoding from `Nat` into `Fin m → ZMod p`. -/
def decodeZModTuple (p m k : Nat) : Fin m → ZMod p :=
  fun j => ((decodeNatTuple p m k j : Nat) : ZMod p)

/-- `encodeZModTuple β < p ^ m` whenever `0 < p`. -/
theorem encodeZModTuple_lt {p m : Nat} (hp : 0 < p) (β : Fin m → ZMod p) :
    encodeZModTuple β < p ^ m := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  exact encodeNatTuple_lt hp _ (fun j => ZMod.val_lt (β j))

/-- `decodeZModTuple` recovers `β` from `encodeZModTuple β`. -/
theorem decodeZModTuple_encode {p m : Nat} (hp : 0 < p) (β : Fin m → ZMod p) :
    decodeZModTuple p m (encodeZModTuple β) = β := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hnat := decodeNatTuple_encodeNatTuple hp (fun j => (β j).val) (fun j => ZMod.val_lt (β j))
  funext j
  unfold decodeZModTuple encodeZModTuple
  rw [congrFun hnat j]
  exact ZMod.natCast_zmod_val (β j)

/-- Phase-1 state encoding `(okSoFar, β, acc)` into `Nat < 2 * p ^ (m + 1)`. -/
def encodePhase1 (p m : Nat) (ok : Bool) (β : Fin m → ZMod p) (acc : ZMod p) : Nat :=
  ((if ok then 1 else 0) * p + acc.val) * p ^ m + encodeZModTuple β

/-- Phase-1 state decoding from `u : Nat` back to `(okSoFar, β, acc)`. -/
def decodePhase1 (p m u : Nat) : Bool × (Fin m → ZMod p) × ZMod p :=
  let q := u / p ^ m
  (decide (q / p = 1), decodeZModTuple p m (u % p ^ m), ((q % p : Nat) : ZMod p))

/-- `encodePhase1` is strictly less than `2 * p ^ (m + 1)` when `0 < p`. -/
theorem encodePhase1_lt {p m : Nat} (hp : 0 < p) (ok : Bool)
    (β : Fin m → ZMod p) (acc : ZMod p) :
    encodePhase1 p m ok β acc < 2 * p ^ (m + 1) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hβ := encodeZModTuple_lt hp β
  have hacc : acc.val < p := ZMod.val_lt acc
  have hq : (if ok then 1 else 0) * p + acc.val < 2 * p := by
    cases ok <;> simp <;> omega
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp
  unfold encodePhase1
  rw [Nat.pow_succ']
  nlinarith

/-- `decodePhase1` recovers `(ok, β, acc)` from `encodePhase1 p m ok β acc`. -/
theorem decodePhase1_encode {p m : Nat} (hp : 0 < p) (ok : Bool)
    (β : Fin m → ZMod p) (acc : ZMod p) :
    decodePhase1 p m (encodePhase1 p m ok β acc) = (ok, β, acc) := by
  have : NeZero p := ⟨Nat.ne_of_gt hp⟩
  have hpm_pos : 0 < p ^ m := Nat.pow_pos hp
  have hβ := encodeZModTuple_lt hp β
  have hacc : acc.val < p := ZMod.val_lt acc
  let q0 := (if ok then 1 else 0) * p + acc.val
  have hdiv : (encodeZModTuple β + p ^ m * q0) / p ^ m = q0 := by
    rw [Nat.add_mul_div_left _ _ hpm_pos, Nat.div_eq_of_lt hβ, Nat.zero_add]
  have hmod : (encodeZModTuple β + p ^ m * q0) % p ^ m = encodeZModTuple β := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hβ]
  have hqdiv : (acc.val + p * (if ok then 1 else 0)) / p = if ok then 1 else 0 := by
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hacc, Nat.zero_add]
  have hqmod : (acc.val + p * (if ok then 1 else 0)) % p = acc.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hacc]
  have hdiv' : encodePhase1 p m ok β acc / p ^ m = q0 := by
    unfold encodePhase1
    rw [Nat.add_comm, Nat.mul_comm q0 (p ^ m)]
    exact hdiv
  have hmod' : encodePhase1 p m ok β acc % p ^ m = encodeZModTuple β := by
    unfold encodePhase1
    rw [Nat.add_comm, Nat.mul_comm q0 (p ^ m)]
    exact hmod
  have hqdiv' : q0 / p = if ok then 1 else 0 := by
    dsimp only [q0]
    rw [Nat.add_comm, Nat.mul_comm _ p]
    exact hqdiv
  have hqmod' : q0 % p = acc.val := by
    dsimp only [q0]
    rw [Nat.add_comm, Nat.mul_comm _ p]
    exact hqmod
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · show decide ((encodePhase1 p m ok β acc / p ^ m) / p = 1) = ok
    rw [hdiv', hqdiv']
    cases ok <;> simp
  · show decodeZModTuple p m (encodePhase1 p m ok β acc % p ^ m) = β
    rw [hmod', decodeZModTuple_encode hp β]
  · show (((encodePhase1 p m ok β acc / p ^ m) % p : Nat) : ZMod p) = acc
    rw [hdiv', hqmod', ZMod.natCast_zmod_val]

/-- Space bound for Phase 1 states: `2 * p ^ (Nat.clog (Nat.sqrt p) n + 1) ≤ n ^ 8` whenever
`1 < n`, `p ∣ n`, and `2 ≤ Nat.sqrt p`. -/
theorem phase1_states_le_pow8 {n p : Nat} (hn : 1 < n) (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n) :
    2 * p ^ (Nat.clog (Nat.sqrt p) n + 1) ≤ n ^ 8 := by
  set d := Nat.sqrt p
  set m := Nat.clog d n
  have hlt : p < (d + 1) * (d + 1) := Nat.lt_succ_sqrt p
  have hp_le_2d2 : p ≤ 2 * (d * d) := by
    by_cases hd2 : d = 2
    · rw [hd2] at hlt ⊢; omega
    · have hd3 : 3 ≤ d := by omega
      have h2d1 : 2 * d + 1 ≤ d * d := by nlinarith
      have hsq : (d + 1) * (d + 1) = d * d + (2 * d + 1) := by ring
      omega
  have hm_pos : 1 ≤ m := Nat.clog_pos hd hn
  have hdm1_lt : d ^ (m - 1) < n := by
    by_contra hle
    have hnot : n ≤ d ^ (m - 1) := Nat.not_lt.mp hle
    have hcl := (Nat.clog_le_iff_le_pow (by omega)).mpr hnot
    omega
  have hp_le_n : p ≤ n := Nat.le_of_dvd (by omega) hdiv
  have hd_le_p : d ≤ p := Nat.sqrt_le_self p
  have hdm_lt : d ^ m < n ^ 2 := by
    have hm_eq : d ^ m = d * d ^ (m - 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel hm_pos]
      rw [Nat.pow_succ']
    rw [hm_eq]
    calc
      d * d ^ (m - 1) ≤ p * d ^ (m - 1) := Nat.mul_le_mul_right _ hd_le_p
      _ ≤ n * d ^ (m - 1) := Nat.mul_le_mul_right _ hp_le_n
      _ < n * n := Nat.mul_lt_mul_of_pos_left hdm1_lt (by omega)
      _ = n ^ 2 := by ring
  have h2m_le_dm : 2 ^ m ≤ d ^ m := Nat.pow_le_pow_left hd m
  have hpm_le : p ^ m ≤ n ^ 6 := by
    calc
      p ^ m ≤ (2 * (d * d)) ^ m := Nat.pow_le_pow_left hp_le_2d2 m
      _ = 2 ^ m * (d ^ m * d ^ m) := by rw [Nat.mul_pow, Nat.mul_pow]
      _ = 2 ^ m * (d ^ m) ^ 2 := by ring
      _ ≤ d ^ m * (d ^ m) ^ 2 := Nat.mul_le_mul_right _ h2m_le_dm
      _ = (d ^ m) ^ 3 := by ring
      _ ≤ (n ^ 2) ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt hdm_lt) 3
      _ = n ^ 6 := by ring
  calc
    2 * p ^ (m + 1) = 2 * (p * p ^ m) := by rw [Nat.pow_succ']
    _ ≤ n * (n * n ^ 6) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul hp_le_n hpm_le)
    _ = n ^ 8 := by ring

/-- Canonical space bit-width `8 * Nat.clog 2 n` used by our `RandOBP` constructions. -/
abbrev noeSpaceBits (n : Nat) : Nat := 8 * Nat.clog 2 n

/-- Standalone `Lemma 5` `1`-pass randomized oblivious branching program over `n` steps:
uses uniform per-layer coins in `Fin (Nat.clog (Nat.sqrt p) n) → ZMod p` (drawing fresh coins
at layer `0` and ignoring coins thereafter), emitting `{0}` on the final step iff the sketch
evaluates to `0` (`accept`), else `∅`. -/
def lemma5OnePassOBP (n p : Nat) (hn : 1 < n) (hp : Nat.Prime p) (hd : 2 ≤ Nat.sqrt p)
    (hdiv : p ∣ n) :
    RandObliviousMultiOutBP n (Fin n) Nat n (noeSpaceBits n) :=
  let d := Nat.sqrt p
  let m := Nat.clog d n
  let S := noeSpaceBits n
  have hpow8 : 2 * p ^ (m + 1) ≤ n ^ 8 := phase1_states_le_pow8 hn hd hdiv
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hcap : 2 * p ^ (m + 1) ≤ 2 ^ S := by
    calc
      2 * p ^ (m + 1) ≤ n ^ 8 := hpow8
      _ ≤ (2 ^ Nat.clog 2 n) ^ 8 := Nat.pow_le_pow_left hn_pow 8
      _ = 2 ^ S := by
            show (2 ^ Nat.clog 2 n) ^ 8 = 2 ^ (8 * Nat.clog 2 n)
            rw [← Nat.pow_mul, Nat.mul_comm]
  haveI : NeZero p := ⟨hp.ne_zero⟩
  { init := ⟨0, Nat.two_pow_pos S⟩
    LayerCoin := fun _ => (Fin m → ZMod p)
    coinFintype := fun _ => inferInstance
    coinDist := fun _ => unifDist (Fin m → ZMod p)
    layer := fun t β =>
      if t.1 = 0 then
        { queryIdx := ⟨0, lt_trans Nat.zero_lt_one hn⟩
          step := fun _ x =>
            let acc1 := evalMonomial p d m β x
            ⟨encodePhase1 p m true β acc1, lt_of_lt_of_le (encodePhase1_lt hp.pos true β acc1) hcap⟩
          out := fun _ _ => ∅ }
      else
        { queryIdx := t
          step := fun u x =>
            let (_, β', acc) := decodePhase1 p m u.1
            let acc' := acc + evalMonomial p d m β' x
            ⟨encodePhase1 p m true β' acc',
              lt_of_lt_of_le (encodePhase1_lt hp.pos true β' acc') hcap⟩
          out := fun u x =>
            if t.1 + 1 = n then
              let (_, β', acc) := decodePhase1 p m u.1
              if acc + evalMonomial p d m β' x = 0 then {0} else ∅
            else ∅ } }

/-- Correctness and error bound for the standalone `Lemma 5` `1`-pass `RandObliviousMultiOutBP`:
accepts (`{0}`) with probability `1` when `allFreqMultipleOf p X`, and rejects (`∅`) with error
probability at most `1 / 2` otherwise (under `m * d ≤ p / 2`). -/
theorem lemma5_onePassOBP_soundness (n p : Nat) (hn : 1 < n) (hp : Nat.Prime p)
    (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n)
    (hm_le : Nat.clog (Nat.sqrt p) n * Nat.sqrt p ≤ p / 2) (X : Fin n → Fin n) :
    let rbp := lemma5OnePassOBP n p hn hp hd hdiv
    (allFreqMultipleOf p X → rbp.errProb X {0} = 0) ∧
    (¬ allFreqMultipleOf p X → rbp.errProb X ∅ ≤ (1 / 2 : ℚ)) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  dsimp only
  let rbp := lemma5OnePassOBP n p hn hp hd hdiv
  have hcap : 2 * p ^ (Nat.clog (Nat.sqrt p) n + 1) ≤ 2 ^ noeSpaceBits n := by
    have h1 := phase1_states_le_pow8 hn hd hdiv
    have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
    rw [← Nat.pow_mul, Nat.mul_comm] at h2
    exact le_trans h1 h2
  have htrace : ∀ (ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p))
      (k : Nat) (hk : 1 ≤ k) (hkn : k ≤ n),
      stateAt (rbp.instantiate ω) X k =
        let β : Fin (Nat.clog (Nat.sqrt p) n) → ZMod p := ω ⟨0, lt_trans Nat.zero_lt_one hn⟩
        ⟨encodePhase1 p (Nat.clog (Nat.sqrt p) n) true β
            (∑ i : Fin k, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
              (X ⟨i.1, lt_of_lt_of_le i.isLt hkn⟩)),
          lt_of_lt_of_le (encodePhase1_lt hp.pos true β _) hcap⟩ := by
    intro ω k hk hkn
    have hinst_step : ∀ t, (rbp.instantiate ω).step t = (rbp.layer t (ω t)).step := fun _ => rfl
    have hinst_q : ∀ t, (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := fun _ => rfl
    induction k with
    | zero => omega
    | succ k' ih =>
        by_cases hk0 : k' = 0
        · subst hk0
          have h0n : 0 < n := lt_trans Nat.zero_lt_one hn
          rw [stateAt_succ]
          simp only [h0n, ↓reduceDIte]
          rw [hinst_step, hinst_q]
          have h0st : stateAt (rbp.instantiate ω) X 0 = rbp.init := rfl
          rw [h0st]
          dsimp only [rbp, lemma5OnePassOBP]
          simp only [↓reduceIte]
          apply Fin.ext
          dsimp only
          congr 1
          rw [Fin.sum_univ_one]
          rfl
        · have hk1 : 1 ≤ k' := Nat.pos_of_ne_zero hk0
          have ih' := ih hk1 (Nat.le_of_succ_le hkn)
          have hkn' : k' < n := hkn
          rw [stateAt_succ]
          simp only [hkn', ↓reduceDIte]
          rw [hinst_step, hinst_q, ih']
          dsimp only [rbp, lemma5OnePassOBP]
          simp only [hk0, ↓reduceIte, decodePhase1_encode hp.pos]
          apply Fin.ext
          dsimp only
          congr 1
          rw [Fin.sum_univ_castSucc]
          rfl
  have heval : ∀ (ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)),
      let β : Fin (Nat.clog (Nat.sqrt p) n) → ZMod p := ω ⟨0, lt_trans Nat.zero_lt_one hn⟩
      (rbp.instantiate ω).eval X =
        if ∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0
        then {0} else ∅ := by
    intro ω
    let β : Fin (Nat.clog (Nat.sqrt p) n) → ZMod p := ω ⟨0, lt_trans Nat.zero_lt_one hn⟩
    have hinst_out : ∀ t, (rbp.instantiate ω).out t = (rbp.layer t (ω t)).out := fun _ => rfl
    have hinst_q : ∀ t, (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := fun _ => rfl
    have hsplit : ∀ m' : Nat, m' ≤ n - 1 →
        stageOutLen (rbp.instantiate ω) X 0 rbp.init m' = ∅ := by
      intro m' hm'
      induction m' with
      | zero => rfl
      | succ k ih =>
          have ih0 := ih (Nat.le_of_succ_le hm')
          rw [stageOutLen_succ, ih0, Finset.empty_union, Nat.zero_add]
          have hkn : k < n := by omega
          have hk_ne : k + 1 ≠ n := by omega
          simp only [hkn, ↓reduceDIte]
          rw [hinst_out, hinst_q]
          dsimp only [rbp, lemma5OnePassOBP]
          by_cases hk0 : k = 0
          · simp [hk0]
          · simp [hk0, hk_ne]
    unfold ObliviousMultiOutBP.eval
    have hn_eq : n = (n - 1) + 1 := (Nat.sub_add_cancel (le_of_lt hn)).symm
    change stageOutLen (rbp.instantiate ω) X 0 rbp.init n = _
    have hlen_st : stageOutLen (rbp.instantiate ω) X 0 rbp.init n =
        stageOutLen (rbp.instantiate ω) X 0 rbp.init ((n - 1) + 1) :=
      congrArg (stageOutLen (rbp.instantiate ω) X 0 rbp.init) hn_eq
    rw [hlen_st, stageOutLen_succ, hsplit (n - 1) (le_refl _), Finset.empty_union, Nat.zero_add]
    have hkn : n - 1 < n := Nat.sub_lt (by omega) Nat.zero_lt_one
    simp only [hkn, ↓reduceDIte]
    rw [hinst_out, hinst_q]
    have hst_prev : stageStateFrom (rbp.instantiate ω) X 0 rbp.init (n - 1) =
        stateAt (rbp.instantiate ω) X (n - 1) := rfl
    rw [hst_prev, htrace ω (n - 1) (by omega) (Nat.le_of_lt hkn)]
    have hn1_ne0 : n - 1 ≠ 0 := by omega
    have hn1_succ : n - 1 + 1 = n := Nat.sub_add_cancel (le_of_lt hn)
    dsimp only [rbp, lemma5OnePassOBP]
    simp only [hn1_ne0, ↓reduceIte, hn1_succ, decodePhase1_encode hp.pos]
    have hsum_eq :
        (∑ i : Fin (n - 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩)) +
          evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X ⟨n - 1, hkn⟩) =
        ∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) := by
      have hleft : (∑ i : Fin (n - 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X ⟨i.1, lt_of_lt_of_le i.isLt (Nat.le_of_lt hkn)⟩)) =
          ∑ i : Fin (n - 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ i.castSucc)) := by
        refine Finset.sum_congr rfl fun i _ => rfl
      have hright : evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X ⟨n - 1, hkn⟩) =
          evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ (Fin.last (n - 1)))) := rfl
      rw [hleft, hright]
      have hsucc : (∑ i : Fin (n - 1),
          evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ i.castSucc))) +
          evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ (Fin.last (n - 1)))) =
          ∑ i : Fin (n - 1 + 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ i)) :=
        (Fin.sum_univ_castSucc (fun i : Fin (n - 1 + 1) =>
          evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
            (X (Fin.cast hn1_succ i)))).symm
      rw [hsucc]
      exact Finset.sum_bijective (Fin.cast hn1_succ)
        ⟨fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.1) h),
         fun y => ⟨Fin.cast hn1_succ.symm y, Fin.ext rfl⟩⟩
        (fun _ => by simp) (fun _ _ => rfl)
    rw [hsum_eq]
  have hbound := lemma5_sketch_error_bound (n := n) (p := p) hn hd X
  constructor
  · intro hmult
    unfold RandObliviousMultiOutBP.errProb
    change probEvent (piDist (fun _ : Fin n => unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)))
      (fun ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) =>
        decide ((rbp.instantiate ω).eval X ≠ {0})) = 0
    have hconst : (fun ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) =>
        decide ((rbp.instantiate ω).eval X ≠ {0})) = fun _ => false := by
      funext ω
      rw [heval ω]
      have hz := hbound.1 hmult (ω ⟨0, lt_trans Nat.zero_lt_one hn⟩)
      simp [hz]
    have hzero : ∀ (E : (Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)) → Bool),
        E = (fun _ => false) →
          probEvent (piDist (fun _ : Fin n => unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p))) E = 0 := by
      intro E hE; rw [hE]; simp [probEvent]
    exact hzero _ hconst
  · intro hnot
    unfold RandObliviousMultiOutBP.errProb
    change probEvent (piDist (fun _ : Fin n => unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)))
      (fun ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) =>
        decide ((rbp.instantiate ω).eval X ≠ ∅)) ≤ (1 / 2 : ℚ)
    let P : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) → Bool := fun t β =>
      if t.1 = 0 then
        decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0)
      else true
    have hchar' : (fun ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) =>
        decide ((rbp.instantiate ω).eval X ≠ ∅)) =
        fun ω => decide (∀ t : Fin n, P t (ω t) = true) := by
      funext ω
      rw [heval ω]
      by_cases hz : ∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n)
          (ω ⟨0, lt_trans Nat.zero_lt_one hn⟩) (X i) = 0
      · have hne : ({0} : Finset Nat) ≠ ∅ := by simp
        simp only [hz, ↓reduceIte, hne, decide_true]
        symm
        refine decide_eq_true (fun t => ?_)
        dsimp only [P]
        by_cases ht : t.1 = 0
        · have hteq : t = ⟨0, lt_trans Nat.zero_lt_one hn⟩ := Fin.ext ht
          rw [hteq]; simp [hz]
        · simp [ht]
      · simp only [hz, ↓reduceIte, ne_eq, not_true_eq_false, decide_false]
        symm
        refine decide_eq_false (fun hall => ?_)
        have h0 := hall ⟨0, lt_trans Nat.zero_lt_one hn⟩
        dsimp only [P] at h0
        simp [hz] at h0
    have hcongr : probEvent (piDist (fun _ : Fin n => unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)))
        (fun ω : Fin n → (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) =>
          decide ((rbp.instantiate ω).eval X ≠ ∅)) =
        probEvent (piDist (fun _ : Fin n => unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)))
          (fun ω => decide (∀ t : Fin n, P t (ω t) = true)) := by
      rw [hchar']
    rw [hcongr, probEvent_piDist_forall]
    let h0_idx : Fin n := ⟨0, lt_trans Nat.zero_lt_one hn⟩
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ h0_idx)]
    have hrest : ∏ t ∈ Finset.univ.erase h0_idx,
        probEvent (unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)) (P t) = 1 := by
      refine Finset.prod_eq_one fun t ht => ?_
      have hne : t.1 ≠ 0 := fun hz => (Finset.mem_erase.mp ht).1 (Fin.ext hz)
      have hP1 : P t = fun _ => true := by funext c; dsimp only [P]; simp [hne]
      rw [hP1]
      rw [probEvent_const_true]
    rw [hrest, one_mul]
    have h0_eq : probEvent (unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p)) (P h0_idx) =
        probEvent (unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p))
          (fun β => decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0)) := by
      have hP0 : P h0_idx = fun β =>
          decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0) := by
        funext β; dsimp only [P, h0_idx]; simp
      rw [hP0]
    rw [h0_eq]
    exact le_trans (hbound.2 hnot) (lemma5_error_le_half hp.pos hm_le)

end Lemma5Sketch

/-! ## Section 4: Repaired `n / p + 1` Sampler (`Lemma 6`, `[E-YZ-1]`) & Combined `RandOBP` -/

section Lemma6AndCombinedUpperBound

/-- Phase-2 state encoding `(ok, nextT, cand)` into `Nat < 2 * (n + 1) ^ 2`. -/
def encodePhase2 (n : Nat) (ok : Bool) (nextT cand : Fin (n + 1)) : Nat :=
  ((if ok then 1 else 0) * (n + 1) + nextT.1) * (n + 1) + cand.1

/-- Phase-2 state decoding from `u : Nat` back to `(ok, nextT, cand)`. -/
def decodePhase2 (n u : Nat) : Bool × Fin (n + 1) × Fin (n + 1) :=
  let cand : Fin (n + 1) := ⟨u % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  let q := u / (n + 1)
  let nextT : Fin (n + 1) := ⟨q % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩
  (decide (q / (n + 1) = 1), nextT, cand)

/-- `encodePhase2` is strictly less than `2 * (n + 1) ^ 2`. -/
theorem encodePhase2_lt (n : Nat) (ok : Bool) (nextT cand : Fin (n + 1)) :
    encodePhase2 n ok nextT cand < 2 * (n + 1) ^ 2 := by
  have h1 : (if ok then 1 else 0) * (n + 1) + nextT.1 < 2 * (n + 1) := by
    cases ok <;> simp <;> omega
  have h2 := cand.isLt
  unfold encodePhase2
  rw [Nat.pow_two]
  nlinarith

/-- `decodePhase2` recovers `(ok, nextT, cand)` from `encodePhase2 n ok nextT cand`. -/
theorem decodePhase2_encode (n : Nat) (ok : Bool) (nextT cand : Fin (n + 1)) :
    decodePhase2 n (encodePhase2 n ok nextT cand) = (ok, nextT, cand) := by
  have hn1 : 0 < n + 1 := Nat.succ_pos n
  let q0 := (if ok then 1 else 0) * (n + 1) + nextT.1
  have hmod1 : encodePhase2 n ok nextT cand % (n + 1) = cand.1 := by
    unfold encodePhase2
    rw [Nat.add_comm, Nat.mul_comm q0 (n + 1), Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt cand.isLt]
  have hdiv1 : encodePhase2 n ok nextT cand / (n + 1) = q0 := by
    unfold encodePhase2
    rw [Nat.add_comm, Nat.mul_comm q0 (n + 1), Nat.add_mul_div_left _ _ hn1,
      Nat.div_eq_of_lt cand.isLt, Nat.zero_add]
  have hmod2 : q0 % (n + 1) = nextT.1 := by
    dsimp only [q0]
    rw [Nat.add_comm, Nat.mul_comm _ (n + 1), Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt nextT.isLt]
  have hdiv2 : q0 / (n + 1) = if ok then 1 else 0 := by
    dsimp only [q0]
    rw [Nat.add_comm, Nat.mul_comm _ (n + 1), Nat.add_mul_div_left _ _ hn1,
      Nat.div_eq_of_lt nextT.isLt, Nat.zero_add]
  refine Prod.ext ?_ (Prod.ext (Fin.ext ?_) (Fin.ext ?_))
  · show decide ((encodePhase2 n ok nextT cand / (n + 1)) / (n + 1) = 1) = ok
    rw [hdiv1, hdiv2]
    cases ok <;> simp
  · show (encodePhase2 n ok nextT cand / (n + 1)) % (n + 1) = nextT.1
    rw [hdiv1, hmod2]
  · show encodePhase2 n ok nextT cand % (n + 1) = cand.1
    exact hmod1

/-- Space bound for Phase 2 states: `2 * (n + 1) ^ 2 ≤ n ^ 8` whenever `1 < n`. -/
theorem phase2_states_le_pow8 {n : Nat} (hn : 1 < n) :
    2 * (n + 1) ^ 2 ≤ n ^ 8 := by
  have h1 : n + 1 ≤ 2 * n := by omega
  have h2 : 2 * (n + 1) ^ 2 ≤ 8 * n ^ 2 := by nlinarith
  have h3 : 8 ≤ n ^ 3 := by
    have : 2 ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hn 3
    omega
  have h4 : n ^ 5 ≤ n ^ 8 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    2 * (n + 1) ^ 2 ≤ 8 * n ^ 2 := h2
    _ ≤ n ^ 3 * n ^ 2 := Nat.mul_le_mul_right _ h3
    _ = n ^ 5 := by ring
    _ ≤ n ^ 8 := h4

/-- Minimum update inside a single scanning round of `Lemma 6`. -/
def roundStep (n : Nat) (nextT cand : Fin (n + 1)) (v : Fin n) : Fin (n + 1) :=
  if nextT.1 ≤ v.1 ∧ v.1 < cand.1 then ⟨v.1, Nat.lt_succ_of_lt v.isLt⟩ else cand

/-- Output elements strictly below `cand` starting from `nextT` at the end of a round. -/
def roundOut (n : Nat) (nextT cand : Fin (n + 1)) : Finset (Fin n) :=
  Finset.univ.filter fun y : Fin n => nextT.1 ≤ y.1 ∧ y.1 < cand.1

/-- Advancing `nextT` past `cand` after emitting `roundOut n nextT cand`. -/
def roundNextTarget (n : Nat) (cand : Fin (n + 1)) : Fin (n + 1) :=
  ⟨min n (cand.1 + 1), Nat.lt_succ_of_le (min_le_left n (cand.1 + 1))⟩

/-- Iterative `k`-step minimum accumulator along a sequence `seq : Nat → Fin n`. -/
def runRoundSteps (n : Nat) (nextT : Fin (n + 1)) (seq : Nat → Fin n) : Nat → Fin (n + 1)
  | 0 => ⟨n, Nat.lt_succ_self n⟩
  | k + 1 => roundStep n nextT (runRoundSteps n nextT seq k) (seq k)

/-- Specification of `runRoundSteps`: stays `≥ nextT`, minimizes over seen values `≥ nextT`, and
any value `< n` was hit by some step `< k`. -/
theorem runRoundSteps_spec (n : Nat) (nextT : Fin (n + 1)) (seq : Nat → Fin n) (k : Nat) :
    nextT.1 ≤ (runRoundSteps n nextT seq k).1 ∧
    (∀ s < k, nextT.1 ≤ (seq s).1 → (runRoundSteps n nextT seq k).1 ≤ (seq s).1) ∧
    ((runRoundSteps n nextT seq k).1 < n → ∃ s < k, (seq s).1 = (runRoundSteps n nextT seq k).1) := by
  induction k with
  | zero =>
      simp only [runRoundSteps]
      exact ⟨Nat.le_of_lt_succ nextT.isLt, fun s hs => absurd hs (Nat.not_lt_zero s),
        fun hlt => absurd hlt (Nat.lt_irrefl n)⟩
  | succ k' ih =>
      obtain ⟨hge, hmin, hex⟩ := ih
      set prev := runRoundSteps n nextT seq k'
      set v := seq k'
      change nextT.1 ≤ (roundStep n nextT prev v).1 ∧
        (∀ s < k' + 1, nextT.1 ≤ (seq s).1 → (roundStep n nextT prev v).1 ≤ (seq s).1) ∧
        ((roundStep n nextT prev v).1 < n → ∃ s < k' + 1, (seq s).1 = (roundStep n nextT prev v).1)
      unfold roundStep
      by_cases hc : nextT.1 ≤ v.1 ∧ v.1 < prev.1
      · simp only [hc, ↓reduceIte]
        refine ⟨hc.1, fun s hs hge_s => ?_, fun _ => ⟨k', Nat.lt_succ_self k', rfl⟩⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
        · exact le_trans (Nat.le_of_lt hc.2) (hmin s hlt hge_s)
        · exact le_rfl
      · simp only [hc, ↓reduceIte]
        refine ⟨hge, fun s hs hge_s => ?_, fun hlt => ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
          · exact hmin s hlt hge_s
          · push Not at hc
            exact hc hge_s
        · obtain ⟨s, hs, heq⟩ := hex hlt
          exact ⟨s, Nat.lt_succ_of_lt hs, heq⟩

/-- One-step unfolding of `runRoundSteps` for positive step counts `0 < r`. -/
theorem runRoundSteps_pos_eq (n : Nat) (nextT : Fin (n + 1)) (seq : Nat → Fin n)
    {r : Nat} (hr : 0 < r) :
    runRoundSteps n nextT seq r =
      roundStep n nextT (runRoundSteps n nextT seq (r - 1)) (seq (r - 1)) := by
  obtain ⟨r', hr'⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hr)
  rw [hr']
  rfl

/-- Purely deterministic correctness of `n / p + 1` scanning rounds whenever every round queries all
occurring elements in `occSet X` (which has cardinality `≤ n / p`). -/
theorem lemma6_rounds_deterministic_exact {n p r : Nat} (hn : 0 < n) (_hr : 0 < r)
    (X : Fin n → Fin n) (hcard : (occSet X).card ≤ n / p)
    (sample : Fin (n / p + 1) → Fin r → Fin n)
    (hhit : ∀ (q : Fin (n / p + 1)) (c : Fin n), c ∈ occSet X →
      ∃ s : Fin r, X (sample q s) = c) :
    let runRound : Fin (n / p + 1) → Fin (n + 1) → Fin (n + 1) := fun q nextT =>
      runRoundSteps n nextT (fun s =>
        if hs : s < r then X (sample q ⟨s, hs⟩) else X ⟨0, hn⟩) r
    let targets : Nat → Fin (n + 1) := Nat.rec ⟨0, Nat.succ_pos n⟩ fun q prev =>
      if hq : q < n / p + 1 then roundNextTarget n (runRound ⟨q, hq⟩ prev) else prev
    (Finset.univ.biUnion fun q : Fin (n / p + 1) =>
      roundOut n (targets q.1) (runRound q (targets q.1))) =
      Finset.univ \ occSet X := by
  intro runRound targets
  have hrun_spec : ∀ (q : Fin (n / p + 1)) (nextT : Fin (n + 1)),
      let c := runRound q nextT
      nextT.1 ≤ c.1 ∧
      (∀ y : Fin n, nextT.1 ≤ y.1 → y.1 < c.1 → y ∉ occSet X) ∧
      (c.1 < n → ∃ y ∈ occSet X, y.1 = c.1) := by
    intro q nextT
    obtain ⟨hge, hmin, hex⟩ := runRoundSteps_spec n nextT
      (fun s => if hs : s < r then X (sample q ⟨s, hs⟩) else X ⟨0, hn⟩) r
    refine ⟨hge, fun y hy_ge hy_lt hy_occ => ?_, fun hlt => ?_⟩
    · obtain ⟨s, hs⟩ := hhit q y hy_occ
      have harg : (if h : s.1 < r then X (sample q ⟨s.1, h⟩) else X ⟨0, hn⟩) = y := by
        simp only [s.isLt, ↓reduceDIte, Fin.eta, hs]
      have hle : (runRound q nextT).1 ≤ y.1 := by
        change (runRoundSteps n nextT _ r).1 ≤ y.1
        have hstep := hmin s.1 s.isLt (by rw [harg]; exact hy_ge)
        rwa [harg] at hstep
      exact absurd hy_lt (Nat.not_lt.mpr hle)
    · obtain ⟨s, hs, hval⟩ := hex hlt
      simp only [hs, ↓reduceDIte] at hval
      exact ⟨X (sample q ⟨s, hs⟩), (mem_occSet_iff_exists X _).mpr ⟨sample q ⟨s, hs⟩, rfl⟩, hval⟩
  have hmono : ∀ q : Nat, (targets q).1 ≤ (targets (q + 1)).1 := by
    intro q
    dsimp only [targets]
    by_cases hq : q < n / p + 1
    · simp only [hq, ↓reduceDIte]
      have hge := (hrun_spec ⟨q, hq⟩ (targets q)).1
      unfold roundNextTarget
      exact le_min (Nat.le_of_lt_succ (targets q).isLt) (Nat.le_succ_of_le hge)
    · simp only [hq, ↓reduceDIte]
      exact le_rfl
  have hreach_occ : ∀ q : Nat, q ≤ n / p + 1 →
      (targets q).1 = n ∨ q ≤ ((occSet X).filter (fun c : Fin n => c.1 < (targets q).1)).card := by
    intro q hq_le
    induction q with
    | zero => exact Or.inr (Nat.zero_le _)
    | succ q' ih =>
        have hq' : q' < n / p + 1 := hq_le
        rcases ih (Nat.le_of_lt hq') with hn_eq | hcard_q'
        · left
          have hge := hmono q'
          have hle : (targets (q' + 1)).1 ≤ n := Nat.le_of_lt_succ (targets (q' + 1)).isLt
          omega
        · have hspec := hrun_spec ⟨q', hq'⟩ (targets q')
          set cand := runRound ⟨q', hq'⟩ (targets q')
          have ht_eq : targets (q' + 1) = roundNextTarget n cand := by
            change (if hq : q' < n / p + 1 then roundNextTarget n (runRound ⟨q', hq⟩ (targets q'))
              else targets q') = _
            simp only [hq', ↓reduceDIte]
            rfl
          by_cases hcand : cand.1 < n
          · obtain ⟨c₀, hc₀_occ, hc₀_eq⟩ := hspec.2.2 hcand
            have ht_ge : (targets (q' + 1)).1 = c₀.1 + 1 := by
              rw [ht_eq]
              dsimp only [roundNextTarget]
              rw [hc₀_eq]
              exact min_eq_right (by omega)
            have hc₀_ge : (targets q').1 ≤ c₀.1 := hc₀_eq ▸ hspec.1
            have hsub :
                (occSet X).filter (fun c => c.1 < (targets q').1) ⊂
                (occSet X).filter (fun c => c.1 < (targets (q' + 1)).1) := by
              rw [Finset.ssubset_iff_of_subset]
              · refine ⟨c₀, Finset.mem_filter.mpr ⟨hc₀_occ, by omega⟩, ?_⟩
                simp only [Finset.mem_filter]
                omega
              · intro c hc
                rw [Finset.mem_filter] at hc ⊢
                exact ⟨hc.1, lt_of_lt_of_le hc.2 (hmono q')⟩
            right
            exact Nat.le_trans (Nat.succ_le_succ hcard_q') (Finset.card_lt_card hsub)
          · left
            have hcand_eq : cand.1 = n := by
              have hle := Nat.le_of_lt_succ cand.isLt
              omega
            rw [ht_eq]
            dsimp only [roundNextTarget]
            rw [hcand_eq]
            exact min_eq_left (Nat.le_succ n)
  have hfinal_n : (targets (n / p + 1)).1 = n := by
    rcases hreach_occ (n / p + 1) (le_refl _) with hn_eq | hge
    · exact hn_eq
    · have hle : ((occSet X).filter (fun c : Fin n => c.1 < (targets (n / p + 1)).1)).card ≤
          (occSet X).card := Finset.card_filter_le _ _
      omega
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_sdiff, mem_occSet_iff]
  constructor
  · rintro ⟨q, hy⟩
    have hnot : y ∉ occSet X := by
      simp only [roundOut, Finset.mem_filter, Finset.mem_univ, true_and] at hy
      exact (hrun_spec q (targets q.1)).2.1 y hy.1 hy.2
    rw [mem_occSet_iff] at hnot
    exact hnot
  · intro hy_not
    have hy_occ : y ∉ occSet X := by simpa [mem_occSet_iff] using hy_not
    have hchain : ∃ q : Fin (n / p + 1), (targets q.1).1 ≤ y.1 ∧ y.1 < (targets (q.1 + 1)).1 := by
      have hN : y.1 < (targets (n / p + 1)).1 := by rw [hfinal_n]; exact y.isLt
      have hchain_gen : ∀ K : Nat, y.1 < (targets K).1 →
          ∃ q : Fin K, (targets q.1).1 ≤ y.1 ∧ y.1 < (targets (q.1 + 1)).1 := by
        intro K hK
        induction K with
        | zero => simp [targets] at hK
        | succ k ih =>
            by_cases hk : y.1 < (targets k).1
            · obtain ⟨q, h1, h2⟩ := ih hk
              exact ⟨⟨q.1, Nat.lt_succ_of_lt q.isLt⟩, h1, h2⟩
            · exact ⟨⟨k, Nat.lt_succ_self k⟩, Nat.le_of_not_lt hk, hK⟩
      exact hchain_gen (n / p + 1) hN
    obtain ⟨q, hy_lo, hy_hi⟩ := hchain
    refine ⟨q, ?_⟩
    simp only [roundOut, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hy_lo, ?_⟩
    set cand := runRound q (targets q.1)
    have ht_eq : (targets (q.1 + 1)).1 = min n (cand.1 + 1) := by
      dsimp only [targets]
      simp only [q.isLt, ↓reduceDIte]
      rfl
    rw [ht_eq] at hy_hi
    have hy_le_cand : y.1 ≤ cand.1 := by omega
    by_cases hcand_lt : cand.1 < n
    · obtain ⟨c₀, hc₀_occ, hc₀_eq⟩ := (hrun_spec q (targets q.1)).2.2 hcand_lt
      have hne : y.1 ≠ cand.1 := by
        intro heq
        apply hy_occ
        have : y = c₀ := Fin.ext (heq.trans hc₀_eq.symm)
        rwa [this]
      omega
    · have hcand_eq : cand.1 = n := by
        have hle := Nat.le_of_lt_succ cand.isLt
        omega
      omega

/-- Elementary Bernoulli inequality in `ℚ`: `(1 + x) ^ k ≥ 1 + k * x` for `x ≥ 0`. -/
theorem rat_bernoulli {x : ℚ} (hx : 0 ≤ x) : ∀ k : Nat, 1 + (k : ℚ) * x ≤ (1 + x) ^ k
  | 0 => by simp
  | k + 1 => by
      have ih := rat_bernoulli hx k
      have hk : (0 : ℚ) ≤ (k : ℚ) := Nat.cast_nonneg k
      have hmul : (1 + (k : ℚ) * x) * (1 + x) ≤ (1 + x) ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (by linarith)
      push_cast
      nlinarith [mul_nonneg hk (mul_nonneg hx hx)]

/-- Exact `ℚ`-valued union bound for `Lemma 6` with `n / p + 1` rounds and
`r = (n / p) * (3 * Nat.clog 2 n + 1)`. -/
theorem lemma6_union_bound_le {n p : Nat} (hn : 1 < n) (hp : 0 < p) (hdiv : p ∣ n) :
    let rounds := n / p + 1
    let r := (n / p) * (3 * Nat.clog 2 n + 1)
    (rounds : ℚ) * ((n / p : Nat) : ℚ) * (1 - (p : ℚ) / (n : ℚ)) ^ r ≤ 1 / (n : ℚ) := by
  intro rounds r
  set k := n / p
  have hn_eq : n = k * p := (Nat.div_mul_cancel hdiv).symm
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
  have hk_q_pos : (0 : ℚ) < (k : ℚ) := by exact_mod_cast hk_pos
  by_cases hk1 : k = 1
  · have hp_eq : p = n := by rw [hn_eq, hk1, Nat.one_mul]
    have hr_pos : 0 < r := by
      change 0 < k * (3 * Nat.clog 2 n + 1)
      rw [hk1, Nat.one_mul]
      omega
    have hzero : (1 - (p : ℚ) / (n : ℚ)) = 0 := by
      rw [hp_eq, div_self (ne_of_gt hn_pos), sub_self]
    rw [hzero, zero_pow (Nat.ne_of_gt hr_pos), mul_zero]
    positivity
  · have hk2 : 2 ≤ k := by omega
    have hk1_q : ((k - 1 : Nat) : ℚ) = (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk_pos, Nat.cast_one]
    have hfrac : (1 - (p : ℚ) / (n : ℚ)) = ((k - 1 : Nat) : ℚ) / (k : ℚ) := by
      have hp_ne : (p : ℚ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hp)
      have hn_q : (n : ℚ) = (k : ℚ) * (p : ℚ) := by exact_mod_cast hn_eq
      rw [hn_q, hk1_q]
      field_simp [ne_of_gt hk_q_pos, hp_ne]
    have hkm1_pos : (0 : ℚ) < ((k - 1 : Nat) : ℚ) := by exact_mod_cast (by omega : 0 < k - 1)
    have hbern : (2 : ℚ) ≤ ((k : ℚ) / ((k - 1 : Nat) : ℚ)) ^ k := by
      have hsplit : (k : ℚ) / ((k - 1 : Nat) : ℚ) = 1 + 1 / ((k - 1 : Nat) : ℚ) := by
        rw [hk1_q]
        have : (k : ℚ) - 1 ≠ 0 := by rw [← hk1_q]; exact ne_of_gt hkm1_pos
        field_simp [this]
        ring
      rw [hsplit]
      have h1add := rat_bernoulli (x := 1 / ((k - 1 : Nat) : ℚ)) (by positivity) k
      have hk_ge_km1 : (1 : ℚ) ≤ (k : ℚ) / ((k - 1 : Nat) : ℚ) := by
        rw [one_le_div hkm1_pos]
        exact_mod_cast Nat.sub_le k 1
      linarith [show (k : ℚ) * (1 / ((k - 1 : Nat) : ℚ)) = (k : ℚ) / ((k - 1 : Nat) : ℚ) by ring]
    have hpow_k : (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ k ≤ (1 / 2 : ℚ) := by
      have hinv : (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ k =
          (((k : ℚ) / ((k - 1 : Nat) : ℚ)) ^ k)⁻¹ := by
        rw [← inv_div ((k : ℚ)) ((k - 1 : Nat) : ℚ), inv_pow]
      rw [hinv]
      exact (inv_le_iff_one_le_mul₀ (by positivity)).mpr (by linarith)
    set E := 3 * Nat.clog 2 n + 1
    have hpow_r : (1 - (p : ℚ) / (n : ℚ)) ^ r ≤ (1 / 2 : ℚ) ^ E := by
      rw [hfrac]
      change (((k - 1 : Nat) : ℚ) / (k : ℚ)) ^ (k * E) ≤ (1 / 2 : ℚ) ^ E
      rw [pow_mul]
      exact pow_le_pow_left₀ (by positivity) hpow_k E
    have hkn : k ≤ n := Nat.div_le_self n p
    have h2n : rounds * k * n ≤ 2 ^ E := by
      have hcl : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
      have h1 : rounds ≤ 2 * n := by change n / p + 1 ≤ 2 * n; omega
      calc
        rounds * k * n ≤ (2 * n) * n * n :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 hkn) (le_refl n)
        _ = 2 * n ^ 3 := by ring
        _ ≤ 2 * (2 ^ Nat.clog 2 n) ^ 3 := Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hcl 3)
        _ = 2 ^ E := by
              dsimp only [E]
              rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_succ']
              ring
    have h2n_q : (rounds : ℚ) * (k : ℚ) * (n : ℚ) ≤ (2 : ℚ) ^ E := by exact_mod_cast h2n
    have hnonneg_base : 0 ≤ (1 - (p : ℚ) / (n : ℚ)) ^ r := by
      rw [hfrac]; positivity
    have hprod_le_1 : (rounds : ℚ) * (k : ℚ) * (n : ℚ) * (1 - (p : ℚ) / (n : ℚ)) ^ r ≤ 1 := by
      calc
        (rounds : ℚ) * (k : ℚ) * (n : ℚ) * (1 - (p : ℚ) / (n : ℚ)) ^ r
            ≤ (2 : ℚ) ^ E * (1 / 2 : ℚ) ^ E :=
              mul_le_mul h2n_q hpow_r hnonneg_base (by positivity)
        _ = (2 * (1 / 2 : ℚ)) ^ E := by rw [← mul_pow]
        _ = 1 := by norm_num
    rw [le_div_iff₀ hn_pos]
    linarith

/-- Total step count `T = K * n + (n / p + 1) * r` of `noeRandOBP`. -/
abbrev noeTapeLen (n p : Nat) : Nat :=
  Nat.clog 2 n * n + (n / p + 1) * ((n / p) * (3 * Nat.clog 2 n + 1))

/-- Bounds a Phase-1 step index `< Nat.clog 2 n * n` below `noeTapeLen n p`. -/
theorem lt_noeTapeLen_of_phase1 {n p t : Nat} (ht : t < Nat.clog 2 n * n) :
    t < noeTapeLen n p :=
  lt_of_lt_of_le ht (Nat.le_add_right _ _)

/-- Bounds a Phase-2 step index `Nat.clog 2 n * n + q * r + s` below `noeTapeLen n p`. -/
theorem lt_noeTapeLen_of_phase2 {n p : Nat} (q : Fin (n / p + 1))
    {s : Nat} (hs : s < (n / p) * (3 * Nat.clog 2 n + 1)) :
    Nat.clog 2 n * n + q.1 * ((n / p) * (3 * Nat.clog 2 n + 1)) + s < noeTapeLen n p := by
  let r := (n / p) * (3 * Nat.clog 2 n + 1)
  have h1 : q.1 * r + s < (n / p + 1) * r := by
    have hq : (q.1 + 1) * r ≤ (n / p + 1) * r := Nat.mul_le_mul_right r q.isLt
    rw [Nat.add_mul, Nat.one_mul] at hq
    omega
  rw [Nat.add_assoc]
  exact Nat.add_lt_add_left h1 (Nat.clog 2 n * n)

/-- Coin type `(Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) × Fin n` at each layer of `noeRandOBP`. -/
abbrev noeCoin (n p : Nat) : Type :=
  (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p) × Fin n

/-- Combined `1`-way `RandObliviousMultiOutBP` solving `(n, p)-NOE` via sequential composition
of `K = Nat.clog 2 n` independent passes of `Lemma 5` (`K * n` steps) and `n / p + 1` rounds of
`Lemma 6` (`(n / p + 1) * r` steps), using `S ≤ 8 * Nat.clog 2 n` space and non-dependent
per-layer coins `noeCoin n p`. -/
def noeRandOBP (n p : Nat) (hn : 1 < n) (hp : Nat.Prime p) (hd : 2 ≤ Nat.sqrt p)
    (hdiv : p ∣ n) :
    RandObliviousMultiOutBP n (Fin n) (Fin n) (noeTapeLen n p) (noeSpaceBits n) :=
  let d := Nat.sqrt p
  let m := Nat.clog d n
  let K := Nat.clog 2 n
  let r := (n / p) * (3 * Nat.clog 2 n + 1)
  let T1 := K * n
  let S := noeSpaceBits n
  have hpow8_1 : 2 * p ^ (m + 1) ≤ n ^ 8 := phase1_states_le_pow8 hn hd hdiv
  have hpow8_2 : 2 * (n + 1) ^ 2 ≤ n ^ 8 := phase2_states_le_pow8 hn
  have hn_pow : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by decide) n
  have hcap1 : 2 * p ^ (m + 1) ≤ 2 ^ S := by
    calc
      2 * p ^ (m + 1) ≤ n ^ 8 := hpow8_1
      _ ≤ (2 ^ Nat.clog 2 n) ^ 8 := Nat.pow_le_pow_left hn_pow 8
      _ = 2 ^ S := by
            show (2 ^ Nat.clog 2 n) ^ 8 = 2 ^ (8 * Nat.clog 2 n)
            rw [← Nat.pow_mul, Nat.mul_comm]
  have hcap2 : 2 * (n + 1) ^ 2 ≤ 2 ^ S := by
    calc
      2 * (n + 1) ^ 2 ≤ n ^ 8 := hpow8_2
      _ ≤ (2 ^ Nat.clog 2 n) ^ 8 := Nat.pow_le_pow_left hn_pow 8
      _ = 2 ^ S := by
            show (2 ^ Nat.clog 2 n) ^ 8 = 2 ^ (8 * Nat.clog 2 n)
            rw [← Nat.pow_mul, Nat.mul_comm]
  haveI : NeZero p := ⟨hp.ne_zero⟩
  haveI : Nonempty (Fin n) := ⟨⟨0, lt_trans Nat.zero_lt_one hn⟩⟩
  { init := ⟨0, Nat.two_pow_pos S⟩
    LayerCoin := fun _ => noeCoin n p
    coinFintype := fun _ => inferInstance
    coinDist := fun _ => unifDist (noeCoin n p)
    layer := fun t c =>
      let β := c.1
      let idx := c.2
      if t.1 < T1 then
        if t.1 % n = 0 then
          { queryIdx := ⟨0, lt_trans Nat.zero_lt_one hn⟩
            step := fun u x =>
              let okPrev := if t.1 = 0 then true else (decodePhase1 p m u.1).1
              let acc1 := evalMonomial p d m β x
              ⟨encodePhase1 p m okPrev β acc1,
                lt_of_lt_of_le (encodePhase1_lt hp.pos okPrev β acc1) hcap1⟩
            out := fun _ _ => ∅ }
        else
          { queryIdx := ⟨t.1 % n, Nat.mod_lt _ (lt_trans Nat.zero_lt_one hn)⟩
            step := fun u x =>
              let (okPrev, β', acc) := decodePhase1 p m u.1
              let acc' := acc + evalMonomial p d m β' x
              if t.1 % n + 1 = n then
                let okNext := okPrev && decide (acc' = 0)
                if t.1 + 1 < T1 then
                  ⟨encodePhase1 p m okNext 0 0,
                    lt_of_lt_of_le (encodePhase1_lt hp.pos okNext 0 0) hcap1⟩
                else
                  ⟨encodePhase2 n okNext 0 ⟨n, Nat.lt_succ_self n⟩,
                    lt_of_lt_of_le (encodePhase2_lt n okNext 0 ⟨n, Nat.lt_succ_self n⟩) hcap2⟩
              else
                ⟨encodePhase1 p m okPrev β' acc',
                  lt_of_lt_of_le (encodePhase1_lt hp.pos okPrev β' acc') hcap1⟩
            out := fun _ _ => ∅ }
      else
        let t2 := t.1 - T1
        let s := t2 % r
        { queryIdx := idx
          step := fun u x =>
            let (ok, nextT, cand) := decodePhase2 n u.1
            if ok then
              let cand' := roundStep n nextT cand x
              if s + 1 = r then
                let nextT' := roundNextTarget n cand'
                ⟨encodePhase2 n true nextT' ⟨n, Nat.lt_succ_self n⟩,
                  lt_of_lt_of_le (encodePhase2_lt n true nextT' ⟨n, Nat.lt_succ_self n⟩) hcap2⟩
              else
                ⟨encodePhase2 n true nextT cand',
                  lt_of_lt_of_le (encodePhase2_lt n true nextT cand') hcap2⟩
            else
              ⟨encodePhase2 n false 0 ⟨n, Nat.lt_succ_self n⟩,
                lt_of_lt_of_le (encodePhase2_lt n false 0 ⟨n, Nat.lt_succ_self n⟩) hcap2⟩
          out := fun u x =>
            let (ok, nextT, cand) := decodePhase2 n u.1
            if ok ∧ s + 1 = r then
              roundOut n nextT (roundStep n nextT cand x)
            else ∅ } }

/-- Time complexity bound for `noeRandOBP`:
`K * n + (n / p + 1) * r ≤ 13 * max 1 (n / p ^ 2) * n * (Nat.clog 2 n + 1)`. -/
theorem noeRandOBP_time_le {n p : Nat} (hn : 1 < n) (hp : 0 < p) (hdiv : p ∣ n) :
    noeTapeLen n p ≤ 13 * max 1 (n / p ^ 2) * n * (Nat.clog 2 n + 1) := by
  unfold noeTapeLen
  set k := n / p
  have hn_eq : n = k * p := (Nat.div_mul_cancel hdiv).symm
  have hk_pos : 1 ≤ k := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp
  have hk2_le : k ^ 2 ≤ 2 * max 1 (n / p ^ 2) * n := by
    by_cases hkp : k ≤ p
    · calc
        k ^ 2 = k * k := by ring
        _ ≤ k * p := Nat.mul_le_mul_left k hkp
        _ = n := hn_eq.symm
        _ ≤ 2 * max 1 (n / p ^ 2) * n := by
              have : 1 ≤ max 1 (n / p ^ 2) := le_max_left 1 _
              nlinarith
    · have hpk : p < k := by omega
      set q := k / p
      have hq_pos : 1 ≤ q := Nat.div_pos (Nat.le_of_lt hpk) hp
      have hq_eq : n / p ^ 2 = q := by
        have hrem := Nat.div_add_mod k p
        have hmod_lt : k % p < p := Nat.mod_lt k hp
        have hn_split : n = q * p ^ 2 + (k % p) * p := by
          calc
            n = k * p := hn_eq
            _ = (p * q + k % p) * p := by rw [hrem]
            _ = q * p ^ 2 + (k % p) * p := by ring
        have hp2_pos : 0 < p ^ 2 := Nat.pow_pos hp
        have hrem_lt : (k % p) * p < p ^ 2 := by
          rw [Nat.pow_two]
          exact Nat.mul_lt_mul_of_pos_right hmod_lt hp
        rw [hn_split, Nat.add_comm, Nat.add_mul_div_right _ _ hp2_pos,
          Nat.div_eq_of_lt hrem_lt, Nat.zero_add]
      have hk_lt_2qp : k ≤ 2 * q * p := by
        have hrem : k = q * p + k % p := by
          dsimp only [q]
          rw [Nat.mul_comm]
          exact (Nat.div_add_mod k p).symm
        have hmod_lt : k % p < p := Nat.mod_lt k hp
        have h1 : k ≤ q * p + p := by omega
        have h2 : p ≤ q * p := Nat.le_mul_of_pos_left p hq_pos
        linarith
      calc
        k ^ 2 = k * k := by ring
        _ ≤ (2 * q * p) * k := Nat.mul_le_mul_right k hk_lt_2qp
        _ = 2 * q * (k * p) := by ring
        _ = 2 * (n / p ^ 2) * n := by rw [← hn_eq, hq_eq]
        _ ≤ 2 * max 1 (n / p ^ 2) * n :=
              Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 (le_max_right 1 _))
  set L := Nat.clog 2 n
  have hphase1 : L * n ≤ max 1 (n / p ^ 2) * n * (L + 1) := by
    have hm1 : 1 ≤ max 1 (n / p ^ 2) := le_max_left 1 _
    have hL1 : L ≤ L + 1 := Nat.le_succ L
    calc
      L * n = 1 * n * L := by ring
      _ ≤ max 1 (n / p ^ 2) * n * (L + 1) :=
            Nat.mul_le_mul (Nat.mul_le_mul_right n hm1) hL1
  have hphase2 : (k + 1) * (k * (3 * L + 1)) ≤ 12 * max 1 (n / p ^ 2) * n * (L + 1) := by
    have hk1_le : k + 1 ≤ 2 * k := by omega
    have h3L_le : 3 * L + 1 ≤ 3 * (L + 1) := by omega
    calc
      (k + 1) * (k * (3 * L + 1))
          ≤ (2 * k) * (k * (3 * (L + 1))) :=
            Nat.mul_le_mul hk1_le (Nat.mul_le_mul_left k h3L_le)
      _ = 6 * k ^ 2 * (L + 1) := by ring
      _ ≤ 6 * (2 * max 1 (n / p ^ 2) * n) * (L + 1) :=
            Nat.mul_le_mul_right (L + 1) (Nat.mul_le_mul_left 6 hk2_le)
      _ = 12 * max 1 (n / p ^ 2) * n * (L + 1) := by ring
  calc
    L * n + (k + 1) * (k * (3 * L + 1))
        ≤ max 1 (n / p ^ 2) * n * (L + 1) + 12 * max 1 (n / p ^ 2) * n * (L + 1) :=
          Nat.add_le_add hphase1 hphase2
    _ = 13 * max 1 (n / p ^ 2) * n * (L + 1) := by ring

/-- Per-pass acceptance predicate for pass `k` of `noeRandOBP`. -/
def noePassOk {n p : Nat} (hn : 1 < n) (X : Fin n → Fin n)
    (ω : Fin (noeTapeLen n p) → noeCoin n p) (k : Nat) : Bool :=
  if hk : k < Nat.clog 2 n then
    let t0 : Fin (noeTapeLen n p) := ⟨k * n, by
      have : k * n < Nat.clog 2 n * n := Nat.mul_lt_mul_of_pos_right hk (by omega)
      unfold noeTapeLen
      omega⟩
    decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) (ω t0).1 (X i) = 0)
  else true

/-- Prefix conjunction of `noePassOk` across the first `k` passes. -/
def noeOkPrefix {n p : Nat} (hn : 1 < n) (X : Fin n → Fin n)
    (ω : Fin (noeTapeLen n p) → noeCoin n p) : Nat → Bool
  | 0 => true
  | k + 1 => noeOkPrefix hn X ω k && noePassOk hn X ω k

/-- Phase-1 trace invariant for `noeRandOBP`: tracks `noeOkPrefix` across passes `0 .. K`
and verifies that Phase 1 emits `∅` at every step. -/
theorem noeRandOBP_phase1_trace {n p : Nat} (hn : 1 < n) (hp : Nat.Prime p)
    (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n) (X : Fin n → Fin n)
    (ω : Fin (noeTapeLen n p) → noeCoin n p) :
    let rbp := noeRandOBP n p hn hp hd hdiv
    (∀ k ≤ Nat.clog 2 n, stateAt (rbp.instantiate ω) X (k * n) =
      if k = 0 then rbp.init
      else if k < Nat.clog 2 n then
        ⟨encodePhase1 p (Nat.clog (Nat.sqrt p) n) (noeOkPrefix hn X ω k) 0 0,
          lt_of_lt_of_le (encodePhase1_lt hp.pos _ 0 0) (by
            have h1 := phase1_states_le_pow8 hn hd hdiv
            have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
              Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
            rw [← Nat.pow_mul, Nat.mul_comm] at h2
            exact le_trans h1 h2)⟩
      else
        ⟨encodePhase2 n (noeOkPrefix hn X ω k) 0 ⟨n, Nat.lt_succ_self n⟩,
          lt_of_lt_of_le (encodePhase2_lt n _ 0 ⟨n, Nat.lt_succ_self n⟩) (by
            have h1 := phase2_states_le_pow8 hn
            have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
              Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
            rw [← Nat.pow_mul, Nat.mul_comm] at h2
            exact le_trans h1 h2)⟩) ∧
    stageOutLen (rbp.instantiate ω) X 0 rbp.init (Nat.clog 2 n * n) = ∅ := by
  intro rbp
  have hinst_step : ∀ t, (rbp.instantiate ω).step t = (rbp.layer t (ω t)).step := fun _ => rfl
  have hinst_q : ∀ t, (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := fun _ => rfl
  have hinst_out : ∀ t, (rbp.instantiate ω).out t = (rbp.layer t (ω t)).out := fun _ => rfl
  have hcap1 : 2 * p ^ (Nat.clog (Nat.sqrt p) n + 1) ≤ 2 ^ noeSpaceBits n := by
    have h1 := phase1_states_le_pow8 hn hd hdiv
    have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
    rw [← Nat.pow_mul, Nat.mul_comm] at h2
    exact le_trans h1 h2
  have hcap2 : 2 * (n + 1) ^ 2 ≤ 2 ^ noeSpaceBits n := by
    have h1 := phase2_states_le_pow8 hn
    have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
    rw [← Nat.pow_mul, Nat.mul_comm] at h2
    exact le_trans h1 h2
  constructor
  · intro k hk
    induction k with
    | zero =>
        simp only [Nat.zero_mul, stateAt, stageStateFrom, ↓reduceIte]
        rfl
    | succ k' ih =>
        have hk' : k' < Nat.clog 2 n := hk
        have ih' := ih (Nat.le_of_lt hk')
        let t0 : Fin (noeTapeLen n p) :=
          ⟨k' * n, lt_noeTapeLen_of_phase1 (Nat.mul_lt_mul_of_pos_right hk' (by omega))⟩
        let β : Fin (Nat.clog (Nat.sqrt p) n) → ZMod p := (ω t0).1
        have hinner : ∀ j : Nat, 1 ≤ j → ∀ (hjn : j ≤ n - 1),
            stateAt (rbp.instantiate ω) X (k' * n + j) =
              ⟨encodePhase1 p (Nat.clog (Nat.sqrt p) n) (noeOkPrefix hn X ω k') β
                  (∑ i : Fin j, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                    (X ⟨i.1, Nat.lt_of_lt_of_le i.isLt (le_trans hjn (Nat.sub_le n 1))⟩)),
                lt_of_lt_of_le (encodePhase1_lt hp.pos _ _ _) hcap1⟩ := by
          intro j hj1 hjn
          induction j with
          | zero => omega
          | succ j' ihj =>
              by_cases hj0 : j' = 0
              · subst hj0
                have hlt_T1 : k' * n < Nat.clog 2 n * n :=
                  Nat.mul_lt_mul_of_pos_right hk' (by omega)
                have hlt_T : k' * n < noeTapeLen n p := lt_noeTapeLen_of_phase1 hlt_T1
                have hmod0 : (k' * n) % n = 0 := Nat.mul_mod_left k' n
                rw [Nat.add_zero, stateAt_succ]
                simp only [hlt_T, ↓reduceDIte]
                rw [hinst_step, hinst_q, ih']
                dsimp only [rbp, noeRandOBP]
                simp only [hlt_T1, hmod0, ↓reduceIte]
                have hok_prev : (if k' * n = 0 then true else (decodePhase1 p (Nat.clog (Nat.sqrt p) n)
                    (if k' = 0 then (⟨0, Nat.two_pow_pos (noeSpaceBits n)⟩ : Fin (2 ^ noeSpaceBits n))
                    else if k' < Nat.clog 2 n then
                      ⟨encodePhase1 p (Nat.clog (Nat.sqrt p) n) (noeOkPrefix hn X ω k') 0 0,
                        lt_of_lt_of_le (encodePhase1_lt hp.pos _ 0 0) hcap1⟩
                    else
                      ⟨encodePhase2 n (noeOkPrefix hn X ω k') 0 ⟨n, Nat.lt_succ_self n⟩,
                        lt_of_lt_of_le (encodePhase2_lt n _ 0 _) hcap2⟩).1).1) =
                    noeOkPrefix hn X ω k' := by
                  by_cases hk0 : k' = 0
                  · subst hk0; simp [noeOkPrefix]
                  · have hkn0 : k' * n ≠ 0 := Nat.mul_ne_zero hk0 (by omega)
                    simp [hkn0, hk0, hk', decodePhase1_encode hp.pos]
                apply Fin.ext
                dsimp only
                rw [hok_prev, Fin.sum_univ_one]
                rfl
              · have hj1' : 1 ≤ j' := Nat.pos_of_ne_zero hj0
                have ihj' := ihj hj1' (Nat.le_of_succ_le hjn)
                have hlt_T1 : k' * n + j' < Nat.clog 2 n * n := by
                  have : k' * n + n ≤ Nat.clog 2 n * n := by
                    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk
                  omega
                have hlt_T : k' * n + j' < noeTapeLen n p := lt_noeTapeLen_of_phase1 hlt_T1
                have hmod_eq : (k' * n + j') % n = j' := by
                  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
                    Nat.mod_eq_of_lt (by omega)]
                have hj_not_last : j' + 1 ≠ n := by omega
                rw [← Nat.add_assoc, stateAt_succ]
                simp only [hlt_T, ↓reduceDIte]
                rw [hinst_step, hinst_q, ihj']
                dsimp only [rbp, noeRandOBP]
                simp only [hlt_T1, hmod_eq, hj0, hj_not_last, ↓reduceIte, decodePhase1_encode hp.pos]
                apply Fin.ext
                dsimp only
                congr 1
                rw [Fin.sum_univ_castSucc]
                rfl
        have hlast_eq : (k' + 1) * n = k' * n + (n - 1) + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.sub_add_cancel (le_of_lt hn)]
        rw [hlast_eq, stateAt_succ]
        have hlt_T1 : k' * n + (n - 1) < Nat.clog 2 n * n := by
          have : k' * n + n ≤ Nat.clog 2 n * n := by
            rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right n hk
          omega
        have hlt_T : k' * n + (n - 1) < noeTapeLen n p := lt_noeTapeLen_of_phase1 hlt_T1
        have hmod_eq : (k' * n + (n - 1)) % n = n - 1 := by
          rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.sub_lt (by omega) Nat.zero_lt_one)]
        have hn1_ne0 : n - 1 ≠ 0 := by omega
        have hn1_add1 : n - 1 + 1 = n := Nat.sub_add_cancel (le_of_lt hn)
        simp only [hlt_T, ↓reduceDIte]
        rw [hinst_step, hinst_q, hinner (n - 1) (by omega) (le_refl _)]
        dsimp only [rbp, noeRandOBP]
        simp only [hlt_T1, hmod_eq, hn1_ne0, hn1_add1, ↓reduceIte, decodePhase1_encode hp.pos]
        have hsum_full :
            (∑ i : Fin (n - 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                (X ⟨i.1, by omega⟩)) +
              evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                (X ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) =
            ∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) := by
          have hn_eq1 : n = (n - 1) + 1 := (Nat.sub_add_cancel (le_of_lt hn)).symm
          have hcast :
              (∑ i : Fin (n - 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                  (X ⟨i.1, by omega⟩)) +
                evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                  (X ⟨n - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩) =
              ∑ i : Fin (n - 1 + 1), evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β
                (X (Fin.cast hn_eq1.symm i)) := by
            rw [Fin.sum_univ_castSucc]; rfl
          rw [hcast]
          exact Finset.sum_bijective (Fin.cast hn_eq1.symm)
            ⟨fun _ _ h => Fin.ext (congrArg (fun z : Fin n => z.1) h),
             fun y => ⟨Fin.cast hn_eq1 y, Fin.ext rfl⟩⟩
            (fun _ => by simp) (fun _ _ => rfl)
        have hok_succ : noeOkPrefix hn X ω (k' + 1) =
            (noeOkPrefix hn X ω k' &&
              decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0)) := by
          dsimp only [noeOkPrefix, noePassOk]
          simp only [hk', ↓reduceDIte]
          rfl
        have hsucc_ne0 : k' + 1 ≠ 0 := Nat.succ_ne_zero k'
        have hk_lt_iff : k' * n + (n - 1) + 1 < Nat.clog 2 n * n ↔ k' + 1 < Nat.clog 2 n := by
          rw [← hlast_eq]
          exact Nat.mul_lt_mul_right (by omega)
        by_cases hk1 : k' + 1 < Nat.clog 2 n
        · have ht_lt : k' * n + (n - 1) + 1 < Nat.clog 2 n * n := hk_lt_iff.mpr hk1
          simp only [ht_lt, ↓reduceIte, hsucc_ne0, hk1, hsum_full, ← hok_succ]
        · have ht_nlt : ¬ (k' * n + (n - 1) + 1 < Nat.clog 2 n * n) := by
            rw [hk_lt_iff]; exact hk1
          simp only [ht_nlt, ↓reduceIte, hsucc_ne0, hk1, hsum_full, ← hok_succ]
  · have hgen : ∀ k ≤ Nat.clog 2 n * n, stageOutLen (rbp.instantiate ω) X 0 rbp.init k = ∅ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ih =>
          rw [stageOutLen_succ, ih (Nat.le_of_succ_le hk), Finset.empty_union, Nat.zero_add]
          have hlt_T1 : k' < Nat.clog 2 n * n := hk
          have hlt_T : k' < noeTapeLen n p := lt_noeTapeLen_of_phase1 hlt_T1
          simp only [hlt_T, ↓reduceDIte]
          rw [hinst_out, hinst_q]
          dsimp only [rbp, noeRandOBP]
          by_cases hmod0 : k' % n = 0
          · simp [hlt_T1, hmod0]
          · simp [hlt_T1, hmod0]
    exact hgen (Nat.clog 2 n * n) (le_refl _)

/-- Phase-2 blocked branch for `noeRandOBP`: if `noeOkPrefix ... (Nat.clog 2 n) = false`, output is `∅`. -/
theorem noeRandOBP_phase2_false {n p : Nat} (hn : 1 < n) (hp : Nat.Prime p)
    (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n) (X : Fin n → Fin n)
    (ω : Fin (noeTapeLen n p) → noeCoin n p)
    (hfalse : noeOkPrefix hn X ω (Nat.clog 2 n) = false) :
    ((noeRandOBP n p hn hp hd hdiv).instantiate ω).eval X = ∅ := by
  let rbp := noeRandOBP n p hn hp hd hdiv
  have hinst_step : ∀ t, (rbp.instantiate ω).step t = (rbp.layer t (ω t)).step := fun _ => rfl
  have hinst_q : ∀ t, (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := fun _ => rfl
  have hinst_out : ∀ t, (rbp.instantiate ω).out t = (rbp.layer t (ω t)).out := fun _ => rfl
  have hK_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hcap2 : 2 * (n + 1) ^ 2 ≤ 2 ^ noeSpaceBits n := by
    have h1 := phase2_states_le_pow8 hn
    have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
    rw [← Nat.pow_mul, Nat.mul_comm] at h2
    exact le_trans h1 h2
  have htr := noeRandOBP_phase1_trace hn hp hd hdiv X ω
  have hst : ∀ j ≤ (n / p + 1) * ((n / p) * (3 * Nat.clog 2 n + 1)),
      stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + j) =
        ⟨encodePhase2 n false 0 ⟨n, Nat.lt_succ_self n⟩,
          lt_of_lt_of_le (encodePhase2_lt n false 0 ⟨n, Nat.lt_succ_self n⟩) hcap2⟩ ∧
      stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n)) j = ∅ := by
    intro j hj
    induction j with
    | zero =>
        refine ⟨?_, rfl⟩
        rw [Nat.add_zero]
        have hK := htr.1 (Nat.clog 2 n) (le_refl _)
        have hKn0 : Nat.clog 2 n ≠ 0 := Nat.ne_of_gt hK_pos
        have hKlt : ¬ (Nat.clog 2 n < Nat.clog 2 n) := Nat.lt_irrefl _
        simpa [hKn0, hKlt, hfalse] using hK
    | succ j' ih =>
        obtain ⟨ihs, iho⟩ := ih (Nat.le_of_succ_le hj)
        have hlt_T : Nat.clog 2 n * n + j' < noeTapeLen n p := by
          unfold noeTapeLen
          exact Nat.add_lt_add_left (Nat.lt_of_lt_of_le (Nat.lt_succ_self j') hj) _
        have hnlt_T1 : ¬ (Nat.clog 2 n * n + j' < Nat.clog 2 n * n) := by omega
        refine ⟨?_, ?_⟩
        · rw [← Nat.add_assoc, stateAt_succ]
          simp only [hlt_T, ↓reduceDIte]
          rw [hinst_step, hinst_q, ihs]
          dsimp only [rbp, noeRandOBP]
          simp [hnlt_T1, decodePhase2_encode]
        · rw [stageOutLen_succ]
          simp only [hlt_T, ↓reduceDIte]
          rw [iho, Finset.empty_union, hinst_out, hinst_q,
            stageStateFrom_stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n) j', ihs]
          dsimp only [rbp, noeRandOBP]
          simp [hnlt_T1, decodePhase2_encode]
  unfold ObliviousMultiOutBP.eval
  change stageOutLen (rbp.instantiate ω) X 0 rbp.init
    (Nat.clog 2 n * n + (n / p + 1) * ((n / p) * (3 * Nat.clog 2 n + 1))) = ∅
  rw [stageOutLen_add, Nat.zero_add, htr.2, Finset.empty_union]
  exact (hst ((n / p + 1) * ((n / p) * (3 * Nat.clog 2 n + 1))) (le_refl _)).2

/-- Extract the coordinate sample `(q, s) ↦ Fin n` from coin tape `ω`. -/
def noeTapeSample {n p : Nat} (ω : Fin (noeTapeLen n p) → noeCoin n p)
    (q : Fin (n / p + 1)) (s : Fin ((n / p) * (3 * Nat.clog 2 n + 1))) : Fin n :=
  (ω ⟨Nat.clog 2 n * n + q.1 * ((n / p) * (3 * Nat.clog 2 n + 1)) + s.1,
    lt_noeTapeLen_of_phase2 q s.isLt⟩).2

/-- Phase-2 active branch for `noeRandOBP`: if `noeOkPrefix ... (Nat.clog 2 n) = true`, the
output equals the `n / p + 1` scanning-round output of `lemma6_rounds_deterministic_exact`. -/
theorem noeRandOBP_phase2_true {n p : Nat} (hn : 1 < n) (hp : Nat.Prime p)
    (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n) (X : Fin n → Fin n)
    (ω : Fin (noeTapeLen n p) → noeCoin n p)
    (htrue : noeOkPrefix hn X ω (Nat.clog 2 n) = true) :
    let r := (n / p) * (3 * Nat.clog 2 n + 1)
    let rounds := n / p + 1
    let runRound : Fin rounds → Fin (n + 1) → Fin (n + 1) := fun q nextT =>
      runRoundSteps n nextT (fun s =>
        if hs : s < r then X (noeTapeSample ω q ⟨s, hs⟩) else X ⟨0, lt_trans Nat.zero_lt_one hn⟩) r
    let targets : Nat → Fin (n + 1) := Nat.rec ⟨0, Nat.succ_pos n⟩ fun q prev =>
      if hq : q < rounds then roundNextTarget n (runRound ⟨q, hq⟩ prev) else prev
    ((noeRandOBP n p hn hp hd hdiv).instantiate ω).eval X =
      Finset.univ.biUnion fun q : Fin rounds => roundOut n (targets q.1) (runRound q (targets q.1)) := by
  intro r rounds runRound targets
  let rbp := noeRandOBP n p hn hp hd hdiv
  have hinst_step : ∀ t, (rbp.instantiate ω).step t = (rbp.layer t (ω t)).step := fun _ => rfl
  have hinst_q : ∀ t, (rbp.instantiate ω).queryIdx t = (rbp.layer t (ω t)).queryIdx := fun _ => rfl
  have hinst_out : ∀ t, (rbp.instantiate ω).out t = (rbp.layer t (ω t)).out := fun _ => rfl
  have hK_pos : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by decide) hn
  have hr_pos : 0 < r := by
    have hk_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp.pos
    exact Nat.mul_pos hk_pos (by omega)
  have hcap2 : 2 * (n + 1) ^ 2 ≤ 2 ^ noeSpaceBits n := by
    have h1 := phase2_states_le_pow8 hn
    have h2 : n ^ 8 ≤ (2 ^ Nat.clog 2 n) ^ 8 :=
      Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) n) 8
    rw [← Nat.pow_mul, Nat.mul_comm] at h2
    exact le_trans h1 h2
  have htr := noeRandOBP_phase1_trace hn hp hd hdiv X ω
  have hround_inner : ∀ (q : Fin rounds) (nextT : Fin (n + 1)) (s : Nat),
      stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r) =
        ⟨encodePhase2 n true nextT ⟨n, Nat.lt_succ_self n⟩,
          lt_of_lt_of_le (encodePhase2_lt n true nextT ⟨n, Nat.lt_succ_self n⟩) hcap2⟩ →
      s < r →
      stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r + s) =
        ⟨encodePhase2 n true nextT
          (runRoundSteps n nextT (fun k =>
            if hk : k < r then X (noeTapeSample ω q ⟨k, hk⟩)
            else X ⟨0, lt_trans Nat.zero_lt_one hn⟩) s),
          lt_of_lt_of_le (encodePhase2_lt n true _ _) hcap2⟩ := by
    intro q nextT s hstart hs_lt
    induction s with
    | zero => simpa [runRoundSteps] using hstart
    | succ s' ih =>
        have ih' := ih (Nat.lt_of_succ_lt hs_lt)
        have hlt_T : Nat.clog 2 n * n + q.1 * r + s' < noeTapeLen n p :=
          lt_noeTapeLen_of_phase2 q (Nat.lt_of_succ_lt hs_lt)
        have hnlt_T1 : ¬ (Nat.clog 2 n * n + q.1 * r + s' < Nat.clog 2 n * n) := by omega
        have hmod_eq : (Nat.clog 2 n * n + q.1 * r + s' - Nat.clog 2 n * n) %
            ((n / p) * (3 * Nat.clog 2 n + 1)) = s' := by
          have hsub : Nat.clog 2 n * n + q.1 * r + s' - Nat.clog 2 n * n = q.1 * r + s' := by omega
          change (Nat.clog 2 n * n + q.1 * r + s' - Nat.clog 2 n * n) % r = s'
          rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
            Nat.mod_eq_of_lt (Nat.lt_of_succ_lt hs_lt)]
        have hs_ne : s' + 1 ≠ (n / p) * (3 * Nat.clog 2 n + 1) := by change s' + 1 ≠ r; omega
        rw [← Nat.add_assoc (Nat.clog 2 n * n + q.1 * r) s' 1, stateAt_succ]
        simp only [hlt_T, ↓reduceDIte]
        rw [hinst_step, hinst_q, ih']
        dsimp only [rbp, noeRandOBP]
        simp only [hnlt_T1, ↓reduceIte, decodePhase2_encode, hmod_eq, hs_ne]
        apply Fin.ext
        dsimp only [runRoundSteps]
        have hs'_lt : s' < r := Nat.lt_of_succ_lt hs_lt
        simp only [hs'_lt, ↓reduceDIte, noeTapeSample]
        dsimp only [r]
  have hround_state : ∀ (q : Nat) (hq : q ≤ rounds),
      stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q * r) =
        ⟨encodePhase2 n true (targets q) ⟨n, Nat.lt_succ_self n⟩,
          lt_of_lt_of_le (encodePhase2_lt n true (targets q) ⟨n, Nat.lt_succ_self n⟩) hcap2⟩ := by
    intro q hq
    induction q with
    | zero =>
        rw [Nat.zero_mul, Nat.add_zero]
        have hK := htr.1 (Nat.clog 2 n) (le_refl _)
        have hKn0 : Nat.clog 2 n ≠ 0 := Nat.ne_of_gt hK_pos
        have hKlt : ¬ (Nat.clog 2 n < Nat.clog 2 n) := Nat.lt_irrefl _
        simpa [hKn0, hKlt, htrue, targets] using hK
    | succ q' ih =>
        have hq' : q' < rounds := hq
        have ih' := ih (Nat.le_of_lt hq')
        have hr1_lt : r - 1 < r := Nat.sub_lt hr_pos Nat.zero_lt_one
        have hmid := hround_inner ⟨q', hq'⟩ (targets q') (r - 1) ih' hr1_lt
        have hlast : Nat.clog 2 n * n + (q' + 1) * r = Nat.clog 2 n * n + q' * r + (r - 1) + 1 := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc, Nat.add_assoc, Nat.sub_add_cancel hr_pos]
        rw [hlast, stateAt_succ]
        have hlt_T : Nat.clog 2 n * n + q' * r + (r - 1) < noeTapeLen n p :=
          lt_noeTapeLen_of_phase2 ⟨q', hq'⟩ hr1_lt
        have hnlt_T1 : ¬ (Nat.clog 2 n * n + q' * r + (r - 1) < Nat.clog 2 n * n) := by omega
        have hmod_eq : (Nat.clog 2 n * n + q' * r + (r - 1) - Nat.clog 2 n * n) %
            ((n / p) * (3 * Nat.clog 2 n + 1)) = r - 1 := by
          have hsub : Nat.clog 2 n * n + q' * r + (r - 1) - Nat.clog 2 n * n = q' * r + (r - 1) := by
            omega
          change (Nat.clog 2 n * n + q' * r + (r - 1) - Nat.clog 2 n * n) % r = r - 1
          rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
        have hs_eq : r - 1 + 1 = (n / p) * (3 * Nat.clog 2 n + 1) := Nat.sub_add_cancel hr_pos
        simp only [hlt_T, ↓reduceDIte]
        rw [hinst_step, hinst_q, hmid]
        dsimp only [rbp, noeRandOBP]
        simp only [hnlt_T1, ↓reduceIte, decodePhase2_encode, hmod_eq, hs_eq]
        apply Fin.ext
        dsimp only
        have hrun_eq :
            roundStep n (targets q')
              (runRoundSteps n (targets q') (fun k =>
                if hk : k < r then X (noeTapeSample ω ⟨q', hq'⟩ ⟨k, hk⟩)
                else X ⟨0, lt_trans Nat.zero_lt_one hn⟩) (r - 1))
              (X (ω ⟨Nat.clog 2 n * n + q' * r + (r - 1), hlt_T⟩).2) =
            runRound ⟨q', hq'⟩ (targets q') := by
          dsimp only [runRound]
          rw [runRoundSteps_pos_eq n (targets q') _ hr_pos]
          simp only [hr1_lt, ↓reduceDIte, noeTapeSample]
          dsimp only [r]
        have ht_succ : targets (q' + 1) = roundNextTarget n (runRound ⟨q', hq'⟩ (targets q')) := by
          change (if hq : q' < rounds then roundNextTarget n (runRound ⟨q', hq⟩ (targets q'))
            else targets q') = _
          simp only [hq', ↓reduceDIte]
        rw [hrun_eq, ht_succ]
  have hround_out : ∀ q : Fin rounds,
      stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) r =
        roundOut n (targets q.1) (runRound q (targets q.1)) := by
    intro q
    have hpre : ∀ k ≤ r - 1,
        stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
          (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) k = ∅ := by
      intro k hk
      induction k with
      | zero => rfl
      | succ k' ih =>
          rw [stageOutLen_succ, ih (Nat.le_of_succ_le hk), Finset.empty_union]
          have hlt_T : Nat.clog 2 n * n + q.1 * r + k' < noeTapeLen n p :=
            lt_noeTapeLen_of_phase2 q (by omega)
          have hnlt_T1 : ¬ (Nat.clog 2 n * n + q.1 * r + k' < Nat.clog 2 n * n) := by omega
          have hmod_eq : (Nat.clog 2 n * n + q.1 * r + k' - Nat.clog 2 n * n) %
              ((n / p) * (3 * Nat.clog 2 n + 1)) = k' := by
            have hsub : Nat.clog 2 n * n + q.1 * r + k' - Nat.clog 2 n * n = q.1 * r + k' := by
              omega
            change (Nat.clog 2 n * n + q.1 * r + k' - Nat.clog 2 n * n) % r = k'
            rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left,
              Nat.mod_eq_of_lt (by omega)]
          have hk_ne : k' + 1 ≠ (n / p) * (3 * Nat.clog 2 n + 1) := by change k' + 1 ≠ r; omega
          have hst_eq : stageStateFrom (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
              (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) k' =
              stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r + k') :=
            stageStateFrom_stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r) k'
          simp only [hlt_T, ↓reduceDIte]
          rw [hinst_out, hinst_q, hst_eq]
          have hmid := hround_inner q (targets q.1) k'
            (hround_state q.1 (Nat.le_of_lt q.isLt)) (by omega)
          rw [hmid]
          dsimp only [rbp, noeRandOBP]
          simp [hnlt_T1, decodePhase2_encode, hmod_eq, hk_ne]
    have hr_eq : r = (r - 1) + 1 := (Nat.sub_add_cancel hr_pos).symm
    have hr1_lt : r - 1 < r := Nat.sub_lt hr_pos Nat.zero_lt_one
    have hlen_st : stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) r =
        stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) ((r - 1) + 1) :=
      congrArg (stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r))) hr_eq
    rw [hlen_st, stageOutLen_succ, hpre (r - 1) (le_refl _), Finset.empty_union]
    have hlt_T : Nat.clog 2 n * n + q.1 * r + (r - 1) < noeTapeLen n p :=
      lt_noeTapeLen_of_phase2 q hr1_lt
    have hnlt_T1 : ¬ (Nat.clog 2 n * n + q.1 * r + (r - 1) < Nat.clog 2 n * n) := by omega
    have hmod_eq : (Nat.clog 2 n * n + q.1 * r + (r - 1) - Nat.clog 2 n * n) %
        ((n / p) * (3 * Nat.clog 2 n + 1)) = r - 1 := by
      have hsub : Nat.clog 2 n * n + q.1 * r + (r - 1) - Nat.clog 2 n * n = q.1 * r + (r - 1) := by
        omega
      change (Nat.clog 2 n * n + q.1 * r + (r - 1) - Nat.clog 2 n * n) % r = r - 1
      rw [hsub, Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr1_lt]
    have hs_eq : r - 1 + 1 = (n / p) * (3 * Nat.clog 2 n + 1) := Nat.sub_add_cancel hr_pos
    have hst_eq : stageStateFrom (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r)) (r - 1) =
        stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r + (r - 1)) :=
      stageStateFrom_stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q.1 * r) (r - 1)
    simp only [hlt_T, ↓reduceDIte]
    rw [hinst_out, hinst_q, hst_eq]
    have hmid := hround_inner q (targets q.1) (r - 1)
      (hround_state q.1 (Nat.le_of_lt q.isLt)) hr1_lt
    rw [hmid]
    dsimp only [rbp, noeRandOBP]
    simp only [hnlt_T1, ↓reduceIte, decodePhase2_encode, hmod_eq, hs_eq, and_self]
    congr 1
    dsimp only [runRound]
    rw [runRoundSteps_pos_eq n (targets q.1) _ hr_pos]
    simp only [hr1_lt, ↓reduceDIte, noeTapeSample]
    dsimp only [r]
  have hprefix : ∀ q ≤ rounds,
      stageOutLen (rbp.instantiate ω) X (Nat.clog 2 n * n)
        (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n)) (q * r) =
        (Finset.range q).biUnion fun q' =>
          if hq' : q' < rounds then roundOut n (targets q') (runRound ⟨q', hq'⟩ (targets q'))
          else ∅ := by
    intro q hq
    induction q with
    | zero => simp [stageOutLen]
    | succ q' ih =>
        rw [Nat.succ_mul, stageOutLen_add, ih (Nat.le_of_lt hq), Finset.range_add_one,
          Finset.biUnion_insert, Finset.union_comm]
        have hst : stageStateFrom (rbp.instantiate ω) X (Nat.clog 2 n * n)
            (stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n)) (q' * r) =
            stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n + q' * r) :=
          stageStateFrom_stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n) (q' * r)
        have hq' : q' < rounds := hq
        rw [hst, hround_out ⟨q', hq'⟩]
        simp only [hq', ↓reduceDIte]
  unfold ObliviousMultiOutBP.eval
  change stageOutLen (rbp.instantiate ω) X 0 (rbp.instantiate ω).init
    (Nat.clog 2 n * n + rounds * r) = _
  rw [stageOutLen_add, Nat.zero_add,
    show stageOutLen (rbp.instantiate ω) X 0 (rbp.instantiate ω).init (Nat.clog 2 n * n) = ∅ from
      htr.2,
    Finset.empty_union,
    show stageStateFrom (rbp.instantiate ω) X 0 (rbp.instantiate ω).init (Nat.clog 2 n * n) =
      stateAt (rbp.instantiate ω) X (Nat.clog 2 n * n) from rfl,
    hprefix rounds (le_refl _)]
  ext y
  simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, hq, hy⟩; simp only [hq, ↓reduceDIte] at hy; exact ⟨⟨q, hq⟩, hy⟩
  · rintro ⟨q, hy⟩; exact ⟨q.1, q.isLt, by simpa [q.isLt] using hy⟩

/-- **Main Randomized Oblivious Upper Bound (`noe_randomized_upper_bound`):**
Under `m * d ≤ p / 2`, `noeRandOBP` is a `1`-way randomized oblivious multi-output branching
program of space `S ≤ 8 * Nat.clog 2 n` and time `T ≤ 13 * max 1 (n / p ^ 2) * n * (Nat.clog 2 n + 1)`
that computes `noeSet n p X` with error probability at most `2 / n` (`≤ 1 / n`) on every input
`X : Fin n → Fin n`. -/
theorem noe_randomized_upper_bound {n p : Nat} (hn : 1 < n) (hp : Nat.Prime p)
    (hd : 2 ≤ Nat.sqrt p) (hdiv : p ∣ n)
    (hm_le : Nat.clog (Nat.sqrt p) n * Nat.sqrt p ≤ p / 2) (X : Fin n → Fin n) :
    let rbp := noeRandOBP n p hn hp hd hdiv
    rbp.errProb X (noeSet n p X) ≤ 2 / (n : ℚ) := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Nonempty (Fin n) := ⟨⟨0, lt_trans Nat.zero_lt_one hn⟩⟩
  dsimp only
  let K := Nat.clog 2 n
  let r := (n / p) * (3 * Nat.clog 2 n + 1)
  let rounds := n / p + 1
  let rbp := noeRandOBP n p hn hp hd hdiv
  have hK_pos : 1 ≤ K := Nat.clog_pos (by decide) hn
  have hr_pos : 0 < r := by
    have hk_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd (by omega) hdiv) hp.pos
    exact Nat.mul_pos hk_pos (by omega)
  unfold RandObliviousMultiOutBP.errProb
  change probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
    (fun ω : Fin (noeTapeLen n p) → noeCoin n p =>
      decide ((rbp.instantiate ω).eval X ≠ noeSet n p X)) ≤ 2 / (n : ℚ)
  by_cases hmult : allFreqMultipleOf p X
  · have hok_always : ∀ ω : Fin (noeTapeLen n p) → noeCoin n p,
        noeOkPrefix hn X ω K = true := by
      intro ω
      have hpass : ∀ k : Nat, noePassOk hn X ω k = true := by
        intro k
        by_cases hk : k < K
        · have hk' : k < Nat.clog 2 n := hk
          simp only [noePassOk, hk', ↓reduceDIte]
          exact decide_eq_true ((lemma5_sketch_error_bound (n := n) (p := p) hn hd X).1 hmult _)
        · have hk' : ¬ (k < Nat.clog 2 n) := hk
          simp [noePassOk, hk']
      have hrec : ∀ k : Nat, noeOkPrefix hn X ω k = true := by
        intro k
        induction k with
        | zero => rfl
        | succ k' ih => simp [noeOkPrefix, ih, hpass k']
      exact hrec K
    have hnoe_eq : noeSet n p X = Finset.univ \ occSet X := by
      ext c; simp [noeSet, hmult, mem_occSet_iff]
    let missEvent : (Fin rounds × Fin n) → (Fin (noeTapeLen n p) → noeCoin n p) → Bool :=
      fun qc ω => decide (qc.2 ∈ occSet X) && decide (∀ s : Fin r, X (noeTapeSample ω qc.1 s) ≠ qc.2)
    let badPairSet : Finset (Fin rounds × Fin n) := Finset.univ ×ˢ occSet X
    have hmiss_sub : ∀ ω : Fin (noeTapeLen n p) → noeCoin n p,
        decide ((rbp.instantiate ω).eval X ≠ noeSet n p X) = true →
        decide (∃ qc ∈ badPairSet, missEvent qc ω = true) = true := by
      intro ω hne
      rw [noeRandOBP_phase2_true hn hp hd hdiv X ω (hok_always ω), hnoe_eq] at hne
      simp only [decide_eq_true_eq] at hne ⊢
      by_contra hnone
      push Not at hnone
      have hhit : ∀ (q : Fin rounds) (c : Fin n), c ∈ occSet X →
          ∃ s : Fin r, X (noeTapeSample ω q s) = c := by
        intro q c hc
        by_contra hno
        push Not at hno
        have hbad := hnone (q, c) (Finset.mem_product.mpr ⟨Finset.mem_univ q, hc⟩)
        apply hbad
        dsimp only [missEvent]
        simp only [hc, decide_true, Bool.true_and]
        exact decide_eq_true hno
      have hok := lemma6_rounds_deterministic_exact (lt_trans Nat.zero_lt_one hn) hr_pos X
        (card_occSet_le_div hp.pos X (freq_zero_or_ge_of_mult hmult)) (noeTapeSample ω) hhit
      exact hne hok
    have hle1 : probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
        (fun ω => decide ((rbp.instantiate ω).eval X ≠ noeSet n p X)) ≤
        ∑ qc ∈ badPairSet,
          probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p))) (missEvent qc) :=
      le_trans (probEvent_mono _ hmiss_sub)
        (probEvent_exists_le_sum
          (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p))) badPairSet missEvent)
    have hterm_le : ∀ qc ∈ badPairSet,
        probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p))) (missEvent qc) ≤
          (1 - (p : ℚ) / (n : ℚ)) ^ r := by
      intro ⟨q, c⟩ hqc
      have hc_occ : c ∈ occSet X := (Finset.mem_product.mp hqc).2
      have hc_freq : p ≤ freq X c := by
        rcases freq_zero_or_ge_of_mult hmult c with hz | hge
        · exact absurd hz ((mem_occSet_iff X c).mp hc_occ)
        · exact hge
      let P : Fin (noeTapeLen n p) → noeCoin n p → Bool := fun t coin =>
        if K * n + q.1 * r ≤ t.1 ∧ t.1 < K * n + q.1 * r + r then decide (X coin.2 ≠ c) else true
      have hchar : missEvent (q, c) = fun ω => decide (∀ t, P t (ω t) = true) := by
        funext ω
        dsimp only [missEvent]
        simp only [hc_occ, decide_true, Bool.true_and]
        by_cases hall : ∀ s : Fin r, X (noeTapeSample ω q s) ≠ c
        · rw [decide_eq_true hall, decide_eq_true]
          intro t
          dsimp only [P]
          split_ifs with hblk
          · let s : Fin r := ⟨t.1 - (K * n + q.1 * r), by omega⟩
            have hts : t = ⟨K * n + q.1 * r + s.1, lt_noeTapeLen_of_phase2 q s.isLt⟩ :=
              Fin.ext (by dsimp only [s]; omega)
            have hs_eq := hall s
            dsimp only [noeTapeSample] at hs_eq
            rw [← hts] at hs_eq
            exact decide_eq_true hs_eq
          · rfl
        · rw [decide_eq_false hall, decide_eq_false]
          intro hP
          apply hall
          intro s
          let t : Fin (noeTapeLen n p) :=
            ⟨K * n + q.1 * r + s.1, lt_noeTapeLen_of_phase2 q s.isLt⟩
          have htP := hP t
          have hblk : K * n + q.1 * r ≤ t.1 ∧ t.1 < K * n + q.1 * r + r := by
            dsimp only [t]; constructor <;> omega
          dsimp only [P] at htP
          simp only [hblk, and_self, ↓reduceIte] at htP
          exact of_decide_eq_true htP
      rw [hchar, probEvent_piDist_forall]
      let blkFin : Fin r → Fin (noeTapeLen n p) := fun s =>
        ⟨K * n + q.1 * r + s.1, lt_noeTapeLen_of_phase2 q s.isLt⟩
      have hblk_inj : Function.Injective blkFin := by
        intro s₁ s₂ heq
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp only [blkFin] at this
        omega
      let blkSet : Finset (Fin (noeTapeLen n p)) := Finset.univ.image blkFin
      have hsplit_prod := Finset.prod_mul_prod_compl blkSet
        (fun t => probEvent (unifDist (noeCoin n p)) (P t))
      have hcompl_one : ∏ t ∈ blkSetᶜ, probEvent (unifDist (noeCoin n p)) (P t) = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        have hnot_blk : ¬ (K * n + q.1 * r ≤ t.1 ∧ t.1 < K * n + q.1 * r + r) := by
          rintro ⟨hlo, hhi⟩
          apply Finset.mem_compl.mp ht
          refine Finset.mem_image.mpr ⟨⟨t.1 - (K * n + q.1 * r), by omega⟩, Finset.mem_univ _, ?_⟩
          exact Fin.ext (by dsimp only [blkFin]; omega)
        have hP1 : P t = fun _ => true := by funext c0; dsimp only [P]; simp [hnot_blk]
        rw [hP1, probEvent_const_true]
      rw [← hsplit_prod, hcompl_one, mul_one, Finset.prod_image (fun a _ b _ h => hblk_inj h)]
      have hfactor : ∀ s : Fin r,
          probEvent (unifDist (noeCoin n p)) (P (blkFin s)) ≤ 1 - (p : ℚ) / (n : ℚ) := by
        intro s
        have hblk : K * n + q.1 * r ≤ (blkFin s).1 ∧ (blkFin s).1 < K * n + q.1 * r + r := by
          dsimp only [blkFin]; constructor <;> omega
        have hP_eq : P (blkFin s) = fun coin : noeCoin n p => decide (X coin.2 ≠ c) := by
          funext coin; dsimp only [P]; simp [hblk]
        have hcoin_eq : probEvent (unifDist (noeCoin n p)) (P (blkFin s)) =
            probEvent (unifDist (Fin n)) (fun i => decide (X i ≠ c)) := by
          rw [hP_eq]
          exact probEvent_unifDist_prod_snd (fun i => decide (X i ≠ c))
        rw [hcoin_eq]
        have hprob_val : probEvent (unifDist (Fin n)) (fun i => decide (X i ≠ c)) =
            1 - (freq X c : ℚ) / (n : ℚ) := by
          rw [show (fun i : Fin n => decide (X i ≠ c)) = (fun i : Fin n => !decide (X i = c)) by
            funext i; by_cases h : X i = c <;> simp [h]]
          rw [probEvent_compl]
          congr 1
          unfold probEvent
          simp only [unifDist_apply, Fintype.card_fin]
          rw [← Finset.sum_filter]
          have hfilt : (Finset.univ.filter fun i : Fin n => decide (X i = c) = true) =
              Finset.univ.filter fun i : Fin n => X i = c := by ext i; simp
          rw [hfilt]
          unfold freq
          rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv, mul_comm]
        rw [hprob_val]
        have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
        have hfc_q : (p : ℚ) ≤ (freq X c : ℚ) := by exact_mod_cast hc_freq
        linarith [div_le_div_of_nonneg_right hfc_q (le_of_lt hn_pos)]
      calc
        ∏ s : Fin r, probEvent (unifDist (noeCoin n p)) (P (blkFin s))
            ≤ ∏ _s : Fin r, (1 - (p : ℚ) / (n : ℚ)) :=
              Finset.prod_le_prod₀ (fun s _ => probEvent_nonneg _ _) (fun s _ => hfactor s)
        _ = (1 - (p : ℚ) / (n : ℚ)) ^ r := by simp
    have hcard_prod : (badPairSet.card : ℚ) ≤ (rounds : ℚ) * ((n / p : Nat) : ℚ) := by
      dsimp only [badPairSet]
      rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast Nat.mul_le_mul_left rounds
        (card_occSet_le_div hp.pos X (freq_zero_or_ge_of_mult hmult))
    have hunion := lemma6_union_bound_le hn hp.pos hdiv
    have hnonneg_base : 0 ≤ (1 - (p : ℚ) / (n : ℚ)) ^ r := by
      have hp_le_n : (p : ℚ) ≤ (n : ℚ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdiv
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
      have : (p : ℚ) / (n : ℚ) ≤ 1 := (div_le_one hn_pos).mpr hp_le_n
      exact pow_nonneg (sub_nonneg.mpr this) r
    calc
      probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
          (fun ω => decide ((rbp.instantiate ω).eval X ≠ noeSet n p X))
          ≤ ∑ qc ∈ badPairSet,
              probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
                (missEvent qc) := hle1
      _ ≤ ∑ _qc ∈ badPairSet, (1 - (p : ℚ) / (n : ℚ)) ^ r := Finset.sum_le_sum hterm_le
      _ = (badPairSet.card : ℚ) * (1 - (p : ℚ) / (n : ℚ)) ^ r := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((rounds : ℚ) * ((n / p : Nat) : ℚ)) * (1 - (p : ℚ) / (n : ℚ)) ^ r :=
            mul_le_mul_of_nonneg_right hcard_prod hnonneg_base
      _ ≤ 1 / (n : ℚ) := hunion
      _ ≤ 2 / (n : ℚ) := by
            have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
            exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)
  · have hnoe_empty : noeSet n p X = ∅ := by simp [noeSet, hmult]
    rw [hnoe_empty]
    have hsub : ∀ ω : Fin (noeTapeLen n p) → noeCoin n p,
        decide ((rbp.instantiate ω).eval X ≠ ∅) = true →
        decide (noeOkPrefix hn X ω K = true) = true := by
      intro ω hne
      by_contra hfalse
      have hf : noeOkPrefix hn X ω K = false :=
        Bool.eq_false_iff.mpr (by simpa using hfalse)
      exact (of_decide_eq_true hne) (noeRandOBP_phase2_false hn hp hd hdiv X ω hf)
    let P : Fin (noeTapeLen n p) → noeCoin n p → Bool := fun t coin =>
      if t.1 < K * n ∧ t.1 % n = 0 then
        decide (∑ i : Fin n, evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) coin.1 (X i) = 0)
      else true
    have hok_char : ∀ ω : Fin (noeTapeLen n p) → noeCoin n p,
        decide (noeOkPrefix hn X ω K = true) =
        decide (∀ t : Fin (noeTapeLen n p), P t (ω t) = true) := by
      intro ω
      have hiff_gen : ∀ m : Nat, noeOkPrefix hn X ω m = true ↔
          ∀ k < m, noePassOk hn X ω k = true := by
        intro m
        induction m with
        | zero => simp [noeOkPrefix]
        | succ k' ih =>
            simp only [noeOkPrefix, Bool.and_eq_true, ih]
            constructor
            · rintro ⟨h1, h2⟩ k hk
              rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
              · exact h1 k hlt
              · exact h2
            · intro h
              exact ⟨fun k hk => h k (Nat.lt_succ_of_lt hk), h k' (Nat.lt_succ_self k')⟩
      have hiff := hiff_gen K
      by_cases h1 : noeOkPrefix hn X ω K = true
      · rw [decide_eq_true h1, decide_eq_true]
        intro t
        dsimp only [P]
        split_ifs with ht
        · have hk : t.1 / n < K := Nat.div_lt_of_lt_mul (Nat.mul_comm n K ▸ ht.1)
          have ht_eq : t = ⟨(t.1 / n) * n,
              lt_noeTapeLen_of_phase1 (Nat.mul_lt_mul_of_pos_right hk (by omega))⟩ :=
            Fin.ext (by
              have hd1 := Nat.div_add_mod t.1 n
              rw [ht.2, Nat.add_zero, Nat.mul_comm] at hd1
              exact hd1.symm)
          have hpk := (hiff.mp h1) (t.1 / n) hk
          have hk' : t.1 / n < Nat.clog 2 n := hk
          dsimp only [noePassOk] at hpk
          simp only [hk', ↓reduceDIte] at hpk
          simpa [← ht_eq] using hpk
        · rfl
      · rw [decide_eq_false h1, decide_eq_false]
        intro hall
        apply h1
        rw [hiff]
        intro k hk
        have hk' : k < Nat.clog 2 n := hk
        dsimp only [noePassOk]
        simp only [hk', ↓reduceDIte]
        let t0 : Fin (noeTapeLen n p) :=
          ⟨k * n, lt_noeTapeLen_of_phase1 (Nat.mul_lt_mul_of_pos_right hk (by omega))⟩
        have ht0 := hall t0
        have ht1 : t0.1 < K * n ∧ t0.1 % n = 0 :=
          ⟨Nat.mul_lt_mul_of_pos_right hk (by omega), Nat.mul_mod_left k n⟩
        dsimp only [P] at ht0
        simp only [ht1, and_self, ↓reduceIte] at ht0
        exact ht0
    have hcongr : probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
        (fun ω => decide (noeOkPrefix hn X ω K = true)) =
        probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
          (fun ω => decide (∀ t, P t (ω t) = true)) := by
      congr 1; funext ω; exact hok_char ω
    have hprod_le : probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
        (fun ω => decide (noeOkPrefix hn X ω K = true)) ≤ 1 / (n : ℚ) := by
      rw [hcongr, probEvent_piDist_forall]
      let passIdx : Fin K → Fin (noeTapeLen n p) := fun k =>
        ⟨k.1 * n, lt_noeTapeLen_of_phase1 (Nat.mul_lt_mul_of_pos_right k.isLt (by omega))⟩
      have hinj : Function.Injective passIdx := by
        intro k₁ k₂ heq
        apply Fin.ext
        have := congrArg Fin.val heq
        dsimp only [passIdx] at this
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      let passSet : Finset (Fin (noeTapeLen n p)) := Finset.univ.image passIdx
      have hsplit := Finset.prod_mul_prod_compl passSet
        (fun t => probEvent (unifDist (noeCoin n p)) (P t))
      have hcompl_one : ∏ t ∈ passSetᶜ, probEvent (unifDist (noeCoin n p)) (P t) = 1 := by
        refine Finset.prod_eq_one fun t ht => ?_
        have hnot : ¬ (t.1 < K * n ∧ t.1 % n = 0) := by
          rintro ⟨ht1, hmod0⟩
          apply Finset.mem_compl.mp ht
          refine Finset.mem_image.mpr ⟨⟨t.1 / n, Nat.div_lt_of_lt_mul (Nat.mul_comm n K ▸ ht1)⟩,
            Finset.mem_univ _, ?_⟩
          apply Fin.ext
          dsimp only [passIdx]
          have hd1 := Nat.div_add_mod t.1 n
          rw [hmod0, Nat.add_zero, Nat.mul_comm] at hd1
          exact hd1
        have hP1 : P t = fun _ => true := by funext c0; dsimp only [P]; simp [hnot]
        rw [hP1, probEvent_const_true]
      rw [← hsplit, hcompl_one, mul_one, Finset.prod_image (fun a _ b _ h => hinj h)]
      have hfac : ∀ k : Fin K,
          probEvent (unifDist (noeCoin n p)) (P (passIdx k)) ≤ (1 / 2 : ℚ) := by
        intro k
        have ht1 : (passIdx k).1 < K * n ∧ (passIdx k).1 % n = 0 :=
          ⟨Nat.mul_lt_mul_of_pos_right k.isLt (by omega), Nat.mul_mod_left k.1 n⟩
        have hP_eq : P (passIdx k) =
            fun coin : noeCoin n p =>
              decide (∑ i : Fin n,
                evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) coin.1 (X i) = 0) := by
          funext coin; dsimp only [P]; simp [ht1]
        have heq : probEvent (unifDist (noeCoin n p)) (P (passIdx k)) =
            probEvent (unifDist (Fin (Nat.clog (Nat.sqrt p) n) → ZMod p))
              (fun β => decide (∑ i : Fin n,
                evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0)) := by
          rw [hP_eq]
          exact probEvent_unifDist_prod_fst
            (fun β => decide (∑ i : Fin n,
              evalMonomial p (Nat.sqrt p) (Nat.clog (Nat.sqrt p) n) β (X i) = 0))
        rw [heq]
        exact le_trans ((lemma5_sketch_error_bound (n := n) (p := p) hn hd X).2 hmult)
          (lemma5_error_le_half hp.pos hm_le)
      have hpow_le : (∏ k : Fin K, probEvent (unifDist (noeCoin n p)) (P (passIdx k))) ≤
          (1 / 2 : ℚ) ^ K := by
        calc
          _ ≤ ∏ _k : Fin K, (1 / 2 : ℚ) :=
                Finset.prod_le_prod₀ (fun k _ => probEvent_nonneg _ _) (fun k _ => hfac k)
          _ = (1 / 2 : ℚ) ^ K := by simp
      have hn_pow : (n : ℚ) ≤ (2 : ℚ) ^ K := by exact_mod_cast Nat.le_pow_clog (by decide) n
      have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
      have hinv : (1 / 2 : ℚ) ^ K ≤ 1 / (n : ℚ) := by
        rw [one_div, one_div, inv_pow]
        exact inv_anti₀ hn_pos hn_pow
      exact le_trans hpow_le hinv
    calc
      probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
          (fun ω => decide ((rbp.instantiate ω).eval X ≠ ∅))
          ≤ probEvent (piDist (fun _ : Fin (noeTapeLen n p) => unifDist (noeCoin n p)))
              (fun ω => decide (noeOkPrefix hn X ω K = true)) :=
            probEvent_mono _ hsub
      _ ≤ 1 / (n : ℚ) := hprod_le
      _ ≤ 2 / (n : ℚ) := by
            have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast (lt_trans Nat.zero_lt_one hn)
            exact div_le_div_of_nonneg_right (by norm_num) (le_of_lt hn_pos)

/-- Specialization of `noe_randomized_upper_bound` to `n = p ^ 2` for any prime `p ≥ 97`:
gives a `1`-way `RandObliviousMultiOutBP` of space `≤ 8 * Nat.clog 2 (p ^ 2)` and time
`≤ 13 * p ^ 2 * (Nat.clog 2 (p ^ 2) + 1)` with error probability `≤ 2 / p ^ 2`. -/
theorem noe_randomized_upper_bound_square {p : Nat} (hp : Nat.Prime p) (hp97 : 97 ≤ p) :
    ∃ (T S : Nat) (rbp : RandObliviousMultiOutBP (p ^ 2) (Fin (p ^ 2)) (Fin (p ^ 2)) T S),
      S ≤ 8 * Nat.clog 2 (p ^ 2) ∧
      T ≤ 13 * p ^ 2 * (Nat.clog 2 (p ^ 2) + 1) ∧
      ∀ X : Fin (p ^ 2) → Fin (p ^ 2), rbp.errProb X (noeSet (p ^ 2) p X) ≤ 2 / ((p ^ 2 : Nat) : ℚ) := by
  have hn : 1 < p ^ 2 := by
    have : 2 ≤ p := hp.two_le
    nlinarith
  have hdiv : p ∣ p ^ 2 := ⟨p, by ring⟩
  obtain ⟨hd, hm_le⟩ := lemma5_threshold_of_ge_97 hp97
  refine ⟨_, _, noeRandOBP (p ^ 2) p hn hp hd hdiv, le_rfl, ?_,
    fun X => noe_randomized_upper_bound hn hp hd hdiv hm_le X⟩
  have htime := noeRandOBP_time_le hn hp.pos hdiv
  have hdiv_eq : p ^ 2 / p ^ 2 = 1 := Nat.div_self (Nat.pow_pos hp.pos)
  rw [hdiv_eq, max_self, mul_one] at htime
  exact htime

end Lemma6AndCombinedUpperBound

end PNP.YZ24NOERandomizedOBPCore
