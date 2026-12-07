/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Fortnow–Lutz (2005) `s`-Gales and Log-Loss Predictors Core

This module establishes the foundational pure-`ℚ` and real-exponent theory of `s`-gales
(parameterized exactly via rational multipliers `r : ℚ` with `s = log₂ r`) and log-loss
predictors from Lance Fortnow and Jack H. Lutz (2005), *"Prediction and Dimension"*,
*Journal of Computer and System Sciences* **70**(4):570–589
(`doi:10.1016/j.jcss.2004.10.007`; STACS '02, `doi:10.1007/3-540-45435-7_26`).

## Main Components

1. **Binary Strings, Infinite Sequences, and Length-Lexicographic Enumeration:**
   Defines `BinStr := List Bool`, `BitSeq := Nat → Bool`, exact prefix extraction `prefixOf`,
   exhaustive fixed-length enumeration `allWords n`, and the exact length-lexicographic
   bijection `lexWord : Nat → BinStr` / `lexIndex : BinStr → Nat` connecting languages
   `BinStr → Bool` with infinite characteristic sequences `BitSeq`.
2. **Exact Rational `r`-Gales (`s = log₂ r`) and Martingales:**
   Defines `IsRGale`, `IsPosRGale`, `IsSuperRGale`, `IsMartingale`, `RGaleSucceeds`, and
   `RGaleSucceedsStrongly`. Proves exact level conservation `rgale_sum_level`, uniform
   strictly-positive padding `padPosRGale` (preserving success identically for `0 < r ≤ 2`),
   convex-combination stability `mixRGale`, and the exact scaling bijection
   `fl05_sgale_martingale_scaling_identity` between `r`-gales and martingales (`r = 2`).
3. **Log-Loss Predictors and Exact Kraft Conservation:**
   Defines `Predictor`, `IsValidPredictor`, `bitProb`, executable multiplicative likelihood
   `likelihood`, real cumulative log-loss `cumLogLoss`, and average log-loss rate `avgLogLoss`.
   Proves exact probability conservation `likelihood_sum_level` across all `2^n` strings of
   length `n`, positivity, additivity of cumulative log-loss, and exact Bayesian mixture
   predictors (`mixPredictor`, `mixPredictorList`) with `≤ log₂ k` total additive overhead.
4. **Exact `s`-Gale ↔ Log-Loss Predictor Duality (`fl05_gale_predictor_duality`):**
   Establishes the exact bijection between strictly positive `r`-gales with initial capital
   `c₀ > 0` and valid rational predictors via `predictorOfPosRGale` and `rgaleOfPredictor`,
   the exact identity `d w = d [] * r ^ |w| * likelihood π w`, the exact threshold equivalence
   `fl05_rgale_gt_iff_cumLogLoss_lt`, and the exact `sInf` duality
   `fl05_sgale_succeeds_iff_log_loss_inf`.
-/

namespace PNP.FL05SGaleAndLogLossPredictorCore

/-! ## Section 1: Binary Strings, Sequences, Prefixes, and Length-Lexicographic Order -/

/-- Finite binary string over `{false, true}` (definitionally `List Bool`). -/
abbrev BinStr := List Bool

/-- Infinite binary sequence `ℕ → Bool`. -/
abbrev BitSeq := Nat → Bool

/-- Prefix of length `n` of an infinite binary sequence `S`. -/
def prefixOf (S : BitSeq) (n : Nat) : BinStr :=
  (List.range n).map S

/-- The length-`0` prefix of any sequence is the empty string `[]`. -/
@[simp] theorem prefixOf_zero (S : BitSeq) : prefixOf S 0 = [] := rfl

/-- Extending a prefix from length `n` to `n + 1` appends `S n`. -/
@[simp] theorem prefixOf_succ (S : BitSeq) (n : Nat) :
    prefixOf S (n + 1) = prefixOf S n ++ [S n] := by
  simp [prefixOf, List.range_succ]

/-- The length of `prefixOf S n` is `n`. -/
@[simp] theorem prefixOf_length (S : BitSeq) (n : Nat) : (prefixOf S n).length = n := by
  simp [prefixOf]

/-- Taking the first `k` bits of `prefixOf S n` when `k ≤ n` yields `prefixOf S k`. -/
theorem take_prefixOf (S : BitSeq) {k n : Nat} (hk : k ≤ n) :
    (prefixOf S n).take k = prefixOf S k := by
  induction n with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rfl
  | succ n ih =>
      rcases Nat.eq_or_lt_of_le hk with rfl | hlt
      · simp
      · have hle : k ≤ n := Nat.lt_succ_iff.mp hlt
        rw [prefixOf_succ, List.take_append_of_le_length (by simp [hle]), ih hle]

/-- Exact finite enumeration of all `2^n` binary strings of length `n`. -/
def allWords : Nat → List BinStr
  | 0 => [[]]
  | n + 1 => (allWords n).map (· ++ [false]) ++ (allWords n).map (· ++ [true])

/-- `allWords n` has exact cardinality `2 ^ n`. -/
@[simp] theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp [allWords, ih, Nat.pow_succ, Nat.mul_two]

/-- A binary string belongs to `allWords n` iff its length equals `n`. -/
theorem mem_allWords_iff (n : Nat) (w : BinStr) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
      simp [allWords]
  | succ n ih =>
      simp only [allWords, List.mem_append, List.mem_map]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
      · intro hlen
        have hne : w ≠ [] := by intro h; simp [h] at hlen
        have hsplit := List.dropLast_append_getLast hne
        have hdrop : w.dropLast.length = n := by simp [hlen]
        cases hb : w.getLast hne
        · left
          refine ⟨w.dropLast, (ih _).mpr hdrop, ?_⟩
          simpa [hb] using hsplit
        · right
          refine ⟨w.dropLast, (ih _).mpr hdrop, ?_⟩
          simpa [hb] using hsplit

/-- `allWords n` contains no duplicate strings. -/
theorem allWords_nodup (n : Nat) : (allWords n).Nodup := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      rw [allWords, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => List.append_cancel_right h),
        ih.map (fun _ _ h => List.append_cancel_right h), ?_⟩
      intro x hx y hy hxy
      rw [List.mem_map] at hx hy
      rcases hx with ⟨u, _, rfl⟩
      rcases hy with ⟨v, _, rfl⟩
      have hlast := congrArg List.getLast? hxy
      simp at hlast

/-- Auxiliary binary value of a bitstring (MSB-first, initialized at accumulator `acc`). -/
def binValAux (acc : Nat) : BinStr → Nat
  | [] => acc
  | b :: bs => binValAux (2 * acc + if b then 1 else 0) bs

/-- Appending one bit doubles the accumulator and adds the bit value. -/
@[simp] theorem binValAux_append_singleton (acc : Nat) (w : BinStr) (b : Bool) :
    binValAux acc (w ++ [b]) = 2 * binValAux acc w + if b then 1 else 0 := by
  induction w generalizing acc with
  | nil => rfl
  | cons a rest ih => exact ih _

/-- Lower bound on `binValAux acc w` in terms of `acc` and `w.length`. -/
theorem binValAux_ge (acc : Nat) (w : BinStr) : acc * 2 ^ w.length ≤ binValAux acc w := by
  induction w generalizing acc with
  | nil => simp [binValAux]
  | cons b rest ih =>
      simp only [binValAux, List.length_cons]
      have h1 := ih (2 * acc + if b then 1 else 0)
      have h2 : acc * 2 ^ (rest.length + 1) ≤ (2 * acc + if b then 1 else 0) * 2 ^ rest.length := by
        rw [Nat.pow_succ]
        have hmul : acc * (2 ^ rest.length * 2) = 2 * acc * 2 ^ rest.length := by ring
        rw [hmul]
        exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
      exact le_trans h2 h1

/-- Strict upper bound on `binValAux acc w` in terms of `acc + 1` and `w.length`. -/
theorem binValAux_lt (acc : Nat) (w : BinStr) : binValAux acc w < (acc + 1) * 2 ^ w.length := by
  induction w generalizing acc with
  | nil => simp [binValAux]
  | cons b rest ih =>
      simp only [binValAux, List.length_cons]
      have h1 := ih (2 * acc + if b then 1 else 0)
      have hbit : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
      have h2 : (2 * acc + (if b then 1 else 0) + 1) * 2 ^ rest.length ≤
          (acc + 1) * 2 ^ (rest.length + 1) := by
        rw [Nat.pow_succ]
        have hmul : (acc + 1) * (2 ^ rest.length * 2) = (2 * acc + 2) * 2 ^ rest.length := by ring
        rw [hmul]
        exact Nat.mul_le_mul_right _ (by omega)
      exact lt_of_lt_of_le h1 h2

/-- Length-lexicographic index of a binary string `w` (`[] ↦ 0`, `[0] ↦ 1`, `[1] ↦ 2`, ...). -/
def lexIndex (w : BinStr) : Nat :=
  binValAux 1 w - 1

/-- Exact lower bound `2 ^ w.length - 1 ≤ lexIndex w`. -/
theorem two_pow_sub_one_le_lexIndex (w : BinStr) : 2 ^ w.length - 1 ≤ lexIndex w := by
  unfold lexIndex
  have h := binValAux_ge 1 w
  omega

/-- Exact upper bound `lexIndex w < 2 ^ (w.length + 1) - 1`. -/
theorem lexIndex_lt_two_pow_sub_one (w : BinStr) : lexIndex w < 2 ^ (w.length + 1) - 1 := by
  unfold lexIndex
  have h1 := binValAux_ge 1 w
  have h2 := binValAux_lt 1 w
  have hpow : 2 * 2 ^ w.length = 2 ^ (w.length + 1) := by rw [Nat.pow_succ]; ring
  omega

/-- Convenience upper bound `lexIndex w < 2 ^ (w.length + 1)`. -/
theorem lexIndex_lt_two_pow (w : BinStr) : lexIndex w < 2 ^ (w.length + 1) :=
  lt_of_lt_of_le (lexIndex_lt_two_pow_sub_one w) (Nat.sub_le _ _)

/-- Auxiliary binary decoding stripping the leading `1` from `m ≥ 1`. -/
def lexWordAux : Nat → BinStr
  | 0 => []
  | 1 => []
  | m + 2 => lexWordAux ((m + 2) / 2) ++ [decide ((m + 2) % 2 = 1)]

/-- Canonical length-lexicographic `n`-th binary string (`0 ↦ []`, `1 ↦ [false]`, `2 ↦ [true]`, ...). -/
def lexWord (n : Nat) : BinStr :=
  lexWordAux (n + 1)

/-- `binValAux 1 (lexWordAux m) = m` for every positive `m ≥ 1`. -/
theorem binValAux_lexWordAux (m : Nat) (hm : 1 ≤ m) : binValAux 1 (lexWordAux m) = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
      match m with
      | 0 => omega
      | 1 => simp [lexWordAux, binValAux]
      | k + 2 =>
          rw [lexWordAux, binValAux_append_singleton]
          have hhalf_lt : (k + 2) / 2 < k + 2 := by omega
          have hhalf_ge : 1 ≤ (k + 2) / 2 := by omega
          rw [ih ((k + 2) / 2) hhalf_lt hhalf_ge]
          have hmod : (if decide ((k + 2) % 2 = 1) then 1 else 0) = (k + 2) % 2 := by
            cases h : (k + 2) % 2 with
            | zero => simp
            | succ r =>
                have hr : r = 0 := by omega
                subst hr
                simp
          rw [hmod]
          omega

/-- `lexWordAux (binValAux 1 w) = w` for every binary string `w`. -/
theorem lexWordAux_binValAux (w : BinStr) : lexWordAux (binValAux 1 w) = w := by
  induction w using List.reverseRecOn with
  | nil => simp [lexWordAux, binValAux]
  | append_singleton w b ih =>
      rw [binValAux_append_singleton]
      have hge : 1 ≤ binValAux 1 w := by
        have h := binValAux_ge 1 w
        have hp : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
        omega
      set v := binValAux 1 w
      have hge2 : 2 ≤ 2 * v + if b then 1 else 0 := by omega
      obtain ⟨k, hk⟩ : ∃ k, 2 * v + (if b then 1 else 0) = k + 2 := ⟨2 * v + (if b then 1 else 0) - 2, by omega⟩
      rw [hk, lexWordAux, ← hk]
      have hdiv : (2 * v + if b then 1 else 0) / 2 = v := by
        cases b
        · simp
        · simp; omega
      have hmod : decide ((2 * v + if b then 1 else 0) % 2 = 1) = b := by cases b <;> simp
      rw [hdiv, hmod, ih]

/-- Left inverse: `lexIndex (lexWord n) = n`. -/
@[simp] theorem lexIndex_lexWord (n : Nat) : lexIndex (lexWord n) = n := by
  unfold lexIndex lexWord
  rw [binValAux_lexWordAux (n + 1) (by omega)]
  omega

/-- Right inverse: `lexWord (lexIndex w) = w`. -/
@[simp] theorem lexWord_lexIndex (w : BinStr) : lexWord (lexIndex w) = w := by
  unfold lexWord lexIndex
  have hge : 1 ≤ binValAux 1 w := by
    have h := binValAux_ge 1 w
    have hp : 1 ≤ 2 ^ w.length := Nat.one_le_pow _ _ (by omega)
    omega
  have hadd : binValAux 1 w - 1 + 1 = binValAux 1 w := by omega
  rw [hadd]
  exact lexWordAux_binValAux w

/-- Exact length of the `n`-th length-lexicographic string: `(lexWord n).length = Nat.log 2 (n + 1)`. -/
theorem lexWord_length (n : Nat) : (lexWord n).length = Nat.log 2 (n + 1) := by
  have h1 : 2 ^ (lexWord n).length ≤ n + 1 := by
    have h := two_pow_sub_one_le_lexIndex (lexWord n)
    rw [lexIndex_lexWord] at h
    have hp : 1 ≤ 2 ^ (lexWord n).length := Nat.one_le_pow _ _ (by omega)
    omega
  have h2 : n + 1 < 2 ^ ((lexWord n).length + 1) := by
    have h := lexIndex_lt_two_pow_sub_one (lexWord n)
    rw [lexIndex_lexWord] at h
    omega
  have hle : (lexWord n).length ≤ Nat.log 2 (n + 1) :=
    Nat.le_log_of_pow_le (by omega) h1
  have hlt : Nat.log 2 (n + 1) < (lexWord n).length + 1 :=
    Nat.log_lt_of_lt_pow (by omega) h2
  omega

/-- Characteristic infinite binary sequence of a language `L : BinStr → Bool`. -/
def charSeq (L : BinStr → Bool) : BitSeq :=
  fun n => L (lexWord n)

/-- Language `BinStr → Bool` corresponding to an infinite binary sequence `S`. -/
def langOfSeq (S : BitSeq) : BinStr → Bool :=
  fun w => S (lexIndex w)

/-- `langOfSeq (charSeq L) = L`. -/
@[simp] theorem langOfSeq_charSeq (L : BinStr → Bool) : langOfSeq (charSeq L) = L := by
  funext w
  simp [langOfSeq, charSeq]

/-- `charSeq (langOfSeq S) = S`. -/
@[simp] theorem charSeq_langOfSeq (S : BitSeq) : charSeq (langOfSeq S) = S := by
  funext n
  simp [langOfSeq, charSeq]

/-! ## Section 2: Pure-`ℚ` `r`-Gales (`s = log₂ r`), Martingales, and Scaling -/

/-- A rational betting function mapping finite binary histories to non-negative capital. -/
abbrev RGale := BinStr → ℚ

/-- Exact `r`-gale predicate (`r = 2^s`): non-negative capital satisfying
`d (w ++ [false]) + d (w ++ [true]) = r * d w` on every binary string `w`. -/
def IsRGale (r : ℚ) (d : RGale) : Prop :=
  (∀ w : BinStr, 0 ≤ d w) ∧ ∀ w : BinStr, d (w ++ [false]) + d (w ++ [true]) = r * d w

/-- Strictly positive `r`-gale predicate (`d w > 0` everywhere). -/
def IsPosRGale (r : ℚ) (d : RGale) : Prop :=
  (∀ w : BinStr, 0 < d w) ∧ ∀ w : BinStr, d (w ++ [false]) + d (w ++ [true]) = r * d w

/-- Super-`r`-gale predicate (`d (w ++ [false]) + d (w ++ [true]) ≤ r * d w`). -/
def IsSuperRGale (r : ℚ) (d : RGale) : Prop :=
  (∀ w : BinStr, 0 ≤ d w) ∧ ∀ w : BinStr, d (w ++ [false]) + d (w ++ [true]) ≤ r * d w

/-- Every strictly positive `r`-gale is an `r`-gale. -/
theorem IsPosRGale.toIsRGale {r : ℚ} {d : RGale} (h : IsPosRGale r d) : IsRGale r d :=
  ⟨fun w => le_of_lt (h.1 w), h.2⟩

/-- Every `r`-gale is a super-`r`-gale. -/
theorem IsRGale.toIsSuperRGale {r : ℚ} {d : RGale} (h : IsRGale r d) : IsSuperRGale r d :=
  ⟨h.1, fun w => le_of_eq (h.2 w)⟩

/-- Classical martingale (`r = 2`, corresponding to `s = 1`). -/
abbrev IsMartingale (d : RGale) : Prop := IsRGale 2 d

/-- Strictly positive martingale (`r = 2`, `d w > 0` everywhere). -/
abbrev IsPosMartingale (d : RGale) : Prop := IsPosRGale 2 d

/-- Capital of an `r`-gale `d` along infinite sequence `S` after `n` bits. -/
def sGaleCapital (d : RGale) (S : BitSeq) (n : Nat) : ℚ :=
  d (prefixOf S n)

/-- An `r`-gale `d` succeeds on sequence `S` iff its capital along `S` is unbounded. -/
def RGaleSucceeds (d : RGale) (S : BitSeq) : Prop :=
  ∀ M : ℚ, ∃ n : Nat, M < d (prefixOf S n)

/-- An `r`-gale `d` succeeds on a set of sequences `X` iff it succeeds on every `S ∈ X`. -/
def RGaleSucceedsOn (d : RGale) (X : Set BitSeq) : Prop :=
  ∀ S ∈ X, RGaleSucceeds d S

/-- An `r`-gale `d` strongly succeeds on `S` iff its capital diverges to `∞` along `S`. -/
def RGaleSucceedsStrongly (d : RGale) (S : BitSeq) : Prop :=
  ∀ M : ℚ, ∃ N : Nat, ∀ n ≥ N, M < d (prefixOf S n)

/-- Strong success implies standard (`limsup`) success. -/
theorem RGaleSucceedsStrongly.toSucceeds {d : RGale} {S : BitSeq}
    (h : RGaleSucceedsStrongly d S) : RGaleSucceeds d S := fun M =>
  let ⟨N, hN⟩ := h M
  ⟨N, hN N (le_refl N)⟩

/-- Helper: summing `f (u ++ [false])` and `f (u ++ [true])` across a list `ws`. -/
theorem sum_map_append_bits (f : BinStr → ℚ) (ws : List BinStr) :
    (ws.map (fun u => f (u ++ [false]))).sum + (ws.map (fun u => f (u ++ [true]))).sum =
      (ws.map (fun u => f (u ++ [false]) + f (u ++ [true]))).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
      simp only [List.map_cons, List.sum_cons]
      linarith

/-- Helper: factoring a constant scalar out of a `List.sum`. -/
theorem sum_map_mul_left (c : ℚ) (f : BinStr → ℚ) (ws : List BinStr) :
    (ws.map (fun u => c * f u)).sum = c * (ws.map f).sum := by
  induction ws with
  | nil => simp
  | cons u us ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring

/-- **Exact `r`-Gale Conservation Law (`rgale_sum_level`):**
For every `r`-gale `d` and every length `n`, the sum of `d` across all `2^n` strings of
length `n` equals exactly `r ^ n * d []`. -/
theorem rgale_sum_level {r : ℚ} {d : RGale} (hd : IsRGale r d) (n : Nat) :
    ((allWords n).map d).sum = r ^ n * d [] := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [sum_map_append_bits]
      have heq : (allWords n).map (fun u => d (u ++ [false]) + d (u ++ [true])) =
          (allWords n).map (fun u => r * d u) := by
        apply List.map_congr_left
        intro u _
        exact hd.2 u
      rw [heq, sum_map_mul_left, ih, pow_succ]
      ring

/-- No `r`-gale with `r ≤ 1` can succeed on any infinite sequence `S`. -/
theorem rgale_le_one_not_succeeds {r : ℚ} {d : RGale} (hr : r ≤ 1) (hd : IsRGale r d) (S : BitSeq) :
    ¬ RGaleSucceeds d S := by
  have hle : ∀ n : Nat, d (prefixOf S n) ≤ d [] := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [prefixOf_succ]
        have hstep : d (prefixOf S n ++ [S n]) ≤ r * d (prefixOf S n) := by
          have hsum := hd.2 (prefixOf S n)
          have h0 := hd.1 (prefixOf S n ++ [false])
          have h1 := hd.1 (prefixOf S n ++ [true])
          cases S n <;> linarith
        have hmul : r * d (prefixOf S n) ≤ 1 * d (prefixOf S n) :=
          mul_le_mul_of_nonneg_right hr (hd.1 _)
        linarith
  intro hsuc
  obtain ⟨n, hn⟩ := hsuc (d [])
  exact absurd hn (not_lt.mpr (hle n))

/-- The uniform `r`-gale `u_r(w) = (r / 2) ^ |w|` with initial capital `1`. -/
def uniformRGale (r : ℚ) (w : BinStr) : ℚ :=
  (r / 2) ^ w.length

/-- For `r > 0`, `uniformRGale r` is a strictly positive `r`-gale with initial capital `1`. -/
theorem isPosRGale_uniformRGale {r : ℚ} (hr : 0 < r) :
    IsPosRGale r (uniformRGale r) ∧ uniformRGale r [] = 1 := by
  refine ⟨⟨fun w => by unfold uniformRGale; positivity, fun w => ?_⟩, by simp [uniformRGale]⟩
  simp only [uniformRGale, List.length_append, List.length_singleton, pow_succ]
  ring

/-- Whenever `0 < r ≤ 2`, `uniformRGale r w ≤ 1` on every binary string `w`. -/
theorem uniformRGale_le_one {r : ℚ} (hr0 : 0 < r) (hr2 : r ≤ 2) (w : BinStr) :
    uniformRGale r w ≤ 1 := by
  unfold uniformRGale
  have h0 : 0 ≤ r / 2 := by linarith
  have h1 : r / 2 ≤ 1 := by linarith
  exact pow_le_one₀ h0 h1

/-- Strictly positive padding of any `r`-gale: `d'(w) = d(w) + (r / 2) ^ |w|`. -/
def padPosRGale (r : ℚ) (d : RGale) (w : BinStr) : ℚ :=
  d w + uniformRGale r w

/-- `padPosRGale r d` is always a strictly positive `r`-gale dominating `d`. -/
theorem isPosRGale_padPosRGale {r : ℚ} {d : RGale} (hr : 0 < r) (hd : IsRGale r d) :
    IsPosRGale r (padPosRGale r d) ∧ ∀ w, d w < padPosRGale r d w := by
  have hu := (isPosRGale_uniformRGale hr).1
  refine ⟨⟨fun w => add_pos_of_nonneg_of_pos (hd.1 w) (hu.1 w), fun w => ?_⟩,
    fun w => lt_add_of_pos_right (d w) (hu.1 w)⟩
  unfold padPosRGale
  have h1 := hd.2 w
  have h2 := hu.2 w
  linarith

/-- For `0 < r ≤ 2`, positive padding preserves `r`-gale success identically on every sequence. -/
theorem padPosRGale_succeeds_iff {r : ℚ} {d : RGale} (hr0 : 0 < r) (hr2 : r ≤ 2)
    (S : BitSeq) : RGaleSucceeds (padPosRGale r d) S ↔ RGaleSucceeds d S := by
  constructor
  · intro h M
    obtain ⟨n, hn⟩ := h (M + 1)
    refine ⟨n, ?_⟩
    have hu : uniformRGale r (prefixOf S n) ≤ 1 := uniformRGale_le_one hr0 hr2 _
    unfold padPosRGale at hn
    linarith
  · intro h M
    obtain ⟨n, hn⟩ := h M
    refine ⟨n, ?_⟩
    have hu : 0 < uniformRGale r (prefixOf S n) := (isPosRGale_uniformRGale hr0).1.1 _
    unfold padPosRGale
    linarith

/-- Equal-weight convex combination `(d₁ + d₂) / 2` of two `r`-gales. -/
def mixRGale (d₁ d₂ : RGale) (w : BinStr) : ℚ :=
  (d₁ w + d₂ w) / 2

/-- Convex combination preserves `IsRGale r`. -/
theorem isRGale_mixRGale {r : ℚ} {d₁ d₂ : RGale} (h₁ : IsRGale r d₁) (h₂ : IsRGale r d₂) :
    IsRGale r (mixRGale d₁ d₂) := by
  refine ⟨fun w => by unfold mixRGale; linarith [h₁.1 w, h₂.1 w], fun w => ?_⟩
  unfold mixRGale
  have e₁ := h₁.2 w
  have e₂ := h₂.2 w
  linarith

/-- Convex combination preserves `IsPosRGale r`. -/
theorem isPosRGale_mixRGale {r : ℚ} {d₁ d₂ : RGale} (h₁ : IsPosRGale r d₁) (h₂ : IsPosRGale r d₂) :
    IsPosRGale r (mixRGale d₁ d₂) := by
  refine ⟨fun w => by unfold mixRGale; linarith [h₁.1 w, h₂.1 w], fun w => ?_⟩
  unfold mixRGale
  have e₁ := h₁.2 w
  have e₂ := h₂.2 w
  linarith

/-- `mixRGale d₁ d₂` succeeds on `S` whenever either `d₁` or `d₂` succeeds on `S`. -/
theorem mixRGale_succeeds_of_or {r : ℚ} {d₁ d₂ : RGale} (h₁ : IsRGale r d₁) (h₂ : IsRGale r d₂)
    {S : BitSeq} (hs : RGaleSucceeds d₁ S ∨ RGaleSucceeds d₂ S) :
    RGaleSucceeds (mixRGale d₁ d₂) S := by
  intro M
  rcases hs with hs₁ | hs₂
  · obtain ⟨n, hn⟩ := hs₁ (2 * M)
    refine ⟨n, ?_⟩
    unfold mixRGale
    linarith [h₂.1 (prefixOf S n)]
  · obtain ⟨n, hn⟩ := hs₂ (2 * M)
    refine ⟨n, ?_⟩
    unfold mixRGale
    linarith [h₁.1 (prefixOf S n)]

/-- Rescale an `r₁`-gale `d` into an `r₂`-gale by multiplying by `(r₂ / r₁) ^ |w|`. -/
def scaleRGale (r₁ r₂ : ℚ) (d : RGale) (w : BinStr) : ℚ :=
  (r₂ / r₁) ^ w.length * d w

/-- `scaleRGale r₁ r₂ d` is an `r₂`-gale whenever `0 < r₁`, `0 ≤ r₂`, and `IsRGale r₁ d`. -/
theorem isRGale_scaleRGale {r₁ r₂ : ℚ} {d : RGale} (hr₁ : 0 < r₁) (hr₂ : 0 ≤ r₂)
    (hd : IsRGale r₁ d) : IsRGale r₂ (scaleRGale r₁ r₂ d) := by
  refine ⟨fun w => mul_nonneg (pow_nonneg (div_nonneg hr₂ (le_of_lt hr₁)) _) (hd.1 w), fun w => ?_⟩
  simp only [scaleRGale, List.length_append, List.length_singleton, pow_succ]
  have hsum := hd.2 w
  have hne : r₁ ≠ 0 := ne_of_gt hr₁
  calc
    (r₂ / r₁) ^ w.length * (r₂ / r₁) * d (w ++ [false]) +
        (r₂ / r₁) ^ w.length * (r₂ / r₁) * d (w ++ [true])
      = (r₂ / r₁) ^ w.length * (r₂ / r₁) * (d (w ++ [false]) + d (w ++ [true])) := by ring
    _ = (r₂ / r₁) ^ w.length * (r₂ / r₁) * (r₁ * d w) := by rw [hsum]
    _ = r₂ * ((r₂ / r₁) ^ w.length * d w) := by field_simp

/-- Increasing the multiplier `r₁ ≤ r₂` dominates `d` pointwise and preserves success. -/
theorem scaleRGale_ge_of_le {r₁ r₂ : ℚ} {d : RGale} (hr₁ : 0 < r₁) (hle : r₁ ≤ r₂)
    (hd : IsRGale r₁ d) (w : BinStr) : d w ≤ scaleRGale r₁ r₂ d w := by
  unfold scaleRGale
  have h1 : (1 : ℚ) ≤ r₂ / r₁ := (one_le_div hr₁).mpr hle
  have hpow : (1 : ℚ) ≤ (r₂ / r₁) ^ w.length := one_le_pow₀ h1
  nlinarith [hd.1 w]

/-- Convert an `r`-gale into an exact martingale (`r = 2`). -/
def toMartingale (r : ℚ) (d : RGale) : RGale :=
  scaleRGale r 2 d

/-- Convert a martingale (`r = 2`) into an exact `r`-gale. -/
def fromMartingale (r : ℚ) (m : RGale) : RGale :=
  scaleRGale 2 r m

/-- `toMartingale r d` is a martingale whenever `0 < r` and `IsRGale r d`. -/
theorem isMartingale_toMartingale {r : ℚ} {d : RGale} (hr : 0 < r) (hd : IsRGale r d) :
    IsMartingale (toMartingale r d) :=
  isRGale_scaleRGale hr (by norm_num) hd

/-- `fromMartingale r m` is an `r`-gale whenever `0 ≤ r` and `IsMartingale m`. -/
theorem isRGale_fromMartingale {r : ℚ} {m : RGale} (hr : 0 ≤ r) (hm : IsMartingale m) :
    IsRGale r (fromMartingale r m) :=
  isRGale_scaleRGale (by norm_num) hr hm

/-- Exact left inverse: `fromMartingale r (toMartingale r d) = d`. -/
theorem fromMartingale_toMartingale {r : ℚ} (hr : 0 < r) (d : RGale) :
    fromMartingale r (toMartingale r d) = d := by
  funext w
  unfold fromMartingale toMartingale scaleRGale
  have hne : r ≠ 0 := ne_of_gt hr
  rw [← mul_assoc, ← mul_pow]
  have hprod : (r / 2) * (2 / r) = 1 := by field_simp
  rw [hprod, one_pow, one_mul]

/-- Exact right inverse: `toMartingale r (fromMartingale r m) = m`. -/
theorem toMartingale_fromMartingale {r : ℚ} (hr : 0 < r) (m : RGale) :
    toMartingale r (fromMartingale r m) = m := by
  funext w
  unfold fromMartingale toMartingale scaleRGale
  have hne : r ≠ 0 := ne_of_gt hr
  rw [← mul_assoc, ← mul_pow]
  have hprod : (2 / r) * (r / 2) = 1 := by field_simp
  rw [hprod, one_pow, one_mul]

/-- **Exact `s`-Gale ↔ Martingale Scaling Identity (`fl05_sgale_martingale_scaling_identity`):**
For every `r > 0` with real exponent `s = log₂ r`, an `r`-gale `d` satisfies both the exact
rational scaling `d w = (r / 2) ^ |w| * toMartingale r d w` and the real-exponent identity
`(d w : ℝ) = 2 ^ ((s - 1) * |w|) * (toMartingale r d w : ℝ)`. -/
theorem fl05_sgale_martingale_scaling_identity {r : ℚ} (hr : 0 < r) (d : RGale) (w : BinStr) :
    let s : ℝ := Real.logb 2 (r : ℝ)
    d w = (r / 2) ^ w.length * toMartingale r d w ∧
      (d w : ℝ) = (2 : ℝ) ^ ((s - 1) * (w.length : ℝ)) * (toMartingale r d w : ℝ) := by
  intro s
  have hrat : d w = (r / 2) ^ w.length * toMartingale r d w := by
    have h := congrFun (fromMartingale_toMartingale hr d) w
    simpa [fromMartingale, scaleRGale] using h.symm
  refine ⟨hrat, ?_⟩
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have h2r : (2 : ℝ) ^ s = (r : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hrR
  have hbase : (2 : ℝ) ^ (s - 1) = (r : ℝ) / 2 := by
    rw [Real.rpow_sub (by norm_num : (0 : ℝ) < 2), Real.rpow_one, h2r]
  have hpow : (2 : ℝ) ^ ((s - 1) * (w.length : ℝ)) = ((r : ℝ) / 2) ^ w.length := by
    rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), hbase, Real.rpow_natCast]
  rw [hpow]
  exact_mod_cast hrat

/-- Helper: any rational `q > 1` grows above every rational threshold `M`. -/
theorem exists_pow_gt_of_one_lt {q : ℚ} (hq : 1 < q) (M : ℚ) : ∃ n : Nat, M < q ^ n := by
  set δ : ℚ := q - 1
  have hδ : 0 < δ := sub_pos.mpr hq
  have hbern : ∀ n : Nat, 1 + (n : ℚ) * δ ≤ q ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        have hq0 : 0 ≤ q := by linarith
        have h1 : (1 + (n : ℚ) * δ) * q ≤ q ^ n * q := mul_le_mul_of_nonneg_right ih hq0
        rw [pow_succ]
        have hδ2 : 0 ≤ (n : ℚ) * δ * δ := by positivity
        have hexp : (1 + (n : ℚ) * δ) * q = 1 + ((n : ℚ) + 1) * δ + (n : ℚ) * δ * δ := by
          dsimp [δ]; ring
        push_cast
        linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (M / δ)
  refine ⟨n, ?_⟩
  have hmul : M < (n : ℚ) * δ := (div_lt_iff₀ hδ).mp hn
  linarith [hbern n]

/-- **Sub-Unity `r`-Gale to Martingale Amplification (`rgale_lt_two_martingale_succeeds`):**
Whenever `0 < r < 2`, if an `r`-gale `d` succeeds on `S`, its corresponding martingale
`toMartingale r d` succeeds on `S` (in fact amplified by `(2 / r) ^ n`). -/
theorem rgale_lt_two_martingale_succeeds {r : ℚ} {d : RGale} (hr0 : 0 < r) (hr2 : r < 2)
    (hd : IsRGale r d) {S : BitSeq} (hs : RGaleSucceeds d S) :
    RGaleSucceeds (toMartingale r d) S := by
  intro M
  obtain ⟨n, hn⟩ := hs M
  refine ⟨n, ?_⟩
  have hge := scaleRGale_ge_of_le hr0 (le_of_lt hr2) hd (prefixOf S n)
  exact lt_of_lt_of_le hn hge

/-! ## Section 3: Concrete Log-Loss Predictors and Exact Kraft Conservation -/

/-- A rational predictor assigns to each history `w` a probability `π w ∈ (0, 1) ∩ ℚ`
for the next bit being `true`. -/
abbrev Predictor := BinStr → ℚ

/-- Validity predicate: every next-bit probability lies strictly in `(0, 1)`. -/
def IsValidPredictor (π : Predictor) : Prop :=
  ∀ w : BinStr, 0 < π w ∧ π w < 1

/-- Probability assigned by predictor `π` to bit `b` given history `w`. -/
def bitProb (π : Predictor) (w : BinStr) (b : Bool) : ℚ :=
  if b then π w else 1 - π w

/-- Next-bit probability of `false` is `1 - π w`. -/
@[simp] theorem bitProb_false (π : Predictor) (w : BinStr) :
    bitProb π w false = 1 - π w := rfl

/-- Next-bit probability of `true` is `π w`. -/
@[simp] theorem bitProb_true (π : Predictor) (w : BinStr) :
    bitProb π w true = π w := rfl

/-- Next-bit probabilities sum to `1` at every history `w`. -/
@[simp] theorem bitProb_add (π : Predictor) (w : BinStr) :
    bitProb π w false + bitProb π w true = 1 := by
  simp [bitProb]

/-- For a valid predictor, `bitProb π w b` lies strictly in `(0, 1)`. -/
theorem bitProb_pos_and_lt_one {π : Predictor} (hπ : IsValidPredictor π) (w : BinStr) (b : Bool) :
    0 < bitProb π w b ∧ bitProb π w b < 1 := by
  have ⟨h0, h1⟩ := hπ w
  cases b <;> simp only [bitProb_false, bitProb_true] <;> constructor <;> linarith

/-- Executable prefix-threaded helper for multiplicative likelihood `L_π(w)`. -/
def likelihoodAux (π : Predictor) : BinStr → BinStr → ℚ
  | _, [] => 1
  | pref, b :: rest => bitProb π pref b * likelihoodAux π (pref ++ [b]) rest

/-- Multiplicative likelihood `L_π(w) = ∏_{i < |w|} bitProb π (w|_{<i}) w_i`. -/
def likelihood (π : Predictor) (w : BinStr) : ℚ :=
  likelihoodAux π [] w

/-- The likelihood of the empty history is `1`. -/
@[simp] theorem likelihood_nil (π : Predictor) : likelihood π [] = 1 := rfl

/-- Appending one bit to the suffix multiplies `likelihoodAux` by `bitProb`. -/
theorem likelihoodAux_append_singleton (π : Predictor) (pref w : BinStr) (b : Bool) :
    likelihoodAux π pref (w ++ [b]) = likelihoodAux π pref w * bitProb π (pref ++ w) b := by
  induction w generalizing pref with
  | nil => simp [likelihoodAux]
  | cons a rest ih =>
      simp only [List.cons_append, likelihoodAux]
      rw [ih (pref ++ [a]), List.append_assoc, List.singleton_append]
      ring

/-- Exact one-step multiplicative recurrence for `likelihood`. -/
@[simp] theorem likelihood_append_singleton (π : Predictor) (w : BinStr) (b : Bool) :
    likelihood π (w ++ [b]) = likelihood π w * bitProb π w b := by
  simpa [likelihood] using likelihoodAux_append_singleton π [] w b

/-- Splitting `likelihood` at `u ++ v` multiplies `likelihood π u` by `likelihoodAux π u v`. -/
theorem likelihood_append (π : Predictor) (u v : BinStr) :
    likelihood π (u ++ v) = likelihood π u * likelihoodAux π u v := by
  induction v using List.reverseRecOn with
  | nil => simp [likelihoodAux]
  | append_singleton v b ih =>
      rw [← List.append_assoc, likelihood_append_singleton, ih, likelihoodAux_append_singleton]
      ring

/-- Every valid predictor has strictly positive likelihood `≤ 1` on every binary string. -/
theorem likelihood_pos_and_le_one {π : Predictor} (hπ : IsValidPredictor π) (w : BinStr) :
    0 < likelihood π w ∧ likelihood π w ≤ 1 := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      rw [likelihood_append_singleton]
      have ⟨hp, hl⟩ := bitProb_pos_and_lt_one hπ w b
      refine ⟨mul_pos ih.1 hp, ?_⟩
      calc
        likelihood π w * bitProb π w b ≤ 1 * 1 :=
          mul_le_mul ih.2 (le_of_lt hl) (le_of_lt hp) (by norm_num)
        _ = 1 := one_mul 1

/-- **Exact Kraft / Probability Conservation (`likelihood_sum_level`):**
For every predictor `π : BinStr → ℚ` and every length `n`,
`∑_{w ∈ {0,1}^n} L_π(w) = 1`. -/
theorem likelihood_sum_level (π : Predictor) (n : Nat) :
    ((allWords n).map (likelihood π)).sum = 1 := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
      simp only [allWords, List.map_append, List.sum_append, List.map_map, Function.comp_def]
      rw [sum_map_append_bits]
      have heq : (allWords n).map (fun u => likelihood π (u ++ [false]) + likelihood π (u ++ [true])) =
          (allWords n).map (likelihood π) := by
        apply List.map_congr_left
        intro u _
        rw [likelihood_append_singleton, likelihood_append_singleton, ← mul_add, bitProb_add, mul_one]
      rw [heq, ih]

/-- Real cumulative log-loss of predictor `π` on finite string `w`: `-log₂ L_π(w)`. -/
noncomputable def cumLogLoss (π : Predictor) (w : BinStr) : ℝ :=
  - Real.logb 2 (likelihood π w : ℝ)

/-- Average per-symbol log-loss of predictor `π` on prefix `S|_{<n}`. -/
noncomputable def avgLogLoss (π : Predictor) (S : BitSeq) (n : Nat) : ℝ :=
  cumLogLoss π (prefixOf S n) / (n : ℝ)

/-- Cumulative log-loss on the empty string is `0`. -/
@[simp] theorem cumLogLoss_nil (π : Predictor) : cumLogLoss π [] = 0 := by
  simp [cumLogLoss]

/-- Cumulative log-loss is non-negative for every valid predictor. -/
theorem cumLogLoss_nonneg {π : Predictor} (hπ : IsValidPredictor π) (w : BinStr) :
    0 ≤ cumLogLoss π w := by
  have ⟨hp, hl⟩ := likelihood_pos_and_le_one hπ w
  have hpR : (0 : ℝ) < (likelihood π w : ℝ) := Rat.cast_pos.mpr hp
  have hlR : (likelihood π w : ℝ) ≤ 1 := by exact_mod_cast hl
  have hlog : Real.logb 2 (likelihood π w : ℝ) ≤ 0 :=
    Real.logb_nonpos (by norm_num) (le_of_lt hpR) hlR
  unfold cumLogLoss
  linarith

/-- Average log-loss is non-negative for every valid predictor. -/
theorem avgLogLoss_nonneg {π : Predictor} (hπ : IsValidPredictor π) (S : BitSeq) (n : Nat) :
    0 ≤ avgLogLoss π S n :=
  div_nonneg (cumLogLoss_nonneg hπ _) (Nat.cast_nonneg n)

/-- Cumulative log-loss is strictly additive per bit:
`cumLogLoss π (w ++ [b]) = cumLogLoss π w - log₂ (bitProb π w b)`. -/
theorem cumLogLoss_append_singleton {π : Predictor} (hπ : IsValidPredictor π)
    (w : BinStr) (b : Bool) :
    cumLogLoss π (w ++ [b]) = cumLogLoss π w - Real.logb 2 (bitProb π w b : ℝ) := by
  unfold cumLogLoss
  rw [likelihood_append_singleton, Rat.cast_mul]
  have h1 : (likelihood π w : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr (likelihood_pos_and_le_one hπ w).1)
  have h2 : (bitProb π w b : ℝ) ≠ 0 := ne_of_gt (Rat.cast_pos.mpr (bitProb_pos_and_lt_one hπ w b).1)
  rw [Real.logb_mul h1 h2]
  ring

/-- Predictor `π` achieves `liminf` log-loss rate `≤ s` on sequence `S`
(for every `ε > 0`, `avgLogLoss π S n < s + ε` for infinitely many `n`). -/
def BeatsLogLossRate (π : Predictor) (S : BitSeq) (s : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : Nat, ∃ n : Nat, N ≤ n ∧ 0 < n ∧ avgLogLoss π S n < s + ε

/-- Predictor `π` achieves `liminf` log-loss rate `≤ s` on every sequence in `X`. -/
def BeatsLogLossRateOn (π : Predictor) (X : Set BitSeq) (s : ℝ) : Prop :=
  ∀ S ∈ X, BeatsLogLossRate π S s

/-- Monotonicity of `BeatsLogLossRate` in the target rate `s`. -/
theorem BeatsLogLossRate.mono {π : Predictor} {S : BitSeq} {s₁ s₂ : ℝ}
    (h : BeatsLogLossRate π S s₁) (hle : s₁ ≤ s₂) : BeatsLogLossRate π S s₂ := by
  intro ε hε N
  obtain ⟨n, hN, hpos, hlt⟩ := h ε hε N
  exact ⟨n, hN, hpos, by linarith⟩

/-! ## Section 4: Exact `s`-Gale ↔ Log-Loss Predictor Duality -/

/-- Forward map from a strictly positive `r`-gale `d` to its rational predictor
`π(w) = d(w1) / (r * d(w))`. -/
def predictorOfPosRGale (r : ℚ) (d : RGale) (w : BinStr) : ℚ :=
  d (w ++ [true]) / (r * d w)

/-- Backward map from a rational predictor `π` to the `r`-gale with initial capital `c₀`:
`d(w) = c₀ * r ^ |w| * L_π(w)`. -/
def rgaleOfPredictor (r c₀ : ℚ) (π : Predictor) (w : BinStr) : ℚ :=
  c₀ * r ^ w.length * likelihood π w

/-- `predictorOfPosRGale r d` is a valid predictor for every strictly positive `r`-gale. -/
theorem isValidPredictor_predictorOfPosRGale {r : ℚ} {d : RGale} (hr : 0 < r)
    (hd : IsPosRGale r d) : IsValidPredictor (predictorOfPosRGale r d) := by
  intro w
  unfold predictorOfPosRGale
  have hdw : 0 < d w := hd.1 w
  have hd0 : 0 < d (w ++ [false]) := hd.1 (w ++ [false])
  have hd1 : 0 < d (w ++ [true]) := hd.1 (w ++ [true])
  have hden : 0 < r * d w := mul_pos hr hdw
  have hsum : d (w ++ [false]) + d (w ++ [true]) = r * d w := hd.2 w
  refine ⟨div_pos hd1 hden, (div_lt_one hden).mpr ?_⟩
  linarith

/-- `rgaleOfPredictor r c₀ π` is a strictly positive `r`-gale with initial capital `c₀`. -/
theorem isPosRGale_rgaleOfPredictor {r c₀ : ℚ} {π : Predictor} (hr : 0 < r) (hc : 0 < c₀)
    (hπ : IsValidPredictor π) :
    IsPosRGale r (rgaleOfPredictor r c₀ π) ∧ rgaleOfPredictor r c₀ π [] = c₀ := by
  refine ⟨⟨fun w => mul_pos (mul_pos hc (pow_pos hr _)) (likelihood_pos_and_le_one hπ w).1,
    fun w => ?_⟩, by simp [rgaleOfPredictor]⟩
  simp only [rgaleOfPredictor, List.length_append, List.length_singleton,
    likelihood_append_singleton, pow_succ]
  have hsum := bitProb_add π w
  calc
    c₀ * (r ^ w.length * r) * (likelihood π w * bitProb π w false) +
        c₀ * (r ^ w.length * r) * (likelihood π w * bitProb π w true)
      = r * (c₀ * r ^ w.length * likelihood π w) * (bitProb π w false + bitProb π w true) := by ring
    _ = r * (c₀ * r ^ w.length * likelihood π w) := by rw [hsum, mul_one]

/-- **Exact Likelihood Representation of Positive `r`-Gales (`fl05_pos_rgale_eq_likelihood`):**
Every strictly positive `r`-gale satisfies
`d w = d [] * r ^ w.length * likelihood (predictorOfPosRGale r d) w`. -/
theorem fl05_pos_rgale_eq_likelihood {r : ℚ} {d : RGale} (hr : 0 < r) (hd : IsPosRGale r d)
    (w : BinStr) :
    d w = d [] * r ^ w.length * likelihood (predictorOfPosRGale r d) w := by
  induction w using List.reverseRecOn with
  | nil => simp
  | append_singleton w b ih =>
      simp only [List.length_append, List.length_singleton, likelihood_append_singleton, pow_succ]
      have hrne : r ≠ 0 := ne_of_gt hr
      have hdwne : d w ≠ 0 := ne_of_gt (hd.1 w)
      have hbit : bitProb (predictorOfPosRGale r d) w b = d (w ++ [b]) / (r * d w) := by
        cases b
        · simp only [bitProb_false, predictorOfPosRGale]
          have hsum := hd.2 w
          field_simp
          linarith
        · rfl
      rw [hbit]
      calc
        d (w ++ [b]) = r * d w * (d (w ++ [b]) / (r * d w)) := by field_simp
        _ = r * (d [] * r ^ w.length * likelihood (predictorOfPosRGale r d) w) *
              (d (w ++ [b]) / (r * d w)) := by rw [← ih]
        _ = d [] * (r ^ w.length * r) *
              (likelihood (predictorOfPosRGale r d) w * (d (w ++ [b]) / (r * d w))) := by ring

/-- Specialization to positive martingales (`r = 2`):
`d w = d [] * 2 ^ |w| * likelihood (predictorOfPosRGale 2 d) w`. -/
theorem fl05_pos_martingale_eq_likelihood {d : RGale} (hd : IsPosMartingale d) (w : BinStr) :
    d w = d [] * 2 ^ w.length * likelihood (predictorOfPosRGale 2 d) w :=
  fl05_pos_rgale_eq_likelihood (by norm_num) hd w

/-- Exact round-trip: `predictorOfPosRGale r (rgaleOfPredictor r c₀ π) = π`. -/
theorem predictorOfPosRGale_rgaleOfPredictor {r c₀ : ℚ} {π : Predictor}
    (hr : 0 < r) (hc : 0 < c₀) (hπ : IsValidPredictor π) :
    predictorOfPosRGale r (rgaleOfPredictor r c₀ π) = π := by
  funext w
  unfold predictorOfPosRGale rgaleOfPredictor
  simp only [List.length_append, List.length_singleton, likelihood_append_singleton,
    bitProb, ite_true, pow_succ]
  have h1 : c₀ ≠ 0 := ne_of_gt hc
  have h2 : r ≠ 0 := ne_of_gt hr
  have h3 : r ^ w.length ≠ 0 := pow_ne_zero _ h2
  have h4 : likelihood π w ≠ 0 := ne_of_gt (likelihood_pos_and_le_one hπ w).1
  field_simp

/-- **Exact Bijective Equivalence (`fl05_gale_predictor_duality`):**
For every `r > 0` and initial capital `c₀ > 0`, `predictorOfPosRGale r` and
`rgaleOfPredictor r c₀` form an exact bijection between strictly positive `r`-gales with
`d [] = c₀` and valid rational predictors, with exact capital identity
`d w = c₀ * r ^ |w| * L_π(w)`. -/
theorem fl05_gale_predictor_duality {r c₀ : ℚ} (hr : 0 < r) (hc : 0 < c₀) :
    (∀ d : RGale, IsPosRGale r d → d [] = c₀ →
      IsValidPredictor (predictorOfPosRGale r d) ∧
        rgaleOfPredictor r c₀ (predictorOfPosRGale r d) = d) ∧
    (∀ π : Predictor, IsValidPredictor π →
      IsPosRGale r (rgaleOfPredictor r c₀ π) ∧
        rgaleOfPredictor r c₀ π [] = c₀ ∧
        predictorOfPosRGale r (rgaleOfPredictor r c₀ π) = π) := by
  refine ⟨fun d hd hc0 => ⟨isValidPredictor_predictorOfPosRGale hr hd, ?_⟩,
    fun π hπ => ?_⟩
  · funext w
    unfold rgaleOfPredictor
    rw [← hc0]
    exact (fl05_pos_rgale_eq_likelihood hr hd w).symm
  · have ⟨hpos, h0⟩ := isPosRGale_rgaleOfPredictor hr hc hπ
    exact ⟨hpos, h0, predictorOfPosRGale_rgaleOfPredictor hr hc hπ⟩

/-- **Exact Capital-vs-Log-Loss Threshold Equivalence (`fl05_rgale_gt_iff_cumLogLoss_lt`):**
For `r > 0`, `c₀ > 0`, valid predictor `π`, and threshold `M > 0`:
`M < rgaleOfPredictor r c₀ π w ↔ cumLogLoss π w < |w| * log₂ r + log₂ c₀ - log₂ M`. -/
theorem fl05_rgale_gt_iff_cumLogLoss_lt {r c₀ : ℚ} {π : Predictor}
    (hr : 0 < r) (hc : 0 < c₀) (hπ : IsValidPredictor π) (w : BinStr) {M : ℝ} (hM : 0 < M) :
    M < (rgaleOfPredictor r c₀ π w : ℝ) ↔
      cumLogLoss π w < (w.length : ℝ) * Real.logb 2 (r : ℝ) +
        Real.logb 2 (c₀ : ℝ) - Real.logb 2 M := by
  have hrR : (0 : ℝ) < (r : ℝ) := Rat.cast_pos.mpr hr
  have hcR : (0 : ℝ) < (c₀ : ℝ) := Rat.cast_pos.mpr hc
  have hLR : (0 : ℝ) < (likelihood π w : ℝ) := Rat.cast_pos.mpr (likelihood_pos_and_le_one hπ w).1
  have hval : (rgaleOfPredictor r c₀ π w : ℝ) =
      (c₀ : ℝ) * (r : ℝ) ^ w.length * (likelihood π w : ℝ) := by
    unfold rgaleOfPredictor
    push_cast
    rfl
  have hpos : (0 : ℝ) < (rgaleOfPredictor r c₀ π w : ℝ) := by
    rw [hval]; positivity
  rw [← Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2) hM hpos]
  rw [hval, Real.logb_mul (by positivity) (ne_of_gt hLR),
    Real.logb_mul (ne_of_gt hcR) (by positivity), Real.logb_pow]
  unfold cumLogLoss
  constructor <;> intro h <;> linarith

/-- **Forward Rate Duality (`fl05_sgale_succeeds_imp_beats_log_loss`):**
If `rgaleOfPredictor r c₀ π` succeeds on `S`, then `π` achieves `avgLogLoss π S n < log₂ r`
infinitely often (hence `BeatsLogLossRate π S (Real.logb 2 r)`). -/
theorem fl05_sgale_succeeds_imp_beats_log_loss {r c₀ : ℚ} {π : Predictor}
    (hr : 0 < r) (hc : 0 < c₀) (hπ : IsValidPredictor π) {S : BitSeq}
    (hsuc : RGaleSucceeds (rgaleOfPredictor r c₀ π) S) :
    BeatsLogLossRate π S (Real.logb 2 (r : ℝ)) := by
  intro ε hε N
  -- Find a threshold exceeding `c₀` and all capitals at indices `< max N 1`.
  let K : Nat := max N 1
  let B : ℚ := ((List.range K).map (fun k => rgaleOfPredictor r c₀ π (prefixOf S k))).foldl max c₀
  have hB_ge_c0 : c₀ ≤ B := by
    have hfold : ∀ (l : List ℚ) (init : ℚ), init ≤ l.foldl max init := by
      intro l
      induction l with
      | nil => intro init; exact le_refl _
      | cons a as ih =>
          intro init
          exact le_trans (le_max_left init a) (ih (max init a))
    exact hfold _ _
  have hB_ge_mem : ∀ k < K, rgaleOfPredictor r c₀ π (prefixOf S k) ≤ B := by
    have hfold_mem : ∀ (l : List ℚ) (init x : ℚ), x ∈ l → x ≤ l.foldl max init := by
      intro l
      induction l with
      | nil => intro _ _ hx; cases hx
      | cons a as ih =>
          intro init x hx
          rcases List.mem_cons.mp hx with rfl | htail
          · have hbase : ∀ (m : List ℚ) (y : ℚ), y ≤ m.foldl max y := by
              intro m
              induction m with
              | nil => intro y; exact le_refl _
              | cons b bs ihb => intro y; exact le_trans (le_max_left y b) (ihb (max y b))
            exact le_trans (le_max_right init x) (hbase as (max init x))
          · exact ih (max init a) x htail
    intro k hk
    apply hfold_mem
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩
  obtain ⟨n, hn⟩ := hsuc B
  have hnK : K ≤ n := by
    by_contra hlt
    exact absurd hn (not_lt.mpr (hB_ge_mem n (Nat.lt_of_not_ge hlt)))
  have hN_le : N ≤ n := le_trans (le_max_left N 1) hnK
  have hn_pos : 0 < n := lt_of_lt_of_le (by omega) (le_trans (le_max_right N 1) hnK)
  have hgt_c0 : (c₀ : ℝ) < (rgaleOfPredictor r c₀ π (prefixOf S n) : ℝ) := by
    exact_mod_cast lt_of_le_of_lt hB_ge_c0 hn
  have hcum := (fl05_rgale_gt_iff_cumLogLoss_lt hr hc hπ (prefixOf S n) (Rat.cast_pos.mpr hc)).mp hgt_c0
  rw [prefixOf_length, add_sub_cancel_right] at hcum
  have havg : avgLogLoss π S n < Real.logb 2 (r : ℝ) := by
    unfold avgLogLoss
    have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    exact (div_lt_iff₀ hnR).mpr (by linarith)
  exact ⟨n, hN_le, hn_pos, by linarith⟩

/-- **Converse Rate Duality (`fl05_beats_log_loss_lt_imp_sgale_succeeds`):**
If `π` achieves `BeatsLogLossRate π S s` with `s < log₂ r`, then `rgaleOfPredictor r c₀ π`
succeeds on `S`. -/
theorem fl05_beats_log_loss_lt_imp_sgale_succeeds {r c₀ : ℚ} {π : Predictor}
    (hr : 0 < r) (hc : 0 < c₀) (hπ : IsValidPredictor π) {S : BitSeq} {s : ℝ}
    (hbeat : BeatsLogLossRate π S s) (hlt : s < Real.logb 2 (r : ℝ)) :
    RGaleSucceeds (rgaleOfPredictor r c₀ π) S := by
  intro M
  let M' : ℝ := max (M : ℝ) 1
  have hM'_pos : (0 : ℝ) < M' := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let δ : ℝ := (Real.logb 2 (r : ℝ) - s) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt ((Real.logb 2 M' - Real.logb 2 (c₀ : ℝ)) / δ)
  obtain ⟨n, hNn, hn_pos, havg⟩ := hbeat δ hδ (max N 1)
  refine ⟨n, ?_⟩
  have hnR : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  have hN_le_n : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast le_trans (le_max_left N 1) hNn
  have hmul : Real.logb 2 M' - Real.logb 2 (c₀ : ℝ) < (n : ℝ) * δ := by
    have h1 : Real.logb 2 M' - Real.logb 2 (c₀ : ℝ) < (N : ℝ) * δ := (div_lt_iff₀ hδ).mp hN
    have h2 : (N : ℝ) * δ ≤ (n : ℝ) * δ := mul_le_mul_of_nonneg_right hN_le_n (le_of_lt hδ)
    linarith
  have hcum : cumLogLoss π (prefixOf S n) < (s + δ) * (n : ℝ) := by
    unfold avgLogLoss at havg
    exact (div_lt_iff₀ hnR).mp havg
  have hkey : cumLogLoss π (prefixOf S n) <
      ((prefixOf S n).length : ℝ) * Real.logb 2 (r : ℝ) +
        Real.logb 2 (c₀ : ℝ) - Real.logb 2 M' := by
    rw [prefixOf_length]
    have hδeq : Real.logb 2 (r : ℝ) - (s + δ) = δ := by dsimp [δ]; ring
    nlinarith
  have hgtR : M' < (rgaleOfPredictor r c₀ π (prefixOf S n) : ℝ) :=
    (fl05_rgale_gt_iff_cumLogLoss_lt hr hc hπ (prefixOf S n) hM'_pos).mpr hkey
  have hMR : (M : ℝ) < (rgaleOfPredictor r c₀ π (prefixOf S n) : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hgtR
  exact_mod_cast hMR

/-- **Exact Single-Predictor `sInf` Duality (`fl05_sgale_succeeds_iff_log_loss_inf`):**
For any valid rational predictor `π`, initial capital `c₀ > 0`, and sequence `S`, the infimum
exponent `log₂ r` (`r ≥ 1`) at which `rgaleOfPredictor r c₀ π` succeeds on `S` equals the
infimum log-loss rate beaten by `π` on `S` (provided the predictor achieves some finite rate,
e.g. any rate `≤ 1` or any arbitrary rate). -/
theorem fl05_sgale_succeeds_iff_log_loss_inf {c₀ : ℚ} {π : Predictor}
    (hc : 0 < c₀) (hπ : IsValidPredictor π) (S : BitSeq)
    (hnonempty : ∃ s : ℝ, 0 ≤ s ∧ BeatsLogLossRate π S s) :
    sInf { s : ℝ | ∃ r : ℚ, 1 ≤ r ∧ Real.logb 2 (r : ℝ) = s ∧
        RGaleSucceeds (rgaleOfPredictor r c₀ π) S } =
      sInf { s : ℝ | 0 ≤ s ∧ BeatsLogLossRate π S s } := by
  set A : Set ℝ := { s : ℝ | ∃ r : ℚ, 1 ≤ r ∧ Real.logb 2 (r : ℝ) = s ∧
    RGaleSucceeds (rgaleOfPredictor r c₀ π) S }
  set B : Set ℝ := { s : ℝ | 0 ≤ s ∧ BeatsLogLossRate π S s }
  have hB_nonempty : B.Nonempty := hnonempty
  have hB_bdd : BddBelow B := ⟨0, fun _ hx => hx.1⟩
  have hA_sub_B : A ⊆ B := by
    rintro s ⟨r, hr1, rfl, hsuc⟩
    have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
    refine ⟨Real.logb_nonneg (by norm_num) (by exact_mod_cast hr1),
      fl05_sgale_succeeds_imp_beats_log_loss hr0 hc hπ hsuc⟩
  have hA_nonempty : A.Nonempty := by
    obtain ⟨s, hs0, hbeat⟩ := hB_nonempty
    obtain ⟨r, hr_gt, _⟩ := exists_rat_btwn (show (2 : ℝ) ^ s < (2 : ℝ) ^ (s + 1) from
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
    have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs0
    have hr1R : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt h1_le_pow hr_gt
    have hr1 : (1 : ℚ) ≤ r := le_of_lt (by exact_mod_cast hr1R)
    have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
    have hlt : s < Real.logb 2 (r : ℝ) := by
      have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos (by norm_num) s) (lt_trans zero_lt_one hr1R)).mpr hr_gt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    exact ⟨Real.logb 2 (r : ℝ), r, hr1, rfl,
      fl05_beats_log_loss_lt_imp_sgale_succeeds hr0 hc hπ hbeat hlt⟩
  have hA_bdd : BddBelow A := ⟨0, fun _ hx => (hA_sub_B hx).1⟩
  apply le_antisymm
  · refine le_csInf hB_nonempty fun s hs => ?_
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨r, hr_gt, hr_lt⟩ := exists_rat_btwn (show (2 : ℝ) ^ s < (2 : ℝ) ^ (s + ε) from
      Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith))
    have h1_le_pow : (1 : ℝ) ≤ (2 : ℝ) ^ s := Real.one_le_rpow (by norm_num) hs.1
    have hr1R : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt h1_le_pow hr_gt
    have hr1 : (1 : ℚ) ≤ r := le_of_lt (by exact_mod_cast hr1R)
    have hr0 : (0 : ℚ) < r := lt_of_lt_of_le zero_lt_one hr1
    have hlt_lo : s < Real.logb 2 (r : ℝ) := by
      have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (Real.rpow_pos_of_pos (by norm_num) s) (lt_trans zero_lt_one hr1R)).mpr hr_gt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hlt_hi : Real.logb 2 (r : ℝ) < s + ε := by
      have hlog := (Real.logb_lt_logb_iff (by norm_num : (1 : ℝ) < 2)
        (lt_trans zero_lt_one hr1R) (Real.rpow_pos_of_pos (by norm_num) (s + ε))).mpr hr_lt
      rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
    have hmem : Real.logb 2 (r : ℝ) ∈ A :=
      ⟨r, hr1, rfl, fl05_beats_log_loss_lt_imp_sgale_succeeds hr0 hc hπ hs.2 hlt_lo⟩
    exact le_trans (csInf_le hA_bdd hmem) (le_of_lt hlt_hi)
  · exact csInf_le_csInf hB_bdd hA_nonempty hA_sub_B

/-! ## Section 5: Exact Bayesian Mixture Predictors (`mixPredictor`, `mixPredictorList`) -/

/-- Exact equal-weight Bayesian mixture of two predictors `π₁` and `π₂`:
weights each next-bit forecast by the predictor's cumulative likelihood on `w`. -/
def mixPredictor (π₁ π₂ : Predictor) (w : BinStr) : ℚ :=
  (likelihood π₁ w * π₁ w + likelihood π₂ w * π₂ w) / (likelihood π₁ w + likelihood π₂ w)

/-- `mixPredictor π₁ π₂` is a valid predictor whenever `π₁` and `π₂` are valid. -/
theorem isValidPredictor_mixPredictor {π₁ π₂ : Predictor}
    (h₁ : IsValidPredictor π₁) (h₂ : IsValidPredictor π₂) :
    IsValidPredictor (mixPredictor π₁ π₂) := by
  intro w
  unfold mixPredictor
  have hL₁ := (likelihood_pos_and_le_one h₁ w).1
  have hL₂ := (likelihood_pos_and_le_one h₂ w).1
  have ⟨p₁0, p₁1⟩ := h₁ w
  have ⟨p₂0, p₂1⟩ := h₂ w
  have hden : 0 < likelihood π₁ w + likelihood π₂ w := add_pos hL₁ hL₂
  refine ⟨div_pos (add_pos (mul_pos hL₁ p₁0) (mul_pos hL₂ p₂0)) hden, (div_lt_one hden).mpr ?_⟩
  nlinarith

/-- One-step bit probability of `mixPredictor π₁ π₂` equals the likelihood-weighted average. -/
theorem bitProb_mixPredictor {π₁ π₂ : Predictor}
    (h₁ : IsValidPredictor π₁) (h₂ : IsValidPredictor π₂) (w : BinStr) (b : Bool) :
    bitProb (mixPredictor π₁ π₂) w b =
      (likelihood π₁ w * bitProb π₁ w b + likelihood π₂ w * bitProb π₂ w b) /
        (likelihood π₁ w + likelihood π₂ w) := by
  have hden : likelihood π₁ w + likelihood π₂ w ≠ 0 :=
    ne_of_gt (add_pos (likelihood_pos_and_le_one h₁ w).1 (likelihood_pos_and_le_one h₂ w).1)
  cases b
  · simp only [bitProb_false, mixPredictor]
    field_simp
    ring
  · simp only [bitProb_true, mixPredictor]

/-- **Exact Mixture Likelihood Identity (`likelihood_mixPredictor`):**
For valid predictors `π₁, π₂` and every string `w`,
`L_{mix(π₁, π₂)}(w) = (L_{π₁}(w) + L_{π₂}(w)) / 2`. -/
theorem likelihood_mixPredictor {π₁ π₂ : Predictor}
    (h₁ : IsValidPredictor π₁) (h₂ : IsValidPredictor π₂) (w : BinStr) :
    likelihood (mixPredictor π₁ π₂) w = (likelihood π₁ w + likelihood π₂ w) / 2 := by
  induction w using List.reverseRecOn with
  | nil => simp [likelihood, likelihoodAux]
  | append_singleton w b ih =>
      rw [likelihood_append_singleton, ih, bitProb_mixPredictor h₁ h₂ w b,
        likelihood_append_singleton, likelihood_append_singleton]
      have hden : likelihood π₁ w + likelihood π₂ w ≠ 0 :=
        ne_of_gt (add_pos (likelihood_pos_and_le_one h₁ w).1 (likelihood_pos_and_le_one h₂ w).1)
      field_simp

/-- **Exact 1-Bit Cumulative Log-Loss Bound (`cumLogLoss_mixPredictor_le`):**
Mixing two valid predictors incurs at most `1` total bit of cumulative log-loss overhead
relative to the better of the two predictors on every finite string `w`. -/
theorem cumLogLoss_mixPredictor_le {π₁ π₂ : Predictor}
    (h₁ : IsValidPredictor π₁) (h₂ : IsValidPredictor π₂) (w : BinStr) :
    cumLogLoss (mixPredictor π₁ π₂) w ≤ min (cumLogLoss π₁ w) (cumLogLoss π₂ w) + 1 := by
  have hL₁ : (0 : ℝ) < (likelihood π₁ w : ℝ) := Rat.cast_pos.mpr (likelihood_pos_and_le_one h₁ w).1
  have hL₂ : (0 : ℝ) < (likelihood π₂ w : ℝ) := Rat.cast_pos.mpr (likelihood_pos_and_le_one h₂ w).1
  have hmix : (likelihood (mixPredictor π₁ π₂) w : ℝ) =
      ((likelihood π₁ w : ℝ) + (likelihood π₂ w : ℝ)) / 2 := by
    rw [likelihood_mixPredictor h₁ h₂ w]; push_cast; rfl
  have hbound : ∀ (a b : ℝ), 0 < a → 0 < b →
      -Real.logb 2 ((a + b) / 2) ≤ -Real.logb 2 a + 1 := by
    intro a b ha hb
    have hle : a / 2 ≤ (a + b) / 2 := by linarith
    have hlog := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2) (by positivity) (by positivity)).mpr hle
    rw [Real.logb_div (ne_of_gt ha) (by norm_num), Real.logb_self_eq_one (by norm_num)] at hlog
    linarith
  have hbound₁ : cumLogLoss (mixPredictor π₁ π₂) w ≤ cumLogLoss π₁ w + 1 := by
    unfold cumLogLoss; rw [hmix]; exact hbound _ _ hL₁ hL₂
  have hbound₂ : cumLogLoss (mixPredictor π₁ π₂) w ≤ cumLogLoss π₂ w + 1 := by
    unfold cumLogLoss; rw [hmix, add_comm]; exact hbound _ _ hL₂ hL₁
  rcases min_cases (cumLogLoss π₁ w) (cumLogLoss π₂ w) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]; exact hbound₁
  · rw [h]; exact hbound₂

/-- Generalized `k`-way equal-weight Bayesian mixture of a list of predictors `πs`. -/
def mixPredictorList (πs : List Predictor) (w : BinStr) : ℚ :=
  (πs.map (fun π => likelihood π w * π w)).sum / (πs.map (fun π => likelihood π w)).sum

/-- Helper: strict positivity of the sum of positive likelihoods across a non-empty list. -/
theorem sum_likelihood_pos {πs : List Predictor} (hne : πs ≠ [])
    (hvalid : ∀ π ∈ πs, IsValidPredictor π) (w : BinStr) :
    0 < (πs.map (fun π => likelihood π w)).sum := by
  induction πs with
  | nil => exact absurd rfl hne
  | cons π rest ih =>
      simp only [List.map_cons, List.sum_cons]
      have h1 := (likelihood_pos_and_le_one (hvalid π (List.mem_cons_self ..)) w).1
      cases rest with
      | nil => simpa using h1
      | cons π' rest' =>
          have h2 := ih (List.cons_ne_nil _ _) (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
          linarith

/-- `mixPredictorList πs` is a valid predictor for every non-empty list of valid predictors. -/
theorem isValidPredictor_mixPredictorList {πs : List Predictor} (hne : πs ≠ [])
    (hvalid : ∀ π ∈ πs, IsValidPredictor π) : IsValidPredictor (mixPredictorList πs) := by
  intro w
  unfold mixPredictorList
  have hden := sum_likelihood_pos hne hvalid w
  have hnum_pos : 0 < (πs.map (fun π => likelihood π w * π w)).sum := by
    clear hden
    induction πs with
    | nil => exact absurd rfl hne
    | cons π rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have h1 : 0 < likelihood π w * π w :=
          mul_pos (likelihood_pos_and_le_one (hvalid π (List.mem_cons_self ..)) w).1
            (hvalid π (List.mem_cons_self ..) w).1
        cases rest with
        | nil => simpa using h1
        | cons π' rest' =>
            have h2 := ih (List.cons_ne_nil _ _) (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
            linarith
  have hnum_lt : (πs.map (fun π => likelihood π w * π w)).sum <
      (πs.map (fun π => likelihood π w)).sum := by
    clear hden hnum_pos
    induction πs with
    | nil => exact absurd rfl hne
    | cons π rest ih =>
        simp only [List.map_cons, List.sum_cons]
        have hL := (likelihood_pos_and_le_one (hvalid π (List.mem_cons_self ..)) w).1
        have hp := (hvalid π (List.mem_cons_self ..) w).2
        have h1 : likelihood π w * π w < likelihood π w := by nlinarith
        cases rest with
        | nil => simpa using h1
        | cons π' rest' =>
            have h2 := ih (List.cons_ne_nil _ _) (fun p hp => hvalid p (List.mem_cons_of_mem _ hp))
            linarith
  exact ⟨div_pos hnum_pos hden, (div_lt_one hden).mpr hnum_lt⟩

/-- One-step bit probability of `mixPredictorList πs`. -/
theorem bitProb_mixPredictorList {πs : List Predictor} (hne : πs ≠ [])
    (hvalid : ∀ π ∈ πs, IsValidPredictor π) (w : BinStr) (b : Bool) :
    bitProb (mixPredictorList πs) w b =
      (πs.map (fun π => likelihood π w * bitProb π w b)).sum /
        (πs.map (fun π => likelihood π w)).sum := by
  have hden : (πs.map (fun π => likelihood π w)).sum ≠ 0 := ne_of_gt (sum_likelihood_pos hne hvalid w)
  cases b
  · simp only [bitProb_false, mixPredictorList]
    have hsub : (πs.map (fun π => likelihood π w * (1 - π w))).sum =
        (πs.map (fun π => likelihood π w)).sum - (πs.map (fun π => likelihood π w * π w)).sum := by
      clear hne hvalid hden
      induction πs with
      | nil => simp
      | cons π rest ih =>
          simp only [List.map_cons, List.sum_cons, ih]
          ring
    rw [hsub]
    field_simp
  · simp only [bitProb_true, mixPredictorList]

/-- **Exact `k`-Way Mixture Likelihood Identity (`likelihood_mixPredictorList`):**
For any non-empty list `πs` of valid predictors and any binary string `w`,
`L_{mix(πs)}(w) = (1 / |πs|) * ∑_{π ∈ πs} L_π(w)`. -/
theorem likelihood_mixPredictorList {πs : List Predictor} (hne : πs ≠ [])
    (hvalid : ∀ π ∈ πs, IsValidPredictor π) (w : BinStr) :
    likelihood (mixPredictorList πs) w =
      (πs.map (fun π => likelihood π w)).sum / (πs.length : ℚ) := by
  induction w using List.reverseRecOn with
  | nil =>
      have hlen : (πs.length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (List.length_pos_of_ne_nil hne))
      have hones : (πs.map (fun π => likelihood π [])).sum = (πs.length : ℚ) := by
        clear hne hvalid hlen
        induction πs with
        | nil => simp
        | cons _ rest ih =>
            simp only [likelihood_nil, List.map_cons, List.sum_cons, List.length_cons,
              Nat.cast_add, Nat.cast_one]
            simp only [likelihood_nil] at ih
            linarith
      rw [likelihood_nil, hones, div_self hlen]
  | append_singleton w b ih =>
      rw [likelihood_append_singleton, ih, bitProb_mixPredictorList hne hvalid w b]
      have hden : (πs.map (fun π => likelihood π w)).sum ≠ 0 :=
        ne_of_gt (sum_likelihood_pos hne hvalid w)
      have hlen : (πs.length : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (List.length_pos_of_ne_nil hne))
      have hmap : (πs.map (fun π => likelihood π w * bitProb π w b)) =
          (πs.map (fun π => likelihood π (w ++ [b]))) := by
        apply List.map_congr_left
        intro π _
        exact (likelihood_append_singleton π w b).symm
      rw [hmap]
      field_simp

end PNP.FL05SGaleAndLogLossPredictorCore
