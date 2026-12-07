/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Infix
import Mathlib.Data.Nat.GCD.Basic

/-!
# Word Periodicity, Fine–Wilf Periodicity Lemma, and Exact Sharpness

This module develops the core theory of finite and infinite word periodicity following
N. J. Fine and H. S. Wilf (*Uniqueness theorems for periodic functions*, *Proc. Amer. Math. Soc.*
16(1):109–114, 1965, `doi:10.1090/s0002-9939-1965-0174934-9`) together with classical structural
corollaries in combinatorics on words:

1. **Periods, Borders, and Minimal Period:** `HasPeriod w p`, border duality
   (`hasPeriod_iff_isBorder`), slice closure (`hasPeriod_take`, `hasPeriod_drop`,
   `hasPeriod_infix`), and the computable smallest positive period `minPeriod w`.
2. **Word Powers, Cyclic Shifts, Conjugacy, and Primitivity:** `wordPow`, `rotate`, equivalence
   relation `IsConjugate`, and primitive words `IsPrimitive`.
3. **Fine & Wilf's Periodicity Lemma:**
   - Finite-word version (`fw65_fine_wilf_periodicity`) over an arbitrary alphabet `α`: any word of
     length at least `p + q - Nat.gcd p q` with periods `p` and `q` has period `Nat.gcd p q`.
   - Infinite-sequence version (`fw65_fine_wilf_infinite`) and the uniqueness theorem
     (`fw65_periodic_fn_uniqueness`): two periodic sequences of periods `p` and `q` agreeing on
     their first `p + q - Nat.gcd p q` entries coincide everywhere.
4. **Lyndon–Schützenberger Structural Corollaries:** Commuting words share a common power
   (`fw65_commuting_words_common_power`), equal positive powers share a common root
   (`fw65_equal_powers_common_root`), the conjugacy equation `u ++ z = z ++ v`
   (`fw65_conjugate_equation`), and unique primitive roots (`exists_unique_primitive_root`).
5. **Exact Sharpness (`fw65_fine_wilf_sharp`):** A constructive Euclidean generator
   `fineWilfExtremal p q : List Bool` of exact length `p + q - Nat.gcd p q - 1` possessing both
   periods `p` and `q` while failing period `Nat.gcd p q`, for all `p, q` with `¬ p ∣ q` and
   `¬ q ∣ p`.
-/

namespace PNP.FW65WordPeriodicityCore

/-! ## Section 1: Word Periods, Borders, and Minimal Period -/

/-- A word `w : List α` has period `p` iff `p > 0` and every symbol at index `i` matches the
symbol at index `i + p` whenever `i + p < w.length` (equivalently `i < w.length - p`). -/
def HasPeriod {α : Type*} (w : List α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ i < w.length - p, w[i]? = w[i + p]?

instance instDecidableHasPeriod {α : Type*} [DecidableEq α] (w : List α) (p : ℕ) :
    Decidable (HasPeriod w p) := by
  unfold HasPeriod
  infer_instance

/-- Characterization of `HasPeriod w p` using the explicit inequality `i + p < w.length`. -/
theorem hasPeriod_iff_getElem? {α : Type*} (w : List α) (p : ℕ) :
    HasPeriod w p ↔ 0 < p ∧ ∀ i : ℕ, i + p < w.length → w[i]? = w[i + p]? := by
  unfold HasPeriod
  constructor
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i hi => h i (by omega)⟩
  · rintro ⟨hp, h⟩
    exact ⟨hp, fun i hi => h i (by omega)⟩

/-- Direct `getElem?` elimination rule for `HasPeriod w p`. -/
theorem hasPeriod_getElem? {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p)
    {i : ℕ} (hi : i + p < w.length) : w[i]? = w[i + p]? :=
  h.2 i (by omega)

/-- Characterization of `HasPeriod w p` using total indexing `w[i]` and `w[i + p]`. -/
theorem hasPeriod_iff_getElem {α : Type*} (w : List α) (p : ℕ) :
    HasPeriod w p ↔
      0 < p ∧ ∀ (i : ℕ) (h : i + p < w.length), w[i]'(by omega) = w[i + p]'h := by
  rw [hasPeriod_iff_getElem?]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    have hEq := h i hi
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi] at hEq
    exact Option.some.inj hEq
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hi]
    exact congrArg some (h i hi)

/-- Direct total-indexing elimination rule for `HasPeriod w p`. -/
theorem hasPeriod_getElem {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p)
    {i : ℕ} (hi : i + p < w.length) : w[i]'(by omega) = w[i + p]'hi :=
  ((hasPeriod_iff_getElem w p).mp h).2 i hi

/-- Prefix-suffix characterization of periodicity: `HasPeriod w p` holds iff `0 < p` and the
prefix `w.take (w.length - p)` equals the suffix `w.drop p`. -/
theorem hasPeriod_iff_take_eq_drop {α : Type*} (w : List α) (p : ℕ) :
    HasPeriod w p ↔ 0 < p ∧ w.take (w.length - p) = w.drop p := by
  rw [hasPeriod_iff_getElem?]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    apply List.ext_getElem?
    intro i
    rw [List.getElem?_take, List.getElem?_drop]
    by_cases hi : i < w.length - p
    · simp only [hi, ↓reduceIte]
      have hEq := h i (by omega)
      simpa [Nat.add_comm] using hEq
    · simp only [hi, ↓reduceIte]
      symm
      exact List.getElem?_eq_none (by omega)
  · rintro ⟨hp, h⟩
    refine ⟨hp, fun i hi => ?_⟩
    have hEq := congrArg (fun l => l[i]?) h
    have hlt : i < w.length - p := by omega
    rw [List.getElem?_take, List.getElem?_drop] at hEq
    simp only [hlt, ↓reduceIte] at hEq
    simpa [Nat.add_comm] using hEq

/-- Every positive integer `p ≥ w.length` is trivially a period of `w`. -/
theorem hasPeriod_of_ge_length {α : Type*} (w : List α) {p : ℕ} (hp : 0 < p)
    (hlen : w.length ≤ p) : HasPeriod w p :=
  ⟨hp, fun _ hi => by omega⟩

/-- Every nonempty word has its own length as a period. -/
theorem hasPeriod_length {α : Type*} {w : List α} (hw : w ≠ []) : HasPeriod w w.length :=
  hasPeriod_of_ge_length w (List.length_pos_iff.mpr hw) (Nat.le_refl _)

/-- The empty word has every positive integer `p` as a period. -/
theorem hasPeriod_nil {α : Type*} {p : ℕ} (hp : 0 < p) : HasPeriod ([] : List α) p :=
  ⟨hp, fun _ hi => by simp at hi⟩

/-- Periodicity is inherited by every prefix `w.take n`. -/
theorem hasPeriod_take {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p) (n : ℕ) :
    HasPeriod (w.take n) p := by
  rw [hasPeriod_iff_getElem?] at h ⊢
  refine ⟨h.1, fun i hi => ?_⟩
  rw [List.length_take] at hi
  have h1 : i < n := by omega
  have h2 : i + p < n := by omega
  rw [List.getElem?_take, List.getElem?_take]
  simp only [h1, h2, ↓reduceIte]
  exact h.2 i (by omega)

/-- Periodicity is inherited by every suffix `w.drop n`. -/
theorem hasPeriod_drop {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p) (n : ℕ) :
    HasPeriod (w.drop n) p := by
  rw [hasPeriod_iff_getElem?] at h ⊢
  refine ⟨h.1, fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem?_drop, List.getElem?_drop]
  have hEq := h.2 (n + i) (by omega)
  simpa [Nat.add_assoc] using hEq

/-- Periodicity is inherited by every contiguous factor (infix) of `w`. -/
theorem hasPeriod_infix {α : Type*} {u w : List α} {p : ℕ} (hin : u <:+: w)
    (h : HasPeriod w p) : HasPeriod u p := by
  rcases hin with ⟨s, t, rfl⟩
  have h1 : HasPeriod (u ++ t) p := by
    have hd := hasPeriod_drop h s.length
    simpa [List.append_assoc] using hd
  have h2 := hasPeriod_take h1 u.length
  simpa using h2

/-- Multi-step shift invariance: a `p`-periodic word agrees at `i` and `i + k * p`. -/
theorem hasPeriod_add_mul {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p) :
    ∀ (k i : ℕ), i + k * p < w.length → w[i]? = w[i + k * p]?
  | 0, _, _ => by simp
  | k + 1, i, hi => by
      have ih := hasPeriod_add_mul h k i (by
        have : k * p ≤ (k + 1) * p := Nat.mul_le_mul_right p (Nat.le_succ k)
        omega)
      have hstep := hasPeriod_getElem? h (i := i + k * p) (by
        have : (k + 1) * p = k * p + p := Nat.succ_mul k p
        omega)
      have harith : i + (k + 1) * p = i + k * p + p := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [harith]
      exact ih.trans hstep

/-- Remainder invariance: if `HasPeriod w p` and `i < w.length`, then `w[i]? = w[i % p]?`. -/
theorem hasPeriod_mod {α : Type*} {w : List α} {p : ℕ} (h : HasPeriod w p) {i : ℕ}
    (hi : i < w.length) : w[i]? = w[i % p]? := by
  have hdiv : i % p + (i / p) * p = i := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod i p
  have hEq := hasPeriod_add_mul h (i / p) (i % p) (by omega)
  rw [hdiv] at hEq
  exact hEq.symm

/-- Every positive multiple of a period is again a period. -/
theorem hasPeriod_of_dvd {α : Type*} {w : List α} {d p : ℕ} (hd : HasPeriod w d)
    (hp : 0 < p) (hdvd : d ∣ p) : HasPeriod w p := by
  rcases hdvd with ⟨k, rfl⟩
  rw [hasPeriod_iff_getElem?]
  refine ⟨hp, fun i hi => ?_⟩
  rw [Nat.mul_comm] at hi ⊢
  exact hasPeriod_add_mul hd k i hi

/-- A proper border of `w` is a word `u` that is simultaneously a prefix and a suffix of `w`
with strictly smaller length `u.length < w.length`. -/
def IsBorder {α : Type*} (u w : List α) : Prop :=
  u <+: w ∧ u <:+ w ∧ u.length < w.length

/-- Period–border duality: for `0 < p ≤ w.length`, `w` has period `p` iff `w.take (w.length - p)`
is a proper border of `w`. -/
theorem hasPeriod_iff_isBorder {α : Type*} (w : List α) {p : ℕ} (hp : 0 < p)
    (hle : p ≤ w.length) :
    HasPeriod w p ↔ IsBorder (w.take (w.length - p)) w := by
  rw [hasPeriod_iff_take_eq_drop]
  constructor
  · rintro ⟨_, heq⟩
    refine ⟨List.take_prefix _ _, ?_, ?_⟩
    · rw [heq]
      exact List.drop_suffix _ _
    · rw [List.length_take]
      omega
  · rintro ⟨_, hsuf, _⟩
    refine ⟨hp, ?_⟩
    rcases hsuf with ⟨t, ht⟩
    have htlen : t.length = p := by
      have h1 := congrArg List.length ht
      rw [List.length_append, List.length_take] at h1
      omega
    have hdrop := congrArg (List.drop p) ht
    have hdrop' : List.drop t.length (t ++ w.take (w.length - p)) = List.drop t.length w := by
      simpa [htlen] using hdrop
    rw [List.drop_left, htlen] at hdrop'
    exact hdrop'

/-- Border–period duality: `u` is a proper border of `w` iff `u <+: w`, `u.length < w.length`,
and `w` has period `w.length - u.length`. -/
theorem isBorder_iff_hasPeriod {α : Type*} (u w : List α) :
    IsBorder u w ↔ u <+: w ∧ u.length < w.length ∧ HasPeriod w (w.length - u.length) := by
  constructor
  · rintro ⟨hpre, hsuf, hlt⟩
    have hp : 0 < w.length - u.length := by omega
    have hle : w.length - u.length ≤ w.length := Nat.sub_le _ _
    have hu : w.take (w.length - (w.length - u.length)) = u := by
      have hsub : w.length - (w.length - u.length) = u.length := by omega
      rw [hsub]
      rcases hpre with ⟨t, rfl⟩
      simp
    refine ⟨hpre, hlt, (hasPeriod_iff_isBorder w hp hle).mpr ?_⟩
    rw [hu]
    exact ⟨hpre, hsuf, hlt⟩
  · rintro ⟨hpre, hlt, hper⟩
    have hp : 0 < w.length - u.length := by omega
    have hle : w.length - u.length ≤ w.length := Nat.sub_le _ _
    have hb := (hasPeriod_iff_isBorder w hp hle).mp hper
    have hu : w.take (w.length - (w.length - u.length)) = u := by
      have hsub : w.length - (w.length - u.length) = u.length := by omega
      rw [hsub]
      rcases hpre with ⟨t, rfl⟩
      simp
    rw [hu] at hb
    exact hb

/-- Bounded linear search helper for `minPeriod`, scanning `p = start, ..., limit`. -/
def minPeriodAux {α : Type*} [DecidableEq α] (w : List α) : ℕ → ℕ → ℕ
  | p, 0 => p
  | p, fuel + 1 => if HasPeriod w p then p else minPeriodAux w (p + 1) fuel

private theorem minPeriodAux_spec {α : Type*} [DecidableEq α] (w : List α) :
    ∀ (fuel p : ℕ), 0 < p → HasPeriod w (p + fuel) →
      HasPeriod w (minPeriodAux w p fuel) ∧
      p ≤ minPeriodAux w p fuel ∧
      minPeriodAux w p fuel ≤ p + fuel ∧
      ∀ q, p ≤ q → HasPeriod w q → minPeriodAux w p fuel ≤ q
  | 0, p, _, htop => by
      simp only [minPeriodAux, Nat.add_zero] at htop ⊢
      exact ⟨htop, Nat.le_refl _, Nat.le_refl _, fun _ hq _ => hq⟩
  | fuel + 1, p, hp, htop => by
      simp only [minPeriodAux]
      by_cases hcur : HasPeriod w p
      · simp only [hcur, ↓reduceIte]
        exact ⟨trivial, Nat.le_refl _, by omega, fun _ hq _ => hq⟩
      · simp only [hcur, ↓reduceIte]
        have htop' : HasPeriod w ((p + 1) + fuel) := by
          have : (p + 1) + fuel = p + (fuel + 1) := by omega
          rw [this]
          exact htop
        obtain ⟨hper, hge, hle, hmin⟩ := minPeriodAux_spec w fuel (p + 1) (by omega) htop'
        refine ⟨hper, by omega, by omega, fun q hq hqp => ?_⟩
        by_cases hqp_eq : q = p
        · subst hqp_eq
          exact absurd hqp hcur
        · exact hmin q (by omega) hqp

/-- The smallest positive period of a word `w` (equal to `1` for `w = []`). -/
def minPeriod {α : Type*} [DecidableEq α] (w : List α) : ℕ :=
  if w.length = 0 then 1 else minPeriodAux w 1 (w.length - 1)

/-- `minPeriod w` is always a positive period of `w`. -/
theorem hasPeriod_minPeriod {α : Type*} [DecidableEq α] (w : List α) :
    HasPeriod w (minPeriod w) := by
  unfold minPeriod
  split_ifs with h0
  · rw [List.length_eq_zero_iff.mp h0]
    exact hasPeriod_nil Nat.one_pos
  · have htop : HasPeriod w (1 + (w.length - 1)) := by
      have h1 : 1 + (w.length - 1) = w.length := by omega
      rw [h1]
      exact hasPeriod_length (fun hw => h0 (by simp [hw]))
    exact (minPeriodAux_spec w (w.length - 1) 1 Nat.one_pos htop).1

/-- `minPeriod w` is always strictly positive. -/
theorem minPeriod_pos {α : Type*} [DecidableEq α] (w : List α) : 0 < minPeriod w :=
  (hasPeriod_minPeriod w).1

/-- Minimality: `minPeriod w` is bounded above by every period of `w`. -/
theorem minPeriod_le {α : Type*} [DecidableEq α] {w : List α} {p : ℕ} (hp : HasPeriod w p) :
    minPeriod w ≤ p := by
  unfold minPeriod
  split_ifs with h0
  · exact hp.1
  · have htop : HasPeriod w (1 + (w.length - 1)) := by
      have h1 : 1 + (w.length - 1) = w.length := by omega
      rw [h1]
      exact hasPeriod_length (fun hw => h0 (by simp [hw]))
    exact (minPeriodAux_spec w (w.length - 1) 1 Nat.one_pos htop).2.2.2 p hp.1 hp

/-- For every nonempty word `w`, `minPeriod w ≤ w.length`. -/
theorem minPeriod_le_length {α : Type*} [DecidableEq α] {w : List α} (hw : w ≠ []) :
    minPeriod w ≤ w.length :=
  minPeriod_le (hasPeriod_length hw)

/-! ## Section 2: Word Powers, Cyclic Shifts, Conjugacy, and Primitivity -/

/-- The `k`-fold concatenation `u^k` of a word `u`. -/
def wordPow {α : Type*} (u : List α) : ℕ → List α
  | 0 => []
  | k + 1 => u ++ wordPow u k

/-- `wordPow u 0 = []`. -/
@[simp] theorem wordPow_zero {α : Type*} (u : List α) : wordPow u 0 = [] := rfl

/-- `wordPow u 1 = u`. -/
@[simp] theorem wordPow_one {α : Type*} (u : List α) : wordPow u 1 = u :=
  List.append_nil u

/-- Length of a word power: `(wordPow u k).length = k * u.length`. -/
@[simp] theorem wordPow_length {α : Type*} (u : List α) :
    ∀ k : ℕ, (wordPow u k).length = k * u.length
  | 0 => by simp
  | k + 1 => by
      simp only [wordPow, List.length_append, wordPow_length u k, Nat.succ_mul]
      omega

/-- Additive exponent law: `wordPow u (a + b) = wordPow u a ++ wordPow u b`. -/
theorem wordPow_add {α : Type*} (u : List α) :
    ∀ a b : ℕ, wordPow u (a + b) = wordPow u a ++ wordPow u b
  | 0, b => by simp
  | a + 1, b => by
      rw [Nat.add_right_comm, wordPow, wordPow, wordPow_add u a b, List.append_assoc]

/-- Commutativity of a word with its own powers: `u ++ wordPow u k = wordPow u k ++ u`. -/
theorem wordPow_comm_single {α : Type*} (u : List α) :
    ∀ k : ℕ, u ++ wordPow u k = wordPow u k ++ u
  | 0 => by simp
  | k + 1 => by
      calc u ++ wordPow u (k + 1)
          = u ++ (u ++ wordPow u k) := rfl
        _ = u ++ (wordPow u k ++ u) := by rw [wordPow_comm_single u k]
        _ = (u ++ wordPow u k) ++ u := by rw [List.append_assoc]
        _ = wordPow u (k + 1) ++ u := rfl

/-- Right-recursion identity for `wordPow`. -/
theorem wordPow_succ_right {α : Type*} (u : List α) (k : ℕ) :
    wordPow u (k + 1) = wordPow u k ++ u :=
  wordPow_comm_single u k

/-- Multiplicative exponent law: `wordPow (wordPow u a) b = wordPow u (b * a)`. -/
theorem wordPow_mul {α : Type*} (u : List α) (a : ℕ) :
    ∀ b : ℕ, wordPow (wordPow u a) b = wordPow u (b * a)
  | 0 => by simp
  | b + 1 => by
      rw [wordPow, wordPow_mul u a b, ← wordPow_add, Nat.succ_mul, Nat.add_comm]

/-- A power of the empty word is empty. -/
@[simp] theorem wordPow_nil {α : Type*} : ∀ k : ℕ, wordPow ([] : List α) k = []
  | 0 => rfl
  | k + 1 => by simp [wordPow, wordPow_nil k]

/-- Indexing into a word power reduces modulo `u.length`. -/
theorem wordPow_getElem? {α : Type*} {u : List α} (hu : u ≠ []) :
    ∀ (k i : ℕ), i < k * u.length → (wordPow u k)[i]? = u[i % u.length]?
  | 0, _, hi => by simp at hi
  | k + 1, i, hi => by
      have hpos : 0 < u.length := List.length_pos_iff.mpr hu
      simp only [wordPow]
      by_cases hlt : i < u.length
      · rw [List.getElem?_append_left hlt, Nat.mod_eq_of_lt hlt]
      · rw [List.getElem?_append_right (by omega)]
        have hi' : i - u.length < k * u.length := by
          rw [Nat.succ_mul] at hi
          omega
        rw [wordPow_getElem? hu k (i - u.length) hi']
        have hmod : (i - u.length) % u.length = i % u.length := by
          have hadd : i = (i - u.length) + u.length := by omega
          conv_rhs => rw [hadd]
          rw [Nat.add_mod_right]
        rw [hmod]

/-- Every power of a nonempty word `u` has period `u.length`. -/
theorem hasPeriod_wordPow {α : Type*} {u : List α} (hu : u ≠ []) (k : ℕ) :
    HasPeriod (wordPow u k) u.length := by
  have hpos : 0 < u.length := List.length_pos_iff.mpr hu
  rw [hasPeriod_iff_getElem?]
  refine ⟨hpos, fun i hi => ?_⟩
  rw [wordPow_length] at hi
  rw [wordPow_getElem? hu k i (by omega), wordPow_getElem? hu k (i + u.length) hi,
    Nat.add_mod_right]

/-- If `w` has period `d` and `d ∣ w.length`, then `w` is an exact power of `w.take d`. -/
theorem eq_wordPow_take_of_hasPeriod_of_dvd {α : Type*} {w : List α} {d : ℕ}
    (hd : HasPeriod w d) (hdvd : d ∣ w.length) :
    w = wordPow (w.take d) (w.length / d) := by
  rcases hdvd with ⟨k, hk⟩
  have hpos : 0 < d := hd.1
  have hdiv : w.length / d = k := by
    rw [hk, Nat.mul_div_cancel_left k hpos]
  rw [hdiv]
  cases k with
  | zero =>
      simp only [Nat.mul_zero] at hk
      exact List.length_eq_zero_iff.mp hk
  | succ k' =>
      have hdle : d ≤ w.length := by
        rw [hk]
        exact Nat.le_mul_of_pos_right d (Nat.succ_pos k')
      have htlen : (w.take d).length = d := by
        rw [List.length_take]
        omega
      have htne : w.take d ≠ [] := by
        intro hnil
        have hlen := congrArg List.length hnil
        rw [htlen, List.length_nil] at hlen
        omega
      apply List.ext_getElem?
      intro i
      by_cases hi : i < w.length
      · have hi' : i < (k' + 1) * (w.take d).length := by
          rw [htlen, Nat.mul_comm]
          omega
        rw [wordPow_getElem? htne (k' + 1) i hi', htlen]
        have hmodlt : i % d < d := Nat.mod_lt i hpos
        rw [List.getElem?_take]
        simp only [hmodlt, ↓reduceIte]
        exact hasPeriod_mod hd hi
      · rw [List.getElem?_eq_none (by omega)]
        symm
        apply List.getElem?_eq_none
        rw [wordPow_length, htlen, Nat.mul_comm]
        omega

/-- Left cyclic shift of a word `w` by `k` positions. -/
def rotate {α : Type*} (w : List α) (k : ℕ) : List α :=
  if w.length = 0 then [] else w.drop (k % w.length) ++ w.take (k % w.length)

/-- Rotating the empty word yields the empty word. -/
@[simp] theorem rotate_nil {α : Type*} (k : ℕ) : rotate ([] : List α) k = [] := by
  simp [rotate]

/-- Rotating by `0` leaves `w` unchanged. -/
@[simp] theorem rotate_zero {α : Type*} (w : List α) : rotate w 0 = w := by
  unfold rotate
  split_ifs with h0
  · exact (List.length_eq_zero_iff.mp h0).symm
  · simp

/-- Cyclic rotation preserves word length. -/
@[simp] theorem rotate_length {α : Type*} (w : List α) (k : ℕ) : (rotate w k).length = w.length := by
  unfold rotate
  split_ifs with h0
  · exact h0.symm
  · have hlt : k % w.length < w.length := Nat.mod_lt k (Nat.pos_of_ne_zero h0)
    rw [List.length_append, List.length_drop, List.length_take]
    omega

/-- Indexing into `rotate w k` shifts indices by `k` modulo `w.length`. -/
theorem rotate_getElem? {α : Type*} (w : List α) (k i : ℕ) (hi : i < w.length) :
    (rotate w k)[i]? = w[(k + i) % w.length]? := by
  have hne : w.length ≠ 0 := by omega
  have hpos : 0 < w.length := by omega
  unfold rotate
  simp only [hne, ↓reduceIte]
  set r := k % w.length with hr_def
  have hrlt : r < w.length := Nat.mod_lt k hpos
  have hdroplen : (w.drop r).length = w.length - r := List.length_drop
  by_cases h1 : i < w.length - r
  · rw [List.getElem?_append_left (by omega), List.getElem?_drop]
    have hmod : (k + i) % w.length = r + i := by
      rw [Nat.add_mod, ← hr_def, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
  · have hsublt : i - (w.length - r) < r := by omega
    rw [List.getElem?_append_right (by omega), hdroplen, List.getElem?_take]
    simp only [hsublt, ↓reduceIte]
    have hmod : (k + i) % w.length = i - (w.length - r) := by
      have hsub : r + i = w.length + (i - (w.length - r)) := by omega
      rw [Nat.add_mod, ← hr_def, Nat.mod_eq_of_lt hi, hsub, Nat.add_mod_left,
        Nat.mod_eq_of_lt (by omega)]
    rw [hmod]

/-- Composition law for cyclic shifts: `rotate (rotate w j) k = rotate w (j + k)`. -/
theorem rotate_add {α : Type*} (w : List α) (j k : ℕ) :
    rotate (rotate w j) k = rotate w (j + k) := by
  apply List.ext_getElem?
  intro i
  by_cases hi : i < w.length
  · have hi' : i < (rotate w j).length := by rw [rotate_length]; exact hi
    rw [rotate_getElem? (rotate w j) k i hi', rotate_length,
      rotate_getElem? w j ((k + i) % w.length) (Nat.mod_lt _ (by omega)),
      rotate_getElem? w (j + k) i hi]
    congr 1
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  · rw [List.getElem?_eq_none (by rw [rotate_length, rotate_length]; omega),
      List.getElem?_eq_none (by rw [rotate_length]; omega)]

/-- Two words `u` and `v` are conjugate iff one is a cyclic shift of the other:
`∃ x y, u = x ++ y ∧ v = y ++ x`. -/
def IsConjugate {α : Type*} (u v : List α) : Prop :=
  ∃ x y : List α, u = x ++ y ∧ v = y ++ x

/-- Exact equivalence between conjugacy and existence of a cyclic shift `rotate`. -/
theorem isConjugate_iff_exists_rotate {α : Type*} (u v : List α) :
    IsConjugate u v ↔ ∃ k : ℕ, v = rotate u k := by
  constructor
  · rintro ⟨x, y, rfl, rfl⟩
    cases h0 : (x ++ y).length with
    | zero =>
        have hxy : x ++ y = [] := List.length_eq_zero_iff.mp h0
        rcases List.append_eq_nil_iff.mp hxy with ⟨rfl, rfl⟩
        exact ⟨0, rfl⟩
    | succ n =>
        refine ⟨x.length, ?_⟩
        unfold rotate
        have hne : (x ++ y).length ≠ 0 := by omega
        simp only [hne, ↓reduceIte]
        by_cases hy : y = []
        · subst hy
          simp [Nat.mod_self]
        · have hxlt : x.length < (x ++ y).length := by
            rw [List.length_append]
            have : 0 < y.length := List.length_pos_iff.mpr hy
            omega
          rw [Nat.mod_eq_of_lt hxlt, List.drop_left, List.take_left]
  · rintro ⟨k, rfl⟩
    unfold rotate
    split_ifs with h0
    · have hu : u = [] := List.length_eq_zero_iff.mp h0
      subst hu
      exact ⟨[], [], rfl, rfl⟩
    · refine ⟨u.take (k % u.length), u.drop (k % u.length), ?_, rfl⟩
      exact (List.take_append_drop _ _).symm

/-- Conjugacy is reflexive. -/
theorem isConjugate_refl {α : Type*} (u : List α) : IsConjugate u u :=
  ⟨u, [], by simp, by simp⟩

/-- Conjugacy is symmetric. -/
theorem isConjugate_symm {α : Type*} {u v : List α} (h : IsConjugate u v) : IsConjugate v u := by
  rcases h with ⟨x, y, rfl, rfl⟩
  exact ⟨y, x, rfl, rfl⟩

/-- Conjugacy is transitive. -/
theorem isConjugate_trans {α : Type*} {u v w : List α}
    (h1 : IsConjugate u v) (h2 : IsConjugate v w) : IsConjugate u w := by
  rw [isConjugate_iff_exists_rotate] at h1 h2 ⊢
  rcases h1 with ⟨j, rfl⟩
  rcases h2 with ⟨k, rfl⟩
  exact ⟨j + k, rotate_add u j k⟩

/-- Conjugate words have equal lengths. -/
theorem isConjugate_length_eq {α : Type*} {u v : List α} (h : IsConjugate u v) :
    u.length = v.length := by
  rcases h with ⟨x, y, rfl, rfl⟩
  simp [Nat.add_comm]

/-- A word `w` is primitive iff it is nonempty and cannot be written as a proper power `u^k`
(every representation `w = wordPow u k` forces `k = 1`). -/
def IsPrimitive {α : Type*} (w : List α) : Prop :=
  w ≠ [] ∧ ∀ (u : List α) (k : ℕ), w = wordPow u k → k = 1

/-- Equivalent characterization of primitivity: nonempty and not equal to `u^k` for any `k ≥ 2`. -/
theorem isPrimitive_iff_no_proper_power {α : Type*} (w : List α) :
    IsPrimitive w ↔ w ≠ [] ∧ ∀ (u : List α) (k : ℕ), 2 ≤ k → w ≠ wordPow u k := by
  unfold IsPrimitive
  constructor
  · rintro ⟨hw, h⟩
    exact ⟨hw, fun u k hk heq => by have := h u k heq; omega⟩
  · rintro ⟨hw, h⟩
    refine ⟨hw, fun u k heq => ?_⟩
    cases k with
    | zero => exact absurd heq hw
    | succ k' =>
        cases k' with
        | zero => rfl
        | succ k'' => exact absurd heq (h u (k'' + 2) (by omega))

/-- Every single-letter word `[a]` is primitive. -/
theorem isPrimitive_singleton {α : Type*} (a : α) : IsPrimitive [a] := by
  refine ⟨List.cons_ne_nil _ _, fun u k heq => ?_⟩
  have hlen := congrArg List.length heq
  rw [wordPow_length, List.length_singleton] at hlen
  have hk_ne0 : k ≠ 0 := by
    intro h0; rw [h0, Nat.zero_mul] at hlen; omega
  have hu_ne0 : u.length ≠ 0 := by
    intro h0; rw [h0, Nat.mul_zero] at hlen; omega
  have hk_le1 : k ≤ 1 := by
    have : k * 1 ≤ k * u.length := Nat.mul_le_mul_left k (Nat.pos_of_ne_zero hu_ne0)
    omega
  omega

/-! ## Section 3: Fine & Wilf's Periodicity Lemma (Finite, Infinite, and Uniqueness) -/

private theorem fine_wilf_step {α : Type*} {u : List α} {a b : ℕ}
    (ha : HasPeriod u a) (_hb : HasPeriod u b) (hlt : a < b)
    (hu : a + b - Nat.gcd a b ≤ u.length)
    (hd' : HasPeriod (u.drop a) (Nat.gcd a b)) :
    HasPeriod u (Nat.gcd a b) := by
  set d := Nat.gcd a b with hd_def
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha.1
  have hd_dvd_a : d ∣ a := Nat.gcd_dvd_left a b
  have hd_dvd_b : d ∣ b := Nat.gcd_dvd_right a b
  have hd_le_a : d ≤ a := Nat.le_of_dvd ha.1 hd_dvd_a
  have hd_dvd_sub : d ∣ b - a := Nat.dvd_sub hd_dvd_b hd_dvd_a
  have hd_le_sub : d ≤ b - a := Nat.le_of_dvd (by omega) hd_dvd_sub
  have h2a_le : 2 * a ≤ u.length := by omega
  set u' := u.drop a with hu'_def
  have hu'_len : u'.length = u.length - a := List.length_drop
  rw [hasPeriod_iff_getElem?]
  refine ⟨hd_pos, fun i hi => ?_⟩
  by_cases hia : a ≤ i
  · have hstep := hasPeriod_getElem? hd' (i := i - a) (by rw [hu'_len]; omega)
    rw [hu'_def, List.getElem?_drop, List.getElem?_drop] at hstep
    have h1 : a + (i - a) = i := by omega
    have h2 : a + (i - a + d) = i + d := by omega
    rw [h1, h2] at hstep
    exact hstep
  · by_cases hida : i + d < a
    · have h1 := hasPeriod_getElem? ha (i := i) (by omega)
      have h2 := hasPeriod_getElem? ha (i := i + d) (by omega)
      have h3 := hasPeriod_getElem? hd' (i := i) (by rw [hu'_len]; omega)
      rw [hu'_def, List.getElem?_drop, List.getElem?_drop] at h3
      have h4 : a + i = i + a := Nat.add_comm a i
      have h5 : a + (i + d) = i + d + a := by omega
      rw [h4, h5] at h3
      exact h1.trans (h3.trans h2.symm)
    · have h1 := hasPeriod_getElem? ha (i := i) (by omega)
      rcases hd_dvd_a with ⟨m, hm⟩
      have hm_pos : 1 ≤ m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, Nat.mul_zero] at hm
        omega
      have hmul : (m - 1) * d = a - d := by
        rw [Nat.sub_mul, Nat.one_mul, Nat.mul_comm, ← hm]
      have hstep := hasPeriod_add_mul hd' (m - 1) (i + d - a) (by rw [hu'_len]; omega)
      rw [hu'_def, List.getElem?_drop, List.getElem?_drop] at hstep
      have hleft : a + (i + d - a) = i + d := by omega
      have hright : a + (i + d - a + (m - 1) * d) = i + a := by omega
      rw [hleft, hright] at hstep
      exact h1.trans hstep.symm

private theorem hasPeriod_drop_sub {α : Type*} {u : List α} {a b : ℕ}
    (ha : HasPeriod u a) (hb : HasPeriod u b) (hlt : a < b) :
    HasPeriod (u.drop a) (b - a) := by
  rw [hasPeriod_iff_getElem?]
  refine ⟨by omega, fun i hi => ?_⟩
  rw [List.length_drop] at hi
  rw [List.getElem?_drop, List.getElem?_drop]
  have h1 := hasPeriod_getElem? ha (i := i) (by omega)
  have h2 := hasPeriod_getElem? hb (i := i) (by omega)
  have harith : a + (i + (b - a)) = i + b := by omega
  rw [Nat.add_comm a i, harith]
  exact h1.symm.trans h2

/-- **Flagship Theorem 1 — Fine & Wilf's Periodicity Lemma (`fw65_fine_wilf_periodicity`):**
For every finite word `w : List α` over an arbitrary alphabet `α` and any two periods `p, q > 0`,
if `w.length ≥ p + q - Nat.gcd p q`, then `w` also has period `Nat.gcd p q`.

This formalizes the discrete finite-word periodicity theorem of Fine and Wilf (1965,
`doi:10.1090/s0002-9939-1965-0174934-9`) by Euclidean induction on `p + q`. -/
theorem fw65_fine_wilf_periodicity {α : Type*} (w : List α) {p q : ℕ}
    (hp : HasPeriod w p) (hq : HasPeriod w q)
    (hlen : p + q - Nat.gcd p q ≤ w.length) :
    HasPeriod w (Nat.gcd p q) := by
  suffices hmain : ∀ s : ℕ, ∀ (u : List α) (a b : ℕ), a + b = s →
      HasPeriod u a → HasPeriod u b → a + b - Nat.gcd a b ≤ u.length →
      HasPeriod u (Nat.gcd a b) from
    hmain (p + q) w p q rfl hp hq hlen
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro u a b hsum ha hb hu
      have hord : ∀ (x y : ℕ), x + y = s → x < y → HasPeriod u x → HasPeriod u y →
          x + y - Nat.gcd x y ≤ u.length → HasPeriod u (Nat.gcd x y) := by
        intro x y hxy hlt hx hy hlen'
        have hgcd : Nat.gcd x (y - x) = Nat.gcd x y := by
          have hy_eq : y = (y - x) + x := by omega
          conv_rhs => rw [hy_eq, Nat.gcd_add_self_right]
        have hx' : HasPeriod (u.drop x) x := hasPeriod_drop hx x
        have hy' : HasPeriod (u.drop x) (y - x) := hasPeriod_drop_sub hx hy hlt
        have hd' : HasPeriod (u.drop x) (Nat.gcd x y) := by
          have hxpos : 0 < x := hx.1
          rw [← hgcd]
          exact ih (x + (y - x)) (by omega) (u.drop x) x (y - x) rfl hx' hy'
            (by rw [hgcd, List.length_drop]; omega)
        exact fine_wilf_step hx hy hlt hlen' hd'
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact hord a b hsum hlt ha hb hu
      · simpa [Nat.gcd_self] using ha
      · rw [Nat.gcd_comm]
        exact hord b a (by omega) hgt hb ha (by rw [Nat.gcd_comm]; omega)

/-- An infinite sequence `f : ℕ → α` has period `p` iff `0 < p` and `∀ n, f (n + p) = f n`. -/
def FnHasPeriod {α : Type*} (f : ℕ → α) (p : ℕ) : Prop :=
  0 < p ∧ ∀ n : ℕ, f (n + p) = f n

/-- Shifting by any multiple of a period preserves the value of a periodic sequence. -/
theorem fnHasPeriod_add_mul {α : Type*} {f : ℕ → α} {p : ℕ} (h : FnHasPeriod f p) :
    ∀ (k n : ℕ), f (n + k * p) = f n
  | 0, _ => by simp
  | k + 1, n => by
      have harith : n + (k + 1) * p = (n + k * p) + p := by
        rw [Nat.succ_mul, Nat.add_assoc]
      rw [harith, h.2, fnHasPeriod_add_mul h k n]

/-- A `p`-periodic sequence depends only on the index modulo `p`. -/
theorem fnHasPeriod_mod {α : Type*} {f : ℕ → α} {p : ℕ} (h : FnHasPeriod f p) (n : ℕ) :
    f n = f (n % p) := by
  have hdiv : n % p + (n / p) * p = n := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod n p
  conv_lhs => rw [← hdiv]
  exact fnHasPeriod_add_mul h (n / p) (n % p)

/-- **Infinite-Word Fine & Wilf Theorem (`fw65_fine_wilf_infinite`):** Every sequence `f : ℕ → α`
having both periods `p` and `q` has period `Nat.gcd p q`. -/
theorem fw65_fine_wilf_infinite {α : Type*} {f : ℕ → α} {p q : ℕ}
    (hp : FnHasPeriod f p) (hq : FnHasPeriod f q) :
    FnHasPeriod f (Nat.gcd p q) := by
  refine ⟨Nat.gcd_pos_of_pos_left q hp.1, fun n => ?_⟩
  set N := n + p + q
  set w := List.ofFn (fun i : Fin N => f i.val)
  have hwlen : w.length = N := List.length_ofFn
  have hwp : HasPeriod w p := by
    rw [hasPeriod_iff_getElem]
    refine ⟨hp.1, fun i hi => ?_⟩
    simp only [w, List.getElem_ofFn]
    exact (hp.2 i).symm
  have hwq : HasPeriod w q := by
    rw [hasPeriod_iff_getElem]
    refine ⟨hq.1, fun i hi => ?_⟩
    simp only [w, List.getElem_ofFn]
    exact (hq.2 i).symm
  have hwd : HasPeriod w (Nat.gcd p q) :=
    fw65_fine_wilf_periodicity w hwp hwq (by rw [hwlen]; omega)
  have hdn : n + Nat.gcd p q < w.length := by
    have hle : Nat.gcd p q ≤ p := Nat.gcd_le_left q hp.1
    have hqpos : 0 < q := hq.1
    rw [hwlen]
    omega
  have hstep := hasPeriod_getElem hwd hdn
  simp only [w, List.getElem_ofFn] at hstep
  exact hstep.symm

/-- **Fine & Wilf Uniqueness Theorem (1965, Theorem 1, `fw65_periodic_fn_uniqueness`):**
If `f` has period `p`, `g` has period `q`, and `f i = g i` for every `i < p + q - Nat.gcd p q`,
then `f n = g n` for every `n : ℕ`. -/
theorem fw65_periodic_fn_uniqueness {α : Type*} {f g : ℕ → α} {p q : ℕ}
    (hp : FnHasPeriod f p) (hq : FnHasPeriod g q)
    (hagree : ∀ i < p + q - Nat.gcd p q, f i = g i) :
    ∀ n : ℕ, f n = g n := by
  set d := Nat.gcd p q
  set N := p + q - d
  set w := List.ofFn (fun i : Fin N => f i.val)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp.1
  have hd_le_p : d ≤ p := Nat.gcd_le_left q hp.1
  have hd_le_q : d ≤ q := Nat.gcd_le_right p hq.1
  have hwlen : w.length = N := List.length_ofFn
  have hwp : HasPeriod w p := by
    rw [hasPeriod_iff_getElem]
    refine ⟨hp.1, fun i hi => ?_⟩
    simp only [w, List.getElem_ofFn]
    exact (hp.2 i).symm
  have hwq : HasPeriod w q := by
    rw [hasPeriod_iff_getElem]
    refine ⟨hq.1, fun i hi => ?_⟩
    rw [hwlen] at hi
    simp only [w, List.getElem_ofFn]
    rw [hagree i (by omega), hagree (i + q) hi]
    exact (hq.2 i).symm
  have hwd : HasPeriod w d :=
    fw65_fine_wilf_periodicity w hwp hwq (by rw [hwlen])
  have hw_mod : ∀ i < N, f i = f (i % d) := by
    intro i hi
    have hEq := hasPeriod_mod hwd (by rw [hwlen]; exact hi)
    rw [List.getElem?_eq_getElem (by rw [hwlen]; exact hi),
      List.getElem?_eq_getElem (by rw [hwlen]; have := Nat.mod_lt i hd_pos; omega)] at hEq
    simp only [w, List.getElem_ofFn, Option.some.injEq] at hEq
    exact hEq
  intro n
  have hnp : n % p < N := by
    have := Nat.mod_lt n hp.1
    omega
  have hnq : n % q < N := by
    have := Nat.mod_lt n hq.1
    omega
  have hmod_p : (n % p) % d = n % d := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_left p q)
  have hmod_q : (n % q) % d = n % d := Nat.mod_mod_of_dvd n (Nat.gcd_dvd_right p q)
  calc f n = f (n % p) := fnHasPeriod_mod hp n
    _ = f ((n % p) % d) := hw_mod (n % p) hnp
    _ = f (n % d) := by rw [hmod_p]
    _ = f ((n % q) % d) := by rw [hmod_q]
    _ = f (n % q) := (hw_mod (n % q) hnq).symm
    _ = g (n % q) := hagree (n % q) hnq
    _ = g n := (fnHasPeriod_mod hq n).symm

/-! ## Section 4: Lyndon–Schützenberger Theorems and Unique Primitive Roots -/

/-- **Lyndon–Schützenberger Commutation Theorem (`fw65_commuting_words_common_power`):**
Two words `u` and `v` commute (`u ++ v = v ++ u`) iff they are both powers of a common word `r`. -/
theorem fw65_commuting_words_common_power {α : Type*} (u v : List α) :
    u ++ v = v ++ u ↔ ∃ (r : List α) (a b : ℕ), u = wordPow r a ∧ v = wordPow r b := by
  constructor
  · intro hcomm
    by_cases hu : u = []
    · subst hu
      exact ⟨v, 0, 1, rfl, (wordPow_one v).symm⟩
    · by_cases hv : v = []
      · subst hv
        exact ⟨u, 1, 0, (wordPow_one u).symm, rfl⟩
      · set w := u ++ v
        have hupos : 0 < u.length := List.length_pos_iff.mpr hu
        have hvpos : 0 < v.length := List.length_pos_iff.mpr hv
        have hwp : HasPeriod w u.length := by
          rw [hasPeriod_iff_take_eq_drop]
          refine ⟨hupos, ?_⟩
          have hlen : w.length - u.length = v.length := by simp [w]
          rw [hlen]
          have h1 : w.take v.length = v := by
            rw [hcomm, List.take_left]
          have h2 : w.drop u.length = v := List.drop_left
          exact h1.trans h2.symm
        have hwq : HasPeriod w v.length := by
          rw [hasPeriod_iff_take_eq_drop]
          refine ⟨hvpos, ?_⟩
          have hlen : w.length - v.length = u.length := by simp [w]
          rw [hlen]
          have h1 : w.take u.length = u := List.take_left
          have h2 : w.drop v.length = u := by
            rw [hcomm, List.drop_left]
          exact h1.trans h2.symm
        set d := Nat.gcd u.length v.length
        have hwd : HasPeriod w d :=
          fw65_fine_wilf_periodicity w hwp hwq (by
            have : w.length = u.length + v.length := List.length_append
            omega)
        have hud : HasPeriod u d := by
          have := hasPeriod_take hwd u.length
          simpa [w] using this
        have hvd : HasPeriod v d := by
          have := hasPeriod_drop hwd u.length
          simpa [w] using this
        have htake_u : u.take d = w.take d := by
          have hdle : d ≤ u.length := Nat.gcd_le_left v.length hupos
          rw [show w = u ++ v from rfl, List.take_append_of_le_length hdle]
        have htake_v : v.take d = w.take d := by
          have hdle : d ≤ v.length := Nat.gcd_le_right u.length hvpos
          rw [hcomm, List.take_append_of_le_length hdle]
        refine ⟨w.take d, u.length / d, v.length / d, ?_, ?_⟩
        · rw [← htake_u]
          exact eq_wordPow_take_of_hasPeriod_of_dvd hud (Nat.gcd_dvd_left u.length v.length)
        · rw [← htake_v]
          exact eq_wordPow_take_of_hasPeriod_of_dvd hvd (Nat.gcd_dvd_right u.length v.length)
  · rintro ⟨r, a, b, rfl, rfl⟩
    rw [← wordPow_add, ← wordPow_add, Nat.add_comm]

/-- **Lyndon–Schützenberger Equal-Powers Theorem (`fw65_equal_powers_common_root`):**
If `wordPow u m = wordPow v n` for positive `m, n`, then `u` and `v` are both powers of a
common root `r`. -/
theorem fw65_equal_powers_common_root {α : Type*} {u v : List α} {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (heq : wordPow u m = wordPow v n) :
    ∃ (r : List α) (a b : ℕ), u = wordPow r a ∧ v = wordPow r b := by
  by_cases hu : u = []
  · subst hu
    rw [wordPow_nil] at heq
    have hvlen : n * v.length = 0 := by
      have h := congrArg List.length heq.symm
      simpa [wordPow_length] using h
    have hv0 : v.length = 0 := (Nat.mul_eq_zero.mp hvlen).resolve_left (by omega)
    exact ⟨[], 0, 0, rfl, List.length_eq_zero_iff.mp hv0⟩
  · by_cases hv : v = []
    · subst hv
      rw [wordPow_nil] at heq
      have hulen : m * u.length = 0 := by
        have h := congrArg List.length heq
        simpa [wordPow_length] using h
      have hu0 : u.length = 0 := (Nat.mul_eq_zero.mp hulen).resolve_left (by omega)
      exact absurd (List.length_eq_zero_iff.mp hu0) hu
    · by_cases hm1 : m = 1
      · subst hm1
        rw [wordPow_one] at heq
        exact ⟨v, n, 1, heq, (wordPow_one v).symm⟩
      · by_cases hn1 : n = 1
        · subst hn1
          rw [wordPow_one] at heq
          exact ⟨u, 1, m, (wordPow_one u).symm, heq.symm⟩
        · set w := wordPow u m
          have hwp : HasPeriod w u.length := hasPeriod_wordPow hu m
          have hwq : HasPeriod w v.length := by
            rw [show w = wordPow v n from heq]
            exact hasPeriod_wordPow hv n
          have hulen_le : 2 * u.length ≤ w.length := by
            rw [show w.length = m * u.length from wordPow_length u m]
            exact Nat.mul_le_mul_right u.length (by omega)
          have hvlen_le : 2 * v.length ≤ w.length := by
            rw [show w = wordPow v n from heq, wordPow_length]
            exact Nat.mul_le_mul_right v.length (by omega)
          set d := Nat.gcd u.length v.length
          have hwd : HasPeriod w d :=
            fw65_fine_wilf_periodicity w hwp hwq (by omega)
          have hu_pre : w.take u.length = u := by
            cases m with
            | zero => omega
            | succ m' => simp [w, wordPow]
          have hv_pre : w.take v.length = v := by
            rw [show w = wordPow v n from heq]
            cases n with
            | zero => omega
            | succ n' => simp [wordPow]
          have hud : HasPeriod u d := by
            rw [← hu_pre]
            exact hasPeriod_take hwd u.length
          have hvd : HasPeriod v d := by
            rw [← hv_pre]
            exact hasPeriod_take hwd v.length
          have hd_le_u : d ≤ u.length := Nat.gcd_le_left v.length (List.length_pos_iff.mpr hu)
          have hd_le_v : d ≤ v.length := Nat.gcd_le_right u.length (List.length_pos_iff.mpr hv)
          have htake_u : u.take d = w.take d := by
            rw [← hu_pre, List.take_take, Nat.min_eq_left hd_le_u]
          have htake_v : v.take d = w.take d := by
            rw [← hv_pre, List.take_take, Nat.min_eq_left hd_le_v]
          refine ⟨w.take d, u.length / d, v.length / d, ?_, ?_⟩
          · rw [← htake_u]
            exact eq_wordPow_take_of_hasPeriod_of_dvd hud (Nat.gcd_dvd_left u.length v.length)
          · rw [← htake_v]
            exact eq_wordPow_take_of_hasPeriod_of_dvd hvd (Nat.gcd_dvd_right u.length v.length)

/-- **Lyndon–Schützenberger Conjugacy Equation (`fw65_conjugate_equation`):**
For any nonempty word `u`, `u ++ z = z ++ v` iff there exist `x, y` and `k : ℕ` with
`u = x ++ y`, `v = y ++ x`, and `z = wordPow (x ++ y) k ++ x`. -/
theorem fw65_conjugate_equation {α : Type*} {u v z : List α} (hu : u ≠ []) :
    u ++ z = z ++ v ↔
      ∃ (x y : List α) (k : ℕ), u = x ++ y ∧ v = y ++ x ∧ z = wordPow (x ++ y) k ++ x := by
  constructor
  · intro heq
    suffices h : ∀ n : ℕ, ∀ z' : List α, z'.length = n → u ++ z' = z' ++ v →
        ∃ (x y : List α) (k : ℕ), u = x ++ y ∧ v = y ++ x ∧ z' = wordPow (x ++ y) k ++ x from
      h z.length z rfl heq
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro z' hzlen hz
        by_cases hle : z'.length ≤ u.length
        · have hx : u.take z'.length = z' := by
            have h1 := congrArg (List.take z'.length) hz
            rw [List.take_append_of_le_length hle, List.take_left] at h1
            exact h1
          have hy : z' ++ u.drop z'.length = u := by
            simpa [hx] using List.take_append_drop z'.length u
          refine ⟨z', u.drop z'.length, 0, hy.symm, ?_, by simp⟩
          have hz2 : (z' ++ u.drop z'.length) ++ z' = z' ++ v := by
            rw [hy]; exact hz
          rw [List.append_assoc] at hz2
          exact (List.append_cancel_left hz2).symm
        · have hule : u.length ≤ z'.length := by omega
          have hzpre : z'.take u.length = u := by
            have h1 := congrArg (List.take u.length) hz
            rw [List.take_left, List.take_append_of_le_length hule] at h1
            exact h1.symm
          set z'' := z'.drop u.length
          have hz'_eq : z' = u ++ z'' := by
            simpa [hzpre, z''] using (List.take_append_drop u.length z').symm
          have hz''_eq : u ++ z'' = z'' ++ v := by
            have h1 := hz
            rw [hz'_eq, List.append_assoc] at h1
            exact List.append_cancel_left h1
          have hpos : 0 < u.length := List.length_pos_iff.mpr hu
          have hz''_lt : z''.length < n := by
            rw [List.length_drop, hzlen]; omega
          obtain ⟨x, y, k, huxy, hvyx, hz''_form⟩ := ih z''.length hz''_lt z'' rfl hz''_eq
          refine ⟨x, y, k + 1, huxy, hvyx, ?_⟩
          rw [hz'_eq, hz''_form, huxy, wordPow]
          simp [List.append_assoc]
  · rintro ⟨x, y, k, rfl, rfl, rfl⟩
    calc (x ++ y) ++ (wordPow (x ++ y) k ++ x)
        = wordPow (x ++ y) (k + 1) ++ x := by rw [wordPow]; simp [List.append_assoc]
      _ = (wordPow (x ++ y) k ++ (x ++ y)) ++ x := by rw [wordPow_succ_right]
      _ = (wordPow (x ++ y) k ++ x) ++ (y ++ x) := by simp [List.append_assoc]

/-- **Unique Primitive Root Theorem (`exists_unique_primitive_root`):**
Every nonempty word `w` can be written uniquely as `w = wordPow r k` with `IsPrimitive r`
and `1 ≤ k`. -/
theorem exists_unique_primitive_root {α : Type*} {w : List α} (hw : w ≠ []) :
    ∃ (r : List α) (k : ℕ),
      IsPrimitive r ∧ 1 ≤ k ∧ w = wordPow r k ∧
      ∀ (r' : List α) (k' : ℕ), IsPrimitive r' → w = wordPow r' k' → r' = r ∧ k' = k := by
  have hex : ∀ n : ℕ, ∀ u : List α, u.length = n → u ≠ [] →
      ∃ (r : List α) (k : ℕ), IsPrimitive r ∧ 1 ≤ k ∧ u = wordPow r k := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
        intro u hlen hu
        by_cases hprim : IsPrimitive u
        · exact ⟨u, 1, hprim, Nat.le_refl 1, (wordPow_one u).symm⟩
        · rw [isPrimitive_iff_no_proper_power] at hprim
          push Not at hprim
          obtain ⟨v, k, hk2, huv⟩ := hprim hu
          have hvne : v ≠ [] := by
            intro hnil
            subst hnil
            rw [wordPow_nil] at huv
            exact hu huv
          have hvpos : 0 < v.length := List.length_pos_iff.mpr hvne
          have hvlen : v.length < n := by
            have hl := congrArg List.length huv
            rw [wordPow_length, hlen] at hl
            have h2v : 2 * v.length ≤ k * v.length := Nat.mul_le_mul_right v.length hk2
            omega
          obtain ⟨r, m, hrp, hm1, hvr⟩ := ih v.length hvlen v rfl hvne
          refine ⟨r, k * m, hrp, ?_, ?_⟩
          · exact Nat.mul_pos (by omega) hm1
          · rw [huv, hvr, wordPow_mul]
  obtain ⟨r, k, hrp, hk1, hwr⟩ := hex w.length w rfl hw
  refine ⟨r, k, hrp, hk1, hwr, fun r' k' hrp' hwr' => ?_⟩
  have hk'1 : 1 ≤ k' := by
    cases k' with
    | zero => exact absurd hwr' hw
    | succ _ => exact Nat.succ_pos _
  obtain ⟨s, a, b, hrs, hr's⟩ :=
    fw65_equal_powers_common_root hk1 hk'1 (hwr.symm.trans hwr')
  have ha1 : a = 1 := hrp.2 s a hrs
  have hb1 : b = 1 := hrp'.2 s b hr's
  subst ha1
  subst hb1
  rw [wordPow_one] at hrs hr's
  have hrr' : r' = r := hr's.trans hrs.symm
  subst hrr'
  refine ⟨rfl, ?_⟩
  have hlen_eq : k' * r'.length = k * r'.length := by
    have h1 := congrArg List.length (hwr'.symm.trans hwr)
    simpa [wordPow_length] using h1
  exact Nat.eq_of_mul_eq_mul_right (List.length_pos_iff.mpr hrp'.1) hlen_eq

/-! ## Section 5: Constructive Exact Sharpness of `p + q - gcd(p, q)` -/

/-- Recursive Euclidean central-word generator for coprime periods `p, q ≥ 2`.
When `2 ≤ p`, `2 ≤ q`, and `Nat.gcd p q = 1`, `fineWilfExtremalCoprime p q` produces a Boolean
word of exact length `p + q - 2` having both periods `p` and `q` while failing period `1`. -/
def fineWilfExtremalCoprime (p q : ℕ) : List Bool :=
  if _ : p < 2 ∨ q < 2 ∨ p = q then
    []
  else if _ : p < q then
    if q - p = 1 then
      List.replicate (p - 1) false ++ [true] ++ List.replicate (p - 1) false
    else
      let u := fineWilfExtremalCoprime p (q - p)
      u.take p ++ u
  else
    fineWilfExtremalCoprime q p
termination_by (p + q, if p < q then 0 else 1)
decreasing_by
  · exact Prod.Lex.left _ _ (by omega)
  · rw [Nat.add_comm q p]
    apply Prod.Lex.right
    have hlt' : q < p := by omega
    simp [hlt', show ¬ p < q by omega]

/-- Exact specification of `fineWilfExtremalCoprime p q` for coprime `p, q ≥ 2`:
length `p + q - 2`, periods `p` and `q`, and non-constant (fails period `1`). -/
theorem fineWilfExtremalCoprime_spec :
    ∀ (p q : ℕ), 2 ≤ p → 2 ≤ q → Nat.gcd p q = 1 →
      let w := fineWilfExtremalCoprime p q
      w.length = p + q - 2 ∧ HasPeriod w p ∧ HasPeriod w q ∧ ¬ HasPeriod w 1 := by
  suffices h : ∀ s : ℕ, ∀ p q : ℕ, p + q = s → 2 ≤ p → 2 ≤ q → Nat.gcd p q = 1 →
      let w := fineWilfExtremalCoprime p q
      w.length = p + q - 2 ∧ HasPeriod w p ∧ HasPeriod w q ∧ ¬ HasPeriod w 1 from
    fun p q hp hq hg => h (p + q) p q rfl hp hq hg
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
      intro p q hsum hp hq hg
      have hne : p ≠ q := by
        intro heq
        subst heq
        rw [Nat.gcd_self] at hg
        omega
      have hordered : ∀ a b : ℕ, a + b = s → 2 ≤ a → 2 ≤ b → a < b → Nat.gcd a b = 1 →
          let w := fineWilfExtremalCoprime a b
          w.length = a + b - 2 ∧ HasPeriod w a ∧ HasPeriod w b ∧ ¬ HasPeriod w 1 := by
        intro a b hab ha hb hlt habg
        have hnot1 : ¬ (a < 2 ∨ b < 2 ∨ a = b) := by omega
        by_cases hbase : b - a = 1
        · have hw : fineWilfExtremalCoprime a b =
              List.replicate (a - 1) false ++ [true] ++ List.replicate (a - 1) false := by
            rw [fineWilfExtremalCoprime]
            simp only [hnot1, hlt, hbase, ↓reduceDIte, ↓reduceIte]
          dsimp only
          rw [hw]
          set L := List.replicate (a - 1) false
          have hLlen : L.length = a - 1 := List.length_replicate
          have hlen : (L ++ [true] ++ L).length = a + b - 2 := by
            simp only [List.length_append, hLlen, List.length_singleton]
            omega
          have hget : ∀ i < 2 * a - 1,
              (L ++ [true] ++ L)[i]? = some (decide (i = a - 1)) := by
            intro i hi
            by_cases h1 : i < a - 1
            · rw [List.append_assoc, List.getElem?_append_left (by rw [hLlen]; exact h1)]
              have hrep : L[i]? = some false := by
                rw [List.getElem?_eq_getElem (by rw [hLlen]; exact h1), List.getElem_replicate]
              rw [hrep]
              simp [Nat.ne_of_lt h1]
            · by_cases h2 : i = a - 1
              · subst h2
                rw [List.append_assoc, List.getElem?_append_right (by rw [hLlen]),
                  hLlen, Nat.sub_self]
                simp
              · rw [List.append_assoc, List.getElem?_append_right (by rw [hLlen]; omega), hLlen]
                have hgt1 : i - (a - 1) - 1 < L.length := by rw [hLlen]; omega
                have hsucc : i - (a - 1) = (i - (a - 1) - 1) + 1 := by omega
                rw [hsucc, List.cons_append, List.nil_append, List.getElem?_cons_succ,
                  List.getElem?_eq_getElem hgt1, List.getElem_replicate]
                simp [h2]
          refine ⟨hlen, ?_, ?_, ?_⟩
          · rw [hasPeriod_iff_getElem?]
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hlen] at hi
            rw [hget i (by omega), hget (i + a) (by omega)]
            have hne1 : i ≠ a - 1 := by omega
            have hne2 : i + a ≠ a - 1 := by omega
            simp [hne1, hne2]
          · rw [hasPeriod_iff_getElem?]
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hlen] at hi
            rw [hget i (by omega), hget (i + b) (by omega)]
            have hne1 : i ≠ a - 1 := by omega
            have hne2 : i + b ≠ a - 1 := by omega
            simp [hne1, hne2]
          · intro h1
            have hstep := hasPeriod_getElem? h1 (i := a - 2) (by rw [hlen]; omega)
            rw [hget (a - 2) (by omega), hget (a - 2 + 1) (by omega)] at hstep
            have hne1 : a - 2 ≠ a - 1 := by omega
            have heq2 : a - 2 + 1 = a - 1 := by omega
            simp [hne1, heq2] at hstep
        · have hw : fineWilfExtremalCoprime a b =
              (fineWilfExtremalCoprime a (b - a)).take a ++ fineWilfExtremalCoprime a (b - a) := by
            rw [fineWilfExtremalCoprime]
            simp only [hnot1, hlt, hbase, ↓reduceDIte, ↓reduceIte]
          have hg' : Nat.gcd a (b - a) = 1 := by
            have hb_eq : b = (b - a) + a := by omega
            rw [hb_eq, Nat.gcd_add_self_right] at habg
            exact habg
          have hsub_ge : 2 ≤ b - a := by omega
          obtain ⟨hulen, hupa, hupb', hunot1⟩ :=
            ih (a + (b - a)) (by omega) a (b - a) rfl ha hsub_ge hg'
          set u := fineWilfExtremalCoprime a (b - a)
          have htake_len : (u.take a).length = a := by
            rw [List.length_take]; omega
          dsimp only
          rw [hw]
          have hwlen : (u.take a ++ u).length = a + b - 2 := by
            rw [List.length_append, htake_len, hulen]; omega
          refine ⟨hwlen, ?_, ?_, ?_⟩
          · rw [hasPeriod_iff_getElem?]
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hwlen] at hi
            have hright : (u.take a ++ u)[i + a]? = u[i]? := by
              rw [List.getElem?_append_right (by rw [htake_len]; omega), htake_len,
                Nat.add_sub_cancel]
            rw [hright]
            by_cases hia : i < a
            · rw [List.getElem?_append_left (by rw [htake_len]; exact hia), List.getElem?_take]
              simp only [hia, ↓reduceIte]
            · rw [List.getElem?_append_right (by rw [htake_len]; omega), htake_len]
              have hstep := hasPeriod_getElem? hupa (i := i - a) (by omega)
              have harith : i - a + a = i := by omega
              rw [harith] at hstep
              exact hstep
          · rw [hasPeriod_iff_getElem?]
            refine ⟨by omega, fun i hi => ?_⟩
            rw [hwlen] at hi
            have hright : (u.take a ++ u)[i + b]? = u[i + (b - a)]? := by
              rw [List.getElem?_append_right (by rw [htake_len]; omega), htake_len]
              congr 1; omega
            rw [hright]
            have hstep_b' := hasPeriod_getElem? hupb' (i := i) (by omega)
            by_cases hia : i < a
            · rw [List.getElem?_append_left (by rw [htake_len]; exact hia), List.getElem?_take]
              simp only [hia, ↓reduceIte]
              exact hstep_b'
            · rw [List.getElem?_append_right (by rw [htake_len]; omega), htake_len]
              have hstep_a := hasPeriod_getElem? hupa (i := i - a) (by omega)
              have harith : i - a + a = i := by omega
              rw [harith] at hstep_a
              exact hstep_a.trans hstep_b'
          · intro h1
            have hu1 : HasPeriod u 1 := by
              have hd := hasPeriod_drop h1 (u.take a).length
              rw [List.drop_left] at hd
              exact hd
            exact hunot1 hu1
      by_cases hlt : p < q
      · exact hordered p q hsum hp hq hlt hg
      · have hgt : q < p := by omega
        have hnot1 : ¬ (p < 2 ∨ q < 2 ∨ p = q) := by omega
        have hswap : fineWilfExtremalCoprime p q = fineWilfExtremalCoprime q p := by
          rw [fineWilfExtremalCoprime]
          simp only [hnot1, hlt, ↓reduceDIte]
        obtain ⟨hl, hqper, hpper, hnot1p⟩ :=
          hordered q p (by omega) hq hp hgt (by rw [Nat.gcd_comm]; exact hg)
        dsimp only
        rw [hswap]
        exact ⟨by omega, hpper, hqper, hnot1p⟩

/-- Scales a Boolean word `u` by factor `d ≥ 1` to length `d * u.length + (d - 1)`, placing
`u[k]` at residue `d - 1` modulo `d` and `false` at all other residues. -/
def fineWilfScale (d : ℕ) (u : List Bool) : List Bool :=
  List.ofFn fun i : Fin (d * u.length + (d - 1)) =>
    if i.val % d = d - 1 then u.getD (i.val / d) false else false

/-- Length of `fineWilfScale d u` is `d * u.length + (d - 1)`. -/
@[simp] theorem fineWilfScale_length (d : ℕ) (u : List Bool) :
    (fineWilfScale d u).length = d * u.length + (d - 1) :=
  List.length_ofFn

private theorem fineWilfScale_hasPeriod {d p' : ℕ} {u : List Bool}
    (hd : 0 < d) (hp' : HasPeriod u p') :
    HasPeriod (fineWilfScale d u) (d * p') := by
  rw [hasPeriod_iff_getElem]
  refine ⟨Nat.mul_pos hd hp'.1, fun i hi => ?_⟩
  rw [fineWilfScale_length] at hi
  simp only [fineWilfScale, List.getElem_ofFn]
  have hmod : (i + d * p') % d = i % d := Nat.add_mul_mod_self_left i d p'
  have hdiv : (i + d * p') / d = i / d + p' := Nat.add_mul_div_left i p' hd
  rw [hmod, hdiv]
  split_ifs with hres
  · have hbound : i / d + p' < u.length := by
      have hdecomp : i = d * (i / d) + i % d := (Nat.div_add_mod i d).symm
      have h1 : d * (i / d + p') + (d - 1) < d * u.length + (d - 1) := by
        rw [Nat.mul_add]
        omega
      have h2 : d * (i / d + p') < d * u.length := by omega
      exact (Nat.mul_lt_mul_left hd).mp h2
    have hstep := hasPeriod_getElem hp' hbound
    simp only [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by omega : i / d < u.length),
      List.getElem?_eq_getElem hbound, Option.getD_some]
    exact hstep
  · rfl

private theorem fineWilfScale_not_hasPeriod_d {d : ℕ} {u : List Bool}
    (hd : 0 < d) (hnot1 : ¬ HasPeriod u 1) :
    ¬ HasPeriod (fineWilfScale d u) d := by
  intro hper
  apply hnot1
  rw [hasPeriod_iff_getElem]
  refine ⟨Nat.one_pos, fun j hj => ?_⟩
  have hidx_lt : (j * d + (d - 1)) + d < (fineWilfScale d u).length := by
    rw [fineWilfScale_length]
    have hmul : (j + 1) * d ≤ (u.length - 1) * d := Nat.mul_le_mul_right d (by omega)
    have hmul2 : (u.length - 1) * d + d = u.length * d := by
      rw [← Nat.add_one_mul, Nat.sub_add_cancel (by omega)]
    have hcomm : u.length * d = d * u.length := Nat.mul_comm _ _
    have h1 : (j * d + (d - 1)) + d = (j + 1) * d + (d - 1) := by
      rw [Nat.add_one_mul]; omega
    omega
  have hstep := hasPeriod_getElem hper hidx_lt
  simp only [fineWilfScale, List.getElem_ofFn] at hstep
  have hmod1 : (j * d + (d - 1)) % d = d - 1 := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
  have hdiv1 : (j * d + (d - 1)) / d = j := by
    rw [Nat.mul_comm, Nat.mul_add_div hd, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have hmod2 : (j * d + (d - 1) + d) % d = d - 1 := by
    rw [Nat.add_mod_right, hmod1]
  have hdiv2 : (j * d + (d - 1) + d) / d = j + 1 := by
    rw [Nat.add_div_right _ hd, hdiv1]
  rw [hmod1, hmod2, hdiv1, hdiv2] at hstep
  simp only [↓reduceIte, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem (by omega : j < u.length),
    List.getElem?_eq_getElem hj, Option.getD_some] at hstep
  exact hstep

private theorem gcd_div_gcd_eq_one {p q : ℕ} (hp : 0 < p) :
    Nat.gcd (p / Nat.gcd p q) (q / Nat.gcd p q) = 1 := by
  set d := Nat.gcd p q
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp
  set k := Nat.gcd (p / d) (q / d)
  have hdp : d * (p / d) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hdq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp'_pos : 0 < p / d := by
    by_contra h0
    have hzero : p / d = 0 := Nat.eq_zero_of_not_pos h0
    rw [hzero, Nat.mul_zero] at hdp
    omega
  have hk_pos : 0 < k := Nat.gcd_pos_of_pos_left _ hp'_pos
  have hdk_p : d * k ∣ p := by
    rw [← hdp]
    exact Nat.mul_dvd_mul_left d (Nat.gcd_dvd_left _ _)
  have hdk_q : d * k ∣ q := by
    rw [← hdq]
    exact Nat.mul_dvd_mul_left d (Nat.gcd_dvd_right _ _)
  have hdk_d : d * k ∣ d := Nat.dvd_gcd hdk_p hdk_q
  have hdk_le : d * k ≤ d := Nat.le_of_dvd hd_pos hdk_d
  have hk_le : k ≤ 1 := by
    by_contra hgt
    have h2 : 2 ≤ k := by omega
    have : d * 2 ≤ d * k := Nat.mul_le_mul_left d h2
    omega
  omega

/-- Constructive extremal Fine–Wilf witness word for general periods `p, q`:
computes the coprime central word for `(p / gcd p q, q / gcd p q)` and scales by `gcd p q`. -/
def fineWilfExtremal (p q : ℕ) : List Bool :=
  let d := Nat.gcd p q
  let u := fineWilfExtremalCoprime (p / d) (q / d)
  if d ≤ 1 then u else fineWilfScale d u

/-- **Exact Sharpness of Fine & Wilf's Bound (`fw65_fine_wilf_sharp`):**
For EVERY pair of natural numbers `p, q` with `¬ p ∣ q` and `¬ q ∣ p`, the constructive word
`fineWilfExtremal p q` has exact length `p + q - Nat.gcd p q - 1`, possesses BOTH period `p` and
period `q`, and does NOT possess period `Nat.gcd p q`. Thus the threshold `p + q - Nat.gcd p q`
in `fw65_fine_wilf_periodicity` is tight to a single character for all non-divisible period pairs. -/
theorem fw65_fine_wilf_sharp {p q : ℕ} (hpq : ¬ p ∣ q) (hqp : ¬ q ∣ p) :
    let w := fineWilfExtremal p q
    w.length = p + q - Nat.gcd p q - 1 ∧
      HasPeriod w p ∧ HasPeriod w q ∧ ¬ HasPeriod w (Nat.gcd p q) := by
  have hp_pos : 0 < p := by
    by_contra h0
    have hp0 : p = 0 := by omega
    exact hqp (hp0 ▸ Nat.dvd_zero q)
  have hq_pos : 0 < q := by
    by_contra h0
    have hq0 : q = 0 := by omega
    exact hpq (hq0 ▸ Nat.dvd_zero p)
  set d := Nat.gcd p q with hd_def
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left q hp_pos
  have hdp : d * (p / d) = p := Nat.mul_div_cancel' (Nat.gcd_dvd_left p q)
  have hdq : d * (q / d) = q := Nat.mul_div_cancel' (Nat.gcd_dvd_right p q)
  have hp'_ge2 : 2 ≤ p / d := by
    by_contra hlt
    have hle1 : p / d ≤ 1 := by omega
    have hne0 : p / d ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hdp
      omega
    have heq1 : p / d = 1 := Nat.le_antisymm hle1 (Nat.pos_of_ne_zero hne0)
    rw [heq1, Nat.mul_one] at hdp
    exact hpq (hdp ▸ Nat.gcd_dvd_right p q)
  have hq'_ge2 : 2 ≤ q / d := by
    by_contra hlt
    have hle1 : q / d ≤ 1 := by omega
    have hne0 : q / d ≠ 0 := by
      intro h0
      rw [h0, Nat.mul_zero] at hdq
      omega
    have heq1 : q / d = 1 := Nat.le_antisymm hle1 (Nat.pos_of_ne_zero hne0)
    rw [heq1, Nat.mul_one] at hdq
    exact hqp (hdq ▸ Nat.gcd_dvd_left p q)
  have hcop : Nat.gcd (p / d) (q / d) = 1 := gcd_div_gcd_eq_one hp_pos
  obtain ⟨hulen, hup, huq, hunot1⟩ :=
    fineWilfExtremalCoprime_spec (p / d) (q / d) hp'_ge2 hq'_ge2 hcop
  dsimp only [fineWilfExtremal]
  rw [← hd_def]
  split_ifs with hd1
  · have hd_eq1 : d = 1 := by omega
    rw [hd_eq1, Nat.div_one, Nat.div_one] at hulen hup huq hunot1 ⊢
    exact ⟨by omega, hup, huq, hunot1⟩
  · refine ⟨?_, ?_, ?_, ?_⟩
    · rw [fineWilfScale_length, hulen]
      have hmul : d * (p / d + q / d - 2) = p + q - 2 * d := by
        rw [Nat.mul_sub, Nat.mul_add, hdp, hdq, Nat.mul_comm d 2]
      rw [hmul]
      have h2d : 2 * d ≤ p := by
        have := Nat.mul_le_mul_left d hp'_ge2
        omega
      omega
    · simpa [hdp] using fineWilfScale_hasPeriod hd_pos hup
    · simpa [hdq] using fineWilfScale_hasPeriod hd_pos huq
    · exact fineWilfScale_not_hasPeriod_d hd_pos hunot1

end PNP.FW65WordPeriodicityCore
