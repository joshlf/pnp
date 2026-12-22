/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

/-!
# Binary Popcount and Interval Counting Core (Amano-Tarui, EuroComb 2005)

This standalone zero-Mathlib module establishes the binary popcount arithmetic and finite-interval
counting inequalities forming Section 2 of:
- Kazuyuki Amano and Jun Tarui, *"Monotone Boolean Functions with s Zeros Farthest from Threshold
  Functions"*, *EuroComb 2005* / *Discrete Mathematics & Theoretical Computer Science* (DMTCS)
  Proc. AE, pp. 11-16 (2005), `doi:10.46298/dmtcs.3425`.

## Main Components

1. **Binary Popcount (`popcount`, Paper Notation `b(i)`):**
   - Pure-`Nat` recursive definition `popcount i`, bit-parity decomposition
     `popcount_eq_mod_add_div`, power-of-two shift `popcount_add_pow_two`
     (`popcount (2 ^ r + k) = 1 + popcount k` for `k < 2 ^ r`), and `q`-bit bitwise complement
     duality `testBit_bitComplement` and `popcount_bitComplement`
     (`popcount (2 ^ q - 1 - i) + popcount i = q` for `i < 2 ^ q`).
2. **Finite Interval Sums and Threshold Counters (`sumRange`, `fCount`, Paper Notation `f_t(l, m)`):**
   - `fCount t l m` counts integers `i` with `l <= i < m` and `t <= popcount i` for any `t : Int`.
   - Interval additivity (`fCount_split`), non-positive threshold evaluation
     (`fCount_le_zero`: `fCount t l m = m - l` for `t <= 0`), threshold monotonicity
     (`fCount_mono_t`), and exact `q`-bit complement duality
     (`fCount_complement_sum`: `fCount t l (l + k) + fCount (q - t + 1) (2 ^ q - l - k) (2 ^ q - l) = k`
     for `l + k <= 2 ^ q`).
   - Exact shift identity `fCount_shift_interval` and `fCount_shift_zero`:
     `fCount t (2 ^ r) (2 ^ r + k) = fCount (t - 1) 0 k` for inclusive `0 <= k <= 2 ^ r`.
     Note that page 12 of the published paper prints the inverted direction
     `f_t(0, k) = f_{t-1}(2^r, 2^r + k)` with strict `k < 2^r`; the proof on pages 13-15 uses
     the true direction above with inclusive `k <= 2^r`. Both the inverted print (`r = 1, k = 1, t = 1`)
     and exceeding `k <= 2 ^ r` (`r = 1, k = 3, t = 2`) are explicitly refuted below.
3. **Key Combinatorial Inequalities (Lemmas 2, 3, and 1):**
   - Cumulative induction on the bit-width bound `2 ^ r` (capturing the strong induction over all
     smaller bit-lengths required by Cases 1-3 on pages 13-15) yields:
     * **Lemma 2 (`lemma2_prefix_le_interval`):** `fCount t 0 k <= fCount t l (l + k)` for all
       `k, l : Nat` and `t : Int`.
     * **Lemma 3 (`lemma3_interval_le_suffix`):** `fCount t l (l + k) <= fCount t (2 ^ q - k) (2 ^ q)`
       for all `k, l, q : Nat` with `l + k <= 2 ^ q` and `t : Int`.
     * **Lemma 1 (`lemma1_subadditive_shift`):** `fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l)`
       for all `l <= m` and `t : Int`.
4. **Sharpness Negative Controls:**
   - Explicit counterexamples showing necessity of the corrected shift direction, of `k <= 2 ^ r`,
     of `l <= m` in Lemma 1 (`m = 1, l = 3, t = 2`), and of `l + k <= 2 ^ q` in Lemma 3
     (`q = 1, l = 3, k = 1, t = 2`).
-/

set_option autoImplicit false

namespace PNP.AmanoT05BinaryPopcountIntervalCore

/-! ## Section 1: Small `Init` Arithmetic Helpers -/

private theorem ite_true_eq {alpha : Type} (c : Prop) [Decidable c] (a b : alpha) (h : c) :
    (if c then a else b) = a := by
  split
  . rfl
  . contradiction

private theorem ite_false_eq {alpha : Type} (c : Prop) [Decidable c] (a b : alpha) (h : Not c) :
    (if c then a else b) = b := by
  split
  . contradiction
  . rfl

/-- Every power of two `2 ^ n` is strictly positive. -/
theorem pow_two_pos (n : Nat) : 0 < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Every natural number `n` is strictly smaller than `2 ^ n`. -/
theorem lt_pow_two (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

/-- Power-of-two doubling law `2 ^ (n + 1) = 2 ^ n + 2 ^ n`. -/
theorem pow_two_succ_eq_add (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ]
  omega

/-- Monotonicity of `2 ^ n`: if `a <= b` then `2 ^ a <= 2 ^ b`. -/
theorem pow_two_le_pow_two {a b : Nat} (h : a <= b) : 2 ^ a <= 2 ^ b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih =>
    rw [pow_two_succ_eq_add]
    exact Nat.le_trans ih (Nat.le_add_right _ _)

/-! ## Section 2: Binary Popcount and Bitwise Complement Duality -/

/-- Fuel-bounded structural recursion for binary popcount (`popcountAux fuel i` equals the number of
`1`-bits of `i` whenever `i <= fuel`). -/
def popcountAux : Nat -> Nat -> Nat
  | 0, _ => 0
  | fuel + 1, i => if i = 0 then 0 else i % 2 + popcountAux fuel (i / 2)

/-- `popcountAux fuel 0 = 0` for every `fuel : Nat`. -/
private theorem popcountAux_zero (fuel : Nat) : popcountAux fuel 0 = 0 := by
  cases fuel with
  | zero => rfl
  | succ _ => rfl

/-- Fuel irrelevance: `popcountAux fuel1 i = popcountAux fuel2 i` whenever `i <= fuel1` and
`i <= fuel2`. -/
private theorem popcountAux_eq (fuel1 : Nat) :
    forall fuel2 i : Nat, i <= fuel1 -> i <= fuel2 -> popcountAux fuel1 i = popcountAux fuel2 i := by
  induction fuel1 with
  | zero =>
    intro fuel2 i h1 _
    have hi0 : i = 0 := by omega
    subst hi0
    rw [popcountAux_zero, popcountAux_zero]
  | succ f1 ih =>
    intro fuel2 i h1 h2
    cases fuel2 with
    | zero =>
      have hi0 : i = 0 := by omega
      subst hi0
      rw [popcountAux_zero]
      rfl
    | succ f2 =>
      by_cases hi : i = 0
      . subst hi
        rfl
      . simp only [popcountAux]
        rw [ite_false_eq (i = 0) 0 (i % 2 + popcountAux f1 (i / 2)) hi]
        rw [ite_false_eq (i = 0) 0 (i % 2 + popcountAux f2 (i / 2)) hi]
        rw [ih f2 (i / 2) (by omega) (by omega)]

/-- Number of `1`-bits in the binary representation of a natural number `i` (paper notation `b(i)`). -/
def popcount (i : Nat) : Nat :=
  popcountAux i i

/-- The popcount of `0` is `0`. -/
theorem popcount_zero : popcount 0 = 0 := rfl

/-- Recursive parity decomposition `popcount i = i % 2 + popcount (i / 2)` for every `i : Nat`. -/
theorem popcount_eq_mod_add_div (i : Nat) : popcount i = i % 2 + popcount (i / 2) := by
  cases i with
  | zero => rfl
  | succ k =>
    have hne : Not (k + 1 = 0) := by omega
    show popcountAux (k + 1) (k + 1) = (k + 1) % 2 + popcountAux ((k + 1) / 2) ((k + 1) / 2)
    simp only [popcountAux]
    rw [ite_false_eq (k + 1 = 0) 0 ((k + 1) % 2 + popcountAux k ((k + 1) / 2)) hne]
    rw [popcountAux_eq k ((k + 1) / 2) ((k + 1) / 2) (by omega) (Nat.le_refl _)]

/-- Popcount of `2 * q + b` for a single bit `b < 2`. -/
theorem popcount_two_mul_add_bit (q b : Nat) (hb : b < 2) :
    popcount (2 * q + b) = b + popcount q := by
  rw [popcount_eq_mod_add_div (2 * q + b)]
  have hmod : (2 * q + b) % 2 = b := by omega
  have hdiv : (2 * q + b) / 2 = q := by omega
  rw [hmod, hdiv]

/-- Popcount of `1` is `1`. -/
theorem popcount_one : popcount 1 = 1 := by
  have h := popcount_two_mul_add_bit 0 1 (by omega)
  simp [popcount_zero] at h
  exact h

/-- Adding `2 ^ r` to any `k < 2 ^ r` sets bit `r` from `0` to `1` and increments `popcount` by `1`. -/
theorem popcount_add_pow_two (r : Nat) :
    forall k : Nat, k < 2 ^ r -> popcount (2 ^ r + k) = 1 + popcount k := by
  induction r with
  | zero =>
    intro k hk
    have hk0 : k = 0 := by
      simp at hk
      omega
    subst hk0
    simp [popcount_zero, popcount_one]
  | succ r ih =>
    intro k hk
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := by
      rw [Nat.pow_succ]
      omega
    have hkdiv : k / 2 < 2 ^ r := by omega
    have hsplit : 2 ^ (r + 1) + k = 2 * (2 ^ r + k / 2) + k % 2 := by omega
    rw [hsplit, popcount_two_mul_add_bit (2 ^ r + k / 2) (k % 2) (by omega)]
    rw [ih (k / 2) hkdiv]
    rw [popcount_eq_mod_add_div k]
    omega

/-- Every power of two `2 ^ r` has popcount `1`. -/
theorem popcount_pow_two (r : Nat) : popcount (2 ^ r) = 1 := by
  have h := popcount_add_pow_two r 0 (pow_two_pos r)
  simp [popcount_zero] at h
  exact h

/-- `q`-bit binary complementation flips every bit position `j < q`: for `0 <= i < 2 ^ q`, bit `j`
of `2 ^ q - 1 - i` equals `1` minus bit `j` of `i`. -/
theorem testBit_bitComplement (q : Nat) :
    forall i j : Nat, i < 2 ^ q -> j < q ->
      ((2 ^ q - 1 - i) / 2 ^ j) % 2 = 1 - (i / 2 ^ j) % 2 := by
  induction q with
  | zero =>
    intro _ _ _ hj
    omega
  | succ q ih =>
    intro i j hi hj
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by
      rw [Nat.pow_succ]
      omega
    have hpos : 0 < 2 ^ q := pow_two_pos q
    have hidiv : i / 2 < 2 ^ q := by omega
    have hcomp : 2 ^ (q + 1) - 1 - i = 2 * (2 ^ q - 1 - i / 2) + (1 - i % 2) := by omega
    cases j with
    | zero =>
      simp only [Nat.pow_zero, Nat.div_one]
      rw [hcomp]
      omega
    | succ j =>
      have hj' : j < q := by omega
      have hdiv2 : (2 ^ (q + 1) - 1 - i) / 2 = 2 ^ q - 1 - i / 2 := by
        rw [hcomp]
        omega
      have hpowj : 2 ^ (j + 1) = 2 * 2 ^ j := by
        rw [Nat.pow_succ]
        omega
      rw [hpowj, <- Nat.div_div_eq_div_mul, <- Nat.div_div_eq_div_mul, hdiv2]
      exact ih (i / 2) j hidiv hj'

/-- Bitwise complement popcount duality: for `0 <= i < 2 ^ q`,
`popcount (2 ^ q - 1 - i) + popcount i = q`. -/
theorem popcount_bitComplement (q : Nat) :
    forall i : Nat, i < 2 ^ q -> popcount (2 ^ q - 1 - i) + popcount i = q := by
  induction q with
  | zero =>
    intro i hi
    have hi0 : i = 0 := by
      simp at hi
      omega
    subst hi0
    simp [popcount_zero]
  | succ q ih =>
    intro i hi
    have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by
      rw [Nat.pow_succ]
      omega
    have hpos : 0 < 2 ^ q := pow_two_pos q
    have hidiv : i / 2 < 2 ^ q := by omega
    have hcomp : 2 ^ (q + 1) - 1 - i = 2 * (2 ^ q - 1 - i / 2) + (1 - i % 2) := by omega
    rw [hcomp, popcount_two_mul_add_bit (2 ^ q - 1 - i / 2) (1 - i % 2) (by omega)]
    rw [popcount_eq_mod_add_div i]
    have hih := ih (i / 2) hidiv
    omega

/-- Every integer `i < 2 ^ q` has at most `q` ones in its binary representation. -/
theorem popcount_le_of_lt_pow_two {q i : Nat} (hi : i < 2 ^ q) : popcount i <= q := by
  have h := popcount_bitComplement q i hi
  omega

/-! ## Section 3: Finite Interval Sums and `fCount` (Paper Notation `f_t(l, m)`) -/

/-- Sum of `g (l + j)` for `0 <= j < n`, i.e., `sum_{i in [l, l + n)} g i`. -/
def sumRange (g : Nat -> Nat) (l : Nat) : Nat -> Nat
  | 0 => 0
  | n + 1 => sumRange g l n + g (l + n)

/-- Empty range sum is `0`. -/
theorem sumRange_zero (g : Nat -> Nat) (l : Nat) : sumRange g l 0 = 0 := rfl

/-- Right-endpoint recurrence for `sumRange`. -/
theorem sumRange_succ (g : Nat -> Nat) (l n : Nat) :
    sumRange g l (n + 1) = sumRange g l n + g (l + n) := rfl

/-- Left-endpoint recurrence for `sumRange`. -/
theorem sumRange_succ_left (g : Nat -> Nat) (l n : Nat) :
    sumRange g l (n + 1) = g l + sumRange g (l + 1) n := by
  induction n with
  | zero =>
    simp [sumRange]
  | succ n ih =>
    rw [sumRange_succ, ih, sumRange_succ]
    have hidx : l + 1 + n = l + (n + 1) := by omega
    rw [hidx]
    omega

/-- Concatenation additivity of `sumRange`: `[l, l + a + b) = [l, l + a) ++ [l + a, l + a + b)`. -/
theorem sumRange_add (g : Nat -> Nat) (l a b : Nat) :
    sumRange g l (a + b) = sumRange g l a + sumRange g (l + a) b := by
  induction b with
  | zero =>
    simp [sumRange]
  | succ b ih =>
    have h1 : a + (b + 1) = (a + b) + 1 := by omega
    have h2 : l + (a + b) = l + a + b := by omega
    rw [h1, sumRange_succ, ih, sumRange_succ, h2]
    omega

/-- Pointwise congruence for `sumRange` across shifted domains of equal length. -/
theorem sumRange_congr {g1 g2 : Nat -> Nat} {l1 l2 n : Nat}
    (h : forall j : Nat, j < n -> g1 (l1 + j) = g2 (l2 + j)) :
    sumRange g1 l1 n = sumRange g2 l2 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    rw [ih (fun j hj => h j (by omega)), h n (by omega)]

/-- Pointwise monotonicity for `sumRange` across shifted domains of equal length. -/
theorem sumRange_le {g1 g2 : Nat -> Nat} {l1 l2 n : Nat}
    (h : forall j : Nat, j < n -> g1 (l1 + j) <= g2 (l2 + j)) :
    sumRange g1 l1 n <= sumRange g2 l2 n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ]
    have h1 := ih (fun j hj => h j (by omega))
    have h2 := h n (by omega)
    omega

/-- Pointwise additive pairing on `sumRange`. -/
theorem sumRange_add_pointwise (g1 g2 : Nat -> Nat) (l n : Nat) :
    sumRange g1 l n + sumRange g2 l n = sumRange (fun i => g1 i + g2 i) l n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, sumRange_succ, sumRange_succ]
    omega

/-- Sum of the constant function `1` over length `n` equals `n`. -/
theorem sumRange_const_one (l n : Nat) : sumRange (fun _ => 1) l n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ, ih]

/-- Reversed-index invariance of `sumRange`: if `g1 (l1 + j) = g2 (l2 + n - 1 - j)` for all
`j < n`, then `sumRange g1 l1 n = sumRange g2 l2 n`. -/
theorem sumRange_reverse_congr {g1 g2 : Nat -> Nat} {l1 l2 n : Nat}
    (h : forall j : Nat, j < n -> g1 (l1 + j) = g2 (l2 + n - 1 - j)) :
    sumRange g1 l1 n = sumRange g2 l2 n := by
  induction n generalizing l1 l2 with
  | zero => rfl
  | succ n ih =>
    rw [sumRange_succ_left, sumRange_succ]
    have hhead : g1 l1 = g2 (l2 + n) := by
      have h0 := h 0 (Nat.zero_lt_succ n)
      have heq1 : l1 + 0 = l1 := by omega
      have heq2 : l2 + (n + 1) - 1 - 0 = l2 + n := by omega
      rw [heq1, heq2] at h0
      exact h0
    have htail : sumRange g1 (l1 + 1) n = sumRange g2 l2 n := by
      apply ih
      intro j hj
      have hj' := h (j + 1) (by omega)
      have heq1 : l1 + (j + 1) = l1 + 1 + j := by omega
      have heq2 : l2 + (n + 1) - 1 - (j + 1) = l2 + n - 1 - j := by omega
      rw [heq1, heq2] at hj'
      exact hj'
    rw [hhead, htail]
    omega

/-- Indicator function `1` if `t <= popcount i` and `0` otherwise. -/
def popcountGeIndicator (t : Int) (i : Nat) : Nat :=
  if t <= (popcount i : Int) then 1 else 0

/-- Paper quantity `f_t(l, m)`: the number of integers `i` with `l <= i < m` and
`popcount i >= t`, allowing any integer threshold `t : Int` (including negative values). -/
def fCount (t : Int) (l m : Nat) : Nat :=
  sumRange (popcountGeIndicator t) l (m - l)

/-- Empty interval `[l, l)` has count `0`. -/
theorem fCount_self (t : Int) (l : Nat) : fCount t l l = 0 := by
  unfold fCount
  simp [sumRange]

/-- Degenerate interval with `m <= l` has count `0`. -/
theorem fCount_of_ge (t : Int) {l m : Nat} (h : m <= l) : fCount t l m = 0 := by
  unfold fCount
  have hsub : m - l = 0 := by omega
  rw [hsub, sumRange_zero]

/-- Interval additivity: for `l <= k <= m`, `fCount t l m = fCount t l k + fCount t k m`. -/
theorem fCount_split (t : Int) {l k m : Nat} (h1 : l <= k) (h2 : k <= m) :
    fCount t l m = fCount t l k + fCount t k m := by
  unfold fCount
  have hlen : m - l = (k - l) + (m - k) := by omega
  have hmid : l + (k - l) = k := by omega
  rw [hlen, sumRange_add, hmid]

/-- Non-positive threshold evaluation (paper p. 12): for `t <= 0`, `fCount t l m = m - l`. -/
theorem fCount_le_zero (t : Int) (ht : t <= 0) (l m : Nat) : fCount t l m = m - l := by
  unfold fCount
  have hcongr :
      sumRange (popcountGeIndicator t) l (m - l) = sumRange (fun _ => 1) l (m - l) := by
    apply sumRange_congr
    intro j _
    unfold popcountGeIndicator
    exact ite_true_eq (t <= (popcount (l + j) : Int)) 1 0 (by omega)
  rw [hcongr, sumRange_const_one]

/-- Threshold monotonicity: increasing the threshold `t1 <= t2` can only decrease `fCount`. -/
theorem fCount_mono_t {t1 t2 : Int} (ht : t1 <= t2) (l m : Nat) :
    fCount t2 l m <= fCount t1 l m := by
  unfold fCount
  apply sumRange_le
  intro j _
  unfold popcountGeIndicator
  by_cases h2 : t2 <= (popcount (l + j) : Int)
  . have h1 : t1 <= (popcount (l + j) : Int) := by omega
    rw [ite_true_eq _ 1 0 h2, ite_true_eq _ 1 0 h1]
    exact Nat.le_refl 1
  . rw [ite_false_eq _ 1 0 h2]
    exact Nat.zero_le _

/-- One-step threshold monotonicity `fCount t l m <= fCount (t - 1) l m` (paper p. 12). -/
theorem fCount_le_pred (t : Int) (l m : Nat) : fCount t l m <= fCount (t - 1) l m :=
  fCount_mono_t (by omega) l m

/-- General shift identity on `[2 ^ r + a, 2 ^ r + b)` for inclusive `a <= b <= 2 ^ r`:
`fCount t (2 ^ r + a) (2 ^ r + b) = fCount (t - 1) a b`. -/
theorem fCount_shift_interval (t : Int) (r a b : Nat) (hab : a <= b) (hb : b <= 2 ^ r) :
    fCount t (2 ^ r + a) (2 ^ r + b) = fCount (t - 1) a b := by
  unfold fCount
  have hlen : 2 ^ r + b - (2 ^ r + a) = b - a := by omega
  rw [hlen]
  apply sumRange_congr
  intro j hj
  have hlt : a + j < 2 ^ r := by omega
  have hidx : 2 ^ r + a + j = 2 ^ r + (a + j) := by omega
  unfold popcountGeIndicator
  rw [hidx, popcount_add_pow_two r (a + j) hlt]
  by_cases hc : t <= ((1 + popcount (a + j) : Nat) : Int)
  . have hc' : t - 1 <= (popcount (a + j) : Int) := by omega
    rw [ite_true_eq _ 1 0 hc, ite_true_eq _ 1 0 hc']
  . have hc' : Not (t - 1 <= (popcount (a + j) : Int)) := by omega
    rw [ite_false_eq _ 1 0 hc, ite_false_eq _ 1 0 hc']

/-- Corrected zero-based shift identity for inclusive `0 <= k <= 2 ^ r`:
`fCount t (2 ^ r) (2 ^ r + k) = fCount (t - 1) 0 k`. -/
theorem fCount_shift_zero (t : Int) (r k : Nat) (hk : k <= 2 ^ r) :
    fCount t (2 ^ r) (2 ^ r + k) = fCount (t - 1) 0 k := by
  have h := fCount_shift_interval t r 0 k (Nat.zero_le k) hk
  simpa using h

/-- `q`-bit complement duality for `fCount`: for `l + k <= 2 ^ q` and any `t : Int`,
`fCount t l (l + k) + fCount ((q : Int) - t + 1) (2 ^ q - l - k) (2 ^ q - l) = k`. -/
theorem fCount_complement_sum (t : Int) (q l k : Nat) (h : l + k <= 2 ^ q) :
    fCount t l (l + k) + fCount ((q : Int) - t + 1) (2 ^ q - l - k) (2 ^ q - l) = k := by
  unfold fCount
  have hlen1 : l + k - l = k := by omega
  have hlen2 : 2 ^ q - l - (2 ^ q - l - k) = k := by omega
  rw [hlen1, hlen2]
  have hrev :
      sumRange (popcountGeIndicator ((q : Int) - t + 1)) (2 ^ q - l - k) k =
        sumRange (fun i => 1 - popcountGeIndicator t i) l k := by
    symm
    apply sumRange_reverse_congr
    intro j hj
    have hilt : l + j < 2 ^ q := by omega
    have hidx : 2 ^ q - l - k + k - 1 - j = 2 ^ q - 1 - (l + j) := by omega
    rw [hidx]
    have hcomp := popcount_bitComplement q (l + j) hilt
    unfold popcountGeIndicator
    by_cases hc : t <= (popcount (l + j) : Int)
    . have hnot : Not ((q : Int) - t + 1 <= (popcount (2 ^ q - 1 - (l + j)) : Int)) := by omega
      rw [ite_true_eq _ 1 0 hc, ite_false_eq _ 1 0 hnot]
    . have hyes : (q : Int) - t + 1 <= (popcount (2 ^ q - 1 - (l + j)) : Int) := by omega
      rw [ite_false_eq _ 1 0 hc, ite_true_eq _ 1 0 hyes]
  rw [hrev, sumRange_add_pointwise]
  have hones :
      sumRange (fun i => popcountGeIndicator t i + (1 - popcountGeIndicator t i)) l k =
        sumRange (fun _ => 1) l k := by
    apply sumRange_congr
    intro j _
    unfold popcountGeIndicator
    split <;> omega
  rw [hones, sumRange_const_one]

/-- Specialized complement duality at the top suffix `[2 ^ q - k, 2 ^ q)` for `k <= 2 ^ q`:
`fCount t (2 ^ q - k) (2 ^ q) + fCount ((q : Int) - t + 1) 0 k = k`. -/
theorem fCount_complement_top (t : Int) (q k : Nat) (hk : k <= 2 ^ q) :
    fCount t (2 ^ q - k) (2 ^ q) + fCount ((q : Int) - t + 1) 0 k = k := by
  have h := fCount_complement_sum t q (2 ^ q - k) k (by omega)
  have h1 : 2 ^ q - k + k = 2 ^ q := by omega
  have h2 : 2 ^ q - (2 ^ q - k) - k = 0 := by omega
  have h3 : 2 ^ q - (2 ^ q - k) = k := by omega
  rw [h1, h2, h3] at h
  exact h

/-! ## Section 4: Lemmas 2 and 3 (Cumulative Induction on `2 ^ r`) -/

/-- Lemma 2 at level `q` immediately implies Lemma 3 at level `q` via `q`-bit complement duality. -/
private theorem lemma3_of_lemma2_bound (q : Nat)
    (h2 : forall l k : Nat, forall t : Int, l + k <= 2 ^ q -> fCount t 0 k <= fCount t l (l + k)) :
    forall l k : Nat, forall t : Int, l + k <= 2 ^ q ->
      fCount t l (l + k) <= fCount t (2 ^ q - k) (2 ^ q) := by
  intro l k t hlk
  have hsum1 := fCount_complement_sum t q l k hlk
  have hsum2 := fCount_complement_top t q k (by omega)
  have hl' : (2 ^ q - l - k) + k <= 2 ^ q := by omega
  have hstep := h2 (2 ^ q - l - k) k ((q : Int) - t + 1) hl'
  have heq : 2 ^ q - l - k + k = 2 ^ q - l := by omega
  rw [heq] at hstep
  omega

/-- Cumulative strong-induction invariant for Lemma 2: for every `r`, `l + k <= 2 ^ r` implies
`fCount t 0 k <= fCount t l (l + k)`. Proving this cumulatively for all `l + k <= 2 ^ r` directly
covers every strictly smaller bit-length reached in Cases 1-3 (pages 13-14). -/
private theorem lemma2_bounded (r : Nat) :
    forall l k : Nat, forall t : Int, l + k <= 2 ^ r -> fCount t 0 k <= fCount t l (l + k) := by
  induction r with
  | zero =>
    intro l k t hlk
    simp only [Nat.pow_zero] at hlk
    by_cases hk : k = 0
    . subst hk
      rw [fCount_self]
      exact Nat.zero_le _
    . have hl0 : l = 0 := by omega
      subst hl0
      simp only [Nat.zero_add]
      exact Nat.le_refl _
  | succ r ih =>
    intro l k t hlk
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := pow_two_succ_eq_add r
    by_cases hsmall : l + k <= 2 ^ r
    . exact ih l k t hsmall
    . by_cases hcase1 : 2 ^ r <= l
      . -- Case 1: `2 ^ r <= l`, so `l - 2 ^ r + k <= 2 ^ r`.
        have hshift : fCount t l (l + k) = fCount (t - 1) (l - 2 ^ r) (l - 2 ^ r + k) := by
          have hs := fCount_shift_interval t r (l - 2 ^ r) (l - 2 ^ r + k) (by omega) (by omega)
          have e1 : 2 ^ r + (l - 2 ^ r) = l := by omega
          have e2 : 2 ^ r + (l - 2 ^ r + k) = l + k := by omega
          rw [e1, e2] at hs
          exact hs
        have hih := ih (l - 2 ^ r) k (t - 1) (by omega)
        have hmono := fCount_le_pred t 0 k
        omega
      . by_cases hcase2 : k < 2 ^ r
        . -- Case 2: `l < 2 ^ r` and `k < 2 ^ r`, using Lemma 3 at level `r`.
          have hsplit := fCount_split t (l := l) (k := 2 ^ r) (m := l + k) (by omega) (by omega)
          have hshift : fCount t (2 ^ r) (l + k) = fCount (t - 1) 0 (l + k - 2 ^ r) := by
            have hs := fCount_shift_zero t r (l + k - 2 ^ r) (by omega)
            have e : 2 ^ r + (l + k - 2 ^ r) = l + k := by omega
            rw [e] at hs
            exact hs
          have hlem3 : fCount t (l + k - 2 ^ r) k <= fCount t l (2 ^ r) := by
            have h3 := lemma3_of_lemma2_bound r ih (l + k - 2 ^ r) (2 ^ r - l) t (by omega)
            have e1 : (l + k - 2 ^ r) + (2 ^ r - l) = k := by omega
            have e2 : 2 ^ r - (2 ^ r - l) = l := by omega
            rw [e1, e2] at h3
            exact h3
          have hmono := fCount_le_pred t 0 (l + k - 2 ^ r)
          have hmerge :=
            fCount_split t (l := 0) (k := l + k - 2 ^ r) (m := k) (Nat.zero_le _) (by omega)
          omega
        . -- Case 3: `l < 2 ^ r` and `2 ^ r <= k`.
          have hsp1 :=
            fCount_split t (l := l) (k := 2 ^ r + l) (m := l + k) (by omega) (by omega)
          have hsp2 :=
            fCount_split t (l := l) (k := 2 ^ r) (m := 2 ^ r + l) (by omega) (by omega)
          have hsh1 : fCount t (2 ^ r) (2 ^ r + l) = fCount (t - 1) 0 l :=
            fCount_shift_zero t r l (by omega)
          have hmono1 := fCount_le_pred t 0 l
          have hmerge1 := fCount_split t (l := 0) (k := l) (m := 2 ^ r) (Nat.zero_le l) (by omega)
          have hsh2 : fCount t (2 ^ r + l) (l + k) = fCount (t - 1) l (l + (k - 2 ^ r)) := by
            have hs := fCount_shift_interval t r l (l + (k - 2 ^ r)) (by omega) (by omega)
            have e : 2 ^ r + (l + (k - 2 ^ r)) = l + k := by omega
            rw [e] at hs
            exact hs
          have hih := ih l (k - 2 ^ r) (t - 1) (by omega)
          have hsh3 : fCount t (2 ^ r) k = fCount (t - 1) 0 (k - 2 ^ r) := by
            have hs := fCount_shift_zero t r (k - 2 ^ r) (by omega)
            have e : 2 ^ r + (k - 2 ^ r) = k := by omega
            rw [e] at hs
            exact hs
          have hmerge2 :=
            fCount_split t (l := 0) (k := 2 ^ r) (m := k) (Nat.zero_le _) (by omega)
          omega

/-- **Amano-Tarui Lemma 2 (p. 12):** For all `k, l : Nat` and any integer `t : Int`,
`fCount t 0 k <= fCount t l (l + k)`. -/
theorem lemma2_prefix_le_interval (k l : Nat) (t : Int) :
    fCount t 0 k <= fCount t l (l + k) :=
  lemma2_bounded (l + k) l k t (Nat.le_of_lt (lt_pow_two (l + k)))

/-- **Amano-Tarui Lemma 3 (p. 12):** For all `k, l, q : Nat` with `l + k <= 2 ^ q` and any integer
`t : Int`, `fCount t l (l + k) <= fCount t (2 ^ q - k) (2 ^ q)`. -/
theorem lemma3_interval_le_suffix {k l q : Nat} (hlk : l + k <= 2 ^ q) (t : Int) :
    fCount t l (l + k) <= fCount t (2 ^ q - k) (2 ^ q) :=
  lemma3_of_lemma2_bound q (fun l' k' t' _ => lemma2_prefix_le_interval k' l' t') l k t hlk

/-! ## Section 5: Lemma 1 (Key Subadditivity Inequality, Pages 14-15) -/

/-- Cumulative strong-induction invariant for Lemma 1: for all `l <= m < 2 ^ r` and `t : Int`,
`fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l)`. -/
private theorem lemma1_bounded (r : Nat) :
    forall m l : Nat, forall t : Int, l <= m -> m < 2 ^ r ->
      fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l) := by
  induction r with
  | zero =>
    intro m l t hlm hm
    simp only [Nat.pow_zero] at hm
    have hm0 : m = 0 := by omega
    have hl0 : l = 0 := by omega
    subst hm0
    subst hl0
    simp [fCount_self]
  | succ r ih =>
    intro m l t hlm hm
    have hpow : 2 ^ (r + 1) = 2 ^ r + 2 ^ r := pow_two_succ_eq_add r
    by_cases hsmall : m < 2 ^ r
    . exact ih m l t hlm hsmall
    . by_cases hcase1 : 2 ^ r <= l
      . -- Case 1: `2 ^ r <= l <= m < 2 ^ (r + 1)`.
        have hsp_m := fCount_split t (l := 0) (k := 2 ^ r) (m := m) (Nat.zero_le _) (by omega)
        have hsp_l :=
          fCount_split (t - 1) (l := 0) (k := 2 ^ r) (m := l) (Nat.zero_le _) (by omega)
        have hsh_m : fCount t (2 ^ r) m = fCount (t - 1) 0 (m - 2 ^ r) := by
          have hs := fCount_shift_zero t r (m - 2 ^ r) (by omega)
          have e : 2 ^ r + (m - 2 ^ r) = m := by omega
          rw [e] at hs
          exact hs
        have hsh_l : fCount (t - 1) (2 ^ r) l = fCount (t - 1 - 1) 0 (l - 2 ^ r) := by
          have hs := fCount_shift_zero (t - 1) r (l - 2 ^ r) (by omega)
          have e : 2 ^ r + (l - 2 ^ r) = l := by omega
          rw [e] at hs
          exact hs
        have hih := ih (m - 2 ^ r) (l - 2 ^ r) (t - 1) (by omega) (by omega)
        have hsh_mid : fCount t (2 ^ r) (2 ^ (r + 1)) = fCount (t - 1) 0 (2 ^ r) := by
          have hs := fCount_shift_zero t r (2 ^ r) (Nat.le_refl _)
          rw [<- hpow] at hs
          exact hs
        have hsh_top :
            fCount t (2 ^ (r + 1)) (m + l) = fCount (t - 1) 0 ((m - 2 ^ r) + (l - 2 ^ r)) := by
          have hs := fCount_shift_zero t (r + 1) ((m - 2 ^ r) + (l - 2 ^ r)) (by omega)
          have e : 2 ^ (r + 1) + ((m - 2 ^ r) + (l - 2 ^ r)) = m + l := by omega
          rw [e] at hs
          exact hs
        have hsp_tot1 :=
          fCount_split t (l := 0) (k := 2 ^ (r + 1)) (m := m + l) (Nat.zero_le _) (by omega)
        have hsp_tot2 :=
          fCount_split t (l := 0) (k := 2 ^ r) (m := 2 ^ (r + 1)) (Nat.zero_le _) (by omega)
        omega
      . by_cases hcase2 : m + l <= 2 ^ (r + 1)
        . -- Case 2: `l < 2 ^ r` and `(m - 2 ^ r) + l <= 2 ^ r`.
          have hsp_m := fCount_split t (l := 0) (k := 2 ^ r) (m := m) (Nat.zero_le _) (by omega)
          have hsh_m : fCount t (2 ^ r) m = fCount (t - 1) 0 (m - 2 ^ r) := by
            have hs := fCount_shift_zero t r (m - 2 ^ r) (by omega)
            have e : 2 ^ r + (m - 2 ^ r) = m := by omega
            rw [e] at hs
            exact hs
          have hlem2 := lemma2_prefix_le_interval l (m - 2 ^ r) (t - 1)
          have hmerge_mid :=
            fCount_split (t - 1) (l := 0) (k := m - 2 ^ r) (m := (m - 2 ^ r) + l)
              (Nat.zero_le _) (by omega)
          have hsh_top : fCount t (2 ^ r) (m + l) = fCount (t - 1) 0 ((m - 2 ^ r) + l) := by
            have hs := fCount_shift_zero t r ((m - 2 ^ r) + l) (by omega)
            have e : 2 ^ r + ((m - 2 ^ r) + l) = m + l := by omega
            rw [e] at hs
            exact hs
          have hsp_tot :=
            fCount_split t (l := 0) (k := 2 ^ r) (m := m + l) (Nat.zero_le _) (by omega)
          omega
        . -- Case 3: `l < 2 ^ r` and `m + l > 2 ^ (r + 1)`, using Lemma 3 in Eq. (1).
          have hsp_m := fCount_split t (l := 0) (k := 2 ^ r) (m := m) (Nat.zero_le _) (by omega)
          have hsh_m : fCount t (2 ^ r) m = fCount (t - 1) 0 (m - 2 ^ r) := by
            have hs := fCount_shift_zero t r (m - 2 ^ r) (by omega)
            have e : 2 ^ r + (m - 2 ^ r) = m := by omega
            rw [e] at hs
            exact hs
          have hsp_l :=
            fCount_split (t - 1) (l := 0) (k := m + l - 2 ^ (r + 1)) (m := l)
              (Nat.zero_le _) (by omega)
          -- Paper Eq. (1): `f_{t-1}((m + l) - 2^(r+1), l) <= f_{t-1}(m - 2^r, 2^r)`.
          have heq1 :
              fCount (t - 1) (m + l - 2 ^ (r + 1)) l <= fCount (t - 1) (m - 2 ^ r) (2 ^ r) := by
            have h3 :=
              lemma3_interval_le_suffix (k := 2 ^ (r + 1) - m) (l := m + l - 2 ^ (r + 1))
                (q := r) (by omega) (t - 1)
            have e1 : (m + l - 2 ^ (r + 1)) + (2 ^ (r + 1) - m) = l := by omega
            have e2 : 2 ^ r - (2 ^ (r + 1) - m) = m - 2 ^ r := by omega
            rw [e1, e2] at h3
            exact h3
          have hmerge_mid :=
            fCount_split (t - 1) (l := 0) (k := m - 2 ^ r) (m := 2 ^ r)
              (Nat.zero_le _) (by omega)
          have hsh_mid : fCount t (2 ^ r) (2 ^ (r + 1)) = fCount (t - 1) 0 (2 ^ r) := by
            have hs := fCount_shift_zero t r (2 ^ r) (Nat.le_refl _)
            rw [<- hpow] at hs
            exact hs
          have hsh_top :
              fCount t (2 ^ (r + 1)) (m + l) = fCount (t - 1) 0 (m + l - 2 ^ (r + 1)) := by
            have hs := fCount_shift_zero t (r + 1) (m + l - 2 ^ (r + 1)) (by omega)
            have e : 2 ^ (r + 1) + (m + l - 2 ^ (r + 1)) = m + l := by omega
            rw [e] at hs
            exact hs
          have hsp_tot1 :=
            fCount_split t (l := 0) (k := 2 ^ (r + 1)) (m := m + l) (Nat.zero_le _) (by omega)
          have hsp_tot2 :=
            fCount_split t (l := 0) (k := 2 ^ r) (m := 2 ^ (r + 1)) (Nat.zero_le _) (by omega)
          omega

/-- **Amano-Tarui Lemma 1 (p. 12):** For all natural numbers `0 <= l <= m` and any integer `t : Int`,
`fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l)`. -/
theorem lemma1_subadditive_shift {l m : Nat} (hlm : l <= m) (t : Int) :
    fCount t 0 m + fCount (t - 1) 0 l <= fCount t 0 (m + l) :=
  lemma1_bounded m m l t hlm (lt_pow_two m)

/-! ## Section 6: Sharpness Negative Controls -/

/-- Refutation of the inverted shift identity printed on page 12 (`f_t(0, k) = f_{t-1}(2^r, 2^r + k)`):
at `r = 1, k = 1, t = 1`, `fCount 1 0 1 = 0` whereas `fCount 0 2 3 = 1`. -/
theorem printed_inverted_shift_counterexample :
    fCount 1 0 1 = 0 /\ fCount 0 (2 ^ 1) (2 ^ 1 + 1) = 1 /\
      Not (fCount 1 0 1 = fCount 0 (2 ^ 1) (2 ^ 1 + 1)) := by
  decide

/-- Sharpness of the upper bound `k <= 2 ^ r` in `fCount_shift_zero`: at `r = 1, k = 3, t = 2`,
`fCount 2 (2 ^ 1) (2 ^ 1 + 3) = 1` whereas `fCount 1 0 3 = 2`. -/
theorem shift_upper_bound_sharp :
    fCount 2 (2 ^ 1) (2 ^ 1 + 3) = 1 /\ fCount 1 0 3 = 2 /\
      Not (fCount 2 (2 ^ 1) (2 ^ 1 + 3) = fCount 1 0 3) := by
  decide

/-- Sharpness of the hypothesis `l <= m` in Lemma 1: at `m = 1, l = 3, t = 2`,
`fCount 2 0 1 + fCount 1 0 3 = 2 > 1 = fCount 2 0 4`. -/
theorem lemma1_fails_when_l_gt_m :
    fCount 2 0 1 + fCount 1 0 3 = 2 /\ fCount 2 0 (1 + 3) = 1 /\
      Not (fCount 2 0 1 + fCount 1 0 3 <= fCount 2 0 (1 + 3)) := by
  decide

/-- Sharpness of the hypothesis `l + k <= 2 ^ q` in Lemma 3: at `q = 1, l = 3, k = 1, t = 2`,
`l + k = 4 > 2 = 2 ^ 1` and `fCount 2 3 4 = 1 > 0 = fCount 2 (2 ^ 1 - 1) (2 ^ 1)`. -/
theorem lemma3_fails_when_sum_gt_pow_two :
    fCount 2 3 (3 + 1) = 1 /\ fCount 2 (2 ^ 1 - 1) (2 ^ 1) = 0 /\
      Not (fCount 2 3 (3 + 1) <= fCount 2 (2 ^ 1 - 1) (2 ^ 1)) := by
  decide

end PNP.AmanoT05BinaryPopcountIntervalCore
