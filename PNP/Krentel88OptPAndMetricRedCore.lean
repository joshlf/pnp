/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import PNP.HeytingFPBinaryBridge
import PNP.PolyTimeTransducerBridge

/-!
# Krentel (1988) Optimization Function Classes `OptP[z(n)]` and Metric Reductions

This module establishes the concrete complexity-theoretic foundations of Mark W. Krentel,
*"The complexity of optimization problems"*, *Journal of Computer and System Sciences*
**36**(3):490–509 (June 1988), `doi:10.1016/0022-0000(88)90039-6` (preliminary STOC '86,
`doi:10.1145/12130.12138`), built directly over the repository's physical clocked
`BinaryMachine` / `CorePolyTimeFn` polynomial-time model (`PNP.HeytingFPBinaryBridge` and
`PNP.PolyTimeTransducerBridge`).

## Main Contents

1. **Canonical Binary & Fixed-Width MSB Arithmetic Codecs (`Section 1`):**
   - Little-endian canonical binary representation `natToBin` / `binToNat` (`0 ↦ []`, no trailing
     `false`), with exact round-trip, tail-shift (`(natToBin n).tail = natToBin (n / 2)`), and
     bit-length bounds.
   - Fixed-width MSB-first representation `natToBitsMSB` / `bitsToNatMSB` with prefix-suffix
     splitting `bitsToNatMSB (u ++ v) = bitsToNatMSB u * 2 ^ v.length + bitsToNatMSB v` and
     lexicographic comparison at the first differing bit (`bitsToNatMSB_lt_of_first_diff`).
2. **Polynomial-Time Arithmetic Combinators, `InFP`, and `InBM_NP` Verifiers (`Section 2`):**
   - `InFP (f : Word → ℕ)` defined directly as `CorePolyTimeFn (fun x => natToBin (f x))`
     (equivalent to physical clocked `BinaryMachine` transducers via
     `corePolyTimeFn_iff_bmPolyTimeFn`).
   - Concrete `CorePolyTimeFn` combinators for reversal, prefix/suffix slicing, canonical binary
     comparison (`binToNat a ≥ binToNat b`), power-of-two right-shift (`n / 2^k`), and fixed-width
     MSB conversion.
   - Bidirectional equivalence `inBM_NP_iff_corePolyTime_verifier` linking
     `UniversalMachineNKt.InBM_NP` with `CorePolyTimeFn` witness verifiers.
3. **Metric Nondeterministic Evaluators (`OptPMachine`) and `OptP[z(n)]` (`Section 3`):**
   - Executable finite witness space `wordsOfLen m` of exact cardinality `2^m`.
   - Concrete `OptPMachine` specifying polynomial witness length, `CorePolyTimeFn` witness validity
     and objective value `val(x, w) < 2 ^ z(|x|)`, and guaranteed nonemptiness, defining
     `optMax(x) := max_{w ∈ W(x)} val(x, w)` and `optMin(x) := min_{w ∈ W(x)} val(x, w)` with
     exact complement duality `optMin = (2^z - 1) - optMax(complement)`.
   - Output-length-bounded hierarchy `OptPBound`, `OptPLog`, `OptP` and inclusion chain
     `OptP[0] ⊆ OptP[O(log n)] ⊆ OptP[poly(n)] = OptP` together with `InFP ⊆ OptP`.
4. **Krentel's Metric Reductions (`MetricRed`) and Metric Closure (`Section 4`):**
   - Concrete `MetricRed f g` (`f(x) = T₂(x, g(T₁(x)))` with `CorePolyTimeFn` `T₁, T₂`),
     reflexivity (`metricRed_refl`), transitivity (`metricRed_trans`), downward closure of `InFP`
     (`inFP_downward_closed_metricRed`), and the metric-closure hierarchy
     `InFP = OptPClosure[0] ⊆ OptPClosure[O(log n)] ⊆ OptPClosure[poly(n)]`.
-/

set_option autoImplicit false

namespace PNP.Krentel88

open PNP.SATCertificate (Word)
open PNP.HeytingRefutationLattice (pairWord unpairWord fstWord sndWord isPairWord
  pairWord_length fstWord_pairWord sndWord_pairWord unpairWord_pairWord pairWord_inj)
open PNP.HeytingFPBinaryBridge
open PNP.PolyTimeTransducerBridge hiding Word

/-! ## Section 1: Canonical Binary & Fixed-Width MSB Arithmetic Codecs -/

/-- Canonical little-endian binary encoding of `n : ℕ` (`0 ↦ []`; nonzero numbers have no
trailing `false`). -/
def natToBin (n : ℕ) : Word :=
  if _h : n = 0 then [] else (n % 2 == 1) :: natToBin (n / 2)
termination_by n
decreasing_by omega

/-- Decode a little-endian binary word to a natural number. -/
def binToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * binToNat bs

/-- `natToBin 0 = []`. -/
@[simp] theorem natToBin_zero : natToBin 0 = [] := by
  rw [natToBin]; simp

/-- Unfolding equation for `natToBin n` when `n ≠ 0`. -/
theorem natToBin_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    natToBin n = (n % 2 == 1) :: natToBin (n / 2) := by
  rw [natToBin]; simp [hn]

/-- `natToBin n = []` iff `n = 0`. -/
@[simp] theorem natToBin_eq_nil_iff (n : ℕ) : natToBin n = [] ↔ n = 0 := by
  by_cases h : n = 0
  · simp [h]
  · simp [natToBin_of_ne_zero h, h]

/-- `binToNat` is a left inverse to `natToBin`. -/
@[simp] theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h : n = 0
    · subst h; simp [binToNat]
    · rw [natToBin_of_ne_zero h, binToNat, ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

/-- Injectivity of `natToBin`. -/
theorem natToBin_injective {a b : ℕ} (h : natToBin a = natToBin b) : a = b := by
  have := congrArg binToNat h
  simpa using this

/-- Every little-endian word `w` decodes to a value strictly below `2 ^ w.length`. -/
theorem binToNat_lt_two_pow (w : Word) : binToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [binToNat]
  | cons b bs ih =>
    simp only [binToNat, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- If `n < 2 ^ k`, then `(natToBin n).length ≤ k`. -/
theorem natToBin_length_le {n k : ℕ} (h : n < 2 ^ k) : (natToBin n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simp at h; omega
    subst hn; simp
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [natToBin_of_ne_zero hn, List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at h; omega
      exact Nat.succ_le_succ (ih hdiv)

/-- Taking the tail of `natToBin n` computes `natToBin (n / 2)`. -/
@[simp] theorem natToBin_tail (n : ℕ) : (natToBin n).tail = natToBin (n / 2) := by
  by_cases hn : n = 0
  · subst hn; simp
  · rw [natToBin_of_ne_zero hn, List.tail_cons]

/-- Dropping `k` bits from the front of `natToBin n` computes `natToBin (n / 2 ^ k)`. -/
theorem natToBin_drop (n k : ℕ) : (natToBin n).drop k = natToBin (n / 2 ^ k) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [← List.drop_tail, natToBin_tail, ih, Nat.div_div_eq_div_mul, pow_succ']

/-- Little-endian binary representation of `2 * n + b.toNat`. -/
theorem natToBin_two_mul_add (n : ℕ) (b : Bool) :
    natToBin (2 * n + b.toNat) = if n = 0 ∧ b = false then [] else b :: natToBin n := by
  by_cases h0 : n = 0 ∧ b = false
  · rcases h0 with ⟨rfl, rfl⟩; simp
  · have hne : 2 * n + b.toNat ≠ 0 := by
      cases b
      · simp at h0; omega
      · simp
    simp only [h0, ↓reduceIte, natToBin_of_ne_zero hne]
    cases b
    · simp only [Bool.toNat_false, Nat.add_zero, Nat.mul_mod_right, Nat.mul_div_right _ (by omega : 0 < 2)]
      rfl
    · simp only [Bool.toNat_true, Nat.mul_add_mod, show 1 % 2 = 1 by decide, beq_self_eq_true]
      congr 1
      have h1 : (2 * n + 1) / 2 = n := by omega
      exact congrArg natToBin h1

/-- A little-endian word is canonical iff it does not end in `false`. -/
def IsCanonicalBin (w : Word) : Prop :=
  w.getLast? ≠ some false

/-- `natToBin n` is always canonical (no trailing `false`). -/
theorem isCanonicalBin_natToBin (n : ℕ) : IsCanonicalBin (natToBin n) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0; simp [IsCanonicalBin]
    · rw [natToBin_of_ne_zero h0]
      unfold IsCanonicalBin
      cases htail : natToBin (n / 2) with
      | nil =>
        have hd0 : n / 2 = 0 := (natToBin_eq_nil_iff (n / 2)).mp htail
        have hn1 : n = 1 := by omega
        subst hn1; simp
      | cons c cs =>
        rw [List.getLast?_cons_cons]
        have hih := ih (n / 2) (by omega)
        unfold IsCanonicalBin at hih
        rwa [htail] at hih

/-- Canonical little-endian words round-trip through `binToNat` and `natToBin`. -/
theorem natToBin_binToNat_of_canonical {w : Word} (hw : IsCanonicalBin w) :
    natToBin (binToNat w) = w := by
  induction w with
  | nil => simp [binToNat]
  | cons b bs ih =>
    cases bs with
    | nil =>
      cases b with
      | false => exfalso; exact hw rfl
      | true => simp [binToNat, natToBin_of_ne_zero]
    | cons c cs =>
      have hbs : IsCanonicalBin (c :: cs) := by
        unfold IsCanonicalBin at hw ⊢
        simpa [List.getLast?_cons_cons] using hw
      have hih := ih hbs
      have hne : binToNat (c :: cs) ≠ 0 := by
        intro hz
        have hnil := congrArg natToBin hz
        rw [hih, natToBin_zero] at hnil
        cases hnil
      have htot : binToNat (b :: c :: cs) = 2 * binToNat (c :: cs) + b.toNat := by
        simp only [binToNat]; cases b <;> simp [Nat.add_comm]
      rw [htot, natToBin_two_mul_add]
      have hnot : ¬(binToNat (c :: cs) = 0 ∧ b = false) := fun h => hne h.1
      simp only [hnot, ↓reduceIte, hih]

/-- Strip all leading `false` bits from a big-endian (MSB-first) bit list. -/
def stripLeadingFalse : Word → Word
  | [] => []
  | false :: bs => stripLeadingFalse bs
  | true :: bs => true :: bs

/-- `stripLeadingFalse` leaves a list starting with `true` or empty. -/
theorem isCanonicalBin_reverse_stripLeadingFalse (w : Word) :
    IsCanonicalBin (stripLeadingFalse w).reverse := by
  induction w with
  | nil => simp [stripLeadingFalse, IsCanonicalBin]
  | cons b bs ih =>
    cases b with
    | false => exact ih
    | true => simp [stripLeadingFalse, IsCanonicalBin]

/-- Evaluate an MSB-first (big-endian) bit list to a natural number. -/
def bitsToNatMSB (w : Word) : ℕ :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- Helper relating `foldl` with nonzero accumulator to `bitsToNatMSB`. -/
theorem foldl_bitsToNatMSB (acc : ℕ) (w : Word) :
    w.foldl (fun a b => 2 * a + if b then 1 else 0) acc =
      acc * 2 ^ w.length + bitsToNatMSB w := by
  induction w generalizing acc with
  | nil => simp [bitsToNatMSB]
  | cons b bs ih =>
    simp only [bitsToNatMSB, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * acc + if b then 1 else 0), ih (if b then 1 else 0)]
    rw [pow_succ']
    ring

/-- `bitsToNatMSB` on `[]` is `0`. -/
@[simp] theorem bitsToNatMSB_nil : bitsToNatMSB [] = 0 := rfl

/-- Unfolding `bitsToNatMSB` on `b :: bs`. -/
theorem bitsToNatMSB_cons (b : Bool) (bs : Word) :
    bitsToNatMSB (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + bitsToNatMSB bs := by
  simp only [bitsToNatMSB, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact foldl_bitsToNatMSB (if b then 1 else 0) bs

/-- Prefix-suffix decomposition of `bitsToNatMSB`. -/
theorem bitsToNatMSB_append (u v : Word) :
    bitsToNatMSB (u ++ v) = bitsToNatMSB u * 2 ^ v.length + bitsToNatMSB v := by
  simp only [bitsToNatMSB, List.foldl_append]
  exact foldl_bitsToNatMSB (bitsToNatMSB u) v

/-- Every MSB-first word `w` decodes strictly below `2 ^ w.length`. -/
theorem bitsToNatMSB_lt_two_pow (w : Word) : bitsToNatMSB w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    rw [bitsToNatMSB_cons, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Dividing `bitsToNatMSB (u ++ v)` by `2 ^ v.length` recovers `bitsToNatMSB u` verbatim. -/
theorem bitsToNatMSB_append_div (u v : Word) :
    bitsToNatMSB (u ++ v) / 2 ^ v.length = bitsToNatMSB u := by
  rw [bitsToNatMSB_append, Nat.mul_comm, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt (bitsToNatMSB_lt_two_pow v), Nat.add_zero]

/-- Reversing a word swaps `binToNat` and `bitsToNatMSB`. -/
theorem binToNat_reverse (w : Word) : binToNat w.reverse = bitsToNatMSB w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, bitsToNatMSB_cons]
    have hbin_app : ∀ (xs : Word) (c : Bool),
        binToNat (xs ++ [c]) = binToNat xs + (if c then 1 else 0) * 2 ^ xs.length := by
      intro xs c
      induction xs with
      | nil => simp [binToNat]
      | cons x xs' ihx =>
        simp only [List.cons_append, binToNat, List.length_cons, pow_succ', ihx]
        ring
    rw [hbin_app bs.reverse b, ih, List.length_reverse, Nat.add_comm]

/-- Stripping leading `false` bits preserves `bitsToNatMSB`. -/
@[simp] theorem bitsToNatMSB_stripLeadingFalse (w : Word) :
    bitsToNatMSB (stripLeadingFalse w) = bitsToNatMSB w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    cases b with
    | false =>
      simp only [stripLeadingFalse, bitsToNatMSB_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.zero_mul, Nat.zero_add]
      exact ih
    | true => rfl

/-- Canonical little-endian binary of `bitsToNatMSB w` is `(stripLeadingFalse w).reverse`. -/
theorem natToBin_bitsToNatMSB (w : Word) :
    natToBin (bitsToNatMSB w) = (stripLeadingFalse w).reverse := by
  rw [← bitsToNatMSB_stripLeadingFalse w, ← binToNat_reverse]
  exact natToBin_binToNat_of_canonical (isCanonicalBin_reverse_stripLeadingFalse w)

/-- Fixed-width `k`-bit MSB-first binary encoding of `n : ℕ`. -/
def natToBitsMSB : ℕ → ℕ → Word
  | 0, _ => []
  | k + 1, n => natToBitsMSB k (n / 2) ++ [n % 2 == 1]

/-- `natToBitsMSB k n` has exact length `k`. -/
@[simp] theorem natToBitsMSB_length (k n : ℕ) : (natToBitsMSB k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBitsMSB, ih]

/-- `bitsToNatMSB (natToBitsMSB k n) = n % 2 ^ k`. -/
theorem bitsToNatMSB_natToBitsMSB_mod (k n : ℕ) :
    bitsToNatMSB (natToBitsMSB k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [natToBitsMSB, Nat.mod_one]
  | succ k ih =>
    rw [natToBitsMSB, bitsToNatMSB_append, ih, List.length_singleton, pow_one]
    have hbit : bitsToNatMSB [n % 2 == 1] = n % 2 := by
      simp only [bitsToNatMSB_cons, bitsToNatMSB_nil, List.length_nil, pow_zero, Nat.mul_one,
        Nat.add_zero]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm]
    rw [hbit, pow_succ', Nat.mod_mul]
    ring

/-- Exact round-trip for `natToBitsMSB k n` when `n < 2 ^ k`. -/
theorem bitsToNatMSB_natToBitsMSB {k n : ℕ} (h : n < 2 ^ k) :
    bitsToNatMSB (natToBitsMSB k n) = n := by
  rw [bitsToNatMSB_natToBitsMSB_mod, Nat.mod_eq_of_lt h]

/-- `natToBitsMSB` is the exact inverse of `bitsToNatMSB` on words of length `k`. -/
theorem natToBitsMSB_bitsToNatMSB (w : Word) :
    natToBitsMSB w.length (bitsToNatMSB w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton xs b ih =>
    rw [List.length_append, List.length_singleton, natToBitsMSB, bitsToNatMSB_append,
      List.length_singleton, pow_one]
    have hb : bitsToNatMSB [b] = if b then 1 else 0 := by
      simp [bitsToNatMSB_cons]
    rw [hb]
    have hdiv : (bitsToNatMSB xs * 2 + if b then 1 else 0) / 2 = bitsToNatMSB xs := by
      cases b <;> (simp; try omega)
    have hmod : ((bitsToNatMSB xs * 2 + if b then 1 else 0) % 2 == 1) = b := by
      cases b <;> simp
    rw [hdiv, hmod, ih]

/-- Injectivity of `bitsToNatMSB` on equal-length words. -/
theorem bitsToNatMSB_inj_of_length_eq {u v : Word} (hlen : u.length = v.length)
    (hval : bitsToNatMSB u = bitsToNatMSB v) : u = v := by
  have h1 := natToBitsMSB_bitsToNatMSB u
  have h2 := natToBitsMSB_bitsToNatMSB v
  rw [hlen, hval] at h1
  exact h1.symm.trans h2

/-- **Lexicographic-order lemma for MSB bitstrings:** if equal-length words `u, v` agree on
their prefix before `i` and `u[i] = false`, `v[i] = true`, then `bitsToNatMSB u < bitsToNatMSB v`. -/
theorem bitsToNatMSB_lt_of_first_diff {u v : Word} (hlen : u.length = v.length)
    {i : ℕ} (hi : i < u.length)
    (hpre : u.take i = v.take i)
    (hu : u[i] = false)
    (hv : v[i]'(by omega) = true) :
    bitsToNatMSB u < bitsToNatMSB v := by
  have hu_split : u = u.take i ++ false :: u.drop (i + 1) := by
    have h1 := (List.take_append_drop i u).symm
    have h2 : u.drop i = u[i] :: u.drop (i + 1) := List.drop_eq_getElem_cons hi
    rw [h2, hu] at h1; exact h1
  have hv_split : v = v.take i ++ true :: v.drop (i + 1) := by
    have h1 := (List.take_append_drop i v).symm
    have h2 : v.drop i = v[i]'(by omega) :: v.drop (i + 1) := List.drop_eq_getElem_cons (by omega)
    rw [h2, hv] at h1; exact h1
  have hdrop_len : (u.drop (i + 1)).length = (v.drop (i + 1)).length := by
    simp [hlen]
  conv_lhs => rw [hu_split]
  conv_rhs => rw [hv_split]
  rw [bitsToNatMSB_append, bitsToNatMSB_append, hpre, bitsToNatMSB_cons, bitsToNatMSB_cons,
    List.length_cons, List.length_cons, hdrop_len]
  have hlt := bitsToNatMSB_lt_two_pow (u.drop (i + 1))
  rw [hdrop_len] at hlt
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
  omega

/-- Every pair of distinct equal-length words has a least index where they differ. -/
theorem exists_first_diff {u v : Word} (hlen : u.length = v.length) (hne : u ≠ v) :
    ∃ (i : ℕ) (hi : i < u.length),
      u.take i = v.take i ∧ u[i] ≠ v[i]'(by omega) := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => exact absurd rfl hne
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases v with
    | nil => simp at hlen
    | cons b bs =>
      have hlen' : as.length = bs.length := by simpa using hlen
      by_cases hab : a = b
      · subst hab
        have hne' : as ≠ bs := fun h => hne (by rw [h])
        obtain ⟨i, hi, hpre, hdiff⟩ := ih hlen' hne'
        exact ⟨i + 1, Nat.succ_lt_succ hi, by simp [hpre], by simpa using hdiff⟩
      · exact ⟨0, Nat.zero_lt_succ _, rfl, hab⟩

/-- `bitsToNatMSB` of all-`false` word is `0`. -/
@[simp] theorem bitsToNatMSB_replicate_false (k : ℕ) :
    bitsToNatMSB (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, bitsToNatMSB_cons, ih]
    simp

/-- `natToBitsMSB k 0 = List.replicate k false`. -/
@[simp] theorem natToBitsMSB_zero (k : ℕ) : natToBitsMSB k 0 = List.replicate k false := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [natToBitsMSB, Nat.zero_div, ih, List.replicate_succ']
    simp

/-! ## Section 2: Core Polynomial-Time Arithmetic Combinators, `InFP`, and `InBM_NP` Verifiers -/

/-- A function `f : Word → ℕ` belongs to `InFP` iff its canonical binary encoding
`x ↦ natToBin (f x)` is computable in `CorePolyTimeFn` (equivalently by a physical clocked
`BinaryMachine` transducer via `corePolyTimeFn_iff_bmPolyTimeFn`). -/
def InFP (f : Word → ℕ) : Prop :=
  CorePolyTimeFn (fun x => natToBin (f x))

/-- Every `InFP` function is bounded by `2 ^ (c * (|x| + 1) ^ d)` for some polynomial. -/
theorem InFP.poly_bit_bound {f : Word → ℕ} (hf : InFP f) :
    ∃ c d : ℕ, ∀ x : Word, f x < 2 ^ (c * (x.length + 1) ^ d) := by
  rcases hf with ⟨w⟩
  refine ⟨w.coeff, w.deg, fun x => ?_⟩
  have hlen : (natToBin (f x)).length ≤ w.coeff * (x.length + 1) ^ w.deg := w.toPolyWitness.len_le x
  have hlt : f x < 2 ^ (natToBin (f x)).length := by
    simpa only [binToNat_natToBin] using binToNat_lt_two_pow (natToBin (f x))
  exact lt_of_lt_of_le hlt (Nat.pow_le_pow_right (by decide) hlen)

/-- Extensionality for `InFP`. -/
theorem inFP_of_eq {f g : Word → ℕ} (hf : InFP f) (heq : ∀ x, f x = g x) : InFP g :=
  hf.of_eq fun x => congrArg natToBin (heq x)

/-- Every constant `ℕ` function lies in `InFP`. -/
theorem inFP_const (k : ℕ) : InFP (fun _ => k) :=
  core_const (natToBin k)

/-- Precomposing an `InFP` function with a `CorePolyTimeFn` stays in `InFP`. -/
theorem inFP_comp_word {f : Word → ℕ} {g : Word → Word} (hf : InFP f) (hg : CorePolyTimeFn g) :
    InFP (fun x => f (g x)) :=
  core_comp hf hg

/-- Composing `core_headBit` with a `CorePolyTimeFn` stays in `CorePolyTimeFn`. -/
theorem core_headBit_of {f : Word → Word} (hf : CorePolyTimeFn f) :
    CorePolyTimeFn (fun x => match f x with | [] => [] | b :: _ => [b]) :=
  core_comp core_headBit hf

/-- Word reversal is in `CorePolyTimeFn`. -/
theorem core_reverse_word : CorePolyTimeFn (fun x : Word => x.reverse) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = u.length) 3 1
    (fun u => ⟨u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil =>
        exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
        exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem out) = pairWord [] (rem.reverse ++ out) := by
    intro xs
    induction xs with
    | nil =>
      intro rem out u h
      cases rem with
      | nil => rfl
      | cons _ _ => simp at h
    | cons _ xs ih =>
      intro rem out u h
      cases rem with
      | nil => simp at h
      | cons b rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons]
        rw [ih rs (b :: out) u (Nat.succ.inj h)]
        simp [List.reverse_cons, List.append_assoc]
  exact (core_snd_of hloop).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using congrArg sndWord (hfold x x [] x rfl)

/-- Stripping leading `false` bits is in `CorePolyTimeFn`. -/
theorem core_stripLeadingFalse : CorePolyTimeFn stripLeadingFalse := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    if acc.isEmpty then [] else if acc.headD false then acc else acc.tail
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hacc) (core_const [])
      (core_ite (core_headBit_of hacc) hacc (core_tailW_of hacc))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (sndWord p) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id core_id hstep
    (fun u acc => acc.length ≤ u.length) 1 1 (fun _ => le_rfl)
    (fun u _ acc hl => by
      refine ⟨by rw [Nat.one_mul, Nat.pow_one]; omega, ?_⟩
      dsimp only [step]
      cases acc with
      | nil => simp
      | cons b bs => cases b <;> simp at hl ⊢ <;> omega)
  have hfold : ∀ (xs w u : Word), w.length ≤ xs.length →
      xs.foldl (fun a b => step b a u) w = stripLeadingFalse w := by
    intro xs
    induction xs with
    | nil =>
      intro w u h
      have hw : w = [] := by simp at h; exact h
      subst hw; rfl
    | cons _ xs ih =>
      intro w u h
      cases w with
      | nil =>
        simp only [List.foldl_cons, step, List.isEmpty_nil, ↓reduceIte]
        exact ih [] u (Nat.zero_le _)
      | cons b bs =>
        cases b with
        | false =>
          simp only [List.foldl_cons, step, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, List.tail_cons, stripLeadingFalse]
          exact ih bs u (by simp at h; omega)
        | true =>
          simp only [List.foldl_cons, step, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
            List.headD_cons, stripLeadingFalse]
          have hkeep : ∀ (ys : Word), ys.foldl (fun a c => step c a u) (true :: bs) = true :: bs := by
            intro ys
            induction ys with
            | nil => rfl
            | cons _ ys ihy =>
              simp only [List.foldl_cons, step, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
                List.headD_cons]
              exact ihy
          exact hkeep xs
  exact hloop.of_eq fun x => hfold x x x le_rfl

/-- Converting an MSB-first bitstring to canonical little-endian binary is `CorePolyTimeFn`. -/
theorem core_natToBin_bitsToNatMSB : CorePolyTimeFn (fun w => natToBin (bitsToNatMSB w)) :=
  (core_comp core_reverse_word core_stripLeadingFalse).of_eq fun w =>
    (natToBin_bitsToNatMSB w).symm

/-- Dropping `(lenFn x).length` leading bits from `srcFn x` is `CorePolyTimeFn`. -/
theorem core_drop_by_len {srcFn lenFn : Word → Word}
    (hsrc : CorePolyTimeFn srcFn) (hlen : CorePolyTimeFn lenFn) :
    CorePolyTimeFn (fun x => (srcFn x).drop (lenFn x).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ => acc.tail
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    core_tailW_of (core_fst_of core_snd)
  rcases hsrc with ⟨ws⟩
  have hloop := core_loopBits_bounded hlen ⟨ws⟩ hstep
    (fun u acc => acc.length ≤ (srcFn u).length) ws.coeff ws.deg (fun _ => le_rfl)
    (fun u _ acc hl => ⟨hl.trans (ws.toPolyWitness.len_le u), by
      dsimp only [step]
      cases acc with
      | nil => simp
      | cons _ _ => simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs acc u : Word),
      xs.foldl (fun a b => step b a u) acc = acc.drop xs.length := by
    intro xs
    induction xs with
    | nil => intro acc u; simp
    | cons b xs ih =>
      intro acc u
      simp only [List.foldl_cons, List.length_cons]
      rw [ih (step b acc u) u]
      exact List.drop_tail
  exact hloop.of_eq fun x => hfold (lenFn x) (srcFn x) x

/-- Taking the first `(lenFn x).length` bits of `srcFn x` is `CorePolyTimeFn`. -/
theorem core_take_by_len {srcFn lenFn : Word → Word}
    (hsrc : CorePolyTimeFn srcFn) (hlen : CorePolyTimeFn lenFn) :
    CorePolyTimeFn (fun x => (srcFn x).take (lenFn x).length) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (rem.headD false :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hout := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc (core_pair (core_tailW_of hrem)
      (core_ite (core_headBit_of hrem) (core_consBit_of hout true)
        (core_consBit_of hout false)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  rcases hsrc with ⟨ws⟩
  have hloop := core_loopBits_bounded hlen (core_pair ⟨ws⟩ (core_const [])) hstep
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (srcFn u).length)
    (3 * ws.coeff + 2) ws.deg (fun u => ⟨srcFn u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have h1 : 1 ≤ (u.length + 1) ^ ws.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hsl := ws.toPolyWitness.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil =>
        exact ⟨[], out, by simp only [step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons b rs =>
        exact ⟨rs, b :: out, by simp only [step, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word),
      xs.foldl (fun a b => step b a u) (pairWord rem out) =
        pairWord (rem.drop xs.length) ((rem.take xs.length).reverse ++ out) := by
    intro xs
    induction xs with
    | nil => intro rem out u; simp
    | cons _ xs ih =>
      intro rem out u
      cases rem with
      | nil =>
        simp only [List.foldl_cons, step, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte]
        rw [ih [] out u]
        simp
      | cons b rs =>
        simp only [List.foldl_cons, step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, List.length_cons,
          List.drop_succ_cons, List.take_succ_cons, List.reverse_cons, List.append_assoc,
          List.singleton_append]
        exact ih rs (b :: out) u
  exact (core_comp core_reverse_word (core_snd_of hloop)).of_eq fun x => by
    have h := congrArg sndWord (hfold (lenFn x) (srcFn x) [] x)
    simp only [sndWord_pairWord, List.append_nil] at h
    rw [h, List.reverse_reverse]

/-- Dividing `f x` by `2 ^ (shiftFn x).length` is `InFP` whenever `f` is `InFP` and `shiftFn` is
`CorePolyTimeFn`. -/
theorem core_natToBin_div_two_pow {f : Word → ℕ} {shiftFn : Word → Word}
    (hf : InFP f) (hshift : CorePolyTimeFn shiftFn) :
    InFP (fun x => f x / 2 ^ (shiftFn x).length) :=
  (core_drop_by_len hf hshift).of_eq fun x => natToBin_drop (f x) (shiftFn x).length

/-- Replicating a constant bit `b` to match `(lenFn x).length` is `CorePolyTimeFn`. -/
theorem core_replicate_by_len (b : Bool) {lenFn : Word → Word} (hlen : CorePolyTimeFn lenFn) :
    CorePolyTimeFn (fun x => List.replicate (lenFn x).length b) := by
  rcases hlen with ⟨wl⟩
  let step2 : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (b :: sndWord acc)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep2 : CorePolyTimeFn (fun p =>
      step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc)) (core_consBit_of (core_snd_of hacc) b))).of_eq
      fun p => by dsimp only [step2]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop2 := core_loopBits_bounded ⟨wl⟩ (core_pair ⟨wl⟩ (core_const [])) hstep2
    (fun u acc => ∃ rem out, acc = pairWord rem out ∧ rem.length + out.length = (lenFn u).length)
    (3 * wl.coeff + 2) wl.deg (fun u => ⟨lenFn u, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, out, hacc, hl⟩ => by
      subst hacc
      have h1 : 1 ≤ (u.length + 1) ^ wl.deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hll := wl.toPolyWitness.len_le u
      refine ⟨by rw [pairWord_length, Nat.add_mul, Nat.mul_assoc]; omega, ?_⟩
      cases rem with
      | nil =>
        exact ⟨[], out, by simp only [step2, fstWord_pairWord, List.isEmpty_nil, ↓reduceIte], hl⟩
      | cons _ rs =>
        exact ⟨rs, b :: out, by simp only [step2, fstWord_pairWord, sndWord_pairWord,
          List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons],
          by simp only [List.length_cons] at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word), rem.length = xs.length →
      xs.foldl (fun a c => step2 c a u) (pairWord rem out) =
        pairWord [] (List.replicate rem.length b ++ out) := by
    intro xs
    induction xs with
    | nil =>
      intro rem out u h
      cases rem with
      | nil => simp
      | cons _ _ => simp at h
    | cons _ xs ih =>
      intro rem out u h
      cases rem with
      | nil => simp at h
      | cons _ rs =>
        simp only [List.foldl_cons, step2, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
          Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        rw [ih rs (b :: out) u (Nat.succ.inj h)]
        simp [List.replicate_succ', List.append_assoc]
  exact (core_snd_of hloop2).of_eq fun x => by
    simpa only [sndWord_pairWord, List.append_nil] using
      congrArg sndWord (hfold (lenFn x) (lenFn x) [] x rfl)

/-- Converting a canonical little-endian binary number `natToBin (f x)` (with `f x < 2 ^ k`) into
its fixed-width `k`-bit MSB-first word `natToBitsMSB k (f x)` is `CorePolyTimeFn`. -/
theorem core_natToBitsMSB_of_inFP {f : Word → ℕ} {kFn : Word → Word}
    (hf : InFP f) (hk : CorePolyTimeFn kFn)
    (hbound : ∀ x, f x < 2 ^ (kFn x).length) :
    CorePolyTimeFn (fun x => natToBitsMSB (kFn x).length (f x)) := by
  have hpad : CorePolyTimeFn (fun x =>
      ((natToBin (f x) ++ List.replicate (kFn x).length false).take (kFn x).length).reverse) :=
    core_comp core_reverse_word
      (core_take_by_len (core_append hf (core_replicate_by_len false hk)) hk)
  refine hpad.of_eq fun x => ?_
  set k := (kFn x).length
  set w := ((natToBin (f x) ++ List.replicate k false).take k).reverse
  have hlen_bin : (natToBin (f x)).length ≤ k := natToBin_length_le (hbound x)
  have hw_len : w.length = k := by
    simp only [w, List.length_reverse, List.length_take, List.length_append, List.length_replicate]
    omega
  have hw_val : bitsToNatMSB w = f x := by
    rw [← binToNat_reverse]
    simp only [w, List.reverse_reverse]
    have htake : (natToBin (f x) ++ List.replicate k false).take k =
        natToBin (f x) ++ List.replicate (k - (natToBin (f x)).length) false := by
      rw [List.take_append, List.take_of_length_le hlen_bin, List.take_replicate,
        Nat.min_eq_left (Nat.sub_le _ _)]
    rw [htake]
    have hbin_zeros : ∀ (xs : Word) (m : ℕ), binToNat (xs ++ List.replicate m false) = binToNat xs := by
      intro xs m
      induction xs with
      | nil =>
        induction m with
        | zero => rfl
        | succ m ihm =>
          rw [List.nil_append] at ihm ⊢
          simp [List.replicate_succ, binToNat, ihm]
      | cons b bs ihb => simp [binToNat, ihb]
    rw [hbin_zeros, binToNat_natToBin]
  have hmsb := natToBitsMSB_bitsToNatMSB w
  rw [hw_len, hw_val] at hmsb
  exact hmsb.symm

/-- Executable little-endian binary comparison step for `binToNat a ≥ binToNat b`. -/
private def binGeStep (_ : Bool) (acc _ : Word) : Word :=
  let a := fstWord acc
  let bc := sndWord acc
  let b := fstWord bc
  let ge := sndWord bc
  if a.isEmpty then acc
  else if b.isEmpty then acc
  else
    let ba := a.headD false
    let bb := b.headD false
    let ge' := if ba == bb then ge else [ba]
    pairWord a.tail (pairWord b.tail ge')

/-- Final decision after exhausting the shorter little-endian canonical binary word: if `a` still
has remaining bits (canonical => nonzero high bit), `a ≥ b`; else if `b` has remaining bits,
`a < b`; else use the tracked `ge` flag. -/
private def binGeFinish (acc : Word) : Bool :=
  let a := fstWord acc
  let bc := sndWord acc
  let b := fstWord bc
  let ge := sndWord bc
  if !a.isEmpty then true
  else if !b.isEmpty then false
  else ge.headD false

private theorem binGe_foldl (xs a b : Word) (ge : Bool) (hxs : min a.length b.length ≤ xs.length)
    (ha : IsCanonicalBin a) (hb : IsCanonicalBin b) :
    binGeFinish (xs.foldl (fun acc c => binGeStep c acc []) (pairWord a (pairWord b [ge]))) =
      decide (binToNat b < binToNat a ∨ (binToNat b = binToNat a ∧ ge = true)) := by
  induction xs generalizing a b ge with
  | nil =>
    have hmin : a.length = 0 ∨ b.length = 0 := by
      simp only [List.length_nil, Nat.le_zero] at hxs
      rcases le_total a.length b.length with hle | hle
      · left; rwa [Nat.min_eq_left hle] at hxs
      · right; rwa [Nat.min_eq_right hle] at hxs
    rcases hmin with ha0 | hb0
    · have ha_nil : a = [] := List.eq_nil_of_length_eq_zero ha0
      subst ha_nil
      cases b with
      | nil => simp [binGeFinish, binToNat]
      | cons c cs =>
        have hb_pos : 0 < binToNat (c :: cs) := by
          by_contra h0
          have hz : binToNat (c :: cs) = 0 := by omega
          have := natToBin_binToNat_of_canonical hb
          rw [hz, natToBin_zero] at this
          cases this
        have hfalse : ¬(binToNat (c :: cs) < binToNat [] ∨
            binToNat (c :: cs) = binToNat [] ∧ ge = true) := by
          change ¬(binToNat (c :: cs) < 0 ∨ binToNat (c :: cs) = 0 ∧ ge = true)
          omega
        rw [decide_eq_false hfalse]
        simp [binGeFinish]
    · have hb_nil : b = [] := List.eq_nil_of_length_eq_zero hb0
      subst hb_nil
      cases a with
      | nil => simp [binGeFinish, binToNat]
      | cons c cs =>
        have ha_pos : 0 < binToNat (c :: cs) := by
          by_contra h0
          have hz : binToNat (c :: cs) = 0 := by omega
          have := natToBin_binToNat_of_canonical ha
          rw [hz, natToBin_zero] at this
          cases this
        have htrue : binToNat [] < binToNat (c :: cs) ∨
            binToNat [] = binToNat (c :: cs) ∧ ge = true :=
          Or.inl (by simpa [binToNat] using ha_pos)
        rw [decide_eq_true htrue]
        simp [binGeFinish]
  | cons c xs ih =>
    cases a with
    | nil =>
      have hstep_nil : binGeStep c (pairWord [] (pairWord b [ge])) [] = pairWord [] (pairWord b [ge]) := by
        simp [binGeStep]
      rw [List.foldl_cons, hstep_nil]
      exact ih [] b ge (by simp) ha hb
    | cons ba as =>
      cases b with
      | nil =>
        have hstep_nil : binGeStep c (pairWord (ba :: as) (pairWord [] [ge])) [] =
            pairWord (ba :: as) (pairWord [] [ge]) := by
          simp [binGeStep]
        rw [List.foldl_cons, hstep_nil]
        exact ih (ba :: as) [] ge (by simp) ha hb
      | cons bb bs =>
        have has_can : IsCanonicalBin as := by
          cases as with
          | nil => simp [IsCanonicalBin]
          | cons _ _ =>
            unfold IsCanonicalBin at ha ⊢
            simpa [List.getLast?_cons_cons] using ha
        have hbs_can : IsCanonicalBin bs := by
          cases bs with
          | nil => simp [IsCanonicalBin]
          | cons _ _ =>
            unfold IsCanonicalBin at hb ⊢
            simpa [List.getLast?_cons_cons] using hb
        have hstep_cons : binGeStep c (pairWord (ba :: as) (pairWord (bb :: bs) [ge])) [] =
            pairWord as (pairWord bs [if ba == bb then ge else ba]) := by
          simp only [binGeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
          cases ba <;> cases bb <;> rfl
        rw [List.foldl_cons, hstep_cons, ih as bs (if ba == bb then ge else ba)
          (by simp only [List.length_cons] at hxs; omega) has_can hbs_can]
        congr 1
        simp only [binToNat]
        cases ba <;> cases bb <;> cases ge <;> simp <;> omega

/-- Exact comparison `decide (g x ≤ f x)` for two `InFP` functions is `CorePolyTimeFn`. -/
theorem core_inFP_le {f g : Word → ℕ} (hf : InFP f) (hg : InFP g) :
    CorePolyTimeFn (fun x => [decide (g x ≤ f x)]) := by
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have ha := core_fst_of hacc
  have hbc := core_snd_of hacc
  have hb := core_fst_of hbc
  have hge := core_snd_of hbc
  have hstep : CorePolyTimeFn (fun p =>
      binGeStep ((fstWord p).headD false) (fstWord (sndWord p)) []) := by
    have hba : CorePolyTimeFn (fun p => [(fstWord (fstWord (sndWord p))).headD false]) :=
      (core_ite (core_headBit_of ha) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases fstWord (fstWord (sndWord p)) with
        | nil => rfl
        | cons c _ => cases c <;> rfl
    have hbb : CorePolyTimeFn (fun p => [(fstWord (sndWord (fstWord (sndWord p)))).headD false]) :=
      (core_ite (core_headBit_of hb) (core_const [true]) (core_const [false])).of_eq fun p => by
        cases fstWord (sndWord (fstWord (sndWord p))) with
        | nil => rfl
        | cons c _ => cases c <;> rfl
    have hge' : CorePolyTimeFn (fun p =>
        if ((fstWord (fstWord (sndWord p))).headD false ==
            (fstWord (sndWord (fstWord (sndWord p)))).headD false)
        then sndWord (sndWord (fstWord (sndWord p)))
        else [(fstWord (fstWord (sndWord p))).headD false]) :=
      (core_ite (core_eq hba hbb) hge hba).of_eq fun p => by
        cases (fstWord (fstWord (sndWord p))).headD false <;>
          cases (fstWord (sndWord (fstWord (sndWord p)))).headD false <;> simp
    exact (core_ite (core_isNil_of ha) hacc (core_ite (core_isNil_of hb) hacc
      (core_pair (core_tailW_of ha) (core_pair (core_tailW_of hb) hge')))).of_eq fun p => by
      dsimp only [binGeStep]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons c1 _ =>
        cases fstWord (sndWord (fstWord (sndWord p))) with
        | nil => simp
        | cons c2 _ => cases c1 <;> cases c2 <;> simp
  rcases hf with ⟨wf⟩
  rcases hg with ⟨wg⟩
  let D := max wf.deg wg.deg
  let C := 2 * wf.coeff + 2 * wg.coeff + 10
  have hloop := core_loopBits_bounded (stepFn := fun c acc _ => binGeStep c acc [])
    ⟨wf⟩
    (core_pair ⟨wf⟩ (core_pair ⟨wg⟩ (core_const [true])))
    hstep
    (fun u acc => ∃ a b ge, acc = pairWord a (pairWord b [ge]) ∧
      a.length ≤ (natToBin (f u)).length ∧ b.length ≤ (natToBin (g u)).length)
    C D
    (fun u => ⟨natToBin (f u), natToBin (g u), true, rfl, le_rfl, le_rfl⟩)
    (fun u _ acc ⟨a, b, ge, hacc, hla, hlb⟩ => by
      subst hacc
      have hn : 1 ≤ u.length + 1 := Nat.succ_pos _
      have h1 : 1 ≤ (u.length + 1) ^ D := Nat.one_le_pow _ _ hn
      have hfl : (natToBin (f u)).length ≤ wf.coeff * (u.length + 1) ^ D :=
        (wf.toPolyWitness.len_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_left _ _)))
      have hgl : (natToBin (g u)).length ≤ wg.coeff * (u.length + 1) ^ D :=
        (wg.toPolyWitness.len_le u).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_max_right _ _)))
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, List.length_singleton]
        change 2 * a.length + (2 * b.length + 1 + 1) + 1 ≤ (2 * wf.coeff + 2 * wg.coeff + 10) * (u.length + 1) ^ D
        simp only [Nat.add_mul, Nat.mul_assoc]; omega
      · cases a with
        | nil =>
          exact ⟨[], b, ge, by simp [binGeStep], hla, hlb⟩
        | cons ba as =>
          cases b with
          | nil =>
            exact ⟨ba :: as, [], ge, by simp [binGeStep], hla, hlb⟩
          | cons bb bs =>
            refine ⟨as, bs, if ba == bb then ge else ba, ?_, by simp at hla; omega, by simp at hlb; omega⟩
            simp only [binGeStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, List.tail_cons]
            cases ba <;> cases bb <;> rfl)
  have hfin : CorePolyTimeFn (fun acc => [binGeFinish acc]) :=
    (core_ite (core_isNil_of core_fst)
      (core_ite (core_isNil_of (core_fst_of core_snd))
        (core_ite (core_headBit_of (core_snd_of core_snd)) (core_const [true]) (core_const [false]))
        (core_const [false]))
      (core_const [true])).of_eq fun acc => by
      dsimp only [binGeFinish]
      cases fstWord acc with
      | nil =>
        cases fstWord (sndWord acc) with
        | nil =>
          cases sndWord (sndWord acc) with
          | nil => rfl
          | cons c _ => cases c <;> rfl
        | cons _ _ => rfl
      | cons _ _ => rfl
  refine (core_comp hfin hloop).of_eq fun x => ?_
  have hres := binGe_foldl (natToBin (f x)) (natToBin (f x)) (natToBin (g x)) true
    (Nat.min_le_left _ _) (isCanonicalBin_natToBin (f x)) (isCanonicalBin_natToBin (g x))
  rw [hres, binToNat_natToBin, binToNat_natToBin]
  congr 1
  simp only [and_true]
  by_cases hle : g x ≤ f x
  · rw [decide_eq_true (lt_or_eq_of_le hle), decide_eq_true hle]
  · rw [decide_eq_false (by omega), decide_eq_false hle]

/-- Auxiliary polynomial-time splitter: given `u = x ++ w` with `|w| = cw * (|x| + 1) ^ kw`,
recovers `pairWord x w` by scanning the unique `n ≤ |u|` solving `n + cw * (n + 1) ^ kw = |u|`. -/
def splitConcatWitness (cw kw : ℕ) (u : Word) : Word :=
  let rec go (k : ℕ) (found : ℕ) : ℕ :=
    match k with
    | 0 => found
    | k' + 1 =>
      let n := u.length - k'
      go k' (if n + cw * (n + 1) ^ kw == u.length then n else found)
  let n := go (u.length + 1) 0
  pairWord (u.take n) (u.drop n)

/-- Exact specification of `splitConcatWitness`: splits `x ++ w` into `pairWord x w`. -/
theorem splitConcatWitness_spec (cw kw : ℕ) (x w : Word)
    (hw : w.length = cw * (x.length + 1) ^ kw) :
    splitConcatWitness cw kw (x ++ w) = pairWord x w := by
  set u := x ++ w
  have hu_len : u.length = x.length + cw * (x.length + 1) ^ kw := by
    simp [u, hw]
  have huniq : ∀ n : ℕ, n + cw * (n + 1) ^ kw = u.length ↔ n = x.length := by
    intro n
    constructor
    · intro h
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
      · have hp : cw * (n + 1) ^ kw ≤ cw * (x.length + 1) ^ kw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
        omega
      · have hp : cw * (x.length + 1) ^ kw ≤ cw * (n + 1) ^ kw :=
          Nat.mul_le_mul_left cw (Nat.pow_le_pow_left (by omega) kw)
        omega
    · intro h; subst h; exact hu_len.symm
  have hgo : ∀ (k found : ℕ), k ≤ u.length + 1 →
      (u.length + 1 - k ≤ x.length ∨ found = x.length) →
      splitConcatWitness.go cw kw u k found = x.length := by
    intro k
    induction k with
    | zero =>
      intro found hk hor
      simp only [splitConcatWitness.go]
      rcases hor with hle | heq
      · exfalso
        have : x.length ≤ u.length := by omega
        omega
      · exact heq
    | succ k' ih =>
      intro found hk hor
      simp only [splitConcatWitness.go]
      set n := u.length - k'
      by_cases hn : n = x.length
      · have hcond : (n + cw * (n + 1) ^ kw == u.length) = true := by
          simp [(huniq n).mpr hn]
        simp only [hcond, ↓reduceIte]
        exact ih n (by omega) (Or.inr hn)
      · have hcond : (n + cw * (n + 1) ^ kw == u.length) = false := by
          simp only [beq_eq_false_iff_ne]
          intro heq
          exact hn ((huniq n).mp heq)
        simp only [hcond, Bool.false_eq_true, ↓reduceIte]
        refine ih found (by omega) ?_
        rcases hor with hle | heq
        · left; omega
        · exact Or.inr heq
  unfold splitConcatWitness
  have hres : splitConcatWitness.go cw kw u (u.length + 1) 0 = x.length :=
    hgo (u.length + 1) 0 le_rfl (Or.inl (by omega))
  rw [hres]
  simp [u]

/-- `splitConcatWitness cw kw` is computable in `CorePolyTimeFn`. -/
theorem core_splitConcatWitness (cw kw : ℕ) :
    CorePolyTimeFn (splitConcatWitness cw kw) := by
  let step : Bool → Word → Word → Word := fun _ acc u =>
    let rem := fstWord acc
    let cf := sndWord acc
    let cur := fstWord cf
    let found := sndWord cf
    if rem.isEmpty then acc
    else
      let expLen := (cur ++ List.replicate (cw * (cur.length + 1) ^ kw) true).length
      let found' := if expLen == u.length then cur else found
      pairWord rem.tail (pairWord (true :: cur) found')
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcf := core_snd_of hacc
  have hcur := core_fst_of hcf
  have hfound := core_snd_of hcf
  have hu := core_snd_of core_snd
  have hexp : CorePolyTimeFn (fun p =>
      fstWord (sndWord (fstWord (sndWord p))) ++
        List.replicate (cw * ((fstWord (sndWord (fstWord (sndWord p)))).length + 1) ^ kw) true) :=
    core_append hcur (core_comp (core_polyBudget cw kw) hcur)
  have hu_ones : CorePolyTimeFn (fun p => List.replicate (sndWord (sndWord p)).length true) :=
    core_replicate_by_len true hu
  have hcond : CorePolyTimeFn (fun p =>
      [(fstWord (sndWord (fstWord (sndWord p))) ++
        List.replicate (cw * ((fstWord (sndWord (fstWord (sndWord p)))).length + 1) ^ kw) true).length ==
        (sndWord (sndWord p)).length]) :=
    (core_eq (core_replicate_by_len true hexp) hu_ones).of_eq fun p => by
      congr 1
      by_cases h : (fstWord (sndWord (fstWord (sndWord p))) ++
          List.replicate (cw * ((fstWord (sndWord (fstWord (sndWord p)))).length + 1) ^ kw) true).length =
          (sndWord (sndWord p)).length
      · simp [h]
      · have hne : List.replicate (fstWord (sndWord (fstWord (sndWord p))) ++
            List.replicate (cw * ((fstWord (sndWord (fstWord (sndWord p)))).length + 1) ^ kw) true).length true ≠
            List.replicate (sndWord (sndWord p)).length true := by
          intro heq
          have := congrArg List.length heq
          simp only [List.length_replicate] at this
          exact h this
        rw [beq_false_of_ne hne, beq_false_of_ne h]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair (core_consBit_of hcur true) (core_iteBool hcond hcur hfound)))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => simp
      | cons b bs =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        by_cases h : (fstWord (sndWord (fstWord (sndWord p))) ++
            List.replicate (cw * ((fstWord (sndWord (fstWord (sndWord p)))).length + 1) ^ kw) true).length =
            (sndWord (sndWord p)).length <;> simp [h]
  have hloop := core_loopBits_bounded (core_consBit true)
    (core_pair (core_consBit true) (core_pair (core_const []) (core_const []))) hstep
    (fun u acc => ∃ rem cur found, acc = pairWord rem (pairWord cur found) ∧
      rem.length + cur.length = u.length + 1 ∧ found.length ≤ u.length)
    10 1
    (fun u => ⟨true :: u, [], [], rfl, by simp, Nat.zero_le _⟩)
    (fun u _ acc ⟨rem, cur, found, hacc, hrc, hfl⟩ => by
      subst hacc
      refine ⟨?_, ?_⟩
      · rw [pairWord_length, pairWord_length, Nat.pow_one]
        omega
      · cases rem with
        | nil =>
          exact ⟨[], cur, found, by simp [step], hrc, hfl⟩
        | cons _ rs =>
          by_cases heq : cur.length + cw * (cur.length + 1) ^ kw = u.length
          · have hcur_le : cur.length ≤ u.length := by omega
            refine ⟨rs, true :: cur, cur, ?_, by simp at hrc ⊢; omega, hcur_le⟩
            simp [step, heq]
          · refine ⟨rs, true :: cur, found, ?_, by simp at hrc ⊢; omega, hfl⟩
            simp [step, heq])
  have hfold : ∀ (xs rem cur found u : Word),
      xs.length = rem.length →
      rem.length + cur.length = u.length + 1 →
      (sndWord (sndWord (xs.foldl (fun a b => step b a u)
        (pairWord rem (pairWord cur found))))).length =
        splitConcatWitness.go cw kw u rem.length found.length := by
    intro xs
    induction xs with
    | nil =>
      intro rem cur found u hlen _
      have hr : rem = [] := List.eq_nil_of_length_eq_zero hlen.symm
      subst hr
      simp [splitConcatWitness.go]
    | cons b xs ih =>
      intro rem cur found u hlen hrc
      cases rem with
      | nil => simp at hlen
      | cons r rs =>
        simp only [List.length_cons] at hlen hrc
        have hcur_eq : cur.length = u.length - rs.length := by omega
        let found' := if (cur ++ List.replicate (cw * (cur.length + 1) ^ kw) true).length == u.length
          then cur else found
        have hstep_eq : step b (pairWord (r :: rs) (pairWord cur found)) u =
            pairWord rs (pairWord (true :: cur) found') := by
          simp [step, found']
        rw [List.foldl_cons, hstep_eq, ih rs (true :: cur) found' u (Nat.succ.inj hlen) (by simp; omega)]
        simp only [splitConcatWitness.go, List.length_cons]
        congr 1
        dsimp only [found']
        simp only [List.length_append, List.length_replicate, hcur_eq]
        by_cases h : u.length - rs.length + cw * (u.length - rs.length + 1) ^ kw = u.length
        · simp [h, hcur_eq]
        · simp [h]
  have hfound_core : CorePolyTimeFn (fun u =>
      sndWord (sndWord ((true :: u).foldl (fun a b => step b a u)
        (pairWord (true :: u) (pairWord [] []))))) :=
    core_snd_of (core_snd_of hloop)
  refine (core_pair (core_take_by_len core_id hfound_core)
    (core_drop_by_len core_id hfound_core)).of_eq fun u => ?_
  have hlen_res := hfold (true :: u) (true :: u) [] [] u rfl (by simp)
  simp only [List.length_cons, List.length_nil] at hlen_res
  unfold splitConcatWitness
  rw [hlen_res]

/-- Forward direction: every `UniversalMachineNKt.InBM_NP` language has a `CorePolyTimeFn`
witness verifier over a fixed polynomial witness length. -/
theorem core_verifier_of_inBM_NP {L : Word → Bool} (h : UniversalMachineNKt.InBM_NP L) :
    ∃ (cw kw : ℕ) (ver : Word → Word → Bool),
      CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
      ∀ x : Word, L x = true ↔
        ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ ver x w = true := by
  obtain ⟨V, cw, kw, ct, kt, hV⟩ := (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mp h
  refine ⟨cw, kw, fun x w => BinaryMachine.evaluate V (x ++ w) (ct * (x.length + 1) ^ kt) == some true,
    ?_, fun x => ?_⟩
  · cases ct with
    | zero =>
      have h0 : ∀ u : Word,
          (BinaryMachine.evaluate V u 0 == some true) =
            (match u with
             | [] => BinaryMachine.haltOutput V (BinaryMachine.initial []) == some true
             | false :: _ => BinaryMachine.haltOutput V (BinaryMachine.initial [false]) == some true
             | true :: _ => BinaryMachine.haltOutput V (BinaryMachine.initial [true]) == some true) := by
        intro u
        cases u with
        | nil => rfl
        | cons b bs =>
          cases b <;> rfl
      have harg := core_append core_fst core_snd
      refine (core_ite (core_isNil_of harg)
        (core_const [BinaryMachine.haltOutput V (BinaryMachine.initial []) == some true])
        (core_ite (core_headBit_of harg)
          (core_const [BinaryMachine.haltOutput V (BinaryMachine.initial [true]) == some true])
          (core_const [BinaryMachine.haltOutput V (BinaryMachine.initial [false]) == some true]))).of_eq
        fun p => ?_
      simp only [Nat.zero_mul, h0]
      cases fstWord p ++ sndWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
    | succ ct' =>
      have hfcw : CorePolyTimeFn (fun p =>
          (List.replicate ((ct' + 1) * ((fstWord p).length + 1) ^ kt) true).tail) :=
        core_tailW_of (core_comp (core_polyBudget (ct' + 1) kt) core_fst)
      have hev := core_evalBMCodeBounded (core_const (encBMProg V))
        (core_append core_fst core_snd) hfcw 0
      refine (core_ite (core_headBit_of hev) (core_const [true]) (core_const [false])).of_eq fun p => ?_
      have hpos : 0 < (ct' + 1) * ((fstWord p).length + 1) ^ kt :=
        Nat.mul_pos (Nat.succ_pos ct') (Nat.pow_pos (Nat.succ_pos _))
      have hlen_fcw : ((List.replicate ((ct' + 1) * ((fstWord p).length + 1) ^ kt) true).tail).length + 1 =
          (ct' + 1) * ((fstWord p).length + 1) ^ kt := by
        simp only [List.length_tail, List.length_replicate]; omega
      rw [evalBMCodeBounded_eq, Nat.pow_zero, Nat.mul_one, hlen_fcw]
      have hhead_eq : ∀ (final : BinaryMachine.Config),
          (if ((match (if isHaltConfig V final then some (tapeWord final.2) else none).getD [] with
              | [] => []
              | b :: _ => [b]).head? == some true) then [true] else [false]) =
          [BinaryMachine.haltOutput V final == some true] := by
        intro final
        unfold isHaltConfig BinaryMachine.haltOutput
        cases BinaryMachine.lookup V final.1 final.2.2.1 with
        | none => rfl
        | some ins =>
          by_cases ho : ins.2 = 0
          · simp only [Option.bind_some, ho, beq_self_eq_true, ↓reduceIte, Option.getD_some,
              tapeWord]
            cases final.2.2.1 with
            | none => rfl
            | some b => cases b <;> rfl
          · have hbf : (ins.2 == 0) = false := beq_false_of_ne ho
            simp [hbf, ho]
      exact hhead_eq (BinaryMachine.boundedRun V ((ct' + 1) * ((fstWord p).length + 1) ^ kt)
        (BinaryMachine.initial (fstWord p ++ sndWord p))).1
  · rw [hV x]
    exact exists_congr fun w => and_congr_right fun _ => by simp

/-- Backward direction: any language decided by a `CorePolyTimeFn` witness verifier over witness
length `cw * (x.length + 1) ^ kw` belongs to `UniversalMachineNKt.InBM_NP`. -/
theorem inBM_NP_of_core_verifier {L : Word → Bool} (cw kw : ℕ) (ver : Word → Word → Bool)
    (hver : CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]))
    (hspec : ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ ver x w = true) :
    UniversalMachineNKt.InBM_NP L := by
  let dec : Word → Bool := fun u =>
    let p := splitConcatWitness cw kw u
    ver (fstWord p) (sndWord p)
  have hdec_core : CorePolyTimeFn (fun u => [dec u]) :=
    core_comp hver (core_splitConcatWitness cw kw)
  have hdec_inP : SATCertificate.InP dec :=
    (inBM_P_iff_satInP dec).mp ((inBM_P_iff_corePolyTimeFn_singleton dec).mpr hdec_core)
  obtain ⟨V, ct, kt, hV⟩ := hdec_inP
  refine (UniversalMachineNKt.inBM_NP_iff_satCertificate_inNP L).mpr ?_
  -- Bound `|x ++ w| + 1 ≤ (cw + 1) * (|x| + 1) ^ (kw + 1)` to lift `V`'s clock cleanly to `x`.
  let ct' := ct * (cw + 1) ^ kt + 1
  let kt' := kt * (kw + 1)
  refine ⟨V, cw, kw, ct', kt', fun x => ?_⟩
  rw [hspec x]
  refine exists_congr fun w => and_congr_right fun hw => ?_
  have hclock : ct * ((x ++ w).length + 1) ^ kt ≤ ct' * (x.length + 1) ^ kt' := by
    have hx1 : 1 ≤ x.length + 1 := Nat.succ_pos _
    have hpow : x.length + 1 ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.le_self_pow (Nat.succ_ne_zero kw) _
    have hpow2 : (x.length + 1) ^ kw ≤ (x.length + 1) ^ (kw + 1) :=
      Nat.pow_le_pow_right hx1 (Nat.le_succ kw)
    have hlen : (x ++ w).length + 1 ≤ (cw + 1) * (x.length + 1) ^ (kw + 1) := by
      rw [List.length_append, hw, Nat.add_mul, Nat.one_mul]
      have : cw * (x.length + 1) ^ kw ≤ cw * (x.length + 1) ^ (kw + 1) :=
        Nat.mul_le_mul_left cw hpow2
      omega
    have hp := Nat.pow_le_pow_left hlen kt
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (kw + 1) kt] at hp
    have hmul : ct * ((x ++ w).length + 1) ^ kt ≤ ct * (cw + 1) ^ kt * (x.length + 1) ^ kt' := by
      simpa [kt', Nat.mul_assoc] using Nat.mul_le_mul_left ct hp
    exact hmul.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
  have hev_eq : BinaryMachine.evaluate V (x ++ w) (ct' * (x.length + 1) ^ kt') =
      some (dec (x ++ w)) := by
    have hbase := hV (x ++ w)
    have hmono : ∀ (t₁ t₂ : ℕ) (b : Bool), t₁ ≤ t₂ →
        BinaryMachine.evaluate V (x ++ w) t₁ = some b →
        BinaryMachine.evaluate V (x ++ w) t₂ = some b := by
      intro t₁ t₂ b hle hb
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
      induction d with
      | zero => simpa using hb
      | succ d ih =>
        have hprev : BinaryMachine.evaluate V (x ++ w) (t₁ + d) = some b :=
          ih (Nat.le_add_right t₁ d)
        have hstep_none : BinaryMachine.step V
            (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial (x ++ w))).1 = none :=
          BinaryMachine.haltOutput_halts V _ hprev
        have hrun : (BinaryMachine.boundedRun V (t₁ + d + 1) (BinaryMachine.initial (x ++ w))).1 =
            (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial (x ++ w))).1 := by
          change (BinaryMachine.tick V
            (BinaryMachine.boundedRun V (t₁ + d) (BinaryMachine.initial (x ++ w)))).1 = _
          simp [BinaryMachine.tick, hstep_none]
        show BinaryMachine.haltOutput V _ = some b
        rw [← Nat.add_assoc, hrun]
        exact hprev
    exact hmono _ _ _ hclock hbase
  rw [hev_eq, Option.some.injEq]
  simp only [dec, splitConcatWitness_spec cw kw x w hw, fstWord_pairWord, sndWord_pairWord]

/-- Bidirectional equivalence between `UniversalMachineNKt.InBM_NP` and `CorePolyTimeFn`
polynomial-length witness verifiers. -/
theorem inBM_NP_iff_core_verifier (L : Word → Bool) :
    UniversalMachineNKt.InBM_NP L ↔
      ∃ (cw kw : ℕ) (ver : Word → Word → Bool),
        CorePolyTimeFn (fun p => [ver (fstWord p) (sndWord p)]) ∧
        ∀ x : Word, L x = true ↔
          ∃ w : Word, w.length = cw * (x.length + 1) ^ kw ∧ ver x w = true :=
  ⟨core_verifier_of_inBM_NP, fun ⟨cw, kw, ver, hv, hs⟩ => inBM_NP_of_core_verifier cw kw ver hv hs⟩

/-! ## Section 3: Concrete Metric Nondeterministic Evaluators (`OptPMachine`) and `OptP[z(n)]` -/

/-- Executable `Finset` of all binary words of exact length `m`. -/
def wordsOfLen : ℕ → Finset Word
  | 0 => {[]}
  | m + 1 => (wordsOfLen m).image (false :: ·) ∪ (wordsOfLen m).image (true :: ·)

/-- Membership in `wordsOfLen m` is equivalent to `w.length = m`. -/
@[simp] theorem mem_wordsOfLen {m : ℕ} {w : Word} : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
    simp [wordsOfLen, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image, ih]
    constructor
    · rintro (⟨bs, hlen, rfl⟩ | ⟨bs, hlen, rfl⟩) <;> simp [hlen]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs.length = m := Nat.succ.inj hlen
        cases b
        · exact Or.inl ⟨bs, hbs, rfl⟩
        · exact Or.inr ⟨bs, hbs, rfl⟩

/-- `wordsOfLen m` has exact cardinality `2 ^ m`. -/
theorem card_wordsOfLen (m : ℕ) : (wordsOfLen m).card = 2 ^ m := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    rw [wordsOfLen, Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2), ih, pow_succ']
    · omega
    · rw [Finset.disjoint_left]
      intro w h1 h2
      rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨_, _, heq⟩
      cases heq

/-- Concrete metric nondeterministic polynomial-time evaluator (`OptPMachine`):
on input `x`, optimizes a `CorePolyTimeFn` objective `val(x, w) < 2 ^ zBound |x|` over the
nonempty finite witness space `{ w ∈ {0,1}^{witLen x} | valid x w = true }`. -/
structure OptPMachine where
  -- Polynomial witness-length coefficient.
  wCoeff : ℕ
  -- Polynomial witness-length degree.
  wDeg : ℕ
  -- Output bit-length bound `z(|x|)` (`val(x, w) < 2 ^ z(|x|)`).
  zBound : ℕ → ℕ
  -- Polynomial-time witness validity predicate.
  valid : Word → Word → Bool
  -- Polynomial-time objective value function.
  val : Word → Word → ℕ
  -- Witness validity is computable in `CorePolyTimeFn`.
  valid_poly : CorePolyTimeFn (fun p => [valid (fstWord p) (sndWord p)])
  -- Objective value (in canonical binary) is computable in `CorePolyTimeFn`.
  val_poly : CorePolyTimeFn (fun p => natToBin (val (fstWord p) (sndWord p)))
  -- Every input admits at least one valid witness (total optimization).
  nonempty : ∀ x : Word, ∃ w : Word, w.length = wCoeff * (x.length + 1) ^ wDeg ∧ valid x w = true
  -- Every valid witness achieves an objective strictly below `2 ^ zBound |x|`.
  val_lt : ∀ (x w : Word), w.length = wCoeff * (x.length + 1) ^ wDeg → valid x w = true →
    val x w < 2 ^ zBound x.length

/-- Witness bit-length `wCoeff * (|x| + 1) ^ wDeg` of an `OptPMachine`. -/
def OptPMachine.witLen (M : OptPMachine) (x : Word) : ℕ :=
  M.wCoeff * (x.length + 1) ^ M.wDeg

/-- Finite set of valid witnesses of `M` on input `x`. -/
def OptPMachine.validWitnesses (M : OptPMachine) (x : Word) : Finset Word :=
  (wordsOfLen (M.witLen x)).filter (fun w => M.valid x w = true)

/-- Membership characterization for `M.validWitnesses x`. -/
@[simp] theorem OptPMachine.mem_validWitnesses (M : OptPMachine) (x w : Word) :
    w ∈ M.validWitnesses x ↔ w.length = M.witLen x ∧ M.valid x w = true := by
  simp [OptPMachine.validWitnesses]

/-- Every `OptPMachine` has a nonempty valid witness set on every input `x`. -/
theorem OptPMachine.validWitnesses_nonempty (M : OptPMachine) (x : Word) :
    (M.validWitnesses x).Nonempty := by
  obtain ⟨w, hlen, hval⟩ := M.nonempty x
  exact ⟨w, (M.mem_validWitnesses x w).mpr ⟨hlen, hval⟩⟩

/-- Maximum objective value `optMax(x) := max_{w ∈ W(x)} val(x, w)` of `M` on input `x`. -/
def OptPMachine.optMax (M : OptPMachine) (x : Word) : ℕ :=
  (M.validWitnesses x).sup (M.val x)

/-- Minimum objective value `optMin(x) := min_{w ∈ W(x)} val(x, w)` of `M` on input `x`. -/
def OptPMachine.optMin (M : OptPMachine) (x : Word) : ℕ :=
  (M.validWitnesses x).inf' (M.validWitnesses_nonempty x) (M.val x)

/-- Every valid witness value is bounded above by `M.optMax x`. -/
theorem OptPMachine.le_optMax (M : OptPMachine) {x w : Word}
    (hlen : w.length = M.witLen x) (hval : M.valid x w = true) :
    M.val x w ≤ M.optMax x :=
  Finset.le_sup (f := M.val x) ((M.mem_validWitnesses x w).mpr ⟨hlen, hval⟩)

/-- `M.optMax x` is attained by some valid witness `w ∈ W(x)`. -/
theorem OptPMachine.optMax_attained (M : OptPMachine) (x : Word) :
    ∃ w : Word, w.length = M.witLen x ∧ M.valid x w = true ∧ M.val x w = M.optMax x := by
  obtain ⟨w, hw, hmax⟩ := Finset.exists_mem_eq_sup (M.validWitnesses x)
    (M.validWitnesses_nonempty x) (M.val x)
  obtain ⟨hlen, hval⟩ := (M.mem_validWitnesses x w).mp hw
  exact ⟨w, hlen, hval, hmax.symm⟩

/-- `M.optMax x` is strictly bounded by `2 ^ M.zBound x.length`. -/
theorem OptPMachine.optMax_lt (M : OptPMachine) (x : Word) :
    M.optMax x < 2 ^ M.zBound x.length := by
  obtain ⟨w, hlen, hval, heq⟩ := M.optMax_attained x
  rw [← heq]
  exact M.val_lt x w hlen hval

/-- Exact threshold characterization of `M.optMax x`: `k ≤ M.optMax x` iff some valid witness
achieves value at least `k`. -/
theorem OptPMachine.le_optMax_iff (M : OptPMachine) (x : Word) (k : ℕ) :
    k ≤ M.optMax x ↔
      ∃ w : Word, w.length = M.witLen x ∧ M.valid x w = true ∧ k ≤ M.val x w := by
  constructor
  · intro hk
    obtain ⟨w, hlen, hval, heq⟩ := M.optMax_attained x
    exact ⟨w, hlen, hval, heq ▸ hk⟩
  · rintro ⟨w, hlen, hval, hk⟩
    exact hk.trans (M.le_optMax hlen hval)

/-- Every valid witness value is bounded below by `M.optMin x`. -/
theorem OptPMachine.optMin_le (M : OptPMachine) {x w : Word}
    (hlen : w.length = M.witLen x) (hval : M.valid x w = true) :
    M.optMin x ≤ M.val x w :=
  Finset.inf'_le (f := M.val x) ((M.mem_validWitnesses x w).mpr ⟨hlen, hval⟩)

/-- `M.optMin x` is attained by some valid witness `w ∈ W(x)`. -/
theorem OptPMachine.optMin_attained (M : OptPMachine) (x : Word) :
    ∃ w : Word, w.length = M.witLen x ∧ M.valid x w = true ∧ M.val x w = M.optMin x := by
  obtain ⟨w, hw, hmin⟩ := Finset.exists_mem_eq_inf' (M.validWitnesses_nonempty x) (M.val x)
  obtain ⟨hlen, hval⟩ := (M.mem_validWitnesses x w).mp hw
  exact ⟨w, hlen, hval, hmin.symm⟩

/-- `M.optMin x` is strictly bounded by `2 ^ M.zBound x.length`. -/
theorem OptPMachine.optMin_lt (M : OptPMachine) (x : Word) :
    M.optMin x < 2 ^ M.zBound x.length := by
  obtain ⟨w, hlen, hval, heq⟩ := M.optMin_attained x
  rw [← heq]
  exact M.val_lt x w hlen hval

/-- Exact minimization-maximization complement duality:
`M.optMin x = (2 ^ z(|x|) - 1) - max_{w ∈ W(x)} ((2 ^ z(|x|) - 1) - val(x, w))`. -/
theorem OptPMachine.optMin_eq_complement_sup (M : OptPMachine) (x : Word) :
    M.optMin x =
      (2 ^ M.zBound x.length - 1) -
        (M.validWitnesses x).sup (fun w => (2 ^ M.zBound x.length - 1) - M.val x w) := by
  set B := 2 ^ M.zBound x.length - 1
  have hpow : 1 ≤ 2 ^ M.zBound x.length := Nat.one_le_pow _ _ (by decide)
  set S := (M.validWitnesses x).sup (fun w => B - M.val x w)
  obtain ⟨w_min, hlen_min, hval_min, hmin_eq⟩ := M.optMin_attained x
  obtain ⟨w_max, hw_max, hmax_eq⟩ := Finset.exists_mem_eq_sup (M.validWitnesses x)
    (M.validWitnesses_nonempty x) (fun w => B - M.val x w)
  obtain ⟨hlen_max, hval_max⟩ := (M.mem_validWitnesses x w_max).mp hw_max
  have hlt_min : M.val x w_min ≤ B := by
    have := M.val_lt x w_min hlen_min hval_min; omega
  have hlt_max : M.val x w_max ≤ B := by
    have := M.val_lt x w_max hlen_max hval_max; omega
  have h1 : B - M.val x w_min ≤ S :=
    Finset.le_sup (f := fun w => B - M.val x w) ((M.mem_validWitnesses x w_min).mpr ⟨hlen_min, hval_min⟩)
  have h2 : M.optMin x ≤ M.val x w_max := M.optMin_le hlen_max hval_max
  have hS_eq : S = B - M.val x w_max := hmax_eq
  rw [← hmin_eq] at h2 ⊢
  omega

/-- Output-length-bounded optimization class `OptP[z(n)]`: functions realized as `M.optMax` for a
concrete `OptPMachine` with `M.zBound n ≤ z n`. -/
def OptPBound (z : ℕ → ℕ) (f : Word → ℕ) : Prop :=
  ∃ M : OptPMachine, (∀ n, M.zBound n ≤ z n) ∧ ∀ x : Word, f x = M.optMax x

/-- Constant-bit optimization class `OptP[k]`. -/
def OptPConst (k : ℕ) (f : Word → ℕ) : Prop :=
  OptPBound (fun _ => k) f

/-- Logarithmically output-bounded optimization class `OptP[O(log n)]`. -/
def OptPLog (f : Word → ℕ) : Prop :=
  ∃ c d : ℕ, OptPBound (fun n => c * Nat.log 2 (n + 2) + d) f

/-- Full Krentel optimization class `OptP = OptP[poly(n)]`. -/
def OptP (f : Word → ℕ) : Prop :=
  ∃ c d : ℕ, OptPBound (fun n => c * (n + 1) ^ d) f

/-- Monotonicity of `OptPBound` in the output-bit bound `z`. -/
theorem optPBound_mono {z₁ z₂ : ℕ → ℕ} {f : Word → ℕ}
    (hle : ∀ n, z₁ n ≤ z₂ n) (hf : OptPBound z₁ f) : OptPBound z₂ f := by
  obtain ⟨M, hM, heq⟩ := hf
  exact ⟨M, fun n => (hM n).trans (hle n), heq⟩

/-- Every function in `OptP[0]` is identically zero. -/
theorem optPBound_zero_eq_zero {f : Word → ℕ} (hf : OptPBound (fun _ => 0) f) (x : Word) :
    f x = 0 := by
  obtain ⟨M, hM, heq⟩ := hf
  have hlt := M.optMax_lt x
  have h0 : M.zBound x.length = 0 := Nat.eq_zero_of_le_zero (hM x.length)
  rw [h0, pow_zero] at hlt
  rw [heq x]
  omega

/-- The constant-zero function belongs to `OptP[0]`. -/
theorem const_zero_in_optPZero : OptPBound (fun _ => 0) (fun _ => 0) := by
  refine ⟨{
    wCoeff := 0
    wDeg := 0
    zBound := fun _ => 0
    valid := fun _ _ => true
    val := fun _ _ => 0
    valid_poly := core_const [true]
    val_poly := (core_const []).of_eq fun _ => natToBin_zero.symm
    nonempty := fun _ => ⟨[], rfl, rfl⟩
    val_lt := fun _ _ _ _ => by simp
  }, fun _ => le_rfl, fun x => ?_⟩
  simp [OptPMachine.optMax, OptPMachine.validWitnesses, OptPMachine.witLen, wordsOfLen]

/-- `OptP[0] ⊆ OptP[O(log n)]`. -/
theorem optPZero_subset_optPLog {f : Word → ℕ} (hf : OptPBound (fun _ => 0) f) : OptPLog f :=
  ⟨0, 0, optPBound_mono (fun _ => Nat.zero_le _) hf⟩

/-- `OptP[O(log n)] ⊆ OptP`. -/
theorem optPLog_subset_optP {f : Word → ℕ} (hf : OptPLog f) : OptP f := by
  obtain ⟨c, d, hbound⟩ := hf
  refine ⟨c + d + 1, 1, optPBound_mono (fun n => ?_) hbound⟩
  have hlog : Nat.log 2 (n + 2) ≤ n + 1 := by
    by_cases h0 : n = 0
    · subst h0; decide
    · have hpow : n + 2 < 2 ^ (n + 2) := Nat.lt_two_pow_self
      have := Nat.log_lt_of_lt_pow (by omega : n + 2 ≠ 0) hpow
      omega
  rw [pow_one]
  calc c * Nat.log 2 (n + 2) + d ≤ c * (n + 1) + d := Nat.add_le_add_right (Nat.mul_le_mul_left c hlog) d
    _ ≤ (c + d + 1) * (n + 1) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
        have : d ≤ d * (n + 1) := Nat.le_mul_of_pos_right d (Nat.succ_pos n)
        omega

/-- Every polynomial-time computable `ℕ`-function belongs to `OptP` (`InFP ⊆ OptP`), via a
trivial `0`-bit witness space. -/
theorem inFP_subset_optP {f : Word → ℕ} (hf : InFP f) : OptP f := by
  obtain ⟨c, d, hbd⟩ := hf.poly_bit_bound
  refine ⟨c, d, {
    wCoeff := 0
    wDeg := 0
    zBound := fun n => c * (n + 1) ^ d
    valid := fun _ _ => true
    val := fun x _ => f x
    valid_poly := core_const [true]
    val_poly := core_comp hf core_fst
    nonempty := fun _ => ⟨[], rfl, rfl⟩
    val_lt := fun x _ _ _ => hbd x
  }, fun _ => le_rfl, fun x => ?_⟩
  simp [OptPMachine.optMax, OptPMachine.validWitnesses, OptPMachine.witLen, wordsOfLen]

/-! ## Section 4: Krentel's Metric Reductions (`≤ₘ`) and Metric Closure -/

/-- **Krentel's Polynomial-Time Metric Reduction (`f ≤ₘ g`):**
there exist polynomial-time functions `T₁ : Word → Word` and `T₂ : Word → ℕ → ℕ` such that
`f(x) = T₂(x, g(T₁(x)))` for all `x : Word`. -/
def MetricRed (f g : Word → ℕ) : Prop :=
  ∃ (T₁ : Word → Word) (T₂ : Word → ℕ → ℕ),
    CorePolyTimeFn T₁ ∧
    CorePolyTimeFn (fun p => natToBin (T₂ (fstWord p) (binToNat (sndWord p)))) ∧
    ∀ x : Word, f x = T₂ x (g (T₁ x))

/-- Metric reduction is reflexive (`f ≤ₘ f`). -/
theorem metricRed_refl (f : Word → ℕ) : MetricRed f f := by
  refine ⟨fun x => x, fun _ y => y, core_id, ?_, fun _ => rfl⟩
  -- For canonical inputs `natToBin (f x)`, `natToBin (binToNat y)` is computed by stripping
  -- trailing `false` bits (`(stripLeadingFalse y.reverse).reverse`), which is `CorePolyTimeFn`!
  have hcan : CorePolyTimeFn (fun w : Word => natToBin (binToNat w)) := by
    have h1 : CorePolyTimeFn (fun w : Word => (stripLeadingFalse w.reverse).reverse) :=
      core_comp core_reverse_word (core_comp core_stripLeadingFalse core_reverse_word)
    refine h1.of_eq fun w => ?_
    rw [← natToBin_bitsToNatMSB w.reverse, ← binToNat_reverse w.reverse, List.reverse_reverse]
  exact core_comp hcan core_snd

/-- Metric reduction is transitive (`f ≤ₘ g → g ≤ₘ h → f ≤ₘ h`). -/
theorem metricRed_trans {f g h : Word → ℕ}
    (hfg : MetricRed f g) (hgh : MetricRed g h) : MetricRed f h := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hspec₁⟩ := hfg
  obtain ⟨S₁, S₂, hS₁, hS₂, hspec₂⟩ := hgh
  refine ⟨fun x => S₁ (T₁ x), fun x z => T₂ x (S₂ (T₁ x) z),
    core_comp hS₁ hT₁, ?_, fun x => ?_⟩
  · have hS₂_comp : CorePolyTimeFn (fun p =>
        natToBin (S₂ (T₁ (fstWord p)) (binToNat (sndWord p)))) :=
      (core_comp hS₂ (core_pair (core_comp hT₁ core_fst) core_snd)).of_eq fun p => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have harg : CorePolyTimeFn (fun p =>
        pairWord (fstWord p) (natToBin (S₂ (T₁ (fstWord p)) (binToNat (sndWord p))))) :=
      core_pair core_fst hS₂_comp
    exact (core_comp hT₂ harg).of_eq fun p => by
      simp only [fstWord_pairWord, sndWord_pairWord, binToNat_natToBin]
  · rw [hspec₁ x, hspec₂ (T₁ x)]

/-- `InFP` is closed downward under metric reductions. -/
theorem inFP_downward_closed_metricRed {f g : Word → ℕ}
    (hfg : MetricRed f g) (hg : InFP g) : InFP f := by
  obtain ⟨T₁, T₂, hT₁, hT₂, hspec⟩ := hfg
  have harg : CorePolyTimeFn (fun x => pairWord x (natToBin (g (T₁ x)))) :=
    core_pair core_id (core_comp hg hT₁)
  exact (core_comp hT₂ harg).of_eq fun x => by
    simp only [fstWord_pairWord, sndWord_pairWord, binToNat_natToBin, hspec x]

/-- Metric closure of `OptP[z(n)]` (`FP(OptP[z(n)])` in Krentel 1988): functions metric-reducible
to some `g ∈ OptP[z(n)]`. -/
def OptPClosure (z : ℕ → ℕ) (f : Word → ℕ) : Prop :=
  ∃ g : Word → ℕ, OptPBound z g ∧ MetricRed f g

/-- Metric closure of `OptP[O(log n)]`. -/
def OptPLogClosure (f : Word → ℕ) : Prop :=
  ∃ g : Word → ℕ, OptPLog g ∧ MetricRed f g

/-- Metric closure of `OptP`. -/
def OptPPolyClosure (f : Word → ℕ) : Prop :=
  ∃ g : Word → ℕ, OptP g ∧ MetricRed f g

/-- Exact characterization of `InFP` as the metric closure of `OptP[0]`:
`InFP f ↔ OptPClosure (fun _ => 0) f`. -/
theorem inFP_iff_optPClosure_zero (f : Word → ℕ) :
    InFP f ↔ OptPClosure (fun _ => 0) f := by
  constructor
  · intro hf
    refine ⟨fun _ => 0, const_zero_in_optPZero, fun x => x, fun x _ => f x, core_id,
      core_comp hf core_fst, fun _ => rfl⟩
  · rintro ⟨g, hg, hred⟩
    have hg0 : InFP g := inFP_of_eq (inFP_const 0) (fun x => (optPBound_zero_eq_zero hg x).symm)
    exact inFP_downward_closed_metricRed hred hg0

/-- Monotonicity of `OptPClosure` in the output-bit bound `z`. -/
theorem optPClosure_mono {z₁ z₂ : ℕ → ℕ} {f : Word → ℕ}
    (hle : ∀ n, z₁ n ≤ z₂ n) (hf : OptPClosure z₁ f) : OptPClosure z₂ f := by
  obtain ⟨g, hg, hred⟩ := hf
  exact ⟨g, optPBound_mono hle hg, hred⟩

/-- Full metric-closure inclusion chain:
`InFP = OptPClosure[0] ⊆ OptPClosure[O(log n)] ⊆ OptPClosure[poly(n)]`, plus `OptP ⊆ OptPPolyClosure`. -/
theorem optP_inclusion_hierarchy :
    (∀ f, InFP f ↔ OptPClosure (fun _ => 0) f) ∧
    (∀ f, OptPClosure (fun _ => 0) f → OptPLogClosure f) ∧
    (∀ f, OptPLogClosure f → OptPPolyClosure f) ∧
    (∀ f, OptP f → OptPPolyClosure f) ∧
    (∀ f, InFP f → OptP f) :=
  ⟨inFP_iff_optPClosure_zero,
   fun _ ⟨g, hg, hred⟩ => ⟨g, optPZero_subset_optPLog hg, hred⟩,
   fun _ ⟨g, hg, hred⟩ => ⟨g, optPLog_subset_optP hg, hred⟩,
   fun f hf => ⟨f, hf, metricRed_refl f⟩,
   fun _ hf => inFP_subset_optP hf⟩

/-- Every metric closure `OptPClosure z` is closed downward under metric reductions. -/
theorem optPClosure_downward_closed {z : ℕ → ℕ} {f g : Word → ℕ}
    (hfg : MetricRed f g) (hg : OptPClosure z g) : OptPClosure z f := by
  obtain ⟨h, hh, hgh⟩ := hg
  exact ⟨h, hh, metricRed_trans hfg hgh⟩

/-! ## Section 5: Binary Counters, Logarithmic Budgets, and Concrete CNF Codec & Evaluators -/

/-- Little-endian binary incrementer on canonical binary words (`natToBin n ↦ natToBin (n + 1)`). -/
def incBin : Word → Word
  | [] => [true]
  | false :: bs => true :: bs
  | true :: bs => false :: incBin bs

/-- `incBin (natToBin n) = natToBin (n + 1)`. -/
theorem incBin_natToBin (n : ℕ) : incBin (natToBin n) = natToBin (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h0 : n = 0
    · subst h0
      simp only [natToBin_zero, incBin, Nat.zero_add, natToBin_of_ne_zero (by decide : 1 ≠ 0)]
      simp
    · rw [natToBin_of_ne_zero h0]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm
      · have h01 : (0 == 1) = false := rfl
        simp only [hm, h01, incBin]
        have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
        rw [natToBin_of_ne_zero hne]
        have hm1 : (n + 1) % 2 = 1 := by omega
        have hd1 : (n + 1) / 2 = n / 2 := by omega
        simp [hm1, hd1]
      · simp only [hm, beq_self_eq_true, incBin]
        have hne : n + 1 ≠ 0 := Nat.succ_ne_zero n
        rw [natToBin_of_ne_zero hne, ih (n / 2) (by omega)]
        have hm1 : (n + 1) % 2 = 0 := by omega
        have hd1 : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [hm1, hd1]

/-- Length of `incBin w` is at most `w.length + 1`. -/
theorem incBin_length_le (w : Word) : (incBin w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [incBin]
  | cons b bs ih =>
    cases b with
    | false => simp [incBin]
    | true => simp [incBin]; omega

/-- `incBin` is computable in `CorePolyTimeFn`. -/
theorem core_incBin : CorePolyTimeFn incBin := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let co := sndWord acc
    let carry := fstWord co
    let out := sndWord co
    if rem.isEmpty then acc
    else
      let b := rem.headD false
      if carry.headD false then
        if b then pairWord rem.tail (pairWord [true] (false :: out))
        else pairWord rem.tail (pairWord [false] (true :: out))
      else pairWord rem.tail (pairWord [false] (b :: out))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hco := core_snd_of hacc
  have hcarry := core_fst_of hco
  have hout := core_snd_of hco
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_headBit_of hcarry)
        (core_ite (core_headBit_of hrem)
          (core_pair (core_tailW_of hrem) (core_pair (core_const [true]) (core_consBit_of hout false)))
          (core_pair (core_tailW_of hrem) (core_pair (core_const [false]) (core_consBit_of hout true))))
        (core_pair (core_tailW_of hrem) (core_pair (core_const [false])
          (core_ite (core_headBit_of hrem) (core_consBit_of hout true)
            (core_consBit_of hout false)))))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b bs =>
        cases fstWord (sndWord (fstWord (sndWord p))) with
        | nil => cases b <;> rfl
        | cons c _ => cases c <;> cases b <;> rfl
  have hloop := core_loopBits_bounded core_id
    (core_pair core_id (core_pair (core_const [true]) (core_const []))) hstep
    (fun u acc => ∃ rem c out, acc = pairWord rem (pairWord [c] out) ∧
      rem.length + out.length = u.length)
    6 1
    (fun u => ⟨u, true, [], rfl, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, c, out, hacc, hl⟩ => by
      subst hacc
      refine ⟨by rw [pairWord_length, pairWord_length, List.length_singleton, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], c, out, by simp [step], hl⟩
      | cons b rs =>
        cases c with
        | false =>
          exact ⟨rs, false, b :: out, by simp [step], by simp at hl ⊢; omega⟩
        | true =>
          cases b with
          | false => exact ⟨rs, false, true :: out, by simp [step], by simp at hl ⊢; omega⟩
          | true => exact ⟨rs, true, false :: out, by simp [step], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem out u : Word) (c : Bool), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem (pairWord [c] out)) =
        if c then
          if rem.all id then pairWord [] (pairWord [true] (List.replicate rem.length false ++ out))
          else pairWord [] (pairWord [false] ((incBin rem).reverse ++ out))
        else pairWord [] (pairWord [false] (rem.reverse ++ out)) := by
    intro xs
    induction xs with
    | nil =>
      intro rem out u c h
      have hr : rem = [] := List.eq_nil_of_length_eq_zero h
      subst hr
      cases c <;> simp
    | cons d xs ih =>
      intro rem out u c h
      cases rem with
      | nil => simp at h
      | cons b rs =>
        cases c with
        | false =>
          have hst : step d (pairWord (b :: rs) (pairWord [false] out)) u =
              pairWord rs (pairWord [false] (b :: out)) := by simp [step]
          rw [List.foldl_cons, hst, ih rs (b :: out) u false (Nat.succ.inj h)]
          simp [List.reverse_cons, List.append_assoc]
        | true =>
          cases b with
          | false =>
            have hst : step d (pairWord (false :: rs) (pairWord [true] out)) u =
                pairWord rs (pairWord [false] (true :: out)) := by simp [step]
            rw [List.foldl_cons, hst, ih rs (true :: out) u false (Nat.succ.inj h)]
            simp [incBin, List.reverse_cons, List.append_assoc]
          | true =>
            have hst : step d (pairWord (true :: rs) (pairWord [true] out)) u =
                pairWord rs (pairWord [true] (false :: out)) := by simp [step]
            rw [List.foldl_cons, hst, ih rs (false :: out) u true (Nat.succ.inj h)]
            cases hall : rs.all id with
            | false =>
              simp [hall, incBin, List.reverse_cons, List.append_assoc]
            | true =>
              simp [hall, List.replicate_succ', List.append_assoc]
  have hfin : CorePolyTimeFn (fun acc =>
      let co := sndWord acc
      let revOut := (sndWord co).reverse
      if (fstWord co).headD false then revOut ++ [true] else revOut) :=
    (core_ite (core_headBit_of (core_fst_of core_snd))
      (core_append (core_comp core_reverse_word (core_snd_of core_snd)) (core_const [true]))
      (core_comp core_reverse_word (core_snd_of core_snd))).of_eq fun acc => by
      dsimp only
      cases fstWord (sndWord acc) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  refine (core_comp hfin hloop).of_eq fun w => ?_
  rw [hfold w w [] w true rfl]
  simp only [↓reduceIte]
  cases hall : w.all id with
  | true =>
    simp only [fstWord_pairWord, sndWord_pairWord, List.headD_cons, ↓reduceIte, List.append_nil,
      List.reverse_replicate]
    have hall' : ∀ b ∈ w, b = true := by simpa [List.all_eq_true] using hall
    clear hfold hloop hfin hstep hacc hrem hco hcarry hout hall
    induction w with
    | nil => rfl
    | cons b bs ihb =>
      have hb : b = true := hall' b List.mem_cons_self
      subst hb
      have hbs : ∀ c ∈ bs, c = true := fun c hc => hall' c (List.mem_cons_of_mem _ hc)
      simp [incBin, List.replicate_succ, ihb hbs]
  | false =>
    simp [List.reverse_reverse]

/-- Length of `natToBin n` for `n ≥ 1` is `Nat.log 2 n + 1`. -/
theorem natToBin_length_eq_log_add_one {n : ℕ} (hn : 0 < n) :
    (natToBin n).length = Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [natToBin_of_ne_zero (by omega), List.length_cons]
    by_cases h1 : n < 2
    · have hn1 : n = 1 := by omega
      subst hn1; simp
    · have hdiv : 0 < n / 2 := by omega
      rw [ih (n / 2) (by omega) hdiv, Nat.log_div_base]
      have hge : 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by decide) (by omega)
      omega

/-- The canonical binary representation of `k` has length at most `k`. -/
theorem natToBin_length_le_self (k : ℕ) : (natToBin k).length ≤ k := by
  induction k using Nat.strong_induction_on with
  | _ m ihm =>
    by_cases hm : m = 0
    · subst hm; simp
    · by_cases hm1 : m = 1
      · subst hm1; simp [natToBin_of_ne_zero]
      · rw [natToBin_of_ne_zero hm, List.length_cons]
        have hdiv : (natToBin (m / 2)).length ≤ m / 2 := ihm (m / 2) (by omega)
        omega

/-- Computing `natToBin (x.length)` is in `CorePolyTimeFn` (hence `List.length ∈ InFP`). -/
theorem core_natToBin_length : CorePolyTimeFn (fun x : Word => natToBin x.length) := by
  let step2 : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    if rem.isEmpty then acc else pairWord rem.tail (incBin (sndWord acc))
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hstep2 : CorePolyTimeFn (fun p =>
      step2 ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of (core_fst_of hacc)) hacc
      (core_pair (core_tailW_of (core_fst_of hacc))
        (core_comp core_incBin (core_snd_of hacc)))).of_eq fun p => by
      dsimp only [step2]; cases fstWord (fstWord (sndWord p)) <;> rfl
  have hloop2 := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep2
    (fun u acc => ∃ rem k, acc = pairWord rem (natToBin k) ∧ rem.length + k = u.length)
    4 1
    (fun u => ⟨u, 0, by simp, Nat.add_zero _⟩)
    (fun u _ acc ⟨rem, k, hacc, hl⟩ => by
      subst hacc
      have hlen : (natToBin k).length ≤ k := natToBin_length_le_self k
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, by simp [step2], hl⟩
      | cons _ rs =>
        exact ⟨rs, k + 1, by simp [step2, incBin_natToBin], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem u : Word) (k : ℕ), rem.length = xs.length →
      xs.foldl (fun a b => step2 b a u) (pairWord rem (natToBin k)) =
        pairWord [] (natToBin (k + rem.length)) := by
    intro xs
    induction xs with
    | nil =>
      intro rem u k h
      have hr : rem = [] := List.eq_nil_of_length_eq_zero h
      subst hr; simp
    | cons d xs ih =>
      intro rem u k h
      cases rem with
      | nil => simp at h
      | cons r rs =>
        have hst : step2 d (pairWord (r :: rs) (natToBin k)) u =
            pairWord rs (natToBin (k + 1)) := by simp [step2, incBin_natToBin]
        rw [List.foldl_cons, hst, ih rs u (k + 1) (Nat.succ.inj h)]
        simp [Nat.add_assoc, Nat.add_comm 1 rs.length]
  exact (core_snd_of hloop2).of_eq fun x => by
    have h := congrArg sndWord (hfold x x x 0 rfl)
    simpa only [sndWord_pairWord, Nat.zero_add, natToBin_zero] using h

/-- Logarithmic unary budget `List.replicate (c * Nat.log 2 (x.length + 2) + d) true` is
computable in `CorePolyTimeFn`. -/
theorem core_logBudget (c d : ℕ) :
    CorePolyTimeFn (fun x : Word => List.replicate (c * Nat.log 2 (x.length + 2) + d) true) := by
  have hlog1 : CorePolyTimeFn (fun x : Word =>
      List.replicate (Nat.log 2 (x.length + 2)) true) := by
    have hbin : CorePolyTimeFn (fun x : Word => (natToBin (x.length + 2)).tail) :=
      core_tailW_of (core_comp core_natToBin_length (core_consBit_of (core_consBit true) true))
    refine (core_replicate_by_len true hbin).of_eq fun x => ?_
    congr 1
    simp only [List.length_tail, natToBin_length_eq_log_add_one (by omega : 0 < x.length + 2)]
    omega
  have hmul : CorePolyTimeFn (fun x : Word =>
      List.replicate (c * Nat.log 2 (x.length + 2)) true) :=
    (core_unaryLenMul (core_const (List.replicate c true)) hlog1).of_eq fun x => by
      simp
  exact (core_append hmul (core_const (List.replicate d true))).of_eq fun x => by
    rw [← List.replicate_add]


/-- A propositional literal pairing a variable index `var : ℕ` with polarity `pos : Bool`. -/
abbrev CNFLit := ℕ × Bool

/-- A disjunctive CNF clause as a list of literals. -/
abbrev CNFClause := List CNFLit

/-- A concrete CNF instance pairing variable count `numVars : ℕ` with its clause list. -/
abbrev CNFFormula := ℕ × List CNFClause

/-- Evaluate a literal under assignment word `a : Word` (out-of-range variables default to `false`). -/
def evalCNFLit (a : Word) (l : CNFLit) : Bool :=
  if l.2 then a.getD l.1 false else !(a.getD l.1 false)

/-- Evaluate a CNF clause (disjunction of literals) under assignment word `a`. -/
def evalCNFClause (a : Word) (c : CNFClause) : Bool :=
  c.any (evalCNFLit a)

/-- Evaluate a CNF clause list (conjunction of clauses) under assignment word `a`. -/
def evalCNF (a : Word) (cs : List CNFClause) : Bool :=
  cs.all (evalCNFClause a)

/-- Count how many clauses in `cs` are satisfied by assignment word `a`. -/
def satClauseCount (a : Word) (cs : List CNFClause) : ℕ :=
  (cs.filter (evalCNFClause a)).length

/-- Concrete `MAX-WEIGHT-SAT` objective on `(n, cs)`: maximum integer value `bitsToNatMSB a`
among satisfying `n`-bit assignments `a ∈ {0,1}^n`, or `0` if `cs` is unsatisfiable. -/
def maxWeightSatCNF (n : ℕ) (cs : List CNFClause) : ℕ :=
  ((wordsOfLen n).filter (fun a => evalCNF a cs = true)).sup bitsToNatMSB

/-- Concrete `MAX-CLAUSE-SAT` objective on `(n, cs)`: maximum number of simultaneously satisfiable
clauses over all `a ∈ {0,1}^n`. -/
def maxClauseSatCNF (n : ℕ) (cs : List CNFClause) : ℕ :=
  (wordsOfLen n).sup (fun a => satClauseCount a cs)

/-- `satClauseCount a cs` is bounded by `cs.length`. -/
theorem satClauseCount_le (a : Word) (cs : List CNFClause) : satClauseCount a cs ≤ cs.length :=
  List.length_filter_le _ _

/-- `maxClauseSatCNF n cs` is bounded by `cs.length`. -/
theorem maxClauseSatCNF_le (n : ℕ) (cs : List CNFClause) : maxClauseSatCNF n cs ≤ cs.length :=
  Finset.sup_le fun a _ => satClauseCount_le a cs

/-- `maxWeightSatCNF n cs` is strictly less than `2 ^ n`. -/
theorem maxWeightSatCNF_lt (n : ℕ) (cs : List CNFClause) : maxWeightSatCNF n cs < 2 ^ n := by
  by_cases hne : ((wordsOfLen n).filter (fun a => evalCNF a cs = true)).Nonempty
  · obtain ⟨a, ha, heq⟩ := Finset.exists_mem_eq_sup _ hne bitsToNatMSB
    rw [maxWeightSatCNF, heq]
    have hlen : a.length = n := mem_wordsOfLen.mp (Finset.mem_filter.mp ha).1
    rw [← hlen]
    exact bitsToNatMSB_lt_two_pow a
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    simp only [maxWeightSatCNF, hne, Finset.sup_empty, Nat.bot_eq_zero]
    exact Nat.two_pow_pos n

/-- Self-delimiting unary-framed encoding of a CNF literal. -/
def encodeCNFLit (l : CNFLit) : Word :=
  pairWord (List.replicate l.1 true) [l.2]

/-- Self-delimiting encoding of a CNF clause. -/
def encodeCNFClause : CNFClause → Word
  | [] => []
  | l :: ls => true :: pairWord (encodeCNFLit l) (encodeCNFClause ls)

/-- Self-delimiting encoding of a list of CNF clauses. -/
def encodeCNFClauses : List CNFClause → Word
  | [] => []
  | c :: cs => true :: pairWord (encodeCNFClause c) (encodeCNFClauses cs)

/-- Self-delimiting encoding of a `CNFFormula = (numVars, clauses)`. -/
def encodeCNF (φ : CNFFormula) : Word :=
  pairWord (List.replicate φ.1 true) (encodeCNFClauses φ.2)

/-- Length of a `CNFLit` encoding is at least `3`. -/
theorem encodeCNFLit_length (l : CNFLit) : (encodeCNFLit l).length = 2 * l.1 + 2 := by
  simp [encodeCNFLit, pairWord_length]

/-- Every encoded clause list has length at least `cs.length`. -/
theorem length_le_encodeCNFClauses (cs : List CNFClause) :
    cs.length ≤ (encodeCNFClauses cs).length := by
  induction cs with
  | nil => simp [encodeCNFClauses]
  | cons c cs ih =>
    simp only [encodeCNFClauses, List.length_cons, pairWord_length]
    omega

/-- Fuel-bounded decoder for a `CNFClause`. -/
def decodeCNFClauseAux : ℕ → Word → Option CNFClause
  | _, [] => some []
  | 0, _ :: _ => none
  | _ + 1, false :: _ => none
  | fuel + 1, true :: p =>
    match unpairWord p with
    | none => none
    | some (lW, rest) =>
      match unpairWord lW with
      | none => none
      | some (vW, bW) =>
        match bW with
        | [b] =>
          if vW.all id then
            (decodeCNFClauseAux fuel rest).map fun ls => (vW.length, b) :: ls
          else none
        | _ => none

/-- Fuel-bounded decoder for a `List CNFClause`. -/
def decodeCNFClausesAux : ℕ → Word → Option (List CNFClause)
  | _, [] => some []
  | 0, _ :: _ => none
  | _ + 1, false :: _ => none
  | fuel + 1, true :: p =>
    match unpairWord p with
    | none => none
    | some (cW, rest) =>
      match decodeCNFClauseAux cW.length cW with
      | none => none
      | some c =>
        (decodeCNFClausesAux fuel rest).map fun cs => c :: cs

/-- Exact self-delimiting decoder for `encodeCNF`. -/
def decodeCNF (u : Word) : Option CNFFormula :=
  match unpairWord u with
  | none => none
  | some (nW, csW) =>
    if nW.all id then
      (decodeCNFClausesAux csW.length csW).map fun cs => (nW.length, cs)
    else none

/-- `decodeCNFClauseAux` inverts `encodeCNFClause` whenever `fuel ≥ (encodeCNFClause c).length`. -/
theorem decodeCNFClauseAux_encode (c : CNFClause) :
    ∀ fuel, (encodeCNFClause c).length ≤ fuel → decodeCNFClauseAux fuel (encodeCNFClause c) = some c := by
  induction c with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons l ls ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeCNFClause] at hfuel
    | succ fuel' =>
      have hlen_rest : (encodeCNFClause ls).length ≤ fuel' := by
        simp only [encodeCNFClause, List.length_cons, pairWord_length] at hfuel; omega
      simp only [encodeCNFClause, decodeCNFClauseAux, unpairWord_pairWord, encodeCNFLit,
        List.all_replicate, List.length_replicate, ih fuel' hlen_rest, Option.map_some]
      cases l with
      | mk v b => cases v <;> simp

/-- `decodeCNFClausesAux` inverts `encodeCNFClauses` whenever `fuel ≥ (encodeCNFClauses cs).length`. -/
theorem decodeCNFClausesAux_encode (cs : List CNFClause) :
    ∀ fuel, (encodeCNFClauses cs).length ≤ fuel →
      decodeCNFClausesAux fuel (encodeCNFClauses cs) = some cs := by
  induction cs with
  | nil => intro fuel _; cases fuel <;> rfl
  | cons c cs ih =>
    intro fuel hfuel
    cases fuel with
    | zero => simp [encodeCNFClauses] at hfuel
    | succ fuel' =>
      have hlen_rest : (encodeCNFClauses cs).length ≤ fuel' := by
        simp only [encodeCNFClauses, List.length_cons, pairWord_length] at hfuel; omega
      simp only [encodeCNFClauses, decodeCNFClausesAux, unpairWord_pairWord,
        decodeCNFClauseAux_encode c _ le_rfl, ih fuel' hlen_rest, Option.map_some]

/-- Exact round-trip soundness: `decodeCNF (encodeCNF φ) = some φ`. -/
@[simp] theorem decodeCNF_encodeCNF (φ : CNFFormula) : decodeCNF (encodeCNF φ) = some φ := by
  rcases φ with ⟨n, cs⟩
  simp only [encodeCNF, decodeCNF, unpairWord_pairWord, List.all_replicate, List.length_replicate,
    decodeCNFClausesAux_encode cs _ le_rfl, Option.map_some]
  cases n <;> simp

/-- Every decoded clause list has length bounded by the encoded word length. -/
theorem decodeCNFClausesAux_length_le :
    ∀ (fuel : ℕ) (w : Word) (cs : List CNFClause),
      decodeCNFClausesAux fuel w = some cs → cs.length ≤ w.length := by
  intro fuel
  induction fuel with
  | zero =>
    intro w cs h
    cases w with
    | nil => simp [decodeCNFClausesAux] at h; subst h; simp
    | cons _ _ => simp [decodeCNFClausesAux] at h
  | succ fuel ih =>
    intro w cs h
    cases w with
    | nil => simp [decodeCNFClausesAux] at h; subst h; simp
    | cons b p =>
      cases b with
      | false => simp [decodeCNFClausesAux] at h
      | true =>
        simp only [decodeCNFClausesAux] at h
        cases hu : unpairWord p with
        | none => simp [hu] at h
        | some pr =>
          rcases pr with ⟨cW, rest⟩
          simp only [hu] at h
          cases hc : decodeCNFClauseAux cW.length cW with
          | none => simp [hc] at h
          | some c =>
            simp only [hc] at h
            cases hr : decodeCNFClausesAux fuel rest with
            | none => simp [hr] at h
            | some cs' =>
              simp only [hr, Option.map_some, Option.some.injEq] at h
              subst h
              have hrest_le : rest.length ≤ p.length := by
                simpa [sndWord, hu] using PNP.HeytingRefutationLattice.sndWord_length_le p
              have ih' := ih rest cs' hr
              simp only [List.length_cons]
              omega

/-- Decoded variable count and clause count are both bounded by the input word length. -/
theorem decodeCNF_bounds {u : Word} {n : ℕ} {cs : List CNFClause}
    (h : decodeCNF u = some (n, cs)) : n ≤ u.length ∧ cs.length ≤ u.length := by
  unfold decodeCNF at h
  cases hu : unpairWord u with
  | none => simp [hu] at h
  | some pr =>
    rcases pr with ⟨nW, csW⟩
    simp only [hu] at h
    split_ifs at h with hall
    cases hcs : decodeCNFClausesAux csW.length csW with
    | none => simp [hcs] at h
    | some cs' =>
      simp only [hcs, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hfst : nW.length ≤ u.length := by
        simpa [fstWord, hu] using PNP.HeytingRefutationLattice.fstWord_length_le u
      have hsnd : csW.length ≤ u.length := by
        simpa [sndWord, hu] using PNP.HeytingRefutationLattice.sndWord_length_le u
      exact ⟨hfst, (decodeCNFClausesAux_length_le csW.length csW cs' hcs).trans hsnd⟩

/-- Concrete word-level `MAX-WEIGHT-SAT` function (`Word → ℕ`). -/
def maxWeightSatWord (u : Word) : ℕ :=
  match decodeCNF u with
  | some (n, cs) => maxWeightSatCNF n cs
  | none => 0

/-- Concrete word-level `MAX-CLAUSE-SAT` function (`Word → ℕ`). -/
def maxClauseSatWord (u : Word) : ℕ :=
  match decodeCNF u with
  | some (n, cs) => maxClauseSatCNF n cs
  | none => 0

/-- `CorePolyTimeFn` predicate checking whether all bits in a word are `true`. -/
theorem core_allTrue : CorePolyTimeFn (fun w : Word => [w.all id]) := by
  let step : Bool → Word → Word → Word := fun b acc _ => if b then acc else [false]
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_headBit_of core_fst) (core_fst_of core_snd) (core_const [false])).of_eq fun p => by
      dsimp only [step]
      cases fstWord p with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_const [true]) hstep
    (fun _ acc => acc.length = 1) 1 0 (fun _ => rfl)
    (fun _ b acc hl => ⟨by simp [hl], by dsimp only [step]; cases b <;> simp [hl]⟩)
  have hfold : ∀ (xs : Word) (o : Bool) (u : Word),
      xs.foldl (fun a b => step b a u) [o] = [o && xs.all id] := by
    intro xs
    induction xs with
    | nil => intro o u; simp
    | cons b bs ih =>
      intro o u
      rw [List.foldl_cons]
      cases b with
      | false =>
        have hst : step false [o] u = [false] := rfl
        rw [hst, ih false u]; simp
      | true =>
        have hst : step true [o] u = [o] := rfl
        rw [hst, ih o u]; simp
  exact hloop.of_eq fun w => by simpa using hfold w true w

/-- `CorePolyTimeFn` evaluator for a single encoded literal `lW` against assignment `a`:
returns `[validFlag, litVal]` packed as `pairWord [valid] [val]`. -/
private def evalLitWordPair (lW a : Word) : Word :=
  let ok := isPairWord lW && (fstWord lW).all id && ((sndWord lW).length == 1)
  let bit := (a.drop (fstWord lW).length).headD false
  let pos := (sndWord lW).headD false
  let v := if pos then bit else !bit
  pairWord [ok] [v]

private theorem core_evalLitWordPair :
    CorePolyTimeFn (fun p => evalLitWordPair (fstWord p) (sndWord p)) := by
  have hisp : CorePolyTimeFn (fun p => [isPairWord (fstWord p)]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) core_fst
  have hall : CorePolyTimeFn (fun p => [(fstWord (fstWord p)).all id]) :=
    core_comp core_allTrue (core_fst_of core_fst)
  have hlen1 : CorePolyTimeFn (fun p => [(sndWord (fstWord p)).length == 1]) :=
    (core_ite (core_isNil_of (core_snd_of core_fst)) (core_const [false])
      (core_isNil_of (core_tailW_of (core_snd_of core_fst)))).of_eq fun p => by
      cases sndWord (fstWord p) with
      | nil => rfl
      | cons _ tl => cases tl <;> rfl
  have hok : CorePolyTimeFn (fun p =>
      [isPairWord (fstWord p) && (fstWord (fstWord p)).all id &&
        ((sndWord (fstWord p)).length == 1)]) :=
    (core_iteBool hisp (core_iteBool hall hlen1 (core_const [false])) (core_const [false])).of_eq
      fun p => by
        cases isPairWord (fstWord p) <;> cases (fstWord (fstWord p)).all id <;>
          cases ((sndWord (fstWord p)).length == 1) <;> rfl
  have hbit : CorePolyTimeFn (fun p =>
      [((sndWord p).drop (fstWord (fstWord p)).length).headD false]) :=
    (core_ite (core_headBit_of (core_drop_by_len core_snd (core_fst_of core_fst)))
      (core_const [true]) (core_const [false])).of_eq fun p => by
      cases (sndWord p).drop (fstWord (fstWord p)).length with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hpos : CorePolyTimeFn (fun p => [(sndWord (fstWord p)).headD false]) :=
    (core_ite (core_headBit_of (core_snd_of core_fst)) (core_const [true]) (core_const [false])).of_eq
      fun p => by
        cases sndWord (fstWord p) with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hnotbit : CorePolyTimeFn (fun p =>
      [!((sndWord p).drop (fstWord (fstWord p)).length).headD false]) :=
    (core_iteBool hbit (core_const [false]) (core_const [true])).of_eq fun p => by
      cases ((sndWord p).drop (fstWord (fstWord p)).length).headD false <;> rfl
  have hv : CorePolyTimeFn (fun p =>
      [if (sndWord (fstWord p)).headD false then
        ((sndWord p).drop (fstWord (fstWord p)).length).headD false
      else !((sndWord p).drop (fstWord (fstWord p)).length).headD false]) :=
    (core_iteBool hpos hbit hnotbit).of_eq fun p => by
      cases (sndWord (fstWord p)).headD false <;> rfl
  exact core_pair hok hv

/-- If `unpairWord p = none`, then the pairing predicate `isPairWord p` is `false`. -/
theorem isPairWord_eq_false_of_unpair_none {p : Word} (hu : unpairWord p = none) :
    isPairWord p = false := by
  cases h : isPairWord p with
  | false => rfl
  | true =>
    obtain ⟨a, b, hab⟩ := PNP.HeytingRefutationLattice.isPairWord_iff.mp h
    rw [hu] at hab
    cases hab

/-- Single-step decoder/evaluator for an encoded `CNFClause` word against assignment `a`, returning
`(ok, sat)` where `ok = true` iff `cW` decodes cleanly and `sat = evalCNFClause a c` (normalized
to `(false, false)` on malformed inputs). -/
private def evalClauseWordAux (fuel : ℕ) (cW a : Word) : Bool × Bool :=
  match fuel, cW with
  | _, [] => (true, false)
  | 0, _ :: _ => (false, false)
  | _ + 1, false :: _ => (false, false)
  | fuel' + 1, true :: p =>
    if isPairWord p then
      let lv := evalLitWordPair (fstWord p) a
      let lok := (fstWord lv).headD false
      let lsat := (sndWord lv).headD false
      let res := evalClauseWordAux fuel' (sndWord p) a
      if lok && res.1 then (true, lsat || res.2) else (false, false)
    else (false, false)

private theorem evalClauseWordAux_spec (fuel : ℕ) (cW a : Word) :
    (evalClauseWordAux fuel cW a).1 = (decodeCNFClauseAux fuel cW).isSome ∧
    ∀ c, decodeCNFClauseAux fuel cW = some c → (evalClauseWordAux fuel cW a).2 = evalCNFClause a c := by
  induction fuel generalizing cW with
  | zero =>
    cases cW with
    | nil => simp [evalClauseWordAux, decodeCNFClauseAux, evalCNFClause]
    | cons _ _ => simp [evalClauseWordAux, decodeCNFClauseAux]
  | succ fuel ih =>
    cases cW with
    | nil => simp [evalClauseWordAux, decodeCNFClauseAux, evalCNFClause]
    | cons b p =>
      cases b with
      | false => simp [evalClauseWordAux, decodeCNFClauseAux]
      | true =>
        simp only [evalClauseWordAux, decodeCNFClauseAux]
        cases hu : unpairWord p with
        | none =>
          simp [isPairWord_eq_false_of_unpair_none hu]
        | some pr =>
          rcases pr with ⟨lW, rest⟩
          have hisp : isPairWord p = true :=
            PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨lW, rest, hu⟩
          have hfst : fstWord p = lW := by simp [fstWord, hu]
          have hsnd : sndWord p = rest := by simp [sndWord, hu]
          simp only [hisp, ↓reduceIte, hfst, hsnd]
          obtain ⟨ih1, ih2⟩ := ih rest
          cases hul : unpairWord lW with
          | none =>
            simp [evalLitWordPair, isPairWord_eq_false_of_unpair_none hul]
          | some lpr =>
            rcases lpr with ⟨vW, bW⟩
            have hli : isPairWord lW = true :=
              PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨vW, bW, hul⟩
            have hlf : fstWord lW = vW := by simp [fstWord, hul]
            have hls : sndWord lW = bW := by simp [sndWord, hul]
            cases bW with
            | nil =>
              simp [evalLitWordPair, hli, hlf, hls]
            | cons bb btl =>
              cases btl with
              | cons _ _ =>
                simp [evalLitWordPair, hli, hlf, hls]
              | nil =>
                simp only [evalLitWordPair, hli, hlf, hls, fstWord_pairWord, sndWord_pairWord,
                  List.headD_cons, List.length_singleton, beq_self_eq_true, Bool.true_and,
                  Bool.and_true]
                by_cases hall : vW.all id = true
                · simp only [hall, ↓reduceIte, Bool.true_and]
                  cases hdec : decodeCNFClauseAux fuel rest with
                  | none =>
                    have hrf : (evalClauseWordAux fuel rest a).1 = false := by simpa [hdec] using ih1
                    simp [hrf]
                  | some ls =>
                    have hrt : (evalClauseWordAux fuel rest a).1 = true := by simpa [hdec] using ih1
                    simp only [hrt, ↓reduceIte, Option.map_some, Option.isSome_some,
                      Option.some.injEq, true_and]
                    intro c hc
                    subst hc
                    rw [ih2 ls hdec]
                    simp only [evalCNFClause, List.any_cons, evalCNFLit]
                    have hdrop_hd : (a.drop vW.length).headD false = a.getD vW.length false := by
                      rw [List.getD_eq_getElem?_getD, List.headD_eq_head?_getD, List.head?_drop]
                    rw [hdrop_hd]
                · have hallf : vW.all id = false := Bool.eq_false_iff.mpr hall
                  simp [hallf]

private theorem core_evalClauseWord :
    CorePolyTimeFn (fun p =>
      let res := evalClauseWordAux (fstWord p).length (fstWord p) (sndWord p)
      pairWord [res.1] [res.2]) := by
  let step : Bool → Word → Word → Word := fun _ acc p =>
    let a := sndWord p
    let rem := fstWord acc
    let os := sndWord acc
    let ok := fstWord os
    let sat := sndWord os
    if rem.isEmpty then acc
    else if !rem.headD false then pairWord [] (pairWord [false] [false])
    else if !isPairWord rem.tail then pairWord [] (pairWord [false] [false])
    else
      let lv := evalLitWordPair (fstWord rem.tail) a
      let ok' := ok.headD false && (fstWord lv).headD false
      let sat' := sat.headD false || (sndWord lv).headD false
      pairWord (sndWord rem.tail) (pairWord [ok'] [sat'])
  have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hp_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have ha_z := core_snd_of hp_z
  have hrem := core_fst_of hacc
  have hos := core_snd_of hacc
  have hok := core_fst_of hos
  have hsat := core_snd_of hos
  have hrt := core_tailW_of hrem
  have hisp_rt : CorePolyTimeFn (fun z => [isPairWord (fstWord (fstWord (sndWord z))).tail]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrt
  have hlv : CorePolyTimeFn (fun z =>
      evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))) :=
    (core_comp core_evalLitWordPair (core_pair (core_fst_of hrt) ha_z)).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hok' : CorePolyTimeFn (fun z =>
      [(fstWord (sndWord (fstWord (sndWord z)))).headD false &&
        (fstWord (evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail)
          (sndWord (sndWord (sndWord z))))).headD false]) :=
    (core_ite (core_headBit_of hok)
      (core_ite (core_headBit_of (core_fst_of hlv)) (core_const [true]) (core_const [false]))
      (core_const [false])).of_eq fun z => by
      cases fstWord (sndWord (fstWord (sndWord z))) with
      | nil => rfl
      | cons o _ =>
        cases o with
        | false => rfl
        | true =>
          cases fstWord (evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail)
            (sndWord (sndWord (sndWord z)))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
  have hsat' : CorePolyTimeFn (fun z =>
      [(sndWord (sndWord (fstWord (sndWord z)))).headD false ||
        (sndWord (evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail)
          (sndWord (sndWord (sndWord z))))).headD false]) :=
    (core_ite (core_headBit_of hsat) (core_const [true])
      (core_ite (core_headBit_of (core_snd_of hlv)) (core_const [true]) (core_const [false]))).of_eq
      fun z => by
        cases sndWord (sndWord (fstWord (sndWord z))) with
        | nil =>
          cases sndWord (evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail)
            (sndWord (sndWord (sndWord z)))) with
          | nil => rfl
          | cons b _ => cases b <;> rfl
        | cons s _ =>
          cases s with
          | true => rfl
          | false =>
            cases sndWord (evalLitWordPair (fstWord (fstWord (fstWord (sndWord z))).tail)
              (sndWord (sndWord (sndWord z)))) with
            | nil => rfl
            | cons b _ => cases b <;> rfl
  have hstep : CorePolyTimeFn (fun z =>
      step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_headBit_of hrem)
        (core_iteBool hisp_rt
          (core_pair (core_snd_of hrt) (core_pair hok' hsat'))
          (core_const (pairWord [] (pairWord [false] [false]))))
        (core_const (pairWord [] (pairWord [false] [false]))))).of_eq fun z => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord z)) with
      | nil => simp
      | cons b tl =>
        cases b with
        | false => simp
        | true =>
          by_cases hisp : isPairWord tl = true
          · simp [hisp]
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            simp [hif]
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_fst (core_const (pairWord [true] [false]))) hstep
    (fun p acc => ∃ rem ok sat, acc = pairWord rem (pairWord [ok] [sat]) ∧
      rem.length ≤ (fstWord p).length)
    5 1
    (fun p => ⟨fstWord p, true, false, rfl, le_rfl⟩)
    (fun p _ acc ⟨rem, ok, sat, hacc, hl⟩ => by
      subst hacc
      have hfl : (fstWord p).length ≤ p.length := PNP.HeytingRefutationLattice.fstWord_length_le p
      refine ⟨by
        rw [pairWord_length, pairWord_length, List.length_singleton, List.length_singleton,
          Nat.pow_one]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, sat, by simp [step], hl⟩
      | cons b tl =>
        cases b with
        | false => exact ⟨[], false, false, by simp [step], Nat.zero_le _⟩
        | true =>
          by_cases hisp : isPairWord tl = true
          · refine ⟨sndWord tl, ok && (fstWord (evalLitWordPair (fstWord tl) (sndWord p))).headD false,
              sat || (sndWord (evalLitWordPair (fstWord tl) (sndWord p))).headD false,
              by simp [step, hisp], ?_⟩
            have hsl := PNP.HeytingRefutationLattice.sndWord_length_le tl
            simp only [List.length_cons] at hl; omega
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            exact ⟨[], false, false, by simp [step, hif], Nat.zero_le _⟩)
  let normFn : Word → Word := fun os =>
    pairWord (fstWord os) (if (fstWord os).headD false then sndWord os else [false])
  have hnorm : CorePolyTimeFn normFn :=
    (core_pair core_fst (core_ite (core_headBit_of core_fst) core_snd (core_const [false]))).of_eq
      fun os => by
        dsimp only [normFn]
        cases fstWord os with
        | nil => rfl
        | cons b _ => cases b <;> rfl
  have hfold_norm : ∀ (xs rem : Word) (ok sat : Bool) (p : Word),
      rem.length ≤ xs.length →
      normFn (sndWord (xs.foldl (fun a c => step c a p) (pairWord rem (pairWord [ok] [sat])))) =
        let res := evalClauseWordAux xs.length rem (sndWord p)
        if ok && res.1 then pairWord [true] [sat || res.2] else pairWord [false] [false] := by
    intro xs
    induction xs with
    | nil =>
      intro rem ok sat p hl
      have hr : rem = [] := by simp at hl; exact hl
      subst hr
      cases ok <;> cases sat <;> simp [normFn, evalClauseWordAux]
    | cons d xs ih =>
      intro rem ok sat p hl
      cases rem with
      | nil =>
        have hst : step d (pairWord [] (pairWord [ok] [sat])) p =
            pairWord [] (pairWord [ok] [sat]) := by simp [step]
        rw [List.foldl_cons, hst, ih [] ok sat p (Nat.zero_le _)]
        cases ok <;> cases sat <;> simp [evalClauseWordAux]
      | cons b tl =>
        cases b with
        | false =>
          have hst : step d (pairWord (false :: tl) (pairWord [ok] [sat])) p =
              pairWord [] (pairWord [false] [false]) := by simp [step]
          rw [List.foldl_cons, hst, ih [] false false p (Nat.zero_le _)]
          simp [evalClauseWordAux]
        | true =>
          by_cases hisp : isPairWord tl = true
          · let lv := evalLitWordPair (fstWord tl) (sndWord p)
            have hst : step d (pairWord (true :: tl) (pairWord [ok] [sat])) p =
                pairWord (sndWord tl)
                  (pairWord [ok && (fstWord lv).headD false] [sat || (sndWord lv).headD false]) := by
              simp [step, hisp, lv]
            have hsl := PNP.HeytingRefutationLattice.sndWord_length_le tl
            simp only [List.length_cons] at hl
            rw [List.foldl_cons, hst,
              ih (sndWord tl) (ok && (fstWord lv).headD false) (sat || (sndWord lv).headD false) p
                (by omega)]
            simp only [List.length_cons, evalClauseWordAux, hisp, ↓reduceIte]
            dsimp only [lv]
            cases ok <;> cases (fstWord lv).headD false <;>
              cases (evalClauseWordAux xs.length (sndWord tl) (sndWord p)).1 <;>
              cases sat <;> cases (sndWord lv).headD false <;>
              cases (evalClauseWordAux xs.length (sndWord tl) (sndWord p)).2 <;> simp
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            have hst : step d (pairWord (true :: tl) (pairWord [ok] [sat])) p =
                pairWord [] (pairWord [false] [false]) := by simp [step, hif]
            rw [List.foldl_cons, hst, ih [] false false p (Nat.zero_le _)]
            simp [evalClauseWordAux, hif]
  refine (core_comp hnorm (core_snd_of hloop)).of_eq fun p => ?_
  have h := hfold_norm (fstWord p) (fstWord p) true false p le_rfl
  dsimp only at h ⊢
  rw [h]
  simp only [Bool.true_and, Bool.false_or]
  have hfalse : ∀ (fuel : ℕ) (w a : Word),
      (evalClauseWordAux fuel w a).1 = false → (evalClauseWordAux fuel w a).2 = false := by
    intro fuel
    induction fuel with
    | zero =>
      intro w a hf; cases w <;> simp [evalClauseWordAux] at hf ⊢
    | succ fuel ih =>
      intro w a hf
      cases w with
      | nil => simp [evalClauseWordAux] at hf
      | cons b tl =>
        cases b with
        | false => simp [evalClauseWordAux]
        | true =>
          simp only [evalClauseWordAux] at hf ⊢
          split_ifs at hf ⊢ <;> simp_all
  cases h1 : (evalClauseWordAux (fstWord p).length (fstWord p) (sndWord p)).1 with
  | true => simp
  | false => simp [hfalse _ _ _ h1]

/-- Evaluate and count satisfied clauses for an encoded clause list `csW` against assignment `a`,
returning `(ok, allSat, satCount)` where `ok = (decodeCNFClausesAux fuel csW).isSome`. -/
def evalCNFWordTriple (fuel : ℕ) (csW a : Word) : Bool × Bool × ℕ :=
  match fuel, csW with
  | _, [] => (true, true, 0)
  | 0, _ :: _ => (false, false, 0)
  | _ + 1, false :: _ => (false, false, 0)
  | fuel' + 1, true :: p =>
    if isPairWord p then
      let cW := fstWord p
      let cres := evalClauseWordAux cW.length cW a
      let rres := evalCNFWordTriple fuel' (sndWord p) a
      if cres.1 && rres.1 then
        (true, cres.2 && rres.2.1, (if cres.2 then 1 else 0) + rres.2.2)
      else (false, false, 0)
    else (false, false, 0)

/-- Exact correspondence between `evalCNFWordTriple` and `decodeCNFClausesAux`. -/
theorem evalCNFWordTriple_spec (fuel : ℕ) (csW a : Word) :
    (evalCNFWordTriple fuel csW a).1 = (decodeCNFClausesAux fuel csW).isSome ∧
    ∀ cs, decodeCNFClausesAux fuel csW = some cs →
      (evalCNFWordTriple fuel csW a).2.1 = evalCNF a cs ∧
      (evalCNFWordTriple fuel csW a).2.2 = satClauseCount a cs := by
  induction fuel generalizing csW with
  | zero =>
    cases csW with
    | nil => simp [evalCNFWordTriple, decodeCNFClausesAux, evalCNF, satClauseCount]
    | cons _ _ => simp [evalCNFWordTriple, decodeCNFClausesAux]
  | succ fuel ih =>
    cases csW with
    | nil => simp [evalCNFWordTriple, decodeCNFClausesAux, evalCNF, satClauseCount]
    | cons b p =>
      cases b with
      | false => simp [evalCNFWordTriple, decodeCNFClausesAux]
      | true =>
        simp only [evalCNFWordTriple, decodeCNFClausesAux]
        cases hu : unpairWord p with
        | none =>
          simp [isPairWord_eq_false_of_unpair_none hu]
        | some pr =>
          rcases pr with ⟨cW, rest⟩
          have hisp : isPairWord p = true :=
            PNP.HeytingRefutationLattice.isPairWord_iff.mpr ⟨cW, rest, hu⟩
          have hfst : fstWord p = cW := by simp [fstWord, hu]
          have hsnd : sndWord p = rest := by simp [sndWord, hu]
          simp only [hisp, ↓reduceIte, hfst, hsnd]
          obtain ⟨hc1, hc2⟩ := evalClauseWordAux_spec cW.length cW a
          obtain ⟨hr1, hr2⟩ := ih rest
          cases hdc : decodeCNFClauseAux cW.length cW with
          | none =>
            have hcf : (evalClauseWordAux cW.length cW a).1 = false := by simpa [hdc] using hc1
            simp [hcf]
          | some c =>
            have hct : (evalClauseWordAux cW.length cW a).1 = true := by simpa [hdc] using hc1
            cases hdr : decodeCNFClausesAux fuel rest with
            | none =>
              have hrf : (evalCNFWordTriple fuel rest a).1 = false := by simpa [hdr] using hr1
              simp [hct, hrf]
            | some cs' =>
              have hrt : (evalCNFWordTriple fuel rest a).1 = true := by simpa [hdr] using hr1
              simp only [hct, hrt, Bool.and_self, ↓reduceIte, Option.map_some, Option.isSome_some,
                Option.some.injEq, true_and]
              intro cs hcs
              subst hcs
              obtain ⟨he, hcnt⟩ := hr2 cs' hdr
              rw [hc2 c hdc, he, hcnt]
              simp only [evalCNF, List.all_cons, satClauseCount, List.filter_cons]
              cases evalCNFClause a c <;> simp [Nat.add_comm]

/-- `evalCNFWordTriple` is computable in `CorePolyTimeFn`. -/
theorem core_evalCNFWordTriple :
    CorePolyTimeFn (fun p =>
      let res := evalCNFWordTriple (fstWord p).length (fstWord p) (sndWord p)
      pairWord [res.1] (pairWord [res.2.1] (natToBin res.2.2))) := by
  let step : Bool → Word → Word → Word := fun _ acc p =>
    let a := sndWord p
    let rem := fstWord acc
    let st := sndWord acc
    let ok := fstWord st
    let sc := sndWord st
    let allS := fstWord sc
    let cnt := sndWord sc
    if rem.isEmpty then acc
    else if !rem.headD false then pairWord [] (pairWord [false] (pairWord [false] []))
    else if !isPairWord rem.tail then pairWord [] (pairWord [false] (pairWord [false] []))
    else
      let cW := fstWord rem.tail
      let cres := evalClauseWordAux cW.length cW a
      let ok' := ok.headD false && cres.1
      let allS' := allS.headD false && cres.2
      let cnt' := if cres.2 then incBin cnt else cnt
      pairWord (sndWord rem.tail) (pairWord [ok'] (pairWord [allS'] cnt'))
  have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hp_z : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have ha_z := core_snd_of hp_z
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hok := core_fst_of hst
  have hsc := core_snd_of hst
  have hallS := core_fst_of hsc
  have hcnt := core_snd_of hsc
  have hrt := core_tailW_of hrem
  have hisp_rt : CorePolyTimeFn (fun z => [isPairWord (fstWord (fstWord (sndWord z))).tail]) :=
    core_comp ((corePolyTimeFn_iff_bmPolyTimeFn _).mpr bmPolyTimeFn_isPairWord) hrt
  have hcres : CorePolyTimeFn (fun z =>
      let cW := fstWord (fstWord (fstWord (sndWord z))).tail
      let res := evalClauseWordAux cW.length cW (sndWord (sndWord (sndWord z)))
      pairWord [res.1] [res.2]) :=
    (core_comp core_evalClauseWord (core_pair (core_fst_of hrt) ha_z)).of_eq fun z => by
      simp only [fstWord_pairWord, sndWord_pairWord]
  have hok' : CorePolyTimeFn (fun z =>
      [(fstWord (sndWord (fstWord (sndWord z)))).headD false &&
        (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
          (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).1]) :=
    (core_ite (core_headBit_of hok)
      (core_ite (core_headBit_of (core_fst_of hcres)) (core_const [true]) (core_const [false]))
      (core_const [false])).of_eq fun z => by
      cases fstWord (sndWord (fstWord (sndWord z))) with
      | nil => rfl
      | cons o _ =>
        cases o with
        | false => rfl
        | true =>
          simp only [fstWord_pairWord, List.headD_cons, Bool.true_and]
          cases (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
            (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).1 <;> rfl
  have hallS' : CorePolyTimeFn (fun z =>
      [(fstWord (sndWord (sndWord (fstWord (sndWord z))))).headD false &&
        (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
          (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).2]) :=
    (core_ite (core_headBit_of hallS)
      (core_ite (core_headBit_of (core_snd_of hcres)) (core_const [true]) (core_const [false]))
      (core_const [false])).of_eq fun z => by
      cases fstWord (sndWord (sndWord (fstWord (sndWord z)))) with
      | nil => rfl
      | cons o _ =>
        cases o with
        | false => rfl
        | true =>
          simp only [sndWord_pairWord, List.headD_cons, Bool.true_and]
          cases (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
            (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).2 <;> rfl
  have hcnt' : CorePolyTimeFn (fun z =>
      if (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
          (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).2
      then incBin (sndWord (sndWord (sndWord (fstWord (sndWord z)))))
      else sndWord (sndWord (sndWord (fstWord (sndWord z))))) :=
    (core_ite (core_headBit_of (core_snd_of hcres)) (core_comp core_incBin hcnt) hcnt).of_eq fun z => by
      simp only [sndWord_pairWord]
      cases (evalClauseWordAux (fstWord (fstWord (fstWord (sndWord z))).tail).length
        (fstWord (fstWord (fstWord (sndWord z))).tail) (sndWord (sndWord (sndWord z)))).2 <;> rfl
  have hstep : CorePolyTimeFn (fun z =>
      step ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_ite (core_headBit_of hrem)
        (core_iteBool hisp_rt
          (core_pair (core_snd_of hrt) (core_pair hok' (core_pair hallS' hcnt')))
          (core_const (pairWord [] (pairWord [false] (pairWord [false] [])))))
        (core_const (pairWord [] (pairWord [false] (pairWord [false] [])))))).of_eq fun z => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord z)) with
      | nil => simp
      | cons b tl =>
        cases b with
        | false => simp
        | true =>
          by_cases hisp : isPairWord tl = true
          · simp [hisp]
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            simp [hif]
  have hloop := core_loopBits_bounded core_fst
    (core_pair core_fst (core_const (pairWord [true] (pairWord [true] [])))) hstep
    (fun p acc => ∃ rem ok allS cnt,
      acc = pairWord rem (pairWord [ok] (pairWord [allS] (natToBin cnt))) ∧
      rem.length + cnt ≤ (fstWord p).length)
    8 1
    (fun p => ⟨fstWord p, true, true, 0, by simp, by simp⟩)
    (fun p _ acc ⟨rem, ok, allS, cnt, hacc, hl⟩ => by
      subst hacc
      have hfl : (fstWord p).length ≤ p.length := PNP.HeytingRefutationLattice.fstWord_length_le p
      have hcl : (natToBin cnt).length ≤ cnt := natToBin_length_le_self cnt
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton,
          List.length_singleton, Nat.pow_one]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, allS, cnt, by simp [step], hl⟩
      | cons b tl =>
        cases b with
        | false => exact ⟨[], false, false, 0, by simp [step], Nat.zero_le _⟩
        | true =>
          by_cases hisp : isPairWord tl = true
          · let cW := fstWord tl
            let cres := evalClauseWordAux cW.length cW (sndWord p)
            have hsl := PNP.HeytingRefutationLattice.sndWord_length_le tl
            simp only [List.length_cons] at hl
            refine ⟨sndWord tl, ok && cres.1, allS && cres.2,
              if cres.2 then cnt + 1 else cnt, ?_, by cases cres.2 <;> simp <;> omega⟩
            simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
              Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.not_true, List.tail_cons, hisp]
            cases hc2 : cres.2 <;> simp [cW, cres, incBin_natToBin]
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            exact ⟨[], false, false, 0, by simp [step, hif], Nat.zero_le _⟩)
  let normFn : Word → Word := fun st =>
    if (fstWord st).headD false then st else pairWord [false] (pairWord [false] [])
  have hnorm : CorePolyTimeFn normFn :=
    (core_ite (core_headBit_of core_fst) core_id
      (core_const (pairWord [false] (pairWord [false] [])))).of_eq fun st => by
      dsimp only [normFn]
      cases fstWord st with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hfold : ∀ (xs rem : Word) (ok allS : Bool) (cnt : ℕ) (p : Word),
      rem.length ≤ xs.length →
      normFn (sndWord (xs.foldl (fun a c => step c a p)
        (pairWord rem (pairWord [ok] (pairWord [allS] (natToBin cnt)))))) =
        let res := evalCNFWordTriple xs.length rem (sndWord p)
        if ok && res.1 then pairWord [true] (pairWord [allS && res.2.1] (natToBin (cnt + res.2.2)))
        else pairWord [false] (pairWord [false] []) := by
    intro xs
    induction xs with
    | nil =>
      intro rem ok allS cnt p hl
      have hr : rem = [] := by simp at hl; exact hl
      subst hr
      cases ok <;> cases allS <;> simp [normFn, evalCNFWordTriple]
    | cons d xs ih =>
      intro rem ok allS cnt p hl
      cases rem with
      | nil =>
        have hst : step d (pairWord [] (pairWord [ok] (pairWord [allS] (natToBin cnt)))) p =
            pairWord [] (pairWord [ok] (pairWord [allS] (natToBin cnt))) := by simp [step]
        rw [List.foldl_cons, hst, ih [] ok allS cnt p (Nat.zero_le _)]
        cases ok <;> cases allS <;> simp [evalCNFWordTriple]
      | cons b tl =>
        cases b with
        | false =>
          have hst : step d (pairWord (false :: tl) (pairWord [ok] (pairWord [allS] (natToBin cnt)))) p =
              pairWord [] (pairWord [false] (pairWord [false] (natToBin 0))) := by simp [step]
          rw [List.foldl_cons, hst, ih [] false false 0 p (Nat.zero_le _)]
          simp [evalCNFWordTriple]
        | true =>
          by_cases hisp : isPairWord tl = true
          · let cW := fstWord tl
            let cres := evalClauseWordAux cW.length cW (sndWord p)
            have hst : step d (pairWord (true :: tl) (pairWord [ok] (pairWord [allS] (natToBin cnt)))) p =
                pairWord (sndWord tl) (pairWord [ok && cres.1] (pairWord [allS && cres.2]
                  (natToBin (cnt + if cres.2 then 1 else 0)))) := by
              simp only [step, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
                Bool.false_eq_true, ↓reduceIte, List.headD_cons, Bool.not_true, List.tail_cons, hisp]
              cases hc2 : cres.2 <;> simp [cW, cres, incBin_natToBin]
            have hsl := PNP.HeytingRefutationLattice.sndWord_length_le tl
            simp only [List.length_cons] at hl
            rw [List.foldl_cons, hst,
              ih (sndWord tl) (ok && cres.1) (allS && cres.2) (cnt + if cres.2 then 1 else 0) p
                (by omega)]
            simp only [List.length_cons, evalCNFWordTriple, hisp, ↓reduceIte]
            dsimp only [cW, cres]
            cases ok <;> cases (evalClauseWordAux (fstWord tl).length (fstWord tl) (sndWord p)).1 <;>
              cases (evalCNFWordTriple xs.length (sndWord tl) (sndWord p)).1 <;>
              cases allS <;> cases (evalClauseWordAux (fstWord tl).length (fstWord tl) (sndWord p)).2 <;>
              cases (evalCNFWordTriple xs.length (sndWord tl) (sndWord p)).2.1 <;>
              simp [Nat.add_assoc]
          · have hif : isPairWord tl = false := Bool.eq_false_iff.mpr hisp
            have hst : step d (pairWord (true :: tl) (pairWord [ok] (pairWord [allS] (natToBin cnt)))) p =
                pairWord [] (pairWord [false] (pairWord [false] (natToBin 0))) := by simp [step, hif]
            rw [List.foldl_cons, hst, ih [] false false 0 p (Nat.zero_le _)]
            simp [evalCNFWordTriple, hif]
  refine (core_comp hnorm (core_snd_of hloop)).of_eq fun p => ?_
  have h := hfold (fstWord p) (fstWord p) true true 0 p le_rfl
  simp only [natToBin_zero, Bool.true_and, Nat.zero_add] at h
  dsimp only at h ⊢
  rw [h]
  have hfalse : ∀ (fuel : ℕ) (w a : Word),
      (evalCNFWordTriple fuel w a).1 = false →
      (evalCNFWordTriple fuel w a).2.1 = false ∧ (evalCNFWordTriple fuel w a).2.2 = 0 := by
    intro fuel
    induction fuel with
    | zero => intro w a hf; cases w <;> simp [evalCNFWordTriple] at hf ⊢
    | succ fuel ih =>
      intro w a hf
      cases w with
      | nil => simp [evalCNFWordTriple] at hf
      | cons b tl =>
        cases b with
        | false => simp [evalCNFWordTriple]
        | true =>
          simp only [evalCNFWordTriple] at hf ⊢
          split_ifs at hf ⊢ <;> simp_all
  cases h1 : (evalCNFWordTriple (fstWord p).length (fstWord p) (sndWord p)).1 with
  | true => simp
  | false =>
    obtain ⟨hf1, hf2⟩ := hfalse _ _ _ h1
    simp [hf1, hf2]



/-- Concrete undirected graph on `n` vertices encoded as `pairWord (List.replicate n true) adj`,
where `adj` stores the `n × n` adjacency bit-matrix (`edge i j ↔ adj[i*n+j] ∧ adj[j*n+i]`). -/
def encodeGraph (n : ℕ) (adj : Word) : Word :=
  pairWord (List.replicate n true) adj

/-- Self-delimiting graph decoder for `encodeGraph`. -/
def decodeGraph (u : Word) : Option (ℕ × Word) :=
  match unpairWord u with
  | none => none
  | some (nW, adj) => if nW.all id then some (nW.length, adj) else none

/-- Exact round-trip soundness for `encodeGraph`. -/
@[simp] theorem decodeGraph_encodeGraph (n : ℕ) (adj : Word) :
    decodeGraph (encodeGraph n adj) = some (n, adj) := by
  simp only [encodeGraph, decodeGraph, unpairWord_pairWord, List.all_replicate, List.length_replicate]
  cases n <;> simp

/-- Undirected edge test in adjacency bit-matrix `adj` on `n` vertices. -/
def graphHasEdge (n : ℕ) (adj : Word) (i j : ℕ) : Bool :=
  adj.getD (i * n + j) false && adj.getD (j * n + i) false

/-- Executable clique check: `sel` (of length `n`) induces a clique iff every distinct pair of
selected vertices `(i, j)` shares an undirected edge. -/
def isClique (n : ℕ) (adj sel : Word) : Bool :=
  (List.range n).all fun i =>
    (List.range n).all fun j =>
      if i == j then true
      else if sel.getD i false && sel.getD j false then graphHasEdge n adj i j else true

/-- Number of vertices selected in bit-vector `sel`. -/
def cliqueSize (sel : Word) : ℕ :=
  sel.count true

/-- Concrete `MAX-CLIQUE` objective on graph `(n, adj)`. -/
def maxCliqueGraph (n : ℕ) (adj : Word) : ℕ :=
  ((wordsOfLen n).filter (fun sel => isClique n adj sel = true)).sup cliqueSize

/-- Concrete word-level `MAX-CLIQUE` function (`Word → ℕ`). -/
def maxCliqueWord (u : Word) : ℕ :=
  match decodeGraph u with
  | some (n, adj) => maxCliqueGraph n adj
  | none => 0

/-- The empty vertex set `List.replicate n false` is always a clique. -/
theorem isClique_replicate_false (n : ℕ) (adj : Word) :
    isClique n adj (List.replicate n false) = true := by
  simp only [isClique, List.all_eq_true, List.mem_range]
  intro i hi j _
  have hgd : (List.replicate n false).getD i false = false := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hi]
  rw [hgd]
  simp

/-- Computing `natToBin (w.count true)` (popcount) is in `CorePolyTimeFn`. -/
theorem core_cliqueSize : CorePolyTimeFn (fun w => natToBin (cliqueSize w)) := by
  let step : Bool → Word → Word → Word := fun _ acc _ =>
    let rem := fstWord acc
    let cnt := sndWord acc
    if rem.isEmpty then acc
    else pairWord rem.tail (if rem.headD false then incBin cnt else cnt)
  have hacc : CorePolyTimeFn (fun p : Word => fstWord (sndWord p)) := core_fst_of core_snd
  have hrem := core_fst_of hacc
  have hcnt := core_snd_of hacc
  have hstep : CorePolyTimeFn (fun p =>
      step ((fstWord p).headD false) (fstWord (sndWord p)) (sndWord (sndWord p))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_ite (core_headBit_of hrem) (core_comp core_incBin hcnt) hcnt))).of_eq fun p => by
      dsimp only [step]
      cases fstWord (fstWord (sndWord p)) with
      | nil => rfl
      | cons b _ => cases b <;> rfl
  have hloop := core_loopBits_bounded core_id (core_pair core_id (core_const [])) hstep
    (fun u acc => ∃ rem k, acc = pairWord rem (natToBin k) ∧ rem.length + k ≤ u.length)
    4 1
    (fun u => ⟨u, 0, by simp, by simp⟩)
    (fun u _ acc ⟨rem, k, hacc, hl⟩ => by
      subst hacc
      have hkl := natToBin_length_le_self k
      refine ⟨by rw [pairWord_length, Nat.pow_one]; omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], k, by simp [step], hl⟩
      | cons b rs =>
        cases b with
        | false => exact ⟨rs, k, by simp [step], by simp at hl ⊢; omega⟩
        | true =>
          exact ⟨rs, k + 1, by simp [step, incBin_natToBin], by simp at hl ⊢; omega⟩)
  have hfold : ∀ (xs rem u : Word) (k : ℕ), rem.length = xs.length →
      xs.foldl (fun a b => step b a u) (pairWord rem (natToBin k)) =
        pairWord [] (natToBin (k + rem.count true)) := by
    intro xs
    induction xs with
    | nil =>
      intro rem u k h
      have hr : rem = [] := List.eq_nil_of_length_eq_zero h
      subst hr; simp
    | cons d xs ih =>
      intro rem u k h
      cases rem with
      | nil => simp at h
      | cons b rs =>
        cases b with
        | false =>
          have hst : step d (pairWord (false :: rs) (natToBin k)) u = pairWord rs (natToBin k) := by
            simp [step]
          rw [List.foldl_cons, hst, ih rs u k (Nat.succ.inj h)]
          simp
        | true =>
          have hst : step d (pairWord (true :: rs) (natToBin k)) u =
              pairWord rs (natToBin (k + 1)) := by simp [step, incBin_natToBin]
          rw [List.foldl_cons, hst, ih rs u (k + 1) (Nat.succ.inj h)]
          simp [Nat.add_assoc, Nat.add_comm 1]
  exact (core_snd_of hloop).of_eq fun w => by
    have h := congrArg sndWord (hfold w w w 0 rfl)
    simpa only [sndWord_pairWord, Nat.zero_add, natToBin_zero, cliqueSize] using h

private theorem headD_drop_eq_getD (w : Word) (k : ℕ) : (w.drop k).headD false = w.getD k false := by
  induction w generalizing k with
  | nil => simp
  | cons b tl ih =>
    cases k with
    | zero => simp
    | succ k' => exact ih k'

/-- Helper predicate checking clique edges from fixed vertex `i` (with row offset `rowOff`) to all `j < n`. -/
private def isCliqueRow (n i rowOff : ℕ) (adj sel : Word) : Bool :=
  (List.range n).all fun j =>
    if i == j then true
    else if sel.getD i false && sel.getD j false then
      adj.getD (rowOff + j) false && adj.getD (j * n + i) false
    else true

/-- Polynomial-time row checker `isCliqueRow` for fixed `i` and row offset `rowOff`. -/
private theorem core_isCliqueRow :
    CorePolyTimeFn (fun ctx =>
      let p := fstWord ctx
      let ir := sndWord ctx
      let i := (fstWord ir).length
      let u := fstWord p
      let n := (fstWord u).length
      let adj := sndWord u
      let sel := (sndWord p).take n
      [isCliqueRow n i (sndWord ir).length adj sel]) := by
  let innerStep : Bool → Word → Word → Word := fun _ acc ctx =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else
      let p := fstWord ctx
      let ir := sndWord ctx
      let iW := fstWord ir
      let rowOff := sndWord ir
      let u := fstWord p
      let nW := fstWord u
      let adj := sndWord u
      let sel := (sndWord p).take nW.length
      let st := sndWord acc
      let ok := fstWord st
      let jco := sndWord st
      let jW := fstWord jco
      let colOff := sndWord jco
      let okStep :=
        if iW.length == jW.length then true
        else if (sel.drop iW.length).headD false && (sel.drop jW.length).headD false then
          (adj.drop (rowOff ++ jW).length).headD false &&
          (adj.drop (colOff ++ iW).length).headD false
        else true
      pairWord rem.tail (pairWord [ok.headD false && okStep] (pairWord (true :: jW) (nW ++ colOff)))
  have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
  have hctx : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
  have hrem := core_fst_of hacc
  have hst := core_snd_of hacc
  have hp := core_fst_of hctx
  have hir := core_snd_of hctx
  have hiW := core_fst_of hir
  have hrowOff := core_snd_of hir
  have hu := core_fst_of hp
  have hnW := core_fst_of hu
  have hadj := core_snd_of hu
  have hsel := core_take_by_len (core_snd_of hp) hnW
  have hok := core_fst_of hst
  have hjco := core_snd_of hst
  have hjW := core_fst_of hjco
  have hcolOff := core_snd_of hjco
  have heq_ij : CorePolyTimeFn (fun z =>
      [(fstWord (sndWord (sndWord (sndWord z)))).length ==
        (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length]) :=
    (core_eq (core_replicate_by_len true hiW) (core_replicate_by_len true hjW)).of_eq fun z => by
      congr 1
      by_cases h : (fstWord (sndWord (sndWord (sndWord z)))).length =
          (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length
      · simp [h]
      · have hne : List.replicate (fstWord (sndWord (sndWord (sndWord z)))).length true ≠
            List.replicate (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length true := by
          intro heq; have := congrArg List.length heq; simp only [List.length_replicate] at this
          exact h this
        rw [beq_false_of_ne hne, beq_false_of_ne h]
  have hsi := core_headBit_of (core_drop_by_len hsel hiW)
  have hsj := core_headBit_of (core_drop_by_len hsel hjW)
  have he1 := core_headBit_of (core_drop_by_len hadj (core_append hrowOff hjW))
  have he2 := core_headBit_of (core_drop_by_len hadj (core_append hcolOff hiW))
  have hokStep : CorePolyTimeFn (fun z =>
      [if (fstWord (sndWord (sndWord (sndWord z)))).length ==
          (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length then true
       else if (((sndWord (fstWord (sndWord (sndWord z)))).take
            (fstWord (fstWord (fstWord (sndWord (sndWord z))))).length).drop
            (fstWord (sndWord (sndWord (sndWord z)))).length).headD false &&
          (((sndWord (fstWord (sndWord (sndWord z)))).take
            (fstWord (fstWord (fstWord (sndWord (sndWord z))))).length).drop
            (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length).headD false then
        ((sndWord (fstWord (fstWord (sndWord (sndWord z))))).drop
          ((sndWord (sndWord (sndWord (sndWord z)))) ++
            (fstWord (sndWord (sndWord (fstWord (sndWord z)))))).length).headD false &&
        ((sndWord (fstWord (fstWord (sndWord (sndWord z))))).drop
          ((sndWord (sndWord (sndWord (fstWord (sndWord z))))) ++
            (fstWord (sndWord (sndWord (sndWord z))))).length).headD false
       else true]) :=
    (core_iteBool heq_ij (core_const [true])
      (core_ite hsi (core_ite hsj
        (core_ite he1 (core_ite he2 (core_const [true]) (core_const [false])) (core_const [false]))
        (core_const [true]))
        (core_const [true]))).of_eq fun z => by
      by_cases hij : (fstWord (sndWord (sndWord (sndWord z)))).length =
          (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length
      · simp [hij]
      · simp only [beq_false_of_ne hij, Bool.false_eq_true, ↓reduceIte]
        cases ((sndWord (fstWord (sndWord (sndWord z)))).take
            (fstWord (fstWord (fstWord (sndWord (sndWord z))))).length).drop
            (fstWord (sndWord (sndWord (sndWord z)))).length with
        | nil => rfl
        | cons b1 _ =>
          cases b1 with
          | false => rfl
          | true =>
            cases ((sndWord (fstWord (sndWord (sndWord z)))).take
                (fstWord (fstWord (fstWord (sndWord (sndWord z))))).length).drop
                (fstWord (sndWord (sndWord (fstWord (sndWord z))))).length with
            | nil => rfl
            | cons b2 _ =>
              cases b2 with
              | false => rfl
              | true =>
                cases (sndWord (fstWord (fstWord (sndWord (sndWord z))))).drop
                  ((sndWord (sndWord (sndWord (sndWord z)))) ++
                    (fstWord (sndWord (sndWord (fstWord (sndWord z)))))).length with
                | nil => rfl
                | cons e1 _ =>
                  cases e1 with
                  | false => rfl
                  | true =>
                    cases (sndWord (fstWord (fstWord (sndWord (sndWord z))))).drop
                      ((sndWord (sndWord (sndWord (fstWord (sndWord z))))) ++
                        (fstWord (sndWord (sndWord (sndWord z))))).length with
                    | nil => rfl
                    | cons e2 _ => cases e2 <;> rfl
  have hok' := core_ite (core_headBit_of hok) hokStep (core_const [false])
  have hstep : CorePolyTimeFn (fun z =>
      innerStep ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) :=
    (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair hok' (core_pair (core_consBit_of hjW true) (core_append hnW hcolOff))))).of_eq fun z => by
      dsimp only [innerStep]
      cases fstWord (fstWord (sndWord z)) with
      | nil => simp
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        cases fstWord (sndWord (fstWord (sndWord z))) with
        | nil => rfl
        | cons o _ => cases o <;> rfl
  have hnW_ctx : CorePolyTimeFn (fun ctx => fstWord (fstWord (fstWord ctx))) :=
    core_fst_of (core_fst_of core_fst)
  have hloop := core_loopBits_bounded hnW_ctx
    (core_pair hnW_ctx (core_pair (core_const [true]) (core_pair (core_const []) (core_const [])))) hstep
    (fun ctx acc => ∃ rem ok j col, acc = pairWord rem (pairWord [ok] (pairWord j col)) ∧
      rem.length + j.length = (fstWord (fstWord (fstWord ctx))).length ∧
      col.length = j.length * (fstWord (fstWord (fstWord ctx))).length)
    8 2
    (fun ctx => ⟨fstWord (fstWord (fstWord ctx)), true, [], [], rfl, by simp, by simp⟩)
    (fun ctx _ acc ⟨rem, ok, j, col, hacc, hlen, hcl⟩ => by
      subst hacc
      have hnl : (fstWord (fstWord (fstWord ctx))).length ≤ ctx.length :=
        (PNP.HeytingRefutationLattice.fstWord_length_le _).trans
          ((PNP.HeytingRefutationLattice.fstWord_length_le _).trans
            (PNP.HeytingRefutationLattice.fstWord_length_le ctx))
      have hmul : j.length * (fstWord (fstWord (fstWord ctx))).length ≤ ctx.length * ctx.length :=
        Nat.mul_le_mul (by omega) hnl
      have hsq : ctx.length * ctx.length ≤ (ctx.length + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h1sq : ctx.length + 1 ≤ (ctx.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, hcl]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, j, col, by simp [innerStep], hlen, hcl⟩
      | cons _ rtl =>
        exact ⟨rtl, ok &&
          (if (fstWord (sndWord ctx)).length == j.length then true
           else if (((sndWord (fstWord ctx)).take (fstWord (fstWord (fstWord ctx))).length).drop
                (fstWord (sndWord ctx)).length).headD false &&
              (((sndWord (fstWord ctx)).take (fstWord (fstWord (fstWord ctx))).length).drop
                j.length).headD false then
            ((sndWord (fstWord (fstWord ctx))).drop ((sndWord (sndWord ctx)) ++ j).length).headD false &&
            ((sndWord (fstWord (fstWord ctx))).drop (col ++ fstWord (sndWord ctx)).length).headD false
           else true),
          true :: j, fstWord (fstWord (fstWord ctx)) ++ col,
          by simp [innerStep], by simp at hlen ⊢; omega, by simp [hcl, Nat.add_mul, Nat.add_comm]⟩)
  have hfold : ∀ (xs rem : Word) (ok : Bool) (j col : Word) (ctx : Word),
      xs.length = rem.length →
      col.length = j.length * (fstWord (fstWord (fstWord ctx))).length →
      fstWord (sndWord (xs.foldl (fun a c => innerStep c a ctx)
        (pairWord rem (pairWord [ok] (pairWord j col))))) =
      [ok && (List.range rem.length).all fun k =>
        let jj := j.length + k
        let p := fstWord ctx
        let ir := sndWord ctx
        let i := (fstWord ir).length
        let u := fstWord p
        let n := (fstWord u).length
        let adj := sndWord u
        let sel := (sndWord p).take n
        if i == jj then true
        else if sel.getD i false && sel.getD jj false then
          adj.getD ((sndWord ir).length + jj) false && adj.getD (jj * n + i) false
        else true] := by
    intro xs
    induction xs with
    | nil =>
      intro rem ok j col ctx hlen _
      cases rem with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons c xs ih =>
      intro rem ok j col ctx hlen hcl
      cases rem with
      | nil => simp at hlen
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hst : innerStep c (pairWord (b :: rtl) (pairWord [ok] (pairWord j col))) ctx =
            pairWord rtl (pairWord [ok &&
              (if (fstWord (sndWord ctx)).length == j.length then true
               else if (((sndWord (fstWord ctx)).take (fstWord (fstWord (fstWord ctx))).length).getD
                    (fstWord (sndWord ctx)).length false &&
                  ((sndWord (fstWord ctx)).take (fstWord (fstWord (fstWord ctx))).length).getD
                    j.length false) then
                  (sndWord (fstWord (fstWord ctx))).getD ((sndWord (sndWord ctx)).length + j.length) false &&
                  (sndWord (fstWord (fstWord ctx))).getD
                    (j.length * (fstWord (fstWord (fstWord ctx))).length + (fstWord (sndWord ctx)).length) false
               else true)]
              (pairWord (true :: j) (fstWord (fstWord (fstWord ctx)) ++ col))) := by
          simp only [innerStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, List.length_append,
            headD_drop_eq_getD, hcl]
        rw [List.foldl_cons, hst, ih rtl _ (true :: j) (fstWord (fstWord (fstWord ctx)) ++ col) ctx hlen
          (by simp [hcl, Nat.add_mul, Nat.add_comm])]
        conv_rhs => rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
        simp only [List.length_cons, Nat.add_zero, Bool.and_assoc, Function.comp_def]
        congr 2
        congr 1
        congr 1
        funext k
        have hadd : j.length + 1 + k = j.length + (k + 1) := by omega
        rw [hadd]
  refine (core_fst_of (core_snd_of hloop)).of_eq fun ctx => ?_
  simpa [isCliqueRow] using
    hfold (fstWord (fstWord (fstWord ctx))) (fstWord (fstWord (fstWord ctx))) true [] [] ctx rfl (by simp)

/-- Polynomial-time clique checker `isClique` on `(nW, adj, sel)` via outer loop calling `core_isCliqueRow`. -/
theorem core_isClique_packed :
    CorePolyTimeFn (fun p =>
      let u := fstWord p
      let n := (fstWord u).length
      let adj := sndWord u
      let sel := (sndWord p).take n
      [isClique n adj sel]) := by
  let outerStep : Bool → Word → Word → Word := fun _ acc p =>
    let rem := fstWord acc
    if rem.isEmpty then acc
    else
      let u := fstWord p
      let nW := fstWord u
      let st := sndWord acc
      let ok := fstWord st
      let ir := sndWord st
      let iW := fstWord ir
      let rowOff := sndWord ir
      let rowOk := isCliqueRow nW.length iW.length rowOff.length (sndWord u) ((sndWord p).take nW.length)
      pairWord rem.tail (pairWord [ok.headD false && rowOk] (pairWord (true :: iW) (nW ++ rowOff)))
  have hstepO : CorePolyTimeFn (fun z =>
      outerStep ((fstWord z).headD false) (fstWord (sndWord z)) (sndWord (sndWord z))) := by
    have hacc : CorePolyTimeFn (fun z : Word => fstWord (sndWord z)) := core_fst_of core_snd
    have hp : CorePolyTimeFn (fun z : Word => sndWord (sndWord z)) := core_snd_of core_snd
    have hrem := core_fst_of hacc
    have hst := core_snd_of hacc
    have hok := core_fst_of hst
    have hir := core_snd_of hst
    have hiW := core_fst_of hir
    have hrowOff := core_snd_of hir
    have hnW := core_fst_of (core_fst_of hp)
    have hrowOk : CorePolyTimeFn (fun z =>
        let p := sndWord (sndWord z)
        let ir := sndWord (sndWord (fstWord (sndWord z)))
        let u := fstWord p
        [isCliqueRow (fstWord u).length (fstWord ir).length (sndWord ir).length
          (sndWord u) ((sndWord p).take (fstWord u).length)]) :=
      (core_comp core_isCliqueRow (core_pair hp hir)).of_eq fun z => by
        simp only [fstWord_pairWord, sndWord_pairWord]
    have hok' := core_ite (core_headBit_of hok) hrowOk (core_const [false])
    exact (core_ite (core_isNil_of hrem) hacc
      (core_pair (core_tailW_of hrem)
        (core_pair hok' (core_pair (core_consBit_of hiW true) (core_append hnW hrowOff))))).of_eq fun z => by
      dsimp only [outerStep]
      cases fstWord (fstWord (sndWord z)) with
      | nil => simp
      | cons _ _ =>
        simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.tail_cons]
        cases fstWord (sndWord (fstWord (sndWord z))) with
        | nil => rfl
        | cons o _ => cases o <;> rfl
  have hnW_p : CorePolyTimeFn (fun p => fstWord (fstWord p)) := core_fst_of core_fst
  have hloopO := core_loopBits_bounded hnW_p
    (core_pair hnW_p (core_pair (core_const [true]) (core_pair (core_const []) (core_const [])))) hstepO
    (fun p acc => ∃ rem ok i row, acc = pairWord rem (pairWord [ok] (pairWord i row)) ∧
      rem.length + i.length = (fstWord (fstWord p)).length ∧
      row.length = i.length * (fstWord (fstWord p)).length)
    8 2
    (fun p => ⟨fstWord (fstWord p), true, [], [], rfl, by simp, by simp⟩)
    (fun p _ acc ⟨rem, ok, i, row, hacc, hlen, hrl⟩ => by
      subst hacc
      have hnl : (fstWord (fstWord p)).length ≤ p.length :=
        (PNP.HeytingRefutationLattice.fstWord_length_le _).trans
          (PNP.HeytingRefutationLattice.fstWord_length_le p)
      have hmul : i.length * (fstWord (fstWord p)).length ≤ p.length * p.length :=
        Nat.mul_le_mul (by omega) hnl
      have hsq : p.length * p.length ≤ (p.length + 1) ^ 2 := by
        rw [sq]; exact Nat.mul_le_mul (by omega) (by omega)
      have h1sq : p.length + 1 ≤ (p.length + 1) ^ 2 := Nat.le_self_pow (by decide) _
      refine ⟨by
        rw [pairWord_length, pairWord_length, pairWord_length, List.length_singleton, hrl]
        omega, ?_⟩
      cases rem with
      | nil => exact ⟨[], ok, i, row, by simp [outerStep], hlen, hrl⟩
      | cons _ rtl =>
        exact ⟨rtl, ok &&
          isCliqueRow (fstWord (fstWord p)).length i.length row.length
            (sndWord (fstWord p)) ((sndWord p).take (fstWord (fstWord p)).length),
          true :: i, fstWord (fstWord p) ++ row,
          by simp [outerStep], by simp at hlen ⊢; omega, by simp [hrl, Nat.add_mul, Nat.add_comm]⟩)
  have hfoldO : ∀ (xs rem : Word) (ok : Bool) (i row : Word) (p : Word),
      xs.length = rem.length →
      row.length = i.length * (fstWord (fstWord p)).length →
      fstWord (sndWord (xs.foldl (fun a c => outerStep c a p)
        (pairWord rem (pairWord [ok] (pairWord i row))))) =
      [ok && (List.range rem.length).all fun k =>
        let ii := i.length + k
        let u := fstWord p
        let n := (fstWord u).length
        isCliqueRow n ii (ii * n) (sndWord u) ((sndWord p).take n)] := by
    intro xs
    induction xs with
    | nil =>
      intro rem ok i row p hlen _
      cases rem with
      | nil => simp
      | cons _ _ => simp at hlen
    | cons c xs ih =>
      intro rem ok i row p hlen hrl
      cases rem with
      | nil => simp at hlen
      | cons b rtl =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
        have hst : outerStep c (pairWord (b :: rtl) (pairWord [ok] (pairWord i row))) p =
            pairWord rtl (pairWord [ok &&
              isCliqueRow (fstWord (fstWord p)).length i.length
                (i.length * (fstWord (fstWord p)).length) (sndWord (fstWord p))
                ((sndWord p).take (fstWord (fstWord p)).length)]
              (pairWord (true :: i) (fstWord (fstWord p) ++ row))) := by
          simp only [outerStep, fstWord_pairWord, sndWord_pairWord, List.isEmpty_cons,
            Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.headD_cons, hrl]
        rw [List.foldl_cons, hst, ih rtl _ (true :: i) (fstWord (fstWord p) ++ row) p hlen
          (by simp [hrl, Nat.add_mul, Nat.add_comm])]
        conv_rhs => rw [List.length_cons, List.range_succ_eq_map, List.all_cons, List.all_map]
        simp only [List.length_cons, Nat.add_zero, Bool.and_assoc, Function.comp_def]
        congr 2
        congr 1
        congr 1
        funext k
        have hadd : i.length + 1 + k = i.length + (k + 1) := by omega
        rw [hadd]
  refine (core_fst_of (core_snd_of hloopO)).of_eq fun p => ?_
  have h := hfoldO (fstWord (fstWord p)) (fstWord (fstWord p)) true [] [] p rfl (by simp)
  simpa [isClique, isCliqueRow, graphHasEdge] using h



/-- Polynomial unary budget `List.replicate (c * (x.length + 1) ^ d) true` is in `CorePolyTimeFn`. -/
theorem core_unary_poly (c d : ℕ) :
    CorePolyTimeFn (fun x : Word => List.replicate (c * (x.length + 1) ^ d) true) := by
  have hpow : ∀ k : ℕ, CorePolyTimeFn (fun x : Word => List.replicate ((x.length + 1) ^ k) true) := by
    intro k; induction k with
    | zero => exact (core_const [true]).of_eq fun _ => by simp
    | succ k ih =>
      exact (core_unaryLenMul ih (core_consBit_of (core_replicate_by_len true core_id) true)).of_eq fun x => by
        simp [pow_succ]
  exact (core_unaryLenMul (core_const (List.replicate c true)) (hpow d)).of_eq fun x => by simp

/-- CNF clauses encoding equivalence `u ↔ v` guarded by clause `g` (i.e., `¬g → (u ↔ v)`). -/
def cnfCondIff (g : CNFClause) (u v : ℕ) : List CNFClause :=
  [(u, false) :: (v, true) :: g, (u, true) :: (v, false) :: g]


/-- Right-prepend encoding of a clause list onto an already-encoded clause-list tail `acc`. -/
def encodeCNFClausesOnto : List CNFClause → Word → Word
  | [], acc => acc
  | c :: rest, acc => true :: pairWord (encodeCNFClause c) (encodeCNFClausesOnto rest acc)

/-- Prepending via `encodeCNFClausesOnto` agrees with `encodeCNFClauses` on appended lists. -/
theorem encodeCNFClausesOnto_eq (cs acc : List CNFClause) :
    encodeCNFClausesOnto cs (encodeCNFClauses acc) = encodeCNFClauses (cs ++ acc) := by
  induction cs with | nil => rfl | cons c rest ih => simp [encodeCNFClausesOnto, encodeCNFClauses, ih]

/-- Associativity of `encodeCNFClausesOnto` with list append. -/
theorem encodeCNFClausesOnto_append (cs1 cs2 : List CNFClause) (acc : Word) :
    encodeCNFClausesOnto (cs1 ++ cs2) acc = encodeCNFClausesOnto cs1 (encodeCNFClausesOnto cs2 acc) := by
  induction cs1 with | nil => rfl | cons c rest ih => simp [encodeCNFClausesOnto, ih]

/-- Length upper bound on an encoded CNF clause whose variable indices are at most `N`. -/
theorem encodeCNFClause_length_le {N : ℕ} {c : CNFClause} (hc : ∀ l ∈ c, l.1 ≤ N) :
    (encodeCNFClause c).length ≤ c.length * (4 * N + 7) := by
  induction c with
  | nil => simp [encodeCNFClause]
  | cons l rest ih =>
    have hl := hc l (by simp); have hr := ih (fun l' hl' => hc l' (by simp [hl']))
    simp only [encodeCNFClause, List.length_cons, pairWord_length, encodeCNFLit_length]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- Length upper bound on prepending a list of bounded-width, bounded-variable CNF clauses. -/
theorem encodeCNFClausesOnto_length_le {N K : ℕ} {cs : List CNFClause} (acc : Word)
    (hcs : ∀ c ∈ cs, c.length ≤ K ∧ ∀ l ∈ c, l.1 ≤ N) :
    (encodeCNFClausesOnto cs acc).length ≤ acc.length + cs.length * (2 * (K * (4 * N + 7)) + 3) := by
  induction cs with
  | nil => simp [encodeCNFClausesOnto]
  | cons c rest ih =>
    obtain ⟨hcl, hcv⟩ := hcs c (by simp)
    have hr := ih (fun c' hc' => hcs c' (by simp [hc']))
    have hcl_len := (encodeCNFClause_length_le hcv).trans (Nat.mul_le_mul_right _ hcl)
    simp only [encodeCNFClausesOnto, List.length_cons, pairWord_length]
    rw [Nat.add_mul, Nat.one_mul]; omega

/-- `CorePolyTimeFn` encoder for a single CNF literal `(f z, b z)`. -/
theorem core_encLit {f : Word → ℕ} {b : Word → Bool}
    (hf : CorePolyTimeFn (fun z => List.replicate (f z) true)) (hb : CorePolyTimeFn (fun z => [b z])) :
    CorePolyTimeFn (fun z => encodeCNFLit (f z, b z)) := core_pair hf hb

/-- `CorePolyTimeFn` prepender for a 1-literal CNF clause. -/
theorem core_encCl1 {v1 : Word → ℕ} {p1 : Word → Bool} {acc : Word → Word}
    (hv1 : CorePolyTimeFn (fun z => List.replicate (v1 z) true)) (hp1 : CorePolyTimeFn (fun z => [p1 z]))
    (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto [[(v1 z, p1 z)]] (acc z)) :=
  core_consBit_of (core_pair (core_consBit_of (core_pair (core_encLit hv1 hp1) (core_const [])) true) hacc) true

/-- `CorePolyTimeFn` prepender for a 2-literal CNF clause. -/
theorem core_encCl2 {v1 v2 : Word → ℕ} {p1 p2 : Word → Bool} {acc : Word → Word}
    (hv1 : CorePolyTimeFn (fun z => List.replicate (v1 z) true)) (hp1 : CorePolyTimeFn (fun z => [p1 z]))
    (hv2 : CorePolyTimeFn (fun z => List.replicate (v2 z) true)) (hp2 : CorePolyTimeFn (fun z => [p2 z]))
    (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto [[(v1 z, p1 z), (v2 z, p2 z)]] (acc z)) :=
  core_consBit_of (core_pair (core_consBit_of (core_pair (core_encLit hv1 hp1)
    (core_consBit_of (core_pair (core_encLit hv2 hp2) (core_const [])) true)) true) hacc) true

/-- `CorePolyTimeFn` prepender for a 3-literal CNF clause. -/
theorem core_encCl3 {v1 v2 v3 : Word → ℕ} {p1 p2 p3 : Word → Bool} {acc : Word → Word}
    (hv1 : CorePolyTimeFn (fun z => List.replicate (v1 z) true)) (hp1 : CorePolyTimeFn (fun z => [p1 z]))
    (hv2 : CorePolyTimeFn (fun z => List.replicate (v2 z) true)) (hp2 : CorePolyTimeFn (fun z => [p2 z]))
    (hv3 : CorePolyTimeFn (fun z => List.replicate (v3 z) true)) (hp3 : CorePolyTimeFn (fun z => [p3 z]))
    (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto [[(v1 z, p1 z), (v2 z, p2 z), (v3 z, p3 z)]] (acc z)) :=
  core_consBit_of (core_pair (core_consBit_of (core_pair (core_encLit hv1 hp1)
    (core_consBit_of (core_pair (core_encLit hv2 hp2)
      (core_consBit_of (core_pair (core_encLit hv3 hp3) (core_const [])) true)) true)) true) hacc) true

/-- `CorePolyTimeFn` prepender for a 4-literal CNF clause. -/
theorem core_encCl4 {v1 v2 v3 v4 : Word → ℕ} {p1 p2 p3 p4 : Word → Bool} {acc : Word → Word}
    (hv1 : CorePolyTimeFn (fun z => List.replicate (v1 z) true)) (hp1 : CorePolyTimeFn (fun z => [p1 z]))
    (hv2 : CorePolyTimeFn (fun z => List.replicate (v2 z) true)) (hp2 : CorePolyTimeFn (fun z => [p2 z]))
    (hv3 : CorePolyTimeFn (fun z => List.replicate (v3 z) true)) (hp3 : CorePolyTimeFn (fun z => [p3 z]))
    (hv4 : CorePolyTimeFn (fun z => List.replicate (v4 z) true)) (hp4 : CorePolyTimeFn (fun z => [p4 z]))
    (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto
      [[(v1 z, p1 z), (v2 z, p2 z), (v3 z, p3 z), (v4 z, p4 z)]] (acc z)) :=
  core_consBit_of (core_pair (core_consBit_of (core_pair (core_encLit hv1 hp1)
    (core_consBit_of (core_pair (core_encLit hv2 hp2)
      (core_consBit_of (core_pair (core_encLit hv3 hp3)
        (core_consBit_of (core_pair (core_encLit hv4 hp4) (core_const [])) true)) true)) true)) true) hacc) true

/-- `CorePolyTimeFn` prepender for unguarded `cnfCondIff` (2 binary clauses). -/
theorem core_encCondIff0 {u v : Word → ℕ} {acc : Word → Word}
    (hu : CorePolyTimeFn (fun z => List.replicate (u z) true))
    (hv : CorePolyTimeFn (fun z => List.replicate (v z) true)) (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto (cnfCondIff [] (u z) (v z)) (acc z)) :=
  core_encCl2 hu (core_const [false]) hv (core_const [true])
    (core_encCl2 hu (core_const [true]) hv (core_const [false]) hacc)

/-- `CorePolyTimeFn` prepender for 1-literal-guarded `cnfCondIff`. -/
theorem core_encCondIff1 {g u v : Word → ℕ} {gp : Word → Bool} {acc : Word → Word}
    (hg : CorePolyTimeFn (fun z => List.replicate (g z) true)) (hgp : CorePolyTimeFn (fun z => [gp z]))
    (hu : CorePolyTimeFn (fun z => List.replicate (u z) true))
    (hv : CorePolyTimeFn (fun z => List.replicate (v z) true)) (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto (cnfCondIff [(g z, gp z)] (u z) (v z)) (acc z)) :=
  core_encCl3 hu (core_const [false]) hv (core_const [true]) hg hgp
    (core_encCl3 hu (core_const [true]) hv (core_const [false]) hg hgp hacc)

/-- `CorePolyTimeFn` prepender for 2-literal-guarded `cnfCondIff`. -/
theorem core_encCondIff2 {g1 g2 u v : Word → ℕ} {p1 p2 : Word → Bool} {acc : Word → Word}
    (hg1 : CorePolyTimeFn (fun z => List.replicate (g1 z) true)) (hp1 : CorePolyTimeFn (fun z => [p1 z]))
    (hg2 : CorePolyTimeFn (fun z => List.replicate (g2 z) true)) (hp2 : CorePolyTimeFn (fun z => [p2 z]))
    (hu : CorePolyTimeFn (fun z => List.replicate (u z) true))
    (hv : CorePolyTimeFn (fun z => List.replicate (v z) true)) (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto
      (cnfCondIff [(g1 z, p1 z), (g2 z, p2 z)] (u z) (v z)) (acc z)) :=
  core_encCl4 hu (core_const [false]) hv (core_const [true]) hg1 hp1 hg2 hp2
    (core_encCl4 hu (core_const [true]) hv (core_const [false]) hg1 hp1 hg2 hp2 hacc)

/-- `CorePolyTimeFn` unary addition on `List.replicate · true`. -/
theorem core_unaryAdd {f g : Word → ℕ} (hf : CorePolyTimeFn (fun z => List.replicate (f z) true))
    (hg : CorePolyTimeFn (fun z => List.replicate (g z) true)) :
    CorePolyTimeFn (fun z => List.replicate (f z + g z) true) :=
  (core_append hf hg).of_eq fun _ => by rw [← List.replicate_add]

/-- `CorePolyTimeFn` unary truncated subtraction on `List.replicate · true`. -/
theorem core_unarySub {f g : Word → ℕ} (hf : CorePolyTimeFn (fun z => List.replicate (f z) true))
    (hg : CorePolyTimeFn (fun z => List.replicate (g z) true)) :
    CorePolyTimeFn (fun z => List.replicate (f z - g z) true) :=
  (core_drop_by_len hf hg).of_eq fun _ => by simp [List.drop_replicate]

/-- `CorePolyTimeFn` strict unary comparison `f z < g z`. -/
theorem core_unaryLt {f g : Word → ℕ} (hf : CorePolyTimeFn (fun z => List.replicate (f z) true))
    (hg : CorePolyTimeFn (fun z => List.replicate (g z) true)) :
    CorePolyTimeFn (fun z => [decide (f z < g z)]) :=
  (core_ite (core_isNil_of (core_drop_by_len hg hf)) (core_const [false]) (core_const [true])).of_eq fun z => by
    simp only [List.length_replicate, List.drop_replicate, List.isEmpty_replicate]
    by_cases h : f z < g z
    · simp [h, show ¬ g z - f z = 0 by omega]
    · simp [h, show g z - f z = 0 by omega]

/-- `CorePolyTimeFn` unary equality test `f z = g z`. -/
theorem core_unaryEq {f g : Word → ℕ} (hf : CorePolyTimeFn (fun z => List.replicate (f z) true))
    (hg : CorePolyTimeFn (fun z => List.replicate (g z) true)) :
    CorePolyTimeFn (fun z => [decide (f z = g z)]) :=
  (core_eq hf hg).of_eq fun z => by
    congr 1; by_cases h : f z = g z
    · simp [h]
    · have hne : List.replicate (f z) true ≠ List.replicate (g z) true := fun heq =>
        h (by simpa using congrArg List.length heq)
      rw [beq_false_of_ne hne, decide_eq_false h]

/-- `CorePolyTimeFn` prepender for a fixed finite list of clause families. -/
theorem core_encConstList {α : Type*} (xs : List α) (step : α → Word → List CNFClause) (acc : Word → Word)
    (hstep : ∀ a ∈ xs, ∀ (g : Word → Word), CorePolyTimeFn g →
      CorePolyTimeFn (fun z => encodeCNFClausesOnto (step a z) (g z)))
    (hacc : CorePolyTimeFn acc) :
    CorePolyTimeFn (fun z => encodeCNFClausesOnto ((xs.map fun a => step a z).flatten) (acc z)) := by
  induction xs with
  | nil => simpa [encodeCNFClausesOnto] using hacc
  | cons a rest ih =>
    have hrest := ih (fun a' ha' => hstep a' (List.mem_cons_of_mem a ha'))
    exact (hstep a List.mem_cons_self _ hrest).of_eq fun _ => by simp [encodeCNFClausesOnto_append]

end PNP.Krentel88

