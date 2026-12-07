/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Density Taxonomy, Concrete Clocked Word Machines, and `P`-Printable / `P`-Rankable Sets

This module lays the concrete computational and combinatorial foundations for formalizing
Juris Hartmanis and Yaacov Yesha, *"Computation times of NP sets of different densities"*,
*Theoretical Computer Science* **34**(1–2):17–32 (1984), `doi:10.1016/0304-3975(84)90111-7`.

## Main Contents

1. **Binary Words, Dyadic Bijection, Prefix-Free Pairing, and Word Lists:**
   - Binary strings `Word := List Bool`, decidable languages `Lang := Word → Bool`, tally words
     `tally n := List.replicate n true`, and the tally predicate `IsTally`.
   - Canonical MSB-first binary encoding `valMSB` / `natToBin` and the exact dyadic bijection
     `dyadic : Word → Nat` / `invDyadic : Nat → Word`, unifying shortlex order (`shortlexLt`),
     exact exponential bounds (`2 ^ w.length ≤ dyadic w + 1 < 2 ^ (w.length + 1)`), and universal
     ranking (`rankOf univLang w = 2 ^ w.length + valMSB w = dyadic w + 1`).
   - Prefix-free pairing (`pairWord`, `fstWord`, `sndWord`), encoded word lists
     (`encodeWordList`, `decodeWordList`), and Cantor pairing (`enc2`, `dec2`) with a unary
     step transition suitable for direct execution on word machines.
2. **Exact Census and Density Taxonomy:**
   - Exact length-`n` and cumulative slices (`sliceEq`, `sliceLe`), exact census functions
     (`censusEq`, `censusLe`, proved equal to the `Finset` cardinality over `Fin n → Bool`),
     and density predicates (`HasDensityBound`, `IsTally`, `IsOneSparse`, `IsLogSparse`,
     `IsSparse`, `IsExpDense`) together with the unconditional inclusion hierarchy.
3. **Concrete Bit-Charged Clocked Word Machine (`WProg` / `evalW`):**
   - Syntactic finite word-machine programs `WProg` with bit-charged elementary unary/binary
     word operations, bounded bit loops (`loopBits`), and step-charged universal simulation
     (`simProg`) over an explicit Gödel numbering (`encodeProg` / `decodeProg`).
   - Exact operational invariants (`evalW_used_le`, `evalW_used_pos`, `evalW_fuel_mono`,
     `evalW_length_le`), variable sanitization (`sanitize`) enabling capture-free subroutine calls
     (`call1`), and compositional evaluation judgments (`EvalTo`, `EvalLoopTo`).
   - Concrete complexity classes (`InDTIME`, `InNTIME`, `InP`, `InNP`, `InE`, `InNE`, `InEXP`,
     `InNEXP`, `RedM`, `PIsomorphic`) with zero abstract wrappers.
4. **Hartmanis–Yesha `P`-Printable and `P`-Rankable Sets:**
   - `IsPPrintable` and `IsPRankable`, together with unconditional constructive proofs of the
     structural lattice:
     - `isPPrintable_implies_isSparse`,
     - `isPPrintable_implies_inP`,
     - `isPPrintable_implies_isPRankable`,
     - `isTally_and_inP_implies_isPPrintable`, and
     - `isPPrintable_implies_redM_tally` (the `P`-isomorphism to a tally set via complement
       unranking is completed in `HY84SparsePPrintabilityAndSharpnessTheorem`).
-/

set_option autoImplicit false

namespace PNP.HY84

/-! ## Section 1: Binary Words, Canonical Binary, Dyadic Bijection, Pairing, and Lists -/

/-- A binary word over `{false, true}` (representing `{0, 1}`). -/
abbrev Word := List Bool

/-- A decidable language over `{0, 1}^*`, represented by its Boolean characteristic function. -/
abbrev Lang := Word → Bool

/-- Complement of a language over `{0, 1}^*`. -/
def complLang (L : Lang) : Lang := fun w => !L w

/-- The unary (tally) word `1^n` of length `n`. -/
def tally (n : Nat) : Word := List.replicate n true

/-- Executable predicate testing whether every bit of `w` is `true`. -/
def isTallyWord (w : Word) : Bool := w.all id

/-- A language is a tally language when every accepted word lies in `1^*`. -/
def IsTally (L : Lang) : Prop := ∀ w : Word, L w = true → isTallyWord w = true

/-- The length of `tally n` is `n`. -/
@[simp] theorem tally_length (n : Nat) : (tally n).length = n := List.length_replicate

/-- Every bit of `tally n` is `true`. -/
@[simp] theorem isTallyWord_tally (n : Nat) : isTallyWord (tally n) = true := by
  simp [isTallyWord, tally]

/-- A word satisfying `isTallyWord w = true` equals `tally w.length`. -/
theorem eq_tally_of_isTallyWord {w : Word} (h : isTallyWord w = true) : w = tally w.length := by
  have hall : ∀ b ∈ w, b = true := by simpa [isTallyWord] using h
  apply List.ext_getElem
  · simp [tally]
  · intro i h1 h2
    simp only [tally, List.getElem_replicate]
    exact hall w[i] (List.getElem_mem h1)

/-- `tally` is injective. -/
theorem tally_injective : Function.Injective tally := by
  intro a b h
  have := congrArg List.length h
  simpa [tally] using this

/-- MSB-first natural value of a binary word (`[] ↦ 0`). -/
def valMSB : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) * 2 ^ bs.length + valMSB bs

/-- Evaluation of `valMSB` on `[]`. -/
@[simp] theorem valMSB_nil : valMSB [] = 0 := rfl

/-- Evaluation of `valMSB` on `b :: bs`. -/
@[simp] theorem valMSB_cons (b : Bool) (bs : Word) :
    valMSB (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + valMSB bs := rfl

/-- `valMSB w` is strictly below `2 ^ w.length`. -/
theorem valMSB_lt_two_pow (w : Word) : valMSB w < 2 ^ w.length := by
  induction w with
  | nil => simp
  | cons b bs ih =>
    simp only [valMSB_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Value of appending a single bit at the least-significant end. -/
theorem valMSB_append_singleton (w : Word) (b : Bool) :
    valMSB (w ++ [b]) = 2 * valMSB w + (if b then 1 else 0) := by
  induction w with
  | nil => cases b <;> simp [valMSB]
  | cons a ws ih =>
    simp only [List.cons_append, valMSB_cons, List.length_append, List.length_singleton, ih,
      pow_succ]
    cases a <;> cases b <;> simp <;> omega

/-- Value of concatenating two words in MSB-first order. -/
theorem valMSB_append (u v : Word) :
    valMSB (u ++ v) = valMSB u * 2 ^ v.length + valMSB v := by
  induction u with
  | nil => simp
  | cons b us ih =>
    simp only [List.cons_append, valMSB_cons, List.length_append, ih, pow_add]
    cases b with
    | false => simp
    | true => simp; ring

/-- Canonical MSB-first binary representation of a natural number (`0 ↦ []`; positive numbers
start with `true`). -/
def natToBin (n : Nat) : Word :=
  if n = 0 then [] else natToBin (n / 2) ++ [n % 2 == 1]
termination_by n
decreasing_by omega

/-- `natToBin 0 = []`. -/
@[simp] theorem natToBin_zero : natToBin 0 = [] := by
  rw [natToBin]; simp

/-- Unfolding `natToBin n` for `n ≠ 0`. -/
theorem natToBin_of_ne_zero {n : Nat} (hn : n ≠ 0) :
    natToBin n = natToBin (n / 2) ++ [n % 2 == 1] := by
  rw [natToBin]; simp [hn]

/-- `valMSB (natToBin n) = n` for every natural number `n`. -/
@[simp] theorem valMSB_natToBin (n : Nat) : valMSB (natToBin n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [natToBin_of_ne_zero hn, valMSB_append_singleton, ih (n / 2) (by omega)]
      by_cases hmod : n % 2 = 1
      · simp [hmod]; omega
      · have hmod0 : n % 2 = 0 := by omega
        simp [hmod0]; omega

/-- Predicate asserting that a word has no leading `false` bit (so it is a canonical binary
representation). -/
def IsCanonicalBin : Word → Prop
  | [] => True
  | true :: _ => True
  | false :: _ => False

/-- `natToBin n` is always canonical (no leading `false`). -/
theorem isCanonicalBin_natToBin (n : Nat) : IsCanonicalBin (natToBin n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · subst hn; simp [IsCanonicalBin]
    · rw [natToBin_of_ne_zero hn]
      by_cases hdiv : n / 2 = 0
      · have h1 : n = 1 := by omega
        subst h1; simp [IsCanonicalBin]
      · have hc := ih (n / 2) (by omega)
        cases hnb : natToBin (n / 2) with
        | nil =>
          have := valMSB_natToBin (n / 2)
          rw [hnb] at this; simp at this; omega
        | cons b bs =>
          rw [hnb] at hc
          cases b with
          | true => simp [IsCanonicalBin]
          | false => exact False.elim hc

/-- `natToBin (valMSB w) = w` for every canonical binary word `w`. -/
theorem natToBin_valMSB_of_canonical {w : Word} (hc : IsCanonicalBin w) :
    natToBin (valMSB w) = w := by
  suffices ∀ n (w : Word), w.length = n → IsCanonicalBin w → natToBin (valMSB w) = w from
    this w.length w rfl hc
  intro n
  induction n with
  | zero =>
    intro w hw _; cases w with
    | nil => simp
    | cons _ _ => simp at hw
  | succ n ih =>
    intro w hw hc
    rcases List.eq_nil_or_concat w with rfl | ⟨u, b, rfl⟩
    · simp at hw
    · rw [List.concat_eq_append] at hw hc ⊢
      have hu_len : u.length = n := by simpa using hw
      cases u with
      | nil =>
        cases b with
        | false => exact False.elim hc
        | true =>
          simp only [List.nil_append, valMSB_cons, List.length_nil, pow_zero, ↓reduceIte,
            Nat.one_mul, valMSB_nil, Nat.add_zero]
          rw [natToBin_of_ne_zero (by omega)]
          simp
      | cons a us =>
        have ha : a = true := by cases a <;> first | rfl | exact False.elim hc
        subst ha
        have hpos : valMSB ((true :: us) ++ [b]) ≠ 0 := by
          rw [valMSB_append_singleton]
          have : 0 < valMSB (true :: us) := by
            simp only [valMSB_cons, ↓reduceIte, Nat.one_mul]
            have := Nat.two_pow_pos us.length; omega
          omega
        rw [natToBin_of_ne_zero hpos, valMSB_append_singleton]
        have hdiv : (2 * valMSB (true :: us) + if b then 1 else 0) / 2 = valMSB (true :: us) := by
          cases b <;> (simp; try omega)
        have hmod : ((2 * valMSB (true :: us) + if b then 1 else 0) % 2 == 1) = b := by
          cases b <;> simp
        rw [hdiv, hmod, ih (true :: us) hu_len trivial]

/-- Fundamental identity: `natToBin (2 ^ w.length + valMSB w) = true :: w` for every word `w`. -/
@[simp] theorem natToBin_two_pow_add_valMSB (w : Word) :
    natToBin (2 ^ w.length + valMSB w) = true :: w := by
  have h := natToBin_valMSB_of_canonical (w := true :: w) trivial
  simpa [valMSB_cons] using h

/-- Length bound: if `n < 2 ^ k`, then `(natToBin n).length ≤ k`. -/
theorem natToBin_length_le_of_lt_pow {n k : Nat} (h : n < 2 ^ k) :
    (natToBin n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    subst hn; simp
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp
    · rw [natToBin_of_ne_zero hn, List.length_append, List.length_singleton]
      have hdiv : n / 2 < 2 ^ k := by rw [pow_succ] at h; omega
      have := ih hdiv
      omega

/-- Exact lower bound on canonical binary value: `2 ^ (w.length - 1) ≤ valMSB w` for nonempty
canonical `w`. -/
theorem two_pow_le_valMSB_of_canonical {w : Word} (hc : IsCanonicalBin w) (hne : w ≠ []) :
    2 ^ (w.length - 1) ≤ valMSB w := by
  cases w with
  | nil => exact absurd rfl hne
  | cons b bs =>
    cases b with
    | false => exact False.elim hc
    | true => simp [valMSB_cons]

/-- Length of `natToBin n` is at most `n`. -/
theorem natToBin_length_le_self (n : Nat) : (natToBin n).length ≤ n := by
  apply natToBin_length_le_of_lt_pow
  exact Nat.lt_two_pow_self

/-- For `n > 0`, `(natToBin n).length = Nat.log 2 n + 1`. -/
theorem natToBin_length_eq_log_succ {n : Nat} (hn : 0 < n) :
    (natToBin n).length = Nat.log 2 n + 1 := by
  have hne : natToBin n ≠ [] := by
    intro h
    have := valMSB_natToBin n
    rw [h] at this; simp at this; omega
  have hlo : 2 ^ ((natToBin n).length - 1) ≤ n := by
    have := two_pow_le_valMSB_of_canonical (isCanonicalBin_natToBin n) hne
    simpa [valMSB_natToBin] using this
  have hhi : n < 2 ^ (natToBin n).length := by
    have := valMSB_lt_two_pow (natToBin n)
    simpa [valMSB_natToBin] using this
  have hpos : 1 ≤ (natToBin n).length := List.length_pos_of_ne_nil hne
  have hlog_ge : (natToBin n).length - 1 ≤ Nat.log 2 n :=
    Nat.le_log_of_pow_le (by omega) hlo
  have hlog_lt : Nat.log 2 n < (natToBin n).length :=
    Nat.log_lt_of_lt_pow (by omega) hhi
  omega

/-- Exact bijective dyadic encoding `Word → Nat`: `dyadic w = 2 ^ w.length + valMSB w - 1`. -/
def dyadic (w : Word) : Nat := 2 ^ w.length + valMSB w - 1

/-- Exact inverse dyadic decoding `Nat → Word`: drops the leading `true` of `natToBin (m + 1)`. -/
def invDyadic (m : Nat) : Word := (natToBin (m + 1)).tail

/-- `dyadic w + 1 = 2 ^ w.length + valMSB w`. -/
@[simp] theorem dyadic_add_one (w : Word) : dyadic w + 1 = 2 ^ w.length + valMSB w := by
  have hpos : 1 ≤ 2 ^ w.length := Nat.one_le_two_pow
  simp only [dyadic]; omega

/-- `natToBin (dyadic w + 1) = true :: w`. -/
@[simp] theorem natToBin_dyadic_add_one (w : Word) : natToBin (dyadic w + 1) = true :: w := by
  rw [dyadic_add_one, natToBin_two_pow_add_valMSB]

/-- `invDyadic (dyadic w) = w`. -/
@[simp] theorem invDyadic_dyadic (w : Word) : invDyadic (dyadic w) = w := by
  simp [invDyadic]

/-- `dyadic (invDyadic m) = m`. -/
@[simp] theorem dyadic_invDyadic (m : Nat) : dyadic (invDyadic m) = m := by
  have hne : natToBin (m + 1) ≠ [] := by
    intro h
    have := valMSB_natToBin (m + 1)
    rw [h] at this; simp at this
  have hc := isCanonicalBin_natToBin (m + 1)
  cases hnb : natToBin (m + 1) with
  | nil => exact absurd hnb hne
  | cons b bs =>
    rw [hnb] at hc
    cases b with
    | false => exact False.elim hc
    | true =>
      have hval := valMSB_natToBin (m + 1)
      rw [hnb, valMSB_cons] at hval
      simp only [invDyadic, hnb, List.tail_cons, dyadic]
      simp at hval
      omega

/-- `dyadic` is injective. -/
theorem dyadic_injective : Function.Injective dyadic := by
  intro a b h
  have := congrArg invDyadic h
  simpa using this

/-- `invDyadic` is injective. -/
theorem invDyadic_injective : Function.Injective invDyadic := by
  intro a b h
  have := congrArg dyadic h
  simpa using this

/-- Exact exponential range of `dyadic w + 1`. -/
theorem dyadic_bounds (w : Word) :
    2 ^ w.length ≤ dyadic w + 1 ∧ dyadic w + 1 < 2 ^ (w.length + 1) := by
  rw [dyadic_add_one]
  have hlt := valMSB_lt_two_pow w
  rw [pow_succ]
  omega

/-- Exact length of `w` in terms of `dyadic w`: `w.length = Nat.log 2 (dyadic w + 1)`. -/
theorem length_eq_log_dyadic (w : Word) : w.length = Nat.log 2 (dyadic w + 1) := by
  have hb := dyadic_bounds w
  have h1 : w.length ≤ Nat.log 2 (dyadic w + 1) :=
    Nat.le_log_of_pow_le (by omega) hb.1
  have h2 : Nat.log 2 (dyadic w + 1) < w.length + 1 :=
    Nat.log_lt_of_lt_pow (by omega) hb.2
  omega

/-- Exact length of `invDyadic m`: `(invDyadic m).length = Nat.log 2 (m + 1)`. -/
theorem invDyadic_length (m : Nat) : (invDyadic m).length = Nat.log 2 (m + 1) := by
  have h := length_eq_log_dyadic (invDyadic m)
  simpa using h

/-- `(invDyadic m).length ≤ m`. -/
theorem invDyadic_length_le (m : Nat) : (invDyadic m).length ≤ m := by
  rw [invDyadic_length]
  have : Nat.log 2 (m + 1) < m + 1 :=
    Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
  omega

/-- Strict shortlex order on binary words, equivalently `dyadic u < dyadic v`. -/
def shortlexLt (u v : Word) : Prop := dyadic u < dyadic v

/-- Executable Boolean test for strict shortlex order. -/
def shortlexLtBool (u v : Word) : Bool := decide (dyadic u < dyadic v)

/-- Executable Boolean test for weak shortlex order (`u ≤ v`). -/
def shortlexLeBool (u v : Word) : Bool := decide (dyadic u ≤ dyadic v)

/-- `shortlexLtBool u v = true ↔ shortlexLt u v`. -/
@[simp] theorem shortlexLtBool_eq_true (u v : Word) :
    shortlexLtBool u v = true ↔ shortlexLt u v := by
  simp [shortlexLtBool, shortlexLt]

/-- `shortlexLeBool u v = true ↔ dyadic u ≤ dyadic v`. -/
@[simp] theorem shortlexLeBool_eq_true (u v : Word) :
    shortlexLeBool u v = true ↔ dyadic u ≤ dyadic v := by
  simp [shortlexLeBool]

/-- Shortlex order agrees with length comparison, breaking ties by `valMSB`. -/
theorem shortlexLt_iff_len_or_valMSB (u v : Word) :
    shortlexLt u v ↔ u.length < v.length ∨ (u.length = v.length ∧ valMSB u < valMSB v) := by
  unfold shortlexLt
  have hu := dyadic_bounds u
  have hv := dyadic_bounds v
  constructor
  · intro h
    by_cases hlen : u.length < v.length
    · exact Or.inl hlen
    · by_cases heq : u.length = v.length
      · right; refine ⟨heq, ?_⟩
        have h1 : dyadic u + 1 < dyadic v + 1 := by omega
        rw [dyadic_add_one, dyadic_add_one, heq] at h1
        omega
      · exfalso
        have hgt : v.length + 1 ≤ u.length := by omega
        have hpow : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) hgt
        omega
  · intro h
    rcases h with hlt | ⟨heq, hval⟩
    · have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    · have h1 : dyadic u + 1 < dyadic v + 1 := by
        rw [dyadic_add_one, dyadic_add_one, heq]; omega
      omega

/-- Prefix-free pairing of two binary words: `1^{|x|} 0 x y`. -/
def pairWord (x y : Word) : Word := tally x.length ++ [false] ++ x ++ y

/-- Length of `pairWord x y` is `2 * x.length + y.length + 1`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord, tally]; omega

/-- Parse leading `1^k 0` prefix, returning `(k, rest)`. -/
def parsePrefixLen : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
    match parsePrefixLen rest with
    | none => none
    | some (k, rem) => some (k + 1, rem)

/-- Parsing `tally k ++ [false] ++ rest` returns `some (k, rest)`. -/
theorem parsePrefixLen_tally_false (k : Nat) (rest : Word) :
    parsePrefixLen (tally k ++ [false] ++ rest) = some (k, rest) := by
  induction k with
  | zero => simp [tally, parsePrefixLen]
  | succ k ih =>
    simp only [tally, List.replicate_succ, List.cons_append, parsePrefixLen]
    rw [show List.replicate k true ++ [false] ++ rest = tally k ++ [false] ++ rest from rfl, ih]

/-- Unpair a prefix-free encoded pair `pairWord x y`. -/
def unpairWord (w : Word) : Option (Word × Word) :=
  match parsePrefixLen w with
  | none => none
  | some (k, rem) =>
    if k ≤ rem.length then some (rem.take k, rem.drop k) else none

/-- `unpairWord (pairWord x y) = some (x, y)`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc (tally x.length ++ [false]) x y, parsePrefixLen_tally_false]
  simp

/-- First component of `unpairWord`, defaulting to `[]`. -/
def fstWord (w : Word) : Word := ((unpairWord w).map Prod.fst).getD []

/-- Second component of `unpairWord`, defaulting to `[]`. -/
def sndWord (w : Word) : Word := ((unpairWord w).map Prod.snd).getD []

/-- `fstWord (pairWord x y) = x`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord (pairWord x y) = y`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `parsePrefixLen` returns a remainder strictly shorter than the input. -/
theorem parsePrefixLen_rem_length_lt {w : Word} {k : Nat} {rem : Word}
    (h : parsePrefixLen w = some (k, rem)) : rem.length < w.length := by
  induction w generalizing k rem with
  | nil => simp [parsePrefixLen] at h
  | cons b bs ih =>
    cases b with
    | false =>
      simp [parsePrefixLen] at h
      rcases h with ⟨rfl, rfl⟩
      simp
    | true =>
      simp only [parsePrefixLen] at h
      cases h1 : parsePrefixLen bs with
      | none => simp [h1] at h
      | some p =>
        rcases p with ⟨k', rem'⟩
        simp [h1] at h
        rcases h with ⟨rfl, rfl⟩
        have := ih h1
        simp; omega

/-- `(fstWord w).length ≤ w.length`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord unpairWord
  cases h : parsePrefixLen w with
  | none => simp
  | some p =>
    rcases p with ⟨k, rem⟩
    have hlt := parsePrefixLen_rem_length_lt h
    by_cases hk : k ≤ rem.length
    · simp [hk]; omega
    · simp [hk]

/-- `(sndWord w).length ≤ w.length`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord unpairWord
  cases h : parsePrefixLen w with
  | none => simp
  | some p =>
    rcases p with ⟨k, rem⟩
    have hlt := parsePrefixLen_rem_length_lt h
    by_cases hk : k ≤ rem.length
    · simp [hk]; omega
    · simp [hk]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {x₁ y₁ x₂ y₂ : Word}
    (h : pairWord x₁ y₁ = pairWord x₂ y₂) : x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg fstWord h
  have h2 := congrArg sndWord h
  simp at h1 h2
  exact ⟨h1, h2⟩

/-- Prefix-free encoding of a list of binary words as a single binary word. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Decode an encoded word list with explicit structural fuel. -/
def decodeWordListAux : Nat → Word → Option (List Word)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, w =>
    match unpairWord w with
    | none => none
    | some (hd, tl) =>
      match decodeWordListAux fuel tl with
      | none => none
      | some rest => some (hd :: rest)

/-- Decode an encoded word list. -/
def decodeWordList (w : Word) : Option (List Word) := decodeWordListAux w.length w

/-- `(encodeWordList ws).length` is at least `ws.length`. -/
theorem length_le_encodeWordList_length (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    omega

/-- Upper bound on `(encodeWordList ws).length` when every element has length at most `m`. -/
theorem encodeWordList_length_le {ws : List Word} {m : Nat} (hm : ∀ w ∈ ws, w.length ≤ m) :
    (encodeWordList ws).length ≤ ws.length * (2 * m + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    have hw : w.length ≤ m := hm w (List.mem_cons.mpr (Or.inl rfl))
    have hws := ih (fun u hu => hm u (List.mem_cons.mpr (Or.inr hu)))
    have hmul : (ws.length + 1) * (2 * m + 1) = ws.length * (2 * m + 1) + (2 * m + 1) := by ring
    omega

/-- Exact round-trip decoding of `encodeWordList`. -/
theorem decodeWordListAux_encodeWordList (ws : List Word) (fuel : Nat)
    (hf : ws.length ≤ fuel) : decodeWordListAux fuel (encodeWordList ws) = some ws := by
  induction ws generalizing fuel with
  | nil => simp [encodeWordList, decodeWordListAux]
  | cons w ws ih =>
    cases fuel with
    | zero => simp at hf
    | succ fuel =>
      have hne : encodeWordList (w :: ws) ≠ [] := by
        intro h
        have hlen := congrArg List.length h
        simp [encodeWordList] at hlen
      cases hcons : encodeWordList (w :: ws) with
      | nil => exact absurd hcons hne
      | cons b bs =>
        simp only [decodeWordListAux]
        rw [← hcons]
        simp only [encodeWordList, unpairWord_pairWord]
        rw [ih fuel (by simp at hf; omega)]

/-- `decodeWordList (encodeWordList ws) = some ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = some ws :=
  decodeWordListAux_encodeWordList ws _ (length_le_encodeWordList_length ws)

/-- `encodeWordList` is injective. -/
theorem encodeWordList_injective : Function.Injective encodeWordList := by
  intro a b h
  have := congrArg decodeWordList h
  simpa using this

/-- Cantor pairing `enc2 a b = (a + b) * (a + b + 1) / 2 + b`. -/
def enc2 (a b : Nat) : Nat := (a + b) * (a + b + 1) / 2 + b

/-- Single unary-friendly step for Cantor unpairing: `(0, b) ↦ (b + 1, 0)`,
`(a + 1, b) ↦ (a, b + 1)`. -/
def dec2Step : Nat × Nat → Nat × Nat
  | (0, b) => (b + 1, 0)
  | (a + 1, b) => (a, b + 1)

/-- Cantor unpairing by iterating `dec2Step` `m` times from `(0, 0)`. -/
def dec2 : Nat → Nat × Nat
  | 0 => (0, 0)
  | m + 1 => dec2Step (dec2 m)

/-- `enc2` advances by `+ 1` under `dec2Step`. -/
theorem enc2_dec2Step (p : Nat × Nat) : enc2 (dec2Step p).1 (dec2Step p).2 = enc2 p.1 p.2 + 1 := by
  rcases p with ⟨a, b⟩
  cases a with
  | zero =>
    simp only [dec2Step, enc2, Nat.add_zero, Nat.zero_add]
    have h : (b + 1) * (b + 2) = b * (b + 1) + 2 * (b + 1) := by ring
    rw [h]
    have h2 : (b * (b + 1) + 2 * (b + 1)) / 2 = b * (b + 1) / 2 + (b + 1) := by omega
    omega
  | succ a =>
    simp only [dec2Step, enc2]
    have h : a + (b + 1) = a + 1 + b := by omega
    rw [h]
    omega

/-- `enc2 (dec2 m).1 (dec2 m).2 = m`. -/
@[simp] theorem enc2_dec2 (m : Nat) : enc2 (dec2 m).1 (dec2 m).2 = m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [dec2, enc2_dec2Step, ih]

/-- `dec2 (enc2 a b) = (a, b)`. -/
@[simp] theorem dec2_enc2 (a b : Nat) : dec2 (enc2 a b) = (a, b) := by
  suffices ∀ s a b, a + b = s → dec2 (enc2 a b) = (a, b) from this (a + b) a b rfl
  intro s
  induction s with
  | zero =>
    intro a b h
    have ha : a = 0 := by omega
    have hb : b = 0 := by omega
    subst ha; subst hb; rfl
  | succ s ih =>
    intro a b h
    induction b generalizing a with
    | zero =>
      have ha : a = s + 1 := by omega
      subst ha
      have heq : enc2 (s + 1) 0 = enc2 0 s + 1 := by
        have := enc2_dec2Step (0, s)
        simpa [dec2Step] using this
      rw [heq, dec2, ih 0 s (by omega)]
      rfl
    | succ b ihb =>
      have heq : enc2 a (b + 1) = enc2 (a + 1) b + 1 := by
        have := enc2_dec2Step (a + 1, b)
        simpa [dec2Step] using this
      rw [heq, dec2, ihb (a + 1) (by omega)]
      rfl

/-- `enc2` is injective. -/
theorem enc2_injective {a₁ b₁ a₂ b₂ : Nat} (h : enc2 a₁ b₁ = enc2 a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have := congrArg dec2 h
  simpa using this

/-- First component of `dec2 m` is at most `m`. -/
theorem dec2_fst_le (m : Nat) : (dec2 m).1 ≤ m := by
  have h := enc2_dec2 m
  unfold enc2 at h
  have : (dec2 m).1 ≤ ((dec2 m).1 + (dec2 m).2) * ((dec2 m).1 + (dec2 m).2 + 1) / 2 := by
    set s := (dec2 m).1 + (dec2 m).2
    have h1 : 2 * s ≤ s * (s + 1) := by
      cases s with
      | zero => simp
      | succ k => nlinarith
    omega
  omega

/-- Second component of `dec2 m` is at most `m`. -/
theorem dec2_snd_le (m : Nat) : (dec2 m).2 ≤ m := by
  have h := enc2_dec2 m
  unfold enc2 at h
  omega

/-- Quadratic upper bound on `enc2 a b`. -/
theorem enc2_le (a b : Nat) : enc2 a b ≤ (a + b + 1) ^ 2 := by
  unfold enc2
  have h1 : (a + b) * (a + b + 1) / 2 ≤ (a + b) * (a + b + 1) := Nat.div_le_self _ _
  nlinarith

/-- Four-tuple polynomial encoding `enc4 n c i j := enc2 (enc2 n c) (enc2 i j)`. -/
def enc4 (n c i j : Nat) : Nat := enc2 (enc2 n c) (enc2 i j)

/-- Four-tuple decoding inverse to `enc4`. -/
def dec4 (m : Nat) : (Nat × Nat) × (Nat × Nat) :=
  let p := dec2 m
  (dec2 p.1, dec2 p.2)

/-- `dec4 (enc4 n c i j) = ((n, c), (i, j))`. -/
@[simp] theorem dec4_enc4 (n c i j : Nat) : dec4 (enc4 n c i j) = ((n, c), (i, j)) := by
  simp [dec4, enc4]

/-- `enc4` is injective. -/
theorem enc4_injective {n₁ c₁ i₁ j₁ n₂ c₂ i₂ j₂ : Nat}
    (h : enc4 n₁ c₁ i₁ j₁ = enc4 n₂ c₂ i₂ j₂) :
    n₁ = n₂ ∧ c₁ = c₂ ∧ i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 := congrArg dec4 h
  simp only [dec4_enc4, Prod.mk.injEq] at h1
  exact ⟨h1.1.1, h1.1.2, h1.2.1, h1.2.2⟩

/-! ## Section 2: Exact Slices, Census Functions, and Density Taxonomy -/

/-- Exact shortlex-sorted list of all `2 ^ n` binary words of length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- `(allWords n).length = 2 ^ n`. -/
@[simp] theorem allWords_length (n : Nat) : (allWords n).length = 2 ^ n := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords, List.length_append, List.length_map, ih, pow_succ]
    omega

/-- `w ∈ allWords n ↔ w.length = n`. -/
@[simp] theorem mem_allWords (n : Nat) (w : Word) : w ∈ allWords n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    cases w <;> simp [allWords]
  | succ n ih =>
    cases w with
    | nil => simp [allWords]
    | cons b bs =>
      cases b <;> simp [allWords, ih]

/-- `allWords n` is pairwise strictly increasing in `shortlexLt`. -/
theorem allWords_pairwise_shortlexLt (n : Nat) : (allWords n).Pairwise shortlexLt := by
  induction n with
  | zero => simp [allWords]
  | succ n ih =>
    simp only [allWords, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine ih.imp (fun {u v} huv => ?_)
      rw [shortlexLt_iff_len_or_valMSB] at huv ⊢
      rcases huv with hlen | ⟨heq, hval⟩
      · exact Or.inl (by simp [hlen])
      · exact Or.inr ⟨by simp [heq], by simp [valMSB_cons, hval]⟩
    · rw [List.pairwise_map]
      refine ih.imp (fun {u v} huv => ?_)
      rw [shortlexLt_iff_len_or_valMSB] at huv ⊢
      rcases huv with hlen | ⟨heq, hval⟩
      · exact Or.inl (by simp [hlen])
      · exact Or.inr ⟨by simp [heq], by simp [valMSB_cons, heq, hval]⟩
    · intro a ha b hb
      rcases List.mem_map.mp ha with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hb with ⟨v, hv, rfl⟩
      have hu' := (mem_allWords n u).mp hu
      have hv' := (mem_allWords n v).mp hv
      rw [shortlexLt_iff_len_or_valMSB]
      right
      refine ⟨by simp [hu', hv'], ?_⟩
      simp only [valMSB_cons, hu', hv', Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
        Nat.one_mul]
      have := valMSB_lt_two_pow u
      rw [hu'] at this
      omega

/-- `allWords n` has no duplicate elements. -/
theorem allWords_nodup (n : Nat) : (allWords n).Nodup :=
  (allWords_pairwise_shortlexLt n).imp (fun h heq => by rw [heq] at h; exact Nat.lt_irrefl _ h)

/-- Exact shortlex-sorted list of all binary words of length at most `n`. -/
def allWordsLe : Nat → List Word
  | 0 => allWords 0
  | n + 1 => allWordsLe n ++ allWords (n + 1)

/-- `w ∈ allWordsLe n ↔ w.length ≤ n`. -/
@[simp] theorem mem_allWordsLe (n : Nat) (w : Word) : w ∈ allWordsLe n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [allWordsLe]
  | succ n ih =>
    simp only [allWordsLe, List.mem_append, ih, mem_allWords]
    omega

/-- `allWordsLe n` is pairwise strictly increasing in `shortlexLt`. -/
theorem allWordsLe_pairwise_shortlexLt (n : Nat) : (allWordsLe n).Pairwise shortlexLt := by
  induction n with
  | zero => exact allWords_pairwise_shortlexLt 0
  | succ n ih =>
    simp only [allWordsLe, List.pairwise_append]
    refine ⟨ih, allWords_pairwise_shortlexLt (n + 1), ?_⟩
    intro a ha b hb
    have ha' := (mem_allWordsLe n a).mp ha
    have hb' := (mem_allWords (n + 1) b).mp hb
    rw [shortlexLt_iff_len_or_valMSB]
    exact Or.inl (by omega)

/-- `allWordsLe n` has no duplicate elements. -/
theorem allWordsLe_nodup (n : Nat) : (allWordsLe n).Nodup :=
  (allWordsLe_pairwise_shortlexLt n).imp (fun h heq => by rw [heq] at h; exact Nat.lt_irrefl _ h)

/-- Length of `allWordsLe n` is `2 ^ (n + 1) - 1`. -/
theorem allWordsLe_length (n : Nat) : (allWordsLe n).length = 2 ^ (n + 1) - 1 := by
  induction n with
  | zero => simp [allWordsLe]
  | succ n ih =>
    simp only [allWordsLe, List.length_append, ih, allWords_length]
    have h1 : 1 ≤ 2 ^ (n + 1) := Nat.one_le_two_pow
    rw [pow_succ (2 : Nat) (n + 1)]
    omega

/-- Exact shortlex-sorted list of all words in `S` of length `n`. -/
def sliceEq (S : Lang) (n : Nat) : List Word := (allWords n).filter S

/-- Exact shortlex-sorted list of all words in `S` of length at most `n`. -/
def sliceLe (S : Lang) (n : Nat) : List Word := (allWordsLe n).filter S

/-- `w ∈ sliceEq S n ↔ w.length = n ∧ S w = true`. -/
@[simp] theorem mem_sliceEq (S : Lang) (n : Nat) (w : Word) :
    w ∈ sliceEq S n ↔ w.length = n ∧ S w = true := by
  simp [sliceEq]

/-- `w ∈ sliceLe S n ↔ w.length ≤ n ∧ S w = true`. -/
@[simp] theorem mem_sliceLe (S : Lang) (n : Nat) (w : Word) :
    w ∈ sliceLe S n ↔ w.length ≤ n ∧ S w = true := by
  simp [sliceLe]

/-- `sliceEq S n` is pairwise strictly increasing in `shortlexLt`. -/
theorem sliceEq_pairwise_shortlexLt (S : Lang) (n : Nat) :
    (sliceEq S n).Pairwise shortlexLt :=
  (allWords_pairwise_shortlexLt n).filter _

/-- `sliceLe S n` is pairwise strictly increasing in `shortlexLt`. -/
theorem sliceLe_pairwise_shortlexLt (S : Lang) (n : Nat) :
    (sliceLe S n).Pairwise shortlexLt :=
  (allWordsLe_pairwise_shortlexLt n).filter _

/-- `sliceEq S n` has no duplicates. -/
theorem sliceEq_nodup (S : Lang) (n : Nat) : (sliceEq S n).Nodup :=
  (allWords_nodup n).filter _

/-- `sliceLe S n` has no duplicates. -/
theorem sliceLe_nodup (S : Lang) (n : Nat) : (sliceLe S n).Nodup :=
  (allWordsLe_nodup n).filter _

/-- Recursive decomposition `sliceLe S (n + 1) = sliceLe S n ++ sliceEq S (n + 1)`. -/
theorem sliceLe_succ (S : Lang) (n : Nat) :
    sliceLe S (n + 1) = sliceLe S n ++ sliceEq S (n + 1) := by
  simp [sliceLe, sliceEq, allWordsLe, List.filter_append]

/-- Two pairwise strictly shortlex-sorted lists with the same membership are identical. -/
theorem eq_of_pairwise_shortlexLt_of_mem_iff {l₁ l₂ : List Word}
    (h₁ : l₁.Pairwise shortlexLt) (h₂ : l₂.Pairwise shortlexLt)
    (hmem : ∀ w, w ∈ l₁ ↔ w ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs =>
      have := (hmem b).mpr (List.mem_cons.mpr (Or.inl rfl))
      simp at this
  | cons a as ih =>
    cases l₂ with
    | nil =>
      have := (hmem a).mp (List.mem_cons.mpr (Or.inl rfl))
      simp at this
    | cons b bs =>
      rw [List.pairwise_cons] at h₁ h₂
      have hab : a = b := by
        have ha_in : a ∈ b :: bs := (hmem a).mp (List.mem_cons.mpr (Or.inl rfl))
        have hb_in : b ∈ a :: as := (hmem b).mpr (List.mem_cons.mpr (Or.inl rfl))
        rcases List.mem_cons.mp ha_in with rfl | ha_bs
        · rfl
        · rcases List.mem_cons.mp hb_in with rfl | hb_as
          · rfl
          · have hlt1 : dyadic a < dyadic b := h₁.1 b hb_as
            have hlt2 : dyadic b < dyadic a := h₂.1 a ha_bs
            omega
      subst hab
      congr 1
      apply ih h₁.2 h₂.2
      intro w
      constructor
      · intro hw
        have h1 : w ∈ a :: bs := (hmem w).mp (List.mem_cons.mpr (Or.inr hw))
        rcases List.mem_cons.mp h1 with rfl | hw'
        · exfalso
          exact Nat.lt_irrefl _ (h₁.1 w hw)
        · exact hw'
      · intro hw
        have h2 : w ∈ a :: as := (hmem w).mpr (List.mem_cons.mpr (Or.inr hw))
        rcases List.mem_cons.mp h2 with rfl | hw'
        · exfalso
          exact Nat.lt_irrefl _ (h₂.1 w hw)
        · exact hw'

/-- Exact length-`n` census `|{w ∈ {0,1}^n | S w = true}|`. -/
def censusEq (S : Lang) (n : Nat) : Nat := (sliceEq S n).length

/-- Exact cumulative census `|{w ∈ {0,1}^{≤ n} | S w = true}|`. -/
def censusLe (S : Lang) (n : Nat) : Nat := (sliceLe S n).length

/-- `censusEq S n ≤ 2 ^ n`. -/
theorem censusEq_le_two_pow (S : Lang) (n : Nat) : censusEq S n ≤ 2 ^ n := by
  calc censusEq S n = ((allWords n).filter S).length := rfl
    _ ≤ (allWords n).length := List.length_filter_le _ _
    _ = 2 ^ n := allWords_length n

/-- `censusEq S n ≤ censusLe S n`. -/
theorem censusEq_le_censusLe (S : Lang) (n : Nat) : censusEq S n ≤ censusLe S n := by
  cases n with
  | zero => simp [censusEq, censusLe, sliceEq, sliceLe, allWordsLe]
  | succ n =>
    simp only [censusLe, sliceLe_succ, List.length_append, censusEq]
    omega

/-- `censusLe S (n + 1) = censusLe S n + censusEq S (n + 1)`. -/
theorem censusLe_succ (S : Lang) (n : Nat) :
    censusLe S (n + 1) = censusLe S n + censusEq S (n + 1) := by
  simp [censusLe, censusEq, sliceLe_succ]

/-- `censusLe S n` is monotone in `n`. -/
theorem censusLe_mono (S : Lang) {a b : Nat} (h : a ≤ b) : censusLe S a ≤ censusLe S b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [censusLe_succ]; omega

/-- `censusEq S n` equals the `Finset` cardinality of `{f : Fin n → Bool | S (List.ofFn f)}`. -/
theorem censusEq_eq_finset_card (S : Lang) (n : Nat) :
    censusEq S n = (Finset.univ.filter (fun f : Fin n → Bool => S (List.ofFn f) = true)).card := by
  have h1 : censusEq S n = (sliceEq S n).toFinset.card :=
    (List.toFinset_card_of_nodup (sliceEq_nodup S n)).symm
  rw [h1]
  refine Finset.card_bij (fun w hw => fun i : Fin n => w.getD i.1 false) ?_ ?_ ?_
  · intro w hw
    have hw' := (mem_sliceEq S n w).mp (List.mem_toFinset.mp hw)
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    have hof : List.ofFn (fun i : Fin n => w.getD i.1 false) = w := by
      apply List.ext_getElem
      · simp [hw'.1]
      · intro i hlt1 hlt2
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt2]
    rw [hof]
    exact hw'.2
  · intro w₁ hw₁ w₂ hw₂ heq
    have h1' := (mem_sliceEq S n w₁).mp (List.mem_toFinset.mp hw₁)
    have h2' := (mem_sliceEq S n w₂).mp (List.mem_toFinset.mp hw₂)
    apply List.ext_getElem
    · omega
    · intro i hlt1 hlt2
      have := congrFun heq ⟨i, by omega⟩
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt1,
        List.getElem?_eq_getElem hlt2] using this
  · intro f hf
    rw [Finset.mem_filter] at hf
    refine ⟨List.ofFn f, ?_, ?_⟩
    · rw [List.mem_toFinset, mem_sliceEq]
      exact ⟨by simp, hf.2⟩
    · funext i
      simp [List.getD_eq_getElem?_getD]

/-- Exact length-`n` density bound `∀ n, censusEq S n ≤ d n`. -/
def HasDensityBound (S : Lang) (d : Nat → Nat) : Prop :=
  ∀ n : Nat, censusEq S n ≤ d n

/-- Exact cumulative density bound `∀ n, censusLe S n ≤ d n`. -/
def HasCumDensityBound (S : Lang) (d : Nat → Nat) : Prop :=
  ∀ n : Nat, censusLe S n ≤ d n

/-- A language is `1`-sparse when each length slice contains at most one word. -/
def IsOneSparse (S : Lang) : Prop := ∀ n : Nat, censusEq S n ≤ 1

/-- A language is logarithmically sparse when `censusEq S n ≤ c * log₂(n + 1) + c`. -/
def IsLogSparse (S : Lang) : Prop :=
  ∃ c : Nat, ∀ n : Nat, censusEq S n ≤ c * Nat.log 2 (n + 1) + c

/-- A language is cumulatively logarithmically sparse when `censusLe S n ≤ c * log₂(n + 1) + c`. -/
def IsLogCumSparse (S : Lang) : Prop :=
  ∃ c : Nat, ∀ n : Nat, censusLe S n ≤ c * Nat.log 2 (n + 1) + c

/-- A language is polynomially sparse when its cumulative census is bounded by a polynomial. -/
def IsSparse (S : Lang) : Prop :=
  ∃ c d : Nat, ∀ n : Nat, censusLe S n ≤ c * (n + 1) ^ d

/-- A language is exponentially dense when some constant `c ≥ 1` gives `2 ^ (n / c) ≤ censusEq S n`
for all `n ≥ c`. -/
def IsExpDense (S : Lang) : Prop :=
  ∃ c : Nat, 1 ≤ c ∧ ∀ n : Nat, c ≤ n → 2 ^ (n / c) ≤ censusEq S n

/-- `IsSparse S` is equivalent to having polynomially bounded length-`n` census `censusEq`. -/
theorem isSparse_iff_censusEq (S : Lang) :
    IsSparse S ↔ ∃ c d : Nat, ∀ n : Nat, censusEq S n ≤ c * (n + 1) ^ d := by
  constructor
  · rintro ⟨c, d, h⟩
    exact ⟨c, d, fun n => le_trans (censusEq_le_censusLe S n) (h n)⟩
  · rintro ⟨c, d, h⟩
    refine ⟨c, d + 1, fun n => ?_⟩
    induction n with
    | zero =>
      have h0 := h 0
      simpa [censusLe, censusEq, sliceLe, sliceEq, allWordsLe] using h0
    | succ n ih =>
      rw [censusLe_succ]
      have h1 := h (n + 1)
      have hpow : (n + 1) ^ (d + 1) ≤ (n + 2) ^ d * (n + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) d)
      have hmul : c * (n + 1 + 1) ^ (d + 1) =
          c * (n + 2) ^ d * (n + 1) + c * (n + 1 + 1) ^ d := by
        have : n + 1 + 1 = n + 2 := by omega
        rw [this, pow_succ]; ring
      have hle : c * (n + 1) ^ (d + 1) ≤ c * (n + 2) ^ d * (n + 1) := by
        calc c * (n + 1) ^ (d + 1) ≤ c * ((n + 2) ^ d * (n + 1)) := Nat.mul_le_mul_left c hpow
          _ = c * (n + 2) ^ d * (n + 1) := by ring
      omega

/-- Every tally language has length-`n` slice contained in `[tally n]`, hence is `1`-sparse. -/
theorem isTally_implies_isOneSparse {T : Lang} (hT : IsTally T) : IsOneSparse T := by
  intro n
  unfold censusEq
  cases h : T (tally n) with
  | false =>
    have hnil : sliceEq T n = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro w hw
      have hw' := (mem_sliceEq T n w).mp hw
      have heq := eq_tally_of_isTallyWord (hT w hw'.2)
      rw [hw'.1] at heq
      rw [heq, h] at hw'
      cases hw'.2
    simp [hnil]
  | true =>
    have hsub : sliceEq T n = [tally n] := by
      apply eq_of_pairwise_shortlexLt_of_mem_iff (sliceEq_pairwise_shortlexLt T n) (by simp)
      intro w
      rw [mem_sliceEq, List.mem_singleton]
      constructor
      · rintro ⟨hlen, htw⟩
        have heq := eq_tally_of_isTallyWord (hT w htw)
        rw [hlen] at heq; exact heq
      · rintro rfl
        exact ⟨tally_length n, h⟩
    simp [hsub]

/-- Every `1`-sparse language is logarithmically sparse. -/
theorem isOneSparse_implies_isLogSparse {S : Lang} (h : IsOneSparse S) : IsLogSparse S :=
  ⟨1, fun n => le_trans (h n) (by omega)⟩

/-- Every logarithmically sparse language is polynomially sparse. -/
theorem isLogSparse_implies_isSparse {S : Lang} (h : IsLogSparse S) : IsSparse S := by
  rw [isSparse_iff_censusEq]
  rcases h with ⟨c, hc⟩
  refine ⟨c, 1, fun n => ?_⟩
  have hlog : Nat.log 2 (n + 1) ≤ n := by
    have : Nat.log 2 (n + 1) < n + 1 :=
      Nat.log_lt_of_lt_pow (by omega) Nat.lt_two_pow_self
    omega
  have := hc n
  nlinarith

/-- Every tally language is polynomially sparse. -/
theorem isTally_implies_isSparse {T : Lang} (hT : IsTally T) : IsSparse T :=
  isLogSparse_implies_isSparse (isOneSparse_implies_isLogSparse (isTally_implies_isOneSparse hT))

/-- Quadratic upper bound `m ^ 2 ≤ 2 ^ m` for all `m ≥ 4`. -/
theorem sq_le_two_pow_of_ge_four {m : Nat} (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have h1 : (k + 1) ^ 2 ≤ 2 * k ^ 2 := by nlinarith
    have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ]; ring
    omega

/-- Exponential growth strictly dominates every polynomial: `∀ c d, ∃ n, c * (n + 1) ^ d < 2 ^ n`. -/
theorem exists_poly_lt_two_pow (c d : Nat) : ∃ n : Nat, c * (n + 1) ^ d < 2 ^ n := by
  set m := max 4 (c + 2 * d + 4)
  refine ⟨2 ^ m, ?_⟩
  have hm4 : 4 ≤ m := le_max_left _ _
  have hmc : c + 2 * d + 4 ≤ m := le_max_right _ _
  have hsq : m ^ 2 ≤ 2 ^ m := sq_le_two_pow_of_ge_four hm4
  have hbase : 2 ^ m + 1 ≤ 2 ^ (m + 1) := by
    rw [pow_succ]; have : 1 ≤ 2 ^ m := Nat.one_le_two_pow; omega
  have hpow1 : (2 ^ m + 1) ^ d ≤ 2 ^ ((m + 1) * d) := by
    calc (2 ^ m + 1) ^ d ≤ (2 ^ (m + 1)) ^ d := Nat.pow_le_pow_left hbase d
      _ = 2 ^ ((m + 1) * d) := (Nat.pow_mul 2 (m + 1) d).symm
  have hc_lt : c < 2 ^ (c + 1) := Nat.lt_of_lt_of_le (by omega) Nat.lt_two_pow_self.le
  have hexp : c + 1 + (m + 1) * d ≤ 2 ^ m := by
    have h1 : c + 1 + (m + 1) * d ≤ m * m := by nlinarith
    have h2 : m * m = m ^ 2 := by ring
    omega
  calc c * (2 ^ m + 1) ^ d
      < 2 ^ (c + 1) * 2 ^ ((m + 1) * d) := by
        by_cases hc0 : c = 0
        · subst hc0; simp
        · exact Nat.mul_lt_mul_of_lt_of_le hc_lt hpow1 (Nat.two_pow_pos _)
    _ = 2 ^ (c + 1 + (m + 1) * d) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 ^ m) := Nat.pow_le_pow_right (by omega) hexp

/-- No exponentially dense language is polynomially sparse. -/
theorem isExpDense_implies_not_isSparse {S : Lang} (hd : IsExpDense S) : ¬ IsSparse S := by
  intro hsp
  rw [isSparse_iff_censusEq] at hsp
  rcases hd with ⟨k, hk1, hdense⟩
  rcases hsp with ⟨c, d, hbound⟩
  obtain ⟨m, hm⟩ := exists_poly_lt_two_pow ((c + 1) * k ^ d) d
  have hm_pos : 1 ≤ m := by
    by_cases hm0 : m = 0
    · subst hm0
      have hkp : 1 ≤ k ^ d := Nat.one_le_pow _ _ (by omega)
      simp at hm
      nlinarith
    · omega
  have hge : k ≤ k * m := Nat.le_mul_of_pos_right k hm_pos
  have hdiv : k * m / k = m := Nat.mul_div_right m (by omega)
  have h1 : 2 ^ m ≤ censusEq S (k * m) := by
    have := hdense (k * m) hge
    rwa [hdiv] at this
  have h2 : censusEq S (k * m) ≤ c * (k * m + 1) ^ d := hbound (k * m)
  have h3 : k * m + 1 ≤ k * (m + 1) := by nlinarith
  have h4 : c * (k * m + 1) ^ d ≤ (c + 1) * k ^ d * (m + 1) ^ d := by
    calc c * (k * m + 1) ^ d ≤ (c + 1) * (k * (m + 1)) ^ d :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left h3 d)
      _ = (c + 1) * (k ^ d * (m + 1) ^ d) := by rw [Nat.mul_pow]
      _ = (c + 1) * k ^ d * (m + 1) ^ d := by ring
  omega

/-! ## Section 3: Concrete Bit-Charged Clocked Word Machine (`WProg`) -/

/-- Truthiness convention for binary words: `true` iff the leading bit is `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Encode a Boolean as a 1-bit word `[b]`. -/
def boolToWord (b : Bool) : Word := [b]

/-- `wordToBool [b] = b`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- Elementary unary bit-word operations of `WProg`, each realizable in `O(|v|)` bit steps. -/
inductive WUnOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | notBit
  | fstW
  | sndW
  | isTally
  | toUnaryLen
  | halfBin
  | incBin
  | nextLex
  deriving DecidableEq, Repr

/-- Semantics of unary operations on binary words. -/
def evalWUnOp : WUnOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .notBit, v => [!wordToBool v]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .isTally, v => [isTallyWord v]
  | .toUnaryLen, v => tally v.length
  | .halfBin, v => natToBin (valMSB v / 2)
  | .incBin, v => natToBin (valMSB v + 1)
  | .nextLex, v => invDyadic (dyadic v + 1)

/-- Explicit bit-level step cost of each unary operation (always `≥ 1`). -/
def wUnOpCost : WUnOp → Word → Nat
  | .consBit _, _ => 1
  | .headBit, _ => 1
  | .tailW, _ => 1
  | .isNil, _ => 1
  | .notBit, _ => 1
  | .fstW, v => v.length + 1
  | .sndW, v => v.length + 1
  | .isTally, v => v.length + 1
  | .toUnaryLen, v => v.length + 1
  | .halfBin, v => v.length + 1
  | .incBin, v => v.length + 1
  | .nextLex, v => v.length + 1

/-- Every unary operation charges at least `1` step. -/
theorem wUnOpCost_pos (op : WUnOp) (v : Word) : 1 ≤ wUnOpCost op v := by
  cases op <;> simp [wUnOpCost]

/-- Every unary operation increases word length by at most `1`. -/
theorem evalWUnOp_length_le (op : WUnOp) (v : Word) :
    (evalWUnOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ => simp [evalWUnOp]
  | headBit => cases v <;> simp [evalWUnOp]
  | tailW => cases v with
    | nil => simp [evalWUnOp]
    | cons _ _ => simp [evalWUnOp]; omega
  | isNil => simp [evalWUnOp]
  | notBit => simp [evalWUnOp]
  | fstW => have := fstWord_length_le v; simp [evalWUnOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalWUnOp]; omega
  | isTally => simp [evalWUnOp]
  | toUnaryLen => simp [evalWUnOp]
  | halfBin =>
    simp only [evalWUnOp]
    have hlt : valMSB v / 2 < 2 ^ v.length :=
      lt_of_le_of_lt (Nat.div_le_self _ _) (valMSB_lt_two_pow v)
    have := natToBin_length_le_of_lt_pow hlt
    omega
  | incBin =>
    simp only [evalWUnOp]
    have hlt : valMSB v + 1 < 2 ^ (v.length + 1) := by
      have := valMSB_lt_two_pow v
      rw [pow_succ]; omega
    exact natToBin_length_le_of_lt_pow hlt
  | nextLex =>
    simp only [evalWUnOp, invDyadic_length]
    have hb := dyadic_bounds v
    have hlt : dyadic v + 1 + 1 < 2 ^ (v.length + 2) := by
      rw [pow_succ (2 : Nat) (v.length + 1)]; omega
    have hlog : Nat.log 2 (dyadic v + 1 + 1) < v.length + 2 :=
      Nat.log_lt_of_lt_pow (by omega) hlt
    omega

/-- Elementary binary bit-word operations of `WProg`, each realizable in `O(|v₁| + |v₂|)` steps. -/
inductive WBinOp : Type where
  | eqWord
  | shortlexLt
  | appendW
  | pairW
  | addBin
  | subBin
  | leBin
  deriving DecidableEq, Repr

/-- Semantics of binary operations on binary words. -/
def evalWBinOp : WBinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .shortlexLt, v₁, v₂ => [shortlexLtBool v₁ v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .addBin, v₁, v₂ => natToBin (valMSB v₁ + valMSB v₂)
  | .subBin, v₁, v₂ => natToBin (valMSB v₁ - valMSB v₂)
  | .leBin, v₁, v₂ => [decide (valMSB v₁ ≤ valMSB v₂)]

/-- Explicit bit-level step cost of each binary operation (always `≥ 1`). -/
def wBinOpCost : WBinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => max v₁.length v₂.length + 1
  | .shortlexLt, v₁, v₂ => max v₁.length v₂.length + 1
  | .appendW, v₁, v₂ => v₁.length + v₂.length + 1
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length + 2
  | .addBin, v₁, v₂ => max v₁.length v₂.length + 1
  | .subBin, v₁, v₂ => max v₁.length v₂.length + 1
  | .leBin, v₁, v₂ => max v₁.length v₂.length + 1

/-- Every binary operation charges at least `1` step. -/
theorem wBinOpCost_pos (op : WBinOp) (v₁ v₂ : Word) : 1 ≤ wBinOpCost op v₁ v₂ := by
  cases op <;> simp [wBinOpCost]

/-- Output length of any binary operation never exceeds its explicit step cost. -/
theorem evalWBinOp_length_le (op : WBinOp) (v₁ v₂ : Word) :
    (evalWBinOp op v₁ v₂).length ≤ wBinOpCost op v₁ v₂ := by
  cases op with
  | eqWord => simp [evalWBinOp, wBinOpCost]
  | shortlexLt => simp [evalWBinOp, wBinOpCost]
  | appendW => simp [evalWBinOp, wBinOpCost]
  | pairW => simp [evalWBinOp, wBinOpCost]
  | leBin => simp [evalWBinOp, wBinOpCost]
  | addBin =>
    simp only [evalWBinOp, wBinOpCost]
    have h1 : valMSB v₁ < 2 ^ (max v₁.length v₂.length) :=
      lt_of_lt_of_le (valMSB_lt_two_pow v₁) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
    have h2 : valMSB v₂ < 2 ^ (max v₁.length v₂.length) :=
      lt_of_lt_of_le (valMSB_lt_two_pow v₂) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
    have hsum : valMSB v₁ + valMSB v₂ < 2 ^ (max v₁.length v₂.length + 1) := by
      rw [pow_succ]; omega
    exact natToBin_length_le_of_lt_pow hsum
  | subBin =>
    simp only [evalWBinOp, wBinOpCost]
    have hsub : valMSB v₁ - valMSB v₂ < 2 ^ (max v₁.length v₂.length) :=
      lt_of_le_of_lt (Nat.sub_le _ _)
        (lt_of_lt_of_le (valMSB_lt_two_pow v₁)
          (Nat.pow_le_pow_right (by omega) (le_max_left _ _)))
    have := natToBin_length_le_of_lt_pow hsub
    omega

/-- Concrete finite syntactic word-machine program over binary strings.
Every instruction carries an explicit bit-level step cost in `evalW`, and `simProg` performs
step-charged universal simulation of Gödel-numbered programs. -/
inductive WProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : WUnOp) (e : WProg)
  | binary (op : WBinOp) (e₁ e₂ : WProg)
  | ite (c t f : WProg)
  | letE (v body : WProg)
  | loopBits (xs init step : WProg)
  | simProg (codeE argE budE : WProg)
  deriving DecidableEq, Repr

/-- Encode a unary operator tag as a natural number. -/
def encodeWUnOp : WUnOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .notBit => 5
  | .fstW => 6
  | .sndW => 7
  | .isTally => 8
  | .toUnaryLen => 9
  | .halfBin => 10
  | .incBin => 11
  | .nextLex => 12

/-- Decode a unary operator tag from a natural number. -/
def decodeWUnOp : Nat → Option WUnOp
  | 0 => some (.consBit false)
  | 1 => some (.consBit true)
  | 2 => some .headBit
  | 3 => some .tailW
  | 4 => some .isNil
  | 5 => some .notBit
  | 6 => some .fstW
  | 7 => some .sndW
  | 8 => some .isTally
  | 9 => some .toUnaryLen
  | 10 => some .halfBin
  | 11 => some .incBin
  | 12 => some .nextLex
  | _ => none

/-- Round-trip decoding of `encodeWUnOp`. -/
@[simp] theorem decodeWUnOp_encodeWUnOp (op : WUnOp) :
    decodeWUnOp (encodeWUnOp op) = some op := by
  cases op with
  | consBit b => cases b <;> rfl
  | _ => rfl

/-- Encode a binary operator tag as a natural number. -/
def encodeWBinOp : WBinOp → Nat
  | .eqWord => 0
  | .shortlexLt => 1
  | .appendW => 2
  | .pairW => 3
  | .addBin => 4
  | .subBin => 5
  | .leBin => 6

/-- Decode a binary operator tag from a natural number. -/
def decodeWBinOp : Nat → Option WBinOp
  | 0 => some .eqWord
  | 1 => some .shortlexLt
  | 2 => some .appendW
  | 3 => some .pairW
  | 4 => some .addBin
  | 5 => some .subBin
  | 6 => some .leBin
  | _ => none

/-- Round-trip decoding of `encodeWBinOp`. -/
@[simp] theorem decodeWBinOp_encodeWBinOp (op : WBinOp) :
    decodeWBinOp (encodeWBinOp op) = some op := by
  cases op <;> rfl

/-- Explicit Gödel numbering of `WProg` programs into `Nat` using `enc2`. -/
def encodeProg : WProg → Nat
  | .var i => 8 * i
  | .const w => 8 * dyadic w + 1
  | .unary op e => 8 * enc2 (encodeWUnOp op) (encodeProg e) + 2
  | .binary op e₁ e₂ => 8 * enc2 (encodeWBinOp op) (enc2 (encodeProg e₁) (encodeProg e₂)) + 3
  | .ite c t f => 8 * enc2 (encodeProg c) (enc2 (encodeProg t) (encodeProg f)) + 4
  | .letE v b => 8 * enc2 (encodeProg v) (encodeProg b) + 5
  | .loopBits xs init step =>
    8 * enc2 (encodeProg xs) (enc2 (encodeProg init) (encodeProg step)) + 6
  | .simProg c a b => 8 * enc2 (encodeProg c) (enc2 (encodeProg a) (encodeProg b)) + 7

private theorem dec2_fst_div8_lt {n : Nat} (hr : 1 ≤ n % 8) : (dec2 (n / 8)).1 < n := by
  have := dec2_fst_le (n / 8); omega

private theorem dec2_snd_div8_lt {n : Nat} (hr : 1 ≤ n % 8) : (dec2 (n / 8)).2 < n := by
  have := dec2_snd_le (n / 8); omega

private theorem dec2_snd_fst_div8_lt {n : Nat} (hr : 1 ≤ n % 8) :
    (dec2 (dec2 (n / 8)).2).1 < n := by
  have := dec2_fst_le (dec2 (n / 8)).2; have := dec2_snd_le (n / 8); omega

private theorem dec2_snd_snd_div8_lt {n : Nat} (hr : 1 ≤ n % 8) :
    (dec2 (dec2 (n / 8)).2).2 < n := by
  have := dec2_snd_le (dec2 (n / 8)).2; have := dec2_snd_le (n / 8); omega

/-- Explicit Gödel decoder inverse to `encodeProg`. -/
def decodeProg (n : Nat) : Option WProg :=
  if n % 8 = 0 then some (.var (n / 8))
  else if n % 8 = 1 then some (.const (invDyadic (n / 8)))
  else if h2 : n % 8 = 2 then
    have _ : (dec2 (n / 8)).2 < n := dec2_snd_div8_lt (by omega)
    match decodeWUnOp (dec2 (n / 8)).1, decodeProg (dec2 (n / 8)).2 with
    | some op, some e => some (.unary op e)
    | _, _ => none
  else if h3 : n % 8 = 3 then
    have _ : (dec2 (dec2 (n / 8)).2).1 < n := dec2_snd_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).2 < n := dec2_snd_snd_div8_lt (by omega)
    match decodeWBinOp (dec2 (n / 8)).1,
        decodeProg (dec2 (dec2 (n / 8)).2).1, decodeProg (dec2 (dec2 (n / 8)).2).2 with
    | some op, some e₁, some e₂ => some (.binary op e₁ e₂)
    | _, _, _ => none
  else if h4 : n % 8 = 4 then
    have _ : (dec2 (n / 8)).1 < n := dec2_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).1 < n := dec2_snd_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).2 < n := dec2_snd_snd_div8_lt (by omega)
    match decodeProg (dec2 (n / 8)).1,
        decodeProg (dec2 (dec2 (n / 8)).2).1, decodeProg (dec2 (dec2 (n / 8)).2).2 with
    | some c, some t, some f => some (.ite c t f)
    | _, _, _ => none
  else if h5 : n % 8 = 5 then
    have _ : (dec2 (n / 8)).1 < n := dec2_fst_div8_lt (by omega)
    have _ : (dec2 (n / 8)).2 < n := dec2_snd_div8_lt (by omega)
    match decodeProg (dec2 (n / 8)).1, decodeProg (dec2 (n / 8)).2 with
    | some v, some b => some (.letE v b)
    | _, _ => none
  else if h6 : n % 8 = 6 then
    have _ : (dec2 (n / 8)).1 < n := dec2_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).1 < n := dec2_snd_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).2 < n := dec2_snd_snd_div8_lt (by omega)
    match decodeProg (dec2 (n / 8)).1,
        decodeProg (dec2 (dec2 (n / 8)).2).1, decodeProg (dec2 (dec2 (n / 8)).2).2 with
    | some xs, some init, some step => some (.loopBits xs init step)
    | _, _, _ => none
  else if h7 : n % 8 = 7 then
    have _ : (dec2 (n / 8)).1 < n := dec2_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).1 < n := dec2_snd_fst_div8_lt (by omega)
    have _ : (dec2 (dec2 (n / 8)).2).2 < n := dec2_snd_snd_div8_lt (by omega)
    match decodeProg (dec2 (n / 8)).1,
        decodeProg (dec2 (dec2 (n / 8)).2).1, decodeProg (dec2 (dec2 (n / 8)).2).2 with
    | some c, some a, some b => some (.simProg c a b)
    | _, _, _ => none
  else none
termination_by n

/-- Exact Gödel round-trip `decodeProg (encodeProg p) = some p`. -/
@[simp] theorem decodeProg_encodeProg (p : WProg) : decodeProg (encodeProg p) = some p := by
  induction p with
  | var i =>
    rw [encodeProg, decodeProg]
    simp
  | const w =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * dyadic w + 1) % 8 = 1 := by omega
    have h2 : (8 * dyadic w + 1) / 8 = dyadic w := by omega
    simp [h1, h2]
  | unary op e ihe =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeWUnOp op) (encodeProg e) + 2) % 8 = 2 := by omega
    have h2 : (8 * enc2 (encodeWUnOp op) (encodeProg e) + 2) / 8 =
        enc2 (encodeWUnOp op) (encodeProg e) := by omega
    simp [h1, h2, ihe]
  | binary op e₁ e₂ ih1 ih2 =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeWBinOp op) (enc2 (encodeProg e₁) (encodeProg e₂)) + 3) % 8 = 3 := by
      omega
    have h2 : (8 * enc2 (encodeWBinOp op) (enc2 (encodeProg e₁) (encodeProg e₂)) + 3) / 8 =
        enc2 (encodeWBinOp op) (enc2 (encodeProg e₁) (encodeProg e₂)) := by omega
    simp [h1, h2, ih1, ih2]
  | ite c t f ihc iht ihf =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeProg c) (enc2 (encodeProg t) (encodeProg f)) + 4) % 8 = 4 := by
      omega
    have h2 : (8 * enc2 (encodeProg c) (enc2 (encodeProg t) (encodeProg f)) + 4) / 8 =
        enc2 (encodeProg c) (enc2 (encodeProg t) (encodeProg f)) := by omega
    simp [h1, h2, ihc, iht, ihf]
  | letE v b ihv ihb =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeProg v) (encodeProg b) + 5) % 8 = 5 := by omega
    have h2 : (8 * enc2 (encodeProg v) (encodeProg b) + 5) / 8 =
        enc2 (encodeProg v) (encodeProg b) := by omega
    simp [h1, h2, ihv, ihb]
  | loopBits xs init step ihx ihi ihs =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeProg xs) (enc2 (encodeProg init) (encodeProg step)) + 6) % 8 = 6 := by
      omega
    have h2 : (8 * enc2 (encodeProg xs) (enc2 (encodeProg init) (encodeProg step)) + 6) / 8 =
        enc2 (encodeProg xs) (enc2 (encodeProg init) (encodeProg step)) := by omega
    simp [h1, h2, ihx, ihi, ihs]
  | simProg c a b ihc iha ihb =>
    rw [encodeProg, decodeProg]
    have h1 : (8 * enc2 (encodeProg c) (enc2 (encodeProg a) (encodeProg b)) + 7) % 8 = 7 := by
      omega
    have h2 : (8 * enc2 (encodeProg c) (enc2 (encodeProg a) (encodeProg b)) + 7) / 8 =
        enc2 (encodeProg c) (enc2 (encodeProg a) (encodeProg b)) := by omega
    simp [h1, h2, ihc, iha, ihb]

/-- Maximum word length stored in an evaluation environment. -/
def envMaxLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (envMaxLen ws)

/-- Every variable lookup in `env` has length at most `envMaxLen env`. -/
theorem getD_length_le_envMaxLen (env : List Word) (i : Nat) :
    (env.getD i []).length ≤ envMaxLen env := by
  induction env generalizing i with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
    cases i with
    | zero => simp [envMaxLen]
    | succ i =>
      simp only [List.getD_cons_succ, envMaxLen]
      exact le_trans (ih i) (le_max_right _ _)

mutual
/-- Concrete step-bounded evaluator for `WProg`.
Returns `some (value, stepsUsed)` with `1 ≤ stepsUsed ≤ fuel`, or `none` when `fuel` is
exhausted. Every primitive and simulation step explicitly charges its bit-level cost. -/
def evalW : Nat → WProg → List Word → Option (Word × Nat)
  | 0, _, _ => none
  | _ + 1, .var i, env => some (env.getD i [], 1)
  | fuel + 1, .const w, _ =>
    if w.length ≤ fuel then some (w, w.length + 1) else none
  | fuel + 1, .unary op e, env =>
    match evalW fuel e env with
    | none => none
    | some (v, u) =>
      let c := wUnOpCost op v
      if u + c ≤ fuel + 1 then some (evalWUnOp op v, u + c) else none
  | fuel + 1, .binary op e₁ e₂, env =>
    match evalW fuel e₁ env with
    | none => none
    | some (v₁, u₁) =>
      match evalW (fuel - u₁) e₂ env with
      | none => none
      | some (v₂, u₂) =>
        let c := wBinOpCost op v₁ v₂
        if u₁ + u₂ + c ≤ fuel + 1 then some (evalWBinOp op v₁ v₂, u₁ + u₂ + c) else none
  | fuel + 1, .ite c t f, env =>
    match evalW fuel c env with
    | none => none
    | some (vc, u₁) =>
      match evalW (fuel - u₁) (if wordToBool vc then t else f) env with
      | none => none
      | some (vr, u₂) => some (vr, u₁ + u₂ + 1)
  | fuel + 1, .letE v body, env =>
    match evalW fuel v env with
    | none => none
    | some (vv, u₁) =>
      match evalW (fuel - u₁) body (vv :: env) with
      | none => none
      | some (vb, u₂) => some (vb, u₁ + u₂ + 1)
  | fuel + 1, .loopBits xs init step, env =>
    match evalW fuel xs env with
    | none => none
    | some (bs, u₁) =>
      match evalW (fuel - u₁) init env with
      | none => none
      | some (acc₀, u₂) =>
        match evalLoop (fuel - u₁ - u₂) bs step env acc₀ with
        | none => none
        | some (res, u₃) => some (res, u₁ + u₂ + u₃ + 1)
  | fuel + 1, .simProg cE aE bE, env =>
    match evalW fuel cE env with
    | none => none
    | some (c, u₁) =>
      match evalW (fuel - u₁) aE env with
      | none => none
      | some (a, u₂) =>
        match evalW (fuel - u₁ - u₂) bE env with
        | none => none
        | some (b, u₃) =>
          if u₁ + u₂ + u₃ + b.length + 1 ≤ fuel + 1 then
            let res :=
              match decodeProg (valMSB c) with
              | none => []
              | some p =>
                match evalW b.length p [a] with
                | none => []
                | some (r, _) => r
            some (res, u₁ + u₂ + u₃ + b.length + 1)
          else none

/-- Step-bounded loop evaluator for `loopBits`, iterating over the bits of `bs` with
`var 0 = [b]` and `var 1 = acc`. -/
def evalLoop : Nat → Word → WProg → List Word → Word → Option (Word × Nat)
  | _, [], _, _, acc => some (acc, 0)
  | 0, _ :: _, _, _, _ => none
  | fuel + 1, b :: bs, step, env, acc =>
    match evalW fuel step ([b] :: acc :: env) with
    | none => none
    | some (acc', u₁) =>
      match evalLoop (fuel - u₁) bs step env acc' with
      | none => none
      | some (res, u₂) => some (res, u₁ + u₂ + 1)
end

/-- Combined step-budget soundness (`u ≤ fuel` and `1 ≤ u` for `evalW`). -/
theorem evalW_evalLoop_used_bounds (fuel : Nat) :
    (∀ p env v u, evalW fuel p env = some (v, u) → 1 ≤ u ∧ u ≤ fuel) ∧
    (∀ bs step env acc v u, evalLoop fuel bs step env acc = some (v, u) → u ≤ fuel) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro p env v u h
      cases fuel with
      | zero => simp [evalW] at h
      | succ fuel =>
        cases p with
        | var i => simp [evalW] at h; rcases h with ⟨_, rfl⟩; omega
        | const w =>
          simp only [evalW] at h
          split at h <;> simp at h
          rcases h with ⟨_, rfl⟩; omega
        | unary op e =>
          simp only [evalW] at h
          cases h1 : evalW fuel e env with
          | none => simp [h1] at h
          | some r =>
            rcases r with ⟨v₁, u₁⟩; simp only [h1] at h
            split at h <;> simp at h
            rcases h with ⟨_, rfl⟩
            have hc := wUnOpCost_pos op v₁
            omega
        | binary op e₁ e₂ =>
          simp only [evalW] at h
          cases h1 : evalW fuel e₁ env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) e₂ env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
              split at h <;> simp at h
              rcases h with ⟨_, rfl⟩
              have hc := wBinOpCost_pos op v₁ v₂
              omega
        | ite c t f =>
          simp only [evalW] at h
          cases h1 : evalW fuel c env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
            have hu₁ := (ih fuel (by omega)).1 c env vc u₁ h1
            cases h2 : evalW (fuel - u₁) (if wordToBool vc then t else f) env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨vr, u₂⟩; simp [h2] at h
              rcases h with ⟨_, rfl⟩
              have hu₂ := (ih (fuel - u₁) (by omega)).1 _ env vr u₂ h2
              omega
        | letE e body =>
          simp only [evalW] at h
          cases h1 : evalW fuel e env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
            have hu₁ := (ih fuel (by omega)).1 e env vv u₁ h1
            cases h2 : evalW (fuel - u₁) body (vv :: env) with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨vb, u₂⟩; simp [h2] at h
              rcases h with ⟨_, rfl⟩
              have hu₂ := (ih (fuel - u₁) (by omega)).1 body (vv :: env) vb u₂ h2
              omega
        | loopBits xs init step =>
          simp only [evalW] at h
          cases h1 : evalW fuel xs env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
            have hu₁ := (ih fuel (by omega)).1 xs env bs u₁ h1
            cases h2 : evalW (fuel - u₁) init env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨acc₀, u₂⟩; simp only [h2] at h
              have hu₂ := (ih (fuel - u₁) (by omega)).1 init env acc₀ u₂ h2
              cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc₀ with
              | none => simp [h3] at h
              | some r3 =>
                rcases r3 with ⟨res, u₃⟩; simp [h3] at h
                rcases h with ⟨_, rfl⟩
                have hu₃ := (ih (fuel - u₁ - u₂) (by omega)).2 bs step env acc₀ res u₃ h3
                omega
        | simProg cE aE bE =>
          simp only [evalW] at h
          cases h1 : evalW fuel cE env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) aE env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨a, u₂⟩; simp only [h2] at h
              cases h3 : evalW (fuel - u₁ - u₂) bE env with
              | none => simp [h3] at h
              | some r3 =>
                rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                split at h <;> simp at h
                rcases h with ⟨_, rfl⟩
                omega
    · intro bs step env acc v u h
      cases bs with
      | nil => simp [evalLoop] at h; rcases h with ⟨_, rfl⟩; omega
      | cons b bs =>
        cases fuel with
        | zero => simp [evalLoop] at h
        | succ fuel =>
          simp only [evalLoop] at h
          cases h1 : evalW fuel step ([b] :: acc :: env) with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
            have hu₁ := (ih fuel (by omega)).1 step ([b] :: acc :: env) acc' u₁ h1
            cases h2 : evalLoop (fuel - u₁) bs step env acc' with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨res, u₂⟩; simp [h2] at h
              rcases h with ⟨_, rfl⟩
              have hu₂ := (ih (fuel - u₁) (by omega)).2 bs step env acc' res u₂ h2
              omega

/-- Any halting `evalW` call consumes at most its fuel budget. -/
theorem evalW_used_le {fuel : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW fuel p env = some (v, u)) : u ≤ fuel :=
  ((evalW_evalLoop_used_bounds fuel).1 p env v u h).2

/-- Any halting `evalW` call consumes at least `1` step. -/
theorem evalW_used_pos {fuel : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW fuel p env = some (v, u)) : 1 ≤ u :=
  ((evalW_evalLoop_used_bounds fuel).1 p env v u h).1

/-- Any halting `evalLoop` call consumes at most its fuel budget. -/
theorem evalLoop_used_le {fuel : Nat} {bs : Word} {step : WProg} {env : List Word}
    {acc v : Word} {u : Nat} (h : evalLoop fuel bs step env acc = some (v, u)) : u ≤ fuel :=
  (evalW_evalLoop_used_bounds fuel).2 bs step env acc v u h

/-- Fuel monotonicity for `evalW` and `evalLoop`: increasing fuel preserves output and step count. -/
theorem evalW_evalLoop_fuel_mono (fuel : Nat) :
    (∀ fuel' p env v u, fuel ≤ fuel' → evalW fuel p env = some (v, u) →
      evalW fuel' p env = some (v, u)) ∧
    (∀ fuel' bs step env acc v u, fuel ≤ fuel' →
      evalLoop fuel bs step env acc = some (v, u) →
      evalLoop fuel' bs step env acc = some (v, u)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro fuel' p env v u hle h
      cases fuel with
      | zero => simp [evalW] at h
      | succ fuel =>
        cases fuel' with
        | zero => omega
        | succ fuel' =>
          have hff : fuel ≤ fuel' := by omega
          cases p with
          | var i => simpa [evalW] using h
          | const w =>
            simp only [evalW] at h ⊢; split at h <;> simp at h
            rcases h with ⟨rfl, rfl⟩; simp [show w.length ≤ fuel' by omega]
          | unary op e =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel e env with
            | none => simp [h1] at h
            | some r =>
              rcases r with ⟨v₁, u₁⟩; simp only [h1] at h
              simp only [(ih fuel (by omega)).1 fuel' e env v₁ u₁ hff h1]
              split at h <;> simp at h; rcases h with ⟨rfl, rfl⟩
              simp [show u₁ + wUnOpCost op v₁ ≤ fuel' + 1 by omega]
          | binary op e₁ e₂ =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel e₁ env with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' e₁ env v₁ u₁ hff h1]
              cases h2 : evalW (fuel - u₁) e₂ env with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) e₂ env v₂ u₂ (by omega) h2]
                split at h <;> simp at h; rcases h with ⟨rfl, rfl⟩
                simp [show u₁ + u₂ + wBinOpCost op v₁ v₂ ≤ fuel' + 1 by omega]
          | ite c t f =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel c env with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' c env vc u₁ hff h1]
              cases h2 : evalW (fuel - u₁) (if wordToBool vc then t else f) env with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨vr, u₂⟩; simp only [h2] at h
                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) _ env vr u₂ (by omega) h2]
                simpa using h
          | letE e body =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel e env with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' e env vv u₁ hff h1]
              cases h2 : evalW (fuel - u₁) body (vv :: env) with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨vb, u₂⟩; simp only [h2] at h
                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) body (vv :: env) vb u₂
                  (by omega) h2]
                simpa using h
          | loopBits xs init step =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel xs env with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' xs env bs u₁ hff h1]
              cases h2 : evalW (fuel - u₁) init env with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨acc₀, u₂⟩; simp only [h2] at h
                have hu₂ := evalW_used_le h2
                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) init env acc₀ u₂ (by omega) h2]
                cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc₀ with
                | none => simp [h3] at h
                | some r3 =>
                  rcases r3 with ⟨res, u₃⟩; simp only [h3] at h
                  simp only [(ih (fuel - u₁ - u₂) (by omega)).2 (fuel' - u₁ - u₂) bs step env acc₀
                    res u₃ (by omega) h3]
                  simpa using h
          | simProg cE aE bE =>
            simp only [evalW] at h ⊢
            cases h1 : evalW fuel cE env with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' cE env c u₁ hff h1]
              cases h2 : evalW (fuel - u₁) aE env with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨a, u₂⟩; simp only [h2] at h
                have hu₂ := evalW_used_le h2
                simp only [(ih (fuel - u₁) (by omega)).1 (fuel' - u₁) aE env a u₂ (by omega) h2]
                cases h3 : evalW (fuel - u₁ - u₂) bE env with
                | none => simp [h3] at h
                | some r3 =>
                  rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                  simp only [(ih (fuel - u₁ - u₂) (by omega)).1 (fuel' - u₁ - u₂) bE env b u₃
                    (by omega) h3]
                  split at h <;> simp at h; rcases h with ⟨rfl, rfl⟩
                  simp [show u₁ + u₂ + u₃ + b.length + 1 ≤ fuel' + 1 by omega]
    · intro fuel' bs step env acc v u hle h
      cases bs with
      | nil => simpa [evalLoop] using h
      | cons b bs =>
        cases fuel with
        | zero => simp [evalLoop] at h
        | succ fuel =>
          cases fuel' with
          | zero => omega
          | succ fuel' =>
            simp only [evalLoop] at h ⊢
            cases h1 : evalW fuel step ([b] :: acc :: env) with
            | none => simp [h1] at h
            | some r1 =>
              rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
              have hu₁ := evalW_used_le h1
              simp only [(ih fuel (by omega)).1 fuel' step ([b] :: acc :: env) acc' u₁
                (by omega) h1]
              cases h2 : evalLoop (fuel - u₁) bs step env acc' with
              | none => simp [h2] at h
              | some r2 =>
                rcases r2 with ⟨res, u₂⟩; simp only [h2] at h
                simp only [(ih (fuel - u₁) (by omega)).2 (fuel' - u₁) bs step env acc' res u₂
                  (by omega) h2]
                simpa using h

/-- Fuel monotonicity for `evalW`. -/
theorem evalW_fuel_mono {fuel fuel' : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (hle : fuel ≤ fuel') (h : evalW fuel p env = some (v, u)) :
    evalW fuel' p env = some (v, u) :=
  (evalW_evalLoop_fuel_mono fuel).1 fuel' p env v u hle h

/-- Determinism of `evalW` across possibly different fuels. -/
theorem evalW_deterministic {f₁ f₂ : Nat} {p : WProg} {env : List Word}
    {v₁ v₂ : Word} {u₁ u₂ : Nat}
    (h₁ : evalW f₁ p env = some (v₁, u₁)) (h₂ : evalW f₂ p env = some (v₂, u₂)) :
    v₁ = v₂ ∧ u₁ = u₂ := by
  have hm1 := evalW_fuel_mono (le_max_left f₁ f₂) h₁
  have hm2 := evalW_fuel_mono (le_max_right f₁ f₂) h₂
  rw [hm1] at hm2
  injection hm2 with heq
  exact Prod.mk.inj heq

/-- Fundamental bit-charge output-length invariant: no `WProg` computation can produce a word longer
than `envMaxLen env + stepsUsed`. -/
theorem evalW_evalLoop_length_le (fuel : Nat) :
    (∀ p env v u, evalW fuel p env = some (v, u) → v.length ≤ envMaxLen env + u) ∧
    (∀ bs step env acc v u, evalLoop fuel bs step env acc = some (v, u) →
      v.length ≤ max acc.length (envMaxLen env) + u) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro p env v u h
      cases fuel with
      | zero => simp [evalW] at h
      | succ fuel =>
        cases p with
        | var i =>
          simp only [evalW, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := getD_length_le_envMaxLen env i; omega
        | const w =>
          simp only [evalW] at h
          split at h <;> simp at h
          rcases h with ⟨rfl, rfl⟩; omega
        | unary op e =>
          simp only [evalW] at h
          cases h1 : evalW fuel e env with
          | none => simp [h1] at h
          | some r =>
            rcases r with ⟨v₁, u₁⟩; simp only [h1] at h
            split at h <;> simp at h
            rcases h with ⟨rfl, rfl⟩
            have hv₁ := (ih fuel (by omega)).1 e env v₁ u₁ h1
            have hop := evalWUnOp_length_le op v₁
            have hc := wUnOpCost_pos op v₁
            omega
        | binary op e₁ e₂ =>
          simp only [evalW] at h
          cases h1 : evalW fuel e₁ env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨v₁, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) e₂ env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨v₂, u₂⟩; simp only [h2] at h
              split at h <;> simp at h
              rcases h with ⟨rfl, rfl⟩
              have hop := evalWBinOp_length_le op v₁ v₂
              omega
        | ite c t f =>
          simp only [evalW] at h
          cases h1 : evalW fuel c env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨vc, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) (if wordToBool vc then t else f) env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨vr, u₂⟩; simp [h2] at h
              rcases h with ⟨rfl, rfl⟩
              have hv₂ := (ih (fuel - u₁) (by omega)).1 _ env vr u₂ h2
              omega
        | letE e body =>
          simp only [evalW] at h
          cases h1 : evalW fuel e env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨vv, u₁⟩; simp only [h1] at h
            have hv₁ := (ih fuel (by omega)).1 e env vv u₁ h1
            cases h2 : evalW (fuel - u₁) body (vv :: env) with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨vb, u₂⟩; simp [h2] at h
              rcases h with ⟨rfl, rfl⟩
              have hv₂ := (ih (fuel - u₁) (by omega)).1 body (vv :: env) vb u₂ h2
              simp only [envMaxLen] at hv₂
              omega
        | loopBits xs init step =>
          simp only [evalW] at h
          cases h1 : evalW fuel xs env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨bs, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) init env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨acc₀, u₂⟩; simp only [h2] at h
              have hv₂ := (ih (fuel - u₁) (by omega)).1 init env acc₀ u₂ h2
              cases h3 : evalLoop (fuel - u₁ - u₂) bs step env acc₀ with
              | none => simp [h3] at h
              | some r3 =>
                rcases r3 with ⟨res, u₃⟩; simp [h3] at h
                rcases h with ⟨rfl, rfl⟩
                have hv₃ := (ih (fuel - u₁ - u₂) (by omega)).2 bs step env acc₀ res u₃ h3
                omega
        | simProg cE aE bE =>
          simp only [evalW] at h
          cases h1 : evalW fuel cE env with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨c, u₁⟩; simp only [h1] at h
            cases h2 : evalW (fuel - u₁) aE env with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨a, u₂⟩; simp only [h2] at h
              have hva := (ih (fuel - u₁) (by omega)).1 aE env a u₂ h2
              cases h3 : evalW (fuel - u₁ - u₂) bE env with
              | none => simp [h3] at h
              | some r3 =>
                rcases r3 with ⟨b, u₃⟩; simp only [h3] at h
                split at h <;> simp at h
                rcases h with ⟨rfl, rfl⟩
                cases hd : decodeProg (valMSB c) with
                | none => simp
                | some p =>
                  cases hs : evalW b.length p [a] with
                  | none => simp [hs]
                  | some r4 =>
                    rcases r4 with ⟨r, u₄⟩
                    have hblt : b.length < fuel + 1 := by omega
                    have hvr := (ih b.length hblt).1 p [a] r u₄ hs
                    have hu₄ := evalW_used_le hs
                    simp only [envMaxLen, Nat.max_zero] at hvr
                    simp only [hs]
                    omega
    · intro bs step env acc v u h
      cases bs with
      | nil =>
        simp [evalLoop] at h; rcases h with ⟨rfl, rfl⟩
        exact le_max_left _ _
      | cons b bs =>
        cases fuel with
        | zero => simp [evalLoop] at h
        | succ fuel =>
          simp only [evalLoop] at h
          cases h1 : evalW fuel step ([b] :: acc :: env) with
          | none => simp [h1] at h
          | some r1 =>
            rcases r1 with ⟨acc', u₁⟩; simp only [h1] at h
            have hva := (ih fuel (by omega)).1 step ([b] :: acc :: env) acc' u₁ h1
            have hu₁ := evalW_used_pos h1
            cases h2 : evalLoop (fuel - u₁) bs step env acc' with
            | none => simp [h2] at h
            | some r2 =>
              rcases r2 with ⟨res, u₂⟩; simp [h2] at h
              rcases h with ⟨rfl, rfl⟩
              have hvr := (ih (fuel - u₁) (by omega)).2 bs step env acc' res u₂ h2
              simp only [envMaxLen, List.length_singleton] at hva
              omega

/-- Bit-charge length bound for `evalW`: `v.length ≤ envMaxLen env + u`. -/
theorem evalW_length_le {fuel : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW fuel p env = some (v, u)) : v.length ≤ envMaxLen env + u :=
  (evalW_evalLoop_length_le fuel).1 p env v u h

/-- Output-length bound on a single-argument call: `v.length ≤ x.length + u`. -/
theorem evalW_singleton_length_le {fuel : Nat} {p : WProg} {x v : Word} {u : Nat}
    (h : evalW fuel p [x] = some (v, u)) : v.length ≤ x.length + u := by
  have := evalW_length_le h
  simpa [envMaxLen] using this

/-! ### Variable Sanitization and Capture-Free Subroutine Composition -/

/-- All free variable indices in `p` are strictly below `d`. -/
def ClosedAt : Nat → WProg → Prop
  | d, .var i => i < d
  | _, .const _ => True
  | d, .unary _ e => ClosedAt d e
  | d, .binary _ e₁ e₂ => ClosedAt d e₁ ∧ ClosedAt d e₂
  | d, .ite c t f => ClosedAt d c ∧ ClosedAt d t ∧ ClosedAt d f
  | d, .letE v b => ClosedAt d v ∧ ClosedAt (d + 1) b
  | d, .loopBits xs init step => ClosedAt d xs ∧ ClosedAt d init ∧ ClosedAt (d + 2) step
  | d, .simProg c a b => ClosedAt d c ∧ ClosedAt d a ∧ ClosedAt d b

/-- Replace any free variable with index `≥ d` by `const []` (identical value and step cost `1`
when evaluated in environments of length `≤ d`). -/
def sanitize (d : Nat) : WProg → WProg
  | .var i => if i < d then .var i else .const []
  | .const w => .const w
  | .unary op e => .unary op (sanitize d e)
  | .binary op e₁ e₂ => .binary op (sanitize d e₁) (sanitize d e₂)
  | .ite c t f => .ite (sanitize d c) (sanitize d t) (sanitize d f)
  | .letE v b => .letE (sanitize d v) (sanitize (d + 1) b)
  | .loopBits xs init step =>
    .loopBits (sanitize d xs) (sanitize d init) (sanitize (d + 2) step)
  | .simProg c a b => .simProg (sanitize d c) (sanitize d a) (sanitize d b)

/-- `sanitize d p` is always `ClosedAt d`. -/
theorem closedAt_sanitize (d : Nat) (p : WProg) : ClosedAt d (sanitize d p) := by
  induction p generalizing d with
  | var i =>
    unfold sanitize
    split
    · rename_i h; exact h
    · trivial
  | const _ => trivial
  | unary _ _ ih => exact ih d
  | binary _ _ _ ih1 ih2 => exact ⟨ih1 d, ih2 d⟩
  | ite _ _ _ ih1 ih2 ih3 => exact ⟨ih1 d, ih2 d, ih3 d⟩
  | letE _ _ ih1 ih2 => exact ⟨ih1 d, ih2 (d + 1)⟩
  | loopBits _ _ _ ih1 ih2 ih3 => exact ⟨ih1 d, ih2 d, ih3 (d + 2)⟩
  | simProg _ _ _ ih1 ih2 ih3 => exact ⟨ih1 d, ih2 d, ih3 d⟩

/-- Agreement of `evalW` and `evalLoop` for `ClosedAt d` programs on environments matching on
the first `d` entries. -/
theorem evalW_evalLoop_closedAt (fuel : Nat) :
    (∀ d p env₁ env₂, ClosedAt d p → (∀ i < d, env₁.getD i [] = env₂.getD i []) →
      evalW fuel p env₁ = evalW fuel p env₂) ∧
    (∀ d bs step env₁ env₂ acc, ClosedAt (d + 2) step →
      (∀ i < d, env₁.getD i [] = env₂.getD i []) →
      evalLoop fuel bs step env₁ acc = evalLoop fuel bs step env₂ acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro d p env₁ env₂ hcl hagree
      cases fuel with
      | zero => simp [evalW]
      | succ fuel =>
        cases p with
        | var i => simp only [evalW]; rw [hagree i hcl]
        | const w => simp [evalW]
        | unary op e =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d e env₁ env₂ hcl hagree]
        | binary op e₁ e₂ =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d e₁ env₁ env₂ hcl.1 hagree]
          cases h1 : evalW fuel e₁ env₂ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v₁, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d e₂ env₁ env₂ hcl.2 hagree]
        | ite c t f =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d c env₁ env₂ hcl.1 hagree]
          cases h1 : evalW fuel c env₂ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨vc, u₁⟩; dsimp only
            cases wordToBool vc with
            | true =>
              simp only [↓reduceIte]
              rw [(ih (fuel - u₁) (by omega)).1 d t env₁ env₂ hcl.2.1 hagree]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(ih (fuel - u₁) (by omega)).1 d f env₁ env₂ hcl.2.2 hagree]
        | letE v body =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d v env₁ env₂ hcl.1 hagree]
          cases h1 : evalW fuel v env₂ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨vv, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 (d + 1) body (vv :: env₁) (vv :: env₂) hcl.2]
            intro i hi; cases i with
            | zero => rfl
            | succ i => simpa using hagree i (by omega)
        | loopBits xs init step =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d xs env₁ env₂ hcl.1 hagree]
          cases h1 : evalW fuel xs env₂ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨bs, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d init env₁ env₂ hcl.2.1 hagree]
            cases h2 : evalW (fuel - u₁) init env₂ with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨acc₀, u₂⟩; dsimp only
              rw [(ih (fuel - u₁ - u₂) (by omega)).2 d bs step env₁ env₂ acc₀ hcl.2.2 hagree]
        | simProg cE aE bE =>
          simp only [evalW]; rw [(ih fuel (by omega)).1 d cE env₁ env₂ hcl.1 hagree]
          cases h1 : evalW fuel cE env₂ with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨c, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d aE env₁ env₂ hcl.2.1 hagree]
            cases h2 : evalW (fuel - u₁) aE env₂ with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a, u₂⟩; dsimp only
              rw [(ih (fuel - u₁ - u₂) (by omega)).1 d bE env₁ env₂ hcl.2.2 hagree]
    · intro d bs step env₁ env₂ acc hcl hagree
      cases bs with
      | nil => simp [evalLoop]
      | cons b bs =>
        cases fuel with
        | zero => simp [evalLoop]
        | succ fuel =>
          simp only [evalLoop]
          have hstep : evalW fuel step ([b] :: acc :: env₁) =
              evalW fuel step ([b] :: acc :: env₂) := by
            apply (ih fuel (by omega)).1 (d + 2) step _ _ hcl
            intro i hi; cases i with
            | zero => rfl
            | succ i => cases i with
              | zero => rfl
              | succ i => simpa using hagree i (by omega)
          rw [hstep]
          cases h1 : evalW fuel step ([b] :: acc :: env₂) with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨acc', u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).2 d bs step env₁ env₂ acc' hcl hagree]

/-- `sanitize d p` has identical evaluation and step cost to `p` on environments of length `≤ d`. -/
theorem evalW_evalLoop_sanitize (fuel : Nat) :
    (∀ d p env, env.length ≤ d → evalW fuel (sanitize d p) env = evalW fuel p env) ∧
    (∀ d bs step env acc, env.length ≤ d →
      evalLoop fuel bs (sanitize (d + 2) step) env acc = evalLoop fuel bs step env acc) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    constructor
    · intro d p env hlen
      cases fuel with
      | zero => simp [evalW]
      | succ fuel =>
        cases p with
        | var i =>
          unfold sanitize; split
          · rfl
          · rename_i hge
            have he : env.getD i [] = [] := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            simp only [evalW, List.length_nil, Nat.zero_le, ↓reduceIte, Nat.zero_add, he]
        | const w => rfl
        | unary op e =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d e env hlen]
        | binary op e₁ e₂ =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d e₁ env hlen]
          cases h1 : evalW fuel e₁ env with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨v₁, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d e₂ env hlen]
        | ite c t f =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d c env hlen]
          cases h1 : evalW fuel c env with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨vc, u₁⟩; dsimp only
            cases wordToBool vc with
            | true =>
              simp only [↓reduceIte]
              rw [(ih (fuel - u₁) (by omega)).1 d t env hlen]
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              rw [(ih (fuel - u₁) (by omega)).1 d f env hlen]
        | letE v body =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d v env hlen]
          cases h1 : evalW fuel v env with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨vv, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 (d + 1) body (vv :: env) (by simp; omega)]
        | loopBits xs init step =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d xs env hlen]
          cases h1 : evalW fuel xs env with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨bs, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d init env hlen]
            cases h2 : evalW (fuel - u₁) init env with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨acc₀, u₂⟩; dsimp only
              rw [(ih (fuel - u₁ - u₂) (by omega)).2 d bs step env acc₀ hlen]
        | simProg cE aE bE =>
          simp only [sanitize, evalW]; rw [(ih fuel (by omega)).1 d cE env hlen]
          cases h1 : evalW fuel cE env with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨c, u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).1 d aE env hlen]
            cases h2 : evalW (fuel - u₁) aE env with
            | none => rfl
            | some r2 =>
              rcases r2 with ⟨a, u₂⟩; dsimp only
              rw [(ih (fuel - u₁ - u₂) (by omega)).1 d bE env hlen]
    · intro d bs step env acc hlen
      cases bs with
      | nil => simp [evalLoop]
      | cons b bs =>
        cases fuel with
        | zero => simp [evalLoop]
        | succ fuel =>
          simp only [evalLoop]
          rw [(ih fuel (by omega)).1 (d + 2) step ([b] :: acc :: env) (by simp; omega)]
          cases h1 : evalW fuel step ([b] :: acc :: env) with
          | none => rfl
          | some r1 =>
            rcases r1 with ⟨acc', u₁⟩; dsimp only
            rw [(ih (fuel - u₁) (by omega)).2 d bs step env acc' hlen]

/-- Calling `sanitize 1 p` in any environment `x :: env` matches `evalW fuel p [x]` identically. -/
theorem evalW_sanitize_one (fuel : Nat) (p : WProg) (x : Word) (env : List Word) :
    evalW fuel (sanitize 1 p) (x :: env) = evalW fuel p [x] := by
  have h1 : evalW fuel (sanitize 1 p) (x :: env) = evalW fuel (sanitize 1 p) [x] := by
    apply (evalW_evalLoop_closedAt fuel).1 1 (sanitize 1 p) (x :: env) [x] (closedAt_sanitize 1 p)
    intro i hi
    cases i with
    | zero => rfl
    | succ _ => omega
  rw [h1]
  exact (evalW_evalLoop_sanitize fuel).1 1 p [x] (by simp)

/-- Capture-free 1-argument subroutine call `call1 p arg := letE arg (sanitize 1 p)`. -/
def call1 (p arg : WProg) : WProg := .letE arg (sanitize 1 p)

/-! ### Compositional Evaluation Judgments (`EvalTo`, `EvalLoopTo`) -/

/-- `EvalTo p env v u` means `p` evaluates in `env` to `(v, u)` for every fuel `≥ u`. -/
def EvalTo (p : WProg) (env : List Word) (v : Word) (u : Nat) : Prop :=
  ∀ fuel : Nat, u ≤ fuel → evalW fuel p env = some (v, u)

/-- `EvalLoopTo bs step env acc v u` means `evalLoop` evaluates to `(v, u)` for every fuel `≥ u`. -/
def EvalLoopTo (bs : Word) (step : WProg) (env : List Word) (acc v : Word) (u : Nat) : Prop :=
  ∀ fuel : Nat, u ≤ fuel → evalLoop fuel bs step env acc = some (v, u)

/-- Construct `EvalTo` from any halting `evalW` derivation at budget `B`, returning `u ≤ B`. -/
theorem evalTo_of_evalW {B : Nat} {p : WProg} {env : List Word} {v : Word} {u : Nat}
    (h : evalW B p env = some (v, u)) :
    ∀ fuel : Nat, B ≤ fuel → evalW fuel p env = some (v, u) :=
  fun _ hf => evalW_fuel_mono hf h

/-- `EvalTo` is upward-closed to a weaker step bound `B ≥ u` via `evalW B`. -/
theorem evalTo_apply {p : WProg} {env : List Word} {v : Word} {u B : Nat}
    (h : EvalTo p env v u) (hB : u ≤ B) : evalW B p env = some (v, u) :=
  h B hB

/-- `EvalTo` rule for `WProg.var`. -/
theorem evalTo_var (i : Nat) (env : List Word) :
    EvalTo (.var i) env (env.getD i []) 1 := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ _ => simp [evalW]

/-- `EvalTo` rule for `WProg.const`. -/
theorem evalTo_const (w : Word) (env : List Word) :
    EvalTo (.const w) env w (w.length + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel => simp [evalW, show w.length ≤ fuel by omega]

/-- `EvalTo` rule for `WProg.unary`. -/
theorem evalTo_unary {op : WUnOp} {e : WProg} {env : List Word} {v : Word} {u : Nat}
    (he : EvalTo e env v u) :
    EvalTo (.unary op e) env (evalWUnOp op v) (u + wUnOpCost op v) := by
  intro fuel hf
  have hc := wUnOpCost_pos op v
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, he fuel (by omega)]
    simp [show u + wUnOpCost op v ≤ fuel + 1 by omega]

/-- `EvalTo` rule for `WProg.binary`. -/
theorem evalTo_binary {op : WBinOp} {e₁ e₂ : WProg} {env : List Word}
    {v₁ v₂ : Word} {u₁ u₂ : Nat}
    (h1 : EvalTo e₁ env v₁ u₁) (h2 : EvalTo e₂ env v₂ u₂) :
    EvalTo (.binary op e₁ e₂) env (evalWBinOp op v₁ v₂) (u₁ + u₂ + wBinOpCost op v₁ v₂) := by
  intro fuel hf
  have hc := wBinOpCost_pos op v₁ v₂
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, h1 fuel (by omega), h2 (fuel - u₁) (by omega)]
    simp [show u₁ + u₂ + wBinOpCost op v₁ v₂ ≤ fuel + 1 by omega]

/-- `EvalTo` rule for `WProg.ite` when the condition evaluates to truthy. -/
theorem evalTo_ite_true {c t f : WProg} {env : List Word} {vc vt : Word} {uc ut : Nat}
    (hc : EvalTo c env vc uc) (hbool : wordToBool vc = true) (ht : EvalTo t env vt ut) :
    EvalTo (.ite c t f) env vt (uc + ut + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hc fuel (by omega), hbool, ↓reduceIte, ht (fuel - uc) (by omega)]

/-- `EvalTo` rule for `WProg.ite` when the condition evaluates to falsy. -/
theorem evalTo_ite_false {c t f : WProg} {env : List Word} {vc vf : Word} {uc uf : Nat}
    (hc : EvalTo c env vc uc) (hbool : wordToBool vc = false) (hf' : EvalTo f env vf uf) :
    EvalTo (.ite c t f) env vf (uc + uf + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hc fuel (by omega), hbool, Bool.false_eq_true, ↓reduceIte,
      hf' (fuel - uc) (by omega)]

/-- `EvalTo` rule for `WProg.letE`. -/
theorem evalTo_letE {v body : WProg} {env : List Word} {vv vb : Word} {uv ub : Nat}
    (hv : EvalTo v env vv uv) (hb : EvalTo body (vv :: env) vb ub) :
    EvalTo (.letE v body) env vb (uv + ub + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hv fuel (by omega), hb (fuel - uv) (by omega)]

/-- `EvalTo` rule for capture-free subroutine call `call1 p arg` when `evalW B p [va] = some (vp, up)`. -/
theorem evalTo_call1_of_evalW {p arg : WProg} {env : List Word} {va vp : Word} {ua up B : Nat}
    (harg : EvalTo arg env va ua) (hp : evalW B p [va] = some (vp, up)) :
    ∀ fuel : Nat, ua + B + 1 ≤ fuel → evalW fuel (call1 p arg) env = some (vp, ua + up + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [call1, evalW, harg fuel (by omega), evalW_sanitize_one]
    rw [evalW_fuel_mono (show B ≤ fuel - ua by omega) hp]

/-- `EvalTo` rule for `call1 p arg` when `EvalTo p [va] vp up`. -/
theorem evalTo_call1 {p arg : WProg} {env : List Word} {va vp : Word} {ua up : Nat}
    (harg : EvalTo arg env va ua) (hp : EvalTo p [va] vp up) :
    EvalTo (call1 p arg) env vp (ua + up + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [call1, evalW, harg fuel (by omega), evalW_sanitize_one, hp (fuel - ua) (by omega)]

/-- `EvalLoopTo` base case on `[]`. -/
theorem evalLoopTo_nil (step : WProg) (env : List Word) (acc : Word) :
    EvalLoopTo [] step env acc acc 0 := by
  intro fuel _
  simp [evalLoop]

/-- `EvalLoopTo` step case on `b :: bs`. -/
theorem evalLoopTo_cons {b : Bool} {bs : Word} {step : WProg} {env : List Word}
    {acc acc' res : Word} {u₁ u₂ : Nat}
    (hstep : EvalTo step ([b] :: acc :: env) acc' u₁)
    (hrest : EvalLoopTo bs step env acc' res u₂) :
    EvalLoopTo (b :: bs) step env acc res (u₁ + u₂ + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalLoop, hstep fuel (by omega), hrest (fuel - u₁) (by omega)]

/-- `EvalTo` rule for `WProg.loopBits`. -/
theorem evalTo_loopBits {xs init step : WProg} {env : List Word}
    {bs acc₀ res : Word} {u₁ u₂ u₃ : Nat}
    (hxs : EvalTo xs env bs u₁) (hinit : EvalTo init env acc₀ u₂)
    (hloop : EvalLoopTo bs step env acc₀ res u₃) :
    EvalTo (.loopBits xs init step) env res (u₁ + u₂ + u₃ + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hxs fuel (by omega), hinit (fuel - u₁) (by omega),
      hloop (fuel - u₁ - u₂) (by omega)]

/-- `EvalTo` rule for `WProg.simProg` when `c` encodes a program `p` that halts within `b.length`. -/
theorem evalTo_simProg_halts {cE aE bE p : WProg} {env : List Word}
    {c a b res : Word} {u₁ u₂ u₃ u₄ : Nat}
    (hc : EvalTo cE env c u₁) (ha : EvalTo aE env a u₂) (hb : EvalTo bE env b u₃)
    (hdec : decodeProg (valMSB c) = some p) (hsim : evalW b.length p [a] = some (res, u₄)) :
    EvalTo (.simProg cE aE bE) env res (u₁ + u₂ + u₃ + b.length + 1) := by
  intro fuel hf
  cases fuel with
  | zero => omega
  | succ fuel =>
    simp only [evalW, hc fuel (by omega), ha (fuel - u₁) (by omega),
      hb (fuel - u₁ - u₂) (by omega), show u₁ + u₂ + u₃ + b.length + 1 ≤ fuel + 1 by omega,
      ↓reduceIte, hdec, hsim]

/-! ## Section 4: Concrete Complexity Classes and Reducibility -/

/-- Program `p` computes `f : Word → Word` within time bound `T : Nat → Nat`. -/
def ComputesInTime (p : WProg) (f : Word → Word) (T : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ u ≤ T x.length, EvalTo p [x] (f x) u

/-- `f : Word → Word` is polynomial-time computable by a concrete clocked `WProg`. -/
def PolyTimeFn (f : Word → Word) : Prop :=
  ∃ (p : WProg) (c d : Nat), ComputesInTime p f (fun n => c * (n + 1) ^ d)

/-- Deterministic time class `DTIME(T)` over `WProg`. -/
def InDTIME (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WProg, ComputesInTime p (fun x => [L x]) T

/-- Nondeterministic time class with explicit witness length bound `W` and verifier time bound `T`.
The verifier `p` runs in environment `[x, w]` (`var 0 = x`, `var 1 = w`). -/
def InNTIMEWithWitness (W T : Nat → Nat) (L : Lang) : Prop :=
  ∃ p : WProg,
    (∀ x w : Word, w.length ≤ W x.length →
      ∃ (b : Bool) (u : Nat), u ≤ T x.length ∧ EvalTo p [x, w] [b] u) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ W x.length ∧
        ∃ u ≤ T x.length, EvalTo p [x, w] [true] u)

/-- Nondeterministic time class `NTIME(T)` over `WProg`: there exists a witness bound `W ≤ T`
and a verifier running in time `T(|x|)` on `[x, w]`. -/
def InNTIME (T : Nat → Nat) (L : Lang) : Prop :=
  ∃ W : Nat → Nat, (∀ n : Nat, W n ≤ T n) ∧ InNTIMEWithWitness W T L

/-- Deterministic polynomial time `P`. -/
def InP (L : Lang) : Prop := ∃ c d : Nat, InDTIME (fun n => c * (n + 1) ^ d) L

/-- Nondeterministic polynomial time `NP` with explicit polynomial witness and time bounds. -/
def InNP (L : Lang) : Prop :=
  ∃ cw dw c d : Nat,
    InNTIMEWithWitness (fun n => cw * (n + 1) ^ dw) (fun n => c * (n + 1) ^ d) L

/-- Deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop := ∃ c : Nat, InDTIME (fun n => 2 ^ (c * (n + 1))) L

/-- Nondeterministic linear-exponential time `NE = NTIME(2^{O(n)})`. -/
def InNE (L : Lang) : Prop :=
  ∃ cw c : Nat,
    InNTIMEWithWitness (fun n => 2 ^ (cw * (n + 1))) (fun n => 2 ^ (c * (n + 1))) L

/-- Deterministic polynomial-exponential time `EXP = DTIME(2^{n^{O(1)}})`. -/
def InEXP (L : Lang) : Prop := ∃ c d : Nat, InDTIME (fun n => 2 ^ (c * (n + 1) ^ d)) L

/-- Nondeterministic polynomial-exponential time `NEXP = NTIME(2^{n^{O(1)}})`. -/
def InNEXP (L : Lang) : Prop :=
  ∃ cw dw c d : Nat,
    InNTIMEWithWitness (fun n => 2 ^ (cw * (n + 1) ^ dw)) (fun n => 2 ^ (c * (n + 1) ^ d)) L

/-- Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def RedM (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyTimeFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time isomorphism (`P`-isomorphism) between languages `A` and `B`: a bijection
`f : Word ↔ Word` with both `f` and `f⁻¹` in `PolyTimeFn`. -/
def PIsomorphic (A B : Lang) : Prop :=
  ∃ f g : Word → Word,
    PolyTimeFn f ∧ PolyTimeFn g ∧
    (∀ x : Word, g (f x) = x) ∧
    (∀ y : Word, f (g y) = y) ∧
    (∀ x : Word, A x = B (f x))

/-- Calling `sanitize 2 p` in any environment `x :: w :: env` matches `evalW fuel p [x, w]`. -/
theorem evalW_sanitize_two (fuel : Nat) (p : WProg) (x w : Word) (env : List Word) :
    evalW fuel (sanitize 2 p) (x :: w :: env) = evalW fuel p [x, w] := by
  have h1 : evalW fuel (sanitize 2 p) (x :: w :: env) = evalW fuel (sanitize 2 p) [x, w] := by
    apply (evalW_evalLoop_closedAt fuel).1 2 (sanitize 2 p) (x :: w :: env) [x, w]
      (closedAt_sanitize 2 p)
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      cases i with
      | zero => rfl
      | succ _ => omega
  rw [h1]
  exact (evalW_evalLoop_sanitize fuel).1 2 p [x, w] (by simp)

/-- Capture-free 2-argument subroutine call `call2 p argX argW`, invoking `p` with `var 0 = argX`
and `var 1 = argW` in any enclosing environment. -/
def call2 (p argX argW : WProg) : WProg :=
  .letE (.binary .pairW argX argW)
    (.letE (.unary .sndW (.var 0))
      (.letE (.unary .fstW (.var 1)) (sanitize 2 p)))

/-- `EvalTo` rule for `call2 p argX argW`. -/
theorem evalTo_call2 {p argX argW : WProg} {env : List Word}
    {vx vw vp : Word} {ux uw up : Nat}
    (hx : EvalTo argX env vx ux) (hw : EvalTo argW env vw uw) (hp : EvalTo p [vx, vw] vp up) :
    EvalTo (call2 p argX argW) env vp
      (ux + uw + (2 * vx.length + vw.length + 2) +
        (1 + (2 * vx.length + vw.length + 2)) +
        (1 + (2 * vx.length + vw.length + 2)) + up + 3) := by
  have hpair : EvalTo (.binary .pairW argX argW) env (pairWord vx vw)
      (ux + uw + (2 * vx.length + vw.length + 2)) := by
    simpa [evalWBinOp, wBinOpCost] using evalTo_binary (op := .pairW) hx hw
  have hsnd : EvalTo (.unary .sndW (.var 0)) (pairWord vx vw :: env) vw
      (1 + (2 * vx.length + vw.length + 2)) := by
    have := evalTo_unary (op := .sndW) (evalTo_var 0 (pairWord vx vw :: env))
    simpa [evalWUnOp, wUnOpCost, pairWord_length] using this
  have hfst : EvalTo (.unary .fstW (.var 1)) (vw :: pairWord vx vw :: env) vx
      (1 + (2 * vx.length + vw.length + 2)) := by
    have := evalTo_unary (op := .fstW) (evalTo_var 1 (vw :: pairWord vx vw :: env))
    simpa [evalWUnOp, wUnOpCost, pairWord_length] using this
  have hp' : EvalTo (sanitize 2 p) (vx :: vw :: pairWord vx vw :: env) vp up := by
    intro fuel hf
    rw [evalW_sanitize_two]
    exact hp fuel hf
  have hbody := evalTo_letE hpair (evalTo_letE hsnd (evalTo_letE hfst hp'))
  have hEq : (ux + uw + (2 * vx.length + vw.length + 2) +
      ((1 + (2 * vx.length + vw.length + 2)) + ((1 + (2 * vx.length + vw.length + 2)) + up + 1) + 1) + 1) =
      (ux + uw + (2 * vx.length + vw.length + 2) + (1 + (2 * vx.length + vw.length + 2)) +
        (1 + (2 * vx.length + vw.length + 2)) + up + 3) := by omega
  simpa [call2, hEq] using hbody

/-- Monotonicity of `ComputesInTime` in the time bound. -/
theorem computesInTime_mono {p : WProg} {f : Word → Word} {T₁ T₂ : Nat → Nat}
    (h : ComputesInTime p f T₁) (hle : ∀ n, T₁ n ≤ T₂ n) : ComputesInTime p f T₂ := by
  intro x
  rcases h x with ⟨u, hu, he⟩
  exact ⟨u, le_trans hu (hle x.length), he⟩

/-- Monotonicity of `InDTIME` in the time bound. -/
theorem inDTIME_mono {T₁ T₂ : Nat → Nat} {L : Lang}
    (h : InDTIME T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) : InDTIME T₂ L := by
  rcases h with ⟨p, hp⟩
  exact ⟨p, computesInTime_mono hp hle⟩

/-- Composition of two polynomial-time functions is polynomial-time. -/
theorem polyTimeFn_comp {f g : Word → Word} (hf : PolyTimeFn f) (hg : PolyTimeFn g) :
    PolyTimeFn (fun x => g (f x)) := by
  rcases hf with ⟨pf, cf, df, hpf⟩
  rcases hg with ⟨pg, cg, dg, hpg⟩
  refine ⟨call1 pg pf, cg * (cf + 2) ^ dg + cf + 2, (df + 1) * dg + df + 1, fun x => ?_⟩
  rcases hpf x with ⟨uf, huf, hef⟩
  rcases hpg (f x) with ⟨ug, hug, heg⟩
  have hlen : (f x).length ≤ x.length + uf :=
    evalW_singleton_length_le (hef uf le_rfl)
  refine ⟨uf + ug + 1, ?_, evalTo_call1 hef heg⟩
  have hpow_x : x.length + 1 ≤ (x.length + 1) ^ (df + 1) :=
    Nat.le_self_pow (by omega) _
  have hpow_df : (x.length + 1) ^ df ≤ (x.length + 1) ^ (df + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h1 : (f x).length + 1 ≤ (cf + 2) * (x.length + 1) ^ (df + 1) := by
    have huf1 : uf ≤ cf * (x.length + 1) ^ (df + 1) :=
      le_trans huf (Nat.mul_le_mul_left cf hpow_df)
    nlinarith
  have h2 : ((f x).length + 1) ^ dg ≤ (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) := by
    calc ((f x).length + 1) ^ dg
        ≤ ((cf + 2) * (x.length + 1) ^ (df + 1)) ^ dg := Nat.pow_le_pow_left h1 dg
      _ = (cf + 2) ^ dg * ((x.length + 1) ^ (df + 1)) ^ dg := Nat.mul_pow _ _ _
      _ = (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) := by rw [← Nat.pow_mul]
  have h3 : (x.length + 1) ^ ((df + 1) * dg) ≤ (x.length + 1) ^ ((df + 1) * dg + df + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (x.length + 1) ^ df ≤ (x.length + 1) ^ ((df + 1) * dg + df + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h5 : 1 ≤ (x.length + 1) ^ ((df + 1) * dg + df + 1) := Nat.one_le_pow _ _ (by omega)
  have hug' : ug ≤ cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg + df + 1) := by
    calc ug ≤ cg * ((f x).length + 1) ^ dg := hug
      _ ≤ cg * ((cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg)) := Nat.mul_le_mul_left cg h2
      _ = cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg) := by ring
      _ ≤ cg * (cf + 2) ^ dg * (x.length + 1) ^ ((df + 1) * dg + df + 1) := Nat.mul_le_mul_left _ h3
  have huf' : uf ≤ cf * (x.length + 1) ^ ((df + 1) * dg + df + 1) :=
    le_trans huf (Nat.mul_le_mul_left cf h4)
  nlinarith

/-- Every `InDTIME T` language lies in `InNTIMEWithWitness (fun _ => 0) T` (zero overhead). -/
theorem inDTIME_subset_inNTIMEWithWitness {T : Nat → Nat} {L : Lang} (hL : InDTIME T L) :
    InNTIMEWithWitness (fun _ => 0) T L := by
  rcases hL with ⟨p, hp⟩
  refine ⟨sanitize 1 p, ?_, ?_⟩
  · intro x w _
    rcases hp x with ⟨u, hu, he⟩
    refine ⟨L x, u, hu, fun fuel hf => ?_⟩
    rw [evalW_sanitize_one]
    exact he fuel hf
  · intro x
    rcases hp x with ⟨u, hu, he⟩
    constructor
    · intro hLx
      refine ⟨[], by simp, u, hu, fun fuel hf => ?_⟩
      rw [evalW_sanitize_one, ← hLx]
      exact he fuel hf
    · rintro ⟨w, _, u', _, he'⟩
      have h1 := he' u' le_rfl
      rw [evalW_sanitize_one] at h1
      have h2 := he u le_rfl
      have ⟨hv, _⟩ := evalW_deterministic h1 h2
      injection hv with hb
      exact hb.symm

/-- Every `InDTIME T` language lies in `InNTIME T`. -/
theorem inDTIME_subset_inNTIME {T : Nat → Nat} {L : Lang} (hL : InDTIME T L) : InNTIME T L :=
  ⟨fun _ => 0, fun _ => Nat.zero_le _, inDTIME_subset_inNTIMEWithWitness hL⟩

/-- `InP ⊆ InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨c, d, h⟩
  refine ⟨0, 0, c, d, ?_⟩
  have := inDTIME_subset_inNTIMEWithWitness h
  simpa using this

/-- `InE ⊆ InNE`. -/
theorem inE_subset_inNE {L : Lang} (hL : InE L) : InNE L := by
  rcases hL with ⟨c, h⟩
  refine ⟨0, c, ?_⟩
  rcases h with ⟨p, hp⟩
  refine ⟨sanitize 1 p, ?_, ?_⟩
  · intro x w _
    rcases hp x with ⟨u, hu, he⟩
    refine ⟨L x, u, hu, fun fuel hf => ?_⟩
    rw [evalW_sanitize_one]; exact he fuel hf
  · intro x
    rcases hp x with ⟨u, hu, he⟩
    constructor
    · intro hLx
      refine ⟨[], by simp, u, hu, fun fuel hf => ?_⟩
      rw [evalW_sanitize_one, ← hLx]; exact he fuel hf
    · rintro ⟨w, _, u', _, he'⟩
      have h1 := he' u' le_rfl
      rw [evalW_sanitize_one] at h1
      have ⟨hv, _⟩ := evalW_deterministic h1 (he u le_rfl)
      injection hv with hb
      exact hb.symm

/-- `InP ⊆ InE`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨c, d, h⟩
  refine ⟨c + d + 2, inDTIME_mono h (fun n => ?_)⟩
  have h1 : n + 1 ≤ 2 ^ (n + 1) := Nat.lt_two_pow_self.le
  have h2 : (n + 1) ^ d ≤ 2 ^ (d * (n + 1)) := by
    calc (n + 1) ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left h1 d
      _ = 2 ^ ((n + 1) * d) := (Nat.pow_mul 2 _ _).symm
      _ = 2 ^ (d * (n + 1)) := by ring_nf
  have hc : c ≤ 2 ^ (c * (n + 1)) := by
    calc c ≤ 2 ^ c := Nat.lt_two_pow_self.le
      _ ≤ 2 ^ (c * (n + 1)) := Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega))
  calc c * (n + 1) ^ d ≤ 2 ^ (c * (n + 1)) * 2 ^ (d * (n + 1)) := Nat.mul_le_mul hc h2
    _ = 2 ^ (c * (n + 1) + d * (n + 1)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ ((c + d + 2) * (n + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- `InE ⊆ InEXP`. -/
theorem inE_subset_inEXP {L : Lang} (hL : InE L) : InEXP L := by
  rcases hL with ⟨c, h⟩
  exact ⟨c, 1, by simpa using h⟩

/-- `InP` is closed under polynomial-time many-one reductions (`RedM`). -/
theorem inP_of_redM {A B : Lang} (hred : RedM A B) (hB : InP B) : InP A := by
  rcases hred with ⟨f, hf, hiff⟩
  rcases hB with ⟨c, d, pB, hpB⟩
  have hcomp := polyTimeFn_comp hf ⟨pB, c, d, hpB⟩
  rcases hcomp with ⟨p, c', d', hp⟩
  refine ⟨c', d', p, fun x => ?_⟩
  rcases hp x with ⟨u, hu, he⟩
  refine ⟨u, hu, ?_⟩
  dsimp only
  rw [hiff x]
  exact he

/-! ## Section 5: `P`-Printable and `P`-Rankable Sets and the Structural Lattice -/

/-- A language `S` is `P`-printable when a clocked `WProg` prints the exact shortlex-sorted list
`encodeWordList (sliceLe S n)` on unary input `1^n` in polynomial time. -/
def IsPPrintable (S : Lang) : Prop :=
  ∃ (p : WProg) (c d : Nat),
    ∀ n : Nat, ∃ u ≤ c * (n + 1) ^ d,
      EvalTo p [tally n] (encodeWordList (sliceLe S n)) u

/-- Exact shortlex ranking function `rankOf S w := |{u ∈ S | u ≤_shortlex w}|`. -/
def rankOf (S : Lang) (w : Word) : Nat :=
  ((sliceLe S w.length).filter (fun u => shortlexLeBool u w)).length

/-- A language `S` is `P`-rankable when `w ↦ natToBin (rankOf S w)` is polynomial-time computable
by a clocked `WProg`. -/
def IsPRankable (S : Lang) : Prop :=
  PolyTimeFn (fun w => natToBin (rankOf S w))

/-- Every `P`-printable language is polynomially sparse (directly from the bit-charge output-length
invariant `evalW_singleton_length_le`). -/
theorem isPPrintable_implies_isSparse {S : Lang} (hS : IsPPrintable S) : IsSparse S := by
  rcases hS with ⟨p, c, d, hp⟩
  refine ⟨c + 1, d + 1, fun n => ?_⟩
  rcases hp n with ⟨u, hu, he⟩
  have hlen := evalW_singleton_length_le (he u le_rfl)
  rw [tally_length] at hlen
  have hlist := length_le_encodeWordList_length (sliceLe S n)
  have h1 : n ≤ (n + 1) ^ (d + 1) := le_trans (Nat.le_succ n) (Nat.le_self_pow (by omega) _)
  have h2 : (n + 1) ^ d ≤ (n + 1) ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  change (sliceLe S n).length ≤ (c + 1) * (n + 1) ^ (d + 1)
  nlinarith

/-- Generic `WProg` step for scanning an encoded list `rem = fstW acc` for membership of `var 3`
(`w`), keeping `acc = pairWord rem [found]`. -/
def progListMemStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.ite (.unary .isNil (.var 0))
      (.var 2)
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.ite (.binary .eqWord (.var 1) (.var 6))
            (.binary .pairW (.var 0) (.const [true]))
            (.binary .pairW (.var 0) (.unary .sndW (.var 4)))))))

/-- 2-argument `WProg` deciding membership in an encoded word list (`var 0 = L`, `var 1 = w`). -/
def progListMem : WProg :=
  .unary .sndW
    (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [false])) progListMemStep)

/-- Loop invariant for `progListMemStep` scanning `ws` with remaining budget `bs`. -/
theorem evalLoop_progListMemStep (bs : Word) (L w : Word) (ws : List Word) (found : Bool)
    (hge : ws.length ≤ bs.length) (hleL : (encodeWordList ws).length ≤ L.length) :
    ∃ u ≤ bs.length * (15 * L.length + w.length + 30),
      EvalLoopTo bs progListMemStep [L, w]
        (pairWord (encodeWordList ws) [found])
        (pairWord [] [found || decide (w ∈ ws)]) u := by
  induction bs generalizing ws found with
  | nil =>
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hge)
    subst hnil
    exact ⟨0, by simp, by simpa [encodeWordList] using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    cases ws with
    | nil =>
      have hacc : EvalTo progListMemStep ([b] :: pairWord [] [found] :: [L, w])
          (pairWord [] [found])
          ((1 + ((pairWord [] [found]).length + 1)) +
            (((1 + 1) + 1 + 1) + 1)) := by
        have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: pairWord [] [found] :: [L, w]) []
            (1 + ((pairWord [] [found]).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost] using
            evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: pairWord [] [found] :: [L, w]))
        have hnil : EvalTo (.unary .isNil (.var 0)) ([] :: [b] :: pairWord [] [found] :: [L, w])
            [true] (1 + 1) := by
          simpa [evalWUnOp, wUnOpCost] using
            evalTo_unary (op := .isNil) (evalTo_var 0 ([] :: [b] :: pairWord [] [found] :: [L, w]))
        have hret := evalTo_var 2 ([] :: [b] :: pairWord [] [found] :: [L, w])
        have hite := evalTo_ite_true (f := .letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.ite (.binary .eqWord (.var 1) (.var 6))
              (.binary .pairW (.var 0) (.const [true]))
              (.binary .pairW (.var 0) (.unary .sndW (.var 4)))))) hnil rfl hret
        have hlet := evalTo_letE hrem hite
        simpa [progListMemStep] using hlet
      rcases ih [] found (by simp) (by simp [encodeWordList]) with ⟨u₂, hu₂, hrest⟩
      refine ⟨_ + u₂ + 1, ?_, evalLoopTo_cons hacc hrest⟩
      simp only [pairWord_length, List.length_nil, List.length_cons]
      nlinarith
    | cons hd tl =>
      set enc := encodeWordList (hd :: tl)
      set encTl := encodeWordList tl
      have hne_nil : enc.isEmpty = false := by
        cases he : enc with
        | nil =>
          have := congrArg List.length he
          simp [enc, encodeWordList] at this
        | cons _ _ => rfl
      have henc_len : enc.length = 2 * hd.length + encTl.length + 1 := by
        simp [enc, encTl, encodeWordList]
      have hhd_le : hd.length ≤ L.length := by omega
      have htl_le : encTl.length ≤ L.length := by omega
      have hacc_len : (pairWord enc [found]).length = 2 * enc.length + 2 := by
        simp [pairWord_length]
      have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: pairWord enc [found] :: [L, w]) enc
          (1 + (2 * enc.length + 3)) := by
        simpa [evalWUnOp, wUnOpCost, hacc_len] using
          evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: pairWord enc [found] :: [L, w]))
      have hisNil : EvalTo (.unary .isNil (.var 0)) (enc :: [b] :: pairWord enc [found] :: [L, w])
          [false] 2 := by
        simpa [evalWUnOp, wUnOpCost, hne_nil] using
          evalTo_unary (op := .isNil) (evalTo_var 0 (enc :: [b] :: pairWord enc [found] :: [L, w]))
      have hhd : EvalTo (.unary .fstW (.var 0)) (enc :: [b] :: pairWord enc [found] :: [L, w]) hd
          (1 + (enc.length + 1)) := by
        have := evalTo_unary (op := .fstW)
          (evalTo_var 0 (enc :: [b] :: pairWord enc [found] :: [L, w]))
        simpa [evalWUnOp, wUnOpCost, enc, encodeWordList] using this
      have htl : EvalTo (.unary .sndW (.var 1))
          (hd :: enc :: [b] :: pairWord enc [found] :: [L, w]) encTl (1 + (enc.length + 1)) := by
        have := evalTo_unary (op := .sndW)
          (evalTo_var 1 (hd :: enc :: [b] :: pairWord enc [found] :: [L, w]))
        simpa [evalWUnOp, wUnOpCost, enc, encodeWordList] using this
      set env3 := encTl :: hd :: enc :: [b] :: pairWord enc [found] :: [L, w]
      have heqE : EvalTo (.binary .eqWord (.var 1) (.var 6)) env3 [hd == w]
          (1 + 1 + (max hd.length w.length + 1)) := by
        simpa [evalWBinOp, wBinOpCost, env3] using
          evalTo_binary (op := .eqWord) (evalTo_var 1 env3) (evalTo_var 6 env3)
      by_cases hhw : hd = w
      · subst hhw
        have htrue : EvalTo (.binary .pairW (.var 0) (.const [true])) env3 (pairWord encTl [true])
            (1 + 2 + (2 * encTl.length + 1 + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env3] using
            evalTo_binary (op := .pairW) (evalTo_var 0 env3) (evalTo_const [true] env3)
        have hite := evalTo_ite_true
          (f := .binary .pairW (.var 0) (.unary .sndW (.var 4))) heqE (by simp) htrue
        have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
          (evalTo_letE hhd (evalTo_letE htl hite)))
        rcases ih tl true (by simp at hge; omega) htl_le with ⟨u₂, hu₂, hrest⟩
        have hbool : (found || decide (hd ∈ hd :: tl)) = (true || decide (hd ∈ tl)) := by simp
        rw [hbool]
        refine ⟨_ + u₂ + 1, ?_, evalLoopTo_cons (by simpa [progListMemStep] using hstep) hrest⟩
        simp only [List.length_cons]
        have hmax : max hd.length hd.length ≤ L.length + hd.length := by omega
        nlinarith
      · have hbeq : (hd == w) = false := beq_false_of_ne hhw
        have hsnd : EvalTo (.unary .sndW (.var 4)) env3 [found] (1 + (2 * enc.length + 3)) := by
          simpa [evalWUnOp, wUnOpCost, env3, hacc_len] using
            evalTo_unary (op := .sndW) (evalTo_var 4 env3)
        have hfalse : EvalTo (.binary .pairW (.var 0) (.unary .sndW (.var 4))) env3
            (pairWord encTl [found]) (1 + (1 + (2 * enc.length + 3)) + (2 * encTl.length + 1 + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env3] using
            evalTo_binary (op := .pairW) (evalTo_var 0 env3) hsnd
        have hite := evalTo_ite_false
          (t := .binary .pairW (.var 0) (.const [true])) heqE (by simp [hbeq]) hfalse
        have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
          (evalTo_letE hhd (evalTo_letE htl hite)))
        rcases ih tl found (by simp at hge; omega) htl_le with ⟨u₂, hu₂, hrest⟩
        have hbool : (found || decide (w ∈ hd :: tl)) = (found || decide (w ∈ tl)) := by
          have : w ≠ hd := fun h => hhw h.symm
          simp [this]
        rw [hbool]
        refine ⟨_ + u₂ + 1, ?_, evalLoopTo_cons (by simpa [progListMemStep] using hstep) hrest⟩
        simp only [List.length_cons]
        have hmax : max hd.length w.length ≤ L.length + w.length := by omega
        nlinarith

/-- Evaluation of `progListMem` on `[encodeWordList ws, w]`. -/
theorem evalTo_progListMem (ws : List Word) (w : Word) :
    ∃ u ≤ (encodeWordList ws).length * (15 * (encodeWordList ws).length + w.length + 30) +
        4 * (encodeWordList ws).length + 20,
      EvalTo progListMem [encodeWordList ws, w] [decide (w ∈ ws)] u := by
  set L := encodeWordList ws
  have hxs := evalTo_var 0 [L, w]
  have hinit : EvalTo (.binary .pairW (.var 0) (.const [false])) [L, w] (pairWord L [false])
      (1 + 2 + (2 * L.length + 1 + 2)) := by
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_var 0 [L, w]) (evalTo_const [false] [L, w])
  rcases evalLoop_progListMemStep L L w ws false (length_le_encodeWordList_length ws) le_rfl
    with ⟨uL, huL, hloop⟩
  have hlp := evalTo_loopBits hxs hinit hloop
  have hout : EvalTo progListMem [L, w] [false || decide (w ∈ ws)]
      ((1 + (1 + 2 + (2 * L.length + 1 + 2)) + uL + 1) + ((pairWord [] [false || decide (w ∈ ws)]).length + 1)) := by
    simpa [progListMem, evalWUnOp, wUnOpCost] using evalTo_unary (op := .sndW) hlp
  refine ⟨_, ?_, by simpa using hout⟩
  omega

/-- Every `P`-printable language is decidable in deterministic polynomial time (`InP`). -/
theorem isPPrintable_implies_inP {S : Lang} (hS : IsPPrintable S) : InP S := by
  rcases hS with ⟨p, c, d, hp⟩
  refine ⟨30 * (c + 2) ^ 2 + 100, 2 * (d + 1) + 2,
    call2 progListMem (call1 p (.unary .toUnaryLen (.var 0))) (.var 0), fun x => ?_⟩
  rcases hp x.length with ⟨up, hup, hep⟩
  set L := encodeWordList (sliceLe S x.length)
  have hLlen : L.length ≤ x.length + up := by
    have := evalW_singleton_length_le (hep up le_rfl)
    simpa [tally_length] using this
  have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally x.length) (1 + (x.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
  have hprint := evalTo_call1 htoU hep
  rcases evalTo_progListMem (sliceLe S x.length) x with ⟨um, hum, hmem⟩
  have hcall := evalTo_call2 hprint (evalTo_var 0 [x]) hmem
  have hdec : decide (x ∈ sliceLe S x.length) = S x := by
    cases hSx : S x <;> simp [hSx]
  rw [hdec] at hcall
  refine ⟨_, ?_, hcall⟩
  set m := x.length + 1
  have hupm : up ≤ c * m ^ d := hup
  have hm_pow : m ≤ m ^ (d + 1) := Nat.le_self_pow (by omega) m
  have hd_pow : m ^ d ≤ m ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hL_bound : L.length ≤ (c + 1) * m ^ (d + 1) := by
    have : x.length ≤ m ^ (d + 1) := by omega
    nlinarith
  have hL2 : L.length * L.length ≤ (c + 1) ^ 2 * m ^ (2 * (d + 1)) := by
    calc L.length * L.length ≤ ((c + 1) * m ^ (d + 1)) * ((c + 1) * m ^ (d + 1)) :=
          Nat.mul_le_mul hL_bound hL_bound
      _ = (c + 1) ^ 2 * (m ^ (d + 1) * m ^ (d + 1)) := by ring
      _ = (c + 1) ^ 2 * m ^ (2 * (d + 1)) := by
        rw [← pow_add, show d + 1 + (d + 1) = 2 * (d + 1) by omega]
  have hpow1 : m ^ (d + 1) ≤ m ^ (2 * (d + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : m ^ (2 * (d + 1)) ≤ m ^ (2 * (d + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h1le : 1 ≤ m ^ (2 * (d + 1) + 2) := Nat.one_le_pow _ _ (by omega)
  have hLm : L.length * x.length ≤ (c + 1) * m ^ (2 * (d + 1) + 2) := by
    calc L.length * x.length ≤ ((c + 1) * m ^ (d + 1)) * m := Nat.mul_le_mul hL_bound (by omega)
      _ = (c + 1) * (m ^ (d + 1) * m) := by ring
      _ ≤ (c + 1) * m ^ (2 * (d + 1) + 2) := by
        apply Nat.mul_le_mul_left
        rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hc2 : (c + 1) ^ 2 ≤ (c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc1 : c + 1 ≤ (c + 2) ^ 2 := by nlinarith
  have hprod : L.length * (15 * L.length + x.length + 30) =
      15 * (L.length * L.length) + L.length * x.length + 30 * L.length := by ring
  have hum' : um ≤ L.length * (15 * L.length + x.length + 30) + 4 * L.length + 20 := hum
  simp only [List.getD_cons_zero]
  have hm_eq : x.length + 1 = m := rfl
  rw [hm_eq]
  nlinarith

/-- Loop body for `progListRank`: scans `rem = fstW acc` and increments binary counter
`cnt = sndW acc` whenever `hd ≤_shortlex w` (`!shortlexLt w hd`). -/
def progListRankStep : WProg :=
  .letE (.unary .fstW (.var 1))
    (.ite (.unary .isNil (.var 0))
      (.var 2)
      (.letE (.unary .fstW (.var 0))
        (.letE (.unary .sndW (.var 1))
          (.letE (.unary .sndW (.var 4))
            (.ite (.unary .notBit (.binary .shortlexLt (.var 7) (.var 2)))
              (.binary .pairW (.var 1) (.unary .incBin (.var 0)))
              (.binary .pairW (.var 1) (.var 0)))))))

/-- 2-argument `WProg` computing `natToBin ((ws.filter (fun u => shortlexLeBool u w)).length)`
from `[encodeWordList ws, w]`. -/
def progListRank : WProg :=
  .unary .sndW
    (.loopBits (.var 0) (.binary .pairW (.var 0) (.const [])) progListRankStep)

/-- Loop invariant for `progListRankStep`. -/
theorem evalLoop_progListRankStep (bs : Word) (L w : Word) (ws : List Word) (cnt : Nat)
    (hge : ws.length ≤ bs.length) (hleL : (encodeWordList ws).length ≤ L.length)
    (hcnt : cnt + ws.length ≤ L.length) :
    ∃ u ≤ bs.length * (22 * L.length + w.length + 40),
      EvalLoopTo bs progListRankStep [L, w]
        (pairWord (encodeWordList ws) (natToBin cnt))
        (pairWord [] (natToBin (cnt + (ws.filter (fun u => shortlexLeBool u w)).length))) u := by
  induction bs generalizing ws cnt with
  | nil =>
    have hnil : ws = [] := List.eq_nil_of_length_eq_zero (by simpa using hge)
    subst hnil
    exact ⟨0, by simp, by simpa [encodeWordList] using evalLoopTo_nil _ _ _⟩
  | cons b bs ih =>
    have hclen : (natToBin cnt).length ≤ L.length :=
      le_trans (natToBin_length_le_self cnt) (by omega)
    cases ws with
    | nil =>
      set acc := pairWord [] (natToBin cnt)
      have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: acc :: [L, w]) []
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: acc :: [L, w]))
      have hisNil : EvalTo (.unary .isNil (.var 0)) ([] :: [b] :: acc :: [L, w]) [true] 2 := by
        simpa [evalWUnOp, wUnOpCost] using
          evalTo_unary (op := .isNil) (evalTo_var 0 ([] :: [b] :: acc :: [L, w]))
      have hstep := evalTo_letE hrem (evalTo_ite_true
        (f := .letE (.unary .fstW (.var 0))
          (.letE (.unary .sndW (.var 1))
            (.letE (.unary .sndW (.var 4))
              (.ite (.unary .notBit (.binary .shortlexLt (.var 7) (.var 2)))
                (.binary .pairW (.var 1) (.unary .incBin (.var 0)))
                (.binary .pairW (.var 1) (.var 0))))))
        hisNil rfl (evalTo_var 2 ([] :: [b] :: acc :: [L, w])))
      rcases ih [] cnt (by simp) (by simp [encodeWordList]) (by omega) with ⟨u₂, hu₂, hrest⟩
      refine ⟨_ + u₂ + 1, ?_,
        evalLoopTo_cons (by simpa [progListRankStep, acc, encodeWordList] using hstep) hrest⟩
      simp only [List.length_cons]
      nlinarith
    | cons hd tl =>
      set enc := encodeWordList (hd :: tl)
      set encTl := encodeWordList tl
      set acc := pairWord enc (natToBin cnt)
      have hne_nil : enc.isEmpty = false := by
        cases he : enc with
        | nil =>
          have := congrArg List.length he
          simp [enc, encodeWordList] at this
        | cons _ _ => rfl
      have henc_len : enc.length = 2 * hd.length + encTl.length + 1 := by
        simp [enc, encTl, encodeWordList]
      have hhd_le : hd.length ≤ L.length := by omega
      have htl_le : encTl.length ≤ L.length := by omega
      have hacc_len : acc.length = 2 * enc.length + (natToBin cnt).length + 1 := by
        simp [acc, pairWord_length]
      have hrem : EvalTo (.unary .fstW (.var 1)) ([b] :: acc :: [L, w]) enc
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .fstW) (evalTo_var 1 ([b] :: acc :: [L, w]))
      have hisNil : EvalTo (.unary .isNil (.var 0)) (enc :: [b] :: acc :: [L, w]) [false] 2 := by
        simpa [evalWUnOp, wUnOpCost, hne_nil] using
          evalTo_unary (op := .isNil) (evalTo_var 0 (enc :: [b] :: acc :: [L, w]))
      have hhd : EvalTo (.unary .fstW (.var 0)) (enc :: [b] :: acc :: [L, w]) hd
          (1 + (enc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, enc, encodeWordList] using
          evalTo_unary (op := .fstW) (evalTo_var 0 (enc :: [b] :: acc :: [L, w]))
      have htl : EvalTo (.unary .sndW (.var 1)) (hd :: enc :: [b] :: acc :: [L, w]) encTl
          (1 + (enc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, enc, encodeWordList] using
          evalTo_unary (op := .sndW) (evalTo_var 1 (hd :: enc :: [b] :: acc :: [L, w]))
      have hcntE : EvalTo (.unary .sndW (.var 4)) (encTl :: hd :: enc :: [b] :: acc :: [L, w])
          (natToBin cnt) (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .sndW) (evalTo_var 4 (encTl :: hd :: enc :: [b] :: acc :: [L, w]))
      set env4 := natToBin cnt :: encTl :: hd :: enc :: [b] :: acc :: [L, w]
      have hltE : EvalTo (.binary .shortlexLt (.var 7) (.var 2)) env4 [shortlexLtBool w hd]
          (1 + 1 + (max w.length hd.length + 1)) := by
        simpa [evalWBinOp, wBinOpCost, env4] using
          evalTo_binary (op := .shortlexLt) (evalTo_var 7 env4) (evalTo_var 2 env4)
      have hcond : EvalTo (.unary .notBit (.binary .shortlexLt (.var 7) (.var 2))) env4
          [!shortlexLtBool w hd] (1 + 1 + (max w.length hd.length + 1) + 1) := by
        simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .notBit) hltE
      have hle_eq : (!shortlexLtBool w hd) = shortlexLeBool hd w := by
        unfold shortlexLtBool shortlexLeBool
        by_cases h : dyadic hd ≤ dyadic w
        · have h' : ¬ dyadic w < dyadic hd := by omega
          simp [h, h']
        · have h' : dyadic w < dyadic hd := by omega
          simp [h, h']
      cases hleB : shortlexLeBool hd w with
      | true =>
        have hinc : EvalTo (.unary .incBin (.var 0)) env4 (natToBin (cnt + 1))
            (1 + ((natToBin cnt).length + 1)) := by
          simpa [evalWUnOp, wUnOpCost, env4, valMSB_natToBin] using
            evalTo_unary (op := .incBin) (evalTo_var 0 env4)
        have hpair : EvalTo (.binary .pairW (.var 1) (.unary .incBin (.var 0))) env4
            (pairWord encTl (natToBin (cnt + 1)))
            (1 + (1 + ((natToBin cnt).length + 1)) +
              (2 * encTl.length + (natToBin (cnt + 1)).length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env4] using
            evalTo_binary (op := .pairW) (evalTo_var 1 env4) hinc
        have hite := evalTo_ite_true
          (f := .binary .pairW (.var 1) (.var 0)) hcond (by simp [hle_eq, hleB]) hpair
        have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
          (evalTo_letE hhd (evalTo_letE htl (evalTo_letE hcntE hite))))
        rcases ih tl (cnt + 1) (by simp at hge; omega) htl_le (by simp at hcnt; omega)
          with ⟨u₂, hu₂, hrest⟩
        have hcnt_eq : cnt + ((hd :: tl).filter (fun u => shortlexLeBool u w)).length =
            cnt + 1 + (tl.filter (fun u => shortlexLeBool u w)).length := by
          simp [hleB]; omega
        rw [hcnt_eq]
        refine ⟨_ + u₂ + 1, ?_, evalLoopTo_cons (by simpa [progListRankStep, acc] using hstep) hrest⟩
        simp only [List.length_cons]
        have hmax : max w.length hd.length ≤ L.length + w.length := by omega
        have hnc1 : (natToBin (cnt + 1)).length ≤ L.length :=
          le_trans (natToBin_length_le_self (cnt + 1)) (by simp at hcnt; omega)
        nlinarith
      | false =>
        have hpair : EvalTo (.binary .pairW (.var 1) (.var 0)) env4 (pairWord encTl (natToBin cnt))
            (1 + 1 + (2 * encTl.length + (natToBin cnt).length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env4] using
            evalTo_binary (op := .pairW) (evalTo_var 1 env4) (evalTo_var 0 env4)
        have hite := evalTo_ite_false
          (t := .binary .pairW (.var 1) (.unary .incBin (.var 0))) hcond (by simp [hle_eq, hleB]) hpair
        have hstep := evalTo_letE hrem (evalTo_ite_false (t := .var 2) hisNil rfl
          (evalTo_letE hhd (evalTo_letE htl (evalTo_letE hcntE hite))))
        rcases ih tl cnt (by simp at hge; omega) htl_le (by simp at hcnt; omega)
          with ⟨u₂, hu₂, hrest⟩
        have hcnt_eq : cnt + ((hd :: tl).filter (fun u => shortlexLeBool u w)).length =
            cnt + (tl.filter (fun u => shortlexLeBool u w)).length := by simp [hleB]
        rw [hcnt_eq]
        refine ⟨_ + u₂ + 1, ?_, evalLoopTo_cons (by simpa [progListRankStep, acc] using hstep) hrest⟩
        simp only [List.length_cons]
        have hmax : max w.length hd.length ≤ L.length + w.length := by omega
        nlinarith

/-- Evaluation of `progListRank` on `[encodeWordList ws, w]`. -/
theorem evalTo_progListRank (ws : List Word) (w : Word) :
    ∃ u ≤ (encodeWordList ws).length * (22 * (encodeWordList ws).length + w.length + 40) +
        5 * (encodeWordList ws).length + 20,
      EvalTo progListRank [encodeWordList ws, w]
        (natToBin ((ws.filter (fun u => shortlexLeBool u w)).length)) u := by
  set L := encodeWordList ws
  have hxs := evalTo_var 0 [L, w]
  have hinit : EvalTo (.binary .pairW (.var 0) (.const [])) [L, w] (pairWord L [])
      (1 + 1 + (2 * L.length + 0 + 2)) := by
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_var 0 [L, w]) (evalTo_const [] [L, w])
  rcases evalLoop_progListRankStep L L w ws 0 (length_le_encodeWordList_length ws) le_rfl
    (by simpa using length_le_encodeWordList_length ws) with ⟨uL, huL, hloop⟩
  have hlp := evalTo_loopBits hxs hinit (by simpa using hloop)
  set res := natToBin ((ws.filter (fun u => shortlexLeBool u w)).length)
  have hout : EvalTo progListRank [L, w] res
      ((1 + (1 + 1 + (2 * L.length + 0 + 2)) + uL + 1) + ((pairWord [] res).length + 1)) := by
    simpa [progListRank, evalWUnOp, wUnOpCost, res] using evalTo_unary (op := .sndW) hlp
  refine ⟨_, ?_, hout⟩
  have hres_le : res.length ≤ L.length := by
    calc res.length ≤ (ws.filter (fun u => shortlexLeBool u w)).length := natToBin_length_le_self _
      _ ≤ ws.length := List.length_filter_le _ _
      _ ≤ L.length := length_le_encodeWordList_length ws
  simp only [pairWord_length, List.length_nil]
  omega

/-- Every `P`-printable language is `P`-rankable (`isPPrintable_implies_isPRankable`). -/
theorem isPPrintable_implies_isPRankable {S : Lang} (hS : IsPPrintable S) : IsPRankable S := by
  rcases hS with ⟨p, c, d, hp⟩
  refine ⟨call2 progListRank (call1 p (.unary .toUnaryLen (.var 0))) (.var 0),
    40 * (c + 2) ^ 2 + 120, 2 * (d + 1) + 2, fun x => ?_⟩
  rcases hp x.length with ⟨up, hup, hep⟩
  set L := encodeWordList (sliceLe S x.length)
  have hLlen : L.length ≤ x.length + up := by
    have := evalW_singleton_length_le (hep up le_rfl)
    simpa [tally_length] using this
  have htoU : EvalTo (.unary .toUnaryLen (.var 0)) [x] (tally x.length) (1 + (x.length + 1)) := by
    simpa [evalWUnOp, wUnOpCost] using evalTo_unary (op := .toUnaryLen) (evalTo_var 0 [x])
  have hprint := evalTo_call1 htoU hep
  rcases evalTo_progListRank (sliceLe S x.length) x with ⟨ur, hur, hrank⟩
  have hcall := evalTo_call2 hprint (evalTo_var 0 [x]) hrank
  refine ⟨_, ?_, hcall⟩
  set m := x.length + 1
  have hupm : up ≤ c * m ^ d := hup
  have hm_pow : m ≤ m ^ (d + 1) := Nat.le_self_pow (by omega) m
  have hd_pow : m ^ d ≤ m ^ (d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hL_bound : L.length ≤ (c + 1) * m ^ (d + 1) := by
    have : x.length ≤ m ^ (d + 1) := by omega
    nlinarith
  have hL2 : L.length * L.length ≤ (c + 1) ^ 2 * m ^ (2 * (d + 1)) := by
    calc L.length * L.length ≤ ((c + 1) * m ^ (d + 1)) * ((c + 1) * m ^ (d + 1)) :=
          Nat.mul_le_mul hL_bound hL_bound
      _ = (c + 1) ^ 2 * (m ^ (d + 1) * m ^ (d + 1)) := by ring
      _ = (c + 1) ^ 2 * m ^ (2 * (d + 1)) := by
        rw [← pow_add, show d + 1 + (d + 1) = 2 * (d + 1) by omega]
  have hpow1 : m ^ (d + 1) ≤ m ^ (2 * (d + 1) + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hpow2 : m ^ (2 * (d + 1)) ≤ m ^ (2 * (d + 1) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have h1le : 1 ≤ m ^ (2 * (d + 1) + 2) := Nat.one_le_pow _ _ (by omega)
  have hLm : L.length * x.length ≤ (c + 1) * m ^ (2 * (d + 1) + 2) := by
    calc L.length * x.length ≤ ((c + 1) * m ^ (d + 1)) * m := Nat.mul_le_mul hL_bound (by omega)
      _ = (c + 1) * (m ^ (d + 1) * m) := by ring
      _ ≤ (c + 1) * m ^ (2 * (d + 1) + 2) := by
        apply Nat.mul_le_mul_left; rw [← pow_succ]
        exact Nat.pow_le_pow_right (by omega) (by omega)
  have hc2 : (c + 1) ^ 2 ≤ (c + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hc1 : c + 1 ≤ (c + 2) ^ 2 := by nlinarith
  have hprod : L.length * (22 * L.length + x.length + 40) =
      22 * (L.length * L.length) + L.length * x.length + 40 * L.length := by ring
  have hur' : ur ≤ L.length * (22 * L.length + x.length + 40) + 5 * L.length + 20 := hur
  simp only [List.getD_cons_zero]
  have hm_eq : x.length + 1 = m := rfl
  rw [hm_eq]
  nlinarith

/-- Helper: exact `sliceLe T n` for a tally language `T` by recursion on `n`. -/
def tallySliceAcc (T : Lang) : Nat → List Word → List Word
  | 0, acc => if T [] then [] :: acc else acc
  | k + 1, acc => tallySliceAcc T k (if T (tally (k + 1)) then tally (k + 1) :: acc else acc)

/-- `tallySliceAcc T n acc = sliceLe T n ++ acc` for every tally language `T`. -/
theorem tallySliceAcc_eq_sliceLe {T : Lang} (hT : IsTally T) (n : Nat) (acc : List Word) :
    tallySliceAcc T n acc = sliceLe T n ++ acc := by
  induction n generalizing acc with
  | zero =>
    unfold tallySliceAcc sliceLe allWordsLe allWords
    cases h : T [] <;> simp [h]
  | succ k ih =>
    unfold tallySliceAcc
    rw [ih, sliceLe_succ, List.append_assoc]
    congr 1
    have hslice : sliceEq T (k + 1) = if T (tally (k + 1)) then [tally (k + 1)] else [] := by
      cases h : T (tally (k + 1)) with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro w hw
        have hw' := (mem_sliceEq T (k + 1) w).mp hw
        have heq := eq_tally_of_isTallyWord (hT w hw'.2)
        rw [hw'.1] at heq; rw [heq, h] at hw'; cases hw'.2
      | true =>
        simp only [↓reduceIte]
        apply eq_of_pairwise_shortlexLt_of_mem_iff (sliceEq_pairwise_shortlexLt T (k + 1)) (by simp)
        intro w; rw [mem_sliceEq, List.mem_singleton]
        constructor
        · rintro ⟨hlen, htw⟩
          have heq := eq_tally_of_isTallyWord (hT w htw); rw [hlen] at heq; exact heq
        · rintro rfl; exact ⟨tally_length _, h⟩
    rw [hslice]
    split <;> simp

/-- Loop body for printing a tally language decided by `pT`: maintains `acc = pairWord cur out`,
testing `pT cur` and decrementing `cur` via `tailW`. -/
def progPrintTallyStep (pT : WProg) : WProg :=
  .letE (.unary .fstW (.var 1))
    (.letE (.unary .sndW (.var 2))
      (.ite (call1 pT (.var 1))
        (.binary .pairW (.unary .tailW (.var 1)) (.binary .pairW (.var 1) (.var 0)))
        (.binary .pairW (.unary .tailW (.var 1)) (.var 0))))

/-- `WProg` printing `encodeWordList (sliceLe T n)` on input `tally n` given decider `pT`. -/
def progPrintTally (pT : WProg) : WProg :=
  .unary .sndW
    (.loopBits (.unary (.consBit true) (.var 0))
      (.binary .pairW (.var 0) (.const []))
      (progPrintTallyStep pT))

/-- Every tally language in `InP` is `P`-printable (`isTally_and_inP_implies_isPPrintable`). -/
theorem isTally_and_inP_implies_isPPrintable {T : Lang} (hT : IsTally T) (hP : InP T) :
    IsPPrintable T := by
  rcases hP with ⟨c, d, pT, hpT⟩
  have hloop : ∀ (k : Nat) (ws : List Word) (n : Nat),
      k ≤ n → (∀ w ∈ ws, w.length ≤ n) → ws.length + k + 1 ≤ n + 1 →
      ∃ u ≤ (k + 1) * (c * (n + 1) ^ d + 30 * (n + 1) ^ 2 + 40),
        EvalLoopTo (tally (k + 1)) (progPrintTallyStep pT) [tally n]
          (pairWord (tally k) (encodeWordList ws))
          (pairWord [] (encodeWordList (tallySliceAcc T k ws))) u := by
    intro k
    induction k with
    | zero =>
      intro ws n _ hws hlen
      set out := encodeWordList ws
      set acc := pairWord [] out
      have hout_le : out.length ≤ (n + 1) * (2 * n + 1) := by
        calc out.length ≤ ws.length * (2 * n + 1) := encodeWordList_length_le hws
          _ ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
      have hfst : EvalTo (.unary .fstW (.var 1)) ([true] :: acc :: [tally n]) []
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .fstW) (evalTo_var 1 ([true] :: acc :: [tally n]))
      have hsnd : EvalTo (.unary .sndW (.var 2)) ([] :: [true] :: acc :: [tally n]) out
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .sndW) (evalTo_var 2 ([] :: [true] :: acc :: [tally n]))
      set env2 := out :: [] :: [true] :: acc :: [tally n]
      rcases hpT [] with ⟨up, hup, hep⟩
      have hcall := evalTo_call1 (evalTo_var 1 env2) hep
      dsimp only at hcall
      have htail : EvalTo (.unary .tailW (.var 1)) env2 [] (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, env2] using evalTo_unary (op := .tailW) (evalTo_var 1 env2)
      cases hT0 : T [] with
      | true =>
        rw [hT0] at hcall
        have hcons : EvalTo (.binary .pairW (.var 1) (.var 0)) env2 (pairWord [] out)
            (1 + 1 + (0 + out.length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env2] using
            evalTo_binary (op := .pairW) (evalTo_var 1 env2) (evalTo_var 0 env2)
        have hres : EvalTo (.binary .pairW (.unary .tailW (.var 1)) (.binary .pairW (.var 1) (.var 0)))
            env2 (pairWord [] (pairWord [] out))
            ((1 + 1) + (1 + 1 + (0 + out.length + 2)) + (0 + (pairWord [] out).length + 2)) := by
          simpa [evalWBinOp, wBinOpCost] using evalTo_binary (op := .pairW) htail hcons
        have hstep := evalTo_letE hfst (evalTo_letE hsnd
          (evalTo_ite_true (f := .binary .pairW (.unary .tailW (.var 1)) (.var 0)) hcall rfl hres))
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progPrintTallyStep, acc, tally] using hstep)
            (by simpa [tallySliceAcc, hT0, encodeWordList] using evalLoopTo_nil _ _ _)⟩
        have hup' : up ≤ c * (n + 1) ^ d :=
          le_trans hup (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simp) d))
        have hacc_l : acc.length = out.length + 1 := by simp [acc, pairWord_length]
        have hp_l : (pairWord [] out).length = out.length + 1 := by simp [pairWord_length]
        nlinarith
      | false =>
        rw [hT0] at hcall
        have hres : EvalTo (.binary .pairW (.unary .tailW (.var 1)) (.var 0)) env2
            (pairWord [] out) ((1 + 1) + 1 + (0 + out.length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env2] using
            evalTo_binary (op := .pairW) htail (evalTo_var 0 env2)
        have hstep := evalTo_letE hfst (evalTo_letE hsnd
          (evalTo_ite_false (t := .binary .pairW (.unary .tailW (.var 1))
            (.binary .pairW (.var 1) (.var 0))) hcall rfl hres))
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progPrintTallyStep, acc, tally] using hstep)
            (by simpa [tallySliceAcc, hT0, encodeWordList] using evalLoopTo_nil _ _ _)⟩
        have hup' : up ≤ c * (n + 1) ^ d :=
          le_trans hup (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by simp) d))
        have hacc_l : acc.length = out.length + 1 := by simp [acc, pairWord_length]
        nlinarith
    | succ k ih =>
      intro ws n hkn hws hlen
      set out := encodeWordList ws
      set tk := tally (k + 1)
      set acc := pairWord tk out
      have hout_le : out.length ≤ (n + 1) * (2 * n + 1) := by
        calc out.length ≤ ws.length * (2 * n + 1) := encodeWordList_length_le hws
          _ ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ (by omega)
      have hfst : EvalTo (.unary .fstW (.var 1)) ([true] :: acc :: [tally n]) tk
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .fstW) (evalTo_var 1 ([true] :: acc :: [tally n]))
      have hsnd : EvalTo (.unary .sndW (.var 2)) (tk :: [true] :: acc :: [tally n]) out
          (1 + (acc.length + 1)) := by
        simpa [evalWUnOp, wUnOpCost, acc] using
          evalTo_unary (op := .sndW) (evalTo_var 2 (tk :: [true] :: acc :: [tally n]))
      set env2 := out :: tk :: [true] :: acc :: [tally n]
      rcases hpT tk with ⟨up, hup, hep⟩
      have hcall := evalTo_call1 (evalTo_var 1 env2) hep
      dsimp only at hcall
      have htail : EvalTo (.unary .tailW (.var 1)) env2 (tally k) (1 + 1) := by
        simpa [evalWUnOp, wUnOpCost, env2, tk, tally] using
          evalTo_unary (op := .tailW) (evalTo_var 1 env2)
      have hup' : up ≤ c * (n + 1) ^ d := by
        have : (tk.length + 1) ^ d ≤ (n + 1) ^ d := by
          apply Nat.pow_le_pow_left; simp [tk]; omega
        nlinarith
      cases hTk : T tk with
      | true =>
        rw [hTk] at hcall
        have hcons : EvalTo (.binary .pairW (.var 1) (.var 0)) env2 (pairWord tk out)
            (1 + 1 + (2 * tk.length + out.length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env2] using
            evalTo_binary (op := .pairW) (evalTo_var 1 env2) (evalTo_var 0 env2)
        have hres : EvalTo (.binary .pairW (.unary .tailW (.var 1)) (.binary .pairW (.var 1) (.var 0)))
            env2 (pairWord (tally k) (pairWord tk out))
            ((1 + 1) + (1 + 1 + (2 * tk.length + out.length + 2)) +
              (2 * (tally k).length + (pairWord tk out).length + 2)) := by
          simpa [evalWBinOp, wBinOpCost] using evalTo_binary (op := .pairW) htail hcons
        have hstep := evalTo_letE hfst (evalTo_letE hsnd
          (evalTo_ite_true (f := .binary .pairW (.unary .tailW (.var 1)) (.var 0)) hcall rfl hres))
        have hws' : ∀ w ∈ tk :: ws, w.length ≤ n := by
          intro w hw; rcases List.mem_cons.mp hw with rfl | hw'
          · simp [tk]; omega
          · exact hws w hw'
        rcases ih (tk :: ws) n (by omega) hws' (by simp; omega) with ⟨u₂, hu₂, hrest⟩
        have htl_eq : tally (k + 1 + 1) = true :: tally (k + 1) := rfl
        rw [htl_eq]
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progPrintTallyStep, acc, tk] using hstep)
            (by simpa [tallySliceAcc, tk, hTk, encodeWordList] using hrest)⟩
        have hacc_l : acc.length = 2 * (k + 1) + out.length + 1 := by simp [acc, tk, pairWord_length]
        have hp_l : (pairWord tk out).length = 2 * (k + 1) + out.length + 1 := by
          simp [tk, pairWord_length]
        have htk_l : tk.length = k + 1 := tally_length _
        have htk0_l : (tally k).length = k := tally_length _
        nlinarith
      | false =>
        rw [hTk] at hcall
        have hres : EvalTo (.binary .pairW (.unary .tailW (.var 1)) (.var 0)) env2
            (pairWord (tally k) out) ((1 + 1) + 1 + (2 * (tally k).length + out.length + 2)) := by
          simpa [evalWBinOp, wBinOpCost, env2] using
            evalTo_binary (op := .pairW) htail (evalTo_var 0 env2)
        have hstep := evalTo_letE hfst (evalTo_letE hsnd
          (evalTo_ite_false (t := .binary .pairW (.unary .tailW (.var 1))
            (.binary .pairW (.var 1) (.var 0))) hcall rfl hres))
        rcases ih ws n (by omega) hws (by omega) with ⟨u₂, hu₂, hrest⟩
        have htl_eq : tally (k + 1 + 1) = true :: tally (k + 1) := rfl
        rw [htl_eq]
        refine ⟨_, ?_, evalLoopTo_cons (by simpa [progPrintTallyStep, acc, tk] using hstep)
            (by simpa [tallySliceAcc, tk, hTk] using hrest)⟩
        have hacc_l : acc.length = 2 * (k + 1) + out.length + 1 := by simp [acc, tk, pairWord_length]
        have htk0_l : (tally k).length = k := tally_length _
        nlinarith
  refine ⟨progPrintTally pT, c + 100, d + 3, fun n => ?_⟩
  rcases hloop n [] n le_rfl (by simp) (by simp) with ⟨uL, huL, hlp⟩
  have hxs : EvalTo (.unary (.consBit true) (.var 0)) [tally n] (tally (n + 1)) (1 + 1) := by
    have h := evalTo_unary (op := .consBit true) (evalTo_var 0 [tally n])
    have htl : true :: tally n = tally (n + 1) := rfl
    simpa [evalWUnOp, wUnOpCost, htl] using h
  have hinit : EvalTo (.binary .pairW (.var 0) (.const [])) [tally n] (pairWord (tally n) [])
      (1 + 1 + (2 * n + 0 + 2)) := by
    simpa [evalWBinOp, wBinOpCost] using
      evalTo_binary (op := .pairW) (evalTo_var 0 [tally n]) (evalTo_const [] [tally n])
  have hres := evalTo_unary (op := .sndW) (evalTo_loopBits hxs hinit hlp)
  have hacc_eq : tallySliceAcc T n [] = sliceLe T n := by
    simpa using tallySliceAcc_eq_sliceLe hT n []
  rw [hacc_eq] at hres
  refine ⟨_, ?_, by simpa [progPrintTally, evalWUnOp, wUnOpCost] using hres⟩
  have hout_le : (encodeWordList (sliceLe T n)).length ≤ (n + 1) * (2 * n + 1) := by
    have hmem : ∀ w ∈ sliceLe T n, w.length ≤ n := fun w hw => ((mem_sliceLe T n w).mp hw).1
    have hcard : (sliceLe T n).length ≤ n + 1 := by
      have h1 : ∀ k, censusLe T k ≤ k + 1 := by
        intro k; induction k with
        | zero =>
          have := isTally_implies_isOneSparse hT 0
          simpa [censusLe, censusEq, sliceLe, sliceEq, allWordsLe] using this
        | succ k ihk =>
          rw [censusLe_succ]; have := isTally_implies_isOneSparse hT (k + 1); omega
      exact h1 n
    calc (encodeWordList (sliceLe T n)).length ≤ (sliceLe T n).length * (2 * n + 1) :=
          encodeWordList_length_le hmem
      _ ≤ (n + 1) * (2 * n + 1) := Nat.mul_le_mul_right _ hcard
  have hp1 : (n + 1) ^ d ≤ (n + 1) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have hp2 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h1le : 1 ≤ (n + 1) ^ (d + 2) := Nat.one_le_pow _ _ (by omega)
  have hpow3 : (n + 1) * (n + 1) ^ (d + 2) = (n + 1) ^ (d + 3) := by rw [pow_succ]; ring
  have hstep1 : c * (n + 1) ^ d + 30 * (n + 1) ^ 2 + 40 ≤ (c + 70) * (n + 1) ^ (d + 2) := by
    nlinarith
  have hstep2 : (n + 1) * (c * (n + 1) ^ d + 30 * (n + 1) ^ 2 + 40) ≤
      (c + 70) * (n + 1) ^ (d + 3) := by
    calc (n + 1) * (c * (n + 1) ^ d + 30 * (n + 1) ^ 2 + 40)
        ≤ (n + 1) * ((c + 70) * (n + 1) ^ (d + 2)) := Nat.mul_le_mul_left _ hstep1
      _ = (c + 70) * ((n + 1) * (n + 1) ^ (d + 2)) := by ring
      _ = (c + 70) * (n + 1) ^ (d + 3) := by rw [hpow3]
  have hpow23 : (n + 1) ^ 2 ≤ (n + 1) ^ (d + 3) := Nat.pow_le_pow_right (by omega) (by omega)
  have h13 : 1 ≤ (n + 1) ^ (d + 3) := Nat.one_le_pow _ _ (by omega)
  nlinarith

/-- The singleton tally language `{1}` (`[true]`). -/
def singletonTally : Lang := fun w => w == [true]

/-- `singletonTally` is a tally language. -/
theorem isTally_singletonTally : IsTally singletonTally := by
  intro w hw
  have : w = [true] := by simpa [singletonTally] using hw
  subst this; rfl

/-- `singletonTally` lies in `InP`. -/
theorem inP_singletonTally : InP singletonTally := by
  refine ⟨5, 1, .binary .eqWord (.var 0) (.const [true]), fun x => ?_⟩
  have h := evalTo_binary (op := .eqWord) (evalTo_var 0 [x]) (evalTo_const [true] [x])
  refine ⟨_, ?_, by simpa [evalWBinOp, wBinOpCost, singletonTally] using h⟩
  simp only [pow_one]; omega

/-- Every `P`-printable language `≤_m^p`-reduces to a tally language in `InP`
(`isPPrintable_implies_redM_tally`). -/
theorem isPPrintable_implies_redM_tally {S : Lang} (hS : IsPPrintable S) :
    ∃ T : Lang, IsTally T ∧ InP T ∧ RedM S T := by
  refine ⟨singletonTally, isTally_singletonTally, inP_singletonTally, ?_⟩
  rcases isPPrintable_implies_inP hS with ⟨c, d, pS, hpS⟩
  refine ⟨fun x => if S x then [true] else [],
    ⟨.ite pS (.const [true]) (.const []), c + 5, d, fun x => ?_⟩,
    fun x => by cases h : S x <;> simp [h, singletonTally]⟩
  rcases hpS x with ⟨u, hu, he⟩
  dsimp only at he
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (by omega)
  cases hSx : S x with
  | true =>
    rw [hSx] at he
    have hite := evalTo_ite_true (f := .const []) he rfl (evalTo_const [true] [x])
    exact ⟨u + 2 + 1, by dsimp only; nlinarith, by simpa [hSx] using hite⟩
  | false =>
    rw [hSx] at he
    have hite := evalTo_ite_false (t := .const [true]) he rfl (evalTo_const [] [x])
    exact ⟨u + 1 + 1, by dsimp only; nlinarith, by simpa [hSx] using hite⟩

end PNP.HY84

