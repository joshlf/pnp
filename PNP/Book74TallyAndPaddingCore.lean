/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size

/-!
# Tally Languages, Exact Binary–Tally Bijection, and Concrete Multi-Tape Step Machines

This module provides the mathematical and computational foundations for the formalization of
Ronald V. Book, *"Tally languages and complexity classes"*, *Information and Control*
**26**(2):186–193 (October 1974), `doi:10.1016/s0019-9958(74)90473-2`, together with the
Ruby–Fischer (1965) / Book (1972) translational lemmas and the Hartmanis–Immerman–Sewelson
(1985) sparse-set characterization.

## Main Contents

1. **Tally Languages and Exact Binary–Tally Bijection:**
   - Binary words `Word := List Bool`, languages `Language := Word → Bool`, tally predicates
     `IsTally`, unary words `unary n := List.replicate n true`, and sparse sets `IsSparse`.
   - Exact bijective dyadic encoding `binToNat : Word → ℕ` and `natToBin : ℕ → Word` satisfying
     `binToNat_natToBin`, `natToBin_binToNat`, exact exponential length bounds
     `2 ^ w.length ≤ binToNat w + 1 < 2 ^ (w.length + 1)`, and exact logarithmic length
     `w.length = Nat.log 2 (binToNat w + 1)`.
   - Exact language translations `toTally` and `fromTally` with `isTally_toTally`,
     `mem_toTally_iff`, `fromTally_toTally`, and `toTally_fromTally`.
2. **Concrete Multi-Tape Off-Line Step Machines (`StepMachine`):**
   - Finite-state off-line machines with a read-only two-way binary input tape (flanked by left
     and right endmarkers) and `k` semi-infinite read-write work tapes (with read-only left
     endmarker at cell `0`).
   - Concrete step-by-step operational semantics (`nextCfgs`, `Reach`, `HaltsIn`, `AcceptsIn`,
     `Accepts`, `SpaceBound`), deterministic specialization (`IsDet`, executable `detRun`), and
     explicit time/space complexity classes (`DTIME`, `NTIME`, `DSPACE`, `NSPACE`, `DetTimeClass`,
     `NDetTimeClass`, `DetSpaceClass`, `NDetSpaceClass`, `InP`, `InNP`, `InE`, `InNE`, `InEXP`,
     `InNEXP`, `InQP`, `InNQP`, `InLOGSPACE`, `InNL`, `InLINSPACE`, `InNLINSPACE`, `InPSPACE`,
     `InNPSPACE`).
3. **Composable Transducer & Simulation Combinators:**
   - `composeTransducer`: executes a deterministic transducer writing a word onto work tape `0`,
     then runs any deterministic or nondeterministic `StepMachine` reading its virtual input
     from work tape `0` at exact 1-to-1 step cost (`t₁ + t₂` time, `max s₁ (|out| + s₂)` space).
4. **Concrete Binary ↔ Unary Translation Machines:**
   - `natToBinTM`: converts a tally input `1^m` to `natToBin m` (rejecting non-tally inputs) in
     amortized linear time `O(m)` (proved via the binary carry-bit `popcount` potential) and
     logarithmic space `Nat.log 2 (m + 1) + 2`.
   - `binToUnaryTM`: converts binary `w` of length `n` to unary `1^(binToNat w)` in time
     `O(2^n)` (with `O(n)` per-decrement worst-case bound and `O(n^2)` counter-step bounds).
-/

set_option autoImplicit false

namespace PNP.Book74

/-! ## Section 1: Tally Languages, Binary–Tally Bijection, and Sparsity -/

/-- A binary word over `{false, true}` (representing `{0, 1}`). -/
abbrev Word := List Bool

/-- A decidable language over `{0, 1}^*`, represented as its characteristic function. -/
abbrev Language := Word → Bool

/-- A language is a tally language when every accepted word lies in `1^*` (all bits are `true`). -/
def IsTally (L : Language) : Prop :=
  ∀ w : Word, L w = true → ∀ b ∈ w, b = true

/-- Subtype of tally languages. -/
abbrev TallyLanguage := { L : Language // IsTally L }

/-- The unary (tally) string `1^n` of length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Executable predicate testing whether a binary word belongs to `1^*`. -/
def isUnaryWord (w : Word) : Bool := w.all id

/-- The unary string `1^n` has length `n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n :=
  List.length_replicate

/-- Every symbol of `unary n` is `true`. -/
theorem mem_unary_eq_true {n : ℕ} {b : Bool} (hb : b ∈ unary n) : b = true :=
  List.eq_of_mem_replicate hb

/-- `isUnaryWord w = true` holds iff every bit of `w` is `true`. -/
theorem isUnaryWord_eq_true_iff (w : Word) :
    isUnaryWord w = true ↔ ∀ b ∈ w, b = true := by
  simp [isUnaryWord]

/-- Every word satisfying `isUnaryWord w = true` equals `unary w.length`. -/
theorem eq_unary_length_of_isUnaryWord {w : Word} (h : isUnaryWord w = true) :
    w = unary w.length := by
  have hall := (isUnaryWord_eq_true_iff w).mp h
  apply List.ext_getElem
  · simp [unary]
  · intro i h1 h2
    simp only [unary, List.getElem_replicate]
    exact hall w[i] (List.getElem_mem h1)

/-- `unary n` satisfies `isUnaryWord`. -/
@[simp] theorem isUnaryWord_unary (n : ℕ) : isUnaryWord (unary n) = true := by
  rw [isUnaryWord_eq_true_iff]
  intro b hb
  exact mem_unary_eq_true hb

/-- `unary` is injective. -/
theorem unary_injective : Function.Injective unary := by
  intro a b h
  have := congrArg List.length h
  simpa [unary] using this

/-- Plain least-significant-bit-first value of a binary word (`[] ↦ 0`). -/
def bitsToNat : Word → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Plain least-significant-bit-first binary representation of a natural number (`0 ↦ []`). -/
def natToBits (n : ℕ) : Word :=
  if h : n = 0 then [] else (n % 2 == 1) :: natToBits (n / 2)
termination_by n
decreasing_by omega

/-- `bitsToNat` strictly bounds the value below `2 ^ w.length`. -/
theorem bitsToNat_lt_two_pow (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- `bitsToNat` inverts `natToBits`. -/
theorem bitsToNat_natToBits (n : ℕ) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBits
    split_ifs with h0
    · simp [bitsToNat, h0]
    · simp only [bitsToNat]
      rw [ih (n / 2) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one n with hm | hm <;> simp [hm] <;> omega

/-- `natToBits` produces a word of length `Nat.size n`. -/
theorem natToBits_length (n : ℕ) : (natToBits n).length = Nat.size n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    unfold natToBits
    split_ifs with h0
    · simp [h0]
    · simp only [List.length_cons, ih (n / 2) (by omega)]
      have h1 : 2 ^ (Nat.size (n / 2)) ≤ n := by
        rcases Nat.eq_zero_or_pos (n / 2) with hdiv0 | hdivpos
        · simp [hdiv0]; omega
        · have hszpos : 1 ≤ Nat.size (n / 2) := Nat.size_pos.mpr hdivpos
          have hge : 2 ^ (Nat.size (n / 2) - 1) ≤ n / 2 :=
            Nat.lt_size.mp (show Nat.size (n / 2) - 1 < Nat.size (n / 2) by omega)
          have h2 : 2 ^ (Nat.size (n / 2)) = 2 * 2 ^ (Nat.size (n / 2) - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hszpos, pow_succ']
          omega
      have h2 : n < 2 ^ (Nat.size (n / 2) + 1) := by
        have hlt : n / 2 < 2 ^ Nat.size (n / 2) := Nat.lt_size_self (n / 2)
        rw [pow_succ]; omega
      exact (le_antisymm (Nat.size_le.mpr h2) (Nat.lt_size.mpr h1)).symm

/-- `bitsToNat` of appending `true` adds `2 ^ w.length`. -/
theorem bitsToNat_append_true (w : Word) :
    bitsToNat (w ++ [true]) = bitsToNat w + 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [List.cons_append, bitsToNat, ih, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Positive dyadic integer `binToPos w = binToNat w + 1`, obtained by appending a leading
most-significant `1`-bit (`true`) to the LSB-first word `w`. -/
def binToPos : Word → ℕ
  | [] => 1
  | b :: bs => (if b then 1 else 0) + 2 * binToPos bs

/-- Exact bijective binary-index encoding `Word → ℕ` (`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, ...). -/
def binToNat (w : Word) : ℕ := binToPos w - 1

/-- Inverse of `binToPos` on positive integers (`1 ↦ []`, `2 ↦ [false]`, `3 ↦ [true]`, ...). -/
def posToBin (p : ℕ) : Word :=
  if h : p ≤ 1 then [] else (p % 2 == 1) :: posToBin (p / 2)
termination_by p
decreasing_by omega

/-- Exact inverse `ℕ → Word` of `binToNat`. -/
def natToBin (n : ℕ) : Word := posToBin (n + 1)

/-- `binToPos w` is always at least `1`. -/
theorem binToPos_pos (w : Word) : 1 ≤ binToPos w := by
  induction w with
  | nil => simp [binToPos]
  | cons b bs ih =>
    simp only [binToPos]
    cases b <;> omega

/-- Exact shift identity `binToNat w + 1 = binToPos w`. -/
theorem binToNat_succ (w : Word) : binToNat w + 1 = binToPos w := by
  have := binToPos_pos w
  simp only [binToNat]
  omega

/-- Exact identity connecting `binToPos w` to `bitsToNat (w ++ [true])`. -/
theorem binToPos_eq_bitsToNat_append_true (w : Word) :
    binToPos w = bitsToNat (w ++ [true]) := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [binToPos, bitsToNat, ih]

/-- Exact relation `binToPos w = bitsToNat w + 2 ^ w.length`. -/
theorem binToPos_eq_bitsToNat_add_pow (w : Word) :
    binToPos w = bitsToNat w + 2 ^ w.length := by
  rw [binToPos_eq_bitsToNat_append_true, bitsToNat_append_true]

/-- Lower exponential bound: `2 ^ |w| ≤ binToPos w`. -/
theorem two_pow_le_binToPos (w : Word) : 2 ^ w.length ≤ binToPos w := by
  rw [binToPos_eq_bitsToNat_add_pow]; omega

/-- Upper exponential bound: `binToPos w < 2 ^ (|w| + 1)`. -/
theorem binToPos_lt_two_pow (w : Word) : binToPos w < 2 ^ (w.length + 1) := by
  rw [binToPos_eq_bitsToNat_add_pow, pow_succ]
  have := bitsToNat_lt_two_pow w
  omega

/-- Exact lower exponential bound for `binToNat`: `2 ^ |w| ≤ binToNat w + 1`. -/
theorem two_pow_le_binToNat_succ (w : Word) : 2 ^ w.length ≤ binToNat w + 1 := by
  rw [binToNat_succ]
  exact two_pow_le_binToPos w

/-- Exact upper exponential bound for `binToNat`: `binToNat w + 1 < 2 ^ (|w| + 1)`. -/
theorem binToNat_succ_lt_two_pow (w : Word) : binToNat w + 1 < 2 ^ (w.length + 1) := by
  rw [binToNat_succ]
  exact binToPos_lt_two_pow w

/-- Exact logarithmic length identity: `|w| = Nat.log 2 (binToNat w + 1)`. -/
theorem length_eq_log2_binToNat_succ (w : Word) :
    w.length = Nat.log 2 (binToNat w + 1) := by
  symm
  exact Nat.log_eq_of_pow_le_of_lt_pow (two_pow_le_binToNat_succ w) (binToNat_succ_lt_two_pow w)

/-- `posToBin` is a left inverse to `binToPos`. -/
theorem posToBin_binToPos (w : Word) : posToBin (binToPos w) = w := by
  induction w with
  | nil => simp [binToPos, posToBin]
  | cons b bs ih =>
    have hpos := binToPos_pos bs
    have hge : ¬ (binToPos (b :: bs) ≤ 1) := by
      simp only [binToPos]; cases b <;> omega
    conv_lhs => unfold posToBin
    rw [dite_eq_right_iff.mpr (fun h => absurd h hge)]
    have hmod : (binToPos (b :: bs) % 2 == 1) = b := by
      simp only [binToPos]; cases b <;> simp
    have hdiv : binToPos (b :: bs) / 2 = binToPos bs := by
      cases b <;> (simp only [binToPos, ↓reduceIte, Bool.false_eq_true]; omega)
    rw [hmod, hdiv, ih]

/-- `binToPos` is a left inverse to `posToBin` on positive integers `p ≥ 1`. -/
theorem binToPos_posToBin (p : ℕ) (hp : 1 ≤ p) : binToPos (posToBin p) = p := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    unfold posToBin
    split_ifs with hle
    · have : p = 1 := by omega
      simp [binToPos, this]
    · simp only [binToPos]
      rw [ih (p / 2) (by omega) (by omega)]
      rcases Nat.mod_two_eq_zero_or_one p with hm | hm <;> simp [hm] <;> omega

/-- Exact left inverse: `natToBin (binToNat w) = w`. -/
theorem natToBin_binToNat (w : Word) : natToBin (binToNat w) = w := by
  simp only [natToBin, binToNat_succ]
  exact posToBin_binToPos w

/-- Exact right inverse: `binToNat (natToBin n) = n`. -/
theorem binToNat_natToBin (n : ℕ) : binToNat (natToBin n) = n := by
  simp only [binToNat, natToBin]
  rw [binToPos_posToBin (n + 1) (by omega)]
  omega

/-- `binToNat` is injective. -/
theorem binToNat_injective : Function.Injective binToNat := by
  intro w₁ w₂ h
  have := congrArg natToBin h
  simpa [natToBin_binToNat] using this

/-- `natToBin` is injective. -/
theorem natToBin_injective : Function.Injective natToBin := by
  intro n₁ n₂ h
  have := congrArg binToNat h
  simpa [binToNat_natToBin] using this

/-- Exact length of `natToBin n`: `(natToBin n).length = Nat.log 2 (n + 1)`. -/
theorem natToBin_length (n : ℕ) : (natToBin n).length = Nat.log 2 (n + 1) := by
  have h := length_eq_log2_binToNat_succ (natToBin n)
  rwa [binToNat_natToBin] at h

/-- Exact structural relation: `natToBits (n + 1) = natToBin n ++ [true]`. -/
theorem natToBits_succ_eq_natToBin_append_true (n : ℕ) :
    natToBits (n + 1) = natToBin n ++ [true] := by
  have hgen : ∀ p : ℕ, 1 ≤ p → natToBits p = posToBin p ++ [true] := by
    intro p hp
    induction p using Nat.strong_induction_on with
    | h p ih =>
      have h0 : p ≠ 0 := by omega
      conv_lhs => unfold natToBits
      rw [dite_eq_right_iff.mpr (fun h => absurd h h0)]
      conv_rhs => unfold posToBin
      by_cases hle : p ≤ 1
      · have hp1 : p = 1 := by omega
        subst hp1
        simp [natToBits]
      · rw [dite_eq_right_iff.mpr (fun h => absurd h hle)]
        simp only [List.cons_append]
        congr 1
        exact ih (p / 2) (by omega) (by omega)
  exact hgen (n + 1) (by omega)

/-- The tally encoding `toTally L := { 1^(binToNat w) | w ∈ L }` of a binary language `L`. -/
def toTally (L : Language) : Language :=
  fun u => isUnaryWord u && L (natToBin u.length)

/-- The binary decoding `fromTally T := { w | 1^(binToNat w) ∈ T }` of a tally language `T`. -/
def fromTally (T : Language) : Language :=
  fun w => T (unary (binToNat w))

/-- `toTally L` is always a tally language. -/
theorem isTally_toTally (L : Language) : IsTally (toTally L) := by
  intro u hu b hb
  simp only [toTally, Bool.and_eq_true] at hu
  exact (isUnaryWord_eq_true_iff u).mp hu.1 b hb

/-- Packaged `TallyLanguage` wrapper for `toTally L`. -/
def toTallyLang (L : Language) : TallyLanguage :=
  ⟨toTally L, isTally_toTally L⟩

/-- Exact membership equivalence: `w ∈ L ↔ 1^(binToNat w) ∈ toTally L`. -/
theorem mem_toTally_iff (L : Language) (w : Word) :
    L w = true ↔ toTally L (unary (binToNat w)) = true := by
  simp [toTally, natToBin_binToNat]

/-- Exact Boolean identity: `toTally L (unary (binToNat w)) = L w`. -/
@[simp] theorem toTally_unary_binToNat (L : Language) (w : Word) :
    toTally L (unary (binToNat w)) = L w := by
  simp [toTally, natToBin_binToNat]

/-- Exact membership equivalence for `fromTally`. -/
theorem mem_fromTally_iff (T : Language) (w : Word) :
    fromTally T w = true ↔ T (unary (binToNat w)) = true :=
  Iff.rfl

/-- `fromTally` is a left inverse to `toTally` on all languages. -/
theorem fromTally_toTally (L : Language) : fromTally (toTally L) = L := by
  funext w
  simp [fromTally, toTally_unary_binToNat]

/-- `toTally` is a left inverse to `fromTally` on all tally languages. -/
theorem toTally_fromTally {T : Language} (hT : IsTally T) : toTally (fromTally T) = T := by
  funext u
  by_cases hu : isUnaryWord u = true
  · have heq := eq_unary_length_of_isUnaryWord hu
    simp only [toTally, hu, Bool.true_and, fromTally, binToNat_natToBin]
    rw [← heq]
  · have hfalse : isUnaryWord u = false := Bool.eq_false_iff.mpr hu
    simp only [toTally, hfalse, Bool.false_and]
    symm
    by_contra hTu
    have hTu' : T u = true := Bool.eq_true_of_not_eq_false hTu
    exact hu ((isUnaryWord_eq_true_iff u).mpr (hT u hTu'))

/-- Exhaustive enumeration of all binary words of length `n`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLen n).map (false :: ·) ++ (wordsOfLen n).map (true :: ·)

/-- `wordsOfLen n` contains exactly the words of length `n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero =>
    simp [wordsOfLen, List.length_eq_zero_iff]
  | succ n ih =>
    cases w with
    | nil => simp [wordsOfLen]
    | cons b bs =>
      cases b <;> simp [wordsOfLen, ih]

/-- `wordsOfLen n` has no duplicate words. -/
theorem wordsOfLen_nodup (n : ℕ) : (wordsOfLen n).Nodup := by
  induction n with
  | zero => simp [wordsOfLen]
  | succ n ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
            ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    simp only [List.mem_map] at ha hb
    rcases ha with ⟨_, _, rfl⟩
    rcases hb with ⟨_, _, rfl⟩
    cases hab

/-- There are exactly `2 ^ n` binary words of length `n`. -/
theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [wordsOfLen, ih, pow_succ]
    omega

/-- Number of words of exact length `n` accepted by `L`. -/
def sliceCount (L : Language) (n : ℕ) : ℕ :=
  ((wordsOfLen n).filter (fun w => L w)).length

/-- A language is sparse when the number of accepted words of length `n` is polynomially bounded
in `n`. -/
def IsSparse (S : Language) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, sliceCount S n ≤ c * (n + 1) ^ d

/-- Helper: a `Nodup` list whose elements are all equal to one value `a` has length at most `1`. -/
theorem nodup_length_le_one_of_all_eq {α : Type} {l : List α} {a : α}
    (hnd : l.Nodup) (hall : ∀ x ∈ l, x = a) : l.length ≤ 1 := by
  cases l with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp
    | cons y ys =>
      have hx : x = a := hall x (by simp)
      have hy : y = a := hall y (by simp)
      have hne : x ≠ y := by
        have := (List.nodup_cons.mp hnd).1
        intro hxy
        exact this (by simp [hxy])
      exact absurd (hx.trans hy.symm) hne

/-- Every tally language contains at most one word of each length `n`. -/
theorem sliceCount_tally_le_one {T : Language} (hT : IsTally T) (n : ℕ) :
    sliceCount T n ≤ 1 := by
  apply nodup_length_le_one_of_all_eq (a := unary n)
  · exact (wordsOfLen_nodup n).filter _
  · intro w hw
    simp only [List.mem_filter] at hw
    have hlen : w.length = n := (mem_wordsOfLen_iff n w).mp hw.1
    have hu : isUnaryWord w = true := (isUnaryWord_eq_true_iff w).mpr (hT w hw.2)
    rw [← hlen]
    exact eq_unary_length_of_isUnaryWord hu

/-- Every tally language is sparse (with constant bound `1 * (n + 1) ^ 0 = 1`). -/
theorem isTally_isSparse {T : Language} (hT : IsTally T) : IsSparse T := by
  refine ⟨1, 0, fun n => ?_⟩
  simpa using sliceCount_tally_le_one hT n

/-! ## Section 2: Concrete Multi-Tape Off-Line Step Machines (`StepMachine`) -/

/-- Head movement direction on the read-only input tape or a read-write work tape. -/
inductive Dir : Type
  -- Move one cell left (clamping at cell `0`).
  | left
  -- Remain on the current cell.
  | stay
  -- Move one cell right.
  | right
  deriving DecidableEq, Repr

/-- Symbol read from the read-only two-way binary input tape (`⊢` at `0`, bits at `1..|w|`,
`⊣` at `|w| + 1`). -/
inductive InputSym : Type
  -- Left endmarker at position `0`.
  | leftEnd
  -- Input bit at position `1..|w|`.
  | sym (b : Bool)
  -- Right endmarker at position `|w| + 1`.
  | rightEnd
  deriving DecidableEq, Repr

/-- Symbol read from a semi-infinite read-write work tape (`⊢` at `0`, cells `Γ` at `1, 2, ...`). -/
inductive WorkSym (Γ : Type) : Type
  -- Read-only left endmarker at position `0`.
  | leftEnd
  -- Read-write cell at position `i + 1`.
  | cell (g : Γ)
  deriving DecidableEq, Repr

/-- Reads the symbol at position `p` on the read-only input tape for word `w`. -/
def inputSymAt (w : Word) (p : ℕ) : InputSym :=
  if p = 0 then .leftEnd
  else if h : p - 1 < w.length then .sym w[p - 1]
  else .rightEnd

/-- Advances an input-tape head position within `[0, len + 1]`. -/
def moveInput (len p : ℕ) : Dir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => min (len + 1) (p + 1)

/-- Advances a semi-infinite work-tape head position in `ℕ`, clamping at cell `0`. -/
def moveWork (p : ℕ) : Dir → ℕ
  | .left => p - 1
  | .stay => p
  | .right => p + 1

/-- State of one semi-infinite read-write work tape: head position `head` (`0` is left endmarker,
`i + 1` is cell `i`) and explicitly materialized cell prefix `cells`. -/
structure WorkTape (Γ : Type) where
  -- Current head position (`0` = left endmarker `⊢`, `i + 1` = cell `i`).
  head : ℕ
  -- Explicitly allocated work cells (`cells[i]` is tape position `i + 1`).
  cells : List Γ
  deriving DecidableEq, Repr

/-- Empty initial work tape: head on left endmarker `0`, no allocated cells. -/
def WorkTape.empty {Γ : Type} : WorkTape Γ := ⟨0, []⟩

/-- Reads the symbol under the work-tape head (`leftEnd` at `0`, `blank` past `cells.length`). -/
def WorkTape.read {Γ : Type} (blank : Γ) (t : WorkTape Γ) : WorkSym Γ :=
  if t.head = 0 then .leftEnd
  else .cell (t.cells.getD (t.head - 1) blank)

/-- Writes symbol `a` at index `i` of a cell list, padding with `blank` if needed. -/
def writeCell {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) : List Γ :=
  (l ++ List.replicate (i + 1 - l.length) blank).set i a

/-- `writeCell` yields a list of length `max l.length (i + 1)`. -/
@[simp] theorem writeCell_length {Γ : Type} (blank : Γ) (l : List Γ) (i : ℕ) (a : Γ) :
    (writeCell blank l i a).length = max l.length (i + 1) := by
  simp only [writeCell, List.length_set, List.length_append, List.length_replicate]
  omega

/-- Reading index `j` after `writeCell blank l i a` returns `a` at `j = i` and the previous
symbol elsewhere. -/
theorem writeCell_getD {Γ : Type} (blank : Γ) (l : List Γ) (i j : ℕ) (a : Γ) :
    (writeCell blank l i a).getD j blank = if j = i then a else l.getD j blank := by
  unfold writeCell
  set ext := l ++ List.replicate (i + 1 - l.length) blank with hext
  have hlen : ext.length = max l.length (i + 1) := by
    simp only [hext, List.length_append, List.length_replicate]; omega
  have hi : i < ext.length := by omega
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, List.getD_eq_getElem?_getD, List.getElem?_set_self hi, Option.getD_some]
  · simp only [hji, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_set_ne (Ne.symm hji)]
    by_cases hjl : j < l.length
    · rw [List.getElem?_append_left hjl]
    · have h1 : l[j]? = none := List.getElem?_eq_none (by omega)
      rw [h1]
      by_cases hje : j < ext.length
      · rw [List.getElem?_append_right (by omega)]
        have hrep : j - l.length < (List.replicate (i + 1 - l.length) blank).length := by
          simp; omega
        rw [List.getElem?_eq_getElem hrep, List.getElem_replicate]
        rfl
      · rw [List.getElem?_eq_none (by omega)]

/-- Applies a single work-tape transition `(writeSym, dir)`. On cell `0` (left endmarker), the
endmarker is read-only and only the head moves. -/
def WorkTape.update {Γ : Type} (blank : Γ) (t : WorkTape Γ) (a : Γ) (d : Dir) : WorkTape Γ :=
  if t.head = 0 then
    ⟨moveWork 0 d, t.cells⟩
  else
    ⟨moveWork t.head d, writeCell blank t.cells (t.head - 1) a⟩

/-- Space usage of one work tape: `max cells.length head`, measuring the farthest cell touched. -/
def WorkTape.space {Γ : Type} (t : WorkTape Γ) : ℕ :=
  max t.cells.length t.head

/-- An empty work tape uses `0` cells. -/
@[simp] theorem WorkTape.space_empty {Γ : Type} : (WorkTape.empty (Γ := Γ)).space = 0 := rfl

/-- One work-tape update increases `WorkTape.space` by at most `1`. -/
theorem WorkTape.space_update_le {Γ : Type} (blank : Γ) (t : WorkTape Γ) (a : Γ) (d : Dir) :
    (t.update blank a d).space ≤ t.space + 1 := by
  unfold WorkTape.update WorkTape.space
  split_ifs with h0
  · cases d <;> simp [moveWork, h0]
  · simp only [writeCell_length]
    cases d <;> (simp [moveWork]; omega)

/-- A finite-state off-line `k`-tape Turing machine with a read-only two-way binary input tape
and `k` semi-infinite read-write work tapes over `Γ`. -/
structure StepMachine (Q Γ : Type) (k : ℕ) where
  -- Initial control state.
  start : Q
  -- Accepting halting state.
  accept : Q
  -- Rejecting halting state.
  reject : Q
  -- Default blank work-tape symbol.
  blank : Γ
  -- Transition relation: `(state, inputSym, workSyms) ↦ List (nextState, inDir, workActions)`.
  delta : Q → InputSym → (Fin k → WorkSym Γ) → List (Q × Dir × (Fin k → Γ × Dir))
  -- Accepting and rejecting states are distinct.
  accept_ne_reject : accept ≠ reject

/-- Complete instantaneous configuration of a `k`-tape `StepMachine`. -/
structure Cfg (Q Γ : Type) (k : ℕ) where
  -- Current control state.
  state : Q
  -- Current input-tape head position in `[0, |w| + 1]`.
  inHead : ℕ
  -- Current state of all `k` work tapes.
  tapes : Fin k → WorkTape Γ

/-- Total work-tape space used by configuration `c` across all `k` work tapes (the read-only
input tape is not charged). -/
def Cfg.spaceUsed {Q Γ : Type} {k : ℕ} (c : Cfg Q Γ k) : ℕ :=
  ∑ i : Fin k, (c.tapes i).space

namespace StepMachine

variable {Q Γ : Type} {k : ℕ}

/-- Initial configuration: start state, input head at `⊢` (`0`), all `k` work tapes empty. -/
def init (M : StepMachine Q Γ k) : Cfg Q Γ k where
  state := M.start
  inHead := 0
  tapes := fun _ => WorkTape.empty

/-- The initial configuration uses `0` work space. -/
@[simp] theorem init_spaceUsed (M : StepMachine Q Γ k) : M.init.spaceUsed = 0 := by
  simp [init, Cfg.spaceUsed]

/-- Predicate asserting that control state `q` is halting (`accept` or `reject`). -/
def isHalting (M : StepMachine Q Γ k) (q : Q) : Prop :=
  q = M.accept ∨ q = M.reject

/-- Applies one transition record to configuration `c` on an input word of length `len`. -/
def applyTr (M : StepMachine Q Γ k) (len : ℕ) (c : Cfg Q Γ k)
    (tr : Q × Dir × (Fin k → Γ × Dir)) : Cfg Q Γ k where
  state := tr.1
  inHead := moveInput len c.inHead tr.2.1
  tapes := fun i => (c.tapes i).update M.blank (tr.2.2 i).1 (tr.2.2 i).2

/-- One step increases total work space by at most `k`. -/
theorem spaceUsed_applyTr_le (M : StepMachine Q Γ k) (len : ℕ) (c : Cfg Q Γ k)
    (tr : Q × Dir × (Fin k → Γ × Dir)) :
    (M.applyTr len c tr).spaceUsed ≤ c.spaceUsed + k := by
  unfold Cfg.spaceUsed applyTr
  calc ∑ i : Fin k, ((c.tapes i).update M.blank (tr.2.2 i).1 (tr.2.2 i).2).space
      ≤ ∑ i : Fin k, ((c.tapes i).space + 1) := by
        apply Finset.sum_le_sum
        intro i _
        exact WorkTape.space_update_le M.blank (c.tapes i) _ _
    _ = (∑ i : Fin k, (c.tapes i).space) + ∑ _i : Fin k, 1 := Finset.sum_add_distrib
    _ = (∑ i : Fin k, (c.tapes i).space) + k := by simp

/-- Successor configuration list of `c` on input `w`; halting configurations have no successors. -/
def nextCfgs [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (c : Cfg Q Γ k) :
    List (Cfg Q Γ k) :=
  if c.state = M.accept ∨ c.state = M.reject then []
  else
    (M.delta c.state (inputSymAt w c.inHead) (fun i => (c.tapes i).read M.blank)).map
      (M.applyTr w.length c)

/-- A `StepMachine` is deterministic when every transition entry has at most one successor. -/
def IsDet (M : StepMachine Q Γ k) : Prop :=
  ∀ q a g, (M.delta q a g).length ≤ 1

/-- Exact `n`-step reachability relation on configurations of `M` on input `w`. -/
inductive Reach [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) :
    ℕ → Cfg Q Γ k → Cfg Q Γ k → Prop
  | refl (c : Cfg Q Γ k) : Reach M w 0 c c
  | step {n : ℕ} {c d e : Cfg Q Γ k} :
      d ∈ M.nextCfgs w c → Reach M w n d e → Reach M w (n + 1) c e

/-- Concatenation of reachability paths. -/
theorem reach_trans [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) {m n : ℕ}
    {c d e : Cfg Q Γ k} (h1 : M.Reach w m c d) (h2 : M.Reach w n d e) :
    M.Reach w (m + n) c e := by
  induction h1 with
  | refl => simpa using h2
  | @step m' a b _ hstep _ ih =>
    have := ih h2
    rw [show m' + 1 + n = (m' + n) + 1 by omega]
    exact .step hstep this

/-- Every computation path from `c` reaches a halting configuration within `t` steps. -/
inductive HaltsIn [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) :
    ℕ → Cfg Q Γ k → Prop
  | halt {t : ℕ} {c : Cfg Q Γ k} (hh : M.isHalting c.state) : HaltsIn M w t c
  | step {t : ℕ} {c : Cfg Q Γ k} (hnext : ∀ d ∈ M.nextCfgs w c, HaltsIn M w t d) :
      HaltsIn M w (t + 1) c

/-- Halting within `t` steps is monotone in `t`. -/
theorem haltsIn_mono [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) {t₁ t₂ : ℕ}
    (hle : t₁ ≤ t₂) {c : Cfg Q Γ k} (h : M.HaltsIn w t₁ c) : M.HaltsIn w t₂ c := by
  induction h generalizing t₂ with
  | halt hh => exact .halt hh
  | @step t c hnext ih =>
    cases t₂ with
    | zero => omega
    | succ t₂' => exact .step fun d hd => ih d hd (by omega)

/-- Existence of an accepting computation path from `c` of length at most `t`. -/
def AcceptsIn [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (t : ℕ) (c : Cfg Q Γ k) :
    Prop :=
  ∃ n ≤ t, ∃ d, M.Reach w n c d ∧ d.state = M.accept

/-- Existence of an accepting computation path from `c` of any finite length. -/
def Accepts [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (c : Cfg Q Γ k) : Prop :=
  ∃ n d, M.Reach w n c d ∧ d.state = M.accept

/-- `AcceptsIn` implies `Accepts`. -/
theorem accepts_of_acceptsIn [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word} {t : ℕ}
    {c : Cfg Q Γ k} (h : M.AcceptsIn w t c) : M.Accepts w c := by
  rcases h with ⟨n, _, d, hr, hacc⟩
  exact ⟨n, d, hr, hacc⟩

/-- Halting configurations have no outgoing transitions in `nextCfgs`. -/
theorem nextCfgs_of_isHalting [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word}
    {c : Cfg Q Γ k} (hh : M.isHalting c.state) : M.nextCfgs w c = [] := by
  unfold nextCfgs
  exact ite_eq_left_iff.mpr (fun h => absurd hh h)

/-- Along any path from a halting configuration, the length must be `0`. -/
theorem reach_of_isHalting [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word} {n : ℕ}
    {c d : Cfg Q Γ k} (hh : M.isHalting c.state) (hr : M.Reach w n c d) : n = 0 ∧ d = c := by
  cases hr with
  | refl => exact ⟨rfl, rfl⟩
  | step hstep _ =>
    rw [nextCfgs_of_isHalting hh] at hstep
    cases hstep

/-- If every path from `c` halts within `t` steps, then any reachable configuration is reached
within `t` steps. -/
theorem reach_le_of_haltsIn [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word} {t n : ℕ}
    {c d : Cfg Q Γ k} (hH : M.HaltsIn w t c) (hr : M.Reach w n c d) : n ≤ t := by
  induction hH generalizing n d with
  | halt hh =>
    have ⟨hn, _⟩ := reach_of_isHalting hh hr
    omega
  | @step t c hnext ih =>
    cases hr with
    | refl => omega
    | step hstep hr' =>
      have := ih _ hstep hr'
      omega

/-- Under `HaltsIn w t c`, `AcceptsIn w t c` is equivalent to `Accepts w c`. -/
theorem acceptsIn_iff_accepts_of_haltsIn [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word}
    {t : ℕ} {c : Cfg Q Γ k} (hH : M.HaltsIn w t c) :
    M.AcceptsIn w t c ↔ M.Accepts w c := by
  constructor
  · exact accepts_of_acceptsIn
  · rintro ⟨n, d, hr, hacc⟩
    exact ⟨n, reach_le_of_haltsIn hH hr, d, hr, hacc⟩

/-- Every configuration reachable from `c` uses at most `s` work-tape cells. -/
def SpaceBound [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (s : ℕ) (c : Cfg Q Γ k) :
    Prop :=
  ∀ n d, M.Reach w n c d → d.spaceUsed ≤ s

/-- `SpaceBound` is monotone in `s`. -/
theorem spaceBound_mono [DecidableEq Q] {M : StepMachine Q Γ k} {w : Word} {s₁ s₂ : ℕ}
    (hle : s₁ ≤ s₂) {c : Cfg Q Γ k} (h : M.SpaceBound w s₁ c) : M.SpaceBound w s₂ c :=
  fun n d hr => le_trans (h n d hr) hle

/-- Along an `n`-step path, total work space grows by at most `n * k`. -/
theorem spaceUsed_reach_le [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) {n : ℕ}
    {c d : Cfg Q Γ k} (hr : M.Reach w n c d) : d.spaceUsed ≤ c.spaceUsed + n * k := by
  induction hr with
  | refl => simp
  | @step m a b e hstep _ ih =>
    simp only [nextCfgs] at hstep
    split_ifs at hstep
    · cases hstep
    · simp only [List.mem_map] at hstep
      rcases hstep with ⟨tr, _, rfl⟩
      have h1 := M.spaceUsed_applyTr_le w.length a tr
      calc e.spaceUsed ≤ (M.applyTr w.length a tr).spaceUsed + m * k := ih
        _ ≤ (a.spaceUsed + k) + m * k := Nat.add_le_add_right h1 _
        _ = a.spaceUsed + (m + 1) * k := by rw [Nat.succ_mul]; omega

/-- Executable bounded nondeterministic acceptance evaluator: returns `true` iff `AcceptsIn`. -/
def evalNDet [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) : ℕ → Cfg Q Γ k → Bool
  | 0, c => decide (c.state = M.accept)
  | t + 1, c =>
    if c.state = M.accept then true
    else if c.state = M.reject then false
    else (M.nextCfgs w c).any (evalNDet M w t)

/-- `evalNDet M w t c = true` iff `M.AcceptsIn w t c`. -/
theorem evalNDet_eq_true_iff [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) :
    ∀ (t : ℕ) (c : Cfg Q Γ k), M.evalNDet w t c = true ↔ M.AcceptsIn w t c
  | 0, c => by
    simp only [evalNDet, decide_eq_true_eq, AcceptsIn]
    constructor
    · intro h; exact ⟨0, le_refl _, c, .refl c, h⟩
    · rintro ⟨n, hn, d, hr, hd⟩
      obtain rfl : n = 0 := Nat.le_zero.mp hn
      cases hr
      exact hd
  | t + 1, c => by
    simp only [evalNDet]
    split_ifs with hacc hrej
    · simp only [true_iff]
      exact ⟨0, Nat.zero_le _, c, .refl c, hacc⟩
    · simp only [false_iff]
      rintro ⟨n, _, d, hr, hd⟩
      have ⟨_, heq⟩ := reach_of_isHalting (Or.inr hrej) hr
      subst heq
      exact M.accept_ne_reject (hd.symm.trans hrej)
    · simp only [List.any_eq_true, evalNDet_eq_true_iff M w t]
      constructor
      · rintro ⟨d, hd, n, hn, e, hr, he⟩
        exact ⟨n + 1, Nat.succ_le_succ hn, e, .step hd hr, he⟩
      · rintro ⟨n, hn, e, hr, he⟩
        cases hr with
        | refl => exact absurd he hacc
        | @step m _ d _ hstep hr' =>
          exact ⟨d, hstep, m, Nat.le_of_succ_le_succ hn, e, hr', he⟩

/-- Single deterministic step: returns `none` if halting or stuck, else `some c'`. -/
def detStep [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (c : Cfg Q Γ k) :
    Option (Cfg Q Γ k) :=
  (M.nextCfgs w c).head?

/-- Fuel-bounded deterministic run returning the final configuration reached within `t` steps. -/
def detRunCfg [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) :
    ℕ → Cfg Q Γ k → Cfg Q Γ k
  | 0, c => c
  | t + 1, c =>
    match M.detStep w c with
    | none => c
    | some c' => M.detRunCfg w t c'

/-- Fuel-bounded deterministic decision result: `some true` if accepted, `some false` if rejected,
`none` if still running after `t` steps. -/
def detRun [DecidableEq Q] (M : StepMachine Q Γ k) (w : Word) (t : ℕ) (c : Cfg Q Γ k) :
    Option Bool :=
  let fin := M.detRunCfg w t c
  if fin.state = M.accept then some true
  else if fin.state = M.reject then some false
  else none

/-- For a deterministic machine, every successor in `nextCfgs` equals the unique `detStep`. -/
theorem mem_nextCfgs_iff_detStep [DecidableEq Q] {M : StepMachine Q Γ k} (hD : M.IsDet)
    (w : Word) (c d : Cfg Q Γ k) :
    d ∈ M.nextCfgs w c ↔ M.detStep w c = some d := by
  unfold detStep
  have hlen : (M.nextCfgs w c).length ≤ 1 := by
    unfold nextCfgs
    split_ifs
    · simp
    · simp only [List.length_map]
      exact hD _ _ _
  cases h : M.nextCfgs w c with
  | nil => simp
  | cons x xs =>
    cases xs with
    | nil => simp [eq_comm]
    | cons _ _ => simp [h] at hlen

/-- If `detRunCfg M w t c` reaches a halting configuration `d`, then `M.HaltsIn w t c`,
`M.Reach w m c d` for some `m ≤ t`, and every reachable configuration lies on this unique run. -/
theorem detRunCfg_haltsIn [DecidableEq Q] {M : StepMachine Q Γ k} (hD : M.IsDet)
    (w : Word) : ∀ (t : ℕ) (c : Cfg Q Γ k),
    M.isHalting (M.detRunCfg w t c).state →
    M.HaltsIn w t c ∧
      ∃ m ≤ t, M.Reach w m c (M.detRunCfg w t c)
  | 0, c, hh => ⟨.halt hh, 0, le_refl _, .refl c⟩
  | t + 1, c, hh => by
    simp only [detRunCfg] at hh ⊢
    cases hst : M.detStep w c with
    | none =>
      simp only [hst] at hh
      exact ⟨.halt hh, 0, Nat.zero_le _, .refl c⟩
    | some c' =>
      simp only [hst] at hh
      obtain ⟨hH', m, hm, hr'⟩ := detRunCfg_haltsIn hD w t c' hh
      have hmem : c' ∈ M.nextCfgs w c := (mem_nextCfgs_iff_detStep hD w c c').mpr hst
      refine ⟨.step fun d hd => ?_, m + 1, Nat.succ_le_succ hm, .step hmem hr'⟩
      have heq : some d = some c' := ((mem_nextCfgs_iff_detStep hD w c d).mp hd).symm.trans hst
      cases heq
      exact hH'

/-- On a deterministic machine, every reachable configuration along a path from `c` of length
`≤ t` that halts at `detRunCfg M w t c` ends at that same halting configuration. -/
theorem det_reach_unique [DecidableEq Q] {M : StepMachine Q Γ k} (hD : M.IsDet)
    (w : Word) : ∀ {m n : ℕ} {c d₁ d₂ : Cfg Q Γ k},
    M.Reach w m c d₁ → M.Reach w n c d₂ →
    M.isHalting d₁.state → M.isHalting d₂.state → m = n ∧ d₁ = d₂
  | 0, 0, c, _, _, .refl _, .refl _, _, _ => ⟨rfl, rfl⟩
  | 0, _ + 1, c, _, _, .refl _, .step hs _, hh₁, _ => by
    rw [nextCfgs_of_isHalting hh₁] at hs; cases hs
  | _ + 1, 0, c, _, _, .step hs _, .refl _, _, hh₂ => by
    rw [nextCfgs_of_isHalting hh₂] at hs; cases hs
  | m + 1, n + 1, c, d₁, d₂, .step hs₁ hr₁, .step hs₂ hr₂, hh₁, hh₂ => by
    have h1 := (mem_nextCfgs_iff_detStep hD w c _).mp hs₁
    have h2 := (mem_nextCfgs_iff_detStep hD w c _).mp hs₂
    have heq : some _ = some _ := h1.symm.trans h2
    cases heq
    obtain ⟨hmn, hd⟩ := det_reach_unique hD w hr₁ hr₂ hh₁ hh₂
    exact ⟨congrArg Nat.succ hmn, hd⟩

/-- Exact equivalence for deterministic machines: if `detRun M w t c = some b`, then `M` halts
within `t` steps and accepts iff `b = true`. -/
theorem detRun_eq_some_spec [DecidableEq Q] {M : StepMachine Q Γ k} (hD : M.IsDet)
    (w : Word) (t : ℕ) (c : Cfg Q Γ k) (b : Bool) (h : M.detRun w t c = some b) :
    M.HaltsIn w t c ∧ (M.AcceptsIn w t c ↔ b = true) := by
  unfold detRun at h
  dsimp only at h
  by_cases hacc : (M.detRunCfg w t c).state = M.accept
  · simp only [hacc, ↓reduceIte] at h
    cases h
    obtain ⟨hH, m, hm, hr⟩ := detRunCfg_haltsIn hD w t c (Or.inl hacc)
    exact ⟨hH, ⟨fun _ => rfl, fun _ => ⟨m, hm, M.detRunCfg w t c, hr, hacc⟩⟩⟩
  · simp only [hacc, ↓reduceIte] at h
    by_cases hrej : (M.detRunCfg w t c).state = M.reject
    · simp only [hrej, ↓reduceIte] at h
      cases h
      obtain ⟨hH, m, hm, hr⟩ := detRunCfg_haltsIn hD w t c (Or.inr hrej)
      refine ⟨hH, ⟨?_, fun hb => by cases hb⟩⟩
      rintro ⟨n, _, d, hrd, hdacc⟩
      obtain ⟨_, hdeq⟩ := det_reach_unique hD w hr hrd (Or.inr hrej) (Or.inl hdacc)
      subst hdeq
      exact False.elim (M.accept_ne_reject (hdacc.symm.trans hrej))
    · simp only [hrej, ↓reduceIte] at h
      cases h

/-- `M` decides language `L` in exact time `T`: on every input `w`, every computation path halts
within `T |w|` steps and `M` accepts iff `L w = true`. -/
def DecidesInTime [DecidableEq Q] (M : StepMachine Q Γ k) (T : ℕ → ℕ) (L : Language) : Prop :=
  ∀ w : Word, M.HaltsIn w (T w.length) M.init ∧ (M.AcceptsIn w (T w.length) M.init ↔ L w = true)

/-- `M` decides language `L` in exact work space `S`: on every input `w`, every computation path
halts, every reachable configuration uses at most `S |w|` work cells, and `M` accepts iff
`L w = true`. -/
def DecidesInSpace [DecidableEq Q] (M : StepMachine Q Γ k) (S : ℕ → ℕ) (L : Language) : Prop :=
  ∀ w : Word,
    (∃ t, M.HaltsIn w t M.init) ∧
    M.SpaceBound w (S w.length) M.init ∧
    (M.Accepts w M.init ↔ L w = true)

/-- Monotonicity of `DecidesInTime` under larger time bounds. -/
theorem DecidesInTime.mono [DecidableEq Q] {M : StepMachine Q Γ k} {T₁ T₂ : ℕ → ℕ} {L : Language}
    (h : M.DecidesInTime T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) : M.DecidesInTime T₂ L := by
  intro w
  obtain ⟨hH, hA⟩ := h w
  have hH₂ := M.haltsIn_mono w (hle w.length) hH
  refine ⟨hH₂, ?_⟩
  rw [acceptsIn_iff_accepts_of_haltsIn hH₂, ← acceptsIn_iff_accepts_of_haltsIn hH]
  exact hA

/-- Monotonicity of `DecidesInSpace` under larger space bounds. -/
theorem DecidesInSpace.mono [DecidableEq Q] {M : StepMachine Q Γ k} {S₁ S₂ : ℕ → ℕ} {L : Language}
    (h : M.DecidesInSpace S₁ L) (hle : ∀ n, S₁ n ≤ S₂ n) : M.DecidesInSpace S₂ L := by
  intro w
  obtain ⟨hH, hS, hA⟩ := h w
  exact ⟨hH, spaceBound_mono (hle w.length) hS, hA⟩

/-- Every time-`T` decider with `k` work tapes also decides `L` in space `T · k`. -/
theorem DecidesInTime.toDecidesInSpace [DecidableEq Q] {M : StepMachine Q Γ k} {T : ℕ → ℕ}
    {L : Language} (h : M.DecidesInTime T L) :
    M.DecidesInSpace (fun n => T n * k) L := by
  intro w
  obtain ⟨hH, hA⟩ := h w
  refine ⟨⟨T w.length, hH⟩, fun n d hr => ?_, ?_⟩
  · have hn : n ≤ T w.length := reach_le_of_haltsIn hH hr
    have hsp := M.spaceUsed_reach_le w hr
    rw [init_spaceUsed, Nat.zero_add] at hsp
    exact le_trans hsp (Nat.mul_le_mul_right k hn)
  · rw [← acceptsIn_iff_accepts_of_haltsIn hH]
    exact hA

end StepMachine

/-! ## Section 3: Explicit Concrete Complexity Classes (`DTIME`, `NTIME`, `DSPACE`, `NSPACE`) -/

/-- Exact deterministic time class `DTIME(T)`: languages decided by some finite deterministic
`StepMachine` within `T(|w|)` steps. -/
def DTIME (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (k : ℕ) (M : StepMachine Q Γ k), M.IsDet ∧ M.DecidesInTime T L

/-- Exact nondeterministic time class `NTIME(T)`: languages decided by some finite `StepMachine`
within `T(|w|)` steps. -/
def NTIME (T : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (k : ℕ) (M : StepMachine Q Γ k), M.DecidesInTime T L

/-- Exact deterministic space class `DSPACE(S)`: languages decided by some finite halting
deterministic `StepMachine` within `S(|w|)` work-tape cells. -/
def DSPACE (S : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (k : ℕ) (M : StepMachine Q Γ k), M.IsDet ∧ M.DecidesInSpace S L

/-- Exact nondeterministic space class `NSPACE(S)`: languages decided by some finite halting
`StepMachine` within `S(|w|)` work-tape cells. -/
def NSPACE (S : ℕ → ℕ) (L : Language) : Prop :=
  ∃ (Q Γ : Type) (_ : Fintype Q) (_ : DecidableEq Q) (_ : Fintype Γ) (_ : DecidableEq Γ)
    (k : ℕ) (M : StepMachine Q Γ k), M.DecidesInSpace S L

/-- Asymptotic deterministic time class `DTIME(O(f))`. -/
def DetTimeClass (f : ℕ → ℕ) (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ DTIME (fun n => c * (f n + 1)) L

/-- Asymptotic nondeterministic time class `NTIME(O(f))`. -/
def NDetTimeClass (f : ℕ → ℕ) (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ NTIME (fun n => c * (f n + 1)) L

/-- Asymptotic deterministic space class `DSPACE(O(s))`. -/
def DetSpaceClass (s : ℕ → ℕ) (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ DSPACE (fun n => c * (s n + 1)) L

/-- Asymptotic nondeterministic space class `NSPACE(O(s))`. -/
def NDetSpaceClass (s : ℕ → ℕ) (L : Language) : Prop :=
  ∃ c : ℕ, 1 ≤ c ∧ NSPACE (fun n => c * (s n + 1)) L

/-- `P = ⋃_k DTIME(O((n + 1)^k))`. -/
def InP (L : Language) : Prop := ∃ k : ℕ, DetTimeClass (fun n => (n + 1) ^ k) L

/-- `NP = ⋃_k NTIME(O((n + 1)^k))`. -/
def InNP (L : Language) : Prop := ∃ k : ℕ, NDetTimeClass (fun n => (n + 1) ^ k) L

/-- `E = ⋃_c DTIME(O(2^(c * (n + 1))))`. -/
def InE (L : Language) : Prop := ∃ c : ℕ, DetTimeClass (fun n => 2 ^ (c * (n + 1))) L

/-- `NE = ⋃_c NTIME(O(2^(c * (n + 1))))`. -/
def InNE (L : Language) : Prop := ∃ c : ℕ, NDetTimeClass (fun n => 2 ^ (c * (n + 1))) L

/-- `EXP = ⋃_k DTIME(O(2^((n + 1)^k)))`. -/
def InEXP (L : Language) : Prop := ∃ k : ℕ, DetTimeClass (fun n => 2 ^ ((n + 1) ^ k)) L

/-- `NEXP = ⋃_k NTIME(O(2^((n + 1)^k)))`. -/
def InNEXP (L : Language) : Prop := ∃ k : ℕ, NDetTimeClass (fun n => 2 ^ ((n + 1) ^ k)) L

/-- Quasipolynomial deterministic time `QP = ⋃_k DTIME(O(2^((log₂(n + 2) + 1)^k)))`. -/
def InQP (L : Language) : Prop :=
  ∃ k : ℕ, DetTimeClass (fun n => 2 ^ ((Nat.log 2 (n + 2) + 1) ^ k)) L

/-- Quasipolynomial nondeterministic time `NQP = ⋃_k NTIME(O(2^((log₂(n + 2) + 1)^k)))`. -/
def InNQP (L : Language) : Prop :=
  ∃ k : ℕ, NDetTimeClass (fun n => 2 ^ ((Nat.log 2 (n + 2) + 1) ^ k)) L

/-- `L = DSPACE(O(log n))`. -/
def InLOGSPACE (L : Language) : Prop :=
  DetSpaceClass (fun n => Nat.log 2 (n + 2) + 1) L

/-- `NL = NSPACE(O(log n))`. -/
def InNL (L : Language) : Prop :=
  NDetSpaceClass (fun n => Nat.log 2 (n + 2) + 1) L

/-- `LINSPACE = DSPACE(O(n))`. -/
def InLINSPACE (L : Language) : Prop :=
  DetSpaceClass (fun n => n + 1) L

/-- `NLINSPACE = NSPACE(O(n))`. -/
def InNLINSPACE (L : Language) : Prop :=
  NDetSpaceClass (fun n => n + 1) L

/-- `PSPACE = ⋃_k DSPACE(O((n + 1)^k))`. -/
def InPSPACE (L : Language) : Prop :=
  ∃ k : ℕ, DetSpaceClass (fun n => (n + 1) ^ k) L

/-- `NPSPACE = ⋃_k NSPACE(O((n + 1)^k))`. -/
def InNPSPACE (L : Language) : Prop :=
  ∃ k : ℕ, NDetSpaceClass (fun n => (n + 1) ^ k) L

/-- `DTIME(T) ⊆ NTIME(T)` with zero overhead. -/
theorem dtime_subset_ntime {T : ℕ → ℕ} {L : Language} (h : DTIME T L) : NTIME T L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, _, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩

/-- `DSPACE(S) ⊆ NSPACE(S)` with zero overhead. -/
theorem dspace_subset_nspace {S : ℕ → ℕ} {L : Language} (h : DSPACE S L) : NSPACE S L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, _, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩

/-- `DetTimeClass f ⊆ NDetTimeClass f`. -/
theorem detTimeClass_subset_nDetTimeClass {f : ℕ → ℕ} {L : Language} (h : DetTimeClass f L) :
    NDetTimeClass f L := by
  rcases h with ⟨c, hc, hM⟩
  exact ⟨c, hc, dtime_subset_ntime hM⟩

/-- `DetSpaceClass s ⊆ NDetSpaceClass s`. -/
theorem detSpaceClass_subset_nDetSpaceClass {s : ℕ → ℕ} {L : Language} (h : DetSpaceClass s L) :
    NDetSpaceClass s L := by
  rcases h with ⟨c, hc, hM⟩
  exact ⟨c, hc, dspace_subset_nspace hM⟩

/-- Monotonicity of `DTIME`. -/
theorem dtime_mono {T₁ T₂ : ℕ → ℕ} {L : Language} (h : DTIME T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) :
    DTIME T₂ L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD, hM.mono hle⟩

/-- Monotonicity of `NTIME`. -/
theorem ntime_mono {T₁ T₂ : ℕ → ℕ} {L : Language} (h : NTIME T₁ L) (hle : ∀ n, T₁ n ≤ T₂ n) :
    NTIME T₂ L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM.mono hle⟩

/-- Monotonicity of `DSPACE`. -/
theorem dspace_mono {S₁ S₂ : ℕ → ℕ} {L : Language} (h : DSPACE S₁ L) (hle : ∀ n, S₁ n ≤ S₂ n) :
    DSPACE S₂ L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD, hM.mono hle⟩

/-- Monotonicity of `NSPACE`. -/
theorem nspace_mono {S₁ S₂ : ℕ → ℕ} {L : Language} (h : NSPACE S₁ L) (hle : ∀ n, S₁ n ≤ S₂ n) :
    NSPACE S₂ L := by
  rcases h with ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
  exact ⟨Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM.mono hle⟩

/-- Big-O monotonicity of `DetTimeClass`. -/
theorem detTimeClass_mono {f g : ℕ → ℕ} {L : Language} (h : DetTimeClass f L)
    (hfg : ∃ a : ℕ, ∀ n, f n ≤ a * (g n + 1)) : DetTimeClass g L := by
  rcases h with ⟨c, hc, hM⟩
  rcases hfg with ⟨a, ha⟩
  refine ⟨c * (a + 1), Nat.mul_pos hc (Nat.succ_pos a), dtime_mono hM fun n => ?_⟩
  have h1 : f n + 1 ≤ (a + 1) * (g n + 1) := by
    have := ha n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h1

/-- Big-O monotonicity of `NDetTimeClass`. -/
theorem nDetTimeClass_mono {f g : ℕ → ℕ} {L : Language} (h : NDetTimeClass f L)
    (hfg : ∃ a : ℕ, ∀ n, f n ≤ a * (g n + 1)) : NDetTimeClass g L := by
  rcases h with ⟨c, hc, hM⟩
  rcases hfg with ⟨a, ha⟩
  refine ⟨c * (a + 1), Nat.mul_pos hc (Nat.succ_pos a), ntime_mono hM fun n => ?_⟩
  have h1 : f n + 1 ≤ (a + 1) * (g n + 1) := by
    have := ha n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h1

/-- Big-O monotonicity of `DetSpaceClass`. -/
theorem detSpaceClass_mono {s t : ℕ → ℕ} {L : Language} (h : DetSpaceClass s L)
    (hst : ∃ a : ℕ, ∀ n, s n ≤ a * (t n + 1)) : DetSpaceClass t L := by
  rcases h with ⟨c, hc, hM⟩
  rcases hst with ⟨a, ha⟩
  refine ⟨c * (a + 1), Nat.mul_pos hc (Nat.succ_pos a), dspace_mono hM fun n => ?_⟩
  have h1 : s n + 1 ≤ (a + 1) * (t n + 1) := by
    have := ha n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h1

/-- Big-O monotonicity of `NDetSpaceClass`. -/
theorem nDetSpaceClass_mono {s t : ℕ → ℕ} {L : Language} (h : NDetSpaceClass s L)
    (hst : ∃ a : ℕ, ∀ n, s n ≤ a * (t n + 1)) : NDetSpaceClass t L := by
  rcases h with ⟨c, hc, hM⟩
  rcases hst with ⟨a, ha⟩
  refine ⟨c * (a + 1), Nat.mul_pos hc (Nat.succ_pos a), nspace_mono hM fun n => ?_⟩
  have h1 : s n + 1 ≤ (a + 1) * (t n + 1) := by
    have := ha n
    rw [Nat.add_mul, Nat.one_mul]
    omega
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c h1

/-- `DetTimeClass f ⊆ DetSpaceClass f`. -/
theorem detTimeClass_subset_detSpaceClass {f : ℕ → ℕ} {L : Language} (h : DetTimeClass f L) :
    DetSpaceClass f L := by
  rcases h with ⟨c, hc, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD, hM⟩
  refine ⟨c * (k + 1), Nat.mul_pos hc (Nat.succ_pos k), Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hD,
    hM.toDecidesInSpace.mono fun n => ?_⟩
  rw [Nat.mul_right_comm c (k + 1) (f n + 1)]
  exact Nat.mul_le_mul_left (c * (f n + 1)) (Nat.le_succ k)

/-- `NDetTimeClass f ⊆ NDetSpaceClass f`. -/
theorem nDetTimeClass_subset_nDetSpaceClass {f : ℕ → ℕ} {L : Language} (h : NDetTimeClass f L) :
    NDetSpaceClass f L := by
  rcases h with ⟨c, hc, Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M, hM⟩
  refine ⟨c * (k + 1), Nat.mul_pos hc (Nat.succ_pos k), Q, Γ, hQ, hdQ, hΓ, hdΓ, k, M,
    hM.toDecidesInSpace.mono fun n => ?_⟩
  rw [Nat.mul_right_comm c (k + 1) (f n + 1)]
  exact Nat.mul_le_mul_left (c * (f n + 1)) (Nat.le_succ k)

/-- Elementary bound `n + 1 ≤ 2 ^ (n + 1)`. -/
theorem succ_le_two_pow_succ (n : ℕ) : n + 1 ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ]; omega

/-- Elementary bound `(n + 1) ^ k ≤ 2 ^ (k * (n + 1))`. -/
theorem poly_le_exp (n k : ℕ) : (n + 1) ^ k ≤ 2 ^ (k * (n + 1)) := by
  calc (n + 1) ^ k ≤ (2 ^ (n + 1)) ^ k := Nat.pow_le_pow_left (succ_le_two_pow_succ n) k
    _ = 2 ^ ((n + 1) * k) := (pow_mul 2 (n + 1) k).symm
    _ = 2 ^ (k * (n + 1)) := by rw [Nat.mul_comm]

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Language} (h : InP L) : InNP L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, detTimeClass_subset_nDetTimeClass hk⟩

/-- `E ⊆ NE`. -/
theorem inE_subset_inNE {L : Language} (h : InE L) : InNE L := by
  rcases h with ⟨c, hc⟩
  exact ⟨c, detTimeClass_subset_nDetTimeClass hc⟩

/-- `EXP ⊆ NEXP`. -/
theorem inEXP_subset_inNEXP {L : Language} (h : InEXP L) : InNEXP L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, detTimeClass_subset_nDetTimeClass hk⟩

/-- `P ⊆ E`. -/
theorem inP_subset_inE {L : Language} (h : InP L) : InE L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, detTimeClass_mono hk ⟨1, fun n => by
    simpa using le_trans (poly_le_exp n k) (Nat.le_succ _)⟩⟩

/-- `NP ⊆ NE`. -/
theorem inNP_subset_inNE {L : Language} (h : InNP L) : InNE L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, nDetTimeClass_mono hk ⟨1, fun n => by
    simpa using le_trans (poly_le_exp n k) (Nat.le_succ _)⟩⟩

/-- Elementary linear-vs-polynomial bound `c * (n + 1) ≤ c + (n + 1) ^ (c + 1)`. -/
private theorem linear_le_const_add_poly (c n : ℕ) :
    c * (n + 1) ≤ c + (n + 1) ^ (c + 1) := by
  by_cases hn : n = 0
  · subst hn; simp
  · have h2 : 2 ≤ n + 1 := by omega
    have hpow : c ≤ (n + 1) ^ c := by
      induction c with
      | zero => simp
      | succ c ih =>
        rw [pow_succ]
        have hpos : 1 ≤ (n + 1) ^ c := Nat.one_le_pow c (n + 1) (by omega)
        have hmul : (n + 1) ^ c * 2 ≤ (n + 1) ^ c * (n + 1) := Nat.mul_le_mul_left _ h2
        omega
    calc c * (n + 1) ≤ (n + 1) ^ c * (n + 1) := Nat.mul_le_mul_right (n + 1) hpow
      _ = (n + 1) ^ (c + 1) := (pow_succ (n + 1) c).symm
      _ ≤ c + (n + 1) ^ (c + 1) := Nat.le_add_left _ _

/-- `E ⊆ EXP`. -/
theorem inE_subset_inEXP {L : Language} (h : InE L) : InEXP L := by
  rcases h with ⟨c, hc⟩
  refine ⟨c + 1, detTimeClass_mono hc ⟨2 ^ c, fun n => ?_⟩⟩
  have h1 := linear_le_const_add_poly c n
  calc 2 ^ (c * (n + 1)) ≤ 2 ^ (c + (n + 1) ^ (c + 1)) := Nat.pow_le_pow_right (by omega) h1
    _ = 2 ^ c * 2 ^ ((n + 1) ^ (c + 1)) := pow_add 2 c _
    _ ≤ 2 ^ c * (2 ^ ((n + 1) ^ (c + 1)) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- `NE ⊆ NEXP`. -/
theorem inNE_subset_inNEXP {L : Language} (h : InNE L) : InNEXP L := by
  rcases h with ⟨c, hc⟩
  refine ⟨c + 1, nDetTimeClass_mono hc ⟨2 ^ c, fun n => ?_⟩⟩
  have h1 := linear_le_const_add_poly c n
  calc 2 ^ (c * (n + 1)) ≤ 2 ^ (c + (n + 1) ^ (c + 1)) := Nat.pow_le_pow_right (by omega) h1
    _ = 2 ^ c * 2 ^ ((n + 1) ^ (c + 1)) := pow_add 2 c _
    _ ≤ 2 ^ c * (2 ^ ((n + 1) ^ (c + 1)) + 1) := Nat.mul_le_mul_left _ (Nat.le_succ _)

/-- `L ⊆ NL`. -/
theorem inLOGSPACE_subset_inNL {L : Language} (h : InLOGSPACE L) : InNL L :=
  detSpaceClass_subset_nDetSpaceClass h

/-- `LINSPACE ⊆ NLINSPACE`. -/
theorem inLINSPACE_subset_inNLINSPACE {L : Language} (h : InLINSPACE L) : InNLINSPACE L :=
  detSpaceClass_subset_nDetSpaceClass h

/-- `PSPACE ⊆ NPSPACE`. -/
theorem inPSPACE_subset_inNPSPACE {L : Language} (h : InPSPACE L) : InNPSPACE L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, detSpaceClass_subset_nDetSpaceClass hk⟩

/-- `L ⊆ LINSPACE`. -/
theorem inLOGSPACE_subset_inLINSPACE {L : Language} (h : InLOGSPACE L) : InLINSPACE L := by
  refine detSpaceClass_mono h ⟨2, fun n => ?_⟩
  have hlog : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  omega

/-- `NL ⊆ NLINSPACE`. -/
theorem inNL_subset_inNLINSPACE {L : Language} (h : InNL L) : InNLINSPACE L := by
  refine nDetSpaceClass_mono h ⟨2, fun n => ?_⟩
  have hlog : Nat.log 2 (n + 2) ≤ n + 2 := Nat.log_le_self 2 (n + 2)
  omega

/-- `LINSPACE ⊆ PSPACE`. -/
theorem inLINSPACE_subset_inPSPACE {L : Language} (h : InLINSPACE L) : InPSPACE L :=
  ⟨1, detSpaceClass_mono h ⟨1, fun n => by simp⟩⟩

/-- `NLINSPACE ⊆ NPSPACE`. -/
theorem inNLINSPACE_subset_inNPSPACE {L : Language} (h : InNLINSPACE L) : InNPSPACE L :=
  ⟨1, nDetSpaceClass_mono h ⟨1, fun n => by simp⟩⟩

/-- `P ⊆ PSPACE`. -/
theorem inP_subset_inPSPACE {L : Language} (h : InP L) : InPSPACE L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, detTimeClass_subset_detSpaceClass hk⟩

/-- `NP ⊆ NPSPACE`. -/
theorem inNP_subset_inNPSPACE {L : Language} (h : InNP L) : InNPSPACE L := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, nDetTimeClass_subset_nDetSpaceClass hk⟩

/-! ## Section 4: Binary Tape Alphabet and Transducer Composition (`composeTransducer`) -/

/-- Three-symbol binary work-tape alphabet `{blank, 0, 1}` used by concrete transducers. -/
inductive BitSym : Type
  -- Empty work-tape cell.
  | blank
  -- Binary `false` (`0`).
  | bit0
  -- Binary `true` (`1`).
  | bit1
  deriving DecidableEq, Repr

instance : Fintype BitSym where
  elems := {.blank, .bit0, .bit1}
  complete x := by cases x <;> simp

/-- Encodes a `Bool` as a non-blank `BitSym`. -/
def BitSym.ofBool : Bool → BitSym
  | false => .bit0
  | true => .bit1

/-- Decodes a `WorkSym BitSym` as an `InputSym` (`blank` acts as the right endmarker `⊣`). -/
def BitSym.toInputSym : WorkSym BitSym → InputSym
  | .leftEnd => .leftEnd
  | .cell .bit0 => .sym false
  | .cell .bit1 => .sym true
  | .cell .blank => .rightEnd

/-- Predicate asserting that work tape `t` holds exact binary word `w` in cells `0..|w|-1`
followed by `.blank` everywhere past `|w|`, with head reset to `0`. -/
def TapeHoldsWord (t : WorkTape BitSym) (w : Word) : Prop :=
  t.head = 0 ∧
  ∀ i : ℕ, t.cells.getD i .blank = if h : i < w.length then BitSym.ofBool w[i] else .blank

/-- Tape content invariant (independent of head position): cells `0..|w|-1` hold `w` and all
cells at indices `≥ |w|` are `.blank`. -/
def CellsHoldWord (cells : List BitSym) (w : Word) : Prop :=
  ∀ i : ℕ, cells.getD i .blank = if h : i < w.length then BitSym.ofBool w[i] else .blank

/-- On a tape whose cells satisfy `CellsHoldWord cells w`, decoding the read symbol at position
`p` reproduces `inputSymAt w p` identically. -/
theorem toInputSym_read_of_cellsHoldWord {cells : List BitSym} {w : Word}
    (hc : CellsHoldWord cells w) (p : ℕ) :
    BitSym.toInputSym ((WorkTape.mk p cells).read .blank) = inputSymAt w p := by
  unfold WorkTape.read inputSymAt
  by_cases hp : p = 0
  · simp [hp, BitSym.toInputSym]
  · simp only [hp, ↓reduceIte]
    rw [hc (p - 1)]
    by_cases hlt : p - 1 < w.length
    · simp only [hlt, ↓reduceDIte]
      cases w[p - 1] <;> rfl
    · simp only [hlt, ↓reduceDIte]
      rfl

/-- Any tape holding `w` has `cells.length ≥ w.length` (since indices `< w.length` are non-blank). -/
theorem length_le_cells_of_cellsHoldWord {cells : List BitSym} {w : Word}
    (hc : CellsHoldWord cells w) : w.length ≤ cells.length := by
  by_contra hlt
  have hi : cells.length < w.length := by omega
  have h1 := hc cells.length
  simp only [hi, ↓reduceDIte] at h1
  have h2 : cells.getD cells.length .blank = .blank := by
    simp [List.getD_eq_getElem?_getD]
  rw [h2] at h1
  cases hb : w[cells.length] <;> simp [hb, BitSym.ofBool] at h1

/-- Combined work-tape alphabet for `composeTransducer M₁ M₂`: `none` is the shared blank,
`some (Sum.inl b)` stores `M₁`'s symbols, and `some (Sum.inr g)` stores `M₂`'s symbols. -/
abbrev CompSym (Γ₂ : Type) := Option (BitSym ⊕ Γ₂)

/-- Embeds a `BitSym` into `CompSym Γ₂` (mapping `.blank` to `none`). -/
def CompSym.ofBit {Γ₂ : Type} : BitSym → CompSym Γ₂
  | .blank => none
  | b => some (Sum.inl b)

/-- Projects `CompSym Γ₂` back to `BitSym` (mapping `none` and `inr _` to `.blank`). -/
def CompSym.toBit {Γ₂ : Type} : CompSym Γ₂ → BitSym
  | some (Sum.inl b) => b
  | _ => .blank

/-- Embeds a `Γ₂` symbol into `CompSym Γ₂` (mapping `M₂.blank` to `none`). -/
def CompSym.ofRight {Γ₂ : Type} [DecidableEq Γ₂] (blank₂ : Γ₂) (g : Γ₂) : CompSym Γ₂ :=
  if g = blank₂ then none else some (Sum.inr g)

/-- Projects `CompSym Γ₂` back to `Γ₂` (mapping `none` and `inl _` to `blank₂`). -/
def CompSym.toRight {Γ₂ : Type} (blank₂ : Γ₂) : CompSym Γ₂ → Γ₂
  | some (Sum.inr g) => g
  | _ => blank₂

/-- `toBit ∘ ofBit = id`. -/
@[simp] theorem CompSym.toBit_ofBit {Γ₂ : Type} (b : BitSym) :
    CompSym.toBit (CompSym.ofBit (Γ₂ := Γ₂) b) = b := by
  cases b <;> rfl

/-- `toRight ∘ ofRight = id`. -/
@[simp] theorem CompSym.toRight_ofRight {Γ₂ : Type} [DecidableEq Γ₂] (blank₂ g : Γ₂) :
    CompSym.toRight blank₂ (CompSym.ofRight blank₂ g) = g := by
  unfold ofRight toRight
  split_ifs with h
  · exact h.symm
  · rfl

/-- Lifts a `WorkSym (CompSym Γ₂)` to `WorkSym BitSym`. -/
def WorkSym.toBit {Γ₂ : Type} : WorkSym (CompSym Γ₂) → WorkSym BitSym
  | .leftEnd => .leftEnd
  | .cell c => .cell (CompSym.toBit c)

/-- Lifts a `WorkSym (CompSym Γ₂)` to `WorkSym Γ₂`. -/
def WorkSym.toRight {Γ₂ : Type} (blank₂ : Γ₂) : WorkSym (CompSym Γ₂) → WorkSym Γ₂
  | .leftEnd => .leftEnd
  | .cell c => .cell (CompSym.toRight blank₂ c)

/-- Maps a `WorkTape (CompSym Γ₂)` to `WorkTape BitSym`. -/
def WorkTape.mapToBit {Γ₂ : Type} (t : WorkTape (CompSym Γ₂)) : WorkTape BitSym :=
  ⟨t.head, t.cells.map CompSym.toBit⟩

/-- Maps a `WorkTape (CompSym Γ₂)` to `WorkTape Γ₂`. -/
def WorkTape.mapToRight {Γ₂ : Type} (blank₂ : Γ₂) (t : WorkTape (CompSym Γ₂)) : WorkTape Γ₂ :=
  ⟨t.head, t.cells.map (CompSym.toRight blank₂)⟩

/-- `mapToBit` preserves `WorkTape.space`. -/
@[simp] theorem WorkTape.space_mapToBit {Γ₂ : Type} (t : WorkTape (CompSym Γ₂)) :
    t.mapToBit.space = t.space := by
  simp [mapToBit, space]

/-- `mapToRight` preserves `WorkTape.space`. -/
@[simp] theorem WorkTape.space_mapToRight {Γ₂ : Type} (blank₂ : Γ₂)
    (t : WorkTape (CompSym Γ₂)) : (t.mapToRight blank₂).space = t.space := by
  simp [mapToRight, space]

/-- `mapToBit` commutes with `WorkTape.read`. -/
theorem WorkTape.read_mapToBit {Γ₂ : Type} (t : WorkTape (CompSym Γ₂)) :
    t.mapToBit.read .blank = (t.read none).toBit := by
  unfold mapToBit read
  split_ifs with h0
  · rfl
  · simp only [WorkSym.toBit, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t.cells[t.head - 1]? <;> rfl

/-- `mapToRight` commutes with `WorkTape.read`. -/
theorem WorkTape.read_mapToRight {Γ₂ : Type} (blank₂ : Γ₂) (t : WorkTape (CompSym Γ₂)) :
    (t.mapToRight blank₂).read blank₂ = (t.read none).toRight blank₂ := by
  unfold mapToRight read
  split_ifs with h0
  · rfl
  · simp only [WorkSym.toRight, List.getD_eq_getElem?_getD, List.getElem?_map]
    cases t.cells[t.head - 1]? <;> rfl

/-- `mapToBit` commutes with `WorkTape.update`. -/
theorem WorkTape.mapToBit_update {Γ₂ : Type} (t : WorkTape (CompSym Γ₂)) (b : BitSym) (d : Dir) :
    (t.update none (CompSym.ofBit b) d).mapToBit = t.mapToBit.update .blank b d := by
  unfold update mapToBit
  split_ifs with h0
  · rfl
  · simp only [WorkTape.mk.injEq, true_and]
    unfold writeCell
    rw [List.map_set, List.map_append, List.map_replicate, List.length_map, CompSym.toBit_ofBit]
    rfl

/-- `mapToRight` commutes with `WorkTape.update`. -/
theorem WorkTape.mapToRight_update {Γ₂ : Type} [DecidableEq Γ₂] (blank₂ : Γ₂)
    (t : WorkTape (CompSym Γ₂)) (g : Γ₂) (d : Dir) :
    (t.update none (CompSym.ofRight blank₂ g) d).mapToRight blank₂ =
      (t.mapToRight blank₂).update blank₂ g d := by
  unfold update mapToRight
  split_ifs with h0
  · rfl
  · simp only [WorkTape.mk.injEq, true_and]
    unfold writeCell
    rw [List.map_set, List.map_append, List.map_replicate, List.length_map,
      CompSym.toRight_ofRight]
    rfl

/-- Extracts the cell value of a `WorkSym Γ`, returning `blank` on `.leftEnd`. -/
def WorkSym.valOr {Γ : Type} (blank : Γ) : WorkSym Γ → Γ
  | .leftEnd => blank
  | .cell c => c

/-- Auxiliary: writing back the existing symbol on a `BitSym`-mapped tape preserves `CellsHoldWord`. -/
theorem cellsHoldWord_update_preserve {Γ₂ : Type} {t : WorkTape (CompSym Γ₂)} {w : Word}
    (hc : CellsHoldWord t.mapToBit.cells w) (d : Dir) :
    CellsHoldWord
      ((t.update none (CompSym.ofBit (WorkSym.valOr .blank (t.read none).toBit)) d).mapToBit.cells)
      w := by
  rw [WorkTape.mapToBit_update]
  intro i
  unfold WorkTape.update
  by_cases h0 : t.mapToBit.head = 0
  · simp only [h0, ↓reduceIte]
    exact hc i
  · simp only [h0, ↓reduceIte]
    rw [writeCell_getD]
    by_cases hi : i = t.mapToBit.head - 1
    · subst hi
      simp only [↓reduceIte]
      have hr := t.read_mapToBit
      have ht0 : t.head ≠ 0 := h0
      rw [← hr]
      simp only [WorkTape.read, h0, ↓reduceIte, WorkSym.valOr]
      exact hc (t.mapToBit.head - 1)
    · simp only [hi, ↓reduceIte]
      exact hc i

/-- Sequential transducer composition `composeTransducer M₁ M₂`:
runs deterministic transducer `M₁` (with `k₁ + 1` work tapes) on the real input `w`; if `M₁`
rejects, rejects immediately; if `M₁` accepts leaving output word `out` on work tape `0`, runs
`M₂` (with `k₂` work tapes) reading its virtual input directly from work tape `0` at exact
1-to-1 step cost. -/
def composeTransducer {Q₁ Q₂ Γ₂ : Type} [DecidableEq Q₁] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂) :
    StepMachine (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂) where
  start := Sum.inl M₁.start
  accept := Sum.inr M₂.accept
  reject := Sum.inr M₂.reject
  blank := none
  accept_ne_reject := fun h => M₂.accept_ne_reject (Sum.inr.inj h)
  delta q inSym wSyms :=
    match q with
    | Sum.inl q₁ =>
      if q₁ = M₁.accept then
        [(Sum.inr M₂.start, .stay, fun i => (WorkSym.valOr none (wSyms i), .stay))]
      else if q₁ = M₁.reject then
        [(Sum.inr M₂.reject, .stay, fun i => (WorkSym.valOr none (wSyms i), .stay))]
      else
        (M₁.delta q₁ inSym (fun i => (wSyms (Fin.castAdd k₂ i)).toBit)).map fun tr =>
          (Sum.inl tr.1, tr.2.1, fun j =>
            if h : j.1 < k₁ + 1 then
              let act := tr.2.2 ⟨j.1, h⟩
              (CompSym.ofBit act.1, act.2)
            else
              (WorkSym.valOr none (wSyms j), .stay))
    | Sum.inr q₂ =>
      (M₂.delta q₂ (BitSym.toInputSym (wSyms ⟨0, by omega⟩).toBit)
        (fun j => (wSyms (Fin.natAdd (k₁ + 1) j)).toRight M₂.blank)).map fun tr =>
        (Sum.inr tr.1, .stay, fun j =>
          if h0 : j.1 = 0 then
            (CompSym.ofBit (WorkSym.valOr .blank (wSyms ⟨0, by omega⟩).toBit),
              match (wSyms ⟨0, by omega⟩).toBit, tr.2.1 with
              | .cell .blank, .right => Dir.stay
              | _, d => d)
          else if h1 : j.1 < k₁ + 1 then
            (WorkSym.valOr none (wSyms j), .stay)
          else
            let act := tr.2.2 ⟨j.1 - (k₁ + 1), by omega⟩
            (CompSym.ofRight M₂.blank act.1, act.2))

/-- `composeTransducer` preserves determinism. -/
theorem composeTransducer_isDet {Q₁ Q₂ Γ₂ : Type} [DecidableEq Q₁] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    {M₁ : StepMachine Q₁ BitSym (k₁ + 1)} {M₂ : StepMachine Q₂ Γ₂ k₂}
    (h1 : M₁.IsDet) (h2 : M₂.IsDet) : (composeTransducer M₁ M₂).IsDet := by
  intro q inSym wSyms
  cases q with
  | inl q₁ =>
    simp only [composeTransducer]
    split_ifs
    · simp
    · simp
    · simp only [List.length_map]
      exact h1 _ _ _
  | inr q₂ =>
    simp only [composeTransducer, List.length_map]
    exact h2 _ _ _

/-- Helper: writing back the exact cell symbol with `.stay` leaves a `WorkTape` unchanged when
`head = 0`. -/
private theorem workTape_stay_self {Γ : Type} (blank : Γ) (t : WorkTape Γ)
    (h0 : t.head = 0) :
    t.update blank (WorkSym.valOr blank (t.read blank)) .stay = t := by
  cases t with
  | mk head cells =>
    simp only at h0
    subst h0
    rfl

/-- Helper: `WorkTape.update` with `writeSym = existing cell` and `dir = .stay` preserves
`WorkTape.read` and `WorkTape.space`. -/
private theorem workTape_stay_preserve {Γ : Type} (blank : Γ) (t : WorkTape Γ) :
    let t' := t.update blank (WorkSym.valOr blank (t.read blank)) .stay
    (∀ i, t'.cells.getD i blank = t.cells.getD i blank) ∧
    t'.head = t.head ∧
    t'.space ≤ t.space := by
  dsimp only
  unfold WorkTape.update
  by_cases h0 : t.head = 0
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · simp [h0]
    · simp [h0, moveWork]
    · simp [h0, moveWork, WorkTape.space]
  · refine ⟨fun i => ?_, ?_, ?_⟩
    · simp only [h0, ↓reduceIte]
      rw [writeCell_getD]
      by_cases hi : i = t.head - 1
      · subst hi
        simp only [↓reduceIte, WorkTape.read, h0, WorkSym.valOr]
      · simp [hi]
    · simp [h0, moveWork]
    · simp only [h0, ↓reduceIte, moveWork, WorkTape.space, writeCell_length]
      omega

/-- Phase-1 projection of a composed configuration onto `M₁`'s configuration. -/
private def projPhase1 {Q₁ Q₂ Γ₂ : Type} {k₁ k₂ : ℕ}
    (q₁ : Q₁) (c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)) : Cfg Q₁ BitSym (k₁ + 1) where
  state := q₁
  inHead := c.inHead
  tapes := fun i => (c.tapes (Fin.castAdd k₂ i)).mapToBit

/-- Phase-2 projection of a composed configuration onto `M₂`'s configuration. -/
private def projPhase2 {Q₁ Q₂ Γ₂ : Type} {k₁ k₂ : ℕ} (blank₂ : Γ₂)
    (q₂ : Q₂) (c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)) : Cfg Q₂ Γ₂ k₂ where
  state := q₂
  inHead := (c.tapes ⟨0, by omega⟩).head
  tapes := fun j => (c.tapes (Fin.natAdd (k₁ + 1) j)).mapToRight blank₂

/-- Exact step correspondence in Phase 2 of `composeTransducer M₁ M₂`: every transition of
`composeTransducer` corresponds bijectively to a transition of `M₂` on `out`. -/
private theorem composeTransducer_phase2_step {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w out : Word) (s₁Rest : ℕ) (q₂ : Q₂)
    (c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂))
    (hstate : c.state = Sum.inr q₂)
    (hcells : CellsHoldWord (c.tapes ⟨0, by omega⟩).mapToBit.cells out)
    (hhead : (c.tapes ⟨0, by omega⟩).head ≤ out.length + 1)
    (_ht0sp : (c.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1)
    (hrest : (∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest) :
    let M := composeTransducer M₁ M₂
    let c₂ := projPhase2 M₂.blank q₂ c
    (M.nextCfgs w c).map (fun d =>
      match d.state with
      | Sum.inl _ => M₂.init
      | Sum.inr q' => projPhase2 M₂.blank q' d) = M₂.nextCfgs out c₂ ∧
    ∀ d ∈ M.nextCfgs w c,
      ∃ q', d.state = Sum.inr q' ∧
        projPhase2 M₂.blank q' d ∈ M₂.nextCfgs out c₂ ∧
        CellsHoldWord (d.tapes ⟨0, by omega⟩).mapToBit.cells out ∧
        (d.tapes ⟨0, by omega⟩).head ≤ out.length + 1 ∧
        (d.tapes ⟨0, by omega⟩).space ≤ max (c.tapes ⟨0, by omega⟩).space (out.length + 1) ∧
        (∑ i : Fin k₁, (d.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest := by
  intro M c₂
  have hvirt : BitSym.toInputSym ((c.tapes ⟨0, by omega⟩).read none).toBit =
      inputSymAt out c₂.inHead := by
    rw [← WorkTape.read_mapToBit]
    exact toInputSym_read_of_cellsHoldWord hcells _
  have hw2 : (fun j : Fin k₂ => ((c.tapes (Fin.natAdd (k₁ + 1) j)).read none).toRight M₂.blank) =
      (fun j : Fin k₂ => (c₂.tapes j).read M₂.blank) := by
    funext j
    exact (WorkTape.read_mapToRight M₂.blank _).symm
  have hhalt : (c.state = M.accept ∨ c.state = M.reject) ↔
      (q₂ = M₂.accept ∨ q₂ = M₂.reject) := by
    simp [M, composeTransducer, hstate]
  by_cases hh : q₂ = M₂.accept ∨ q₂ = M₂.reject
  · have hh' : c.state = M.accept ∨ c.state = M.reject := hhalt.mpr hh
    have hn1 : M.nextCfgs w c = [] := M.nextCfgs_of_isHalting hh'
    have hn2 : M₂.nextCfgs out c₂ = [] := M₂.nextCfgs_of_isHalting hh
    simp [hn1, hn2]
  · have hh' : ¬ (c.state = M.accept ∨ c.state = M.reject) := mt hhalt.mp hh
    have hnextM : M.nextCfgs w c =
        ((M₂.delta q₂ (inputSymAt out c₂.inHead) (fun j => (c₂.tapes j).read M₂.blank)).map
          fun tr =>
            M.applyTr w.length c
              (Sum.inr tr.1, .stay, fun j =>
                if h0 : j.1 = 0 then
                  (CompSym.ofBit (WorkSym.valOr .blank ((c.tapes ⟨0, by omega⟩).read none).toBit),
                    match ((c.tapes ⟨0, by omega⟩).read none).toBit, tr.2.1 with
                    | .cell .blank, .right => Dir.stay
                    | _, d => d)
                else if h1 : j.1 < k₁ + 1 then
                  (WorkSym.valOr none ((c.tapes j).read none), .stay)
                else
                  let act := tr.2.2 ⟨j.1 - (k₁ + 1), by omega⟩
                  (CompSym.ofRight M₂.blank act.1, act.2))) := by
      unfold StepMachine.nextCfgs
      rw [ite_eq_right_iff.mpr (fun h => absurd h hh')]
      have hblM : M.blank = none := rfl
      have hdeltaM : M.delta c.state (inputSymAt w c.inHead) (fun i => (c.tapes i).read M.blank) =
          (M₂.delta q₂ (inputSymAt out c₂.inHead) (fun j => (c₂.tapes j).read M₂.blank)).map
            fun tr =>
              (Sum.inr tr.1, .stay, fun j =>
                if h0 : j.1 = 0 then
                  (CompSym.ofBit (WorkSym.valOr .blank ((c.tapes ⟨0, by omega⟩).read none).toBit),
                    match ((c.tapes ⟨0, by omega⟩).read none).toBit, tr.2.1 with
                    | .cell .blank, .right => Dir.stay
                    | _, d => d)
                else if h1 : j.1 < k₁ + 1 then
                  (WorkSym.valOr none ((c.tapes j).read none), .stay)
                else
                  let act := tr.2.2 ⟨j.1 - (k₁ + 1), by omega⟩
                  (CompSym.ofRight M₂.blank act.1, act.2)) := by
        rw [hstate, hblM]
        simp only [M, composeTransducer, hvirt, hw2]
      rw [hdeltaM, List.map_map]
      rfl
    have hnextM₂ : M₂.nextCfgs out c₂ =
        (M₂.delta q₂ (inputSymAt out c₂.inHead) (fun j => (c₂.tapes j).read M₂.blank)).map
          (M₂.applyTr out.length c₂) := by
      unfold StepMachine.nextCfgs
      exact ite_eq_right_iff.mpr (fun h => absurd h hh)
    have hproj_tr : ∀ tr,
        let d := M.applyTr w.length c
          (Sum.inr tr.1, .stay, fun j =>
            if h0 : j.1 = 0 then
              (CompSym.ofBit (WorkSym.valOr .blank ((c.tapes ⟨0, by omega⟩).read none).toBit),
                match ((c.tapes ⟨0, by omega⟩).read none).toBit, tr.2.1 with
                | .cell .blank, .right => Dir.stay
                | _, d => d)
            else if h1 : j.1 < k₁ + 1 then
              (WorkSym.valOr none ((c.tapes j).read none), .stay)
            else
              let act := tr.2.2 ⟨j.1 - (k₁ + 1), by omega⟩
              (CompSym.ofRight M₂.blank act.1, act.2))
        projPhase2 M₂.blank tr.1 d = M₂.applyTr out.length c₂ tr ∧
        CellsHoldWord (d.tapes ⟨0, by omega⟩).mapToBit.cells out ∧
        (d.tapes ⟨0, by omega⟩).head ≤ out.length + 1 ∧
        (d.tapes ⟨0, by omega⟩).space ≤ max (c.tapes ⟨0, by omega⟩).space (out.length + 1) ∧
        (∑ i : Fin k₁, (d.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest := by
      intro tr
      dsimp only
      have hmove : moveWork (c.tapes ⟨0, by omega⟩).head
          (match ((c.tapes ⟨0, by omega⟩).read none).toBit, tr.2.1 with
            | .cell .blank, .right => Dir.stay | _, d => d) =
          moveInput out.length (c.tapes ⟨0, by omega⟩).head tr.2.1 := by
        cases htrd : tr.2.1 with
        | left =>
          cases hsym : ((c.tapes ⟨0, by omega⟩).read none).toBit with
          | leftEnd => rfl
          | cell b => cases b <;> rfl
        | stay =>
          cases hsym : ((c.tapes ⟨0, by omega⟩).read none).toBit with
          | leftEnd => rfl
          | cell b => cases b <;> rfl
        | right =>
          by_cases htop : (c.tapes ⟨0, by omega⟩).head = out.length + 1
          · have hblank : ((c.tapes ⟨0, by omega⟩).read none).toBit = .cell .blank := by
              rw [← WorkTape.read_mapToBit]
              unfold WorkTape.read
              have hmhead : (c.tapes ⟨0, by omega⟩).mapToBit.head = out.length + 1 := htop
              rw [hmhead]
              have hne : ¬ (out.length + 1 = 0) := by omega
              rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Nat.add_sub_cancel]
              rw [hcells out.length]
              simp
            simp only [hblank, moveWork, moveInput, htop]
            omega
          · have hlt : (c.tapes ⟨0, by omega⟩).head < out.length + 1 := by omega
            have hnotblank : ((c.tapes ⟨0, by omega⟩).read none).toBit ≠ .cell .blank := by
              rw [← WorkTape.read_mapToBit]
              unfold WorkTape.read
              have hmhead : (c.tapes ⟨0, by omega⟩).mapToBit.head = (c.tapes ⟨0, by omega⟩).head := rfl
              rw [hmhead]
              by_cases hz : (c.tapes ⟨0, by omega⟩).head = 0
              · rw [ite_eq_left_iff.mpr (fun h => absurd hz h)]
                intro h; cases h
              · rw [ite_eq_right_iff.mpr (fun h => absurd h hz)]
                rw [hcells ((c.tapes ⟨0, by omega⟩).head - 1)]
                have hlt' : (c.tapes ⟨0, by omega⟩).head - 1 < out.length := by omega
                simp only [hlt', ↓reduceDIte]
                cases out[(c.tapes ⟨0, by omega⟩).head - 1] <;> simp [BitSym.ofBool]
            cases hb : ((c.tapes ⟨0, by omega⟩).read none).toBit with
            | leftEnd => simp only [moveWork, moveInput]; omega
            | cell b =>
              cases b with
              | blank => exact absurd hb hnotblank
              | bit0 => simp only [moveWork, moveInput]; omega
              | bit1 => simp only [moveWork, moveInput]; omega
      let tr' : (Q₁ ⊕ Q₂) × Dir × (Fin (k₁ + 1 + k₂) → CompSym Γ₂ × Dir) :=
        (Sum.inr tr.1, .stay, fun j =>
          if h0 : j.1 = 0 then
            (CompSym.ofBit (WorkSym.valOr .blank ((c.tapes ⟨0, by omega⟩).read none).toBit),
              match ((c.tapes ⟨0, by omega⟩).read none).toBit, tr.2.1 with
              | .cell .blank, .right => Dir.stay
              | _, d => d)
          else if h1 : j.1 < k₁ + 1 then
            (WorkSym.valOr none ((c.tapes j).read none), .stay)
          else
            let act := tr.2.2 ⟨j.1 - (k₁ + 1), by omega⟩
            (CompSym.ofRight M₂.blank act.1, act.2))
      have ht0_head : ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).head =
          moveInput out.length c₂.inHead tr.2.1 := by
        simp only [StepMachine.applyTr, tr', ↓reduceDIte, WorkTape.update]
        by_cases h0 : (c.tapes ⟨0, by omega⟩).head = 0
        · simp only [h0, ↓reduceIte]
          rw [h0] at hmove
          exact hmove.trans (congrArg (fun p => moveInput out.length p tr.2.1) h0.symm)
        · simp only [h0, ↓reduceIte]
          exact hmove
      have hblM : M.blank = none := rfl
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have htapes_eq : (projPhase2 M₂.blank tr.1 (M.applyTr w.length c tr')).tapes =
            (M₂.applyTr out.length c₂ tr).tapes := by
          funext j
          simp only [projPhase2, StepMachine.applyTr, tr', c₂]
          have hne0 : (Fin.natAdd (k₁ + 1) j).1 ≠ 0 := by simp [Fin.natAdd]
          have hge : ¬ (Fin.natAdd (k₁ + 1) j).1 < k₁ + 1 := by simp [Fin.natAdd]
          simp only [hne0, hge, ↓reduceDIte, hblM]
          have hsub : (Fin.natAdd (k₁ + 1) j).1 - (k₁ + 1) = j.1 := by simp [Fin.natAdd]
          have hfin : (⟨(Fin.natAdd (k₁ + 1) j).1 - (k₁ + 1), by omega⟩ : Fin k₂) = j :=
            Fin.ext hsub
          rw [hfin]
          exact WorkTape.mapToRight_update M₂.blank _ _ _
        change Cfg.mk tr.1 ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).head
            (projPhase2 M₂.blank tr.1 (M.applyTr w.length c tr')).tapes =
          Cfg.mk tr.1 (moveInput out.length c₂.inHead tr.2.1) (M₂.applyTr out.length c₂ tr).tapes
        rw [ht0_head, htapes_eq]
      · simp only [StepMachine.applyTr, ↓reduceDIte, hblM]
        exact cellsHoldWord_update_preserve hcells _
      · change ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).head ≤ out.length + 1
        rw [ht0_head]
        change moveInput out.length (c.tapes ⟨0, by omega⟩).head tr.2.1 ≤ out.length + 1
        cases tr.2.1 <;> (simp only [moveInput]; omega)
      · change ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).space ≤
          max (c.tapes ⟨0, by omega⟩).space (out.length + 1)
        have hhead_le : ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).head ≤ out.length + 1 := by
          rw [ht0_head]
          change moveInput out.length (c.tapes ⟨0, by omega⟩).head tr.2.1 ≤ out.length + 1
          cases tr.2.1 <;> (simp only [moveInput]; omega)
        have hcells_le : ((M.applyTr w.length c tr').tapes ⟨0, by omega⟩).cells.length ≤
            max (c.tapes ⟨0, by omega⟩).space (out.length + 1) := by
          simp only [StepMachine.applyTr, tr', ↓reduceDIte, WorkTape.update]
          by_cases h0 : (c.tapes ⟨0, by omega⟩).head = 0
          · simp only [h0, ↓reduceIte]
            have : (c.tapes ⟨0, by omega⟩).cells.length ≤ (c.tapes ⟨0, by omega⟩).space :=
              le_max_left _ _
            omega
          · simp only [h0, ↓reduceIte, writeCell_length]
            have h1 : (c.tapes ⟨0, by omega⟩).cells.length ≤ (c.tapes ⟨0, by omega⟩).space :=
              le_max_left _ _
            have h2 : (c.tapes ⟨0, by omega⟩).head ≤ (c.tapes ⟨0, by omega⟩).space :=
              le_max_right _ _
            exact le_trans (max_le h1 (by omega)) (le_max_left _ _)
        exact max_le hcells_le (le_trans hhead_le (le_max_right _ _))
      · calc ∑ i : Fin k₁, ((M.applyTr w.length c tr').tapes ⟨i.1 + 1, by omega⟩).space
            ≤ ∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space := by
              apply Finset.sum_le_sum
              intro i _
              have hne0 : i.1 + 1 ≠ 0 := by omega
              have hlt1 : i.1 + 1 < k₁ + 1 := by omega
              simp only [StepMachine.applyTr, tr', hne0, hlt1, ↓reduceDIte, hblM]
              exact (workTape_stay_preserve none (c.tapes ⟨i.1 + 1, by omega⟩)).2.2
          _ ≤ s₁Rest := hrest
    refine ⟨?_, ?_⟩
    · rw [hnextM, hnextM₂, List.map_map]
      apply List.map_congr_left
      intro tr _
      simp only [Function.comp_def, StepMachine.applyTr]
      exact (hproj_tr tr).1
    · intro d hd
      rw [hnextM, List.mem_map] at hd
      rcases hd with ⟨tr, htr, rfl⟩
      have hp := hproj_tr tr
      refine ⟨tr.1, rfl, ?_, hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2⟩
      rw [hp.1, hnextM₂]
      exact List.mem_map.mpr ⟨tr, htr, rfl⟩

/-- Phase-2 lifting of halting, acceptance, and space bounds for `composeTransducer`. -/
private theorem composeTransducer_phase2_halts {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w out : Word) (s₁Rest : ℕ) (hout : out.length ≤ s₁Rest) :
    ∀ {t : ℕ} {q₂ : Q₂} {c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)},
      c.state = Sum.inr q₂ →
      CellsHoldWord (c.tapes ⟨0, by omega⟩).mapToBit.cells out →
      (c.tapes ⟨0, by omega⟩).head ≤ out.length + 1 →
      (c.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 →
      (∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest →
      M₂.HaltsIn out t (projPhase2 M₂.blank q₂ c) →
      (composeTransducer M₁ M₂).HaltsIn w t c := by
  intro t q₂ c hst hc hh ht0 hrest hH
  generalize hc₂ : projPhase2 M₂.blank q₂ c = c₂ at hH
  induction hH generalizing q₂ c with
  | @halt t' c₂' hh₂ =>
    subst hc₂
    apply StepMachine.HaltsIn.halt
    rcases hh₂ with hacc | hrej
    · exact Or.inl (by simp [composeTransducer, projPhase2, hst] at hacc ⊢; exact hacc)
    · exact Or.inr (by simp [composeTransducer, projPhase2, hst] at hrej ⊢; exact hrej)
  | @step t' c₂' hnext ih =>
    subst hc₂
    apply StepMachine.HaltsIn.step
    intro d hd
    have hstep := composeTransducer_phase2_step M₁ M₂ w out s₁Rest q₂ c hst hc hh ht0 hrest
    obtain ⟨q', hst', hd₂, hc', hh', ht0', hrest'⟩ := hstep.2 d hd
    have ht0'' : (d.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 := by omega
    exact ih _ hd₂ hst' hc' hh' ht0'' hrest' rfl

/-- Phase-2 forward reachability simulation: every path in `composeTransducer` projects to an
exact path of `M₂` on `out` and respects the space bound. -/
private theorem composeTransducer_phase2_reach_proj {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w out : Word) (s₁Rest : ℕ) (hout : out.length ≤ s₁Rest) :
    ∀ {n : ℕ} {q₂ : Q₂} {c d : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)},
      c.state = Sum.inr q₂ →
      CellsHoldWord (c.tapes ⟨0, by omega⟩).mapToBit.cells out →
      (c.tapes ⟨0, by omega⟩).head ≤ out.length + 1 →
      (c.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 →
      (∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest →
      (composeTransducer M₁ M₂).Reach w n c d →
      ∃ q', d.state = Sum.inr q' ∧
        M₂.Reach out n (projPhase2 M₂.blank q₂ c) (projPhase2 M₂.blank q' d) ∧
        d.spaceUsed ≤ 2 * s₁Rest + 1 + (projPhase2 M₂.blank q' d).spaceUsed := by
  intro n q₂ c d hst hc hh ht0 hrest hr
  induction hr generalizing q₂ with
  | refl c =>
    refine ⟨q₂, hst, .refl _, ?_⟩
    have hsplit : c.spaceUsed =
        (c.tapes ⟨0, by omega⟩).space +
        (∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space) +
        (projPhase2 M₂.blank q₂ c).spaceUsed := by
      unfold Cfg.spaceUsed projPhase2
      rw [Fin.sum_univ_add]
      congr 1
      · rw [Fin.sum_univ_succ]
        rfl
      · apply Finset.sum_congr rfl
        intro j _
        exact (WorkTape.space_mapToRight M₂.blank _).symm
    omega
  | @step m a b e hstep hr' ih =>
    have hstStep := composeTransducer_phase2_step M₁ M₂ w out s₁Rest q₂ a hst hc hh ht0 hrest
    obtain ⟨q₁', hst₁', hb₂, hc', hh', ht0', hrest'⟩ := hstStep.2 b hstep
    have ht0'' : (b.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 := by omega
    obtain ⟨q', hst', hr₂, hsp⟩ := ih hst₁' hc' hh' ht0'' hrest'
    exact ⟨q', hst', .step hb₂ hr₂, hsp⟩

/-- Phase-2 backward reachability lifting: every path of `M₂` on `out` lifts to an exact path
in `composeTransducer`. -/
private theorem composeTransducer_phase2_reach_lift {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w out : Word) (s₁Rest : ℕ) (hout : out.length ≤ s₁Rest) :
    ∀ {n : ℕ} {q₂ : Q₂} {c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)} {d₂ : Cfg Q₂ Γ₂ k₂},
      c.state = Sum.inr q₂ →
      CellsHoldWord (c.tapes ⟨0, by omega⟩).mapToBit.cells out →
      (c.tapes ⟨0, by omega⟩).head ≤ out.length + 1 →
      (c.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 →
      (∑ i : Fin k₁, (c.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁Rest →
      M₂.Reach out n (projPhase2 M₂.blank q₂ c) d₂ →
      ∃ d, (composeTransducer M₁ M₂).Reach w n c d ∧ d.state = Sum.inr d₂.state := by
  intro n q₂ c d₂ hst hc hh ht0 hrest hr₂
  generalize hc₂ : projPhase2 M₂.blank q₂ c = c₂ at hr₂
  induction hr₂ generalizing q₂ c with
  | refl c₂' =>
    subst hc₂
    exact ⟨c, .refl c, hst⟩
  | @step m a₂ b₂ e₂ hstep hr' ih =>
    subst hc₂
    have hstStep := composeTransducer_phase2_step M₁ M₂ w out s₁Rest q₂ c hst hc hh ht0 hrest
    rw [← hstStep.1, List.mem_map] at hstep
    rcases hstep with ⟨b, hb_mem, hb_eq⟩
    obtain ⟨q₁', hst₁', _, hc', hh', ht0', hrest'⟩ := hstStep.2 b hb_mem
    simp only [hst₁'] at hb_eq
    have ht0'' : (b.tapes ⟨0, by omega⟩).space ≤ s₁Rest + 1 := by omega
    obtain ⟨d, hrd, hd_st⟩ := ih hst₁' hc' hh' ht0'' hrest' hb_eq
    exact ⟨d, .step hb_mem hrd, hd_st⟩

/-- Phase-1 step correspondence: while in `Sum.inl q₁` with non-halting `q₁`, every step of
`composeTransducer` matches `M₁`'s step on tapes `0..k₁` and leaves tapes `k₁+1..k₁+k₂` empty. -/
private theorem composeTransducer_phase1_step {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (hbl₁ : M₁.blank = .blank) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w : Word) (q₁ : Q₁) (hnh : ¬ M₁.isHalting q₁)
    (c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂))
    (hstate : c.state = Sum.inl q₁)
    (hempty : ∀ j : Fin k₂, c.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty) :
    let M := composeTransducer M₁ M₂
    let c₁ := projPhase1 q₁ c
    (M.nextCfgs w c).map (fun d =>
      match d.state with
      | Sum.inl q' => projPhase1 q' d
      | Sum.inr _ => M₁.init) = M₁.nextCfgs w c₁ ∧
    ∀ d ∈ M.nextCfgs w c,
      ∃ q', d.state = Sum.inl q' ∧
        projPhase1 q' d ∈ M₁.nextCfgs w c₁ ∧
        (∀ j : Fin k₂, d.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty) ∧
        d.spaceUsed = (projPhase1 q' d).spaceUsed := by
  intro M c₁
  have hnotacc : q₁ ≠ M₁.accept := fun h => hnh (Or.inl h)
  have hnotrej : q₁ ≠ M₁.reject := fun h => hnh (Or.inr h)
  have hnhM : ¬ (c.state = M.accept ∨ c.state = M.reject) := by
    simp [M, composeTransducer, hstate]
  have hw1 : (fun i : Fin (k₁ + 1) => ((c.tapes (Fin.castAdd k₂ i)).read none).toBit) =
      (fun i : Fin (k₁ + 1) => (c₁.tapes i).read .blank) := by
    funext i
    exact (WorkTape.read_mapToBit _).symm
  have hblM : M.blank = none := rfl
  have hnextM : M.nextCfgs w c =
      (M₁.delta q₁ (inputSymAt w c₁.inHead) (fun i => (c₁.tapes i).read .blank)).map
        fun tr => M.applyTr w.length c
          (Sum.inl tr.1, tr.2.1, fun j =>
            if h : j.1 < k₁ + 1 then
              let act := tr.2.2 ⟨j.1, h⟩
              (CompSym.ofBit act.1, act.2)
            else
              (WorkSym.valOr none ((c.tapes j).read none), .stay)) := by
    unfold StepMachine.nextCfgs
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnhM)]
    have hdeltaM : M.delta c.state (inputSymAt w c.inHead) (fun i => (c.tapes i).read M.blank) =
        (M₁.delta q₁ (inputSymAt w c₁.inHead) (fun i => (c₁.tapes i).read .blank)).map
          fun tr =>
            (Sum.inl tr.1, tr.2.1, fun j =>
              if h : j.1 < k₁ + 1 then
                let act := tr.2.2 ⟨j.1, h⟩
                (CompSym.ofBit act.1, act.2)
              else
                (WorkSym.valOr none ((c.tapes j).read none), .stay)) := by
      rw [hstate, hblM]
      simp only [M, composeTransducer, hnotacc, hnotrej, ↓reduceIte, hw1, c₁, projPhase1]
    rw [hdeltaM, List.map_map]
    rfl
  have hnextM₁ : M₁.nextCfgs w c₁ =
      (M₁.delta q₁ (inputSymAt w c₁.inHead) (fun i => (c₁.tapes i).read .blank)).map
        (M₁.applyTr w.length c₁) := by
    unfold StepMachine.nextCfgs
    have hnh' : ¬ (c₁.state = M₁.accept ∨ c₁.state = M₁.reject) := hnh
    rw [ite_eq_right_iff.mpr (fun h => absurd h hnh'), hbl₁]
    rfl
  have htr_ok : ∀ tr,
      let d := M.applyTr w.length c
        (Sum.inl tr.1, tr.2.1, fun j =>
          if h : j.1 < k₁ + 1 then
            let act := tr.2.2 ⟨j.1, h⟩
            (CompSym.ofBit act.1, act.2)
          else
            (WorkSym.valOr none ((c.tapes j).read none), .stay))
      projPhase1 tr.1 d = M₁.applyTr w.length c₁ tr ∧
      (∀ j : Fin k₂, d.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty) ∧
      d.spaceUsed = (projPhase1 tr.1 d).spaceUsed := by
    intro tr
    dsimp only
    let tr' : (Q₁ ⊕ Q₂) × Dir × (Fin (k₁ + 1 + k₂) → CompSym Γ₂ × Dir) :=
      (Sum.inl tr.1, tr.2.1, fun j =>
        if h : j.1 < k₁ + 1 then
          let act := tr.2.2 ⟨j.1, h⟩
          (CompSym.ofBit act.1, act.2)
        else
          (WorkSym.valOr none ((c.tapes j).read none), .stay))
    have hemp' : ∀ j : Fin k₂,
        (M.applyTr w.length c tr').tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty := by
      intro j
      have hge : ¬ (Fin.natAdd (k₁ + 1) j).1 < k₁ + 1 := by simp [Fin.natAdd]
      simp only [StepMachine.applyTr, tr', hge, ↓reduceDIte, hblM]
      rw [hempty j]
      exact workTape_stay_self none WorkTape.empty rfl
    have hproj : projPhase1 tr.1 (M.applyTr w.length c tr') = M₁.applyTr w.length c₁ tr := by
      simp only [projPhase1, StepMachine.applyTr, tr', c₁, hblM, hbl₁]
      congr 1
      funext i
      have hlt : (Fin.castAdd k₂ i).1 < k₁ + 1 := by simp [Fin.castAdd]
      simp only [hlt, ↓reduceDIte]
      exact WorkTape.mapToBit_update _ _ _
    have hsp : (M.applyTr w.length c tr').spaceUsed =
        (projPhase1 tr.1 (M.applyTr w.length c tr')).spaceUsed := by
      unfold Cfg.spaceUsed projPhase1
      rw [Fin.sum_univ_add]
      have hzero : (∑ j : Fin k₂, ((M.applyTr w.length c tr').tapes (Fin.natAdd (k₁ + 1) j)).space) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        rw [hemp' j]; rfl
      rw [hzero, Nat.add_zero]
      apply Finset.sum_congr rfl
      intro i _
      exact (WorkTape.space_mapToBit _).symm
    exact ⟨hproj, hemp', hsp⟩
  refine ⟨?_, ?_⟩
  · rw [hnextM, hnextM₁, List.map_map]
    apply List.map_congr_left
    intro tr _
    simp only [Function.comp_def, StepMachine.applyTr]
    exact (htr_ok tr).1
  · intro d hd
    rw [hnextM, List.mem_map] at hd
    rcases hd with ⟨tr, htr, rfl⟩
    have hp := htr_ok tr
    refine ⟨tr.1, rfl, ?_, hp.2.1, hp.2.2⟩
    rw [hp.1, hnextM₁]
    exact List.mem_map.mpr ⟨tr, htr, rfl⟩

/-- Specification of a deterministic transducer `M₁` on input `w`: `M₁.blank = .blank`, `M₁` is
deterministic, halts within `t₁` steps and `s₁` space, and either reaches `M₁.reject` (`none`)
or reaches `M₁.accept` leaving `out` on tape `0` (`some out`). -/
def TransducerOutput {Q₁ : Type} [DecidableEq Q₁] {k₁ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (w : Word) (t₁ s₁ : ℕ) (res : Option Word) : Prop :=
  M₁.blank = .blank ∧
  M₁.IsDet ∧
  M₁.HaltsIn w t₁ M₁.init ∧
  M₁.SpaceBound w s₁ M₁.init ∧
  match res with
  | none =>
    ∃ m ≤ t₁, ∃ c₁, M₁.Reach w m M₁.init c₁ ∧ c₁.state = M₁.reject
  | some out =>
    ∃ m ≤ t₁, ∃ c₁, M₁.Reach w m M₁.init c₁ ∧ c₁.state = M₁.accept ∧
      TapeHoldsWord (c₁.tapes ⟨0, by omega⟩) out

/-- Auxiliary: Phase-1 deterministic halting lifting when `M₁` reaches a halting state in `m` steps. -/
private theorem composeTransducer_phase1_run {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (hbl₁ : M₁.blank = .blank) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (hD₁ : M₁.IsDet) (w : Word) :
    ∀ {m : ℕ} {q₁ : Q₁} {c : Cfg (Q₁ ⊕ Q₂) (CompSym Γ₂) (k₁ + 1 + k₂)}
      {d₁ : Cfg Q₁ BitSym (k₁ + 1)},
      c.state = Sum.inl q₁ →
      (∀ j : Fin k₂, c.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty) →
      M₁.Reach w m (projPhase1 q₁ c) d₁ →
      M₁.isHalting d₁.state →
      ∃ d, (composeTransducer M₁ M₂).Reach w m c d ∧ d.state = Sum.inl d₁.state ∧
        projPhase1 d₁.state d = d₁ ∧
        (∀ j : Fin k₂, d.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty) ∧
        (∀ t₂, (composeTransducer M₁ M₂).HaltsIn w t₂ d →
          (composeTransducer M₁ M₂).HaltsIn w (m + t₂) c) ∧
        (∀ n e, (composeTransducer M₁ M₂).Reach w n c e →
          (n ≤ m ∧ ∃ q', e.state = Sum.inl q' ∧
            M₁.Reach w n (projPhase1 q₁ c) (projPhase1 q' e) ∧
            e.spaceUsed = (projPhase1 q' e).spaceUsed) ∨
          (m ≤ n ∧ (composeTransducer M₁ M₂).Reach w (n - m) d e)) := by
  intro m q₁ c d₁ hst hemp hr₁ hh₁
  generalize hc₁ : projPhase1 q₁ c = c₁ at hr₁
  induction hr₁ generalizing q₁ c with
  | refl c₁' =>
    subst hc₁
    refine ⟨c, .refl c, hst, rfl, hemp, fun t₂ hH => by simpa using hH, fun n e hre => ?_⟩
    exact Or.inr ⟨Nat.zero_le n, by simpa using hre⟩
  | @step m' a₁ b₁ e₁ hstep hr₁' ih =>
    subst hc₁
    have hnh : ¬ M₁.isHalting q₁ := by
      intro hh
      rw [M₁.nextCfgs_of_isHalting hh] at hstep; cases hstep
    have hstStep := composeTransducer_phase1_step M₁ hbl₁ M₂ w q₁ hnh c hst hemp
    have hmem := hstep
    rw [← hstStep.1, List.mem_map] at hmem
    rcases hmem with ⟨b, hb_mem, hb_eq⟩
    obtain ⟨qb, hstb, hb₁, hempb, _⟩ := hstStep.2 b hb_mem
    simp only [hstb] at hb_eq
    have hlen1 : ((composeTransducer M₁ M₂).nextCfgs w c).length ≤ 1 := by
      have hlen := congrArg List.length hstStep.1
      rw [List.length_map] at hlen
      have h1 : (M₁.nextCfgs w (projPhase1 q₁ c)).length ≤ 1 := by
        unfold StepMachine.nextCfgs
        split_ifs
        · simp
        · simp only [List.length_map]; exact hD₁ _ _ _
      omega
    have huniq : ∀ b' ∈ (composeTransducer M₁ M₂).nextCfgs w c, b' = b := by
      intro b' hb'
      cases hlist : (composeTransducer M₁ M₂).nextCfgs w c with
      | nil => rw [hlist] at hb_mem; cases hb_mem
      | cons x xs =>
        cases xs with
        | nil =>
          rw [hlist] at hb_mem hb'
          simp only [List.mem_singleton] at hb_mem hb'
          exact hb'.trans hb_mem.symm
        | cons _ _ => simp [hlist] at hlen1
    obtain ⟨d, hrd, hstd, hpd, hempd, hliftH, hsplitR⟩ := ih hstb hempb hh₁ hb_eq
    refine ⟨d, .step hb_mem hrd, hstd, hpd, hempd, fun t₂ hH => ?_, fun n e hre => ?_⟩
    · rw [show m' + 1 + t₂ = (m' + t₂) + 1 by omega]
      apply StepMachine.HaltsIn.step
      intro b' hb'
      rw [huniq b' hb']
      exact hliftH t₂ hH
    · cases hre with
      | refl =>
        left
        refine ⟨Nat.zero_le _, q₁, hst, .refl _, ?_⟩
        unfold Cfg.spaceUsed projPhase1
        rw [Fin.sum_univ_add]
        have hz : (∑ j : Fin k₂, (c.tapes (Fin.natAdd (k₁ + 1) j)).space) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rw [hemp j]; rfl
        rw [hz, Nat.add_zero]
        apply Finset.sum_congr rfl; intro i _; exact (WorkTape.space_mapToBit _).symm
      | @step n' _ b' _ hsb' hrb' =>
        have hb'eq := huniq b' hsb'
        subst hb'eq
        rcases hsplitR n' e hrb' with ⟨hle, q', hste, hr', hspe⟩ | ⟨hge, hrem⟩
        · left
          refine ⟨Nat.succ_le_succ hle, q', hste, ?_, hspe⟩
          rw [← hb_eq] at hr'
          exact .step hb₁ hr'
        · right
          refine ⟨Nat.succ_le_succ hge, ?_⟩
          simpa [Nat.succ_sub_succ] using hrem

/-- **Master Composition Theorem (`composeTransducer_spec`):**
Given a deterministic transducer `M₁` satisfying `TransducerOutput M₁ w t₁ s₁ res` and any
deterministic or nondeterministic machine `M₂`:
- If `res = none`, `composeTransducer M₁ M₂` halts on `w` in `t₁ + 1` steps within space `s₁`
  and rejects;
- If `res = some out`, then:
  1. Halting of `M₂` on `out` in `t₂` steps implies halting of `composeTransducer M₁ M₂` on `w`
     in `t₁ + 1 + t₂` steps;
  2. `composeTransducer M₁ M₂` accepts `w` iff `M₂` accepts `out`;
  3. Space bound `s₂` of `M₂` on `out` implies space bound `2 * s₁ + 1 + s₂` of
     `composeTransducer M₁ M₂` on `w`. -/
theorem composeTransducer_spec {Q₁ Q₂ Γ₂ : Type}
    [DecidableEq Q₁] [DecidableEq Q₂] [DecidableEq Γ₂] {k₁ k₂ : ℕ}
    (M₁ : StepMachine Q₁ BitSym (k₁ + 1)) (M₂ : StepMachine Q₂ Γ₂ k₂)
    (w : Word) (t₁ s₁ : ℕ) (res : Option Word)
    (hT : TransducerOutput M₁ w t₁ s₁ res) :
    let M := composeTransducer M₁ M₂
    match res with
    | none =>
      M.HaltsIn w (t₁ + 1) M.init ∧
      M.SpaceBound w s₁ M.init ∧
      ¬ M.Accepts w M.init
    | some out =>
      (∀ t₂, M₂.HaltsIn out t₂ M₂.init → M.HaltsIn w (t₁ + 1 + t₂) M.init) ∧
      (M.Accepts w M.init ↔ M₂.Accepts out M₂.init) ∧
      (∀ s₂, M₂.SpaceBound out s₂ M₂.init → M.SpaceBound w (2 * s₁ + 1 + s₂) M.init) := by
  intro M
  obtain ⟨hbl₁, hD₁, hH₁, hS₁, hRes⟩ := hT
  have hinit_st : M.init.state = Sum.inl M₁.start := rfl
  have hinit_emp : ∀ j : Fin k₂, M.init.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty := fun _ => rfl
  have hinit_proj : projPhase1 M₁.start M.init = M₁.init := by
    simp only [projPhase1, StepMachine.init, M, composeTransducer]
    congr 1
  cases res with
  | none =>
    rcases hRes with ⟨m, hm, c₁, hr₁, hrej₁⟩
    rw [← hinit_proj] at hr₁
    obtain ⟨d, hrd, hstd, hpd, hempd, hliftH, hsplitR⟩ :=
      composeTransducer_phase1_run M₁ hbl₁ M₂ hD₁ w hinit_st hinit_emp hr₁ (Or.inr hrej₁)
    -- At `d`, `d.state = Sum.inl M₁.reject`, so `M.nextCfgs w d = [d_rej]` in 1 step!
    have hnotacc : M₁.reject ≠ M₁.accept := M₁.accept_ne_reject.symm
    let trRej : (Q₁ ⊕ Q₂) × Dir × (Fin (k₁ + 1 + k₂) → CompSym Γ₂ × Dir) :=
      (Sum.inr M₂.reject, .stay, fun i => (WorkSym.valOr none ((d.tapes i).read none), .stay))
    let dRej := M.applyTr w.length d trRej
    have hnext_d : M.nextCfgs w d = [dRej] := by
      unfold StepMachine.nextCfgs
      have hnh : ¬ (d.state = M.accept ∨ d.state = M.reject) := by
        simp [M, composeTransducer, hstd]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnh)]
      have hblM : M.blank = none := rfl
      have hdel : M.delta d.state (inputSymAt w d.inHead) (fun i => (d.tapes i).read M.blank) =
          [trRej] := by
        rw [hstd, hrej₁, hblM]
        simp only [M, composeTransducer, hnotacc, ↓reduceIte, trRej]
      rw [hdel]
      rfl
    have hdRej_st : dRej.state = M.reject := rfl
    have hd_halts : M.HaltsIn w 1 d := by
      apply StepMachine.HaltsIn.step
      intro e he
      rw [hnext_d, List.mem_singleton] at he
      subst he
      exact .halt (Or.inr hdRej_st)
    have hd_space : d.spaceUsed ≤ s₁ := by
      have hsp1 : d.spaceUsed = c₁.spaceUsed := by
        rw [← hpd]
        unfold Cfg.spaceUsed projPhase1
        rw [Fin.sum_univ_add]
        have hz : (∑ j : Fin k₂, (d.tapes (Fin.natAdd (k₁ + 1) j)).space) = 0 := by
          apply Finset.sum_eq_zero; intro j _; rw [hempd j]; rfl
        rw [hz, Nat.add_zero]
        apply Finset.sum_congr rfl; intro i _; exact (WorkTape.space_mapToBit _).symm
      rw [hsp1]
      rw [hinit_proj] at hr₁
      exact hS₁ m c₁ hr₁
    have hdRej_space : dRej.spaceUsed ≤ s₁ := by
      have hle : dRej.spaceUsed ≤ d.spaceUsed := by
        unfold Cfg.spaceUsed
        apply Finset.sum_le_sum
        intro i _
        simp only [dRej, StepMachine.applyTr, trRej, M, composeTransducer]
        exact (workTape_stay_preserve none (d.tapes i)).2.2
      exact le_trans hle hd_space
    refine ⟨M.haltsIn_mono w (by omega) (hliftH 1 hd_halts), ?_, ?_⟩
    · intro n e hre
      rcases hsplitR n e hre with ⟨_, q', _, hr', hspe⟩ | ⟨_, hrem⟩
      · rw [hspe]; rw [hinit_proj] at hr'; exact hS₁ n _ hr'
      · generalize hrlen : n - m = rem at hrem
        cases hrem with
        | refl => exact hd_space
        | step hs hr'' =>
          rw [hnext_d, List.mem_singleton] at hs
          subst hs
          have ⟨_, heq⟩ := M.reach_of_isHalting (Or.inr hdRej_st) hr''
          subst heq
          exact hdRej_space
    · rintro ⟨n, e, hre, hacc⟩
      rcases hsplitR n e hre with ⟨_, q', hste, _, _⟩ | ⟨_, hrem⟩
      · rw [hste] at hacc; simp [M, composeTransducer] at hacc
      · generalize hrlen : n - m = rem at hrem
        cases hrem with
        | refl => rw [hstd] at hacc; simp [M, composeTransducer] at hacc
        | step hs hr'' =>
          rw [hnext_d, List.mem_singleton] at hs
          subst hs
          have ⟨_, heq⟩ := M.reach_of_isHalting (Or.inr hdRej_st) hr''
          subst heq
          exact M.accept_ne_reject (hacc.symm.trans hdRej_st)
  | some out =>
    rcases hRes with ⟨m, hm, c₁, hr₁, hacc₁, hhold⟩
    rw [← hinit_proj] at hr₁
    obtain ⟨d, hrd, hstd, hpd, hempd, hliftH, hsplitR⟩ :=
      composeTransducer_phase1_run M₁ hbl₁ M₂ hD₁ w hinit_st hinit_emp hr₁ (Or.inl hacc₁)
    -- At `d`, `d.state = Sum.inl M₁.accept`, so `M.nextCfgs w d = [dStart]` in 1 step!
    let trStart : (Q₁ ⊕ Q₂) × Dir × (Fin (k₁ + 1 + k₂) → CompSym Γ₂ × Dir) :=
      (Sum.inr M₂.start, .stay, fun i => (WorkSym.valOr none ((d.tapes i).read none), .stay))
    let dStart := M.applyTr w.length d trStart
    have hnext_d : M.nextCfgs w d = [dStart] := by
      unfold StepMachine.nextCfgs
      have hnh : ¬ (d.state = M.accept ∨ d.state = M.reject) := by
        simp [M, composeTransducer, hstd]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hnh)]
      have hblM : M.blank = none := rfl
      have hdel : M.delta d.state (inputSymAt w d.inHead) (fun i => (d.tapes i).read M.blank) =
          [trStart] := by
        rw [hstd, hacc₁, hblM]
        simp only [M, composeTransducer, ↓reduceIte, trStart]
      rw [hdel]
      rfl
    have hdStart_st : dStart.state = Sum.inr M₂.start := rfl
    have hc₁_sp : c₁.spaceUsed ≤ s₁ := by
      rw [hinit_proj] at hr₁
      exact hS₁ m c₁ hr₁
    -- Verify all Phase-2 invariants on `dStart`:
    have hdStart_t0_eq : dStart.tapes ⟨0, by omega⟩ = d.tapes ⟨0, by omega⟩ := by
      have hh0 : (d.tapes ⟨0, by omega⟩).head = 0 := by
        have := hhold.1
        rw [← hpd] at this
        exact this
      simp only [dStart, StepMachine.applyTr, trStart, M, composeTransducer]
      exact workTape_stay_self none (d.tapes ⟨0, by omega⟩) hh0
    have hdStart_cells : CellsHoldWord (dStart.tapes ⟨0, by omega⟩).mapToBit.cells out := by
      rw [hdStart_t0_eq]
      have := hhold.2
      rw [← hpd] at this
      exact this
    have hdStart_head : (dStart.tapes ⟨0, by omega⟩).head = 0 := by
      rw [hdStart_t0_eq]
      have := hhold.1
      rw [← hpd] at this
      exact this
    have hd_tapes_sum : (∑ i : Fin (k₁ + 1), (d.tapes (Fin.castAdd k₂ i)).space) ≤ s₁ := by
      have h1 : (∑ i : Fin (k₁ + 1), (d.tapes (Fin.castAdd k₂ i)).space) = c₁.spaceUsed := by
        rw [← hpd]
        unfold Cfg.spaceUsed projPhase1
        apply Finset.sum_congr rfl; intro i _; exact (WorkTape.space_mapToBit _).symm
      omega
    have hdStart_t0_le : (dStart.tapes ⟨0, by omega⟩).space ≤ s₁ := by
      rw [hdStart_t0_eq]
      have hmem : (d.tapes (Fin.castAdd k₂ (⟨0, by omega⟩ : Fin (k₁ + 1)))).space ≤
          ∑ i : Fin (k₁ + 1), (d.tapes (Fin.castAdd k₂ i)).space :=
        Finset.single_le_sum (f := fun i : Fin (k₁ + 1) => (d.tapes (Fin.castAdd k₂ i)).space)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨0, by omega⟩ : Fin (k₁ + 1)))
      change (d.tapes (Fin.castAdd k₂ (⟨0, by omega⟩ : Fin (k₁ + 1)))).space ≤ s₁
      omega
    have hout_le_s₁ : out.length ≤ s₁ := by
      have h1 := length_le_cells_of_cellsHoldWord hdStart_cells
      simp only [WorkTape.mapToBit, List.length_map] at h1
      have h2 : (dStart.tapes ⟨0, by omega⟩).cells.length ≤ (dStart.tapes ⟨0, by omega⟩).space :=
        le_max_left _ _
      omega
    have hdStart_t0_sp : (dStart.tapes ⟨0, by omega⟩).space ≤ s₁ + 1 := by omega
    have hdStart_rest_sp : (∑ i : Fin k₁, (dStart.tapes ⟨i.1 + 1, by omega⟩).space) ≤ s₁ := by
      calc ∑ i : Fin k₁, (dStart.tapes ⟨i.1 + 1, by omega⟩).space
          ≤ ∑ i : Fin k₁, (d.tapes ⟨i.1 + 1, by omega⟩).space := by
            apply Finset.sum_le_sum
            intro i _
            simp only [dStart, StepMachine.applyTr, trStart, M, composeTransducer]
            exact (workTape_stay_preserve none (d.tapes ⟨i.1 + 1, by omega⟩)).2.2
        _ ≤ (d.tapes ⟨0, by omega⟩).space + ∑ i : Fin k₁, (d.tapes ⟨i.1 + 1, by omega⟩).space :=
            Nat.le_add_left _ _
        _ = ∑ i : Fin (k₁ + 1), (d.tapes (Fin.castAdd k₂ i)).space := by
            rw [Fin.sum_univ_succ]; rfl
        _ ≤ s₁ := hd_tapes_sum
    have hdStart_proj : projPhase2 M₂.blank M₂.start dStart = M₂.init := by
      simp only [projPhase2, StepMachine.init, hdStart_head]
      congr 1
      funext j
      have hempj : dStart.tapes (Fin.natAdd (k₁ + 1) j) = WorkTape.empty := by
        simp only [dStart, StepMachine.applyTr, trStart]
        rw [hempd j]
        exact workTape_stay_self none WorkTape.empty rfl
      rw [hempj]; rfl
    refine ⟨?_, ?_, ?_⟩
    · intro t₂ hH₂
      rw [← hdStart_proj] at hH₂
      have hH_start : M.HaltsIn w t₂ dStart :=
        composeTransducer_phase2_halts M₁ M₂ w out s₁ hout_le_s₁ hdStart_st hdStart_cells
          (by omega) hdStart_t0_sp hdStart_rest_sp hH₂
      have hH_d : M.HaltsIn w (t₂ + 1) d := by
        apply StepMachine.HaltsIn.step
        intro e he
        rw [hnext_d, List.mem_singleton] at he
        subst he
        exact hH_start
      exact M.haltsIn_mono w (by omega) (hliftH (t₂ + 1) hH_d)
    · constructor
      · rintro ⟨n, e, hre, hacc⟩
        rcases hsplitR n e hre with ⟨_, q', hste, _, _⟩ | ⟨_, hrem⟩
        · rw [hste] at hacc; simp [M, composeTransducer] at hacc
        · generalize hrlen : n - m = rem at hrem
          cases hrem with
          | refl => rw [hstd] at hacc; simp [M, composeTransducer] at hacc
          | @step n' _ b' _ hs hr'' =>
            rw [hnext_d, List.mem_singleton] at hs
            subst hs
            obtain ⟨q', hst', hr₂, _⟩ :=
              composeTransducer_phase2_reach_proj M₁ M₂ w out s₁ hout_le_s₁ hdStart_st hdStart_cells
                (by omega) hdStart_t0_sp hdStart_rest_sp hr''
            rw [hdStart_proj] at hr₂
            have hq' : q' = M₂.accept := by
              rw [hst'] at hacc; exact Sum.inr.inj hacc
            exact ⟨n', projPhase2 M₂.blank q' e, hr₂, hq'⟩
      · rintro ⟨n, e₂, hr₂, hacc₂⟩
        rw [← hdStart_proj] at hr₂
        obtain ⟨e, hre, hste⟩ :=
          composeTransducer_phase2_reach_lift M₁ M₂ w out s₁ hout_le_s₁ hdStart_st hdStart_cells
            (by omega) hdStart_t0_sp hdStart_rest_sp hr₂
        have hstep_d : M.Reach w (n + 1) d e :=
          .step (by rw [hnext_d]; exact List.mem_singleton_self _) hre
        refine ⟨m + (n + 1), e, M.reach_trans w hrd hstep_d, ?_⟩
        rw [hste, hacc₂]; rfl
    · intro s₂ hS₂ n e hre
      rcases hsplitR n e hre with ⟨_, q', _, hr', hspe⟩ | ⟨_, hrem⟩
      · rw [hspe]; rw [hinit_proj] at hr'
        have := hS₁ n _ hr'; omega
      · generalize hrlen : n - m = rem at hrem
        cases hrem with
        | refl =>
          have hd_sp : d.spaceUsed ≤ s₁ := by
            unfold Cfg.spaceUsed
            rw [Fin.sum_univ_add]
            have hz : (∑ j : Fin k₂, (d.tapes (Fin.natAdd (k₁ + 1) j)).space) = 0 := by
              apply Finset.sum_eq_zero; intro j _; rw [hempd j]; rfl
            rw [hz, Nat.add_zero]
            exact hd_tapes_sum
          omega
        | @step n' _ b' _ hs hr'' =>
          rw [hnext_d, List.mem_singleton] at hs
          subst hs
          obtain ⟨q', _, hr₂, hsp⟩ :=
            composeTransducer_phase2_reach_proj M₁ M₂ w out s₁ hout_le_s₁ hdStart_st hdStart_cells
              (by omega) hdStart_t0_sp hdStart_rest_sp hr''
          rw [hdStart_proj] at hr₂
          have hsp₂ := hS₂ n' _ hr₂
          omega

/-! ## Section 5: Deterministic Run Combinators & Binary ↔ Unary Transducers -/

/-- Exact deterministic execution trace specification: `M` reaches `d` from `c` in `t` steps,
and every intermediate configuration along the unique path uses at most `s` work-tape cells. -/
structure DetRunSpec {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (c d : Cfg Q Γ k) (t s : ℕ) : Prop where
  -- Exact `t`-step reachability from `c` to `d`.
  reach : M.Reach w t c d
  -- Space bound over all configurations reachable within `t` steps from `c`.
  space : ∀ n ≤ t, ∀ e, M.Reach w n c e → e.spaceUsed ≤ s

/-- For a deterministic machine, if `M.Reach w t c d` and `M.Reach w n c e` with `n ≤ t`, then
`M.Reach w (t - n) e d` (uniqueness of deterministic prefixes). -/
theorem det_reach_split {Q Γ : Type} [DecidableEq Q] {k : ℕ} {M : StepMachine Q Γ k}
    (hD : M.IsDet) (w : Word) :
    ∀ {t n : ℕ} {c d e : Cfg Q Γ k},
      M.Reach w t c d → M.Reach w n c e →
      (n ≤ t → M.Reach w (t - n) e d) ∧ (t ≤ n → M.Reach w (n - t) d e)
  | 0, n, c, _, e, .refl _, hr2 => by
    refine ⟨fun hn => ?_, fun _ => by simpa using hr2⟩
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    cases hr2; exact .refl _
  | t + 1, 0, c, d, _, hr1, .refl _ =>
    ⟨fun _ => by simpa using hr1, fun h => by omega⟩
  | t + 1, n + 1, c, d, e, .step hs1 hr1, .step hs2 hr2 => by
    have h1 := (M.mem_nextCfgs_iff_detStep hD w c _).mp hs1
    have h2 := (M.mem_nextCfgs_iff_detStep hD w c _).mp hs2
    have heq : some _ = some _ := h1.symm.trans h2
    cases heq
    have ih := det_reach_split hD w hr1 hr2
    exact ⟨fun h => by simpa [Nat.succ_sub_succ] using ih.1 (Nat.le_of_succ_le_succ h),
           fun h => by simpa [Nat.succ_sub_succ] using ih.2 (Nat.le_of_succ_le_succ h)⟩

/-- Zero-step reflexive deterministic run. -/
theorem DetRunSpec.refl {Q Γ : Type} [DecidableEq Q] {k : ℕ}
    (M : StepMachine Q Γ k) (w : Word) (c : Cfg Q Γ k) :
    DetRunSpec M w c c 0 c.spaceUsed where
  reach := .refl c
  space n hn e hr := by
    obtain rfl : n = 0 := Nat.le_zero.mp hn
    cases hr; exact le_refl _

/-- Single deterministic step prepended to a `DetRunSpec`. -/
theorem DetRunSpec.step {Q Γ : Type} [DecidableEq Q] {k : ℕ} {M : StepMachine Q Γ k}
    {w : Word} {c c' d : Cfg Q Γ k} {t s : ℕ}
    (hnext : M.nextCfgs w c = [c']) (hrest : DetRunSpec M w c' d t s) :
    DetRunSpec M w c d (t + 1) (max c.spaceUsed s) where
  reach := .step (by rw [hnext]; exact List.mem_singleton_self _) hrest.reach
  space n hn e hr := by
    cases hr with
    | refl => exact le_max_left _ _
    | step hs hr' =>
      rw [hnext, List.mem_singleton] at hs
      subst hs
      exact le_trans (hrest.space _ (Nat.le_of_succ_le_succ hn) e hr') (le_max_right _ _)

/-- Transitive sequential composition of two deterministic runs. -/
theorem DetRunSpec.trans {Q Γ : Type} [DecidableEq Q] {k : ℕ} {M : StepMachine Q Γ k}
    (hD : M.IsDet) {w : Word} {c₁ c₂ c₃ : Cfg Q Γ k} {t₁ t₂ s₁ s₂ : ℕ}
    (h1 : DetRunSpec M w c₁ c₂ t₁ s₁) (h2 : DetRunSpec M w c₂ c₃ t₂ s₂) :
    DetRunSpec M w c₁ c₃ (t₁ + t₂) (max s₁ s₂) where
  reach := M.reach_trans w h1.reach h2.reach
  space n hn e hr := by
    by_cases hle : n ≤ t₁
    · exact le_trans (h1.space n hle e hr) (le_max_left _ _)
    · have hge : t₁ ≤ n := by omega
      have hrem := (det_reach_split hD w h1.reach hr).2 hge
      exact le_trans (h2.space (n - t₁) (by omega) e hrem) (le_max_right _ _)

/-- Space weakening for `DetRunSpec`. -/
theorem DetRunSpec.weakenSpace {Q Γ : Type} [DecidableEq Q] {k : ℕ} {M : StepMachine Q Γ k}
    {w : Word} {c d : Cfg Q Γ k} {t s₁ s₂ : ℕ} (h : DetRunSpec M w c d t s₁) (hle : s₁ ≤ s₂) :
    DetRunSpec M w c d t s₂ where
  reach := h.reach
  space n hn e hr := le_trans (h.space n hn e hr) hle

/-- Every deterministic reach to a halting configuration yields `HaltsIn` and full `SpaceBound`. -/
theorem DetRunSpec.toHaltsAndSpace {Q Γ : Type} [DecidableEq Q] {k : ℕ} {M : StepMachine Q Γ k}
    (hD : M.IsDet) {w : Word} {c d : Cfg Q Γ k} {t s : ℕ}
    (h : DetRunSpec M w c d t s) (hh : M.isHalting d.state) :
    M.HaltsIn w t c ∧ M.SpaceBound w s c := by
  have hH : ∀ {m : ℕ} {a b : Cfg Q Γ k}, M.Reach w m a b → M.isHalting b.state →
      M.HaltsIn w m a := by
    intro m a b hr hhb
    induction hr with
    | refl => exact .halt hhb
    | @step m' a' b' e' hs _ ih =>
      apply StepMachine.HaltsIn.step
      intro x hx
      have h1 := (M.mem_nextCfgs_iff_detStep hD w a' x).mp hx
      have h2 := (M.mem_nextCfgs_iff_detStep hD w a' b').mp hs
      have heq : some x = some b' := h1.symm.trans h2
      cases heq
      exact ih hhb
  have hH' := hH h.reach hh
  refine ⟨hH', fun n e hr => h.space n (M.reach_le_of_haltsIn hH' hr) e hr⟩

/-- Converts a `DetRunSpec` reaching `accept` or `reject` directly into `TransducerOutput`. -/
theorem DetRunSpec.toTransducerOutput {Q : Type} [DecidableEq Q] {k : ℕ}
    {M : StepMachine Q BitSym (k + 1)} (hbl : M.blank = .blank) (hD : M.IsDet)
    {w : Word} {d : Cfg Q BitSym (k + 1)} {m t₁ s s₁ : ℕ}
    (h : DetRunSpec M w M.init d m s) (hm : m ≤ t₁) (hs : s ≤ s₁)
    (res : Option Word)
    (hout : match res with
      | none => d.state = M.reject
      | some out => d.state = M.accept ∧ TapeHoldsWord (d.tapes ⟨0, by omega⟩) out) :
    TransducerOutput M w t₁ s₁ res := by
  have hh : M.isHalting d.state := by
    cases res with
    | none => exact Or.inr hout
    | some _ => exact Or.inl hout.1
  obtain ⟨hH, hS⟩ := h.toHaltsAndSpace hD hh
  refine ⟨hbl, hD, M.haltsIn_mono w hm hH, StepMachine.spaceBound_mono hs hS, ?_⟩
  cases res with
  | none => exact ⟨m, hm, d, h.reach, hout⟩
  | some out => exact ⟨m, hm, d, h.reach, hout.1, hout.2⟩

/-! ### Binary Carry-Bit Potential (`popcount` & `trailingOnes`) -/

/-- Number of `1`-bits in the binary representation of `n`. -/
def popcount (n : ℕ) : ℕ :=
  if h : n = 0 then 0 else n % 2 + popcount (n / 2)
termination_by n
decreasing_by omega

/-- Number of trailing `1`-bits in the binary representation of `n`. -/
def trailingOnes (n : ℕ) : ℕ :=
  if h : n % 2 = 1 then 1 + trailingOnes (n / 2) else 0
termination_by n
decreasing_by omega

/-- Fundamental amortized binary-counter identity:
`popcount (n + 1) + trailingOnes n = popcount n + 1`. -/
theorem popcount_succ_add_trailingOnes (n : ℕ) :
    popcount (n + 1) + trailingOnes n = popcount n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have htr : trailingOnes n = 0 := by
        unfold trailingOnes; simp [h0]
      have hne : n + 1 ≠ 0 := by omega
      have hps : popcount (n + 1) = 1 + popcount (n / 2) := by
        conv_lhs => unfold popcount
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hm1 : (n + 1) % 2 = 1 := by omega
        have hd1 : (n + 1) / 2 = n / 2 := by omega
        rw [hm1, hd1]
      have hpn : popcount n = popcount (n / 2) := by
        by_cases hz : n = 0
        · subst hz; simp [popcount]
        · conv_lhs => unfold popcount
          rw [dite_eq_right_iff.mpr (fun h => absurd h hz), h0, Nat.zero_add]
      omega
    · have hne0 : n ≠ 0 := by omega
      have hne1 : n + 1 ≠ 0 := by omega
      have htr : trailingOnes n = 1 + trailingOnes (n / 2) := by
        conv_lhs => unfold trailingOnes
        simp [h1]
      have hps : popcount (n + 1) = popcount (n / 2 + 1) := by
        conv_lhs => unfold popcount
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne1)]
        have hm1 : (n + 1) % 2 = 0 := by omega
        have hd1 : (n + 1) / 2 = n / 2 + 1 := by omega
        rw [hm1, hd1, Nat.zero_add]
      have hpn : popcount n = 1 + popcount (n / 2) := by
        conv_lhs => unfold popcount
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne0), h1]
      have hih := ih (n / 2) (by omega)
      omega

/-- Exact decomposition of `natToBits n` and `natToBits (n + 1)` around `trailingOnes n`. -/
theorem natToBits_succ_decomp (n : ℕ) :
    ∃ q : ℕ,
      natToBits n =
        List.replicate (trailingOnes n) true ++ (if q = 0 then [] else false :: natToBits q) ∧
      natToBits (n + 1) =
        List.replicate (trailingOnes n) false ++ true :: natToBits q := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · have htr : trailingOnes n = 0 := by unfold trailingOnes; simp [h0]
      refine ⟨n / 2, ?_, ?_⟩
      · rw [htr, List.replicate_zero, List.nil_append]
        by_cases hq : n / 2 = 0
        · have hn0 : n = 0 := by omega
          simp [hn0, natToBits]
        · have hn0 : n ≠ 0 := by omega
          simp only [hq, ↓reduceIte]
          conv_lhs => unfold natToBits
          rw [dite_eq_right_iff.mpr (fun h => absurd h hn0)]
          simp [h0]
      · rw [htr, List.replicate_zero, List.nil_append]
        have hne : n + 1 ≠ 0 := by omega
        conv_lhs => unfold natToBits
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hm : (n + 1) % 2 = 1 := by omega
        have hd : (n + 1) / 2 = n / 2 := by omega
        simp [hm, hd]
    · have htr : trailingOnes n = 1 + trailingOnes (n / 2) := by
        conv_lhs => unfold trailingOnes; simp [h1]
      obtain ⟨q, hq1, hq2⟩ := ih (n / 2) (by omega)
      refine ⟨q, ?_, ?_⟩
      · rw [htr, Nat.add_comm 1 (trailingOnes (n / 2)), List.replicate_succ, List.cons_append]
        have hn0 : n ≠ 0 := by omega
        conv_lhs => unfold natToBits
        rw [dite_eq_right_iff.mpr (fun h => absurd h hn0)]
        simp [h1, hq1]
      · rw [htr, Nat.add_comm 1 (trailingOnes (n / 2)), List.replicate_succ, List.cons_append]
        have hne : n + 1 ≠ 0 := by omega
        conv_lhs => unfold natToBits
        rw [dite_eq_right_iff.mpr (fun h => absurd h hne)]
        have hm : (n + 1) % 2 = 0 := by omega
        have hd : (n + 1) / 2 = n / 2 + 1 := by omega
        simp [hm, hd, hq2]

/-- Helper: flipping bit `b` at index `i` of a `CellsHoldWord` tape updates the word at index `i`. -/
theorem cellsHoldWord_writeCell_eq {cells : List BitSym} {w : Word} (hc : CellsHoldWord cells w)
    {i : ℕ} {b : Bool} (hi : i < w.length) :
    CellsHoldWord (writeCell .blank cells i (BitSym.ofBool b)) (w.set i b) := by
  intro j
  rw [writeCell_getD]
  by_cases hj : j = i
  · subst hj
    have hj' : j < (w.set j b).length := by simp [hi]
    simp only [↓reduceIte, hj', ↓reduceDIte, List.getElem_set_self]
  · simp only [hj, ↓reduceIte]
    rw [hc j]
    by_cases hjl : j < w.length
    · have hjl' : j < (w.set i b).length := by simp [hjl]
      simp only [hjl, hjl', ↓reduceDIte]
      rw [List.getElem_set_ne (Ne.symm hj)]
    · have hjl' : ¬ (j < (w.set i b).length) := by simp [hjl]
      simp only [hjl, hjl', ↓reduceDIte]

/-- Helper: writing bit `b` at index `w.length` appends `[b]` to a `CellsHoldWord` tape. -/
theorem cellsHoldWord_writeCell_append {cells : List BitSym} {w : Word}
    (hc : CellsHoldWord cells w) (b : Bool) :
    CellsHoldWord (writeCell .blank cells w.length (BitSym.ofBool b)) (w ++ [b]) := by
  intro j
  rw [writeCell_getD]
  by_cases hj : j = w.length
  · subst hj
    have hlt : w.length < (w ++ [b]).length := by simp
    simp only [↓reduceIte, hlt, ↓reduceDIte]
    rw [List.getElem_append_right (le_refl _)]
    simp
  · simp only [hj, ↓reduceIte]
    rw [hc j]
    by_cases hjl : j < w.length
    · have hjl' : j < (w ++ [b]).length := by simp; omega
      simp only [hjl, hjl', ↓reduceDIte]
      rw [List.getElem_append_left hjl]
    · have hjl' : ¬ (j < (w ++ [b]).length) := by simp; omega
      simp only [hjl, hjl', ↓reduceDIte]

/-- Helper: erasing index `w.length` of a tape holding `w ++ [b]` leaves `w`. -/
theorem cellsHoldWord_erase_last {cells : List BitSym} {w : Word} {b : Bool}
    (hc : CellsHoldWord cells (w ++ [b])) :
    CellsHoldWord (writeCell .blank cells w.length .blank) w := by
  intro j
  rw [writeCell_getD]
  by_cases hj : j = w.length
  · subst hj
    simp
  · simp only [hj, ↓reduceIte]
    rw [hc j]
    by_cases hjl : j < w.length
    · have hjl' : j < (w ++ [b]).length := by simp; omega
      simp only [hjl, hjl', ↓reduceDIte]
      rw [List.getElem_append_left hjl]
    · have hjl' : ¬ (j < (w ++ [b]).length) := by simp; omega
      simp only [hjl, hjl', ↓reduceDIte]

/-- Helper: `CellsHoldWord` on `w` determines the cell at index `i`. -/
theorem cellsHoldWord_getD_lt {cells : List BitSym} {w : Word} (hc : CellsHoldWord cells w)
    {i : ℕ} (hi : i < w.length) : cells.getD i .blank = BitSym.ofBool w[i] := by
  have := hc i
  simpa [hi] using this

/-- Helper: `CellsHoldWord` on `w` gives `.blank` at index `i ≥ w.length`. -/
theorem cellsHoldWord_getD_ge {cells : List BitSym} {w : Word} (hc : CellsHoldWord cells w)
    {i : ℕ} (hi : w.length ≤ i) : cells.getD i .blank = .blank := by
  have := hc i
  have hnot : ¬ (i < w.length) := by omega
  simpa [hnot] using this

/-- Helper: `writeCell` at index `i < cells.length` does not increase `cells.length`. -/
theorem writeCell_length_le {Γ : Type} (blank : Γ) (l : List Γ) (i s : ℕ) (a : Γ)
    (hl : l.length ≤ s) (hi : i + 1 ≤ s) : (writeCell blank l i a).length ≤ s := by
  rw [writeCell_length]; omega

/-- Helper: reading index `i` from a `WorkTape` whose cells hold `w` and `head = i + 1`. -/
theorem workTape_read_at_succ {cells : List BitSym} {w : Word} (hc : CellsHoldWord cells w)
    (i : ℕ) :
    (WorkTape.mk (i + 1) cells).read .blank =
      if h : i < w.length then .cell (BitSym.ofBool w[i]) else .cell .blank := by
  unfold WorkTape.read
  simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
  rw [hc i]
  split_ifs <;> rfl

/-! ### Concrete Unary-to-Binary Transducer `natToBinTM` (`O(m)` Time, `O(log m)` Space) -/

/-- Control states of `natToBinTM`. -/
inductive NatToBinState : Type
  | initMove | initWrite | scanIn | incCarry | rewindInc
  | seekEnd | clearMsb | rewindFinal | accept | reject
  deriving DecidableEq, Repr

instance : Fintype NatToBinState where
  elems := {.initMove, .initWrite, .scanIn, .incCarry, .rewindInc,
            .seekEnd, .clearMsb, .rewindFinal, .accept, .reject}
  complete x := by cases x <;> simp

/-- Concrete deterministic 1-work-tape Turing machine converting any tally input `1^m` into
`natToBin m` on work tape `0` (and rejecting every non-tally word) in amortized linear time
`≤ 8 * |u| + 12` and logarithmic space `≤ Nat.log 2 (|u| + 1) + 2`. -/
def natToBinTM : StepMachine NatToBinState BitSym 1 where
  start := .initMove
  accept := .accept
  reject := .reject
  blank := .blank
  accept_ne_reject := by decide
  delta q inSym wSyms :=
    let w0 := wSyms 0
    match q with
    | .initMove => [(.initWrite, .right, fun _ => (.blank, .right))]
    | .initWrite => [(.scanIn, .stay, fun _ => (.bit1, .left))]
    | .scanIn =>
      match inSym with
      | .sym true => [(.incCarry, .right, fun _ => (.blank, .right))]
      | .rightEnd => [(.seekEnd, .stay, fun _ => (.blank, .right))]
      | _ => [(.reject, .stay, fun _ => (.blank, .stay))]
    | .incCarry =>
      match w0 with
      | .cell .bit1 => [(.incCarry, .stay, fun _ => (.bit0, .right))]
      | .cell .bit0 => [(.rewindInc, .stay, fun _ => (.bit1, .left))]
      | .cell .blank => [(.rewindInc, .stay, fun _ => (.bit1, .left))]
      | .leftEnd => [(.reject, .stay, fun _ => (.blank, .stay))]
    | .rewindInc =>
      match w0 with
      | .leftEnd => [(.scanIn, .stay, fun _ => (.blank, .stay))]
      | .cell g => [(.rewindInc, .stay, fun _ => (g, .left))]
    | .seekEnd =>
      match w0 with
      | .cell .blank => [(.clearMsb, .stay, fun _ => (.blank, .left))]
      | .cell g => [(.seekEnd, .stay, fun _ => (g, .right))]
      | .leftEnd => [(.reject, .stay, fun _ => (.blank, .stay))]
    | .clearMsb =>
      match w0 with
      | .cell _ => [(.rewindFinal, .stay, fun _ => (.blank, .left))]
      | .leftEnd => [(.reject, .stay, fun _ => (.blank, .stay))]
    | .rewindFinal =>
      match w0 with
      | .leftEnd => [(.accept, .stay, fun _ => (.blank, .stay))]
      | .cell g => [(.rewindFinal, .stay, fun _ => (g, .left))]
    | .accept => []
    | .reject => []

/-- `natToBinTM` is deterministic. -/
theorem natToBinTM_isDet : natToBinTM.IsDet := by
  intro q inSym wSyms
  cases q with
  | scanIn =>
    cases inSym with
    | sym b => cases b <;> simp [natToBinTM]
    | _ => simp [natToBinTM]
  | incCarry =>
    cases hw : wSyms 0 with
    | leftEnd => simp [natToBinTM, hw]
    | cell g => cases g <;> simp [natToBinTM, hw]
  | rewindInc => cases hw : wSyms 0 <;> simp [natToBinTM, hw]
  | seekEnd =>
    cases hw : wSyms 0 with
    | leftEnd => simp [natToBinTM, hw]
    | cell g => cases g <;> simp [natToBinTM, hw]
  | clearMsb => cases hw : wSyms 0 <;> simp [natToBinTM, hw]
  | rewindFinal => cases hw : wSyms 0 <;> simp [natToBinTM, hw]
  | _ => simp [natToBinTM]

/-- Single-tape config helper for `natToBinTM`. -/
private def ntbCfg (q : NatToBinState) (inH : ℕ) (t0 : WorkTape BitSym) :
    Cfg NatToBinState BitSym 1 :=
  ⟨q, inH, fun _ => t0⟩

/-- Space of `ntbCfg` equals `max t0.cells.length t0.head`. -/
private theorem ntbCfg_space_le {q : NatToBinState} {inH p s : ℕ} {cells : List BitSym}
    (hl : cells.length ≤ s) (hp : p ≤ s) :
    (ntbCfg q inH ⟨p, cells⟩).spaceUsed ≤ s := by
  simp only [ntbCfg, Cfg.spaceUsed, Fin.sum_univ_one, WorkTape.space]
  omega

/-- Helper: writing back `cells.getD p .blank` at index `p` preserves `CellsHoldWord`. -/
theorem cellsHoldWord_write_self {cells : List BitSym} {w : Word} (hc : CellsHoldWord cells w)
    (p : ℕ) : CellsHoldWord (writeCell .blank cells p (cells.getD p .blank)) w := by
  intro j
  rw [writeCell_getD]
  by_cases hj : j = p
  · subst hj; simpa using hc j
  · simp only [hj, ↓reduceIte]; exact hc j

/-- Stay-update shorthand for a `WorkTape BitSym`. -/
def stayTape (t : WorkTape BitSym) : WorkTape BitSym :=
  t.update .blank (WorkSym.valOr .blank (t.read .blank)) .stay

/-- Stay-update preserves `CellsHoldWord`, `head`, and `space ≤ s`. -/
theorem stayTape_spec {t : WorkTape BitSym} {u : Word} {s : ℕ}
    (hc : CellsHoldWord t.cells u) (hs : t.space ≤ s) :
    CellsHoldWord (stayTape t).cells u ∧ (stayTape t).head = t.head ∧ (stayTape t).space ≤ s := by
  have hp := workTape_stay_preserve .blank t
  exact ⟨fun i => (hp.1 i).trans (hc i), hp.2.1, le_trans hp.2.2 hs⟩

/-- Single-step reduction helper for `natToBinTM`. -/
private theorem ntbCfg_next_eq (u : Word) (q₁ q₂ : NatToBinState) (h₁ : ℕ) (t0 : WorkTape BitSym)
    (hnh : ¬ natToBinTM.isHalting q₁) (inDir : Dir) (a0 : BitSym × Dir)
    (hdel : natToBinTM.delta q₁ (inputSymAt u h₁) (fun _ => t0.read .blank) =
      [(q₂, inDir, fun _ => a0)]) :
    natToBinTM.nextCfgs u (ntbCfg q₁ h₁ t0) =
      [ntbCfg q₂ (moveInput u.length h₁ inDir) (t0.update .blank a0.1 a0.2)] := by
  unfold StepMachine.nextCfgs
  have hnh' : ¬ ((ntbCfg q₁ h₁ t0).state = natToBinTM.accept ∨
      (ntbCfg q₁ h₁ t0).state = natToBinTM.reject) := hnh
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnh')]
  change (natToBinTM.delta q₁ (inputSymAt u h₁) (fun _ => t0.read .blank)).map _ = _
  rw [hdel]
  rfl

/-- Rewind loop lemma for `natToBinTM` (`rewindInc` and `rewindFinal`): walks from `head = p`
to `head = 0` in `p + 1` steps, preserving `CellsHoldWord` and `cells.length`. -/
private theorem natToBinTM_rewind (u w : Word) (inH : ℕ) (final : Bool) :
    ∀ (p : ℕ) (cells : List BitSym) (s : ℕ),
      CellsHoldWord cells w → cells.length ≤ s → p ≤ s →
      ∃ cells', CellsHoldWord cells' w ∧ cells'.length ≤ s ∧
        DetRunSpec natToBinTM u
          (ntbCfg (if final then .rewindFinal else .rewindInc) inH ⟨p, cells⟩)
          (ntbCfg (if final then .accept else .scanIn) inH ⟨0, cells'⟩)
          (p + 1) s := by
  intro p
  induction p with
  | zero =>
    intro cells s hc hlen hp
    refine ⟨cells, hc, hlen, ?_⟩
    have hstep : natToBinTM.nextCfgs u
        (ntbCfg (if final then .rewindFinal else .rewindInc) inH ⟨0, cells⟩) =
        [ntbCfg (if final then .accept else .scanIn) inH ⟨0, cells⟩] := by
      cases final <;>
        exact ntbCfg_next_eq u _ _ inH ⟨0, cells⟩ (by simp [StepMachine.isHalting, natToBinTM])
          .stay (.blank, .stay) (by simp [natToBinTM, WorkTape.read])
    exact ((DetRunSpec.refl natToBinTM u _).step hstep).weakenSpace
      (max_le (ntbCfg_space_le hlen hp) (ntbCfg_space_le hlen (Nat.zero_le s)))
  | succ p ih =>
    intro cells s hc hlen hp
    set g := cells.getD p .blank with hg
    set cells1 := writeCell .blank cells p g with hcells1
    have hc1 : CellsHoldWord cells1 w := cellsHoldWord_write_self hc p
    have hlen1 : cells1.length ≤ s := writeCell_length_le .blank cells p s g hlen hp
    obtain ⟨cells', hc', hlen', hrun⟩ := ih cells1 s hc1 hlen1 (by omega)
    refine ⟨cells', hc', hlen', ?_⟩
    have hstep : natToBinTM.nextCfgs u
        (ntbCfg (if final then .rewindFinal else .rewindInc) inH ⟨p + 1, cells⟩) =
        [ntbCfg (if final then .rewindFinal else .rewindInc) inH ⟨p, cells1⟩] := by
      cases final <;>
        exact ntbCfg_next_eq u _ _ inH ⟨p + 1, cells⟩ (by simp [StepMachine.isHalting, natToBinTM])
          .stay (g, .left) (by simp [natToBinTM, WorkTape.read, hg])
    exact (hrun.step hstep).weakenSpace (max_le (ntbCfg_space_le hlen hp) (le_refl s))

/-- Binary increment loop of `natToBinTM`: starting in `incCarry` at `head = 1` with cells
holding `natToBits v`, reaches `scanIn` at `head = 0` with cells holding `natToBits (v + 1)`
in exact `2 * trailingOnes v + 2` steps and space `s`. -/
private theorem natToBinTM_inc (u : Word) (inH v s : ℕ) (cells : List BitSym)
    (hc : CellsHoldWord cells (natToBits v)) (hlen : cells.length ≤ s)
    (hsz : Nat.size (v + 1) ≤ s) :
    ∃ cells', CellsHoldWord cells' (natToBits (v + 1)) ∧ cells'.length ≤ s ∧
      DetRunSpec natToBinTM u
        (ntbCfg .incCarry inH ⟨1, cells⟩)
        (ntbCfg .scanIn inH ⟨0, cells'⟩)
        (2 * trailingOnes v + 2) s := by
  obtain ⟨q, hv, hv1⟩ := natToBits_succ_decomp v
  set r := trailingOnes v with hr
  set tail : Word := if q = 0 then [] else false :: natToBits q with htail
  have hrlen : r + 1 ≤ s := by
    have hlen1 := natToBits_length (v + 1)
    rw [hv1] at hlen1
    simp only [List.length_append, List.length_replicate, List.length_cons] at hlen1
    omega
  have hloop : ∀ (a b : ℕ) (cs : List BitSym),
      b + a = r →
      CellsHoldWord cs (List.replicate b false ++ List.replicate a true ++ tail) →
      cs.length ≤ s →
      ∃ cells', CellsHoldWord cells' (natToBits (v + 1)) ∧ cells'.length ≤ s ∧
        DetRunSpec natToBinTM u
          (ntbCfg .incCarry inH ⟨b + 1, cs⟩)
          (ntbCfg .scanIn inH ⟨0, cells'⟩)
          (a + r + 2) s := by
    intro a
    induction a with
    | zero =>
      intro b cs hba hcs hclen
      have hbr : b = r := by omega
      subst hbr
      simp only [List.replicate_zero, List.append_nil] at hcs
      have hcs_r : cs.getD r .blank = if q = 0 then .blank else .bit0 := by
        by_cases hq : q = 0
        · simp only [hq, ↓reduceIte] at htail ⊢
          rw [htail, List.append_nil] at hcs
          exact cellsHoldWord_getD_ge hcs (by simp)
        · simp only [hq, ↓reduceIte] at htail ⊢
          rw [htail] at hcs
          have hlt : r < (List.replicate r false ++ false :: natToBits q).length := by simp
          rw [cellsHoldWord_getD_lt hcs hlt, List.getElem_append_right (by simp)]
          simp [BitSym.ofBool]
      set cs1 := writeCell .blank cs r .bit1 with hcs1
      have hc1 : CellsHoldWord cs1 (natToBits (v + 1)) := by
        rw [hv1]
        by_cases hq : q = 0
        · simp only [hq, ↓reduceIte] at htail
          rw [htail, List.append_nil] at hcs
          have hqnil : natToBits q = [] := by simp [hq, natToBits]
          rw [hqnil]
          simpa [List.length_replicate, BitSym.ofBool, hcs1] using
            cellsHoldWord_writeCell_append hcs true
        · simp only [hq, ↓reduceIte] at htail
          rw [htail] at hcs
          have hlt : r < (List.replicate r false ++ false :: natToBits q).length := by simp
          have h := cellsHoldWord_writeCell_eq hcs hlt (b := true)
          have hset : (List.replicate r false ++ false :: natToBits q).set r true =
              List.replicate r false ++ true :: natToBits q := by
            simp
          rwa [hset] at h
      have hlen1 : cs1.length ≤ s := writeCell_length_le .blank cs r s .bit1 hclen hrlen
      obtain ⟨cells', hc', hlen', hrew⟩ := natToBinTM_rewind u (natToBits (v + 1)) inH false r cs1 s
        hc1 hlen1 (by omega)
      refine ⟨cells', hc', hlen', ?_⟩
      have hstep : natToBinTM.nextCfgs u (ntbCfg .incCarry inH ⟨r + 1, cs⟩) =
          [ntbCfg .rewindInc inH ⟨r, cs1⟩] := by
        apply ntbCfg_next_eq u .incCarry .rewindInc inH ⟨r + 1, cs⟩
          (by simp [StepMachine.isHalting, natToBinTM]) .stay (.bit1, .left)
        simp only [natToBinTM, WorkTape.read, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcs_r]
        split_ifs <;> rfl
      simpa [Nat.zero_add, Nat.add_assoc] using
        (hrew.step hstep).weakenSpace (max_le (ntbCfg_space_le hclen hrlen) (le_refl s))
    | succ a ih =>
      intro b cs hba hcs hclen
      have hlt : b < (List.replicate b false ++ List.replicate (a + 1) true ++ tail).length := by
        simp
      have hcs_b : cs.getD b .blank = .bit1 := by
        rw [cellsHoldWord_getD_lt hcs hlt, List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp [BitSym.ofBool]
      set cs1 := writeCell .blank cs b .bit0 with hcs1
      have hc1 : CellsHoldWord cs1
          (List.replicate (b + 1) false ++ List.replicate a true ++ tail) := by
        have h := cellsHoldWord_writeCell_eq hcs hlt (b := false)
        have hset : (List.replicate b false ++ List.replicate (a + 1) true ++ tail).set b false =
            List.replicate (b + 1) false ++ List.replicate a true ++ tail := by
          have hb1 : b < (List.replicate b false ++ List.replicate (a + 1) true).length := by simp
          have hnb : ¬ (b < (List.replicate b false).length) := by simp
          rw [List.set_append, ite_eq_left_iff.mpr (fun h' => absurd hb1 h'),
            List.set_append, ite_eq_right_iff.mpr (fun h' => absurd h' hnb)]
          simp only [List.length_replicate, Nat.sub_self, List.replicate_succ, List.set_cons_zero]
          have hrep : List.replicate b false ++ [false] = false :: List.replicate b false := by
            rw [← List.replicate_succ', List.replicate_succ]
          calc List.replicate b false ++ (false :: List.replicate a true) ++ tail
              = (List.replicate b false ++ [false]) ++ List.replicate a true ++ tail := by
                  simp [List.append_assoc]
            _ = (false :: List.replicate b false) ++ List.replicate a true ++ tail := by rw [hrep]
        rwa [hset] at h
      have hlen1 : cs1.length ≤ s := writeCell_length_le .blank cs b s .bit0 hclen (by omega)
      obtain ⟨cells', hc', hlen', hrest⟩ := ih (b + 1) cs1 (by omega) hc1 hlen1
      refine ⟨cells', hc', hlen', ?_⟩
      have hstep : natToBinTM.nextCfgs u (ntbCfg .incCarry inH ⟨b + 1, cs⟩) =
          [ntbCfg .incCarry inH ⟨b + 2, cs1⟩] :=
        ntbCfg_next_eq u .incCarry .incCarry inH ⟨b + 1, cs⟩
          (by simp [StepMachine.isHalting, natToBinTM]) .stay (.bit0, .right)
          (by simp only [natToBinTM, WorkTape.read, Nat.succ_ne_zero, ↓reduceIte,
            Nat.add_sub_cancel, hcs_b])
      have hrun := (hrest.step hstep).weakenSpace (max_le (ntbCfg_space_le hclen (by omega)) (le_refl s))
      rwa [show a + r + 2 + 1 = (a + 1) + r + 2 by omega] at hrun
  rw [hv] at hc
  have h0 : CellsHoldWord cells (List.replicate 0 false ++ List.replicate r true ++ tail) := by
    simpa using hc
  obtain ⟨cells', hc', hlen', hrun⟩ := hloop r 0 cells (by omega) h0 hlen
  exact ⟨cells', hc', hlen', by rwa [show r + r + 2 = 2 * r + 2 by omega] at hrun⟩

/-- Seeking the rightmost non-blank bit (`seekEnd`), clearing the MSB (`clearMsb`), and rewinding
(`rewindFinal`) in `natToBinTM`: converts tape holding `natToBits (m + 1) = natToBin m ++ [true]`
into `natToBin m` with `head = 0` in `2 * Nat.size (m + 1) + 2` steps and space `Nat.size (m + 1) + 1`. -/
private theorem natToBinTM_finish (u : Word) (inH m : ℕ) (cells : List BitSym)
    (hc : CellsHoldWord cells (natToBits (m + 1))) (hlen : cells.length ≤ Nat.size (m + 1)) :
    ∃ cells', CellsHoldWord cells' (natToBin m) ∧ cells'.length ≤ Nat.size (m + 1) + 1 ∧
      DetRunSpec natToBinTM u
        (ntbCfg .seekEnd inH ⟨1, cells⟩)
        (ntbCfg .accept inH ⟨0, cells'⟩)
        (2 * Nat.size (m + 1) + 2) (Nat.size (m + 1) + 1) := by
  set L := Nat.size (m + 1) with hL
  have hLpos : 1 ≤ L := Nat.size_pos.mpr (Nat.succ_pos m)
  have hwlen : (natToBits (m + 1)).length = L := natToBits_length (m + 1)
  have hbinLen : (natToBin m).length = L - 1 := by
    have h := congrArg List.length (natToBits_succ_eq_natToBin_append_true m)
    simp only [hwlen, List.length_append, List.length_singleton] at h
    omega
  have hseek : ∀ (a b : ℕ) (cs : List BitSym),
      b + a = L → CellsHoldWord cs (natToBits (m + 1)) → cs.length ≤ L →
      ∃ cs1, CellsHoldWord cs1 (natToBits (m + 1)) ∧ cs1.length ≤ L ∧
        DetRunSpec natToBinTM u
          (ntbCfg .seekEnd inH ⟨b + 1, cs⟩)
          (ntbCfg .seekEnd inH ⟨L + 1, cs1⟩) a (L + 1) := by
    intro a
    induction a with
    | zero =>
      intro b cs hba hcs hclen
      have hEq : b = L := by omega
      subst hEq
      exact ⟨cs, hcs, hclen,
        (DetRunSpec.refl natToBinTM u _).weakenSpace (ntbCfg_space_le (by omega) (le_refl _))⟩
    | succ a ih =>
      intro b cs hba hcs hclen
      have hlt : b < (natToBits (m + 1)).length := by omega
      have hcs_b := cellsHoldWord_getD_lt hcs hlt
      set g := BitSym.ofBool (natToBits (m + 1))[b]
      set cs1 := writeCell .blank cs b g
      have hc1 : CellsHoldWord cs1 (natToBits (m + 1)) := by
        change CellsHoldWord (writeCell .blank cs b g) (natToBits (m + 1))
        rw [show g = cs.getD b .blank from hcs_b.symm]
        exact cellsHoldWord_write_self hcs b
      have hlen1 : cs1.length ≤ L := writeCell_length_le .blank cs b L g hclen (by omega)
      obtain ⟨cs2, hc2, hlen2, hrest⟩ := ih (b + 1) cs1 (by omega) hc1 hlen1
      refine ⟨cs2, hc2, hlen2, ?_⟩
      have hstep : natToBinTM.nextCfgs u (ntbCfg .seekEnd inH ⟨b + 1, cs⟩) =
          [ntbCfg .seekEnd inH ⟨b + 2, cs1⟩] := by
        apply ntbCfg_next_eq u .seekEnd .seekEnd inH ⟨b + 1, cs⟩
          (by simp [StepMachine.isHalting, natToBinTM]) .stay (g, .right)
        simp only [natToBinTM, WorkTape.read, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hcs_b]
        cases hb : (natToBits (m + 1))[b] <;> simp [g, hb, BitSym.ofBool]
      exact (hrest.step hstep).weakenSpace (max_le (ntbCfg_space_le (by omega) (by omega)) (le_refl _))
  obtain ⟨cs1, hc1, hlen1, hrun1⟩ := hseek L 0 cells (by omega) hc hlen
  have hblankL : cs1.getD L .blank = .blank := cellsHoldWord_getD_ge hc1 (by omega)
  set cs2 := writeCell .blank cs1 L .blank
  have hc2 : CellsHoldWord cs2 (natToBits (m + 1)) := by
    have h := cellsHoldWord_write_self hc1 L
    rwa [hblankL] at h
  have hlen2 : cs2.length ≤ L + 1 := writeCell_length_le .blank cs1 L (L + 1) .blank (by omega) (le_refl _)
  have hstep_blank : natToBinTM.nextCfgs u (ntbCfg .seekEnd inH ⟨L + 1, cs1⟩) =
      [ntbCfg .clearMsb inH ⟨L, cs2⟩] :=
    ntbCfg_next_eq u .seekEnd .clearMsb inH ⟨L + 1, cs1⟩
      (by simp [StepMachine.isHalting, natToBinTM]) .stay (.blank, .left)
      (by simp only [natToBinTM, WorkTape.read, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, hblankL])
  set cs3 := writeCell .blank cs2 (L - 1) .blank
  have hc3 : CellsHoldWord cs3 (natToBin m) := by
    have hc2' : CellsHoldWord cs2 (natToBin m ++ [true]) := by
      rwa [natToBits_succ_eq_natToBin_append_true] at hc2
    have h := cellsHoldWord_erase_last hc2'
    rwa [hbinLen] at h
  have hlen3 : cs3.length ≤ L + 1 := writeCell_length_le .blank cs2 (L - 1) (L + 1) .blank hlen2 (by omega)
  have hstep_clear : natToBinTM.nextCfgs u (ntbCfg .clearMsb inH ⟨L, cs2⟩) =
      [ntbCfg .rewindFinal inH ⟨L - 1, cs3⟩] := by
    have hLne : L ≠ 0 := by omega
    have h := ntbCfg_next_eq u .clearMsb .rewindFinal inH ⟨L, cs2⟩
      (by simp [StepMachine.isHalting, natToBinTM]) .stay (.blank, .left)
      (by simp only [natToBinTM, WorkTape.read, hLne, ↓reduceIte])
    simpa [moveInput, WorkTape.update, hLne, moveWork, cs3] using h
  obtain ⟨cells', hc', hlen', hrew⟩ :=
    natToBinTM_rewind u (natToBin m) inH true (L - 1) cs3 (L + 1) hc3 hlen3 (by omega)
  have htail := ((hrew.step hstep_clear).weakenSpace
    (max_le (ntbCfg_space_le hlen2 (by omega)) (le_refl _))).step hstep_blank
  have htail' := htail.weakenSpace (max_le (ntbCfg_space_le (by omega) (le_refl _)) (le_refl _))
  have hfull := (hrun1.trans natToBinTM_isDet htail').weakenSpace (max_le (le_refl _) (le_refl _))
  refine ⟨cells', hc', hlen', ?_⟩
  rwa [show L + (L - 1 + 1 + 1 + 1) = 2 * L + 2 by omega] at hfull

/-- **Main Specification of `natToBinTM` (`O(m)` Linear Time, `O(log m)` Space):**
On any binary input `u : Word`:
- If `u = 1^m` (`isUnaryWord u = true`), `natToBinTM` accepts within `8 * |u| + 12` steps and
  `Nat.log 2 (|u| + 1) + 2` work cells, leaving exact `natToBin |u|` on work tape `0`;
- If `u` contains any `false` bit (`isUnaryWord u = false`), `natToBinTM` rejects within
  `8 * |u| + 12` steps and `Nat.log 2 (|u| + 1) + 2` work cells. -/
theorem natToBinTM_spec (u : Word) :
    TransducerOutput natToBinTM u (8 * u.length + 12) (Nat.log 2 (u.length + 1) + 2)
      (if isUnaryWord u then some (natToBin u.length) else none) := by
  set S := Nat.size (u.length + 1) with hS
  have hS_eq : S = Nat.log 2 (u.length + 1) + 1 := by
    rw [hS, ← natToBits_length, natToBits_succ_eq_natToBin_append_true,
      List.length_append, List.length_singleton, natToBin_length]
  have hSpos : 1 ≤ S := by omega
  have hinit1 : natToBinTM.nextCfgs u natToBinTM.init =
      [ntbCfg .initWrite 1 ⟨1, []⟩] := by
    have h := ntbCfg_next_eq u .initMove .initWrite 0 ⟨0, []⟩
      (by simp [StepMachine.isHalting, natToBinTM]) .right (.blank, .right)
      (by simp [natToBinTM])
    simpa [StepMachine.init, natToBinTM, ntbCfg, WorkTape.empty, moveInput, WorkTape.update,
      moveWork] using h
  have hinit2 : natToBinTM.nextCfgs u (ntbCfg .initWrite 1 ⟨1, []⟩) =
      [ntbCfg .scanIn 1 ⟨0, [.bit1]⟩] := by
    have h := ntbCfg_next_eq u .initWrite .scanIn 1 ⟨1, []⟩
      (by simp [StepMachine.isHalting, natToBinTM]) .stay (.bit1, .left)
      (by simp [natToBinTM])
    simpa [moveInput, WorkTape.update, moveWork, writeCell] using h
  have hrun0 : DetRunSpec natToBinTM u natToBinTM.init (ntbCfg .scanIn 1 ⟨0, [.bit1]⟩) 2 (S + 1) := by
    have r0 := DetRunSpec.refl natToBinTM u (ntbCfg .scanIn 1 ⟨0, [.bit1]⟩)
    have r1 := (r0.step hinit2).weakenSpace
      (max_le (ntbCfg_space_le (by simp) (by omega)) (ntbCfg_space_le (by simp; omega) (by omega)))
    exact (r1.step hinit1).weakenSpace
      (max_le (by rw [StepMachine.init_spaceUsed]; omega) (Nat.le_succ S))
  have hc_one : CellsHoldWord [.bit1] (natToBits 1) := by
    intro i; cases i with
    | zero => simp [natToBits, BitSym.ofBool]
    | succ i => simp [natToBits]
  have hscan : ∀ (rem k : ℕ) (cells : List BitSym),
      k + rem = u.length →
      (∀ i < k, u[i]?.getD false = true) →
      CellsHoldWord cells (natToBits (k + 1)) →
      cells.length ≤ S →
      ∃ d m, m ≤ 5 * rem + 2 * popcount (k + 1) + 2 * S + 6 ∧
        DetRunSpec natToBinTM u (ntbCfg .scanIn (k + 1) ⟨0, cells⟩) d m (S + 1) ∧
        if isUnaryWord u then d.state = .accept ∧ TapeHoldsWord (d.tapes 0) (natToBin u.length)
        else d.state = .reject := by
    intro rem
    induction rem with
    | zero =>
      intro k cells hkr hall hc hlen
      have hku : k = u.length := by omega
      subst hku
      have hunary : isUnaryWord u = true := by
        rw [isUnaryWord_eq_true_iff]
        intro b hb
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
        have h := hall i hi
        simpa [List.getElem?_eq_getElem hi] using h
      have hstep_end : natToBinTM.nextCfgs u (ntbCfg .scanIn (u.length + 1) ⟨0, cells⟩) =
          [ntbCfg .seekEnd (u.length + 1) ⟨1, cells⟩] :=
        ntbCfg_next_eq u .scanIn .seekEnd (u.length + 1) ⟨0, cells⟩
          (by simp [StepMachine.isHalting, natToBinTM]) .stay (.blank, .right)
          (by have hin : inputSymAt u (u.length + 1) = .rightEnd := by simp [inputSymAt]
              simp [natToBinTM, hin])
      obtain ⟨cells', hc', hlen', hfin⟩ := natToBinTM_finish u (u.length + 1) u.length cells hc hlen
      refine ⟨ntbCfg .accept (u.length + 1) ⟨0, cells'⟩, 2 * S + 3, by omega,
        (hfin.step hstep_end).weakenSpace (max_le (ntbCfg_space_le (by omega) (by omega)) (le_refl _)), ?_⟩
      simp only [hunary, ↓reduceIte, ntbCfg, TapeHoldsWord, true_and]
      exact hc'
    | succ rem ih =>
      intro k cells hkr hall hc hlen
      have hklt : k < u.length := by omega
      cases hub : u[k] with
      | false =>
        have hnotunary : isUnaryWord u = false := by
          apply Bool.eq_false_iff.mpr
          intro h
          have := (isUnaryWord_eq_true_iff u).mp h u[k] (List.getElem_mem hklt)
          rw [hub] at this; cases this
        have hstep_rej : natToBinTM.nextCfgs u (ntbCfg .scanIn (k + 1) ⟨0, cells⟩) =
            [ntbCfg .reject (k + 1) ⟨0, cells⟩] :=
          ntbCfg_next_eq u .scanIn .reject (k + 1) ⟨0, cells⟩
            (by simp [StepMachine.isHalting, natToBinTM]) .stay (.blank, .stay)
            (by have hin : inputSymAt u (k + 1) = .sym false := by simp [inputSymAt, hklt, hub]
                simp [natToBinTM, hin])
        refine ⟨ntbCfg .reject (k + 1) ⟨0, cells⟩, 1, by omega,
          ((DetRunSpec.refl natToBinTM u _).step hstep_rej).weakenSpace
            (max_le (ntbCfg_space_le (by omega) (by omega)) (ntbCfg_space_le (by omega) (by omega))), ?_⟩
        simp [hnotunary, ntbCfg]
      | true =>
        have hstep_inc : natToBinTM.nextCfgs u (ntbCfg .scanIn (k + 1) ⟨0, cells⟩) =
            [ntbCfg .incCarry (k + 2) ⟨1, cells⟩] := by
          have h := ntbCfg_next_eq u .scanIn .incCarry (k + 1) ⟨0, cells⟩
            (by simp [StepMachine.isHalting, natToBinTM]) .right (.blank, .right)
            (by have hin : inputSymAt u (k + 1) = .sym true := by simp [inputSymAt, hklt, hub]
                simp [natToBinTM, hin])
          have hmin : min (u.length + 1) (k + 1 + 1) = k + 2 := by omega
          simpa [moveInput, hmin, WorkTape.update, moveWork] using h
        have hszk : Nat.size (k + 2) ≤ S := Nat.size_le_size (by omega)
        obtain ⟨cells1, hc1, hlen1, hinc⟩ := natToBinTM_inc u (k + 2) (k + 1) S cells hc hlen hszk
        have hall1 : ∀ i < k + 1, u[i]?.getD false = true := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
          · exact hall i hlt
          · simp [List.getElem?_eq_getElem hklt, hub]
        obtain ⟨d, m', hm', hrest, hout⟩ := ih (k + 1) cells1 (by omega) hall1 hc1 hlen1
        have hinc' := ((hinc.weakenSpace (Nat.le_succ S)).step hstep_inc).weakenSpace
          (max_le (ntbCfg_space_le (by omega) (by omega)) (le_refl _))
        have hcomb := (hinc'.trans natToBinTM_isDet hrest).weakenSpace (max_le (le_refl _) (le_refl _))
        have hpop := popcount_succ_add_trailingOnes (k + 1)
        refine ⟨d, (2 * trailingOnes (k + 1) + 2 + 1) + m', ?_, hcomb, hout⟩
        omega
  obtain ⟨d, m, hm, hrun1, hout⟩ := hscan u.length 0 [.bit1] (by omega) (by intro _ h; omega)
    hc_one (by simp; omega)
  have hfull := (hrun0.trans natToBinTM_isDet hrun1).weakenSpace (max_le (le_refl _) (le_refl _))
  have hS_le : S ≤ u.length + 1 := by
    rw [hS_eq]
    have hlog : Nat.log 2 (u.length + 1) ≤ u.length :=
      Nat.lt_succ_iff.mp (Nat.log_lt_of_lt_pow (Nat.succ_ne_zero _) Nat.lt_two_pow_self)
    omega
  have hpop1 : popcount (0 + 1) = 1 := by simp [popcount]
  rw [hpop1] at hm
  have htime : 2 + m ≤ 8 * u.length + 12 := by omega
  have hspace : S + 1 ≤ Nat.log 2 (u.length + 1) + 2 := by omega
  apply hfull.toTransducerOutput rfl natToBinTM_isDet htime hspace
  cases hu : isUnaryWord u <;> simpa [hu, natToBinTM] using hout

/-- Quadratic worst-case counter-decrement bound on `n`-bit binary counters: performing `n`
counter updates on an `n`-bit binary counter (each costing at most `2 * n + 8` steps) takes at
most `2 * n ^ 2 + 8 * n` steps. -/
theorem binary_counter_quadratic_bound (n : ℕ) :
    n * (2 * n + 8) = 2 * n ^ 2 + 8 * n := by
  rw [Nat.mul_add, sq, ← Nat.mul_assoc, Nat.mul_comm n 2, Nat.mul_assoc, Nat.mul_comm n 8]

/-! ## Section 6: Prefix Padding Primitives & Two-Tape `BitSym` Combinators -/

/-- Canonical prefix-padded word for a padding function `pad : ℕ → ℕ` (with `n + 1 ≤ pad n`):
`padWord pad w = 1^(pad |w| - |w| - 1) ++ [false] ++ w`. -/
def padWord (pad : ℕ → ℕ) (w : Word) : Word :=
  List.replicate (pad w.length - w.length - 1) true ++ [false] ++ w

/-- Strips a leading unary prefix `1^r ++ [false]` from a word `u`, returning `some w` if `u`
contains a `false` delimiter and `none` otherwise. -/
def stripPad (u : Word) : Option Word :=
  match u.dropWhile (· == true) with
  | false :: w => some w
  | _ => none

/-- Padded language `padLang pad L = { padWord pad w | w ∈ L }`. -/
def padLang (pad : ℕ → ℕ) (L : Language) : Language :=
  fun u =>
    match stripPad u with
    | some w => if u.length = pad w.length then L w else false
    | none => false

/-- Exact length of `padWord pad w` whenever `|w| + 1 ≤ pad |w|`. -/
theorem padWord_length {pad : ℕ → ℕ} (hgrow : ∀ n, n + 1 ≤ pad n) (w : Word) :
    (padWord pad w).length = pad w.length := by
  have hg := hgrow w.length
  simp only [padWord, List.length_append, List.length_replicate, List.length_singleton]
  omega

/-- Exact characterization of `stripPad u = some w`: `u` splits uniquely as `1^r ++ [false] ++ w`. -/
theorem stripPad_eq_some_iff (u w : Word) :
    stripPad u = some w ↔ ∃ r : ℕ, u = List.replicate r true ++ [false] ++ w := by
  constructor
  · intro h
    unfold stripPad at h
    have hsp := List.takeWhile_append_dropWhile (p := fun b : Bool => b == true) (l := u)
    cases hd : u.dropWhile (· == true) with
    | nil => rw [hd] at h; cases h
    | cons b rest =>
      cases b with
      | true => rw [hd] at h; cases h
      | false =>
        rw [hd] at h
        have hw : rest = w := Option.some.inj h
        have hall : ∀ (l : List Bool), ∀ x ∈ l.takeWhile (· == true), x = true := by
          intro l; induction l with
          | nil => intro _ hx; cases hx
          | cons a t ih =>
            cases a with
            | false => intro _ hx; simp at hx
            | true =>
              intro x hx
              simp only [List.takeWhile_cons, beq_self_eq_true, ↓reduceIte, List.mem_cons] at hx
              rcases hx with rfl | hx
              · rfl
              · exact ih x hx
        have hrep : u.takeWhile (· == true) = List.replicate (u.takeWhile (· == true)).length true :=
          List.eq_replicate_iff.mpr ⟨rfl, hall u⟩
        refine ⟨(u.takeWhile (· == true)).length, ?_⟩
        rw [hd, hrep, hw] at hsp
        simpa [List.append_assoc] using hsp.symm
  · rintro ⟨r, rfl⟩
    unfold stripPad
    simp [List.append_assoc]

/-- `stripPad` recovers `w` from `padWord pad w` identically. -/
theorem stripPad_padWord (pad : ℕ → ℕ) (w : Word) :
    stripPad (padWord pad w) = some w :=
  (stripPad_eq_some_iff (padWord pad w) w).mpr ⟨pad w.length - w.length - 1, rfl⟩

/-- If `stripPad u = none`, then every bit of `u` is `true`. -/
theorem eq_true_of_stripPad_eq_none {u : Word} (h : stripPad u = none) :
    ∀ i (hi : i < u.length), u[i]'hi = true := by
  induction u with
  | nil => intro i hi; simp at hi
  | cons b t ih =>
    cases b with
    | false => unfold stripPad at h; simp at h
    | true =>
      have ht : stripPad t = none := by unfold stripPad at h ⊢; simpa using h
      intro i hi
      cases i with
      | zero => rfl
      | succ i => exact ih ht i (by simpa using hi)

/-- Exact membership equivalence for `padLang`: `padWord pad w ∈ padLang pad L ↔ w ∈ L`. -/
theorem mem_padLang_iff {pad : ℕ → ℕ} (hgrow : ∀ n, n + 1 ≤ pad n) (L : Language) (w : Word) :
    padLang pad L (padWord pad w) = true ↔ L w = true := by
  simp [padLang, stripPad_padWord, padWord_length hgrow w]

/-- Concrete transducer specification for a **time-constructible padding function** `pad`:
`pad` grows (`n + 1 ≤ pad n`), `padWord pad` is computable by a deterministic `StepMachine`
in `O(pad |w|)` time and space, and its exact inverse (`stripPad` + length check) is computable
by a deterministic `StepMachine` in `O(|u|)` time and space. -/
structure TimeConstructiblePad (pad : ℕ → ℕ) : Prop where
  -- Strict growth guaranteeing space for the delimiter bit.
  grow : ∀ n, n + 1 ≤ pad n
  -- Concrete deterministic transducer computing `w ↦ padWord pad w` in `O(pad |w|)` time and space.
  pad_transducer :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (k : ℕ)
      (M : StepMachine Q BitSym (k + 1)) (c : ℕ),
      M.IsDet ∧ ∀ w : Word,
        TransducerOutput M w (c * (pad w.length + 1)) (c * (pad w.length + 1))
          (some (padWord pad w))
  -- Concrete deterministic transducer verifying and unpadding `u` in `O(|u|)` time and space.
  unpad_transducer :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (k : ℕ)
      (M : StepMachine Q BitSym (k + 1)) (c : ℕ),
      M.IsDet ∧ ∀ u : Word,
        TransducerOutput M u (c * (u.length + 1)) (c * (u.length + 1))
          (match stripPad u with
           | some w => if u.length = pad w.length then some w else none
           | none => none)

/-- Concrete transducer specification for a **space-constructible padding function** `pad`
(for linear-and-above space bounds `s(m) ≥ Ω(m)`): realized immediately by every
`TimeConstructiblePad`. -/
structure SpaceConstructiblePad (pad : ℕ → ℕ) : Prop where
  -- Strict growth guaranteeing space for the delimiter bit.
  grow : ∀ n, n + 1 ≤ pad n
  -- Concrete deterministic transducer computing `w ↦ padWord pad w` in `O(pad |w|)` space.
  pad_transducer :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (k : ℕ)
      (M : StepMachine Q BitSym (k + 1)) (T : ℕ → ℕ) (c : ℕ),
      M.IsDet ∧ ∀ w : Word,
        TransducerOutput M w (T w.length) (c * (pad w.length + 1)) (some (padWord pad w))
  -- Concrete deterministic transducer verifying and unpadding `u` in `O(|u|)` space.
  unpad_transducer :
    ∃ (Q : Type) (_ : Fintype Q) (_ : DecidableEq Q) (k : ℕ)
      (M : StepMachine Q BitSym (k + 1)) (T : ℕ → ℕ) (c : ℕ),
      M.IsDet ∧ ∀ u : Word,
        TransducerOutput M u (T u.length) (c * (u.length + 1))
          (match stripPad u with
           | some w => if u.length = pad w.length then some w else none
           | none => none)

/-- Every `TimeConstructiblePad` is automatically a `SpaceConstructiblePad`. -/
theorem TimeConstructiblePad.toSpace {pad : ℕ → ℕ} (h : TimeConstructiblePad pad) :
    SpaceConstructiblePad pad where
  grow := h.grow
  pad_transducer := by
    obtain ⟨Q, hF, hD, k, M, c, hDet, hSpec⟩ := h.pad_transducer
    exact ⟨Q, hF, hD, k, M, fun n => c * (pad n + 1), c, hDet, hSpec⟩
  unpad_transducer := by
    obtain ⟨Q, hF, hD, k, M, c, hDet, hSpec⟩ := h.unpad_transducer
    exact ⟨Q, hF, hD, k, M, fun n => c * (n + 1), c, hDet, hSpec⟩

/-- Helper constructor for 2-tape `BitSym` configurations. -/
def t2Cfg {Q : Type} (q : Q) (inH : ℕ) (t0 t1 : WorkTape BitSym) : Cfg Q BitSym 2 :=
  ⟨q, inH, fun i => if i = 0 then t0 else t1⟩

/-- Space bound helper for 2-tape `BitSym` configurations. -/
theorem t2Cfg_space_le {Q : Type} {q : Q} {inH s0 s1 : ℕ} {t0 t1 : WorkTape BitSym}
    (h0 : t0.space ≤ s0) (h1 : t1.space ≤ s1) : (t2Cfg q inH t0 t1).spaceUsed ≤ s0 + s1 := by
  unfold Cfg.spaceUsed t2Cfg; rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [Fin.isValue, ↓reduceIte, h10]; omega

/-- Single-step reduction helper for 2-tape `BitSym` machines. -/
theorem t2Cfg_next_eq {Q : Type} [DecidableEq Q] (M : StepMachine Q BitSym 2)
    (hblank : M.blank = .blank) (u : Word) (q q' : Q) (inH : ℕ) (t0 t1 : WorkTape BitSym)
    (hnh : ¬ M.isHalting q) (dIn : Dir) (a0 a1 : BitSym × Dir)
    (hstep : M.delta q (inputSymAt u inH) (fun i => (if i = 0 then t0 else t1).read .blank) =
      [(q', dIn, fun i : Fin 2 => if i = 0 then a0 else a1)]) :
    M.nextCfgs u (t2Cfg q inH t0 t1) =
      [t2Cfg q' (moveInput u.length inH dIn)
        (t0.update .blank a0.1 a0.2) (t1.update .blank a1.1 a1.2)] := by
  unfold StepMachine.nextCfgs
  have hnh' : ¬ ((t2Cfg q inH t0 t1).state = M.accept ∨ (t2Cfg q inH t0 t1).state = M.reject) := hnh
  rw [ite_eq_right_iff.mpr (fun h => absurd h hnh')]
  simp only [t2Cfg, hblank] at hstep ⊢
  rw [hstep]
  simp only [List.map_cons, List.map_nil, StepMachine.applyTr, hblank]
  congr 2; funext i; rcases i with ⟨_ | _ | _, hi⟩ <;> [rfl; rfl; omega]

/-- Unpacks `stayTape ⟨h, cs⟩` as `⟨h, cs'⟩` preserving `CellsHoldWord` and length bound `≤ S`. -/
theorem stayTape_mk {h : ℕ} {cs : List BitSym} {w : Word} {S : ℕ}
    (hc : CellsHoldWord cs w) (hs : (WorkTape.mk h cs).space ≤ S) :
    ∃ cs', (WorkTape.mk h cs).update .blank (WorkSym.valOr .blank ((WorkTape.mk h cs).read .blank)) .stay =
      ⟨h, cs'⟩ ∧ CellsHoldWord cs' w ∧ cs'.length ≤ S := by
  have hst := stayTape_spec hc hs
  refine ⟨(stayTape ⟨h, cs⟩).cells, ?_, hst.1, ?_⟩
  · change stayTape ⟨h, cs⟩ = ⟨h, (stayTape ⟨h, cs⟩).cells⟩
    cases h' : stayTape ⟨h, cs⟩ with | mk hd cs' => simp only [h'] at hst; rw [hst.2.1]
  · have := hst.2.2; unfold WorkTape.space at this; omega

/-- One-step `DetRunSpec` combinator for 2-tape `BitSym` machines (`hrest` first for inference). -/
theorem t2_step {Q : Type} [DecidableEq Q] (M : StepMachine Q BitSym 2)
    (hblank : M.blank = .blank) (u : Word) {q q' : Q} {inH inH' : ℕ}
    {t0 t1 t0' t1' : WorkTape BitSym} {cEnd : Cfg Q BitSym 2} {steps S : ℕ}
    (hrest : DetRunSpec M u (t2Cfg q' inH' t0' t1') cEnd steps S)
    (dIn : Dir) (a0 a1 : BitSym × Dir)
    (hnh : ¬ M.isHalting q)
    (hstep : M.delta q (inputSymAt u inH) (fun i => (if i = 0 then t0 else t1).read .blank) =
      [(q', dIn, fun i : Fin 2 => if i = 0 then a0 else a1)])
    (hIn : moveInput u.length inH dIn = inH')
    (ht0 : t0.update .blank a0.1 a0.2 = t0') (ht1 : t1.update .blank a1.1 a1.2 = t1')
    (hsp : (t2Cfg q inH t0 t1).spaceUsed ≤ S) :
    DetRunSpec M u (t2Cfg q inH t0 t1) cEnd (steps + 1) S := by
  have hnx := t2Cfg_next_eq M hblank u q q' inH t0 t1 hnh dIn a0 a1 hstep
  rw [hIn, ht0, ht1] at hnx
  exact (hrest.step hnx).weakenSpace (max_le hsp (le_refl _))

end PNP.Book74

