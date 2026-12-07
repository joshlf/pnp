/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Computability.PartrecCode
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Rat.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Book–Lutz–Wagner (1994) Algorithmic Randomness, Cantor Measure & Clocked Oracle Core

Foundation module for formalizing Ronald V. Book, Jack H. Lutz, and Klaus W. Wagner (1994),
*"An observation on probability versus randomness with applications to complexity classes"*,
*Mathematical Systems Theory* **27**(3):201–209, May 1994 (`doi:10.1007/bf01578842`).

## Contents

1. **Cantor Space, Bijective Word Encoding & Exact Cylinder Measure:**
   Bijective encoding `wordToNat` / `natToWord` between finite binary words (`Word`) and `Nat`,
   linear-length prefix-free pairing `pairWord` / `unpairWord`, cylinder sets `Cyl`, exact
   dyadic rational measure `cylMeasure` and relative measure `cylRelMeasure`, prefix-free
   open-cover normalization `makePrefixFree`, and the constructive Cantor bisection theorem
   `exists_seq_not_inOpen_of_relMeasure_lt_one`.
2. **Martin-Löf Tests, Universal Test & `IsRandomOracle`:**
   Constructive `MartinLofTest`, computability via `Nat.Partrec.Code` (`IsComputableMLTest`),
   runtime-capped code enumerators (`cappedEmit`), an explicit universal Martin-Löf test
   (`univMLTest`), proof of `exists_random_oracle : ∃ R, IsRandomOracle R`, and invariance of
   `IsRandomOracle` under finite variations (`xorPatch`).
3. **Cantor Compactness, Finite-Prefix Density & Kučera's Shift-Null Theorem:**
   Binary-tree compactness for open covers of `{0,1}^∞`, equivalence of classical and effective
   measure zero on effective `Π⁰_1` classes (`effectivePi01_hasMeasureZero_iff_effective`),
   elementary rational finite-prefix density (`finite_prefix_density`), and Kučera's shift-null
   theorem (`kucera_shift_null_effective`).
4. **Concrete Clocked Oracle Machines & Complexity Classes:**
   Executable polynomial-time bitstring programs `WordProg` (with `Primrec` evaluation) and
   clocked adaptive oracle machines `OracleWordProg`, defining `InP`, `InBPP`, `InNP`, `InAM`,
   `OracleInP`, `OracleInBPP`, `OracleInNP`, `OracleInAM`, `OracleInSigmaP`, `OracleInPH`, and
   `OracleInPSPACE`, together with their finite-variation and prefix-shift closure theorems.
-/

namespace PNP.BLW94

open scoped BigOperators

/-! ## Section 1: Cantor Space, Bijective Word Encoding & Exact Cylinder Measure -/

/-- A finite binary word. -/
abbrev Word := List Bool

/-- A finite prefix of an infinite binary sequence in Cantor space `{0,1}^∞`. -/
abbrev Prefix := List Bool

/-- An infinite binary sequence (oracle) in Cantor space `{0,1}^∞`. -/
abbrev Seq := Nat → Bool

/-- A decision language over finite binary words. -/
abbrev Lang := Word → Bool

/-- Bijective base-2 encoding of finite binary words into `Nat`:
`[] ↦ 0`, `[false] ↦ 1`, `[true] ↦ 2`, `[false, false] ↦ 3`, etc. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => 2 * wordToNat bs + if b then 2 else 1

/-- Inverse of `wordToNat`, decoding every natural number to a unique finite binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => decide (n % 2 = 1) :: natToWord (n / 2)

/-- `wordToNat` is a left inverse of `natToWord`. -/
theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToWord, wordToNat]
    | succ m =>
      simp only [natToWord, wordToNat]
      have hlt : m / 2 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2)
      rw [ih (m / 2) hlt]
      have hmod := Nat.div_add_mod m 2
      by_cases hm : m % 2 = 1
      · simp [hm]; omega
      · have hm0 : m % 2 = 0 := by omega
        simp [hm0]; omega

/-- `natToWord` is a left inverse of `wordToNat`. -/
theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w with
  | nil => simp [wordToNat, natToWord]
  | cons b bs ih =>
    cases b
    · simp only [wordToNat, Bool.false_eq_true, ↓reduceIte, natToWord]
      have h1 : (2 * wordToNat bs) % 2 = 0 := by omega
      have h2 : (2 * wordToNat bs) / 2 = wordToNat bs := by omega
      simp [h1, h2, ih]
    · simp only [wordToNat, ↓reduceIte]
      have hsucc : 2 * wordToNat bs + 2 = (2 * wordToNat bs + 1) + 1 := rfl
      rw [hsucc, natToWord]
      have h1 : (2 * wordToNat bs + 1) % 2 = 1 := by omega
      have h2 : (2 * wordToNat bs + 1) / 2 = wordToNat bs := by omega
      simp [h1, h2, ih]

/-- `wordToNat` is injective. -/
theorem wordToNat_injective : Function.Injective wordToNat := fun _ _ h => by
  have := congrArg natToWord h
  simpa [natToWord_wordToNat] using this

/-- `natToWord` is injective. -/
theorem natToWord_injective : Function.Injective natToWord := fun _ _ h => by
  have := congrArg wordToNat h
  simpa [wordToNat_natToWord] using this

/-- Exact upper bound `wordToNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem wordToNat_lt_two_pow (w : Word) : wordToNat w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b bs ih =>
    simp only [wordToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

/-- Reverse length bound: if `n + 1 < 2 ^ (k + 1)` then `(natToWord n).length ≤ k`. -/
theorem natToWord_length_le_of_lt {n k : Nat} (h : n + 1 < 2 ^ (k + 1)) :
    (natToWord n).length ≤ k := by
  induction k generalizing n with
  | zero =>
    have hn : n = 0 := by norm_num at h; omega
    subst hn; simp [natToWord]
  | succ k ih =>
    cases n with
    | zero => simp [natToWord]
    | succ m =>
      simp only [natToWord, List.length_cons]
      have hdiv : m / 2 + 1 < 2 ^ (k + 1) := by
        rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (ih hdiv)

/-- Crude linear length bound `(natToWord n).length ≤ n`. -/
theorem natToWord_length_le (n : Nat) : (natToWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToWord]
    | succ m =>
      simp only [natToWord, List.length_cons]
      have hlt : m / 2 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2)
      have hle : (natToWord (m / 2)).length ≤ m / 2 := ih (m / 2) hlt
      omega

/-- Evaluates an infinite Cantor oracle `O : Seq` on a binary word `q : Word`. -/
def oracleAt (O : Seq) (q : Word) : Bool :=
  O (wordToNat q)

/-- Views a Cantor sequence `O : Seq` directly as a word language via `wordToNat`. -/
def langOfSeq (O : Seq) : Lang :=
  fun w => O (wordToNat w)

/-- Prefix-free bit-doubling helper for linear-length word pairing. -/
def doubleBits : Word → Word
  | [] => [false, true]
  | b :: bs => b :: b :: doubleBits bs

/-- Exact length of `doubleBits u`. -/
@[simp] theorem doubleBits_length (u : Word) : (doubleBits u).length = 2 * u.length + 2 := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [doubleBits, ih]; omega

/-- Linear-length prefix-free pairing of two words `(u, v)`. -/
def pairWord (u v : Word) : Word :=
  doubleBits u ++ v

/-- Exact inverse of `pairWord`. -/
def unpairWord : Word → Word × Word
  | false :: false :: rest => let p := unpairWord rest; (false :: p.1, p.2)
  | true :: true :: rest => let p := unpairWord rest; (true :: p.1, p.2)
  | false :: true :: rest => ([], rest)
  | _ => ([], [])

/-- Exact length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  simp [pairWord, doubleBits_length]

/-- `unpairWord` recovers `(u, v)` from `pairWord u v`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b bs ih =>
    unfold pairWord at ih ⊢
    cases b <;> simp [doubleBits, unpairWord, ih]

/-- `pairWord` is jointly injective in both arguments. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word} (h : pairWord u₁ v₁ = pairWord u₂ v₂) :
    u₁ = u₂ ∧ v₁ = v₂ := by
  have := congrArg unpairWord h
  simpa [unpairWord_pairWord] using this

/-- The cylinder set `Cyl w` of all infinite sequences extending the finite prefix `w`. -/
def Cyl (w : Prefix) : Set Seq :=
  {A : Seq | ∀ (i : Nat) (hi : i < w.length), A i = w[i]}

/-- Extends a finite prefix `w` by zeros to a sequence in Cantor space. -/
def ofPrefix (w : Prefix) : Seq :=
  fun i => w.getD i false

/-- `ofPrefix w` always belongs to `Cyl w`. -/
theorem ofPrefix_mem_cyl (w : Prefix) : ofPrefix w ∈ Cyl w := by
  intro i hi
  simp [ofPrefix, List.getD, hi]

/-- Extracts the length-`n` prefix of an infinite sequence `A`. -/
def takeSeq (A : Seq) (n : Nat) : Prefix :=
  (List.range n).map A

/-- Exact length of `takeSeq A n`. -/
@[simp] theorem takeSeq_length (A : Seq) (n : Nat) : (takeSeq A n).length = n := by
  simp [takeSeq]

/-- Element access on `takeSeq A n`. -/
@[simp] theorem takeSeq_getElem (A : Seq) (n i : Nat) (hi : i < (takeSeq A n).length) :
    (takeSeq A n)[i] = A i := by
  simp [takeSeq]

/-- `A` always belongs to `Cyl (takeSeq A n)`. -/
theorem mem_cyl_takeSeq (A : Seq) (n : Nat) : A ∈ Cyl (takeSeq A n) := by
  intro i hi
  simp [takeSeq_getElem]

/-- Membership in `Cyl w` is equivalent to `takeSeq A w.length = w`. -/
theorem mem_cyl_iff_takeSeq (A : Seq) (w : Prefix) :
    A ∈ Cyl w ↔ takeSeq A w.length = w := by
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp only [takeSeq_getElem]
    exact h i h2
  · intro h i hi
    have h1 : (takeSeq A w.length)[i]'(by simpa using hi) = w[i] := by
      simp [h]
    simpa [takeSeq_getElem] using h1

/-- `w` is a prefix of `u` iff `Cyl u ⊆ Cyl w`. -/
theorem cyl_subset_of_prefix {w u : Prefix} (h : w <+: u) : Cyl u ⊆ Cyl w := by
  obtain ⟨t, rfl⟩ := h
  intro A hA i hi
  have hi' : i < (w ++ t).length := by simp; omega
  have h1 := hA i hi'
  simpa [List.getElem_append_left hi] using h1

/-- Two prefixes are compatible iff one is a prefix of the other; equivalently their cylinders
intersect. -/
theorem cyl_inter_nonempty_iff (u w : Prefix) :
    (∃ A, A ∈ Cyl u ∧ A ∈ Cyl w) ↔ u <+: w ∨ w <+: u := by
  constructor
  · rintro ⟨A, hu, hw⟩
    by_cases hlen : u.length ≤ w.length
    · left
      refine ⟨w.drop u.length, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases hi : i < u.length
      · rw [List.getElem_append_left hi, ← hu i hi, hw i h2]
      · have hge : u.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem_append_right hge, List.getElem_drop]
        congr 1; omega
    · right
      have hlen' : w.length ≤ u.length := Nat.le_of_not_le hlen
      refine ⟨u.drop w.length, ?_⟩
      apply List.ext_getElem (by simp; omega)
      intro i h1 h2
      by_cases hi : i < w.length
      · rw [List.getElem_append_left hi, ← hw i hi, hu i h2]
      · have hge : w.length ≤ i := Nat.le_of_not_lt hi
        rw [List.getElem_append_right hge, List.getElem_drop]
        congr 1; omega
  · rintro (h | h)
    · exact ⟨ofPrefix w, cyl_subset_of_prefix h (ofPrefix_mem_cyl w), ofPrefix_mem_cyl w⟩
    · exact ⟨ofPrefix u, ofPrefix_mem_cyl u, cyl_subset_of_prefix h (ofPrefix_mem_cyl u)⟩

/-- Exact rational Lebesgue/Cantor measure `2 ^ (-|w|)` of cylinder `Cyl w`. -/
def cylMeasure (w : Prefix) : ℚ :=
  (1 : ℚ) / (2 ^ w.length : ℚ)

/-- Non-negativity of `cylMeasure`. -/
theorem cylMeasure_nonneg (w : Prefix) : 0 ≤ cylMeasure w := by
  unfold cylMeasure; positivity

/-- Positivity of `cylMeasure`. -/
theorem cylMeasure_pos (w : Prefix) : 0 < cylMeasure w := by
  unfold cylMeasure; positivity

/-- Splitting a cylinder on its next bit conserves measure exactly. -/
theorem cylMeasure_split (w : Prefix) :
    cylMeasure (w ++ [false]) + cylMeasure (w ++ [true]) = cylMeasure w := by
  simp only [cylMeasure, List.length_append, List.length_singleton, pow_succ]
  have hpos : (2 : ℚ) ^ w.length ≠ 0 := by positivity
  field_simp [hpos]
  ring

/-- Optional cylinder measure (`0` for `none`, `cylMeasure w` for `some w`). -/
def optCylMeasure : Option Prefix → ℚ
  | none => 0
  | some w => cylMeasure w

/-- Non-negativity of `optCylMeasure`. -/
theorem optCylMeasure_nonneg (o : Option Prefix) : 0 ≤ optCylMeasure o := by
  cases o with
  | none => exact le_refl 0
  | some w => exact cylMeasure_nonneg w

/-- Relative measure `μ(Cyl u ∩ Cyl w) / μ(Cyl w)` of cylinder `Cyl u` inside `Cyl w`. -/
noncomputable def cylRelMeasure (u w : Prefix) : ℚ :=
  if u <+: w then 1
  else if w <+: u then (1 : ℚ) / (2 ^ (u.length - w.length) : ℚ)
  else 0

/-- Relative measure of an optional prefix inside `Cyl w`. -/
noncomputable def optCylRelMeasure : Option Prefix → Prefix → ℚ
  | none, _ => 0
  | some u, w => cylRelMeasure u w

/-- `cylRelMeasure` is always non-negative. -/
theorem cylRelMeasure_nonneg (u w : Prefix) : 0 ≤ cylRelMeasure u w := by
  unfold cylRelMeasure
  split_ifs <;> positivity

/-- `cylRelMeasure u []` equals `cylMeasure u`. -/
@[simp] theorem cylRelMeasure_nil (u : Prefix) : cylRelMeasure u [] = cylMeasure u := by
  unfold cylRelMeasure cylMeasure
  by_cases h : u <+: []
  · have hu : u = [] := List.prefix_nil.mp h
    subst hu; simp
  · simp [h]

/-- Exact binary-tree splitting identity for `cylRelMeasure`:
`cylRelMeasure u (w ++ [false]) + cylRelMeasure u (w ++ [true]) = 2 * cylRelMeasure u w`. -/
theorem cylRelMeasure_split (u w : Prefix) :
    cylRelMeasure u (w ++ [false]) + cylRelMeasure u (w ++ [true]) = 2 * cylRelMeasure u w := by
  by_cases huw : u <+: w
  · have h1 : u <+: w ++ [false] := huw.trans (List.prefix_append w [false])
    have h2 : u <+: w ++ [true] := huw.trans (List.prefix_append w [true])
    simp [cylRelMeasure, huw, h1, h2]; ring
  · by_cases hwu : w <+: u
    · obtain ⟨t, rfl⟩ := hwu
      cases t with
      | nil =>
        exfalso; exact huw (by simp)
      | cons b bs =>
        cases b
        · have hneT : ¬ (w ++ false :: bs <+: w ++ [true]) := by
            intro h
            have h0 := (List.prefix_append_right_inj w).mp h
            cases h0 with
            | intro r hr => simp at hr
          have hneT' : ¬ (w ++ [true] <+: w ++ false :: bs) := by
            intro h
            have h0 := (List.prefix_append_right_inj w).mp h
            cases h0 with
            | intro r hr => simp at hr
          have hF : w ++ [false] <+: w ++ false :: bs := ⟨bs, by simp⟩
          cases bs with
          | nil =>
            have hEq : w ++ [false] <+: w ++ [false] := List.prefix_refl _
            simp only [cylRelMeasure, huw, ↓reduceIte, hEq, hneT, hneT',
              List.prefix_append, List.length_append, List.length_singleton,
              Nat.add_sub_cancel_left, pow_one, add_zero]
            ring
          | cons c cs =>
            have hnot : ¬ (w ++ false :: c :: cs <+: w ++ [false]) := by
              intro h; have hlen := List.IsPrefix.length_le h; simp at hlen
            simp only [cylRelMeasure, huw, ↓reduceIte, hnot, hF, hneT, hneT',
              List.prefix_append, add_zero]
            have hsub1 : (w ++ false :: c :: cs).length - (w ++ [false]).length = cs.length + 1 := by
              simp; omega
            have hsub2 : (w ++ false :: c :: cs).length - w.length = cs.length + 1 + 1 := by
              simp
            rw [hsub1, hsub2, pow_succ]
            have hpos : (2 : ℚ) ^ (cs.length + 1) ≠ 0 := by positivity
            field_simp [hpos]
            ring
        · have hneF : ¬ (w ++ true :: bs <+: w ++ [false]) := by
            intro h
            have h0 := (List.prefix_append_right_inj w).mp h
            cases h0 with
            | intro r hr => simp at hr
          have hneF' : ¬ (w ++ [false] <+: w ++ true :: bs) := by
            intro h
            have h0 := (List.prefix_append_right_inj w).mp h
            cases h0 with
            | intro r hr => simp at hr
          have hT : w ++ [true] <+: w ++ true :: bs := ⟨bs, by simp⟩
          cases bs with
          | nil =>
            have hEq : w ++ [true] <+: w ++ [true] := List.prefix_refl _
            simp only [cylRelMeasure, huw, ↓reduceIte, hEq, hneF, hneF',
              List.prefix_append, List.length_append, List.length_singleton,
              Nat.add_sub_cancel_left, pow_one, zero_add]
            ring
          | cons c cs =>
            have hnot : ¬ (w ++ true :: c :: cs <+: w ++ [true]) := by
              intro h; have hlen := List.IsPrefix.length_le h; simp at hlen
            simp only [cylRelMeasure, huw, ↓reduceIte, hnot, hT, hneF, hneF',
              List.prefix_append, zero_add]
            have hsub1 : (w ++ true :: c :: cs).length - (w ++ [true]).length = cs.length + 1 := by
              simp; omega
            have hsub2 : (w ++ true :: c :: cs).length - w.length = cs.length + 1 + 1 := by
              simp
            rw [hsub1, hsub2, pow_succ]
            have hpos : (2 : ℚ) ^ (cs.length + 1) ≠ 0 := by positivity
            field_simp [hpos]
            ring
    · have hnotF1 : ¬ (u <+: w ++ [false]) := by
        intro h
        have hcmp := List.prefix_or_prefix_of_prefix h (List.prefix_append w [false])
        rcases hcmp with h1 | h2
        · exact huw h1
        · exact hwu h2
      have hnotF2 : ¬ (w ++ [false] <+: u) := fun h =>
        hwu ((List.prefix_append w [false]).trans h)
      have hnotT1 : ¬ (u <+: w ++ [true]) := by
        intro h
        have hcmp := List.prefix_or_prefix_of_prefix h (List.prefix_append w [true])
        rcases hcmp with h1 | h2
        · exact huw h1
        · exact hwu h2
      have hnotT2 : ¬ (w ++ [true] <+: u) := fun h =>
        hwu ((List.prefix_append w [true]).trans h)
      simp [cylRelMeasure, huw, hwu, hnotF1, hnotF2, hnotT1, hnotT2]

/-- A countable prefix enumerator defining an open subset of Cantor space `{0,1}^∞`. -/
abbrev PrefixTest := Nat → Option Prefix

/-- Membership in the open set generated by a `PrefixTest`. -/
def InOpen (U : PrefixTest) (A : Seq) : Prop :=
  ∃ (n : Nat) (w : Prefix), U n = some w ∧ A ∈ Cyl w

/-- Partial rational measure of the first `N` entries of `U`. -/
def partialMeasure (U : PrefixTest) (N : Nat) : ℚ :=
  ∑ i ∈ Finset.range N, optCylMeasure (U i)

/-- Partial relative measure of the first `N` entries of `U` inside `Cyl w`. -/
noncomputable def relMeasure (U : PrefixTest) (w : Prefix) (N : Nat) : ℚ :=
  ∑ i ∈ Finset.range N, optCylRelMeasure (U i) w

/-- `relMeasure U [] N` equals `partialMeasure U N`. -/
@[simp] theorem relMeasure_nil (U : PrefixTest) (N : Nat) :
    relMeasure U [] N = partialMeasure U N := by
  unfold relMeasure partialMeasure
  refine Finset.sum_congr rfl fun i _ => ?_
  cases U i <;> simp [optCylRelMeasure, optCylMeasure]

/-- `relMeasure` is monotone in `N`. -/
theorem relMeasure_mono (U : PrefixTest) (w : Prefix) {N₁ N₂ : Nat} (h : N₁ ≤ N₂) :
    relMeasure U w N₁ ≤ relMeasure U w N₂ := by
  unfold relMeasure
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) ?_
  intro i _ _
  cases U i with
  | none => exact le_refl 0
  | some u => exact cylRelMeasure_nonneg u w

/-- `partialMeasure` is monotone in `N`. -/
theorem partialMeasure_mono (U : PrefixTest) {N₁ N₂ : Nat} (h : N₁ ≤ N₂) :
    partialMeasure U N₁ ≤ partialMeasure U N₂ := by
  simpa using relMeasure_mono U [] h

/-- `relMeasure` satisfies the exact binary-tree splitting identity. -/
theorem relMeasure_split (U : PrefixTest) (w : Prefix) (N : Nat) :
    relMeasure U (w ++ [false]) N + relMeasure U (w ++ [true]) N = 2 * relMeasure U w N := by
  unfold relMeasure
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases U i with
  | none => simp [optCylRelMeasure]
  | some u => exact cylRelMeasure_split u w

/-- **Constructive Cantor Bisection Lemma:**
If every finite partial relative measure of `U` inside `Cyl w` is at most `q < 1`, then at least
one of the two child cylinders `w ++ [false]` or `w ++ [true]` maintains the same bound `≤ q`. -/
theorem exists_child_relMeasure_le (U : PrefixTest) (w : Prefix) (q : ℚ)
    (h : ∀ N, relMeasure U w N ≤ q) :
    (∀ N, relMeasure U (w ++ [false]) N ≤ q) ∨ (∀ N, relMeasure U (w ++ [true]) N ≤ q) := by
  by_contra hboth
  push Not at hboth
  obtain ⟨⟨N₁, h1⟩, ⟨N₂, h2⟩⟩ := hboth
  let N := max N₁ N₂
  have h1' : q < relMeasure U (w ++ [false]) N :=
    lt_of_lt_of_le h1 (relMeasure_mono U _ (le_max_left _ _))
  have h2' : q < relMeasure U (w ++ [true]) N :=
    lt_of_lt_of_le h2 (relMeasure_mono U _ (le_max_right _ _))
  have hsp := relMeasure_split U w N
  have hle := h N
  linarith

/-- **Constructive Cantor Bisection Theorem:**
If an open cover `U` has partial measure `≤ q < 1` at every finite stage, there exists an infinite
sequence `R : Seq` strictly outside `InOpen U`. -/
theorem exists_seq_not_inOpen_of_measure_lt_one (U : PrefixTest) (q : ℚ) (hq : q < 1)
    (h : ∀ N, partialMeasure U N ≤ q) :
    ∃ R : Seq, ¬ InOpen U R := by
  have hstep : ∀ (w : Prefix), (∀ N, relMeasure U w N ≤ q) →
      ∃ b : Bool, ∀ N, relMeasure U (w ++ [b]) N ≤ q := by
    intro w hw
    rcases exists_child_relMeasure_le U w q hw with hF | hT
    · exact ⟨false, hF⟩
    · exact ⟨true, hT⟩
  let nextW : {w : Prefix // ∀ N, relMeasure U w N ≤ q} →
      {w : Prefix // ∀ N, relMeasure U w N ≤ q} :=
    fun ⟨w, hw⟩ =>
      let b := Classical.choose (hstep w hw)
      ⟨w ++ [b], Classical.choose_spec (hstep w hw)⟩
  let chain : Nat → {w : Prefix // ∀ N, relMeasure U w N ≤ q} :=
    Nat.rec ⟨[], fun N => by simpa using h N⟩ (fun _ cur => nextW cur)
  have hlen : ∀ n, (chain n).1.length = n := by
    intro n; induction n with
    | zero => rfl
    | succ n ih =>
      show ((chain n).1 ++ [_]).length = n + 1
      simp [ih]
  have hpref : ∀ n, (chain n).1 <+: (chain (n + 1)).1 := fun n => by
    show (chain n).1 <+: (chain n).1 ++ [_]
    exact List.prefix_append _ _
  have hpref_le : ∀ {m n}, m ≤ n → (chain m).1 <+: (chain n).1 := by
    intro m n hmn
    induction hmn with
    | refl => exact List.prefix_refl _
    | step _ ih => exact ih.trans (hpref _)
  let R : Seq := fun i => (chain (i + 1)).1.getD i false
  have hR_cyl : ∀ n, R ∈ Cyl (chain n).1 := by
    intro n i hi
    have hi' : i < n := by rwa [hlen n] at hi
    have hle : i + 1 ≤ n := hi'
    obtain ⟨t, ht⟩ := hpref_le hle
    have hli : i < (chain (i + 1)).1.length := by rw [hlen (i + 1)]; omega
    show (chain (i + 1)).1.getD i false = (chain n).1[i]'hi
    simp only [List.getD, List.getElem?_eq_getElem hli, Option.getD_some]
    have hget : (chain n).1[i]'hi = (chain (i + 1)).1[i]'hli := by
      have : (chain n).1[i]'hi = ((chain (i + 1)).1 ++ t)[i]'(ht ▸ hi) := by
        congr 1; exact ht.symm
      rw [this, List.getElem_append_left hli]
    exact hget.symm
  refine ⟨R, ?_⟩
  rintro ⟨k, u, hUk, hRu⟩
  have heq : u = (chain u.length).1 := by
    have h1 := (mem_cyl_iff_takeSeq R u).mp hRu
    have h2 := (mem_cyl_iff_takeSeq R (chain u.length).1).mp (hR_cyl u.length)
    rw [hlen u.length] at h2
    exact h1.symm.trans h2
  have hbound := (chain u.length).2 (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.mem_range.mpr (Nat.lt_succ_self k)
  have hsingle : optCylRelMeasure (U k) (chain u.length).1 ≤
      relMeasure U (chain u.length).1 (k + 1) := by
    unfold relMeasure
    refine Finset.single_le_sum (f := fun i => optCylRelMeasure (U i) (chain u.length).1)
      (fun i _ => ?_) hmem
    cases U i with
    | none => exact le_refl 0
    | some v => exact cylRelMeasure_nonneg v _
  have hone : optCylRelMeasure (U k) (chain u.length).1 = 1 := by
    rw [hUk, optCylRelMeasure, cylRelMeasure]
    have hp : u <+: (chain u.length).1 := heq ▸ List.prefix_refl u
    simp [hp]
  linarith

/-- Classical Cantor outer measure zero: for every `k : Nat`, there is a `PrefixTest` covering `S`
with every finite partial measure bounded by `2 ^ (-k)`. -/
def HasMeasureZero (S : Set Seq) : Prop :=
  ∀ k : Nat, ∃ U : PrefixTest,
    (∀ N : Nat, partialMeasure U N ≤ (1 : ℚ) / (2 ^ k : ℚ)) ∧
    ∀ A ∈ S, InOpen U A

/-- Full Cantor measure (`μ(𝒞) = 1`): the complement `𝒞ᶜ` has measure zero. -/
def HasFullMeasure (𝒞 : Set Seq) : Prop :=
  HasMeasureZero 𝒞ᶜ

/-- Monotonicity of `HasMeasureZero` under subset inclusion. -/
theorem hasMeasureZero_mono {S T : Set Seq} (hsub : S ⊆ T) (hT : HasMeasureZero T) :
    HasMeasureZero S := fun k => by
  obtain ⟨U, hU, hcov⟩ := hT k
  exact ⟨U, hU, fun A hA => hcov A (hsub hA)⟩

/-- Monotonicity of `HasFullMeasure` under superset inclusion. -/
theorem hasFullMeasure_mono {𝒞 𝒟 : Set Seq} (hsub : 𝒞 ⊆ 𝒟) (h𝒞 : HasFullMeasure 𝒞) :
    HasFullMeasure 𝒟 :=
  hasMeasureZero_mono (Set.compl_subset_compl.mpr hsub) h𝒞

/-- Interleaves a countable family `f : Nat → PrefixTest` into a single `PrefixTest` via
`Nat.unpair`. -/
def interleaveTests (f : Nat → PrefixTest) : PrefixTest :=
  fun n => f (Nat.unpair n).1 (Nat.unpair n).2

/-- Geometric tail bound: `∑ i ∈ range M, 1 / 2 ^ (k + i + 1) ≤ 1 / 2 ^ k`. -/
theorem sum_inv_two_pow_le (k M : Nat) :
    ∑ i ∈ Finset.range M, (1 : ℚ) / (2 ^ (k + i + 1) : ℚ) ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
  have h1 : ∀ M, ∑ i ∈ Finset.range M, (1 : ℚ) / (2 ^ (k + i + 1) : ℚ) =
      (1 : ℚ) / (2 ^ k : ℚ) - (1 : ℚ) / (2 ^ (k + M) : ℚ) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      have hne : (2 : ℚ) ^ (k + m) ≠ 0 := by positivity
      have hpow : (2 : ℚ) ^ (k + (m + 1)) = 2 * (2 : ℚ) ^ (k + m) := by
        have : k + (m + 1) = (k + m) + 1 := by omega
        rw [this, pow_succ]; ring
      have hpow2 : (2 : ℚ) ^ (k + m + 1) = 2 * (2 : ℚ) ^ (k + m) := by
        rw [pow_succ]; ring
      rw [hpow, hpow2]
      field_simp [hne]
      ring
  rw [h1 M]
  have hpos : (0 : ℚ) ≤ 1 / (2 ^ (k + M) : ℚ) := by positivity
  linarith

/-- Partial measure of an interleaved test family whose `e`-th slice is bounded by `2 ^ -(k+e+1)`. -/
theorem partialMeasure_interleave_le (f : Nat → PrefixTest) (k : Nat)
    (hf : ∀ e M, partialMeasure (f e) M ≤ (1 : ℚ) / (2 ^ (k + e + 1) : ℚ)) (N : Nat) :
    partialMeasure (interleaveTests f) N ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
  let E := N + 1
  have hsub : ∀ i ∈ Finset.range N,
      (Nat.unpair i).1 ∈ Finset.range E ∧ (Nat.unpair i).2 ∈ Finset.range E := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    have h1 : (Nat.unpair i).1 ≤ i := Nat.unpair_left_le i
    have h2 : (Nat.unpair i).2 ≤ i := Nat.unpair_right_le i
    exact ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  have hle : partialMeasure (interleaveTests f) N ≤
      ∑ e ∈ Finset.range E, partialMeasure (f e) E := by
    unfold partialMeasure interleaveTests
    have hprod : ∑ e ∈ Finset.range E, ∑ m ∈ Finset.range E, optCylMeasure (f e m) =
        ∑ p ∈ (Finset.range E) ×ˢ (Finset.range E), optCylMeasure (f p.1 p.2) := by
      rw [Finset.sum_product]
    rw [hprod]
    have hinj : Set.InjOn Nat.unpair (Finset.range N : Set Nat) :=
      fun a _ b _ h => by simpa [Nat.pair_unpair] using congrArg (fun p => Nat.pair p.1 p.2) h
    have himg : Finset.image Nat.unpair (Finset.range N) ⊆ (Finset.range E) ×ˢ (Finset.range E) := by
      intro p hp
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
      exact Finset.mem_product.mpr (hsub i hi)
    calc ∑ i ∈ Finset.range N, optCylMeasure (f (Nat.unpair i).1 (Nat.unpair i).2)
        = ∑ p ∈ Finset.image Nat.unpair (Finset.range N), optCylMeasure (f p.1 p.2) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ p ∈ (Finset.range E) ×ˢ (Finset.range E), optCylMeasure (f p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun p _ _ => optCylMeasure_nonneg _
  calc partialMeasure (interleaveTests f) N
      ≤ ∑ e ∈ Finset.range E, partialMeasure (f e) E := hle
    _ ≤ ∑ e ∈ Finset.range E, (1 : ℚ) / (2 ^ (k + e + 1) : ℚ) :=
        Finset.sum_le_sum fun e _ => hf e E
    _ ≤ (1 : ℚ) / (2 ^ k : ℚ) := sum_inv_two_pow_le k E

/-- `HasMeasureZero` is closed under countable unions. -/
theorem hasMeasureZero_iUnion {S : Nat → Set Seq} (hS : ∀ e, HasMeasureZero (S e)) :
    HasMeasureZero (⋃ e, S e) := by
  intro k
  choose U hUb hUcov using fun e => hS e (k + e + 1)
  refine ⟨interleaveTests U, partialMeasure_interleave_le U k hUb, ?_⟩
  intro A hA
  obtain ⟨e, he⟩ := Set.mem_iUnion.mp hA
  obtain ⟨m, w, hUm, hAw⟩ := hUcov e A he
  exact ⟨Nat.pair e m, w, by simp [interleaveTests, hUm], hAw⟩

/-- `HasMeasureZero` is closed under binary unions. -/
theorem hasMeasureZero_union {S T : Set Seq} (hS : HasMeasureZero S) (hT : HasMeasureZero T) :
    HasMeasureZero (S ∪ T) := by
  have hU : S ∪ T ⊆ ⋃ e : Nat, if e = 0 then S else T := by
    intro A hA
    rcases hA with h1 | h2
    · exact Set.mem_iUnion.mpr ⟨0, by simpa using h1⟩
    · exact Set.mem_iUnion.mpr ⟨1, by simpa using h2⟩
  refine hasMeasureZero_mono hU (hasMeasureZero_iUnion fun e => ?_)
  split_ifs
  · exact hS
  · exact hT

/-- No measure-zero set can cover all of Cantor space: every measure-zero set misses some sequence. -/
theorem exists_not_mem_of_hasMeasureZero {S : Set Seq} (hS : HasMeasureZero S) :
    ∃ R : Seq, R ∉ S := by
  obtain ⟨U, hUb, hUcov⟩ := hS 1
  have hq : (1 : ℚ) / (2 ^ 1 : ℚ) < 1 := by norm_num
  obtain ⟨R, hR⟩ := exists_seq_not_inOpen_of_measure_lt_one U ((1 : ℚ) / (2 ^ 1 : ℚ)) hq hUb
  exact ⟨R, fun hmem => hR (hUcov R hmem)⟩

/-- Every full-measure class intersects the complement of any measure-zero set. -/
theorem exists_mem_inter_of_hasFullMeasure {𝒞 Z : Set Seq}
    (h𝒞 : HasFullMeasure 𝒞) (hZ : HasMeasureZero Z) :
    ∃ R : Seq, R ∈ 𝒞 ∧ R ∉ Z := by
  obtain ⟨R, hR⟩ := exists_not_mem_of_hasMeasureZero (hasMeasureZero_union h𝒞 hZ)
  refine ⟨R, ?_, ?_⟩
  · by_contra hnot; exact hR (Or.inl hnot)
  · intro hmem; exact hR (Or.inr hmem)

/-- Finite list of all binary words of exact length `L`. -/
def allWordsOfLen : Nat → List Prefix
  | 0 => [[]]
  | n + 1 => (allWordsOfLen n).map (false :: ·) ++ (allWordsOfLen n).map (true :: ·)

/-- Every word in `allWordsOfLen L` has length `L`. -/
theorem mem_allWordsOfLen_iff (L : Nat) (w : Prefix) :
    w ∈ allWordsOfLen L ↔ w.length = L := by
  induction L generalizing w with
  | zero =>
    simp [allWordsOfLen, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [allWordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs ∈ allWordsOfLen n := (ih bs).mpr (by simpa using hlen)
        cases b
        · exact Or.inl ⟨bs, hbs, rfl⟩
        · exact Or.inr ⟨bs, hbs, rfl⟩

/-- `allWordsOfLen L` has no duplicates. -/
theorem allWordsOfLen_nodup (L : Nat) : (allWordsOfLen L).Nodup := by
  induction L with
  | zero => simp [allWordsOfLen]
  | succ n ih =>
    simp only [allWordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => List.cons.inj h |>.2),
      ih.map (fun _ _ h => List.cons.inj h |>.2), ?_⟩
    intro a ha b hb hab
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    simp at hab

/-- `allWordsOfLen L` has exact length `2 ^ L`. -/
@[simp] theorem allWordsOfLen_length (L : Nat) : (allWordsOfLen L).length = 2 ^ L := by
  induction L with
  | zero => rfl
  | succ n ih => simp [allWordsOfLen, ih, Nat.pow_succ]; omega

/-- Decidable check whether a finite list of prefixes contains a prefix of `w`. -/
def listCoversWord (ps : List Prefix) (w : Prefix) : Bool :=
  ps.any (fun p => decide (p <+: w))

/-- `listCoversWord ps w = true` iff some `p ∈ ps` is a prefix of `w`. -/
theorem listCoversWord_iff (ps : List Prefix) (w : Prefix) :
    listCoversWord ps w = true ↔ ∃ p ∈ ps, p <+: w := by
  simp [listCoversWord]

/-- Pairwise disjointness (prefix-freeness) of a `PrefixTest`. -/
def PairwiseDisjoint (V : PrefixTest) : Prop :=
  ∀ i j u v, V i = some u → V j = some v → i ≠ j → ¬ (u <+: v)

/-- Given a prefix `w` and previously enumerated prefixes `prev`, returns the disjoint finite list
of length-`max(|w|, maxLen prev)` extensions of `w` not already covered by `prev`. -/
def disjointExtensions (prev : List Prefix) (w : Prefix) : List Prefix :=
  let M := prev.foldl (fun acc u => max acc u.length) w.length
  (allWordsOfLen (M - w.length)).filterMap fun ext =>
    let v := w ++ ext
    if listCoversWord prev v then none else some v

/-- Auxiliary lemma: `foldl max` is at least its initial accumulator. -/
theorem foldl_max_ge_init (l : List Prefix) (a : Nat) :
    a ≤ l.foldl (fun acc u => max acc u.length) a := by
  induction l generalizing a with
  | nil => exact le_refl a
  | cons x xs ih =>
    exact le_trans (le_max_left a x.length) (ih (max a x.length))

/-- Auxiliary lemma: `foldl max` is at least the length of every member. -/
theorem foldl_max_ge_mem (l : List Prefix) (a : Nat) {u : Prefix} (hu : u ∈ l) :
    u.length ≤ l.foldl (fun acc v => max acc v.length) a := by
  induction l generalizing a with
  | nil => cases hu
  | cons x xs ih =>
    rcases List.mem_cons.mp hu with rfl | hmem
    · exact le_trans (le_max_right a u.length) (foldl_max_ge_init xs (max a u.length))
    · exact ih (max a x.length) hmem

/-- Every prefix in `disjointExtensions prev w` extends `w`, has exact target length `M`, and is
not covered by `prev`. -/
theorem mem_disjointExtensions_iff (prev : List Prefix) (w v : Prefix) :
    v ∈ disjointExtensions prev w ↔
      w <+: v ∧
      v.length = prev.foldl (fun acc u => max acc u.length) w.length ∧
      ∀ u ∈ prev, ¬ (u <+: v) := by
  set M := prev.foldl (fun acc u => max acc u.length) w.length
  have hMw : w.length ≤ M := foldl_max_ge_init prev w.length
  unfold disjointExtensions
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨ext, hext, hv⟩
    have hextL : ext.length = M - w.length := (mem_allWordsOfLen_iff _ _).mp hext
    cases hc : listCoversWord prev (w ++ ext)
    · simp only [hc, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hv
      subst hv
      refine ⟨List.prefix_append w ext, by simp [hextL]; omega, fun u hu hup => ?_⟩
      have htrue := (listCoversWord_iff prev (w ++ ext)).mpr ⟨u, hu, hup⟩
      rw [hc] at htrue; cases htrue
    · simp [hc] at hv
  · rintro ⟨⟨ext, rfl⟩, hlen, hnot⟩
    refine ⟨ext, (mem_allWordsOfLen_iff _ _).mpr (by simp at hlen; omega), ?_⟩
    have hcov : listCoversWord prev (w ++ ext) = false := by
      cases hc : listCoversWord prev (w ++ ext)
      · rfl
      · exfalso
        obtain ⟨u, hu, hup⟩ := (listCoversWord_iff prev _).mp hc
        exact hnot u hu hup
    simp [hcov]

/-- `disjointExtensions prev w` has no duplicates. -/
theorem disjointExtensions_nodup (prev : List Prefix) (w : Prefix) :
    (disjointExtensions prev w).Nodup := by
  unfold disjointExtensions
  set M := prev.foldl (fun acc u => max acc u.length) w.length
  have hnd := allWordsOfLen_nodup (M - w.length)
  refine List.Nodup.filterMap (f := fun ext =>
    if listCoversWord prev (w ++ ext) then none else some (w ++ ext)) ?_ hnd
  intro a b c ha hb
  cases hc1 : listCoversWord prev (w ++ a) <;> simp [hc1] at ha
  cases hc2 : listCoversWord prev (w ++ b) <;> simp [hc2] at hb
  exact List.append_cancel_left (ha.trans hb.symm)

/-- Prefix-free normalization of any `PrefixTest` `U`: at step `n = Nat.pair i j`, emits the
`j`-th uncovered disjoint extension of `U i` relative to `U 0 .. U (i-1)`. -/
def makePrefixFree (U : PrefixTest) : PrefixTest :=
  fun n =>
    let p := Nat.unpair n
    match U p.1 with
    | none => none
    | some w =>
      let prev := (List.range p.1).filterMap U
      (disjointExtensions prev w)[p.2]?

/-- `makePrefixFree U` generates the exact same open set as `U`. -/
theorem inOpen_makePrefixFree_iff (U : PrefixTest) (A : Seq) :
    InOpen (makePrefixFree U) A ↔ InOpen U A := by
  constructor
  · rintro ⟨n, v, hV, hAv⟩
    unfold makePrefixFree at hV
    dsimp only at hV
    cases hUi : U (Nat.unpair n).1 with
    | none => simp [hUi] at hV
    | some w =>
      rw [hUi] at hV
      dsimp only at hV
      have hvMem : v ∈ disjointExtensions ((List.range (Nat.unpair n).1).filterMap U) w :=
        List.mem_of_getElem? hV
      have hwu : w <+: v := ((mem_disjointExtensions_iff _ _ _).mp hvMem).1
      exact ⟨(Nat.unpair n).1, w, hUi, cyl_subset_of_prefix hwu hAv⟩
  · intro hU
    classical
    have hex : ∃ i, ∃ w, U i = some w ∧ A ∈ Cyl w := hU
    let i₀ := Nat.find hex
    have hi₀ : ∃ w, U i₀ = some w ∧ A ∈ Cyl w := Nat.find_spec hex
    obtain ⟨w, hUw, hAw⟩ := hi₀
    have hmin : ∀ k < i₀, ∀ u, U k = some u → A ∉ Cyl u := fun k hk u hUk hAu =>
      Nat.find_min hex hk ⟨u, hUk, hAu⟩
    let prev := (List.range i₀).filterMap U
    let M := prev.foldl (fun acc u => max acc u.length) w.length
    have hMw : w.length ≤ M := foldl_max_ge_init prev w.length
    let v := takeSeq A M
    have hAv : A ∈ Cyl v := mem_cyl_takeSeq A M
    have hwu : w <+: v := by
      have hA1 : A ∈ Cyl w := hAw
      have h1 := (cyl_inter_nonempty_iff w v).mp ⟨A, hA1, hAv⟩
      rcases h1 with hwv | hvw
      · exact hwv
      · have hlen := List.IsPrefix.length_le hvw
        have hvL : v.length = M := takeSeq_length A M
        have hEq : w.length = M := by omega
        obtain ⟨t, ht⟩ := hvw
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; simp [hvL] at this; omega)
        subst ht0; simp at ht; rw [ht]
    have hnotPrev : ∀ u ∈ prev, ¬ (u <+: v) := by
      intro u hu huv
      obtain ⟨k, hk, hUk⟩ := List.mem_filterMap.mp hu
      have hklt : k < i₀ := List.mem_range.mp hk
      exact hmin k hklt u hUk (cyl_subset_of_prefix huv hAv)
    have hvMem : v ∈ disjointExtensions prev w :=
      (mem_disjointExtensions_iff prev w v).mpr ⟨hwu, takeSeq_length A M, hnotPrev⟩
    obtain ⟨j, hj, hvEq⟩ := List.getElem_of_mem hvMem
    refine ⟨Nat.pair i₀ j, v, ?_, hAv⟩
    simp [makePrefixFree, hUw, prev, List.getElem?_eq_getElem hj, hvEq]

/-- `makePrefixFree U` is pairwise disjoint (prefix-free). -/
theorem makePrefixFree_pairwiseDisjoint (U : PrefixTest) : PairwiseDisjoint (makePrefixFree U) := by
  intro n₁ n₂ v₁ v₂ h1 h2 hne huv
  unfold makePrefixFree at h1 h2
  dsimp only at h1 h2
  generalize hi1 : (Nat.unpair n₁).1 = i₁ at h1 ⊢
  generalize hj1e : (Nat.unpair n₁).2 = j₁ at h1 ⊢
  generalize hi2 : (Nat.unpair n₂).1 = i₂ at h2 ⊢
  generalize hj2e : (Nat.unpair n₂).2 = j₂ at h2 ⊢
  cases hU1 : U i₁ with
  | none => simp [hU1] at h1
  | some w₁ =>
    cases hU2 : U i₂ with
    | none => simp [hU2] at h2
    | some w₂ =>
      rw [hU1] at h1
      rw [hU2] at h2
      dsimp only at h1 h2
      have hm1 := (mem_disjointExtensions_iff _ _ _).mp (List.mem_of_getElem? h1)
      have hm2 := (mem_disjointExtensions_iff _ _ _).mp (List.mem_of_getElem? h2)
      rcases lt_trichotomy i₁ i₂ with hlt | heq | hgt
      · have hw1_prev : w₁ ∈ (List.range i₂).filterMap U :=
          List.mem_filterMap.mpr ⟨i₁, List.mem_range.mpr hlt, hU1⟩
        exact hm2.2.2 w₁ hw1_prev (hm1.1.trans huv)
      · subst heq
        have hjne : j₁ ≠ j₂ := by
          intro hj
          apply hne
          have hp : Nat.unpair n₁ = Nat.unpair n₂ := Prod.ext (hi1.trans hi2.symm) (hj1e.trans (hj.trans hj2e.symm))
          have := congrArg (fun p => Nat.pair p.1 p.2) hp
          simpa [Nat.pair_unpair] using this
        have hlenEq : v₁.length = v₂.length := by
          rw [hm1.2.1, hm2.2.1]; rw [hU1] at hU2; cases hU2; rfl
        obtain ⟨t, ht⟩ := huv
        have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length ht; simp at this; omega)
        subst ht0; simp at ht; subst ht
        rw [hU1] at hU2; cases hU2
        have hnd := disjointExtensions_nodup ((List.range i₁).filterMap U) w₁
        have hj1 : j₁ < (disjointExtensions ((List.range i₁).filterMap U) w₁).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h1; cases h1
        have hj2 : j₂ < (disjointExtensions ((List.range i₁).filterMap U) w₁).length := by
          by_contra hge
          rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at h2; cases h2
        rw [List.getElem?_eq_getElem hj1] at h1
        rw [List.getElem?_eq_getElem hj2] at h2
        injection h1 with h1'; injection h2 with h2'
        exact hjne ((List.Nodup.getElem_inj_iff hnd).mp (h1'.trans h2'.symm))
      · have hw2_prev : w₂ ∈ (List.range i₁).filterMap U :=
          List.mem_filterMap.mpr ⟨i₂, List.mem_range.mpr hgt, hU2⟩
        have hlen_w2 : w₂.length ≤ v₁.length := by
          rw [hm1.2.1]
          exact foldl_max_ge_mem _ _ hw2_prev
        have hA : ofPrefix v₂ ∈ Cyl v₁ ∧ ofPrefix v₂ ∈ Cyl w₂ :=
          ⟨cyl_subset_of_prefix huv (ofPrefix_mem_cyl v₂),
           cyl_subset_of_prefix hm2.1 (ofPrefix_mem_cyl v₂)⟩
        rcases (cyl_inter_nonempty_iff w₂ v₁).mp ⟨ofPrefix v₂, hA.2, hA.1⟩ with hw2v1 | hv1w2
        · exact hm1.2.2 w₂ hw2_prev hw2v1
        · obtain ⟨t, ht⟩ := hv1w2
          have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by
            have := congrArg List.length ht; simp at this; omega)
          subst ht0; simp at ht
          exact hm1.2.2 w₂ hw2_prev (ht ▸ List.prefix_refl _)

/-! ## Section 2: Martin-Löf Tests, Universal Test & `IsRandomOracle` -/

/-- A Martin-Löf test: a level-indexed family of open prefix covers whose `k`-th level has
partial measure at most `2 ^ (-k)` at every finite stage. -/
structure MartinLofTest where
  -- The `k`-th open cover enumerator.
  cover : Nat → PrefixTest
  -- Constructive dyadic measure bound `μ(U_k) ≤ 2 ^ (-k)`.
  bound : ∀ k N : Nat, partialMeasure (cover k) N ≤ (1 : ℚ) / (2 ^ k : ℚ)

/-- A sequence `A` fails a Martin-Löf test `T` if `A` lies in every level `T.cover k`. -/
def FailsTest (T : MartinLofTest) (A : Seq) : Prop :=
  ∀ k : Nat, InOpen (T.cover k) A

/-- A sequence `A` passes a Martin-Löf test `T` if `A` avoids at least one level `T.cover k`. -/
def PassesTest (T : MartinLofTest) (A : Seq) : Prop :=
  ¬ FailsTest T A

/-- Encodes `Option Prefix` bijectively into `Nat`: `none ↦ 0`, `some w ↦ wordToNat w + 1`. -/
def encodeOptPrefix : Option Prefix → Nat
  | none => 0
  | some w => wordToNat w + 1

/-- Inverse of `encodeOptPrefix`. -/
def decodeOptPrefix : Nat → Option Prefix
  | 0 => none
  | m + 1 => some (natToWord m)

/-- `decodeOptPrefix` is a left inverse of `encodeOptPrefix`. -/
@[simp] theorem decodeOptPrefix_encodeOptPrefix (o : Option Prefix) :
    decodeOptPrefix (encodeOptPrefix o) = o := by
  cases o with
  | none => rfl
  | some w => simp [encodeOptPrefix, decodeOptPrefix, natToWord_wordToNat]

/-- `encodeOptPrefix` is a left inverse of `decodeOptPrefix`. -/
@[simp] theorem encodeOptPrefix_decodeOptPrefix (m : Nat) :
    encodeOptPrefix (decodeOptPrefix m) = m := by
  cases m with
  | zero => rfl
  | succ k => simp [encodeOptPrefix, decodeOptPrefix, wordToNat_natToWord]

/-- A `PrefixTest` is computable if its integer encoding is realized by a total `Nat.Partrec.Code`. -/
def IsComputablePrefixTest (U : PrefixTest) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ n : Nat, c.eval n = Part.some (encodeOptPrefix (U n))

/-- A `MartinLofTest` is computable if its level-step enumerator is realized by a total
`Nat.Partrec.Code`. -/
def IsComputableMLTest (T : MartinLofTest) : Prop :=
  ∃ c : Nat.Partrec.Code, ∀ k n : Nat,
    c.eval (Nat.pair k n) = Part.some (encodeOptPrefix (T.cover k n))

/-- Effective (Martin-Löf) measure zero: `S` is covered by the null set of a computable
Martin-Löf test. -/
def EffectiveMeasureZero (S : Set Seq) : Prop :=
  ∃ T : MartinLofTest, IsComputableMLTest T ∧ ∀ A ∈ S, FailsTest T A

/-- Every effectively measure-zero set has classical Cantor measure zero. -/
theorem effectiveMeasureZero_implies_hasMeasureZero {S : Set Seq} (h : EffectiveMeasureZero S) :
    HasMeasureZero S := by
  obtain ⟨T, _, hcov⟩ := h
  intro k
  exact ⟨T.cover k, T.bound k, fun A hA => hcov A hA k⟩

/-- Algorithmic (Martin-Löf) randomness: `R` passes every computable Martin-Löf test. -/
def IsRandomOracle (R : Seq) : Prop :=
  ∀ T : MartinLofTest, IsComputableMLTest T → PassesTest T R

/-- Raw single-step emission of `c` at `(k, n)` decoding `n = Nat.pair s i`, emitting only at the
first step `s` where `c.evaln s (Nat.pair k i)` halts. -/
def rawCodeEmit (c : Nat.Partrec.Code) (k n : Nat) : Option Prefix :=
  let p := Nat.unpair n
  let s := p.1
  let i := p.2
  match c.evaln s (Nat.pair k i) with
  | none => none
  | some v =>
    if s = 0 then decodeOptPrefix v
    else
      match c.evaln (s - 1) (Nat.pair k i) with
      | none => decodeOptPrefix v
      | some _ => none

/-- Runtime-capped state step: maintains `(runningMeasure, lastEmission)` up to step `n`,
enforcing the exact Martin-Löf bound `runningMeasure ≤ 1 / 2 ^ k` for EVERY code `c`. -/
def cappedEmitState (c : Nat.Partrec.Code) (k : Nat) : Nat → ℚ × Option Prefix
  | 0 =>
    let cand := rawCodeEmit c k 0
    if optCylMeasure cand ≤ (1 : ℚ) / (2 ^ k : ℚ) then (optCylMeasure cand, cand)
    else (0, none)
  | n + 1 =>
    let prev := (cappedEmitState c k n).1
    let cand := rawCodeEmit c k (n + 1)
    if prev + optCylMeasure cand ≤ (1 : ℚ) / (2 ^ k : ℚ) then
      (prev + optCylMeasure cand, cand)
    else (prev, none)

/-- Runtime-capped prefix enumerator for arbitrary `c : Nat.Partrec.Code` at level `k`. -/
def cappedEmit (c : Nat.Partrec.Code) (k : Nat) : PrefixTest :=
  fun n => (cappedEmitState c k n).2

/-- Invariant: `(cappedEmitState c k n).1` equals `partialMeasure (cappedEmit c k) (n + 1)` and
never exceeds `1 / 2 ^ k`. -/
theorem cappedEmitState_spec (c : Nat.Partrec.Code) (k n : Nat) :
    (cappedEmitState c k n).1 = partialMeasure (cappedEmit c k) (n + 1) ∧
    (cappedEmitState c k n).1 ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
  induction n with
  | zero =>
    simp only [Nat.zero_add, cappedEmit, partialMeasure, Finset.sum_range_one, cappedEmitState]
    split_ifs with h
    · exact ⟨rfl, h⟩
    · exact ⟨by simp [optCylMeasure], by positivity⟩
  | succ n ih =>
    rcases ih with ⟨hsum, hle⟩
    simp only [cappedEmit, partialMeasure, Finset.sum_range_succ, cappedEmitState] at hsum ⊢
    split_ifs with h
    · exact ⟨by simp [hsum], h⟩
    · exact ⟨by simp [hsum, optCylMeasure], hle⟩

/-- For EVERY `c : Nat.Partrec.Code`, `cappedEmit c k` satisfies the Martin-Löf measure bound. -/
theorem cappedEmit_bound (c : Nat.Partrec.Code) (k N : Nat) :
    partialMeasure (cappedEmit c k) N ≤ (1 : ℚ) / (2 ^ k : ℚ) := by
  cases N with
  | zero => unfold partialMeasure; simp
  | succ n =>
    have h := cappedEmitState_spec c k n
    rw [← h.1]; exact h.2

/-- Faithfulness: if `c` realizes a valid `MartinLofTest` `T`, then `cappedEmit c k` emits every
prefix of `T.cover k` without ever hitting the cap. -/
theorem cappedEmit_faithful (T : MartinLofTest) (c : Nat.Partrec.Code)
    (hc : ∀ k i, c.eval (Nat.pair k i) = Part.some (encodeOptPrefix (T.cover k i)))
    (k : Nat) (A : Seq) (hA : InOpen (T.cover k) A) :
    InOpen (cappedEmit c k) A := by
  have hraw_eq : ∀ n, rawCodeEmit c k n = none ∨
      rawCodeEmit c k n = T.cover k (Nat.unpair n).2 := by
    intro n
    unfold rawCodeEmit
    dsimp only
    cases he : c.evaln (Nat.unpair n).1 (Nat.pair k (Nat.unpair n).2) with
    | none => left; rfl
    | some v =>
      have hv : v = encodeOptPrefix (T.cover k (Nat.unpair n).2) := by
        have hmem := Nat.Partrec.Code.evaln_sound he
        rw [hc k (Nat.unpair n).2] at hmem
        exact Part.mem_some_iff.mp hmem
      subst hv
      dsimp only
      split_ifs
      · right; simp
      · cases c.evaln ((Nat.unpair n).1 - 1) (Nat.pair k (Nat.unpair n).2)
        · right; simp
        · left; rfl
  have hraw_unique : ∀ n₁ n₂,
      rawCodeEmit c k n₁ ≠ none → rawCodeEmit c k n₂ ≠ none →
      (Nat.unpair n₁).2 = (Nat.unpair n₂).2 → n₁ = n₂ := by
    intro n₁ n₂ h1 h2 hi
    have hsEq : (Nat.unpair n₁).1 = (Nat.unpair n₂).1 := by
      rcases lt_trichotomy (Nat.unpair n₁).1 (Nat.unpair n₂).1 with hlt | heq | hgt
      · exfalso
        unfold rawCodeEmit at h1 h2
        dsimp only at h1 h2
        rw [← hi] at h2
        cases he1 : c.evaln (Nat.unpair n₁).1 (Nat.pair k (Nat.unpair n₁).2) with
        | none => simp [he1] at h1
        | some v =>
          have hs2pos : (Nat.unpair n₂).1 ≠ 0 := by omega
          have hle : (Nat.unpair n₁).1 ≤ (Nat.unpair n₂).1 - 1 := by omega
          have hmon : c.evaln ((Nat.unpair n₂).1 - 1) (Nat.pair k (Nat.unpair n₁).2) = some v :=
            Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hle (Option.mem_def.mpr he1))
          cases he2 : c.evaln (Nat.unpair n₂).1 (Nat.pair k (Nat.unpair n₁).2) with
          | none => simp [he2] at h2
          | some _ => simp [he2, hs2pos, hmon] at h2
      · exact heq
      · exfalso
        unfold rawCodeEmit at h1 h2
        dsimp only at h1 h2
        rw [← hi] at h2
        cases he2 : c.evaln (Nat.unpair n₂).1 (Nat.pair k (Nat.unpair n₁).2) with
        | none => simp [he2] at h2
        | some v =>
          have hs1pos : (Nat.unpair n₁).1 ≠ 0 := by omega
          have hle : (Nat.unpair n₂).1 ≤ (Nat.unpair n₁).1 - 1 := by omega
          have hmon : c.evaln ((Nat.unpair n₁).1 - 1) (Nat.pair k (Nat.unpair n₁).2) = some v :=
            Option.mem_def.mp (Nat.Partrec.Code.evaln_mono hle (Option.mem_def.mpr he2))
          cases he1 : c.evaln (Nat.unpair n₁).1 (Nat.pair k (Nat.unpair n₁).2) with
          | none => simp [he1] at h1
          | some _ => simp [he1, hs1pos, hmon] at h1
    have hp : Nat.unpair n₁ = Nat.unpair n₂ := Prod.ext hsEq hi
    have := congrArg (fun p => Nat.pair p.1 p.2) hp
    simpa [Nat.pair_unpair] using this
  have hraw_sum : ∀ N, ∑ n ∈ Finset.range N, optCylMeasure (rawCodeEmit c k n) ≤
      (1 : ℚ) / (2 ^ k : ℚ) := by
    intro N
    let S := (Finset.range N).filter (fun n => rawCodeEmit c k n ≠ none)
    have hsumS : ∑ n ∈ Finset.range N, optCylMeasure (rawCodeEmit c k n) =
        ∑ n ∈ S, optCylMeasure (T.cover k (Nat.unpair n).2) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range N) (fun n => rawCodeEmit c k n ≠ none)]
      have hzero : ∑ n ∈ (Finset.range N).filter (fun n => ¬ rawCodeEmit c k n ≠ none),
          optCylMeasure (rawCodeEmit c k n) = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hnone : rawCodeEmit c k n = none := not_not.mp (Finset.mem_filter.mp hn).2
        simp [hnone, optCylMeasure]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun n hn => ?_
      have hne : rawCodeEmit c k n ≠ none := (Finset.mem_filter.mp hn).2
      rcases hraw_eq n with hnone | heq
      · exact absurd hnone hne
      · rw [heq]
    rw [hsumS]
    have hinj : Set.InjOn (fun n => (Nat.unpair n).2) (S : Set Nat) := fun a ha b hb hab =>
      hraw_unique a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2 hab
    have himg : Finset.image (fun n => (Nat.unpair n).2) S ⊆ Finset.range (N + 1) := by
      intro i hi
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hi
      have hn' : n < N := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have hle : (Nat.unpair n).2 ≤ n := Nat.unpair_right_le n
      exact Finset.mem_range.mpr (by omega)
    calc ∑ n ∈ S, optCylMeasure (T.cover k (Nat.unpair n).2)
        = ∑ i ∈ Finset.image (fun n => (Nat.unpair n).2) S, optCylMeasure (T.cover k i) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ i ∈ Finset.range (N + 1), optCylMeasure (T.cover k i) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => optCylMeasure_nonneg _
      _ ≤ (1 : ℚ) / (2 ^ k : ℚ) := T.bound k (N + 1)
  have hnocap : ∀ n, cappedEmit c k n = rawCodeEmit c k n := by
    intro n
    have hle_all : ∀ m, (cappedEmitState c k m).1 =
        ∑ j ∈ Finset.range (m + 1), optCylMeasure (rawCodeEmit c k j) ∧
        cappedEmit c k m = rawCodeEmit c k m := by
      intro m; induction m with
      | zero =>
        have h0 := hraw_sum 1
        simp only [Finset.sum_range_one] at h0
        simp only [Nat.zero_add, Finset.sum_range_one, cappedEmit, cappedEmitState, h0, ↓reduceIte,
          and_self]
      | succ m ih =>
        have hstep := hraw_sum (m + 2)
        rw [Finset.sum_range_succ, ← ih.1] at hstep
        simp only [cappedEmit, cappedEmitState, hstep, ↓reduceIte]
        exact ⟨by rw [Finset.sum_range_succ, ih.1], trivial⟩
    exact (hle_all n).2
  obtain ⟨i, w, hTi, hAw⟩ := hA
  have hmem : encodeOptPrefix (some w) ∈ c.eval (Nat.pair k i) := by
    rw [hc k i, hTi]; exact Part.mem_some _
  have hexS : ∃ s, c.evaln s (Nat.pair k i) = some (encodeOptPrefix (some w)) :=
    Nat.Partrec.Code.evaln_complete.mp hmem
  let s₀ := Nat.find hexS
  have hs₀ : c.evaln s₀ (Nat.pair k i) = some (encodeOptPrefix (some w)) := Nat.find_spec hexS
  have hraw_some : rawCodeEmit c k (Nat.pair s₀ i) = some w := by
    unfold rawCodeEmit
    simp only [Nat.unpair_pair, hs₀]
    by_cases h0 : s₀ = 0
    · simp [h0]
    · have hprev : c.evaln (s₀ - 1) (Nat.pair k i) = none := by
        cases hp : c.evaln (s₀ - 1) (Nat.pair k i) with
        | none => rfl
        | some v =>
          have hv : v = encodeOptPrefix (some w) := by
            have h1 := Nat.Partrec.Code.evaln_sound hp
            rw [hc k i, hTi] at h1
            exact Part.mem_some_iff.mp h1
          subst hv
          exact absurd hp (Nat.find_min hexS (by omega))
      simp [h0, hprev]
  exact ⟨Nat.pair s₀ i, w, by rw [hnocap, hraw_some], hAw⟩

/-- Explicit universal Martin-Löf test enumerating all `Nat.Partrec.Code` via `ofNatCode` with
runtime measure capping `cappedEmit`. -/
def univMLTest : MartinLofTest where
  cover := fun k => interleaveTests (fun e => cappedEmit (Nat.Partrec.Code.ofNatCode e) (k + e + 1))
  bound := fun k N =>
    partialMeasure_interleave_le
      (fun e => cappedEmit (Nat.Partrec.Code.ofNatCode e) (k + e + 1)) k
      (fun e M => cappedEmit_bound _ (k + e + 1) M) N

/-- Passing `univMLTest` implies passing every computable Martin-Löf test (`IsRandomOracle`). -/
theorem passes_univMLTest_implies_random {R : Seq} (hR : PassesTest univMLTest R) :
    IsRandomOracle R := by
  intro T ⟨c, hc⟩ hfail
  apply hR
  intro k
  let e := Encodable.encode c
  have hof : Nat.Partrec.Code.ofNatCode e = c := by
    rw [← Nat.Partrec.Code.ofNatCode_eq]
    exact Denumerable.ofNat_encode c
  have hcap : InOpen (cappedEmit c (k + e + 1)) R :=
    cappedEmit_faithful T c hc (k + e + 1) R (hfail (k + e + 1))
  obtain ⟨m, w, hcm, hRw⟩ := hcap
  refine ⟨Nat.pair e m, w, ?_, hRw⟩
  simp [univMLTest, interleaveTests, hof, hcm]

/-- The set of non-random oracles has classical Cantor measure zero (`μ(RAND) = 1`). -/
theorem hasMeasureZero_nonRandom : HasMeasureZero {R : Seq | ¬ IsRandomOracle R} := by
  intro k
  refine ⟨univMLTest.cover k, univMLTest.bound k, fun R hR => ?_⟩
  have hfail : FailsTest univMLTest R := by
    by_contra hpass
    exact hR (passes_univMLTest_implies_random hpass)
  exact hfail k

/-- `RAND` has full Cantor measure (`μ(RAND) = 1`). -/
theorem hasFullMeasure_random : HasFullMeasure {R : Seq | IsRandomOracle R} := by
  have hEq : ({R : Seq | IsRandomOracle R})ᶜ = {R : Seq | ¬ IsRandomOracle R} := rfl
  unfold HasFullMeasure; rw [hEq]
  exact hasMeasureZero_nonRandom

/-- **Existence of Algorithmically Random Oracles:** there exists `R : Seq` with
`IsRandomOracle R`. -/
theorem exists_random_oracle : ∃ R : Seq, IsRandomOracle R := by
  obtain ⟨R, hR⟩ := exists_not_mem_of_hasMeasureZero hasMeasureZero_nonRandom
  exact ⟨R, not_not.mp hR⟩

/-! ### Finite Variations and Prefix Shifts -/

/-- Two sequences differ on finitely many positions (`FiniteDiff A B`). -/
def FiniteDiff (A B : Seq) : Prop :=
  ∃ N : Nat, ∀ i ≥ N, A i = B i

/-- Bit-flip patch flipping precisely the coordinates in a finite set `F : Finset Nat`. -/
def xorPatch (F : Finset Nat) (A : Seq) : Seq :=
  fun i => if i ∈ F then !(A i) else A i

/-- `xorPatch F` is an involution. -/
@[simp] theorem xorPatch_xorPatch (F : Finset Nat) (A : Seq) :
    xorPatch F (xorPatch F A) = A := by
  funext i; unfold xorPatch; split_ifs <;> simp

/-- `xorPatch F A` always differs from `A` on finitely many positions. -/
theorem finiteDiff_xorPatch (F : Finset Nat) (A : Seq) : FiniteDiff A (xorPatch F A) := by
  refine ⟨F.sup id + 1, fun i hi => ?_⟩
  have hnot : i ∉ F := fun hmem => by
    have hle : i ≤ F.sup id := Finset.le_sup (f := id) hmem
    omega
  simp [xorPatch, hnot]

/-- `FiniteDiff A B` holds iff `B = xorPatch F A` for some finite set `F`. -/
theorem finiteDiff_iff_exists_xorPatch (A B : Seq) :
    FiniteDiff A B ↔ ∃ F : Finset Nat, B = xorPatch F A := by
  constructor
  · rintro ⟨N, hN⟩
    refine ⟨(Finset.range N).filter (fun i => A i ≠ B i), ?_⟩
    funext i
    unfold xorPatch
    by_cases hi : i < N
    · simp only [Finset.mem_filter, Finset.mem_range, hi, true_and]
      by_cases hEq : A i = B i
      · simp [hEq]
      · cases hAi : A i <;> cases hBi : B i <;> simp_all
    · have hge : N ≤ i := Nat.le_of_not_lt hi
      have hnot : i ∉ (Finset.range N).filter (fun j => A j ≠ B j) := fun hm =>
        hi (Finset.mem_range.mp (Finset.mem_filter.mp hm).1)
      simp [hnot, hN i hge]
  · rintro ⟨F, rfl⟩
    exact finiteDiff_xorPatch F A

/-- Applies the bit-flip set `F` to a finite prefix `w`, preserving exact length. -/
def patchPrefix (F : Finset Nat) (w : Prefix) : Prefix :=
  w.mapIdx (fun i b => if i ∈ F then !b else b)

/-- `patchPrefix F` preserves prefix length. -/
@[simp] theorem patchPrefix_length (F : Finset Nat) (w : Prefix) :
    (patchPrefix F w).length = w.length := by
  simp [patchPrefix]

/-- `patchPrefix F` preserves exact cylinder measure. -/
@[simp] theorem cylMeasure_patchPrefix (F : Finset Nat) (w : Prefix) :
    cylMeasure (patchPrefix F w) = cylMeasure w := by
  simp [cylMeasure]

/-- `xorPatch F A ∈ Cyl (patchPrefix F w) ↔ A ∈ Cyl w`. -/
theorem xorPatch_mem_cyl_iff (F : Finset Nat) (A : Seq) (w : Prefix) :
    xorPatch F A ∈ Cyl (patchPrefix F w) ↔ A ∈ Cyl w := by
  constructor
  · intro h i hi
    have hi' : i < (patchPrefix F w).length := by simpa using hi
    have h1 := h i hi'
    simp only [xorPatch, patchPrefix, List.getElem_mapIdx] at h1
    split_ifs at h1
    · exact Bool.not_inj h1
    · exact h1
  · intro h i hi
    have hi' : i < w.length := by simpa using hi
    simp only [xorPatch, patchPrefix, List.getElem_mapIdx, h i hi']

/-- Patches a `MartinLofTest` by flipping bit positions in `F`. -/
def patchMLTest (F : Finset Nat) (T : MartinLofTest) : MartinLofTest where
  cover := fun k n => (T.cover k n).map (patchPrefix F)
  bound := fun k N => by
    have hEq : partialMeasure (fun n => (T.cover k n).map (patchPrefix F)) N =
        partialMeasure (T.cover k) N := by
      unfold partialMeasure
      refine Finset.sum_congr rfl fun i _ => ?_
      cases hTi : T.cover k i <;> simp [hTi, optCylMeasure]
    rw [hEq]; exact T.bound k N

/-- Overwrites the first `|p|` coordinates of `A` with prefix `p`. -/
def patchPrefixTo (p : Prefix) (A : Seq) : Seq :=
  fun i => if hi : i < p.length then p[i] else A i

/-- `patchPrefixTo p A` always belongs to `Cyl p`. -/
theorem patchPrefixTo_mem_cyl (p : Prefix) (A : Seq) : patchPrefixTo p A ∈ Cyl p := by
  intro i hi; simp [patchPrefixTo, hi]

/-- `patchPrefixTo p A` differs from `A` only on indices `< p.length`. -/
theorem finiteDiff_patchPrefixTo (p : Prefix) (A : Seq) : FiniteDiff A (patchPrefixTo p A) := by
  refine ⟨p.length, fun i hi => ?_⟩
  have hlt : ¬ i < p.length := Nat.not_lt.mpr hi
  simp [patchPrefixTo, hlt]

/-- Tail shift of an infinite sequence by `m` coordinates. -/
def shiftSeq (m : Nat) (A : Seq) : Seq :=
  fun i => A (m + i)

/-- Closure of an oracle class under finite variations (`FiniteDiff`). -/
def ClosedUnderFiniteVariations (𝒞 : Set Seq) : Prop :=
  ∀ A B : Seq, FiniteDiff A B → (A ∈ 𝒞 ↔ B ∈ 𝒞)

/-- Closure of an oracle class under tail shifts (`shiftSeq m`). -/
def ClosedUnderPrefixShifts (𝒞 : Set Seq) : Prop :=
  ∀ (m : Nat) (A : Seq), shiftSeq m A ∈ 𝒞 → A ∈ 𝒞

/-! ### `Primrec` Infrastructure for Words, Encodings & Patches -/

/-- `Primrec` for `wordToNat`. -/
theorem primrec_wordToNat : Primrec wordToNat := by
  have haux : Primrec (fun w : Word =>
      List.foldr (fun b acc => 2 * acc + if b = true then 2 else 1) 0 w) := by
    refine Primrec.list_foldr (α := Word) (β := Bool) (σ := Nat)
      (f := id) (g := fun _ => 0)
      (h := fun _ bs => 2 * bs.2 + if bs.1 = true then 2 else 1)
      Primrec.id (Primrec.const 0) ?_
    have h1 : Primrec (fun p : Word × Bool × Nat => 2 * p.2.2) :=
      Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.snd)
    have h2 : Primrec (fun p : Word × Bool × Nat => if p.2.1 = true then (2 : Nat) else 1) :=
      Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
        (Primrec.const 2) (Primrec.const 1)
    exact Primrec.nat_add.comp h1 h2
  have heq : ∀ w, List.foldr (fun b acc => 2 * acc + if b = true then 2 else 1) 0 w = wordToNat w := by
    intro w; induction w with
    | nil => rfl
    | cons b bs ih => simp [List.foldr, wordToNat, ih]
  simpa [funext heq] using haux

/-- `Primrec` for `natToWord`. -/
theorem primrec_natToWord : Primrec natToWord := by
  have hstep : Primrec₂ (fun (_ : Unit) (l : List Word) =>
      match l.length with
      | 0 => some ([] : Word)
      | m + 1 => (l[m / 2]?).map (fun w => decide (m % 2 = 1) :: w)) := by
    refine Primrec₂.mk ?_
    have hlen : Primrec (fun p : Unit × List Word => p.2.length) :=
      Primrec.list_length.comp Primrec.snd
    have hpred : PrimrecPred (fun p : Unit × List Word => p.2.length = 0) :=
      Primrec.eq.comp hlen (Primrec.const 0)
    have hm : Primrec (fun p : Unit × List Word => p.2.length - 1) :=
      Primrec.nat_sub.comp hlen (Primrec.const 1)
    have hbit : Primrec (fun p : Unit × List Word => decide ((p.2.length - 1) % 2 = 1)) :=
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp hm (Primrec.const 2)) (Primrec.const 1))
        (Primrec.const true) (Primrec.const false)).of_eq fun p => by
        by_cases h : (p.2.length - 1) % 2 = 1 <;> simp [h]
    have hget : Primrec (fun p : Unit × List Word => p.2[(p.2.length - 1) / 2]?) :=
      Primrec.list_getElem?.comp Primrec.snd (Primrec.nat_div.comp hm (Primrec.const 2))
    have hmap : Primrec (fun p : Unit × List Word =>
        (p.2[(p.2.length - 1) / 2]?).map (fun w => decide ((p.2.length - 1) % 2 = 1) :: w)) :=
      Primrec.option_map hget (Primrec.list_cons.comp (hbit.comp Primrec.fst) Primrec.snd)
    refine (Primrec.ite hpred (Primrec.const (some ([] : Word))) hmap).of_eq fun p => ?_
    rcases p with ⟨u, l⟩
    cases h : l.length with
    | zero => simp
    | succ m => simp
  have hrec : Primrec₂ (fun (_ : Unit) (n : Nat) => natToWord n) := by
    refine Primrec.nat_strong_rec (fun (_ : Unit) (n : Nat) => natToWord n) hstep ?_
    intro _ n
    simp only [List.length_map, List.length_range]
    cases n with
    | zero => simp [natToWord]
    | succ m =>
      have hlt : m / 2 < m + 1 := Nat.lt_succ_of_le (Nat.div_le_self m 2)
      simp [hlt, natToWord]
  exact hrec.comp (Primrec.const ()) Primrec.id

/-- `Primrec` for `encodeOptPrefix`. -/
theorem primrec_encodeOptPrefix : Primrec encodeOptPrefix := by
  refine (Primrec.option_casesOn Primrec.id (Primrec.const 0)
    (Primrec₂.mk (f := fun (_ : Option Prefix) (w : Prefix) => (wordToNat w).succ)
      (Primrec.succ.comp (primrec_wordToNat.comp Primrec.snd)))).of_eq fun o => ?_
  cases o <;> rfl

/-- `Primrec` for `decodeOptPrefix`. -/
theorem primrec_decodeOptPrefix : Primrec decodeOptPrefix := by
  have h0 : PrimrecPred (fun n : Nat => n = 0) :=
    Primrec.eq.comp Primrec.id (Primrec.const 0)
  refine (Primrec.ite h0 (Primrec.const none)
    (Primrec.option_some.comp (primrec_natToWord.comp
      (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))))).of_eq fun n => ?_
  cases n <;> simp [decodeOptPrefix]

/-- `Primrec` for `patchPrefix F` for any fixed finite set `F : Finset Nat`. -/
theorem primrec_patchPrefix (F : Finset Nat) : Primrec (patchPrefix F) := by
  let flist : List Nat := F.toList
  have hmemF : PrimrecPred (fun i : Nat => i ∈ flist) := by
    have hlt : PrimrecPred (fun i : Nat => flist.idxOf i < flist.length) :=
      Primrec.nat_lt.comp (Primrec.list_idxOf₁ flist) (Primrec.const flist.length)
    exact hlt.of_eq fun i => List.idxOf_lt_length_iff
  have hlen : Primrec (fun w : Prefix => List.range w.length) :=
    Primrec.list_range.comp Primrec.list_length
  have hmap : Primrec (fun w : Prefix =>
      (List.range w.length).map (fun i =>
        if i ∈ flist then !(w.getD i false) else w.getD i false)) := by
    refine Primrec.list_map hlen ?_
    have hget : Primrec (fun p : Prefix × Nat => p.1.getD p.2 false) :=
      Primrec.list_getD false
    exact Primrec.ite (hmemF.comp Primrec.snd)
      ((Primrec.dom_bool Bool.not).comp hget) hget
  refine hmap.of_eq fun w => ?_
  apply List.ext_getElem (by simp)
  intro i h1 h2
  have hi : i < w.length := by simpa using h2
  simp only [List.getElem_map, List.getElem_range, List.getD, List.getElem?_eq_getElem hi,
    Option.getD_some, patchPrefix, List.getElem_mapIdx, flist, Finset.mem_toList]

/-- `Computable` functions on `Nat` are realized by a total `Nat.Partrec.Code`. -/
theorem exists_code_of_computable {f : Nat → Nat} (hf : Computable f) :
    ∃ c : Nat.Partrec.Code, ∀ n : Nat, c.eval n = Part.some (f n) := by
  obtain ⟨c, hc⟩ := Nat.Partrec.Code.exists_code.mp hf.partrec
  exact ⟨c, fun n => by simpa using congrFun hc n⟩

/-- Helper: a `MartinLofTest` whose `cover` is `Computable₂` satisfies `IsComputableMLTest`. -/
theorem isComputableMLTest_of_computable (T : MartinLofTest)
    (h : Computable (fun p : Nat => encodeOptPrefix (T.cover (Nat.unpair p).1 (Nat.unpair p).2))) :
    IsComputableMLTest T := by
  obtain ⟨c, hc⟩ := exists_code_of_computable h
  exact ⟨c, fun k n => by simpa [Nat.unpair_pair] using hc (Nat.pair k n)⟩

/-- Helper: a `PrefixTest` whose `encodeOptPrefix ∘ U` is `Computable` satisfies
`IsComputablePrefixTest`. -/
theorem isComputablePrefixTest_of_computable (U : PrefixTest)
    (h : Computable (fun n : Nat => encodeOptPrefix (U n))) :
    IsComputablePrefixTest U :=
  exists_code_of_computable h

/-- `IsComputableMLTest` is closed under finite bit-flip patches `patchMLTest F`. -/
theorem isComputableMLTest_patchMLTest (F : Finset Nat) (T : MartinLofTest)
    (hT : IsComputableMLTest T) : IsComputableMLTest (patchMLTest F T) := by
  obtain ⟨c, hc⟩ := hT
  have hcomp_c : Computable (fun p : Nat => encodeOptPrefix (T.cover (Nat.unpair p).1 (Nat.unpair p).2)) := by
    have hpart : Nat.Partrec (fun p : Nat =>
        Part.some (encodeOptPrefix (T.cover (Nat.unpair p).1 (Nat.unpair p).2))) := by
      refine Nat.Partrec.Code.exists_code.mpr ⟨c, ?_⟩
      funext p
      have h1 := hc (Nat.unpair p).1 (Nat.unpair p).2
      simpa [Nat.pair_unpair] using h1
    exact Partrec.nat_iff.mpr hpart
  have hpatch : Primrec (fun m : Nat => encodeOptPrefix ((decodeOptPrefix m).map (patchPrefix F))) :=
    primrec_encodeOptPrefix.comp
      (Primrec.option_map primrec_decodeOptPrefix ((primrec_patchPrefix F).comp Primrec.snd))
  refine isComputableMLTest_of_computable (patchMLTest F T) ?_
  exact (hpatch.to_comp.comp hcomp_c).of_eq fun p => by
    simp [patchMLTest]

/-- **Finite-Variation Invariance of Algorithmic Randomness (`isRandomOracle_xorPatch`):**
Flipping finitely many bits of an algorithmically random oracle yields an algorithmically random
oracle. -/
theorem isRandomOracle_xorPatch (F : Finset Nat) {R : Seq} (hR : IsRandomOracle R) :
    IsRandomOracle (xorPatch F R) := by
  intro T hT hfail
  apply hR (patchMLTest F T) (isComputableMLTest_patchMLTest F T hT)
  intro k
  obtain ⟨n, w, hTn, hRw⟩ := hfail k
  refine ⟨n, patchPrefix F w, ?_, ?_⟩
  · simp [patchMLTest, hTn]
  · have := (xorPatch_mem_cyl_iff F (xorPatch F R) w).mpr hRw
    simpa using this

/-- `IsRandomOracle` is closed under finite variations (`FiniteDiff`). -/
theorem isRandomOracle_closedUnderFiniteVariations :
    ClosedUnderFiniteVariations {R : Seq | IsRandomOracle R} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · exact isRandomOracle_xorPatch F
  · intro hB
    have := isRandomOracle_xorPatch F hB
    simpa using this

/-! ## Section 4: Concrete Clocked Oracle Machines & Complexity Classes -/

/-- Explicit polynomial upper bound `coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative constant.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `a * (n + 1)`. -/
def PolyBound.linear (a : Nat) : PolyBound := ⟨a, 1⟩

/-- Sum upper bound for two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {m n : Nat} (h : m ≤ n) :
    p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- `PolyBound.add` upper-bounds the sum of its operands. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.add PolyBound.eval
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- `PolyBound.mul` equals the product of its operands. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.mul PolyBound.eval
  rw [Nat.pow_add]; ring

/-- Helper: splits a flat bitstring into `t` consecutive chunks of length `r` and counts how many
satisfy `pred`. -/
def countChunkTrue (pred : Word → Bool) (r : Nat) : Nat → Word → Nat
  | 0, _ => 0
  | t + 1, bs =>
    (if pred (bs.take r) then 1 else 0) + countChunkTrue pred r t (bs.drop r)

/-- Helper: looks up `idx` in a query cache `List (Nat × Bool)`. -/
def cacheLookup : Nat → List (Nat × Bool) → Option Bool
  | _, [] => none
  | idx, (k, v) :: rest => if idx = k then some v else cacheLookup idx rest

/-- Helper: runs `steps` iterations of a lazy prefix-oracle simulation using fixed prefix `p`,
local query cache `cache`, and fresh coin stream `coins`. -/
def lazySimLoop (qLen : Nat) (makeQ stepS : Word → Word) (p : Prefix) (x : Word) :
    Nat → Word → List (Nat × Bool) → Word → Word
  | 0, st, _, _ => st
  | k + 1, st, cache, coins =>
    let q := (makeQ (pairWord x st)).take qLen
    let idx := wordToNat q
    let coin := coins.headD false
    let restCoins := coins.tail
    let (ans, cache') :=
      if hi : idx < p.length then (p[idx], cache)
      else
        match cacheLookup idx cache with
        | some b => (b, cache)
        | none => (coin, (idx, coin) :: cache)
    let st' := stepS (pairWord x (pairWord st [ans]))
    lazySimLoop qLen makeQ stepS p x k st' cache' restCoins

/-- Concrete clocked polynomial-time bitstring program language `WordProg`.
Every constructor executes in polynomial time in its input length and is primitive recursive. -/
inductive WordProg where
  -- Identity `w ↦ w`.
  | id : WordProg
  -- Constant word `w ↦ c`.
  | const (c : Word) : WordProg
  -- Sequential composition `w ↦ g (f w)`.
  | comp (f g : WordProg) : WordProg
  -- Linear-length prefix-free pair `w ↦ pairWord (f w) (g w)`.
  | pair (f g : WordProg) : WordProg
  -- First projection of `unpairWord`.
  | fst : WordProg
  -- Second projection of `unpairWord`.
  | snd : WordProg
  -- Bitstring concatenation `w ↦ f w ++ g w`.
  | append (f g : WordProg) : WordProg
  -- Exact word equality predicate returning `[f w == g w]`.
  | eqWord (f g : WordProg) : WordProg
  -- Conditional branch on the head bit of `c w`.
  | iteHead (c t e : WordProg) : WordProg
  -- Boolean negation of head bit `[!(w.headD false)]`.
  | notHead : WordProg
  -- Prefix truncation `(f w).take k` for a constant length `k`.
  | takeConst (k : Nat) (f : WordProg) : WordProg
  -- Polynomial-bounded prefix truncation `(f w).take (b.eval (unpairWord w).1.length)`.
  | takePoly (b : PolyBound) (f : WordProg) : WordProg
  -- Bit-index addition `natToWord (wordToNat (f w) + m)` for constant shift `m`.
  | natAddConst (m : Nat) (f : WordProg) : WordProg
  -- Finite lookup table override on exact input word.
  | finTable (tbl : List (Word × Bool)) (fallback : WordProg) : WordProg
  -- Finite word-list membership `[decide (w ∈ words)]`.
  | memList (words : List Word) : WordProg
  -- Finite-set bit-flip check `[decide (wordToNat (f w) ∈ flist)]`.
  | memNatList (flist : List Nat) (f : WordProg) : WordProg
  -- Clocked majority vote over `tBound(|x|)` chunks of `rBound(|x|)` random bits in `pairWord x r`.
  | majTrials (body : WordProg) (tBound rBound : PolyBound) : WordProg
  -- Clocked lazy prefix-oracle simulation for `ALMOST(P) ⊆ BPP` using `qBound(|x|)` coins.
  | lazySim (qBound qLen : PolyBound) (initP makeQP stepSP finP : WordProg) (p : Prefix) : WordProg
  -- Query counter + accumulator helper: given `pairWord x (pairWord ctr bits)` returns `pairWord x ctr`.
  | queryAddrFromState : WordProg
  -- Appends answer bit and increments counter inside `pairWord x (pairWord (pairWord ctr bits) [ans])`.
  | appendBitIncCounter : WordProg
  -- Extracts accumulated coin tape from `pairWord x (pairWord ctr bits)` and runs `body (pairWord x bits)`.
  | runOnCollectedBits (body : WordProg) : WordProg

/-- Executable evaluator for `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .comp f g, w => g.eval (f.eval w)
  | .pair f g, w => pairWord (f.eval w) (g.eval w)
  | .fst, w => (unpairWord w).1
  | .snd, w => (unpairWord w).2
  | .append f g, w => f.eval w ++ g.eval w
  | .eqWord f g, w => [decide (f.eval w = g.eval w)]
  | .iteHead c t e, w => if (c.eval w).headD false then t.eval w else e.eval w
  | .notHead, w => [!(w.headD false)]
  | .takeConst k f, w => (f.eval w).take k
  | .takePoly b f, w => (f.eval w).take (b.eval (unpairWord w).1.length)
  | .natAddConst m f, w => natToWord (wordToNat (f.eval w) + m)
  | .finTable tbl fallback, w =>
    match tbl.lookup w with
    | some b => [b]
    | none => fallback.eval w
  | .memList words, w => [decide (w ∈ words)]
  | .memNatList flist f, w => [decide (wordToNat (f.eval w) ∈ flist)]
  | .majTrials body tBound rBound, w =>
    let (x, r) := unpairWord w
    let t := tBound.eval x.length
    let rLen := rBound.eval x.length
    let cnt := countChunkTrue (fun chunk => (body.eval (pairWord x chunk)).headD false) rLen t r
    [decide (t ≤ 2 * cnt)]
  | .lazySim qBound qLen initP makeQP stepSP finP p, w =>
    let (x, coins) := unpairWord w
    let st0 := initP.eval x
    let stF := lazySimLoop (qLen.eval x.length) makeQP.eval stepSP.eval p x
      (qBound.eval x.length) st0 [] coins
    finP.eval (pairWord x stF)
  | .queryAddrFromState, w =>
    let (x, st) := unpairWord w
    let (ctr, _) := unpairWord st
    pairWord x ctr
  | .appendBitIncCounter, w =>
    let (_, rest) := unpairWord w
    let (st, ansW) := unpairWord rest
    let (ctr, bits) := unpairWord st
    let ans := ansW.headD false
    pairWord (natToWord (wordToNat ctr + 1)) (bits ++ [ans])
  | .runOnCollectedBits body, w =>
    let (x, st) := unpairWord w
    let (_, bits) := unpairWord st
    body.eval (pairWord x bits)

/-- Boolean acceptance output of a `WordProg`. -/
def WordProg.accepts (P : WordProg) (x : Word) : Bool :=
  (P.eval x).headD false

/-- Concrete clocked adaptive polynomial-time oracle machine `OracleWordProg`.
On input `x` of length `n`, executes exactly `queryBound.eval n` adaptive oracle queries, each
truncated to length `≤ queryLen.eval n`, and computes all intermediate transitions via `WordProg`. -/
structure OracleWordProg where
  -- Polynomial bound on the number of oracle queries.
  queryBound : PolyBound
  -- Polynomial bound on the length of every oracle query.
  queryLen : PolyBound
  -- Initial state computation `x ↦ st_0`.
  initState : WordProg
  -- Query generator `pairWord x st ↦ q`.
  makeQuery : WordProg
  -- Transition function `pairWord x (pairWord st [ans]) ↦ st'`.
  stepState : WordProg
  -- Final output computation `pairWord x st_final ↦ out`.
  finishOut : WordProg

/-- Iterates `k` adaptive oracle query steps of an `OracleWordProg`. -/
def oracleLoop (qLen : Nat) (makeQ stepS : Word → Word) (O : Seq) (x : Word) :
    Nat → Word → Word
  | 0, st => st
  | k + 1, st =>
    let q := (makeQ (pairWord x st)).take qLen
    let ans := oracleAt O q
    let st' := stepS (pairWord x (pairWord st [ans]))
    oracleLoop qLen makeQ stepS O x k st'

/-- Evaluates an `OracleWordProg` `M` with oracle `O` on input `x`. -/
def OracleWordProg.eval (M : OracleWordProg) (O : Seq) (x : Word) : Word :=
  let st0 := M.initState.eval x
  let stF := oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval O x
    (M.queryBound.eval x.length) st0
  M.finishOut.eval (pairWord x stF)

/-- Boolean acceptance decision of `M` with oracle `O` on input `x`. -/
def OracleWordProg.accepts (M : OracleWordProg) (O : Seq) (x : Word) : Bool :=
  (M.eval O x).headD false

/-- Exact oracle locality: `M.eval O x` depends ONLY on coordinates `< 2 ^ (M.queryLen.eval x.length + 1)`. -/
theorem OracleWordProg.eval_congr_prefix (M : OracleWordProg) (O₁ O₂ : Seq) (x : Word)
    (h : ∀ i < 2 ^ (M.queryLen.eval x.length + 1), O₁ i = O₂ i) :
    M.eval O₁ x = M.eval O₂ x := by
  have hloop : ∀ k st,
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval O₁ x k st =
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval O₂ x k st := by
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      simp only [oracleLoop]
      set q := (M.makeQuery.eval (pairWord x st)).take (M.queryLen.eval x.length)
      have hqLen : q.length ≤ M.queryLen.eval x.length := List.length_take_le _ _
      have hqLt : wordToNat q < 2 ^ (M.queryLen.eval x.length + 1) := by
        have h1 := wordToNat_lt_two_pow q
        have h2 : 2 ^ (q.length + 1) ≤ 2 ^ (M.queryLen.eval x.length + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hqLen)
        omega
      have hans : oracleAt O₁ q = oracleAt O₂ q := h (wordToNat q) hqLt
      rw [hans]; exact ih _
  unfold OracleWordProg.eval
  dsimp only
  rw [hloop]

/-- Embeds any non-oracle `WordProg` as a 0-query `OracleWordProg`. -/
def OracleWordProg.ofWordProg (P : WordProg) : OracleWordProg where
  queryBound := .const 0
  queryLen := .const 0
  initState := .const []
  makeQuery := .const []
  stepState := .const []
  finishOut := .comp .fst P

/-- `OracleWordProg.ofWordProg P` evaluates identically to `P` for every oracle `O`. -/
@[simp] theorem OracleWordProg.accepts_ofWordProg (P : WordProg) (O : Seq) (x : Word) :
    (OracleWordProg.ofWordProg P).accepts O x = P.accepts x := by
  simp [OracleWordProg.accepts, OracleWordProg.eval, OracleWordProg.ofWordProg,
    PolyBound.const, PolyBound.eval, oracleLoop, WordProg.eval, WordProg.accepts]

/-- Compiles a finite bit-flip patch `xorPatch F` into an `OracleWordProg` with zero extra queries. -/
noncomputable def patchOracleProg (F : Finset Nat) (M : OracleWordProg) : OracleWordProg where
  queryBound := M.queryBound
  queryLen := M.queryLen
  initState := M.initState
  makeQuery := M.makeQuery
  stepState :=
    let qExpr : WordProg := .takePoly M.queryLen (.comp (.pair .fst (.comp .snd .fst)) M.makeQuery)
    let ansExpr : WordProg := .comp .snd .snd
    let flipped : WordProg := .iteHead (.memNatList F.toList qExpr) (.comp ansExpr .notHead) ansExpr
    .comp (.pair .fst (.pair (.comp .snd .fst) flipped)) M.stepState
  finishOut := M.finishOut

/-- Correctness of `patchOracleProg`: running `patchOracleProg F M` with oracle `O` agrees
identically with running `M` with patched oracle `xorPatch F O`. -/
theorem patchOracleProg_eval (F : Finset Nat) (M : OracleWordProg) (O : Seq) (x : Word) :
    (patchOracleProg F M).eval O x = M.eval (xorPatch F O) x := by
  have hloop : ∀ k st,
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval (patchOracleProg F M).stepState.eval O x k st =
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval (xorPatch F O) x k st := by
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      simp only [oracleLoop]
      set q := (M.makeQuery.eval (pairWord x st)).take (M.queryLen.eval x.length)
      have hstep : (patchOracleProg F M).stepState.eval (pairWord x (pairWord st [oracleAt O q])) =
          M.stepState.eval (pairWord x (pairWord st [oracleAt (xorPatch F O) q])) := by
        simp only [patchOracleProg, WordProg.eval, unpairWord_pairWord, List.headD_cons,
          Finset.mem_toList, oracleAt, xorPatch]
        by_cases hmem : wordToNat q ∈ F
        · simp [q, hmem]
        · simp [q, hmem]
      rw [hstep, ih]
  unfold OracleWordProg.eval
  exact congrArg (fun stF => M.finishOut.eval (pairWord x stF))
    (hloop (M.queryBound.eval x.length) (M.initState.eval x))

/-- Compiles a prefix shift `shiftSeq m` into an `OracleWordProg`: every query `q` of `M` is
shifted to `natToWord (wordToNat q + m)` with additive `+ m` query-length slack. -/
def shiftOracleProg (m : Nat) (M : OracleWordProg) : OracleWordProg where
  queryBound := M.queryBound
  queryLen := M.queryLen.add (.const m)
  initState := M.initState
  makeQuery := .natAddConst m (.takePoly M.queryLen M.makeQuery)
  stepState := M.stepState
  finishOut := M.finishOut

/-- Correctness of `shiftOracleProg`: running `shiftOracleProg m M` with oracle `O` agrees
identically with running `M` with shifted oracle `shiftSeq m O`. -/
theorem shiftOracleProg_eval (m : Nat) (M : OracleWordProg) (O : Seq) (x : Word) :
    (shiftOracleProg m M).eval O x = M.eval (shiftSeq m O) x := by
  have hloop : ∀ k st,
      oracleLoop ((M.queryLen.add (.const m)).eval x.length)
        (shiftOracleProg m M).makeQuery.eval M.stepState.eval O x k st =
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval (shiftSeq m O) x k st := by
    intro k; induction k with
    | zero => intro st; rfl
    | succ k ih =>
      intro st
      simp only [oracleLoop]
      set q := (M.makeQuery.eval (pairWord x st)).take (M.queryLen.eval x.length)
      set q' := natToWord (wordToNat q + m)
      have hqLen : q.length ≤ M.queryLen.eval x.length := List.length_take_le _ _
      have hq'Len : q'.length ≤ (M.queryLen.add (.const m)).eval x.length := by
        have hlt1 : wordToNat q + 1 < 2 ^ (q.length + 1) := wordToNat_lt_two_pow q
        have hlt2 : 2 ^ (q.length + 1) ≤ 2 ^ (M.queryLen.eval x.length + 1) :=
          Nat.pow_le_pow_right (by omega) (Nat.succ_le_succ hqLen)
        have hm_pow : ∀ a b : Nat, 2 ^ (a + 1) + b ≤ 2 ^ (a + b + 1) := by
          intro a b; induction b with
          | zero => simp
          | succ b ihb =>
            have h1 : 2 ^ (a + b + 1) ≥ 1 := Nat.one_le_two_pow
            have h2 : 2 ^ (a + (b + 1) + 1) = 2 * 2 ^ (a + b + 1) := by
              have : a + (b + 1) + 1 = (a + b + 1) + 1 := by omega
              rw [this, Nat.pow_succ]; omega
            omega
        have hlt3 : (wordToNat q + m) + 1 < 2 ^ (M.queryLen.eval x.length + m + 1) := by
          have := hm_pow (M.queryLen.eval x.length) m; omega
        have hlen1 : q'.length ≤ M.queryLen.eval x.length + m :=
          natToWord_length_le_of_lt hlt3
        have hadd := M.queryLen.le_add (.const m) x.length
        have hconst : (PolyBound.const m).eval x.length = m := by
          simp [PolyBound.const, PolyBound.eval]
        rw [hconst] at hadd
        omega
      have hmq : ((shiftOracleProg m M).makeQuery.eval (pairWord x st)).take
          ((M.queryLen.add (.const m)).eval x.length) = q' := by
        have heval : (shiftOracleProg m M).makeQuery.eval (pairWord x st) = q' := by
          simp [shiftOracleProg, WordProg.eval, unpairWord_pairWord, q, q']
        rw [heval, List.take_of_length_le hq'Len]
      rw [hmq]
      have hans : oracleAt O q' = oracleAt (shiftSeq m O) q := by
        simp only [oracleAt, shiftSeq, q', wordToNat_natToWord, Nat.add_comm]
      rw [hans, ih]
  unfold OracleWordProg.eval
  exact congrArg (fun stF => M.finishOut.eval (pairWord x stF))
    (hloop (M.queryBound.eval x.length) (M.initState.eval x))

/-- Patches a finite exception table `tbl` onto the output of an `OracleWordProg`. -/
def overrideOracleProg (tbl : List (Word × Bool)) (M : OracleWordProg) : OracleWordProg where
  queryBound := M.queryBound
  queryLen := M.queryLen
  initState := M.initState
  makeQuery := M.makeQuery
  stepState := M.stepState
  finishOut := .iteHead (.comp .fst (.finTable tbl (.const [false])))
    (.comp .fst (.finTable tbl (.const [false])))
    (.iteHead (.comp .fst (.memList (tbl.map Prod.fst))) (.const [false]) M.finishOut)

/-- Correctness of `overrideOracleProg`: overrides `M.accepts O x` on every key in `tbl` and
preserves `M.accepts O x` elsewhere. -/
theorem overrideOracleProg_accepts (tbl : List (Word × Bool)) (M : OracleWordProg)
    (O : Seq) (x : Word) :
    (overrideOracleProg tbl M).accepts O x =
      match tbl.lookup x with
      | some b => b
      | none => M.accepts O x := by
  unfold OracleWordProg.accepts OracleWordProg.eval
  dsimp only [overrideOracleProg, WordProg.eval]
  simp only [unpairWord_pairWord]
  cases hlk : tbl.lookup x with
  | none =>
    have hnot : x ∉ tbl.map Prod.fst := by
      intro hmem
      obtain ⟨⟨k, v⟩, hkv, rfl⟩ := List.mem_map.mp hmem
      have hsome : ∀ (l : List (Word × Bool)) (a : Word × Bool), a ∈ l → l.lookup a.1 ≠ none := by
        intro l a ha
        induction l with
        | nil => cases ha
        | cons hd tl ih =>
          rcases List.mem_cons.mp ha with rfl | htl
          · simp [List.lookup]
          · simp only [List.lookup]
            by_cases heq : a.1 = hd.1
            · simp [heq]
            · have hbeq : (a.1 == hd.1) = false := beq_false_of_ne heq
              rw [hbeq]; exact ih htl
      exact hsome tbl (k, v) hkv hlk
    simp [hnot]
  | some b =>
    have hmem : x ∈ tbl.map Prod.fst := by
      induction tbl with
      | nil => simp [List.lookup] at hlk
      | cons hd tl ih =>
        simp only [List.lookup] at hlk
        by_cases heq : x = hd.1
        · subst heq; exact List.mem_cons_self
        · have hbeq : (x == hd.1) = false := beq_false_of_ne heq
          simp [hbeq] at hlk
          exact List.mem_cons_of_mem _ (ih hlk)
    cases b <;> simp [hmem]

/-! ### Complexity Classes (`P`, `BPP`, `NP`, `AM`, `P^O`, `BPP^O`, `NP^O`, `AM^O`, `PH^O`, `PSPACE^O`) -/

/-- Number of `r ∈ allWordsOfLen m` satisfying `pred r = true`. -/
def countTrueWords (m : Nat) (pred : Word → Bool) : Nat :=
  ((allWordsOfLen m).filter pred).length

/-- Exact upper bound `countTrueWords m pred ≤ 2 ^ m`. -/
theorem countTrueWords_le (m : Nat) (pred : Word → Bool) :
    countTrueWords m pred ≤ 2 ^ m := by
  unfold countTrueWords
  calc ((allWordsOfLen m).filter pred).length
      ≤ (allWordsOfLen m).length := List.length_filter_le _ _
    _ = 2 ^ m := allWordsOfLen_length m

/-- A language is computable (`REC`) if `wordToNat w ↦ decide (L w = true)` is `Computable`. -/
def IsComputableLang (L : Lang) : Prop :=
  Computable (fun w : Word => L w)

/-- Deterministic polynomial time (`P`): decided by a clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ P : WordProg, ∀ x : Word, P.accepts x = L x

/-- Bounded-error probabilistic polynomial time (`BPP`): decided by a clocked `WordProg` with
success probability at least `2 / 3` over uniform `rBound(|x|)`-bit coin strings. -/
def InBPP (L : Lang) : Prop :=
  ∃ (B : WordProg) (rBound : PolyBound), ∀ x : Word,
    2 * 2 ^ (rBound.eval x.length) ≤
      3 * countTrueWords (rBound.eval x.length) (fun r => decide (B.accepts (pairWord x r) = L x))

/-- Nondeterministic polynomial time (`NP`): verified by a clocked `WordProg` with polynomial-length
witnesses. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (wBound : PolyBound), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length = wBound.eval x.length ∧ V.accepts (pairWord x w) = true

/-- Arthur–Merlin (`AM`): single Arthur-then-Merlin round with `≥ 2/3` completeness and soundness. -/
def InAM (L : Lang) : Prop :=
  ∃ (V : WordProg) (rBound wBound : PolyBound), ∀ x : Word,
    let hasWit (r : Word) : Bool :=
      (allWordsOfLen (wBound.eval x.length)).any (fun w => V.accepts (pairWord x (pairWord r w)))
    2 * 2 ^ (rBound.eval x.length) ≤
      3 * countTrueWords (rBound.eval x.length) (fun r => decide (hasWit r = L x))

/-- Relativized `P^O`: decided by a clocked adaptive `OracleWordProg` with oracle `O`. -/
def OracleInP (O : Seq) (L : Lang) : Prop :=
  ∃ M : OracleWordProg, ∀ x : Word, M.accepts O x = L x

/-- Relativized `BPP^O`: decided by a clocked `OracleWordProg` with `≥ 2/3` coin agreement. -/
def OracleInBPP (O : Seq) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (rBound : PolyBound), ∀ x : Word,
    2 * 2 ^ (rBound.eval x.length) ≤
      3 * countTrueWords (rBound.eval x.length) (fun r => decide (M.accepts O (pairWord x r) = L x))

/-- Relativized `NP^O`: verified by a clocked `OracleWordProg` with polynomial-length witnesses. -/
def OracleInNP (O : Seq) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (wBound : PolyBound), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length = wBound.eval x.length ∧ M.accepts O (pairWord x w) = true

/-- Relativized `AM^O`: Arthur–Merlin with an oracle verifier `M`. -/
def OracleInAM (O : Seq) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (rBound wBound : PolyBound), ∀ x : Word,
    let hasWit (r : Word) : Bool :=
      (allWordsOfLen (wBound.eval x.length)).any (fun w => M.accepts O (pairWord x (pairWord r w)))
    2 * 2 ^ (rBound.eval x.length) ≤
      3 * countTrueWords (rBound.eval x.length) (fun r => decide (hasWit r = L x))

/-- Alternating `k`-block polynomial-hierarchy quantifier evaluation over `wLen`-bit witness blocks. -/
def evalPHBlocks (wLen : Nat) (pred : Word → Bool) : Nat → Bool → Word → Bool
  | 0, _, acc => pred acc
  | k + 1, true, acc =>
    (allWordsOfLen wLen).any (fun w => evalPHBlocks wLen pred k false (pairWord acc w))
  | k + 1, false, acc =>
    (allWordsOfLen wLen).all (fun w => evalPHBlocks wLen pred k true (pairWord acc w))

/-- Relativized `Σ_k^p` (`OracleInSigmaP O k L`). -/
def OracleInSigmaP (O : Seq) (k : Nat) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (wBound : PolyBound), ∀ x : Word,
    evalPHBlocks (wBound.eval x.length) (M.accepts O) k true x = L x

/-- Relativized Polynomial Hierarchy `PH^O = ⋃_k Σ_k^{p,O}`. -/
def OracleInPH (O : Seq) (L : Lang) : Prop :=
  ∃ k : Nat, OracleInSigmaP O k L

/-- Alternating single-bit quantifier tree evaluation of depth `d` (characterizing `APTIME = PSPACE`). -/
def evalAltTree (pred : Word → Bool) : Nat → Bool → Word → Bool
  | 0, _, acc => pred acc
  | d + 1, true, acc =>
    evalAltTree pred d false (acc ++ [false]) || evalAltTree pred d false (acc ++ [true])
  | d + 1, false, acc =>
    evalAltTree pred d true (acc ++ [false]) && evalAltTree pred d true (acc ++ [true])

/-- Relativized `PSPACE^O` (via polynomial-depth alternating quantifier trees over `OracleWordProg`). -/
def OracleInPSPACE (O : Seq) (L : Lang) : Prop :=
  ∃ (M : OracleWordProg) (dBound : PolyBound), ∀ x : Word,
    evalAltTree (fun w => M.accepts O (pairWord x w)) (dBound.eval x.length) true [] = L x

/-- Every `InP` language lies in `OracleInP O` for every oracle `O`. -/
theorem inP_subset_oracleInP (O : Seq) {L : Lang} (hL : InP L) : OracleInP O L := by
  obtain ⟨P, hP⟩ := hL
  exact ⟨OracleWordProg.ofWordProg P, fun x => by simp [hP x]⟩

/-- Every `InP` language lies in `InBPP` (using `0` random coins). -/
theorem inP_subset_inBPP {L : Lang} (hL : InP L) : InBPP L := by
  obtain ⟨P, hP⟩ := hL
  refine ⟨.comp .fst P, .const 0, fun x => ?_⟩
  have heq : (WordProg.comp .fst P).accepts (pairWord x []) = L x := by
    simpa [WordProg.accepts, WordProg.eval] using hP x
  simp [PolyBound.const, PolyBound.eval, countTrueWords, allWordsOfLen, heq]

/-! ### `Primrec` for `WordProg` / `OracleWordProg`, Countability & Oracle-Class Closures -/

/-- `Primrec` for `doubleBits`. -/
theorem primrec_doubleBits : Primrec doubleBits := by
  have haux : Primrec (fun w : Word =>
      List.foldr (fun b acc => b :: b :: acc) [false, true] w) := by
    refine Primrec.list_foldr (α := Word) (β := Bool) (σ := Word)
      (f := id) (g := fun _ => [false, true])
      (h := fun _ bs => bs.1 :: bs.1 :: bs.2)
      Primrec.id (Primrec.const [false, true]) ?_
    exact Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  refine haux.of_eq fun w => ?_
  induction w with
  | nil => rfl
  | cons b bs ih => simp [List.foldr, doubleBits, ih]

/-- `Primrec₂` for `pairWord`. -/
theorem primrec_pairWord : Primrec₂ pairWord :=
  Primrec₂.mk (Primrec.list_append.comp (primrec_doubleBits.comp Primrec.fst) Primrec.snd)

/-- Single step of iterative `unpairWord` scanning a remaining tail `rem`, reversed prefix `acc`,
and termination flag `done`. -/
def unpairStep (st : Word × Word × Bool) : Word × Word × Bool :=
  if st.2.2 then st
  else
    match st.1 with
    | false :: false :: rest => (rest, false :: st.2.1, false)
    | true :: true :: rest => (rest, true :: st.2.1, false)
    | false :: true :: rest => (rest, st.2.1, true)
    | _ => ([], st.2.1, true)

/-- Fuel-bounded iterative decoder matching `unpairWord` on all words. -/
def unpairIterAux : Nat → Word × Word × Bool → Word × Word × Bool
  | 0, st => st
  | k + 1, st => unpairIterAux k (unpairStep st)

/-- `unpairIterAux` is absorbed once `done = true`. -/
theorem unpairIterAux_done (k : Nat) (r a : Word) :
    unpairIterAux k (r, a, true) = (r, a, true) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [unpairIterAux, unpairStep, ih]

/-- `unpairIterAux` computes `unpairWord` identically on all words whenever fuel `k ≥ w.length + 1`. -/
theorem unpairIterAux_eq (w : Word) :
    ∀ (k : Nat) (acc : Word), w.length + 1 ≤ k →
      let res := unpairIterAux k (w, acc, false)
      (res.2.1.reverse, res.1) = (acc.reverse ++ (unpairWord w).1, (unpairWord w).2) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    intro k acc hk
    cases k with
    | zero => omega
    | succ k =>
      match w with
      | false :: false :: rest =>
        simp only [unpairIterAux, unpairStep, Bool.false_eq_true, ↓reduceIte, unpairWord]
        have hlt : rest.length < n := by simp at hn; omega
        have hle : rest.length + 1 ≤ k := by simp at hk; omega
        have hrec := ih rest.length hlt rest rfl k (false :: acc) hle
        dsimp only at hrec ⊢
        rw [hrec]
        simp [List.reverse_cons, List.append_assoc]
      | true :: true :: rest =>
        simp only [unpairIterAux, unpairStep, Bool.false_eq_true, ↓reduceIte, unpairWord]
        have hlt : rest.length < n := by simp at hn; omega
        have hle : rest.length + 1 ≤ k := by simp at hk; omega
        have hrec := ih rest.length hlt rest rfl k (true :: acc) hle
        dsimp only at hrec ⊢
        rw [hrec]
        simp [List.reverse_cons, List.append_assoc]
      | false :: true :: rest =>
        simp [unpairIterAux, unpairStep, unpairIterAux_done, unpairWord]
      | [] =>
        simp [unpairIterAux, unpairStep, unpairIterAux_done, unpairWord]
      | [b] =>
        cases b <;> simp [unpairIterAux, unpairStep, unpairIterAux_done, unpairWord]
      | true :: false :: rest =>
        simp [unpairIterAux, unpairStep, unpairIterAux_done, unpairWord]

/-- `Primrec` for `unpairStep`. -/
theorem primrec_unpairStep : Primrec unpairStep := by
  have hdone : PrimrecPred (fun st : Word × Word × Bool => st.2.2 = true) :=
    Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const true)
  have hhead1 : Primrec (fun st : Word × Word × Bool => st.1[0]?) :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.const 0)
  have hhead2 : Primrec (fun st : Word × Word × Bool => st.1[1]?) :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.const 1)
  have hrest : Primrec (fun st : Word × Word × Bool => st.1.drop 2) :=
    Primrec.list_drop.comp (Primrec.const 2) Primrec.fst
  have hff : PrimrecPred (fun st : Word × Word × Bool =>
      st.1[0]? = some false ∧ st.1[1]? = some false) :=
    PrimrecPred.and (Primrec.eq.comp hhead1 (Primrec.const (some false)))
      (Primrec.eq.comp hhead2 (Primrec.const (some false)))
  have htt : PrimrecPred (fun st : Word × Word × Bool =>
      st.1[0]? = some true ∧ st.1[1]? = some true) :=
    PrimrecPred.and (Primrec.eq.comp hhead1 (Primrec.const (some true)))
      (Primrec.eq.comp hhead2 (Primrec.const (some true)))
  have hft : PrimrecPred (fun st : Word × Word × Bool =>
      st.1[0]? = some false ∧ st.1[1]? = some true) :=
    PrimrecPred.and (Primrec.eq.comp hhead1 (Primrec.const (some false)))
      (Primrec.eq.comp hhead2 (Primrec.const (some true)))
  have hbr_ff : Primrec (fun st : Word × Word × Bool =>
      (st.1.drop 2, false :: st.2.1, false)) :=
    Primrec.pair hrest (Primrec.pair
      (Primrec.list_cons.comp (Primrec.const false) (Primrec.fst.comp Primrec.snd))
      (Primrec.const false))
  have hbr_tt : Primrec (fun st : Word × Word × Bool =>
      (st.1.drop 2, true :: st.2.1, false)) :=
    Primrec.pair hrest (Primrec.pair
      (Primrec.list_cons.comp (Primrec.const true) (Primrec.fst.comp Primrec.snd))
      (Primrec.const false))
  have hbr_ft : Primrec (fun st : Word × Word × Bool => (st.1.drop 2, st.2.1, true)) :=
    Primrec.pair hrest (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const true))
  have hbr_else : Primrec (fun st : Word × Word × Bool => (([] : Word), st.2.1, true)) :=
    Primrec.pair (Primrec.const ([] : Word))
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const true))
  have hcomb := Primrec.ite hdone Primrec.id
    (Primrec.ite hff hbr_ff
      (Primrec.ite htt hbr_tt
        (Primrec.ite hft hbr_ft hbr_else)))
  refine hcomb.of_eq fun st => ?_
  rcases st with ⟨rem, acc, done⟩
  cases done
  · match rem with
    | [] => simp [unpairStep]
    | [b] => cases b <;> simp [unpairStep]
    | false :: false :: rest => simp [unpairStep]
    | true :: true :: rest => simp [unpairStep]
    | false :: true :: rest => simp [unpairStep]
    | true :: false :: rest => simp [unpairStep]
  · simp [unpairStep]

/-- `Primrec` for `unpairWord`. -/
theorem primrec_unpairWord : Primrec unpairWord := by
  have hiter : Primrec (fun w : Word =>
      Nat.iterate unpairStep (w.length + 1) (w, [], false)) :=
    Primrec.nat_iterate (Primrec.succ.comp Primrec.list_length)
      (Primrec.pair Primrec.id (Primrec.const ([], false)))
      (primrec_unpairStep.comp Primrec.snd)
  have hiter_eq : ∀ k st, Nat.iterate unpairStep k st = unpairIterAux k st := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro st; simp [Function.iterate_succ_apply, unpairIterAux, ih]
  have hout : Primrec (fun w : Word =>
      let res := Nat.iterate unpairStep (w.length + 1) (w, [], false)
      (res.2.1.reverse, res.1)) :=
    Primrec.pair (Primrec.list_reverse.comp (Primrec.fst.comp (Primrec.snd.comp hiter)))
      (Primrec.fst.comp hiter)
  refine hout.of_eq fun w => ?_
  dsimp only
  rw [hiter_eq]
  have h := unpairIterAux_eq w (w.length + 1) [] (le_refl _)
  simpa using h

/-- `Primrec₂` for natural-number exponentiation `(a, b) ↦ a ^ b`. -/
theorem primrec_nat_pow : Primrec₂ ((· ^ ·) : Nat → Nat → Nat) :=
  Primrec₂.unpaired'.mp Nat.Primrec.pow

/-- `Primrec` for `PolyBound.eval p`. -/
theorem primrec_polyBound_eval (p : PolyBound) : Primrec p.eval := by
  unfold PolyBound.eval
  exact Primrec.nat_mul.comp (Primrec.const p.coeff)
    (primrec_nat_pow.comp (Primrec.succ.comp Primrec.id) (Primrec.const p.deg))

/-- `Primrec` for `allWordsOfLen`. -/
theorem primrec_allWordsOfLen : Primrec allWordsOfLen := by
  have hstep : Primrec (fun l : List Prefix => l.map (false :: ·) ++ l.map (true :: ·)) :=
    Primrec.list_append.comp
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const false) Primrec.snd))
      (Primrec.list_map Primrec.id (Primrec.list_cons.comp (Primrec.const true) Primrec.snd))
  have hiter : Primrec (fun n : Nat =>
      Nat.iterate (fun l : List Prefix => l.map (false :: ·) ++ l.map (true :: ·)) n [[]]) :=
    Primrec.nat_iterate Primrec.id (Primrec.const [[]]) (hstep.comp Primrec.snd)
  refine hiter.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

/-- `Primrec` for `cacheLookup`. -/
theorem primrec_cacheLookup : Primrec₂ cacheLookup := by
  refine Primrec.listLookup.of_eq fun idx l => ?_
  induction l with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    simp only [List.lookup, cacheLookup]
    by_cases h : idx = k
    · simp [h]
    · have hbeq : (idx == k) = false := beq_false_of_ne h
      simp [h, hbeq, ih]

/-- `Primrec` for `List.headD · false` on `Word`. -/
theorem primrec_word_headD : Primrec (fun w : Word => w.headD false) :=
  (Primrec.option_getD.comp Primrec.list_head? (Primrec.const false)).of_eq fun w => by
    cases w <;> rfl

/-- `Primrec` for `WordProg.eval P` for every `P : WordProg`. -/
theorem primrec_wordProg_eval (P : WordProg) : Primrec P.eval := by
  induction P with
  | id => exact Primrec.id
  | const c => exact Primrec.const c
  | comp f g ihf ihg => exact ihg.comp ihf
  | pair f g ihf ihg => exact primrec_pairWord.comp ihf ihg
  | fst => exact Primrec.fst.comp primrec_unpairWord
  | snd => exact Primrec.snd.comp primrec_unpairWord
  | append f g ihf ihg => exact Primrec.list_append.comp ihf ihg
  | eqWord f g ihf ihg =>
    have hb : Primrec (fun w : Word => decide (f.eval w = g.eval w)) :=
      (Primrec.ite (Primrec.eq.comp ihf ihg) (Primrec.const true) (Primrec.const false)).of_eq
        fun w => by by_cases h : f.eval w = g.eval w <;> simp [h]
    exact Primrec.list_cons.comp hb (Primrec.const [])
  | iteHead c t e ihc iht ihe =>
    have hc : PrimrecPred (fun w : Word => (c.eval w).headD false = true) :=
      Primrec.eq.comp (primrec_word_headD.comp ihc) (Primrec.const true)
    exact Primrec.ite hc iht ihe
  | notHead =>
    exact Primrec.list_cons.comp ((Primrec.dom_bool Bool.not).comp primrec_word_headD) (Primrec.const [])
  | takeConst k f ihf =>
    exact Primrec.list_take.comp (Primrec.const k) ihf
  | takePoly b f ihf =>
    have hlen : Primrec (fun w : Word => b.eval (unpairWord w).1.length) :=
      (primrec_polyBound_eval b).comp (Primrec.list_length.comp (Primrec.fst.comp primrec_unpairWord))
    exact Primrec.list_take.comp hlen ihf
  | natAddConst m f ihf =>
    exact primrec_natToWord.comp (Primrec.nat_add.comp (primrec_wordToNat.comp ihf) (Primrec.const m))
  | finTable tbl fallback ihfb =>
    let tblN : List (Nat × Bool) := tbl.map (fun kv => (wordToNat kv.1, kv.2))
    have hlk : Primrec (fun w : Word => tbl.lookup w) :=
      (Primrec.listLookup.comp primrec_wordToNat (Primrec.const tblN)).of_eq fun w => by
        dsimp only [tblN]
        induction tbl with
        | nil => rfl
        | cons kv rest ih =>
          rcases kv with ⟨k, v⟩
          simp only [List.map_cons, List.lookup]
          by_cases h : w = k
          · subst h; simp
          · have h1 : (w == k) = false := beq_false_of_ne h
            have h2 : (wordToNat w == wordToNat k) = false :=
              beq_false_of_ne fun heq => h (wordToNat_injective heq)
            simp [h1, h2, ih]
    exact (Primrec.option_casesOn hlk ihfb
      (Primrec₂.mk (f := fun (_ : Word) (b : Bool) => [b])
        (Primrec.list_cons.comp Primrec.snd (Primrec.const ([] : Word))))).of_eq fun w => by
      dsimp only [WordProg.eval]
      cases tbl.lookup w <;> rfl
  | memList words =>
    let wsN : List Nat := words.map wordToNat
    have hm : PrimrecPred (fun w : Word => w ∈ words) :=
      (Primrec.nat_lt.comp ((Primrec.list_idxOf₁ wsN).comp primrec_wordToNat)
        (Primrec.const wsN.length)).of_eq fun w => by
        rw [List.idxOf_lt_length_iff]
        simp only [wsN, List.mem_map]
        constructor
        · rintro ⟨u, hu, heq⟩; rw [wordToNat_injective heq.symm]; exact hu
        · intro hw; exact ⟨w, hw, rfl⟩
    have hb : Primrec (fun w : Word => decide (w ∈ words)) :=
      (Primrec.ite hm (Primrec.const true) (Primrec.const false)).of_eq fun w => by
        by_cases h : w ∈ words <;> simp [h]
    exact Primrec.list_cons.comp hb (Primrec.const [])
  | memNatList flist f ihf =>
    have hm : PrimrecPred (fun w : Word => wordToNat (f.eval w) ∈ flist) :=
      (Primrec.nat_lt.comp ((Primrec.list_idxOf₁ flist).comp (primrec_wordToNat.comp ihf))
        (Primrec.const flist.length)).of_eq fun w => List.idxOf_lt_length_iff
    have hb : Primrec (fun w : Word => decide (wordToNat (f.eval w) ∈ flist)) :=
      (Primrec.ite hm (Primrec.const true) (Primrec.const false)).of_eq fun w => by
        by_cases h : wordToNat (f.eval w) ∈ flist <;> simp [h]
    exact Primrec.list_cons.comp hb (Primrec.const [])
  | majTrials body tBound rBound ihb =>
    have hstep : Primrec (fun p : Word × Nat × Word =>
        let x := (unpairWord p.1).1
        let rLen := rBound.eval x.length
        let b := (body.eval (pairWord x (p.2.2.take rLen))).headD false
        (p.2.1 + if b = true then 1 else 0, p.2.2.drop rLen)) := by
      have hx : Primrec (fun p : Word × Nat × Word => (unpairWord p.1).1) :=
        Primrec.fst.comp (primrec_unpairWord.comp Primrec.fst)
      have hrLen : Primrec (fun p : Word × Nat × Word => rBound.eval (unpairWord p.1).1.length) :=
        (primrec_polyBound_eval rBound).comp (Primrec.list_length.comp hx)
      have hchunk : Primrec (fun p : Word × Nat × Word =>
          p.2.2.take (rBound.eval (unpairWord p.1).1.length)) :=
        Primrec.list_take.comp hrLen (Primrec.snd.comp Primrec.snd)
      have hb : PrimrecPred (fun p : Word × Nat × Word =>
          (body.eval (pairWord (unpairWord p.1).1
            (p.2.2.take (rBound.eval (unpairWord p.1).1.length)))).headD false = true) :=
        Primrec.eq.comp (primrec_word_headD.comp (ihb.comp (primrec_pairWord.comp hx hchunk)))
          (Primrec.const true)
      exact Primrec.pair
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.ite hb (Primrec.const 1) (Primrec.const 0)))
        (Primrec.list_drop.comp hrLen (Primrec.snd.comp Primrec.snd))
    have ht : Primrec (fun w : Word => tBound.eval (unpairWord w).1.length) :=
      (primrec_polyBound_eval tBound).comp (Primrec.list_length.comp (Primrec.fst.comp primrec_unpairWord))
    have hiter : Primrec (fun w : Word =>
        Nat.iterate (fun st : Nat × Word =>
          let x := (unpairWord w).1
          let rLen := rBound.eval x.length
          let b := (body.eval (pairWord x (st.2.take rLen))).headD false
          (st.1 + if b = true then 1 else 0, st.2.drop rLen))
          (tBound.eval (unpairWord w).1.length) (0, (unpairWord w).2)) :=
      Primrec.nat_iterate ht (Primrec.pair (Primrec.const 0) (Primrec.snd.comp primrec_unpairWord)) hstep
    have hiter_eq : ∀ (x : Word) (rLen t acc : Nat) (bs : Word),
        (Nat.iterate (fun st : Nat × Word =>
          let b := (body.eval (pairWord x (st.2.take rLen))).headD false
          (st.1 + if b = true then 1 else 0, st.2.drop rLen)) t (acc, bs)).1 =
        acc + countChunkTrue (fun chunk => (body.eval (pairWord x chunk)).headD false) rLen t bs := by
      intro x rLen t; induction t with
      | zero => intro acc bs; simp [countChunkTrue]
      | succ t iht =>
        intro acc bs
        rw [Function.iterate_succ_apply, iht]
        simp only [countChunkTrue]; omega
    have hcnt : Primrec (fun w : Word =>
        let (x, r) := unpairWord w
        countChunkTrue (fun chunk => (body.eval (pairWord x chunk)).headD false)
          (rBound.eval x.length) (tBound.eval x.length) r) :=
      (Primrec.fst.comp hiter).of_eq fun w => by
        have h := hiter_eq (unpairWord w).1 (rBound.eval (unpairWord w).1.length)
          (tBound.eval (unpairWord w).1.length) 0 (unpairWord w).2
        simpa using h
    have hdec : Primrec (fun w : Word =>
        let (x, r) := unpairWord w
        let t := tBound.eval x.length
        let cnt := countChunkTrue (fun chunk => (body.eval (pairWord x chunk)).headD false)
          (rBound.eval x.length) t r
        decide (t ≤ 2 * cnt)) :=
      (Primrec.ite (Primrec.nat_le.comp ht (Primrec.nat_mul.comp (Primrec.const 2) hcnt))
        (Primrec.const true) (Primrec.const false)).of_eq fun w => by
        by_cases h : tBound.eval (unpairWord w).1.length ≤
            2 * countChunkTrue (fun chunk => (body.eval (pairWord (unpairWord w).1 chunk)).headD false)
              (rBound.eval (unpairWord w).1.length) (tBound.eval (unpairWord w).1.length) (unpairWord w).2
        · simp only [h, ↓reduceIte, decide_true]
        · simp only [h, ↓reduceIte, decide_false]
    exact Primrec.list_cons.comp hdec (Primrec.const [])
  | lazySim qBound qLen initP makeQP stepSP finP p ihI ihQ ihS ihF =>
    have hx : Primrec (fun w : Word => (unpairWord w).1) := Primrec.fst.comp primrec_unpairWord
    have hcoins : Primrec (fun w : Word => (unpairWord w).2) := Primrec.snd.comp primrec_unpairWord
    have hstep : Primrec (fun arg : Word × (Word × List (Nat × Bool) × Word) =>
        let x := (unpairWord arg.1).1
        let st := arg.2.1
        let cache := arg.2.2.1
        let coins := arg.2.2.2
        let q := (makeQP.eval (pairWord x st)).take (qLen.eval x.length)
        let idx := wordToNat q
        let coin := coins.headD false
        let restCoins := coins.tail
        let (ans, cache') :=
          if hi : idx < p.length then (p[idx], cache)
          else
            match cacheLookup idx cache with
            | some b => (b, cache)
            | none => (coin, (idx, coin) :: cache)
        let st' := stepSP.eval (pairWord x (pairWord st [ans]))
        (st', cache', restCoins)) := by
      have hx' : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) => (unpairWord a.1).1) :=
        hx.comp Primrec.fst
      have hst : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) => a.2.1) :=
        Primrec.fst.comp Primrec.snd
      have hcache : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) => a.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have hcs : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) => a.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
      have hq : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) =>
          (makeQP.eval (pairWord (unpairWord a.1).1 a.2.1)).take (qLen.eval (unpairWord a.1).1.length)) :=
        Primrec.list_take.comp
          ((primrec_polyBound_eval qLen).comp (Primrec.list_length.comp hx'))
          (ihQ.comp (primrec_pairWord.comp hx' hst))
      have hidx : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) =>
          wordToNat ((makeQP.eval (pairWord (unpairWord a.1).1 a.2.1)).take
            (qLen.eval (unpairWord a.1).1.length))) :=
        primrec_wordToNat.comp hq
      have hcoin : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) => a.2.2.2.headD false) :=
        primrec_word_headD.comp hcs
      have hpbit : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) =>
          p.getD (wordToNat ((makeQP.eval (pairWord (unpairWord a.1).1 a.2.1)).take
            (qLen.eval (unpairWord a.1).1.length))) false) :=
        (Primrec.list_getD false).comp (Primrec.const p) hidx
      have hlk : Primrec (fun a : Word × (Word × List (Nat × Bool) × Word) =>
          cacheLookup (wordToNat ((makeQP.eval (pairWord (unpairWord a.1).1 a.2.1)).take
            (qLen.eval (unpairWord a.1).1.length))) a.2.2.1) :=
        primrec_cacheLookup.comp hidx hcache
      have hlt : PrimrecPred (fun a : Word × (Word × List (Nat × Bool) × Word) =>
          wordToNat ((makeQP.eval (pairWord (unpairWord a.1).1 a.2.1)).take
            (qLen.eval (unpairWord a.1).1.length)) < p.length) :=
        Primrec.nat_lt.comp hidx (Primrec.const p.length)
      have hansCache :=
        Primrec.ite hlt (Primrec.pair hpbit hcache)
          (Primrec.option_casesOn hlk
            (Primrec.pair hcoin (Primrec.list_cons.comp (Primrec.pair hidx hcoin) hcache))
            (Primrec₂.mk (f := fun (a : Word × (Word × List (Nat × Bool) × Word)) (b : Bool) =>
                (b, a.2.2.1))
              (Primrec.pair Primrec.snd (hcache.comp Primrec.fst))))
      have hst' := ihS.comp (primrec_pairWord.comp hx'
        (primrec_pairWord.comp hst (Primrec.list_cons.comp (Primrec.fst.comp hansCache) (Primrec.const []))))
      have htot := Primrec.pair hst' (Primrec.pair (Primrec.snd.comp hansCache) (Primrec.list_tail.comp hcs))
      refine htot.of_eq fun a => ?_
      dsimp only
      split_ifs with hi
      · simp only [List.getD, List.getElem?_eq_getElem hi, Option.getD_some]
      · cases cacheLookup _ a.2.2.1 <;> rfl
    have hiter : Primrec (fun w : Word =>
        Nat.iterate (fun triple : Word × List (Nat × Bool) × Word =>
          let x := (unpairWord w).1
          let st := triple.1
          let cache := triple.2.1
          let coins := triple.2.2
          let q := (makeQP.eval (pairWord x st)).take (qLen.eval x.length)
          let idx := wordToNat q
          let coin := coins.headD false
          let restCoins := coins.tail
          let (ans, cache') :=
            if hi : idx < p.length then (p[idx], cache)
            else
              match cacheLookup idx cache with
              | some b => (b, cache)
              | none => (coin, (idx, coin) :: cache)
          let st' := stepSP.eval (pairWord x (pairWord st [ans]))
          (st', cache', restCoins))
          (qBound.eval (unpairWord w).1.length) (initP.eval (unpairWord w).1, [], (unpairWord w).2)) :=
      Primrec.nat_iterate ((primrec_polyBound_eval qBound).comp (Primrec.list_length.comp hx))
        (Primrec.pair (ihI.comp hx) (Primrec.pair (Primrec.const []) hcoins)) hstep
    have hiter_eq : ∀ (x : Word) (k : Nat) (st : Word) (cache : List (Nat × Bool)) (coins : Word),
        (Nat.iterate (fun triple : Word × List (Nat × Bool) × Word =>
          let q := (makeQP.eval (pairWord x triple.1)).take (qLen.eval x.length)
          let idx := wordToNat q
          let coin := triple.2.2.headD false
          let restCoins := triple.2.2.tail
          let (ans, cache') :=
            if hi : idx < p.length then (p[idx], triple.2.1)
            else
              match cacheLookup idx triple.2.1 with
              | some b => (b, triple.2.1)
              | none => (coin, (idx, coin) :: triple.2.1)
          let st' := stepSP.eval (pairWord x (pairWord triple.1 [ans]))
          (st', cache', restCoins)) k (st, cache, coins)).1 =
        lazySimLoop (qLen.eval x.length) makeQP.eval stepSP.eval p x k st cache coins := by
      intro x k; induction k with
      | zero => intro _ _ _; rfl
      | succ k ihk =>
        intro st cache coins
        rw [Function.iterate_succ_apply]
        exact ihk _ _ _
    exact (ihF.comp (primrec_pairWord.comp hx (Primrec.fst.comp hiter))).of_eq fun w => by
      dsimp only [WordProg.eval]
      rw [hiter_eq]
  | queryAddrFromState =>
    have hx : Primrec (fun w : Word => (unpairWord w).1) := Primrec.fst.comp primrec_unpairWord
    have hctr : Primrec (fun w : Word => (unpairWord (unpairWord w).2).1) :=
      Primrec.fst.comp (primrec_unpairWord.comp (Primrec.snd.comp primrec_unpairWord))
    exact primrec_pairWord.comp hx hctr
  | appendBitIncCounter =>
    have hrest : Primrec (fun w : Word => (unpairWord w).2) := Primrec.snd.comp primrec_unpairWord
    have hst : Primrec (fun w : Word => (unpairWord (unpairWord w).2).1) :=
      Primrec.fst.comp (primrec_unpairWord.comp hrest)
    have hansW : Primrec (fun w : Word => (unpairWord (unpairWord w).2).2) :=
      Primrec.snd.comp (primrec_unpairWord.comp hrest)
    have hctr : Primrec (fun w : Word => (unpairWord (unpairWord (unpairWord w).2).1).1) :=
      Primrec.fst.comp (primrec_unpairWord.comp hst)
    have hbits : Primrec (fun w : Word => (unpairWord (unpairWord (unpairWord w).2).1).2) :=
      Primrec.snd.comp (primrec_unpairWord.comp hst)
    have hans : Primrec (fun w : Word => ((unpairWord (unpairWord w).2).2).headD false) :=
      primrec_word_headD.comp hansW
    exact primrec_pairWord.comp
      (primrec_natToWord.comp (Primrec.succ.comp (primrec_wordToNat.comp hctr)))
      (Primrec.list_append.comp hbits (Primrec.list_cons.comp hans (Primrec.const [])))
  | runOnCollectedBits body ihb =>
    have hx : Primrec (fun w : Word => (unpairWord w).1) := Primrec.fst.comp primrec_unpairWord
    have hbits : Primrec (fun w : Word => (unpairWord (unpairWord w).2).2) :=
      Primrec.snd.comp (primrec_unpairWord.comp (Primrec.snd.comp primrec_unpairWord))
    exact ihb.comp (primrec_pairWord.comp hx hbits)

/-- `Primrec` for `WordProg.accepts P`. -/
theorem primrec_wordProg_accepts (P : WordProg) : Primrec P.accepts :=
  primrec_word_headD.comp (primrec_wordProg_eval P)

/-- `Primrec₂` for evaluating an `OracleWordProg M` on a finite prefix oracle `ofPrefix pref`. -/
theorem primrec_oracleWordProg_accepts_prefix (M : OracleWordProg) :
    Primrec₂ (fun (pref : Prefix) (x : Word) => M.accepts (ofPrefix pref) x) := by
  have hstep : Primrec (fun a : (Prefix × Word) × Word =>
      let pref := a.1.1
      let x := a.1.2
      let st := a.2
      let q := (M.makeQuery.eval (pairWord x st)).take (M.queryLen.eval x.length)
      let ans := pref.getD (wordToNat q) false
      M.stepState.eval (pairWord x (pairWord st [ans]))) := by
    have hpref : Primrec (fun a : (Prefix × Word) × Word => a.1.1) := Primrec.fst.comp Primrec.fst
    have hx : Primrec (fun a : (Prefix × Word) × Word => a.1.2) := Primrec.snd.comp Primrec.fst
    have hst : Primrec (fun a : (Prefix × Word) × Word => a.2) := Primrec.snd
    have hq : Primrec (fun a : (Prefix × Word) × Word =>
        (M.makeQuery.eval (pairWord a.1.2 a.2)).take (M.queryLen.eval a.1.2.length)) :=
      Primrec.list_take.comp ((primrec_polyBound_eval M.queryLen).comp (Primrec.list_length.comp hx))
        ((primrec_wordProg_eval M.makeQuery).comp (primrec_pairWord.comp hx hst))
    have hans : Primrec (fun a : (Prefix × Word) × Word =>
        a.1.1.getD (wordToNat ((M.makeQuery.eval (pairWord a.1.2 a.2)).take
          (M.queryLen.eval a.1.2.length))) false) :=
      (Primrec.list_getD false).comp hpref (primrec_wordToNat.comp hq)
    exact (primrec_wordProg_eval M.stepState).comp
      (primrec_pairWord.comp hx (primrec_pairWord.comp hst
        (Primrec.list_cons.comp hans (Primrec.const []))))
  have hiter : Primrec (fun p : Prefix × Word =>
      Nat.iterate (fun st : Word =>
        let q := (M.makeQuery.eval (pairWord p.2 st)).take (M.queryLen.eval p.2.length)
        let ans := p.1.getD (wordToNat q) false
        M.stepState.eval (pairWord p.2 (pairWord st [ans])))
        (M.queryBound.eval p.2.length) (M.initState.eval p.2)) :=
    Primrec.nat_iterate
      ((primrec_polyBound_eval M.queryBound).comp (Primrec.list_length.comp Primrec.snd))
      ((primrec_wordProg_eval M.initState).comp Primrec.snd) hstep
  have hiter_eq : ∀ (pref x : Word) (k : Nat) (st : Word),
      Nat.iterate (fun st : Word =>
        let q := (M.makeQuery.eval (pairWord x st)).take (M.queryLen.eval x.length)
        let ans := pref.getD (wordToNat q) false
        M.stepState.eval (pairWord x (pairWord st [ans]))) k st =
      oracleLoop (M.queryLen.eval x.length) M.makeQuery.eval M.stepState.eval (ofPrefix pref) x k st := by
    intro pref x k; induction k with
    | zero => intro _; rfl
    | succ k ihk =>
      intro st
      rw [Function.iterate_succ_apply, ihk]
      rfl
  have hout : Primrec (fun p : Prefix × Word =>
      (M.finishOut.eval (pairWord p.2 (oracleLoop (M.queryLen.eval p.2.length)
        M.makeQuery.eval M.stepState.eval (ofPrefix p.1) p.2
        (M.queryBound.eval p.2.length) (M.initState.eval p.2)))).headD false) := by
    have hfin := (primrec_wordProg_accepts M.finishOut).comp (primrec_pairWord.comp Primrec.snd hiter)
    exact hfin.of_eq fun p => by
      dsimp only [WordProg.accepts]
      rw [hiter_eq]
  exact Primrec₂.mk hout

/-- Every `InNP` language is computable (`IsComputableLang`). -/
theorem inNP_isComputableLang {L : Lang} (hL : InNP L) : IsComputableLang L := by
  obtain ⟨V, wBound, hV⟩ := hL
  have hpred : PrimrecPred (fun x : Word =>
      ∃ w ∈ allWordsOfLen (wBound.eval x.length), V.accepts (pairWord x w) = true) :=
    (PrimrecRel.exists_mem_list (α := Word) (β := Word)
      (R := fun w x => V.accepts (pairWord x w) = true)
      (Primrec.eq.comp ((primrec_wordProg_accepts V).comp (primrec_pairWord.comp Primrec.snd Primrec.fst))
        (Primrec.const true))).comp
      (primrec_allWordsOfLen.comp ((primrec_polyBound_eval wBound).comp Primrec.list_length))
      Primrec.id
  have hprim : Primrec L := by
    refine (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun x => ?_
    have hiff : L x = true ↔ ∃ w ∈ allWordsOfLen (wBound.eval x.length), V.accepts (pairWord x w) = true := by
      rw [hV x]; constructor
      · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_allWordsOfLen_iff _ _).mpr hw, hacc⟩
      · rintro ⟨w, hw, hacc⟩; exact ⟨w, (mem_allWordsOfLen_iff _ _).mp hw, hacc⟩
    by_cases h : ∃ w ∈ allWordsOfLen (wBound.eval x.length), V.accepts (pairWord x w) = true
    · simp [h, hiff.mpr h]
    · have hF : L x = false := Bool.eq_false_iff.mpr (fun ht => h (hiff.mp ht))
      simp [h, hF]
  exact hprim.to_comp

/-- Every `InBPP` language is computable (`IsComputableLang`). -/
theorem inBPP_isComputableLang {L : Lang} (hL : InBPP L) : IsComputableLang L := by
  obtain ⟨B, rBound, hB⟩ := hL
  have hcnt : Primrec (fun x : Word =>
      countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r))) := by
    have hfilt : Primrec (fun x : Word =>
        (allWordsOfLen (rBound.eval x.length)).filter (fun r => B.accepts (pairWord x r))) := by
      refine (Primrec.listFilterMap
        (g := fun (x r : Word) => if B.accepts (pairWord x r) = true then some r else none)
        (primrec_allWordsOfLen.comp ((primrec_polyBound_eval rBound).comp Primrec.list_length))
        (Primrec₂.mk (Primrec.ite
          (Primrec.eq.comp ((primrec_wordProg_accepts B).comp primrec_pairWord) (Primrec.const true))
          (Primrec.option_some.comp Primrec.snd) (Primrec.const none)))).of_eq fun x => ?_
      induction allWordsOfLen (rBound.eval x.length) with
      | nil => rfl
      | cons r rs ih =>
        simp only [List.filterMap_cons, List.filter_cons]
        cases B.accepts (pairWord x r) <;> simp [ih]
    exact Primrec.list_length.comp hfilt
  have hmaj : PrimrecPred (fun x : Word =>
      2 ^ (rBound.eval x.length) < 2 * countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r))) :=
    Primrec.nat_lt.comp
      (primrec_nat_pow.comp (Primrec.const 2) ((primrec_polyBound_eval rBound).comp Primrec.list_length))
      (Primrec.nat_mul.comp (Primrec.const 2) hcnt)
  have hprim : Primrec L := by
    refine (Primrec.ite hmaj (Primrec.const true) (Primrec.const false)).of_eq fun x => ?_
    have hBx := hB x
    cases hLx : L x with
    | true =>
      have hpos : 0 < 2 ^ (rBound.eval x.length) := Nat.one_le_two_pow
      have hEq : countTrueWords (rBound.eval x.length) (fun r => decide (B.accepts (pairWord x r) = true)) =
          countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r)) := by
        unfold countTrueWords; congr 1
        refine List.filter_congr fun r _ => by cases B.accepts (pairWord x r) <;> rfl
      rw [hLx, hEq] at hBx
      have hgt : 2 ^ (rBound.eval x.length) <
          2 * countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r)) := by omega
      simp [hgt]
    | false =>
      have hsum : countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r)) +
          countTrueWords (rBound.eval x.length) (fun r => decide (B.accepts (pairWord x r) = false)) =
          2 ^ (rBound.eval x.length) := by
        unfold countTrueWords
        have hlen := allWordsOfLen_length (rBound.eval x.length)
        have hpart : ∀ l : List Word,
            (l.filter (fun r => B.accepts (pairWord x r))).length +
            (l.filter (fun r => decide (B.accepts (pairWord x r) = false))).length = l.length := by
          intro l; induction l with
          | nil => rfl
          | cons r rs ih =>
            simp only [List.filter_cons]
            cases B.accepts (pairWord x r)
            · simp only [Bool.false_eq_true, ↓reduceIte, decide_true, List.length_cons]
              omega
            · simp only [↓reduceIte, List.length_cons]
              have hdecF : decide (true = false) = false := rfl
              rw [hdecF]; simp only [Bool.false_eq_true, ↓reduceIte]; omega
        rw [hpart, hlen]
      rw [hLx] at hBx
      have hnot : ¬ (2 ^ (rBound.eval x.length) <
          2 * countTrueWords (rBound.eval x.length) (fun r => B.accepts (pairWord x r))) := by omega
      simp [hnot]
  exact hprim.to_comp

/-- Injective encoding of `PolyBound` into `Nat`. -/
def encodePolyBound (p : PolyBound) : Nat :=
  Nat.pair p.coeff p.deg

/-- `encodePolyBound` is injective. -/
theorem encodePolyBound_injective : Function.Injective encodePolyBound := by
  intro a b h
  have := congrArg Nat.unpair h
  simp only [encodePolyBound, Nat.unpair_pair, Prod.mk.injEq] at this
  cases a; cases b; cases this.1; cases this.2; rfl

/-- Injective encoding of `WordProg` into `Nat` (proving `Countable WordProg`). -/
def encodeWordProg : WordProg → Nat
  | .id => Nat.pair 0 0
  | .const c => Nat.pair 1 (wordToNat c)
  | .comp f g => Nat.pair 2 (Nat.pair (encodeWordProg f) (encodeWordProg g))
  | .pair f g => Nat.pair 3 (Nat.pair (encodeWordProg f) (encodeWordProg g))
  | .fst => Nat.pair 4 0
  | .snd => Nat.pair 5 0
  | .append f g => Nat.pair 6 (Nat.pair (encodeWordProg f) (encodeWordProg g))
  | .eqWord f g => Nat.pair 7 (Nat.pair (encodeWordProg f) (encodeWordProg g))
  | .iteHead c t e => Nat.pair 8 (Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e)))
  | .notHead => Nat.pair 9 0
  | .takeConst k f => Nat.pair 10 (Nat.pair k (encodeWordProg f))
  | .takePoly b f => Nat.pair 11 (Nat.pair (encodePolyBound b) (encodeWordProg f))
  | .natAddConst m f => Nat.pair 12 (Nat.pair m (encodeWordProg f))
  | .finTable tbl f => Nat.pair 13 (Nat.pair (Encodable.encode tbl) (encodeWordProg f))
  | .memList ws => Nat.pair 14 (Encodable.encode ws)
  | .memNatList fl f => Nat.pair 15 (Nat.pair (Encodable.encode fl) (encodeWordProg f))
  | .majTrials b t r => Nat.pair 16 (Nat.pair (encodeWordProg b) (Nat.pair (encodePolyBound t) (encodePolyBound r)))
  | .lazySim qB qL iP mP sP fP p =>
    Nat.pair 17 (Nat.pair (Nat.pair (encodePolyBound qB) (encodePolyBound qL))
      (Nat.pair (Nat.pair (encodeWordProg iP) (encodeWordProg mP))
        (Nat.pair (Nat.pair (encodeWordProg sP) (encodeWordProg fP)) (wordToNat p))))
  | .queryAddrFromState => Nat.pair 18 0
  | .appendBitIncCounter => Nat.pair 19 0
  | .runOnCollectedBits b => Nat.pair 20 (encodeWordProg b)

/-- `encodeWordProg` is injective. -/
theorem encodeWordProg_injective : Function.Injective encodeWordProg := by
  intro a
  induction a with
  | id => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | const c =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    exact congrArg WordProg.const (wordToNat_injective h)
  | comp f g ihf ihg =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihf h.1, ihg h.2]
  | pair f g ihf ihg =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihf h.1, ihg h.2]
  | fst => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | snd => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | append f g ihf ihg =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihf h.1, ihg h.2]
  | eqWord f g ihf ihg =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihf h.1, ihg h.2]
  | iteHead c t e ihc iht ihe =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihc h.1, iht h.2.1, ihe h.2.2]
  | notHead => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | takeConst k f ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [h.1, ihf h.2]
  | takePoly bd f ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [encodePolyBound_injective h.1, ihf h.2]
  | natAddConst m f ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [h.1, ihf h.2]
  | finTable tbl f ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [h.1, ihf h.2]
  | memList ws =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [h]
  | memNatList fl f ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [h.1, ihf h.2]
  | majTrials bd t r ihb =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihb h.1, encodePolyBound_injective h.2.1, encodePolyBound_injective h.2.2]
  | lazySim qB qL iP mP sP fP p ihi ihm ihs ihf =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [encodePolyBound_injective h.1.1, encodePolyBound_injective h.1.2,
      ihi h.2.1.1, ihm h.2.1.2, ihs h.2.2.1.1, ihf h.2.2.1.2, wordToNat_injective h.2.2.2]
  | queryAddrFromState => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | appendBitIncCounter => intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h; rfl
  | runOnCollectedBits bd ihb =>
    intro b h; cases b <;> simp [encodeWordProg, Nat.pair_eq_pair] at h
    rw [ihb h]

/-- `PolyBound` is countable. -/
instance instCountablePolyBound : Countable PolyBound :=
  encodePolyBound_injective.countable

/-- `WordProg` is countable. -/
instance instCountableWordProg : Countable WordProg :=
  encodeWordProg_injective.countable

/-- Injective encoding of `OracleWordProg` into `Nat`. -/
def encodeOracleWordProg (M : OracleWordProg) : Nat :=
  Nat.pair (Nat.pair (encodePolyBound M.queryBound) (encodePolyBound M.queryLen))
    (Nat.pair (Nat.pair (encodeWordProg M.initState) (encodeWordProg M.makeQuery))
      (Nat.pair (encodeWordProg M.stepState) (encodeWordProg M.finishOut)))

/-- `encodeOracleWordProg` is injective. -/
theorem encodeOracleWordProg_injective : Function.Injective encodeOracleWordProg := by
  intro a b h
  cases a; cases b
  simp only [encodeOracleWordProg, Nat.pair_eq_pair] at h
  congr 1
  · exact encodePolyBound_injective h.1.1
  · exact encodePolyBound_injective h.1.2
  · exact encodeWordProg_injective h.2.1.1
  · exact encodeWordProg_injective h.2.1.2
  · exact encodeWordProg_injective h.2.2.1
  · exact encodeWordProg_injective h.2.2.2

/-- `OracleWordProg` is countable. -/
instance instCountableOracleWordProg : Countable OracleWordProg :=
  encodeOracleWordProg_injective.countable

/-- `{O | OracleInP O L}` is closed under finite variations. -/
theorem oracleInP_closedUnderFiniteVariations (L : Lang) :
    ClosedUnderFiniteVariations {O : Seq | OracleInP O L} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · rintro ⟨M, hM⟩
    refine ⟨patchOracleProg F M, fun x => ?_⟩
    simp only [OracleWordProg.accepts, patchOracleProg_eval, xorPatch_xorPatch]
    exact hM x
  · rintro ⟨M, hM⟩
    refine ⟨patchOracleProg F M, fun x => ?_⟩
    simp only [OracleWordProg.accepts, patchOracleProg_eval]
    exact hM x

/-- `{O | OracleInP O L}` is closed under prefix shifts. -/
theorem oracleInP_closedUnderPrefixShifts (L : Lang) :
    ClosedUnderPrefixShifts {O : Seq | OracleInP O L} := by
  intro m O ⟨M, hM⟩
  refine ⟨shiftOracleProg m M, fun x => ?_⟩
  simp only [OracleWordProg.accepts, shiftOracleProg_eval]
  exact hM x

/-- `{O | OracleInNP O L}` is closed under finite variations. -/
theorem oracleInNP_closedUnderFiniteVariations (L : Lang) :
    ClosedUnderFiniteVariations {O : Seq | OracleInNP O L} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · rintro ⟨M, wB, hM⟩
    refine ⟨patchOracleProg F M, wB, fun x => ?_⟩
    simp only [OracleWordProg.accepts, patchOracleProg_eval, xorPatch_xorPatch]
    exact hM x
  · rintro ⟨M, wB, hM⟩
    refine ⟨patchOracleProg F M, wB, fun x => ?_⟩
    simp only [OracleWordProg.accepts, patchOracleProg_eval]
    exact hM x

/-- `{O | OracleInNP O L}` is closed under prefix shifts. -/
theorem oracleInNP_closedUnderPrefixShifts (L : Lang) :
    ClosedUnderPrefixShifts {O : Seq | OracleInNP O L} := by
  intro m O ⟨M, wB, hM⟩
  refine ⟨shiftOracleProg m M, wB, fun x => ?_⟩
  simp only [OracleWordProg.accepts, shiftOracleProg_eval]
  exact hM x

/-- `{O | OracleInPH O L}` is closed under finite variations. -/
theorem oracleInPH_closedUnderFiniteVariations (L : Lang) :
    ClosedUnderFiniteVariations {O : Seq | OracleInPH O L} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · rintro ⟨k, M, wB, hM⟩
    refine ⟨k, patchOracleProg F M, wB, fun x => ?_⟩
    have hEq : (patchOracleProg F M).accepts (xorPatch F A) = M.accepts A := by
      funext y; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [hEq]; exact hM x
  · rintro ⟨k, M, wB, hM⟩
    refine ⟨k, patchOracleProg F M, wB, fun x => ?_⟩
    have hEq : (patchOracleProg F M).accepts A = M.accepts (xorPatch F A) := by
      funext y; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [hEq]; exact hM x

/-- `{O | OracleInPH O L}` is closed under prefix shifts. -/
theorem oracleInPH_closedUnderPrefixShifts (L : Lang) :
    ClosedUnderPrefixShifts {O : Seq | OracleInPH O L} := by
  intro m O ⟨k, M, wB, hM⟩
  refine ⟨k, shiftOracleProg m M, wB, fun x => ?_⟩
  have hEq : (shiftOracleProg m M).accepts O = M.accepts (shiftSeq m O) := by
    funext y; simp [OracleWordProg.accepts, shiftOracleProg_eval]
  rw [hEq]; exact hM x

/-- `{O | OracleInPSPACE O L}` is closed under finite variations. -/
theorem oracleInPSPACE_closedUnderFiniteVariations (L : Lang) :
    ClosedUnderFiniteVariations {O : Seq | OracleInPSPACE O L} := by
  intro A B hdiff
  obtain ⟨F, rfl⟩ := (finiteDiff_iff_exists_xorPatch A B).mp hdiff
  constructor
  · rintro ⟨M, dB, hM⟩
    refine ⟨patchOracleProg F M, dB, fun x => ?_⟩
    have hEq : (fun w => (patchOracleProg F M).accepts (xorPatch F A) (pairWord x w)) =
        (fun w => M.accepts A (pairWord x w)) := by
      funext w; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [hEq]; exact hM x
  · rintro ⟨M, dB, hM⟩
    refine ⟨patchOracleProg F M, dB, fun x => ?_⟩
    have hEq : (fun w => (patchOracleProg F M).accepts A (pairWord x w)) =
        (fun w => M.accepts (xorPatch F A) (pairWord x w)) := by
      funext w; simp [OracleWordProg.accepts, patchOracleProg_eval]
    rw [hEq]; exact hM x

/-- `{O | OracleInPSPACE O L}` is closed under prefix shifts. -/
theorem oracleInPSPACE_closedUnderPrefixShifts (L : Lang) :
    ClosedUnderPrefixShifts {O : Seq | OracleInPSPACE O L} := by
  intro m O ⟨M, dB, hM⟩
  refine ⟨shiftOracleProg m M, dB, fun x => ?_⟩
  have hEq : (fun w => (shiftOracleProg m M).accepts O (pairWord x w)) =
      (fun w => M.accepts (shiftSeq m O) (pairWord x w)) := by
    funext w; simp [OracleWordProg.accepts, shiftOracleProg_eval]
  rw [hEq]; exact hM x

end PNP.BLW94
