/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import PNP.BinaryMachine
import PNP.MW18EasyWitnessForNPAndNQPCore
import PNP.OracleCircuit

/-!
# Sublinear-Query Witness Refuter (`AFS^T`) and Almost-Everywhere `NTIME` Hierarchy

This module formalizes Section 4.1 (`Definition 4.2`, `Lemmas 4.3–4.5`) and `Theorem 1.12` of
Lijie Chen, Xin Lyu, and R. Ryan Williams, *Almost Everywhere Circuit Lower Bounds from
Non-Trivial Derandomization*, *FOCS '20* (`doi:10.1109/focs46700.2020.00009`), extending the
sublinear-witness almost-everywhere nondeterministic time hierarchy of Lance Fortnow and
Rahul Santhanam, *New Non-Uniform Lower Bounds for Uniform Classes*, *CCC '16*
(`doi:10.4230/LIPIcs.CCC.2016.19`):

1. **Binary Word Ordering, Sublinear Binary Search, and Prefix Witness Search (`Section 1`):**
   - Defines big-endian binary word indexing (`wordToNat`, `natToWord`), proves exact length,
     modulus, and round-trip bijections (`wordToNat_natToWord`, `natToWord_wordToNat`), and
     proves finite existential quantification over `g`-bit words (`existsWordOfLen`).
   - Implements `binarySearchMismatch` on any Boolean sequence `seq` over `[lo, hi]` with
     `seq lo = true` and `seq hi = false`, proving exact mismatch detection in at most
     `Nat.log2 (hi - lo) + 1` queries (`O(log m)` over domain size `m`).
   - Implements adaptive bit-by-bit prefix search (`lexFirstWitness`) recovering a valid
     (and lexicographically first) `g`-bit witness in at most `g` prefix-extension queries.
2. **Clocked `NTIMEGUESS`, Universal Diagonalizer `AFS^T`, and `Theorem 1.12` (`Section 2`):**
   - Formalizes concrete `PNP.BinaryMachine.Program`-backed nondeterministic guessing machines
     (`InNTIMEGUESS`, `InIONTIMEGUESS`) and little-`o` vs. clock dominance (`IsLittleO`).
   - Defines the explicit linear-shift universal diagonalizer `afsLang T` (`AFS^T`) and clocked
     verifier `afsVerifier T`, proving `afsLang T ∈ NTIME[T]` (`afsLang_inNTIME`) whenever `T`
     dominates `n / 10`.
   - Constructs the explicit adaptive `NP`-oracle refuter `afsRefuter` (`Lemmas 4.3–4.5`), proves
     universal soundness (`afsRefuter_sound`: at most `n + n / 10 + 3` queries and always refutes
     `M` against `afsLang T`), and derives `Theorem 1.12` (`clw20_thm1_12_ae_sublinear_ntime_hierarchy`:
     `NTIME[T] ⊄ i.o.-NTIMEGUESS[o(T), n / 10]`).
3. **Sublinear-Query Refuter Interface, One-Sided Witness Recovery, and `decide` Tests (`Section 3`):**
   - Packages `SublinearRefuter` (`Definition 4.2`, `O(log m)` queries over `m = 2^n` strings) and
     instantiates `afsSublinearRefuter`.
   - Proves lexicographic minimality of the recovered witness in Case 1, one-sided refutation soundness
     (`afsLang T x_n = true ∧ ¬ M.accepts x_n` whenever `M` never falsely accepts), and concrete
     kernel-checked `decide` sanity tests on `wordToNat`, `natToWord`, `binarySearchMismatch`,
     `lexFirstWitness`, `afsLang`, and `afsRefuter`.

**Scope boundary.** Every combinatorial bijection, binary-search query bound, `BinaryMachine`
simulation monotonicity, `AFS^T` diagonalization, and `NP`-oracle refuter correctness proof is
unconditional in Lean (`[propext, Classical.choice, Quot.sound]`). Asymptotic machine-simulation
overhead is isolated cleanly in the `IsClockDominated` hypothesis (`IsLittleO.toClockDominated`
supplies `t n ≤ T n` from `t = o(T)`).
-/

set_option autoImplicit false

namespace PNP.SublinearWitnessRefuterCore

open PNP.BinaryMachine (decodeProgram evalCode evaluate_spec)
open PNP.MW18EasyWitnessForNPAndNQPCore (NDVerifier InNTIME)
open PNP.OracleCircuit (unary parseUnary unary_length parseUnary_append parseUnary_sound)

/-- Binary input/witness word (`List Bool`), aliased from `PNP.OracleCircuit.Word`. -/
abbrev Word := PNP.OracleCircuit.Word

/-! ## Section 1: Big-Endian Word Ordering, `O(log m)` Binary Search, and Prefix Witness Search -/

section BinarySearchAndWitness

/-- Interprets a binary word as a natural number in big-endian (lexicographic) order. -/
def wordToNat (w : Word) : Nat :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

private theorem foldl_wordToNat_shift (w : Word) (a : Nat) :
    w.foldl (fun acc b => 2 * acc + if b then 1 else 0) a =
      a * 2 ^ w.length + wordToNat w := by
  induction w generalizing a with
  | nil => simp [wordToNat]
  | cons b ws ih =>
      simp only [List.foldl_cons, wordToNat, List.length_cons]
      rw [ih (2 * a + if b then 1 else 0), ih (2 * 0 + if b then 1 else 0)]
      rw [Nat.pow_succ]
      ring

/-- Splitting `wordToNat` at `cons`. -/
theorem wordToNat_cons (b : Bool) (w : Word) :
    wordToNat (b :: w) = (if b then 1 else 0) * 2 ^ w.length + wordToNat w := by
  unfold wordToNat
  simp only [List.foldl_cons]
  rw [foldl_wordToNat_shift]
  simp [wordToNat]

/-- Splitting `wordToNat` at `append`. -/
theorem wordToNat_append (w₁ w₂ : Word) :
    wordToNat (w₁ ++ w₂) = wordToNat w₁ * 2 ^ w₂.length + wordToNat w₂ := by
  unfold wordToNat
  rw [List.foldl_append]
  exact foldl_wordToNat_shift w₂ (w₁.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0)

/-- Strictly bounded range of `wordToNat`: every word `w` satisfies `wordToNat w < 2 ^ w.length`. -/
theorem wordToNat_lt_two_pow (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => decide
  | cons b ws ih =>
      rw [wordToNat_cons, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Big-endian binary representation of `k mod 2^len` as a `Word` of exact length `len`. -/
def natToWord : Nat → Nat → Word
  | 0, _ => []
  | len + 1, k => natToWord len (k / 2) ++ [decide (k % 2 = 1)]

/-- `natToWord len k` always has exact length `len`. -/
@[simp] theorem natToWord_length (len k : Nat) : (natToWord len k).length = len := by
  induction len generalizing k with
  | zero => rfl
  | succ len ih => simp [natToWord, ih]

/-- `wordToNat (natToWord len k) = k % 2 ^ len` for every `len` and `k`. -/
theorem wordToNat_natToWord (len k : Nat) :
    wordToNat (natToWord len k) = k % 2 ^ len := by
  induction len generalizing k with
  | zero => simp [natToWord, wordToNat, Nat.mod_one]
  | succ len ih =>
      rw [natToWord, wordToNat_append, ih (k / 2)]
      simp only [List.length_singleton, Nat.pow_one]
      have hbit : wordToNat [decide (k % 2 = 1)] = k % 2 := by
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk <;> simp [hk, wordToNat]
      rw [hbit]
      have hdiv : 2 * (k / 2) + k % 2 = k := Nat.div_add_mod k 2
      have hmul : k / 2 = 2 ^ len * (k / 2 / 2 ^ len) + k / 2 % 2 ^ len :=
        (Nat.div_add_mod (k / 2) (2 ^ len)).symm
      have hk_eq : k = (2 ^ len * 2) * (k / 2 / 2 ^ len) + (k / 2 % 2 ^ len * 2 + k % 2) := by
        linarith
      have hrem_lt : k / 2 % 2 ^ len * 2 + k % 2 < 2 ^ len * 2 := by
        have h1 := Nat.mod_lt (k / 2) (Nat.two_pow_pos len)
        have h2 := Nat.mod_lt k (by decide : 0 < 2)
        omega
      rw [Nat.pow_succ]
      conv_rhs => rw [hk_eq]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

/-- Exact inverse `wordToNat (natToWord len k) = k` whenever `k < 2 ^ len`. -/
theorem wordToNat_natToWord_of_lt {len k : Nat} (hk : k < 2 ^ len) :
    wordToNat (natToWord len k) = k := by
  rw [wordToNat_natToWord, Nat.mod_eq_of_lt hk]

/-- Injectivity of `wordToNat` on fixed-length words via right-to-left reconstruction. -/
theorem natToWord_wordToNat (w : Word) : natToWord w.length (wordToNat w) = w := by
  induction w using List.reverseRecOn with
  | nil => rfl
  | append_singleton ws b ih =>
      rw [List.length_append, List.length_singleton, natToWord, wordToNat_append]
      simp only [List.length_singleton, Nat.pow_one]
      have hb : wordToNat [b] = if b then 1 else 0 := by cases b <;> rfl
      rw [hb]
      have hdiv : (wordToNat ws * 2 + if b then 1 else 0) / 2 = wordToNat ws := by
        cases b
        · simp
        · simp; omega
      have hmod : (wordToNat ws * 2 + if b then 1 else 0) % 2 = if b then 1 else 0 := by
        cases b <;> simp
      rw [hdiv, hmod, ih]
      cases b <;> rfl

private theorem replicate_snoc (n : Nat) (b : Bool) :
    List.replicate (n + 1) b = List.replicate n b ++ [b] := by
  induction n with
  | zero => rfl
  | succ n ih =>
      conv_lhs => rw [List.replicate_succ, ih]
      simp [List.replicate_succ]

/-- `natToWord len 0` is the all-zeros word `0^len`. -/
theorem natToWord_zero (len : Nat) : natToWord len 0 = List.replicate len false := by
  induction len with
  | zero => rfl
  | succ len ih =>
      rw [natToWord, Nat.zero_div, Nat.zero_mod, ih, replicate_snoc]
      rfl

/-- `natToWord len (2 ^ len - 1)` is the all-ones word `1^len`. -/
theorem natToWord_all_ones (len : Nat) :
    natToWord len (2 ^ len - 1) = List.replicate len true := by
  induction len with
  | zero => rfl
  | succ len ih =>
      rw [natToWord]
      have hpos : 1 ≤ 2 ^ len := Nat.one_le_two_pow
      have hdiv : (2 ^ (len + 1) - 1) / 2 = 2 ^ len - 1 := by
        rw [Nat.pow_succ]; omega
      have hmod : (2 ^ (len + 1) - 1) % 2 = 1 := by
        rw [Nat.pow_succ]; omega
      rw [hdiv, hmod, ih, replicate_snoc]
      rfl

/-- `wordToNat (List.replicate m false) = 0`. -/
@[simp] theorem wordToNat_replicate_false (m : Nat) :
    wordToNat (List.replicate m false) = 0 := by
  rw [← natToWord_zero, wordToNat_natToWord_of_lt (Nat.two_pow_pos m)]

/-- `wordToNat (List.replicate m true) = 2 ^ m - 1`. -/
@[simp] theorem wordToNat_replicate_true (m : Nat) :
    wordToNat (List.replicate m true) = 2 ^ m - 1 := by
  rw [← natToWord_all_ones, wordToNat_natToWord_of_lt]
  have : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  omega

/-- Appending `r` zeros multiplies `wordToNat` by `2 ^ r`. -/
theorem wordToNat_append_zeros (w : Word) (r : Nat) :
    wordToNat (w ++ List.replicate r false) = wordToNat w * 2 ^ r := by
  rw [wordToNat_append, List.length_replicate, wordToNat_replicate_false, Nat.add_zero]

/-- Computable existential check over all `g`-bit words `{0, 1}^g`. -/
def existsWordOfLen : Nat → (Word → Bool) → Bool
  | 0, P => P []
  | g + 1, P =>
      existsWordOfLen g (fun w => P (false :: w)) ||
      existsWordOfLen g (fun w => P (true :: w))

/-- Soundness and completeness of `existsWordOfLen` with respect to length-`g` witnesses. -/
theorem existsWordOfLen_iff :
    ∀ (g : Nat) (P : Word → Bool),
      existsWordOfLen g P = true ↔ ∃ w : Word, w.length = g ∧ P w = true
  | 0, P => by
      constructor
      · intro h; exact ⟨[], rfl, h⟩
      · rintro ⟨w, hlen, hp⟩
        cases w with
        | nil => exact hp
        | cons _ _ => simp at hlen
  | g + 1, P => by
      simp only [existsWordOfLen, Bool.or_eq_true, existsWordOfLen_iff]
      constructor
      · rintro (⟨w, hw, hp⟩ | ⟨w, hw, hp⟩)
        · exact ⟨false :: w, by simp [hw], hp⟩
        · exact ⟨true :: w, by simp [hw], hp⟩
      · rintro ⟨w, hlen, hp⟩
        cases w with
        | nil => simp at hlen
        | cons b ws =>
            cases b
            · exact Or.inl ⟨ws, by simp at hlen; exact hlen, hp⟩
            · exact Or.inr ⟨ws, by simp at hlen; exact hlen, hp⟩

/-- Structurally recursive binary search returning `(index, queriesUsed)`. -/
def binarySearchMismatchAux (seq : Nat → Bool) : Nat → Nat → Nat → Nat × Nat
  | 0, lo, _ => (lo, 0)
  | fuel + 1, lo, hi =>
      if lo + 1 < hi then
        let mid := (lo + hi) / 2
        if seq mid then
          let res := binarySearchMismatchAux seq fuel mid hi
          (res.1, res.2 + 1)
        else
          let res := binarySearchMismatchAux seq fuel lo mid
          (res.1, res.2 + 1)
      else
        (lo, 0)

/-- Sublinear-query binary search finding an adjacent `true`/`false` boundary in `seq`
on `[lo, hi]` (`O(log (hi - lo))` queries). -/
def binarySearchMismatch (seq : Nat → Bool) (lo hi : Nat) : Nat × Nat :=
  binarySearchMismatchAux seq (hi - lo) lo hi

private theorem binarySearchMismatchAux_spec (seq : Nat → Bool) :
    ∀ (q fuel lo hi : Nat), lo < hi → hi - lo ≤ 2 ^ q → hi - lo ≤ fuel →
      seq lo = true → seq hi = false →
      let res := binarySearchMismatchAux seq fuel lo hi
      lo ≤ res.1 ∧ res.1 < hi ∧ seq res.1 = true ∧ seq (res.1 + 1) = false ∧ res.2 ≤ q
  | 0, fuel, lo, hi, hlt, hpow, hfuel, hlo, hhi => by
      have hstep : hi = lo + 1 := by simp only [Nat.pow_zero] at hpow; omega
      cases fuel with
      | zero => omega
      | succ fuel' =>
          have hnot : ¬ (lo + 1 < hi) := by omega
          simp only [binarySearchMismatchAux, hnot, ↓reduceIte]
          refine ⟨le_rfl, hlt, hlo, ?_, Nat.zero_le _⟩
          simpa [hstep] using hhi
  | q + 1, fuel, lo, hi, hlt, hpow, hfuel, hlo, hhi => by
      have hfuel_pos : 0 < fuel := by omega
      obtain ⟨fuel', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hfuel_pos)
      by_cases hgap : lo + 1 < hi
      · simp only [binarySearchMismatchAux, hgap, ↓reduceIte]
        let mid := (lo + hi) / 2
        have hmid_gt : lo < mid := by dsimp [mid]; omega
        have hmid_lt : mid < hi := by dsimp [mid]; omega
        have h2pow : (2 : Nat) ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, Nat.mul_comm]
        have hleft_pow : mid - lo ≤ 2 ^ q := by dsimp [mid]; omega
        have hright_pow : hi - mid ≤ 2 ^ q := by dsimp [mid]; omega
        have hleft_fuel : mid - lo ≤ fuel' := by dsimp [mid]; omega
        have hright_fuel : hi - mid ≤ fuel' := by dsimp [mid]; omega
        cases hsm : seq mid
        · have ih := binarySearchMismatchAux_spec seq q fuel' lo mid
            hmid_gt hleft_pow hleft_fuel hlo hsm
          dsimp only [mid] at ih ⊢
          rcases ih with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨h1, lt_trans h2 hmid_lt, h3, h4, Nat.succ_le_succ h5⟩
        · have ih := binarySearchMismatchAux_spec seq q fuel' mid hi
            hmid_lt hright_pow hright_fuel hsm hhi
          dsimp only [mid] at ih ⊢
          rcases ih with ⟨h1, h2, h3, h4, h5⟩
          exact ⟨le_trans (le_of_lt hmid_gt) h1, h2, h3, h4, Nat.succ_le_succ h5⟩
      · have hstep : hi = lo + 1 := by omega
        simp only [binarySearchMismatchAux, hgap, ↓reduceIte]
        refine ⟨le_rfl, hlt, hlo, ?_, Nat.zero_le _⟩
        simpa [hstep] using hhi

/-- Exact specification of `binarySearchMismatch`: given `lo < hi` with `seq lo = true` and
`seq hi = false`, returns `(s, qs)` with `lo ≤ s < hi`, `seq s = true`, `seq (s + 1) = false`,
and `qs ≤ Nat.log2 (hi - lo) + 1`. -/
theorem binarySearchMismatch_spec (seq : Nat → Bool) (lo hi : Nat)
    (hlt : lo < hi) (hlo : seq lo = true) (hhi : seq hi = false) :
    let res := binarySearchMismatch seq lo hi
    lo ≤ res.1 ∧ res.1 < hi ∧ seq res.1 = true ∧ seq (res.1 + 1) = false ∧
      res.2 ≤ Nat.log2 (hi - lo) + 1 := by
  have hne : hi - lo ≠ 0 := by omega
  have hlog : hi - lo ≤ 2 ^ (Nat.log2 (hi - lo) + 1) :=
    le_of_lt ((Nat.log2_lt hne).mp (Nat.lt_succ_self (Nat.log2 (hi - lo))))
  exact binarySearchMismatchAux_spec seq (Nat.log2 (hi - lo) + 1) (hi - lo) lo hi
    hlt hlog le_rfl hlo hhi

/-- Adaptive bit-by-bit prefix search using at most `rem` queries to `hasExt`, trying `false`
first so the returned witness is lexicographically minimal whenever `hasExt` is prefix-exact. -/
def lexFirstWitness (hasExt : Word → Bool) (acc : Word) : Nat → Word
  | 0 => acc
  | rem + 1 =>
      if hasExt (acc ++ [false]) then
        lexFirstWitness hasExt (acc ++ [false]) rem
      else
        lexFirstWitness hasExt (acc ++ [true]) rem

/-- Exact output bit-length of `lexFirstWitness`. -/
theorem lexFirstWitness_length (hasExt : Word → Bool) (acc : Word) :
    ∀ rem : Nat, (lexFirstWitness hasExt acc rem).length = acc.length + rem
  | 0 => rfl
  | rem + 1 => by
      simp only [lexFirstWitness]
      split
      · rw [lexFirstWitness_length]; simp; omega
      · rw [lexFirstWitness_length]; simp; omega

/-- Prefix invariant: `acc` is always a prefix of `lexFirstWitness hasExt acc rem`. -/
theorem lexFirstWitness_prefix (hasExt : Word → Bool) (acc : Word) :
    ∀ rem : Nat, acc <+: lexFirstWitness hasExt acc rem
  | 0 => List.prefix_rfl
  | rem + 1 => by
      simp only [lexFirstWitness]
      split
      · exact List.IsPrefix.trans ⟨[false], rfl⟩ (lexFirstWitness_prefix hasExt (acc ++ [false]) rem)
      · exact List.IsPrefix.trans ⟨[true], rfl⟩ (lexFirstWitness_prefix hasExt (acc ++ [true]) rem)

/-- Whenever `hasExt` satisfies extension closure on lengths `< acc.length + rem` and holds at
`acc`, `lexFirstWitness hasExt acc rem` also satisfies `hasExt`. -/
theorem lexFirstWitness_spec (hasExt : Word → Bool) :
    ∀ (rem : Nat) (acc : Word),
      (∀ p : Word, p.length < acc.length + rem → hasExt p = true →
        hasExt (p ++ [false]) = true ∨ hasExt (p ++ [true]) = true) →
      hasExt acc = true →
      hasExt (lexFirstWitness hasExt acc rem) = true
  | 0, acc, _, hacc => hacc
  | rem + 1, acc, hstep, hacc => by
      simp only [lexFirstWitness]
      by_cases h0 : hasExt (acc ++ [false]) = true
      · simp only [h0, ↓reduceIte]
        refine lexFirstWitness_spec hasExt rem (acc ++ [false]) ?_ h0
        intro p hp hpe
        exact hstep p (by simp at hp; omega) hpe
      · have h0f : hasExt (acc ++ [false]) = false := Bool.eq_false_iff.mpr h0
        simp only [h0f, Bool.false_eq_true, ↓reduceIte]
        have h1 : hasExt (acc ++ [true]) = true := by
          rcases hstep acc (by omega) hacc with hfalse | htrue
          · exact False.elim (h0 hfalse)
          · exact htrue
        refine lexFirstWitness_spec hasExt rem (acc ++ [true]) ?_ h1
        intro p hp hpe
        exact hstep p (by simp at hp; omega) hpe

private theorem hasExt_prefix_of_append (hasExt : Word → Bool) (g : Nat)
    (hdown : ∀ w b, w.length < g → hasExt (w ++ [b]) = true → hasExt w = true) :
    ∀ (rest p : Word), (p ++ rest).length ≤ g → hasExt (p ++ rest) = true → hasExt p = true
  | rest, p, hlen, hok => by
      induction rest using List.reverseRecOn with
      | nil => simpa using hok
      | append_singleton rs c ih =>
          apply ih (by simp at hlen ⊢; omega)
          have hlt : (p ++ rs).length < g := by simp at hlen ⊢; omega
          exact hdown (p ++ rs) c hlt (by simpa [List.append_assoc] using hok)

/-- Lexicographic minimality of `lexFirstWitness`: no word of the same length strictly smaller
in `wordToNat` satisfies `hasExt` when `hasExt` is downward prefix-closed on length `< g`. -/
theorem lexFirstWitness_minimal (hasExt : Word → Bool) (g : Nat)
    (hdown : ∀ w b, w.length < g → hasExt (w ++ [b]) = true → hasExt w = true) :
    ∀ (rem : Nat) (acc w : Word),
      acc.length + rem = g →
      w.length = g →
      acc <+: w →
      hasExt w = true →
      wordToNat (lexFirstWitness hasExt acc rem) ≤ wordToNat w
  | 0, acc, w, hlen, hwlen, hpref, _ => by
      have hweq : acc = w := List.IsPrefix.eq_of_length hpref (by omega)
      subst hweq; exact le_rfl
  | rem + 1, acc, w, hlen, hwlen, hpref, hw => by
      obtain ⟨tail, rfl⟩ := hpref
      cases tail with
      | nil => simp at hwlen; omega
      | cons b rest =>
          have hb_ext : hasExt (acc ++ [b]) = true := by
            have hw' : hasExt ((acc ++ [b]) ++ rest) = true := by
              simpa [List.append_assoc] using hw
            have hle' : ((acc ++ [b]) ++ rest).length ≤ g := by
              simpa [List.append_assoc] using le_of_eq hwlen
            exact hasExt_prefix_of_append hasExt g hdown rest (acc ++ [b]) hle' hw'
          have hrest_len : rest.length = rem := by
            simp only [List.length_append, List.length_cons] at hwlen
            omega
          have hpref_next : ∀ x : Bool, acc ++ [x] <+: acc ++ x :: rest := fun x => by
            simp
          simp only [lexFirstWitness]
          cases b
          · have h0 : hasExt (acc ++ [false]) = true := hb_ext
            simp only [h0, ↓reduceIte]
            exact lexFirstWitness_minimal hasExt g hdown rem (acc ++ [false])
              (acc ++ false :: rest) (by simp; omega) hwlen (hpref_next false) hw
          · by_cases h0 : hasExt (acc ++ [false]) = true
            · simp only [h0, ↓reduceIte]
              let l := lexFirstWitness hasExt (acc ++ [false]) rem
              obtain ⟨tail0, htail0⟩ := lexFirstWitness_prefix hasExt (acc ++ [false]) rem
              have hl_len : l.length = g := by
                dsimp [l]; rw [lexFirstWitness_length]; simp; omega
              have htail0_len : tail0.length = rem := by
                have htl := (congrArg List.length htail0).symm
                change l.length = (acc ++ [false] ++ tail0).length at htl
                simp only [hl_len, List.length_append, List.length_singleton] at htl
                omega
              have hsplit_l : wordToNat l = (wordToNat acc * 2 + 0) * 2 ^ rem + wordToNat tail0 := by
                change wordToNat (lexFirstWitness hasExt (acc ++ [false]) rem) = _
                rw [← htail0, wordToNat_append, wordToNat_append, htail0_len]
                simp [wordToNat]
              have hsplit_w : wordToNat (acc ++ true :: rest) =
                  (wordToNat acc * 2 + 1) * 2 ^ rem + wordToNat rest := by
                have heq : acc ++ true :: rest = (acc ++ [true]) ++ rest := by
                  simp [List.append_assoc]
                rw [heq, wordToNat_append, wordToNat_append, hrest_len]
                simp [wordToNat]
              have ht0_lt : wordToNat tail0 < 2 ^ rem := by
                rw [← htail0_len]; exact wordToNat_lt_two_pow tail0
              have hbe : (wordToNat acc * 2 + 1) * 2 ^ rem =
                  (wordToNat acc * 2 + 0) * 2 ^ rem + 2 ^ rem := by ring
              change wordToNat l ≤ _
              rw [hsplit_l, hsplit_w, hbe]
              omega
            · have h0f : hasExt (acc ++ [false]) = false := Bool.eq_false_iff.mpr h0
              simp only [h0f, Bool.false_eq_true, ↓reduceIte]
              exact lexFirstWitness_minimal hasExt g hdown rem (acc ++ [true])
                (acc ++ true :: rest) (by simp; omega) hwlen (hpref_next true) hw

end BinarySearchAndWitness

/-! ## Section 2: Clocked `NTIMEGUESS`, Universal Diagonalizer `AFS^T`, Refuter, and `Theorem 1.12` -/

section SublinearGuessHierarchy

/-- Monotonicity of `BinaryMachine.evalCode` in the transition step budget `fuel`: once a program
halts with `some b`, providing additional transitions preserves `some b`. -/
theorem evalCode_mono_fuel {code : Nat} {u : Word} {f₁ f₂ : Nat} {b : Bool}
    (hle : f₁ ≤ f₂) (h : evalCode code u f₁ = some b) :
    evalCode code u f₂ = some b := by
  unfold evalCode at h ⊢
  obtain ⟨t, ht, final, hx, ho⟩ := (evaluate_spec (decodeProgram code) u f₁ b).mp h
  exact (evaluate_spec (decodeProgram code) u f₂ b).mpr ⟨t, le_trans ht hle, final, hx, ho⟩

/-- Concrete coded nondeterministic guessing algorithm backed by a `BinaryMachine.Program`
code `code`, running within worst-case step budget `timeBound n` using `guessBound n`
nondeterministic witness bits (`|w| = guessBound n`). -/
structure GuessMachine where
  -- Natural-number index of the underlying `BinaryMachine.Program` (`decodeProgram code`).
  code : Nat
  -- Worst-case deterministic step budget per input length `n`.
  timeBound : Nat → Nat
  -- Number of guessed witness bits per input length `n`.
  guessBound : Nat → Nat
  -- Total halting guarantee: `decodeProgram code` halts within `timeBound n` steps on every
  -- `(x, w)` pair with `|w| = guessBound |x|`.
  halts : ∀ x w : Word, w.length = guessBound x.length →
    (evalCode code (x ++ w) (timeBound x.length)).isSome = true

/-- Acceptance predicate of a `GuessMachine` on input `x`. -/
def GuessMachine.accepts (M : GuessMachine) (x : Word) : Prop :=
  ∃ w : Word, w.length = M.guessBound x.length ∧
    evalCode M.code (x ++ w) (M.timeBound x.length) = some true

/-- Computable Boolean acceptance decision for a `GuessMachine` on input `x`. -/
def GuessMachine.acceptsBool (M : GuessMachine) (x : Word) : Bool :=
  existsWordOfLen (M.guessBound x.length)
    (fun w => evalCode M.code (x ++ w) (M.timeBound x.length) == some true)

/-- Exact equivalence between `M.acceptsBool x = true` and `M.accepts x`. -/
theorem GuessMachine.acceptsBool_iff (M : GuessMachine) (x : Word) :
    M.acceptsBool x = true ↔ M.accepts x := by
  unfold GuessMachine.acceptsBool GuessMachine.accepts
  rw [existsWordOfLen_iff]
  constructor
  · rintro ⟨w, hw, heq⟩; exact ⟨w, hw, beq_iff_eq.mp heq⟩
  · rintro ⟨w, hw, heq⟩; exact ⟨w, hw, beq_iff_eq.mpr heq⟩

/-- Whenever `M.timeBound x.length ≤ fuel`, simulating `decodeProgram M.code` with budget `fuel`
produces the exact same result as `M.timeBound x.length` on every witness of length
`M.guessBound x.length`. -/
theorem GuessMachine.eval_eq_of_timeBound_le (M : GuessMachine) {x w : Word} {fuel : Nat}
    (hw : w.length = M.guessBound x.length) (hle : M.timeBound x.length ≤ fuel) :
    (evalCode M.code (x ++ w) fuel == some true) =
      (evalCode M.code (x ++ w) (M.timeBound x.length) == some true) := by
  have hsome := M.halts x w hw
  cases hb : evalCode M.code (x ++ w) (M.timeBound x.length) with
  | none => simp [hb] at hsome
  | some b =>
      have hfuel := evalCode_mono_fuel hle hb
      rw [hfuel]

/-- An `NP`-oracle prefix query for machine `M` at input `x` and guess prefix `p` tests
whether there exists a witness suffix `tail` of length `M.guessBound x.length - p.length`
such that `decodeProgram M.code` accepts `(x, p ++ tail)` within `M.timeBound x.length` steps.
At `p = []`, this is identically `M.acceptsBool x`. -/
def machinePrefixNPQuery (M : GuessMachine) (x p : Word) : Bool :=
  existsWordOfLen (M.guessBound x.length - p.length)
    (fun tail => evalCode M.code (x ++ (p ++ tail)) (M.timeBound x.length) == some true)

/-- At the empty prefix `[]`, `machinePrefixNPQuery` coincides identically with `M.acceptsBool`. -/
@[simp] theorem machinePrefixNPQuery_nil (M : GuessMachine) (x : Word) :
    machinePrefixNPQuery M x [] = M.acceptsBool x := by
  rfl

/-- Extension completeness for `machinePrefixNPQuery` when `p.length < M.guessBound x.length`. -/
theorem machinePrefixNPQuery_step (M : GuessMachine) (x p : Word)
    (hp : p.length < M.guessBound x.length) (h : machinePrefixNPQuery M x p = true) :
    machinePrefixNPQuery M x (p ++ [false]) = true ∨
      machinePrefixNPQuery M x (p ++ [true]) = true := by
  unfold machinePrefixNPQuery at h ⊢
  rw [existsWordOfLen_iff] at h
  obtain ⟨tail, hlen, hok⟩ := h
  cases tail with
  | nil => simp at hlen; omega
  | cons b rest =>
      have hrest : rest.length = M.guessBound x.length - (p ++ [b]).length := by
        simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
        omega
      have hok' : (evalCode M.code (x ++ (p ++ [b] ++ rest)) (M.timeBound x.length) == some true) = true := by
        simpa [List.append_assoc] using hok
      cases b
      · exact Or.inl ((existsWordOfLen_iff _ _).mpr ⟨rest, hrest, hok'⟩)
      · exact Or.inr ((existsWordOfLen_iff _ _).mpr ⟨rest, hrest, hok'⟩)

/-- Downward prefix closure of `machinePrefixNPQuery` on prefixes strictly shorter than `M.guessBound x.length`. -/
theorem machinePrefixNPQuery_down (M : GuessMachine) (x w : Word) (b : Bool)
    (hw : w.length < M.guessBound x.length)
    (h : machinePrefixNPQuery M x (w ++ [b]) = true) :
    machinePrefixNPQuery M x w = true := by
  unfold machinePrefixNPQuery at h ⊢
  rw [existsWordOfLen_iff] at h
  obtain ⟨tail, hlen, hok⟩ := h
  refine (existsWordOfLen_iff _ _).mpr ⟨b :: tail, ?_, ?_⟩
  · simp only [List.length_cons, List.length_append, List.length_nil] at hlen ⊢
    omega
  · simpa [List.append_assoc] using hok

/-- At full length `w.length = M.guessBound x.length`, `machinePrefixNPQuery` evaluates directly to
`(evalCode M.code (x ++ w) (M.timeBound x.length) == some true)`. -/
theorem machinePrefixNPQuery_full (M : GuessMachine) (x w : Word)
    (hw : w.length = M.guessBound x.length) :
    machinePrefixNPQuery M x w =
      (evalCode M.code (x ++ w) (M.timeBound x.length) == some true) := by
  unfold machinePrefixNPQuery
  have hzero : M.guessBound x.length - w.length = 0 := by omega
  rw [hzero]
  simp [existsWordOfLen]

/-- Asymptotic little-`o` domination `t = o(T)`: for every constant multiplier `c > 0`,
`c * (t n + 1) ≤ T n` holds for all sufficiently large `n`. -/
def IsLittleO (t T : Nat → Nat) : Prop :=
  ∀ c : Nat, 0 < c → ∃ n₀ : Nat, ∀ n ≥ n₀, c * (t n + 1) ≤ T n

/-- Eventual clock domination `t n ≤ T n` for all sufficiently large `n`. -/
def IsClockDominated (t T : Nat → Nat) : Prop :=
  ∃ n₀ : Nat, ∀ n ≥ n₀, t n ≤ T n

/-- Little-`o` domination immediately implies eventual clock domination `t n ≤ T n`. -/
theorem IsLittleO.toClockDominated {t T : Nat → Nat} (h : IsLittleO t T) :
    IsClockDominated t T := by
  obtain ⟨n₀, hn₀⟩ := h 1 (by decide)
  exact ⟨n₀, fun n hn => by have := hn₀ n hn; omega⟩

/-- Language membership `L ∈ NTIMEGUESS[t, g]` via a total `BinaryMachine` guesser. -/
def InNTIMEGUESS (t g : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ M : GuessMachine, M.guessBound = g ∧ IsClockDominated M.timeBound t ∧
    ∀ x : Word, M.accepts x ↔ L x = true

/-- Infinitely-often language membership `L ∈ i.o.-NTIMEGUESS[t, g]`. -/
def InIONTIMEGUESS (t g : Nat → Nat) (L : Word → Bool) : Prop :=
  ∃ M : GuessMachine, M.guessBound = g ∧ IsClockDominated M.timeBound t ∧
    ∀ n₀ : Nat, ∃ n ≥ n₀, ∀ x : Word, x.length = n → (M.accepts x ↔ L x = true)

/-- Inclusion `NTIMEGUESS[t, g] ⊆ i.o.-NTIMEGUESS[t, g]`. -/
theorem inNTIMEGUESS_subset_inIONTIMEGUESS {t g : Nat → Nat} {L : Word → Bool}
    (h : InNTIMEGUESS t g L) : InIONTIMEGUESS t g L := by
  obtain ⟨M, hg, hdom, hdec⟩ := h
  exact ⟨M, hg, hdom, fun n₀ => ⟨n₀, le_rfl, fun x _ => hdec x⟩⟩

/-- **CLW20 Definition 4.2 (`AFS^T` Linear-Shift Diagonalizer `afsLang T`):**
On input `x` of length `n`, parses a unary machine code `k` followed by suffix `suff` of length
`m = n - (k + 1)` with `n / 10 ≤ m`. Writing `xZero = unary k ++ 0^m` and `wZero = suff[0 .. n/10)`:
1. Rejects (`false`) immediately if machine `k` accepts `(xZero, wZero)` within `T n` steps;
2. Else if `suff = 1^m`, accepts (`true`);
3. Else nondeterministically simulates machine `k` on `unary k ++ (suff + 1)` using `n / 10`
   witness bits within `T n` steps. -/
def afsLang (T : Nat → Nat) (x : Word) : Bool :=
  match parseUnary x with
  | none => false
  | some (k, suff) =>
      let n := x.length
      let m := suff.length
      let g := n / 10
      if g ≤ m then
        let xZero := unary k ++ List.replicate m false
        let wZero := suff.take g
        if evalCode k (xZero ++ wZero) (T n) == some true then
          false
        else if suff == List.replicate m true then
          true
        else
          let xNext := unary k ++ natToWord m (wordToNat suff + 1)
          existsWordOfLen g (fun y => evalCode k (xNext ++ y) (T n) == some true)
      else
        false

/-- Clocked `NDVerifier` deciding `afsLang T` with `n / 10` guess bits and runtime budget `T n`. -/
def afsVerifier (T : Nat → Nat) : NDVerifier where
  witnessLen n := n / 10
  timeBound n := T n
  check x y :=
    match parseUnary x with
    | none => false
    | some (k, suff) =>
        let n := x.length
        let m := suff.length
        let g := n / 10
        if g ≤ m then
          let xZero := unary k ++ List.replicate m false
          let wZero := suff.take g
          if evalCode k (xZero ++ wZero) (T n) == some true then
            false
          else if suff == List.replicate m true then
            true
          else
            let xNext := unary k ++ natToWord m (wordToNat suff + 1)
            decide (y.length = g ∧ evalCode k (xNext ++ y) (T n) == some true)
        else
          false

/-- `afsVerifier T` decides `afsLang T` on every input word `x`. -/
theorem afsVerifier_decides (T : Nat → Nat) : (afsVerifier T).decides (afsLang T) := by
  intro x
  unfold afsLang afsVerifier NDVerifier.accepts
  dsimp only
  cases hp : parseUnary x with
  | none => simp
  | some p =>
      rcases p with ⟨k, suff⟩
      dsimp only
      by_cases hm : x.length / 10 ≤ suff.length
      · simp only [hm, ↓reduceIte]
        by_cases hz : (evalCode k ((unary k ++ List.replicate suff.length false) ++
            suff.take (x.length / 10)) (T x.length) == some true) = true
        · rw [hz]; simp
        · have hzf : (evalCode k ((unary k ++ List.replicate suff.length false) ++
              suff.take (x.length / 10)) (T x.length) == some true) = false :=
            Bool.eq_false_iff.mpr hz
          rw [hzf]
          simp only [Bool.false_eq_true, ↓reduceIte]
          by_cases hone : (suff == List.replicate suff.length true) = true
          · rw [hone]
            simp only [↓reduceIte, true_iff]
            exact ⟨List.replicate (x.length / 10) false, List.length_replicate, trivial⟩
          · have honef : (suff == List.replicate suff.length true) = false :=
              Bool.eq_false_iff.mpr hone
            rw [honef]
            simp only [Bool.false_eq_true, ↓reduceIte, existsWordOfLen_iff]
            constructor
            · rintro ⟨y, hy, hok⟩
              exact ⟨y, hy, decide_eq_true ⟨hy, hok⟩⟩
            · rintro ⟨y, hy, hok⟩
              have hdec := of_decide_eq_true hok
              exact ⟨y, hy, hdec.2⟩
      · simp [hm]

/-- `afsLang T ∈ NTIME[T]` whenever `n / 10 ≤ T n` eventually holds. -/
theorem afsLang_inNTIME (T : Nat → Nat)
    (hT : ∃ n₀ : Nat, ∀ n ≥ n₀, n / 10 ≤ T n) :
    InNTIME T (afsLang T) := by
  obtain ⟨n₀, hn₀⟩ := hT
  refine ⟨afsVerifier T, afsVerifier_decides T, n₀, fun n hn => ?_⟩
  exact ⟨le_rfl, hn₀ n hn⟩

/-- Evaluates the exact behavior of `afsLang T` on `unary k ++ suff`. -/
theorem afsLang_on_coded (T : Nat → Nat) (k : Nat) (suff : Word)
    (hm : (unary k ++ suff).length / 10 ≤ suff.length) :
    let n := (unary k ++ suff).length
    let m := suff.length
    let g := n / 10
    let xZero := unary k ++ List.replicate m false
    afsLang T (unary k ++ suff) =
      if evalCode k (xZero ++ suff.take g) (T n) == some true then false
      else if suff == List.replicate m true then true
      else existsWordOfLen g (fun y =>
        evalCode k ((unary k ++ natToWord m (wordToNat suff + 1)) ++ y) (T n) == some true) := by
  unfold afsLang
  rw [parseUnary_append]
  simp only [hm, ↓reduceIte]

private def afsXZero (M : GuessMachine) (n : Nat) : Word :=
  unary M.code ++ List.replicate (n - (M.code + 1)) false

private def afsCase1WStar (M : GuessMachine) (n : Nat) : Word :=
  lexFirstWitness (machinePrefixNPQuery M (afsXZero M n)) [] (n / 10)

private def afsCase1SuffStar (M : GuessMachine) (n : Nat) : Word :=
  afsCase1WStar M n ++ List.replicate (n - (M.code + 1) - n / 10) false

private def afsCase1XStar (M : GuessMachine) (n : Nat) : Word :=
  unary M.code ++ afsCase1SuffStar M n

private def afsCase1Seq (M : GuessMachine) (n j : Nat) : Bool :=
  machinePrefixNPQuery M (unary M.code ++ natToWord (n - (M.code + 1)) j) []

private def afsCase2Seq (M : GuessMachine) (n j : Nat) : Bool :=
  let m := n - (M.code + 1)
  if j < 2 ^ m then !(machinePrefixNPQuery M (unary M.code ++ natToWord m j) []) else false

/-- **CLW20 Lemmas 4.3–4.5 (`afsRefuter`):**
Adaptive `NP`-oracle refuter taking `(M, n)` and returning `(x_n, queriesUsed)` by:
- Checking `M(xZero)` (`1` query) on `xZero = unary M.code ++ 0^m`;
- If `M(xZero) = true`, finding the lexicographically first witness `w*` (`n / 10` queries to
  `machinePrefixNPQuery`), checking `M(x*)` (`1` query), and if needed binary searching `[0, s*]`
  (`≤ Nat.log2 s* + 1` queries);
- If `M(xZero) = false`, binary searching `[0, 2^m]` (`≤ m + 1` queries). -/
def afsRefuter (M : GuessMachine) (n : Nat) : Word × Nat :=
  let m := n - (M.code + 1)
  let g := n / 10
  if machinePrefixNPQuery M (afsXZero M n) [] then
    if machinePrefixNPQuery M (afsCase1XStar M n) [] then
      (afsCase1XStar M n, 1 + g + 1)
    else
      let sStar := wordToNat (afsCase1SuffStar M n)
      let res := binarySearchMismatch (afsCase1Seq M n) 0 sStar
      (unary M.code ++ natToWord m res.1, 1 + g + 1 + res.2)
  else
    let res := binarySearchMismatch (afsCase2Seq M n) 0 (2 ^ m)
    (unary M.code ++ natToWord m res.1, 1 + res.2)

/-- Helper lemma extracting the `wStar` witness produced in Case 1 of `afsRefuter`. -/
private theorem afsRefuter_case1_witness (M : GuessMachine)
    (hg : M.guessBound = fun l => l / 10) (n : Nat)
    (hn_len : 2 * (M.code + 1) ≤ n)
    (hzero : M.acceptsBool (afsXZero M n) = true) :
    (afsCase1WStar M n).length = n / 10 ∧
      evalCode M.code (afsXZero M n ++ afsCase1WStar M n) (M.timeBound n) = some true := by
  have hxZero_len : (afsXZero M n).length = n := by
    simp only [afsXZero, List.length_append, unary_length, List.length_replicate]
    omega
  have hw_len : (afsCase1WStar M n).length = n / 10 := by
    unfold afsCase1WStar
    rw [lexFirstWitness_length]
    simp only [List.length_nil, Nat.zero_add]
  have hacc : machinePrefixNPQuery M (afsXZero M n) [] = true := by
    rw [machinePrefixNPQuery_nil]; exact hzero
  have hstep : ∀ p : Word, p.length < ([] : Word).length + n / 10 →
      machinePrefixNPQuery M (afsXZero M n) p = true →
      machinePrefixNPQuery M (afsXZero M n) (p ++ [false]) = true ∨
        machinePrefixNPQuery M (afsXZero M n) (p ++ [true]) = true := by
    intro p hp hpe
    have hpg : p.length < M.guessBound (afsXZero M n).length := by
      rw [hg, hxZero_len]; simp only [List.length_nil, Nat.zero_add] at hp; exact hp
    exact machinePrefixNPQuery_step M (afsXZero M n) p hpg hpe
  have hfull : machinePrefixNPQuery M (afsXZero M n) (afsCase1WStar M n) = true :=
    lexFirstWitness_spec (machinePrefixNPQuery M (afsXZero M n)) (n / 10) [] hstep hacc
  rw [machinePrefixNPQuery_full M (afsXZero M n) (afsCase1WStar M n)
    (by rw [hw_len, hg, hxZero_len])] at hfull
  rw [hxZero_len] at hfull
  exact ⟨hw_len, beq_iff_eq.mp hfull⟩

/-- **CLW20 Lemmas 4.3–4.5 Refuter Soundness (`afsRefuter_sound`):**
For every `GuessMachine M` with `M.guessBound = (· / 10)`, and every length `n` with
`2 * (M.code + 1) ≤ n` and `M.timeBound n ≤ T n`, `afsRefuter M n` returns `(x_n, qs)` with:
1. `x_n.length = n`,
2. `¬ (M.accepts x_n ↔ afsLang T x_n = true)`, and
3. `qs ≤ n + n / 10 + 3` (`O(log (2^n))` adaptive `NP`-oracle queries). -/
theorem afsRefuter_sound (T : Nat → Nat) (M : GuessMachine)
    (hg : M.guessBound = fun l => l / 10) (n : Nat)
    (hn_len : 2 * (M.code + 1) ≤ n) (hn_clock : M.timeBound n ≤ T n) :
    let res := afsRefuter M n
    res.1.length = n ∧ ¬ (M.accepts res.1 ↔ afsLang T res.1 = true) ∧
      res.2 ≤ n + n / 10 + 3 := by
  let k := M.code
  let m := n - (k + 1)
  let g := n / 10
  have hkm : k + 1 + m = n := by omega
  have hgm : g ≤ m := by dsimp [g, m]; omega
  have hxZero_len : (afsXZero M n).length = n := by
    simp only [afsXZero, List.length_append, unary_length, List.length_replicate]
    exact hkm
  have hx_len_of : ∀ s : Word, s.length = m → (unary k ++ s).length = n := fun s hs => by
    simp [unary_length, hs, hkm]
  have heval_eq : ∀ s w : Word, s.length = m → w.length = g →
      (evalCode k ((unary k ++ s) ++ w) (T n) == some true) =
        (evalCode k ((unary k ++ s) ++ w) (M.timeBound n) == some true) := by
    intro s w hs hw
    have hsl := hx_len_of s hs
    have hw' : w.length = M.guessBound (unary k ++ s).length := by rw [hg, hsl]; exact hw
    simpa [k, hsl] using M.eval_eq_of_timeBound_le hw' (by rw [hsl]; exact hn_clock)
  have hacc_eq : ∀ s : Word, s.length = m →
      (M.accepts (unary k ++ s) ↔
        existsWordOfLen g (fun w =>
          evalCode k ((unary k ++ s) ++ w) (T n) == some true) = true) := by
    intro s hs
    have hsl := hx_len_of s hs
    rw [← M.acceptsBool_iff, GuessMachine.acceptsBool, hg, hsl]
    change existsWordOfLen g (fun w =>
        evalCode k ((unary k ++ s) ++ w) (M.timeBound n) == some true) = true ↔ _
    constructor <;> intro hex <;> rw [existsWordOfLen_iff] at hex ⊢ <;>
      rcases hex with ⟨w, hw, hok⟩
    · exact ⟨w, hw, by rw [heval_eq s w hs hw]; exact hok⟩
    · exact ⟨w, hw, by rw [← heval_eq s w hs hw]; exact hok⟩
  dsimp only [afsRefuter]
  rw [machinePrefixNPQuery_nil]
  by_cases hzero : M.acceptsBool (afsXZero M n) = true
  · simp only [hzero, ↓reduceIte, machinePrefixNPQuery_nil]
    obtain ⟨hw_len, hwk⟩ := afsRefuter_case1_witness M hg n hn_len hzero
    have hsuff_len : (afsCase1SuffStar M n).length = m := by
      simp [afsCase1SuffStar, hw_len, List.length_replicate, m, k]; omega
    have hxStar_len : (afsCase1XStar M n).length = n := hx_len_of _ hsuff_len
    have hxStar_len' : (unary k ++ afsCase1SuffStar M n).length = n := hxStar_len
    have htake : (afsCase1SuffStar M n).take g = afsCase1WStar M n := by
      change (afsCase1WStar M n ++ List.replicate (n - (M.code + 1) - n / 10) false).take g =
        afsCase1WStar M n
      have hwl : (afsCase1WStar M n).length = g := hw_len
      rw [← hwl]
      exact List.take_left' rfl
    have hwT : (evalCode k (afsXZero M n ++ afsCase1WStar M n) (T n) == some true) = true := by
      have heq := heval_eq (List.replicate m false) (afsCase1WStar M n) List.length_replicate hw_len
      have hwk' : (evalCode k (afsXZero M n ++ afsCase1WStar M n) (M.timeBound n) == some true) = true :=
        beq_iff_eq.mpr hwk
      change (evalCode k (unary k ++ List.replicate m false ++ afsCase1WStar M n) (T n) == some true) = true
      rw [heq]
      exact hwk'
    have hafs_star : afsLang T (afsCase1XStar M n) = false := by
      have hm' : (afsCase1XStar M n).length / 10 ≤ (afsCase1SuffStar M n).length := by
        rw [hxStar_len, hsuff_len]; exact hgm
      have hspec := afsLang_on_coded T k (afsCase1SuffStar M n) hm'
      dsimp only at hspec
      change afsLang T (afsCase1XStar M n) = _ at hspec
      rw [hxStar_len', hsuff_len, htake] at hspec
      change afsLang T (afsCase1XStar M n) =
        if (evalCode k (afsXZero M n ++ afsCase1WStar M n) (T n) == some true) then false else _ at hspec
      rw [hspec, hwT]
      rfl
    by_cases hMstar : M.acceptsBool (afsCase1XStar M n) = true
    · simp only [hMstar, ↓reduceIte]
      refine ⟨hxStar_len, ?_, ?_⟩
      · intro hiff
        have ht := hiff.mp ((M.acceptsBool_iff _).mp hMstar)
        rw [hafs_star] at ht
        cases ht
      · omega
    · have hMstar_false : M.acceptsBool (afsCase1XStar M n) = false := Bool.eq_false_iff.mpr hMstar
      simp only [hMstar_false, Bool.false_eq_true, ↓reduceIte]
      let sStar := wordToNat (afsCase1SuffStar M n)
      have hsStar_lt : sStar < 2 ^ m := by
        have := wordToNat_lt_two_pow (afsCase1SuffStar M n)
        rw [hsuff_len] at this
        exact this
      have hsStar_pos : 0 < sStar := by
        by_contra h0
        have hs0 : sStar = 0 := by omega
        have hnat : afsCase1SuffStar M n = List.replicate m false := by
          have := natToWord_wordToNat (afsCase1SuffStar M n)
          rw [hsuff_len] at this
          change natToWord m sStar = afsCase1SuffStar M n at this
          rw [← this, hs0, natToWord_zero]
        have hx_eq : afsCase1XStar M n = afsXZero M n := by
          simp [afsCase1XStar, afsXZero, hnat, m, k]
        rw [hx_eq, hzero] at hMstar_false
        cases hMstar_false
      have hseq0 : afsCase1Seq M n 0 = true := by
        simpa [afsCase1Seq, machinePrefixNPQuery_nil, natToWord_zero, afsXZero, k] using hzero
      have hseqStar : afsCase1Seq M n sStar = false := by
        have hnw : natToWord m sStar = afsCase1SuffStar M n := by
          simpa [sStar, hsuff_len] using natToWord_wordToNat (afsCase1SuffStar M n)
        simpa [afsCase1Seq, machinePrefixNPQuery_nil, m, k, hnw, afsCase1XStar] using hMstar_false
      have hbin := binarySearchMismatch_spec (afsCase1Seq M n) 0 sStar hsStar_pos hseq0 hseqStar
      dsimp only at hbin
      rcases hbin with ⟨_, hs_lt, hseq_s, hseq_succ, hq_le⟩
      let resBin := binarySearchMismatch (afsCase1Seq M n) 0 sStar
      let sWord := natToWord m resBin.1
      have hsWord_len : sWord.length = m := natToWord_length _ _
      let xs := unary k ++ sWord
      have hxs_len : xs.length = n := hx_len_of sWord hsWord_len
      have hMs : M.accepts xs := by
        apply (M.acceptsBool_iff xs).mp
        simpa [afsCase1Seq, machinePrefixNPQuery_nil, xs, sWord, m, k, resBin] using hseq_s
      have hMnext : ¬ M.accepts (unary k ++ natToWord m (resBin.1 + 1)) := by
        intro hacc
        have hb := (M.acceptsBool_iff _).mpr hacc
        change afsCase1Seq M n (resBin.1 + 1) = true at hb
        rw [hseq_succ] at hb
        cases hb
      have hafs_xs : afsLang T xs = false := by
        have hm' : xs.length / 10 ≤ sWord.length := by rw [hxs_len, hsWord_len]; exact hgm
        have hspec := afsLang_on_coded T k sWord hm'
        dsimp only at hspec
        change afsLang T xs = _ at hspec
        rw [hxs_len, hsWord_len] at hspec
        by_cases hhit : (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) = true
        · rw [hspec]
          change (if (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) then false else _) = false
          rw [hhit]
          rfl
        · have hhitf : (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) = false :=
            Bool.eq_false_iff.mpr hhit
          have hs_lt' : resBin.1 < sStar := hs_lt
          have hnot_ones : (sWord == List.replicate m true) = false := by
            apply Bool.eq_false_iff.mpr
            intro heq
            have hbeq := beq_iff_eq.mp heq
            have hnat := congrArg wordToNat hbeq
            rw [wordToNat_replicate_true] at hnat
            dsimp only [sWord] at hnat
            rw [wordToNat_natToWord_of_lt (lt_trans hs_lt' hsStar_lt)] at hnat
            omega
          have hs_val : wordToNat sWord = resBin.1 := by
            dsimp only [sWord]
            exact wordToNat_natToWord_of_lt (lt_trans hs_lt' hsStar_lt)
          have hno_next : existsWordOfLen g (fun y =>
              evalCode k ((unary k ++ natToWord m (wordToNat sWord + 1)) ++ y) (T n) == some true) = false := by
            apply Bool.eq_false_iff.mpr
            intro hex
            apply hMnext
            rw [hacc_eq _ (natToWord_length _ _), ← hs_val]
            exact hex
          rw [hspec]
          change (if (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) then false
            else if (sWord == List.replicate m true) then true
            else existsWordOfLen g (fun y =>
              evalCode k ((unary k ++ natToWord m (wordToNat sWord + 1)) ++ y) (T n) == some true)) = false
          rw [hhitf, hnot_ones, hno_next]
          rfl
      have hlog_le : Nat.log2 (sStar - 0) ≤ m := by
        have hlt2m : sStar - 0 < 2 ^ m := by omega
        by_cases hlog : m ≤ Nat.log2 (sStar - 0)
        · have hpow : 2 ^ m ≤ 2 ^ Nat.log2 (sStar - 0) := Nat.pow_le_pow_right (by decide) hlog
          have hself : 2 ^ Nat.log2 (sStar - 0) ≤ sStar - 0 :=
            Nat.log2_self_le (by omega : sStar - 0 ≠ 0)
          omega
        · omega
      refine ⟨hxs_len, ?_, ?_⟩
      · intro hiff
        have ht := hiff.mp hMs
        rw [hafs_xs] at ht
        cases ht
      · change 1 + n / 10 + 1 + resBin.2 ≤ n + n / 10 + 3
        have hq_le' : resBin.2 ≤ Nat.log2 (sStar - 0) + 1 := hq_le
        dsimp only [m] at hlog_le
        omega
  · have hzero_false : M.acceptsBool (afsXZero M n) = false := Bool.eq_false_iff.mpr hzero
    simp only [hzero_false, Bool.false_eq_true, ↓reduceIte]
    have hzero_not : ¬ M.accepts (afsXZero M n) := mt (M.acceptsBool_iff _).mpr hzero
    have hno_zero_witness : ∀ w : Word, w.length = g →
        (evalCode k (afsXZero M n ++ w) (T n) == some true) = false := by
      intro w hw
      apply Bool.eq_false_iff.mpr
      intro htrue
      apply hzero_not
      rw [GuessMachine.accepts, hxZero_len, hg]
      have hheq := heval_eq (List.replicate m false) w List.length_replicate hw
      change (evalCode k (unary k ++ List.replicate m false ++ w) (T n) == some true) = true at htrue
      rw [hheq] at htrue
      exact ⟨w, hw, beq_iff_eq.mp htrue⟩
    have h2m_pos : 0 < 2 ^ m := Nat.two_pow_pos m
    have hseq0 : afsCase2Seq M n 0 = true := by
      simp only [afsCase2Seq, m, k, h2m_pos, ↓reduceIte, machinePrefixNPQuery_nil, natToWord_zero]
      change (!(M.acceptsBool (afsXZero M n))) = true
      rw [hzero_false]
      rfl
    have hseq2m : afsCase2Seq M n (2 ^ m) = false := by simp [afsCase2Seq, m, k]
    have hbin := binarySearchMismatch_spec (afsCase2Seq M n) 0 (2 ^ m) h2m_pos hseq0 hseq2m
    dsimp only at hbin
    rcases hbin with ⟨_, hs_lt, hseq_s, hseq_succ, hq_le⟩
    let resBin := binarySearchMismatch (afsCase2Seq M n) 0 (2 ^ m)
    let s := resBin.1
    let sWord := natToWord m s
    have hsWord_len : sWord.length = m := natToWord_length _ _
    let xs := unary k ++ sWord
    have hxs_len : xs.length = n := hx_len_of sWord hsWord_len
    have hs_lt' : s < 2 ^ m := hs_lt
    have hMs_false : M.acceptsBool xs = false := by
      have hs_lt_raw : (binarySearchMismatch (afsCase2Seq M n) 0 (2 ^ m)).1 <
          2 ^ (n - (M.code + 1)) := hs_lt
      simp only [afsCase2Seq, hs_lt_raw, ↓reduceIte, machinePrefixNPQuery_nil,
        Bool.not_eq_true'] at hseq_s
      exact hseq_s
    have hMs_not : ¬ M.accepts xs := by
      intro hacc
      have hb := (M.acceptsBool_iff xs).mpr hacc
      rw [hb] at hMs_false
      cases hMs_false
    have htake_len : (sWord.take g).length = g := by
      rw [List.length_take, hsWord_len]; exact Nat.min_eq_left hgm
    have hafs_xs : afsLang T xs = true := by
      have hm' : xs.length / 10 ≤ sWord.length := by rw [hxs_len, hsWord_len]; exact hgm
      have hspec := afsLang_on_coded T k sWord hm'
      dsimp only at hspec
      change afsLang T xs = _ at hspec
      rw [hxs_len, hsWord_len] at hspec
      have hzw : (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) = false :=
        hno_zero_witness (sWord.take g) htake_len
      change afsLang T xs =
        if (evalCode k (afsXZero M n ++ sWord.take g) (T n) == some true) then false
        else if (sWord == List.replicate m true) then true
        else existsWordOfLen g (fun y =>
          evalCode k ((unary k ++ natToWord m (wordToNat sWord + 1)) ++ y) (T n) == some true) at hspec
      rw [hspec, hzw]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hone : (sWord == List.replicate m true) = true
      · rw [hone]; rfl
      · have hs_ne_last : s ≠ 2 ^ m - 1 := by
          intro heq
          apply hone
          apply beq_iff_eq.mpr
          change natToWord m s = List.replicate m true
          rw [heq, natToWord_all_ones]
        have hs_succ_lt : s + 1 < 2 ^ m := by omega
        have hMnext_true : M.acceptsBool (unary k ++ natToWord m (s + 1)) = true := by
          have hseqf : afsCase2Seq M n (s + 1) = false := hseq_succ
          simp only [afsCase2Seq, m, k, hs_succ_lt, ↓reduceIte, machinePrefixNPQuery_nil,
            Bool.not_eq_false'] at hseqf
          exact hseqf
        have hMnext : M.accepts (unary k ++ natToWord m (s + 1)) :=
          (M.acceptsBool_iff _).mp hMnext_true
        have hs_val : wordToNat sWord = s := wordToNat_natToWord_of_lt hs_lt'
        have hhex : existsWordOfLen g (fun y =>
            evalCode k ((unary k ++ natToWord m (wordToNat sWord + 1)) ++ y) (T n) == some true) = true := by
          rw [hs_val, ← hacc_eq _ (natToWord_length _ _)]
          exact hMnext
        have honef : (sWord == List.replicate m true) = false := Bool.eq_false_iff.mpr hone
        rw [honef, hhex]
        rfl
    have hlog2m : Nat.log2 (2 ^ m - 0) = m := by simp
    refine ⟨hxs_len, ?_, ?_⟩
    · intro hiff
      exact hMs_not (hiff.mpr hafs_xs)
    · change 1 + resBin.2 ≤ n + n / 10 + 3
      have hq_le' : resBin.2 ≤ Nat.log2 (2 ^ m - 0) + 1 := hq_le
      rw [hlog2m] at hq_le'
      dsimp only [m] at hq_le'
      omega

/-- **Fixed-Length Diagonalization Corollary:** at every length `n` with `2 * (M.code + 1) ≤ n`
and `M.timeBound n ≤ T n`, there exists an `n`-bit string distinguishing `M` from `afsLang T`. -/
theorem afsLang_disagrees_at_length (T : Nat → Nat) (M : GuessMachine)
    (hg : M.guessBound = fun l => l / 10) (n : Nat)
    (hn_len : 2 * (M.code + 1) ≤ n) (hn_clock : M.timeBound n ≤ T n) :
    ∃ x : Word, x.length = n ∧ ¬ (M.accepts x ↔ afsLang T x = true) := by
  have hs := afsRefuter_sound T M hg n hn_len hn_clock
  exact ⟨(afsRefuter M n).1, hs.1, hs.2.1⟩

/-- **CLW20 Theorem 1.12 / FS16 Almost-Everywhere Sublinear-Witness NTIME Hierarchy
(`clw20_thm1_12_ae_sublinear_ntime_hierarchy`):**
Whenever `T n` eventually dominates `n / 10`, `afsLang T ∈ NTIME[T]`, yet for EVERY `t`
eventually dominated by `T` (`IsClockDominated t T`, in particular every `t = o(T)`),
`afsLang T ∉ i.o.-NTIMEGUESS[t, n / 10]`. -/
theorem clw20_thm1_12_ae_sublinear_ntime_hierarchy (T : Nat → Nat)
    (hT : ∃ n₀ : Nat, ∀ n ≥ n₀, n / 10 ≤ T n) :
    InNTIME T (afsLang T) ∧
      ∀ t : Nat → Nat, IsClockDominated t T →
        ¬ InIONTIMEGUESS t (fun n => n / 10) (afsLang T) := by
  refine ⟨afsLang_inNTIME T hT, fun t hdom hio => ?_⟩
  obtain ⟨M, hg, hMdom, hinf⟩ := hio
  obtain ⟨n₁, hn₁⟩ := hMdom
  obtain ⟨n₂, hn₂⟩ := hdom
  let n₀ := max (2 * (M.code + 1)) (max n₁ n₂)
  obtain ⟨n, hn, hagree⟩ := hinf n₀
  have hlen : 2 * (M.code + 1) ≤ n := le_trans (le_max_left _ _) hn
  have hclock : M.timeBound n ≤ T n :=
    le_trans (hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
      (hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
  obtain ⟨x, hxlen, hneq⟩ := afsLang_disagrees_at_length T M hg n hlen hclock
  exact hneq (hagree x hxlen)

/-- Corollary for `IsLittleO t T`: `NTIME[T] ⊄ i.o.-NTIMEGUESS[o(T), n / 10]`. -/
theorem clw20_thm1_12_littleO (T t : Nat → Nat)
    (hT : ∃ n₀ : Nat, ∀ n ≥ n₀, n / 10 ≤ T n) (ho : IsLittleO t T) :
    InNTIME T (afsLang T) ∧ ¬ InIONTIMEGUESS t (fun n => n / 10) (afsLang T) :=
  ⟨afsLang_inNTIME T hT,
    (clw20_thm1_12_ae_sublinear_ntime_hierarchy T hT).2 t ho.toClockDominated⟩

end SublinearGuessHierarchy

/-! ## Section 3: Sublinear Refuter Interface (`Definition 4.2`), One-Sided Recovery, & `decide` Tests -/

section SublinearRefuterInterface

/-- **CLW20 Definition 4.2 (`SublinearRefuter`):**
An adaptive `NP`-oracle refuter for target language `L` against `NTIMEGUESS[t, g]` producing,
for every `M` with `guessBound = g` and `timeBound` dominated by `t`, and all sufficiently large `n`,
an `n`-bit counterexample `x_n` refuting `M` against `L` within `queryBound n` queries (`O(n) =
O(log (2^n))` over universe size `2^n`). -/
structure SublinearRefuter (L : Word → Bool) (t g : Nat → Nat) where
  -- Explicit query budget as a function of input length `n` (logarithmic in `2^n`).
  queryBound : Nat → Nat
  -- Counterexample + query-count procedure `(M, n) ↦ (x_n, queriesUsed)`.
  refute : GuessMachine → Nat → Word × Nat
  -- Linear / `O(log (2^n))` adaptive query bound.
  queryBound_linear : ∃ c c₀ : Nat, ∀ n : Nat, queryBound n ≤ c * n + c₀
  -- Universal eventual soundness against every faster `GuessMachine` in `NTIMEGUESS[t, g]`.
  sound : ∀ M : GuessMachine, M.guessBound = g → IsClockDominated M.timeBound t →
    ∃ n₀ : Nat, ∀ n ≥ n₀,
      (refute M n).1.length = n ∧
      ¬ (M.accepts (refute M n).1 ↔ L (refute M n).1 = true) ∧
      (refute M n).2 ≤ queryBound n

/-- **CLW20 Definition 4.2 & Lemmas 4.3–4.5 Instantiation (`afsSublinearRefuter`):**
`afsRefuter` is a `SublinearRefuter (afsLang T) t (· / 10)` for every `t` dominated by `T`,
using `queryBound n = n + n / 10 + 3 ≤ 2 * n + 3 = O(log (2^n))`. -/
def afsSublinearRefuter (T t : Nat → Nat) (hdom : IsClockDominated t T) :
    SublinearRefuter (afsLang T) t (fun n => n / 10) where
  queryBound n := n + n / 10 + 3
  refute := afsRefuter
  queryBound_linear := ⟨2, 3, fun n => by omega⟩
  sound M hg hMdom := by
    obtain ⟨n₁, hn₁⟩ := hMdom
    obtain ⟨n₂, hn₂⟩ := hdom
    refine ⟨max (2 * (M.code + 1)) (max n₁ n₂), fun n hn => ?_⟩
    have hlen : 2 * (M.code + 1) ≤ n := le_trans (le_max_left _ _) hn
    have hclock : M.timeBound n ≤ T n :=
      le_trans (hn₁ n (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn))
        (hn₂ n (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn))
    exact afsRefuter_sound T M hg n hlen hclock

/-- **One-Sided Refutation Soundness (`afsRefuter_sound_onesided`):**
When `M` is one-sided sound w.r.t. `afsLang T` at length `n` (`M.accepts x → afsLang T x = true`,
as holds for circuit/PCP-guessing cheat machines in lower-bound proofs), the counterexample
`x_n = (afsRefuter M n).1` unconditionally satisfies `afsLang T x_n = true` and `¬ M.accepts x_n`. -/
theorem afsRefuter_sound_onesided (T : Nat → Nat) (M : GuessMachine)
    (hg : M.guessBound = fun l => l / 10) (n : Nat)
    (hn_len : 2 * (M.code + 1) ≤ n) (hn_clock : M.timeBound n ≤ T n)
    (honeSide : ∀ x : Word, x.length = n → M.accepts x → afsLang T x = true) :
    let x := (afsRefuter M n).1
    x.length = n ∧ afsLang T x = true ∧ ¬ M.accepts x := by
  obtain ⟨hxlen, hneq, _⟩ := afsRefuter_sound T M hg n hn_len hn_clock
  refine ⟨hxlen, ?_⟩
  by_cases hm : M.accepts (afsRefuter M n).1
  · exact False.elim (hneq ⟨fun _ => honeSide _ hxlen hm, fun _ => hm⟩)
  · by_cases ha : afsLang T (afsRefuter M n).1 = true
    · exact ⟨ha, hm⟩
    · exact False.elim (hneq ⟨fun h => False.elim (hm h), fun h => False.elim (ha h)⟩)

/-- Lexicographic minimality of `wStar` recovered by `afsRefuter` in Case 1 (`M(xZero) = true`):
no accepting witness for `M` on `xZero` has strictly smaller big-endian index `wordToNat`. -/
theorem afsRefuter_case1_lex_minimal (M : GuessMachine)
    (hg : M.guessBound = fun l => l / 10) (n : Nat) (hn_len : 2 * (M.code + 1) ≤ n) :
    let k := M.code
    let m := n - (k + 1)
    let g := n / 10
    let xZero := unary k ++ List.replicate m false
    let wStar := lexFirstWitness (machinePrefixNPQuery M xZero) [] g
    ∀ w : Word, w.length = g → evalCode k (xZero ++ w) (M.timeBound n) = some true →
      wordToNat wStar ≤ wordToNat w := by
  intro k m g xZero wStar w hw hwk
  have hxZero_len : xZero.length = n := by
    simp only [xZero, List.length_append, unary_length, List.length_replicate, m, k]
    omega
  have hdown : ∀ p b, p.length < g →
      machinePrefixNPQuery M xZero (p ++ [b]) = true →
      machinePrefixNPQuery M xZero p = true := by
    intro p b hpg hp
    exact machinePrefixNPQuery_down M xZero p b (by rw [hg, hxZero_len]; exact hpg) hp
  have hfull_w : machinePrefixNPQuery M xZero w = true := by
    rw [machinePrefixNPQuery_full M xZero w (by rw [hg, hxZero_len]; exact hw), hxZero_len]
    exact beq_iff_eq.mpr hwk
  exact lexFirstWitness_minimal (machinePrefixNPQuery M xZero) g hdown g [] w (by simp) hw
    (List.nil_prefix) hfull_w

/- Concrete `decide` verification of `wordToNat`/`natToWord`, `binarySearchMismatch`, and
`lexFirstWitness`. -/
example : wordToNat (natToWord 4 11) = 11 := by decide
example : natToWord 4 (wordToNat [true, false, true, true]) = [true, false, true, true] := by decide
example : (binarySearchMismatch (fun j => decide (j < 6)) 0 10).1 = 5 := by decide
example : (binarySearchMismatch (fun j => decide (j < 6)) 0 10).2 ≤ Nat.log2 10 + 1 := by decide
example : lexFirstWitness (fun p =>
    existsWordOfLen (3 - p.length) (fun t => decide (wordToNat (p ++ t) ≥ 5))) [] 3 =
    [true, false, true] := by decide

end SublinearRefuterInterface

end PNP.SublinearWitnessRefuterCore
