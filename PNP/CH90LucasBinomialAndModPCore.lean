/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Cai–Hemachandra (1990): Concrete Oracle Programs, Lucas's Theorem, and Binomial `#P` Realization

This module develops the foundational computational, number-theoretic, and combinatorial
infrastructure for Jin-Yi Cai and Lane A. Hemachandra, *On the Power of Parity Polynomial Time*,
Mathematical Systems Theory 23(2):95–106, 1990 (`doi:10.1007/bf02090768`; conference version in
6th STACS '89, LNCS 349, pp. 229–240, `doi:10.1007/bfb0028987`).

## Main Components

1. **Binary Words, Self-Delimiting Pairing, Shortlex Order, and `PolyBound`:**
   Concrete binary words `Word := List Bool`, prefix-free 2-bit escaped pairing `pairWord` /
   `unpairWord`, strict shortlex order `wordLt`, fixed-length word finsets `fixedLenWords`, and
   monotone polynomial bounds `PolyBound` (`c * (n + 1) ^ d`).
2. **Concrete Clocked Syntactic `OracleProg` Model:**
   A countable syntactic language of structured, explicitly step-costed oracle word transducers
   `OracleProg` with no function-typed payloads, evaluated by `runProg` with step counts and
   ordered query logs. Every program satisfies universal output-length, query-count, and
   query-length bounds bounded directly by its step count (`runProg_val_length_le_steps`,
   `runProg_queries_length_le_steps`, `runProg_mem_queries_length_le_steps`).
3. **Counting and Modular Complexity Classes:**
   Concrete definitions of `InPRel`, `InP`, `InNP`, `InUP`, `InFewP`, `InSharpP`, `InModPRel`,
   `InModP`, `InParityPRel`, and `InParityP` over fixed-length witnesses, together with basic
   structural inclusions (`inP_subset_inUP`, `inUP_subset_inFewP`, `inFewP_subset_inNP`).
4. **Pure-`ℕ` Lucas's Theorem and Exact Binomial Indicators:**
   A self-contained pure-`ℕ` proof of Lucas's congruence via Vandermonde's identity and prime
   divisibility (`lucas_step_nat`, `lucas_choose_prime_pow`), yielding the prime-power digit
   extraction `Nat.choose m (p ^ j) % p = (m / p ^ j) % p` and the exact Cai–Hemachandra
   polynomial indicator `chIndicatorNat` / `chIndicatorZMod` (`ch90_lucas_indicator_exact`).
5. **Combinatorial `#P` Realization of `Nat.choose (#W) r`:**
   Proves that `Nat.choose S.card r` equals the exact count of flat-concatenated strictly
   increasing `r`-tuples of distinct witnesses (`choose_sharpP_is_strictly_sorted_tuples`),
   realized by an explicit polynomial-time oracle-free `OracleProg` verifier
   (`checkSortedChunksProg`, `choose_witnessCount_inSharpP`).
-/

namespace PNP.CH90LucasBinomialAndModPCore

open Finset

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Shortlex Order, and `PolyBound` -/

/-- Binary words over `Bool`. -/
abbrev Word := List Bool

/-- Decidable languages (and binary oracles) over `Word`. -/
abbrev Lang := Word → Bool

/-- The everywhere-false oracle used to execute oracle-free programs. -/
def emptyOracle : Lang := fun _ => false

/-- Boolean interpretation of a word: `true` iff the leading bit is `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` on a singleton word returns its bit. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` on the empty word is `false`. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Prefix-free 2-bit escaping of a word: `false ↦ [false, false]`, `true ↦ [false, true]`.
Every escaped pair starts with `false`, reserving `[true, true]` as an unambiguous delimiter. -/
def escapeWord : Word → Word
  | [] => []
  | false :: ws => false :: false :: escapeWord ws
  | true :: ws => false :: true :: escapeWord ws

/-- Escaping exactly doubles word length. -/
@[simp] theorem escapeWord_length (w : Word) : (escapeWord w).length = 2 * w.length := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [escapeWord, ih] <;> omega

/-- Self-delimiting pairing of two words: `escapeWord u ++ [true, true] ++ v`. -/
def pairWord (u v : Word) : Word :=
  escapeWord u ++ [true, true] ++ v

/-- Length of a self-delimiting pair `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp only [pairWord, List.length_append, escapeWord_length, List.length_cons, List.length_nil]
  omega

/-- Decodes a prefix-free escaped prefix up to the `[true, true]` delimiter, returning
`some (u, v)` on valid `pairWord u v` encodings and `none` otherwise. -/
def unpairWord : Word → Option (Word × Word)
  | false :: false :: rest =>
      match unpairWord rest with
      | some (u, v) => some (false :: u, v)
      | none => none
  | false :: true :: rest =>
      match unpairWord rest with
      | some (u, v) => some (true :: u, v)
      | none => none
  | true :: true :: rest => some ([], rest)
  | _ => none

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) :
    unpairWord (pairWord u v) = some (u, v) := by
  induction u with
  | nil => rfl
  | cons b us ih =>
      cases b <;> simp only [pairWord, escapeWord, List.cons_append, unpairWord] at ih ⊢ <;>
        rw [ih]

/-- `unpairWord` is sound: if `unpairWord w = some (u, v)`, then `w = pairWord u v`. -/
theorem pairWord_of_unpairWord : ∀ {w u v : Word},
    unpairWord w = some (u, v) → w = pairWord u v
  | false :: false :: rest, u, v, h => by
      simp only [unpairWord] at h
      cases hr : unpairWord rest with
      | none => simp [hr] at h
      | some p =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := pairWord_of_unpairWord hr
          simpa [pairWord, escapeWord] using congrArg (fun t => false :: false :: t) this
  | false :: true :: rest, u, v, h => by
      simp only [unpairWord] at h
      cases hr : unpairWord rest with
      | none => simp [hr] at h
      | some p =>
          simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have := pairWord_of_unpairWord hr
          simpa [pairWord, escapeWord] using congrArg (fun t => false :: true :: t) this
  | true :: true :: rest, u, v, h => by
      simp only [unpairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      rfl
  | [], _, _, h => by simp [unpairWord] at h
  | [false], _, _, h => by simp [unpairWord] at h
  | [true], _, _, h => by simp [unpairWord] at h
  | true :: false :: _, _, _, h => by simp [unpairWord] at h

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 := congrArg unpairWord h
  rw [unpairWord_pairWord, unpairWord_pairWord] at h1
  simpa using h1

/-- First projection of a self-delimiting pair (`[]` if malformed). -/
def fstWord (w : Word) : Word :=
  match unpairWord w with
  | some (u, _) => u
  | none => []

/-- Second projection of a self-delimiting pair (`[]` if malformed). -/
def sndWord (w : Word) : Word :=
  match unpairWord w with
  | some (_, v) => v
  | none => []

/-- Boolean predicate testing whether `w` is a well-formed `pairWord`. -/
def isPairWord (w : Word) : Bool :=
  (unpairWord w).isSome

/-- `fstWord` extracts `u` from `pairWord u v`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord]

/-- `sndWord` extracts `v` from `pairWord u v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord]

/-- `isPairWord` holds on every `pairWord u v`. -/
@[simp] theorem isPairWord_pairWord (u v : Word) : isPairWord (pairWord u v) = true := by
  simp [isPairWord]

/-- `isPairWord w = true` iff `w = pairWord (fstWord w) (sndWord w)`. -/
theorem isPairWord_iff (w : Word) :
    isPairWord w = true ↔ w = pairWord (fstWord w) (sndWord w) := by
  constructor
  · intro h
    cases hu : unpairWord w with
    | none => simp [isPairWord, hu] at h
    | some p =>
        simp only [fstWord, sndWord, hu]
        exact pairWord_of_unpairWord hu
  · intro h
    rw [h]
    exact isPairWord_pairWord _ _

/-- `fstWord w` is never longer than `w`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  cases hu : unpairWord w with
  | none => simp [fstWord, hu]
  | some p =>
      have hw := pairWord_of_unpairWord hu
      simp only [fstWord, hu]
      rw [hw, pairWord_length]
      omega

/-- `sndWord w` is never longer than `w`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  cases hu : unpairWord w with
  | none => simp [sndWord, hu]
  | some p =>
      have hw := pairWord_of_unpairWord hu
      simp only [sndWord, hu]
      rw [hw, pairWord_length]
      omega

/-- Strictly shorter second projection on any well-formed pair. -/
theorem sndWord_length_lt_of_isPair {w : Word} (h : isPairWord w = true) :
    (sndWord w).length < w.length := by
  conv_rhs => rw [(isPairWord_iff w).mp h, pairWord_length]
  omega

/-- Strict lexicographic comparison on equal-length words (`false < true`). -/
def wordLexLt : Word → Word → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
      if a = b then wordLexLt as bs else (!a && b)

/-- Strict shortlex total order on binary words: shorter words precede longer words, and
equal-length words are ordered lexicographically with `false < true`. -/
def wordLt (u v : Word) : Bool :=
  if u.length < v.length then true
  else if v.length < u.length then false
  else wordLexLt u v

/-- Non-strict shortlex order on binary words. -/
def wordLe (u v : Word) : Bool :=
  wordLt u v || decide (u = v)

/-- `wordLexLt` is irreflexive. -/
theorem wordLexLt_irrefl (u : Word) : wordLexLt u u = false := by
  induction u with
  | nil => rfl
  | cons a us ih => simp [wordLexLt, ih]

/-- `wordLexLt` is transitive. -/
theorem wordLexLt_trans : ∀ {u v w : Word},
    wordLexLt u v = true → wordLexLt v w = true → wordLexLt u w = true
  | [], [], _, h1, _ => by simp [wordLexLt] at h1
  | [], _ :: _, [], _, h2 => by simp [wordLexLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [wordLexLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [wordLexLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
      simp only [wordLexLt] at h1 h2 ⊢
      cases a <;> cases b <;> cases c <;> simp at h1 h2 ⊢
      · exact wordLexLt_trans h1 h2
      · exact wordLexLt_trans h1 h2

/-- `wordLexLt` is trichotomous on all words. -/
theorem wordLexLt_trichotomy : ∀ (u v : Word),
    wordLexLt u v = true ∨ u = v ∨ wordLexLt v u = true
  | [], [] => Or.inr (Or.inl rfl)
  | [], _ :: _ => Or.inl rfl
  | _ :: _, [] => Or.inr (Or.inr rfl)
  | a :: as, b :: bs => by
      cases a <;> cases b
      · rcases wordLexLt_trichotomy as bs with h | rfl | h
        · exact Or.inl (by simpa [wordLexLt] using h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simpa [wordLexLt] using h))
      · exact Or.inl (by simp [wordLexLt])
      · exact Or.inr (Or.inr (by simp [wordLexLt]))
      · rcases wordLexLt_trichotomy as bs with h | rfl | h
        · exact Or.inl (by simpa [wordLexLt] using h)
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (by simpa [wordLexLt] using h))

/-- `wordLt` is irreflexive. -/
theorem wordLt_irrefl (u : Word) : wordLt u u = false := by
  simp [wordLt, wordLexLt_irrefl]

/-- `wordLt` is asymmetric. -/
theorem wordLt_asymm {u v : Word} (h1 : wordLt u v = true) : wordLt v u = false := by
  unfold wordLt at h1 ⊢
  split_ifs at h1 ⊢ with hlt1 hlt2 hlt3
  all_goals try omega
  all_goals try simp_all
  · rcases wordLexLt_trichotomy u v with h | rfl | h
    · by_contra hvu
      have hvu' : wordLexLt v u = true := Bool.eq_true_of_not_eq_false hvu
      have hself := wordLexLt_trans h hvu'
      rw [wordLexLt_irrefl] at hself
      exact Bool.noConfusion hself
    · rw [wordLexLt_irrefl] at h1; exact Bool.noConfusion h1
    · have hself := wordLexLt_trans h1 h
      rw [wordLexLt_irrefl] at hself
      exact Bool.noConfusion hself

/-- `wordLt` is transitive. -/
theorem wordLt_trans {u v w : Word} (h1 : wordLt u v = true) (h2 : wordLt v w = true) :
    wordLt u w = true := by
  unfold wordLt at h1 h2 ⊢
  split_ifs at h1 h2 ⊢
  all_goals try omega
  all_goals try simp_all
  exact wordLexLt_trans h1 h2

/-- `wordLt` is trichotomous on all binary words. -/
theorem wordLt_trichotomy (u v : Word) :
    wordLt u v = true ∨ u = v ∨ wordLt v u = true := by
  unfold wordLt
  by_cases h1 : u.length < v.length
  · exact Or.inl (by simp [h1])
  · by_cases h2 : v.length < u.length
    · exact Or.inr (Or.inr (by simp [h2]))
    · simp only [h1, h2, ↓reduceIte]
      exact wordLexLt_trichotomy u v

/-- `wordLe` is reflexive. -/
theorem wordLe_refl (u : Word) : wordLe u u = true := by
  simp [wordLe]

/-- `wordLe` is antisymmetric. -/
theorem wordLe_antisymm {u v : Word} (h1 : wordLe u v = true) (h2 : wordLe v u = true) :
    u = v := by
  simp only [wordLe, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · have := wordLt_asymm h1; rw [this] at h2; exact Bool.noConfusion h2
    · rfl
  · rfl

/-- `wordLe` is transitive. -/
theorem wordLe_trans {u v w : Word} (h1 : wordLe u v = true) (h2 : wordLe v w = true) :
    wordLe u w = true := by
  simp only [wordLe, Bool.or_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (wordLt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

/-- `wordLe` is total. -/
theorem wordLe_total (u v : Word) : wordLe u v = true ∨ wordLe v u = true := by
  rcases wordLt_trichotomy u v with h | rfl | h
  · exact Or.inl (by simp [wordLe, h])
  · exact Or.inl (wordLe_refl u)
  · exact Or.inr (by simp [wordLe, h])

/-- `wordLt` holds iff `wordLe` holds and the words are distinct. -/
theorem wordLt_iff_wordLe_and_ne (u v : Word) :
    wordLt u v = true ↔ wordLe u v = true ∧ u ≠ v := by
  constructor
  · intro h
    refine ⟨by simp [wordLe, h], fun heq => ?_⟩
    subst heq
    rw [wordLt_irrefl] at h
    exact Bool.noConfusion h
  · rintro ⟨hle, hne⟩
    simp only [wordLe, Bool.or_eq_true, decide_eq_true_eq] at hle
    exact hle.resolve_right hne

/-- The finite set of all binary words of exact length `m`. -/
def fixedLenWords : Nat → Finset Word
  | 0 => {[]}
  | m + 1 =>
      (fixedLenWords m).image (List.cons false) ∪
      (fixedLenWords m).image (List.cons true)

/-- Membership in `fixedLenWords m` is equivalent to having length `m`. -/
@[simp] theorem mem_fixedLenWords {m : Nat} {w : Word} :
    w ∈ fixedLenWords m ↔ w.length = m := by
  induction m generalizing w with
  | zero =>
      simp [fixedLenWords]
  | succ m ih =>
      simp only [fixedLenWords, Finset.mem_union, Finset.mem_image, ih]
      constructor
      · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [hu]
      · intro h
        cases w with
        | nil => simp at h
        | cons b ws =>
            simp only [List.length_cons, Nat.succ.injEq] at h
            cases b
            · exact Or.inl ⟨ws, h, rfl⟩
            · exact Or.inr ⟨ws, h, rfl⟩

/-- `fixedLenWords m` contains exactly `2 ^ m` binary words. -/
@[simp] theorem card_fixedLenWords (m : Nat) : (fixedLenWords m).card = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih =>
      have hdisj : Disjoint ((fixedLenWords m).image (List.cons false))
          ((fixedLenWords m).image (List.cons true)) := by
        rw [Finset.disjoint_left]
        intro w h1 h2
        rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v, _, hv⟩
        exact Bool.noConfusion (List.cons.inj hv).1
      rw [fixedLenWords, Finset.card_union_of_disjoint hdisj,
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          Finset.card_image_of_injective _ (fun _ _ h => (List.cons.inj h).2),
          ih, Nat.pow_succ]
      omega

/-- Concrete polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (b : PolyBound) (n : Nat) : Nat :=
  b.coeff * (n + 1) ^ b.deg

/-- `PolyBound.eval` is monotone in the input length `n`. -/
theorem PolyBound.eval_mono (b : PolyBound) {n m : Nat} (h : n ≤ m) :
    b.eval n ≤ b.eval m :=
  Nat.mul_le_mul_left b.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) b.deg)

/-- Constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Evaluating `PolyBound.const c` gives `c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.linear : PolyBound := ⟨1, 1⟩

/-- Evaluating `PolyBound.linear` gives `n + 1`. -/
@[simp] theorem PolyBound.eval_linear (n : Nat) : PolyBound.linear.eval n = n + 1 := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Polynomial bound dominating the sum of two polynomial bounds. -/
def PolyBound.add (b₁ b₂ : PolyBound) : PolyBound :=
  ⟨b₁.coeff + b₂.coeff, max b₁.deg b₂.deg⟩

/-- `PolyBound.add` dominates the pointwise sum `b₁.eval n + b₂.eval n`. -/
theorem PolyBound.le_eval_add (b₁ b₂ : PolyBound) (n : Nat) :
    b₁.eval n + b₂.eval n ≤ (b₁.add b₂).eval n := by
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  have h1 : (n + 1) ^ b₁.deg ≤ (n + 1) ^ max b₁.deg b₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ b₂.deg ≤ (n + 1) ^ max b₁.deg b₂.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- Exact product of two polynomial bounds. -/
def PolyBound.mul (b₁ b₂ : PolyBound) : PolyBound :=
  ⟨b₁.coeff * b₂.coeff, b₁.deg + b₂.deg⟩

/-- `PolyBound.mul` evaluates to the exact product `b₁.eval n * b₂.eval n`. -/
@[simp] theorem PolyBound.eval_mul (b₁ b₂ : PolyBound) (n : Nat) :
    (b₁.mul b₂).eval n = b₁.eval n * b₂.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, pow_add]
  ring

/-- Scaling a polynomial bound by a constant factor `k`. -/
def PolyBound.scale (k : Nat) (b : PolyBound) : PolyBound :=
  ⟨k * b.coeff, b.deg⟩

/-- `PolyBound.scale` multiplies the evaluation by `k`. -/
@[simp] theorem PolyBound.eval_scale (k : Nat) (b : PolyBound) (n : Nat) :
    (b.scale k).eval n = k * b.eval n := by
  simp only [PolyBound.eval, PolyBound.scale, Nat.mul_assoc]

/-- Polynomial bound dominating the composition `n ↦ b₂.eval (b₁.eval n)`. -/
def PolyBound.comp (b₂ b₁ : PolyBound) : PolyBound :=
  ⟨b₂.coeff * (b₁.coeff + 1) ^ b₂.deg, b₁.deg * b₂.deg⟩

/-- `PolyBound.comp` dominates `b₂.eval (b₁.eval n)` for every `n`. -/
theorem PolyBound.le_eval_comp (b₂ b₁ : PolyBound) (n : Nat) :
    b₂.eval (b₁.eval n) ≤ (b₂.comp b₁).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have hbase : b₁.coeff * (n + 1) ^ b₁.deg + 1 ≤ (b₁.coeff + 1) * (n + 1) ^ b₁.deg := by
    have hpow : 1 ≤ (n + 1) ^ b₁.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    rw [Nat.add_mul, Nat.one_mul]
    omega
  calc b₂.coeff * (b₁.coeff * (n + 1) ^ b₁.deg + 1) ^ b₂.deg
      ≤ b₂.coeff * ((b₁.coeff + 1) * (n + 1) ^ b₁.deg) ^ b₂.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = b₂.coeff * ((b₁.coeff + 1) ^ b₂.deg * ((n + 1) ^ b₁.deg) ^ b₂.deg) := by
        rw [Nat.mul_pow]
    _ = b₂.coeff * (b₁.coeff + 1) ^ b₂.deg * (n + 1) ^ (b₁.deg * b₂.deg) := by
        rw [← pow_mul, Nat.mul_assoc]

/-- Polynomial bound dominating the pointwise maximum of two polynomial bounds. -/
def PolyBound.maxBound (b₁ b₂ : PolyBound) : PolyBound :=
  ⟨max b₁.coeff b₂.coeff, max b₁.deg b₂.deg⟩

/-- `b₁.eval n ≤ (b₁.maxBound b₂).eval n`. -/
theorem PolyBound.le_eval_maxBound_left (b₁ b₂ : PolyBound) (n : Nat) :
    b₁.eval n ≤ (b₁.maxBound b₂).eval n :=
  Nat.mul_le_mul (Nat.le_max_left _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _))

/-- `b₂.eval n ≤ (b₁.maxBound b₂).eval n`. -/
theorem PolyBound.le_eval_maxBound_right (b₁ b₂ : PolyBound) (n : Nat) :
    b₂.eval n ≤ (b₁.maxBound b₂).eval n :=
  Nat.mul_le_mul (Nat.le_max_right _ _)
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _))

/-- Lifting any polynomial bound to ensure a positive constant floor `≥ 1`. -/
def PolyBound.ensurePos (b : PolyBound) : PolyBound :=
  ⟨max 1 b.coeff, b.deg⟩

/-- `b.eval n ≤ b.ensurePos.eval n`. -/
theorem PolyBound.le_ensurePos (b : PolyBound) (n : Nat) :
    b.eval n ≤ b.ensurePos.eval n :=
  Nat.mul_le_mul_right _ (Nat.le_max_right 1 b.coeff)

/-- `b.ensurePos.eval n` is always at least `1`. -/
theorem PolyBound.one_le_ensurePos (b : PolyBound) (n : Nat) :
    1 ≤ b.ensurePos.eval n := by
  have h1 : 1 ≤ max 1 b.coeff := Nat.le_max_left 1 b.coeff
  have h2 : 1 ≤ (n + 1) ^ b.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  exact Nat.mul_pos h1 h2

/-! ## Section 2: Concrete Clocked Syntactic `OracleProg` Model -/

/-- Countable syntactic language of clocked oracle word transducers over `Word = List Bool`.
No function-typed payloads appear in any constructor; every program is a finite AST executable
directly by `runProg` with explicit step counts and ordered query logs. -/
inductive OracleProg : Type where
  -- Emit the literal word `w`.
  | const (w : Word)
  -- Return the input word unchanged.
  | id
  -- Prepend bit `b` to the output of `p`.
  | cons (b : Bool) (p : OracleProg)
  -- Return `[true]` if `p` outputs `[]`, else `[false]`.
  | isNil (p : OracleProg)
  -- Return `[headD false]` of `p`'s output.
  | head (p : OracleProg)
  -- Drop the leading bit of `p`'s output.
  | tail (p : OracleProg)
  -- Return unary `List.replicate |p x| true`.
  | lenUnary (p : OracleProg)
  -- Return zero-padded `List.replicate |p x| false`.
  | zeros (p : OracleProg)
  -- Word concatenation `p x ++ q x`.
  | append (p q : OracleProg)
  -- Prefix slice `(p x).take |(n x)|`.
  | take (n p : OracleProg)
  -- Suffix slice `(p x).drop |(n x)|`.
  | drop (n p : OracleProg)
  -- Self-delimiting pairing `pairWord (p x) (q x)`.
  | pair (p q : OracleProg)
  -- First projection `fstWord (p x)`.
  | fst (p : OracleProg)
  -- Second projection `sndWord (p x)`.
  | snd (p : OracleProg)
  -- Pair validity check `[isPairWord (p x)]`.
  | isPair (p : OracleProg)
  -- Exact word equality `[p x == q x]`.
  | eqWord (p q : OracleProg)
  -- Strict shortlex comparison `[wordLt (p x) (q x)]`.
  | ltWord (p q : OracleProg)
  -- Length comparison `[|(p x)| ≤ |(q x)|]`.
  | lenLe (p q : OracleProg)
  -- Boolean negation `[!(wordToBool (p x))]`.
  | notB (p : OracleProg)
  -- Boolean conjunction `[wordToBool (p x) && wordToBool (q x)]`.
  | andB (p q : OracleProg)
  -- Sequential composition `g (f x)`.
  | comp (g f : OracleProg)
  -- Lazy conditional branch on `wordToBool (c x)`.
  | ite (c t e : OracleProg)
  -- Bounded loop: run `step` on `pairWord x acc` exactly `|(bound x)|` times from `init x`.
  | iter (bound init step : OracleProg)
  -- Adaptive oracle query `[A (arg x)]`.
  | query (arg : OracleProg)
  deriving DecidableEq, Repr

/-- Boolean disjunction derived from `notB` and `andB`. -/
def OracleProg.orB (p q : OracleProg) : OracleProg :=
  .notB (.andB (.notB p) (.notB q))

/-- Syntactic predicate certifying that an `OracleProg` contains zero `.query` nodes. -/
def OracleProg.isOracleFree : OracleProg → Bool
  | .const _ => true
  | .id => true
  | .cons _ p => p.isOracleFree
  | .isNil p => p.isOracleFree
  | .head p => p.isOracleFree
  | .tail p => p.isOracleFree
  | .lenUnary p => p.isOracleFree
  | .zeros p => p.isOracleFree
  | .append p q => p.isOracleFree && q.isOracleFree
  | .take n p => n.isOracleFree && p.isOracleFree
  | .drop n p => n.isOracleFree && p.isOracleFree
  | .pair p q => p.isOracleFree && q.isOracleFree
  | .fst p => p.isOracleFree
  | .snd p => p.isOracleFree
  | .isPair p => p.isOracleFree
  | .eqWord p q => p.isOracleFree && q.isOracleFree
  | .ltWord p q => p.isOracleFree && q.isOracleFree
  | .lenLe p q => p.isOracleFree && q.isOracleFree
  | .notB p => p.isOracleFree
  | .andB p q => p.isOracleFree && q.isOracleFree
  | .comp g f => g.isOracleFree && f.isOracleFree
  | .ite c t e => c.isOracleFree && t.isOracleFree && e.isOracleFree
  | .iter b i s => b.isOracleFree && i.isOracleFree && s.isOracleFree
  | .query _ => false

/-- `orB` preserves oracle-freeness. -/
@[simp] theorem OracleProg.isOracleFree_orB (p q : OracleProg) :
    (OracleProg.orB p q).isOracleFree = (p.isOracleFree && q.isOracleFree) := rfl

/-- Complete execution record of an `OracleProg`: output word, total step count, and ordered list
of oracle queries issued during execution. -/
structure ProgResult where
  -- Output bit string.
  val : Word
  -- Total elementary steps charged during execution.
  steps : Nat
  -- Ordered list of oracle queries issued during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Helper executing the bounded loop body `step` for `k` iterations on fixed outer input `x`. -/
def runIter (runStep : Word → ProgResult) (x : Word) : Nat → ProgResult → ProgResult
  | 0, acc => acc
  | k + 1, acc =>
      let rs := runStep (pairWord x acc.val)
      let acc' : ProgResult :=
        ⟨rs.val, acc.steps + rs.steps + 2 * x.length + acc.val.length + 3,
          acc.queries ++ rs.queries⟩
      runIter runStep x k acc'

/-- Concrete step-counted operational semantics for `OracleProg` relative to oracle `A`. -/
def runProg : OracleProg → Lang → Word → ProgResult
  | .const w, _, _ => ⟨w, w.length + 1, []⟩
  | .id, _, x => ⟨x, x.length + 1, []⟩
  | .cons b p, A, x =>
      let rp := runProg p A x
      ⟨b :: rp.val, rp.steps + 1, rp.queries⟩
  | .isNil p, A, x =>
      let rp := runProg p A x
      ⟨[rp.val.isEmpty], rp.steps + 1, rp.queries⟩
  | .head p, A, x =>
      let rp := runProg p A x
      ⟨[rp.val.headD false], rp.steps + 1, rp.queries⟩
  | .tail p, A, x =>
      let rp := runProg p A x
      ⟨rp.val.tail, rp.steps + 1, rp.queries⟩
  | .lenUnary p, A, x =>
      let rp := runProg p A x
      ⟨List.replicate rp.val.length true, rp.steps + rp.val.length + 1, rp.queries⟩
  | .zeros p, A, x =>
      let rp := runProg p A x
      ⟨List.replicate rp.val.length false, rp.steps + rp.val.length + 1, rp.queries⟩
  | .append p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨rp.val ++ rq.val, rp.steps + rq.steps + rp.val.length + 1, rp.queries ++ rq.queries⟩
  | .take n p, A, x =>
      let rn := runProg n A x
      let rp := runProg p A x
      ⟨rp.val.take rn.val.length, rn.steps + rp.steps + rn.val.length + 1,
        rn.queries ++ rp.queries⟩
  | .drop n p, A, x =>
      let rn := runProg n A x
      let rp := runProg p A x
      ⟨rp.val.drop rn.val.length, rn.steps + rp.steps + rn.val.length + 1,
        rn.queries ++ rp.queries⟩
  | .pair p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨pairWord rp.val rq.val,
        rp.steps + rq.steps + 2 * rp.val.length + rq.val.length + 3,
        rp.queries ++ rq.queries⟩
  | .fst p, A, x =>
      let rp := runProg p A x
      ⟨fstWord rp.val, rp.steps + rp.val.length + 1, rp.queries⟩
  | .snd p, A, x =>
      let rp := runProg p A x
      ⟨sndWord rp.val, rp.steps + rp.val.length + 1, rp.queries⟩
  | .isPair p, A, x =>
      let rp := runProg p A x
      ⟨[isPairWord rp.val], rp.steps + rp.val.length + 1, rp.queries⟩
  | .eqWord p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨[rp.val == rq.val], rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .ltWord p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨[wordLt rp.val rq.val], rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .lenLe p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨[decide (rp.val.length ≤ rq.val.length)],
        rp.steps + rq.steps + rp.val.length + rq.val.length + 1,
        rp.queries ++ rq.queries⟩
  | .notB p, A, x =>
      let rp := runProg p A x
      ⟨[!wordToBool rp.val], rp.steps + 1, rp.queries⟩
  | .andB p q, A, x =>
      let rp := runProg p A x
      let rq := runProg q A x
      ⟨[wordToBool rp.val && wordToBool rq.val], rp.steps + rq.steps + 1,
        rp.queries ++ rq.queries⟩
  | .comp g f, A, x =>
      let rf := runProg f A x
      let rg := runProg g A rf.val
      ⟨rg.val, rf.steps + rg.steps + 1, rf.queries ++ rg.queries⟩
  | .ite c t e, A, x =>
      let rc := runProg c A x
      if wordToBool rc.val then
        let rt := runProg t A x
        ⟨rt.val, rc.steps + rt.steps + 1, rc.queries ++ rt.queries⟩
      else
        let re := runProg e A x
        ⟨re.val, rc.steps + re.steps + 1, rc.queries ++ re.queries⟩
  | .iter b i s, A, x =>
      let rb := runProg b A x
      let ri := runProg i A x
      let initAcc : ProgResult :=
        ⟨ri.val, rb.steps + ri.steps + 1, rb.queries ++ ri.queries⟩
      runIter (runProg s A) x rb.val.length initAcc
  | .query arg, A, x =>
      let ra := runProg arg A x
      ⟨[A ra.val], ra.steps + ra.val.length + 1, ra.queries ++ [ra.val]⟩

/-- Evaluating `OracleProg.orB` returns the Boolean disjunction of its subprograms. -/
@[simp] theorem runProg_orB_val (p q : OracleProg) (A : Lang) (x : Word) :
    (runProg (.orB p q) A x).val =
      [wordToBool (runProg p A x).val || wordToBool (runProg q A x).val] := by
  simp only [OracleProg.orB, runProg, wordToBool_singleton]
  cases wordToBool (runProg p A x).val <;> cases wordToBool (runProg q A x).val <;> rfl

/-- `runIter` preserves positive step counts. -/
theorem runIter_steps_pos (runStep : Word → ProgResult) (x : Word) :
    ∀ (k : Nat) (acc : ProgResult), 1 ≤ acc.steps → 1 ≤ (runIter runStep x k acc).steps
  | 0, _, h => h
  | k + 1, acc, h => runIter_steps_pos runStep x k _ (by dsimp; omega)

/-- Every `runProg` execution charges at least `1` step. -/
theorem runProg_steps_pos (p : OracleProg) (A : Lang) (x : Word) :
    1 ≤ (runProg p A x).steps := by
  induction p generalizing x with
  | const w => simp [runProg]
  | id => simp [runProg]
  | cons b p ih => simp only [runProg]; have := ih x; omega
  | isNil p ih => simp only [runProg]; have := ih x; omega
  | head p ih => simp only [runProg]; have := ih x; omega
  | tail p ih => simp only [runProg]; have := ih x; omega
  | lenUnary p ih => simp only [runProg]; have := ih x; omega
  | zeros p ih => simp only [runProg]; have := ih x; omega
  | append p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | take n p ihn ihp => simp only [runProg]; have := ihn x; have := ihp x; omega
  | drop n p ihn ihp => simp only [runProg]; have := ihn x; have := ihp x; omega
  | pair p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | fst p ih => simp only [runProg]; have := ih x; omega
  | snd p ih => simp only [runProg]; have := ih x; omega
  | isPair p ih => simp only [runProg]; have := ih x; omega
  | eqWord p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | ltWord p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | lenLe p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | notB p ih => simp only [runProg]; have := ih x; omega
  | andB p q ihp ihq => simp only [runProg]; have := ihp x; have := ihq x; omega
  | comp g f ihg ihf => simp only [runProg]; have := ihf x; have := ihg (runProg f A x).val; omega
  | ite c t e ihc iht ihe =>
      simp only [runProg]
      split_ifs <;> dsimp only
      · have := ihc x; have := iht x; omega
      · have := ihc x; have := ihe x; omega
  | iter b i s ihb ihi _ =>
      simp only [runProg]
      exact runIter_steps_pos _ _ _ _ (by dsimp only; have := ihb x; have := ihi x; omega)
  | query arg ih => simp only [runProg]; have := ih x; omega

/-- Helper invariant for `runIter`: output length never exceeds accumulated steps. -/
theorem runIter_val_length_le_steps (runStep : Word → ProgResult)
    (hstep : ∀ y, (runStep y).val.length ≤ (runStep y).steps) (x : Word) :
    ∀ (k : Nat) (acc : ProgResult), acc.val.length ≤ acc.steps →
      (runIter runStep x k acc).val.length ≤ (runIter runStep x k acc).steps
  | 0, _, h => h
  | k + 1, acc, _ =>
      runIter_val_length_le_steps runStep hstep x k _ (by
        dsimp
        have hs := hstep (pairWord x acc.val)
        omega)

/-- Golden resource invariant 1: the output bit-length of any `OracleProg` execution is bounded by
its step count. -/
theorem runProg_val_length_le_steps (p : OracleProg) (A : Lang) (x : Word) :
    (runProg p A x).val.length ≤ (runProg p A x).steps := by
  induction p generalizing x with
  | const w => simp [runProg]
  | id => simp [runProg]
  | cons b p ih => simp only [runProg, List.length_cons]; have := ih x; omega
  | isNil p ih => simp only [runProg, List.length_singleton]; have := runProg_steps_pos p A x; omega
  | head p ih => simp only [runProg, List.length_singleton]; have := runProg_steps_pos p A x; omega
  | tail p ih => simp only [runProg, List.length_tail]; have := ih x; omega
  | lenUnary p ih => simp only [runProg, List.length_replicate]; omega
  | zeros p ih => simp only [runProg, List.length_replicate]; omega
  | append p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | take n p ihn ihp =>
      simp only [runProg, List.length_take]; have := ihn x; have := ihp x; omega
  | drop n p ihn ihp =>
      simp only [runProg, List.length_drop]; have := ihn x; have := ihp x; omega
  | pair p q ihp ihq =>
      simp only [runProg, pairWord_length]; omega
  | fst p ih =>
      simp only [runProg]; have := fstWord_length_le (runProg p A x).val; omega
  | snd p ih =>
      simp only [runProg]; have := sndWord_length_le (runProg p A x).val; omega
  | isPair p ih =>
      simp only [runProg, List.length_singleton]; omega
  | eqWord p q ihp ihq =>
      simp only [runProg, List.length_singleton]; omega
  | ltWord p q ihp ihq =>
      simp only [runProg, List.length_singleton]; omega
  | lenLe p q ihp ihq =>
      simp only [runProg, List.length_singleton]; omega
  | notB p ih =>
      simp only [runProg, List.length_singleton]; omega
  | andB p q ihp ihq =>
      simp only [runProg, List.length_singleton]; omega
  | comp g f ihg ihf =>
      simp only [runProg]; have := ihg (runProg f A x).val; omega
  | ite c t e ihc iht ihe =>
      simp only [runProg]
      split_ifs <;> dsimp only
      · have := iht x; omega
      · have := ihe x; omega
  | iter b i s ihb ihi ihs =>
      simp only [runProg]
      exact runIter_val_length_le_steps (runProg s A) ihs x _ _ (by dsimp only; have := ihi x; omega)
  | query arg ih =>
      simp only [runProg, List.length_singleton]; omega

/-- Helper invariant for `runIter`: query count never exceeds accumulated steps. -/
theorem runIter_queries_length_le_steps (runStep : Word → ProgResult)
    (hstep : ∀ y, (runStep y).queries.length ≤ (runStep y).steps) (x : Word) :
    ∀ (k : Nat) (acc : ProgResult), acc.queries.length ≤ acc.steps →
      (runIter runStep x k acc).queries.length ≤ (runIter runStep x k acc).steps
  | 0, _, h => h
  | k + 1, acc, h =>
      runIter_queries_length_le_steps runStep hstep x k _ (by
        dsimp
        rw [List.length_append]
        have hs := hstep (pairWord x acc.val)
        omega)

/-- Golden resource invariant 2: the number of oracle queries never exceeds the step count. -/
theorem runProg_queries_length_le_steps (p : OracleProg) (A : Lang) (x : Word) :
    (runProg p A x).queries.length ≤ (runProg p A x).steps := by
  induction p generalizing x with
  | const w => simp [runProg]
  | id => simp [runProg]
  | cons b p ih => simp only [runProg]; have := ih x; omega
  | isNil p ih => simp only [runProg]; have := ih x; omega
  | head p ih => simp only [runProg]; have := ih x; omega
  | tail p ih => simp only [runProg]; have := ih x; omega
  | lenUnary p ih => simp only [runProg]; have := ih x; omega
  | zeros p ih => simp only [runProg]; have := ih x; omega
  | append p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | take n p ihn ihp =>
      simp only [runProg, List.length_append]; have := ihn x; have := ihp x; omega
  | drop n p ihn ihp =>
      simp only [runProg, List.length_append]; have := ihn x; have := ihp x; omega
  | pair p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | fst p ih => simp only [runProg]; have := ih x; omega
  | snd p ih => simp only [runProg]; have := ih x; omega
  | isPair p ih => simp only [runProg]; have := ih x; omega
  | eqWord p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | ltWord p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | lenLe p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | notB p ih => simp only [runProg]; have := ih x; omega
  | andB p q ihp ihq =>
      simp only [runProg, List.length_append]; have := ihp x; have := ihq x; omega
  | comp g f ihg ihf =>
      simp only [runProg, List.length_append]; have := ihf x; have := ihg (runProg f A x).val; omega
  | ite c t e ihc iht ihe =>
      simp only [runProg]
      split_ifs <;> dsimp only
      · simp only [List.length_append]; have := ihc x; have := iht x; omega
      · simp only [List.length_append]; have := ihc x; have := ihe x; omega
  | iter b i s ihb ihi ihs =>
      simp only [runProg]
      refine runIter_queries_length_le_steps (runProg s A) ihs x _ _ ?_
      dsimp only
      simp only [List.length_append]
      have := ihb x; have := ihi x; omega
  | query arg ih =>
      simp only [runProg, List.length_append, List.length_singleton]
      have := ih x; omega

/-- Helper invariant for `runIter`: every recorded query has length bounded by accumulated steps. -/
theorem runIter_mem_queries_length_le_steps (runStep : Word → ProgResult)
    (hstep : ∀ y q, q ∈ (runStep y).queries → q.length ≤ (runStep y).steps) (x : Word) :
    ∀ (k : Nat) (acc : ProgResult), (∀ q ∈ acc.queries, q.length ≤ acc.steps) →
      ∀ q ∈ (runIter runStep x k acc).queries, q.length ≤ (runIter runStep x k acc).steps
  | 0, _, h, q, hq => h q hq
  | k + 1, acc, h, q, hq =>
      runIter_mem_queries_length_le_steps runStep hstep x k _ (by
        intro u hu
        dsimp at hu ⊢
        rcases List.mem_append.mp hu with h1 | h2
        · have := h u h1; omega
        · have := hstep (pairWord x acc.val) u h2; omega) q hq

/-- Golden resource invariant 3: every oracle query issued during `runProg` has bit-length at most
the total step count. -/
theorem runProg_mem_queries_length_le_steps (p : OracleProg) (A : Lang) (x : Word) :
    ∀ q ∈ (runProg p A x).queries, q.length ≤ (runProg p A x).steps := by
  induction p generalizing x with
  | const w => intro q hq; cases hq
  | id => intro q hq; cases hq
  | cons b p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | isNil p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | head p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | tail p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | lenUnary p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | zeros p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | append p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | take n p ihn ihp =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihn x u h1; omega
      · have := ihp x u h2; omega
  | drop n p ihn ihp =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihn x u h1; omega
      · have := ihp x u h2; omega
  | pair p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | fst p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | snd p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | isPair p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | eqWord p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | ltWord p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | lenLe p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | notB p ih => intro q hq; simp only [runProg] at hq ⊢; have := ih x q hq; omega
  | andB p q ihp ihq =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihp x u h1; omega
      · have := ihq x u h2; omega
  | comp g f ihg ihf =>
      intro u hu; simp only [runProg, List.mem_append] at hu ⊢
      rcases hu with h1 | h2
      · have := ihf x u h1; omega
      · have := ihg _ u h2; omega
  | ite c t e ihc iht ihe =>
      intro u hu; simp only [runProg] at hu ⊢
      split_ifs at hu ⊢ <;> dsimp only at hu ⊢
      · rcases List.mem_append.mp hu with h1 | h2
        · have := ihc x u h1; omega
        · have := iht x u h2; omega
      · rcases List.mem_append.mp hu with h1 | h2
        · have := ihc x u h1; omega
        · have := ihe x u h2; omega
  | iter b i s ihb ihi ihs =>
      intro u hu; simp only [runProg] at hu ⊢
      refine runIter_mem_queries_length_le_steps (runProg s A) ihs x _ _ ?_ u hu
      intro v hv
      dsimp only at hv ⊢
      rcases List.mem_append.mp hv with h1 | h2
      · have := ihb x v h1; omega
      · have := ihi x v h2; omega
  | query arg ih =>
      intro u hu; simp only [runProg, List.mem_append, List.mem_singleton] at hu ⊢
      rcases hu with h1 | rfl
      · have := ih x u h1; omega
      · omega

/-- Helper for oracle-independence of `runIter`. -/
theorem runIter_congr {f g : Word → ProgResult} (hfg : ∀ y, f y = g y) (x : Word) :
    ∀ (k : Nat) (acc : ProgResult), runIter f x k acc = runIter g x k acc
  | 0, _ => rfl
  | k + 1, acc => by
      simp only [runIter, hfg]
      exact runIter_congr hfg x k _

/-- Oracle-free programs produce identical results on all oracles and issue zero queries. -/
theorem runProg_eq_of_isOracleFree (p : OracleProg) (hp : p.isOracleFree = true)
    (A B : Lang) (x : Word) :
    runProg p A x = runProg p B x ∧ (runProg p A x).queries = [] := by
  induction p generalizing x with
  | const w => simp [runProg]
  | id => simp [runProg]
  | cons b p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | isNil p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | head p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | tail p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | lenUnary p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | zeros p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | append p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | take n p ihn ihp =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihn hp.1 x; obtain ⟨h3, h4⟩ := ihp hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | drop n p ihn ihp =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihn hp.1 x; obtain ⟨h3, h4⟩ := ihp hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | pair p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | fst p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | snd p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | isPair p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | eqWord p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | ltWord p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | lenLe p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | notB p ih =>
      obtain ⟨h1, h2⟩ := ih hp x; exact ⟨by simp [runProg, h1], by simp [runProg, h2]⟩
  | andB p q ihp ihq =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihp hp.1 x; obtain ⟨h3, h4⟩ := ihq hp.2 x
      exact ⟨by simp [runProg, h1, h3], by simp [runProg, h2, h4]⟩
  | comp g f ihg ihf =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihf hp.2 x
      obtain ⟨h3, h4⟩ := ihg hp.1 (runProg f A x).val
      refine ⟨?_, by simp [runProg, h2, h4]⟩
      simp only [runProg]
      rw [h3, h1]
  | ite c t e ihc iht ihe =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihc hp.1.1 x
      obtain ⟨h3, h4⟩ := iht hp.1.2 x
      obtain ⟨h5, h6⟩ := ihe hp.2 x
      refine ⟨?_, ?_⟩
      · simp only [runProg, h1]; split_ifs <;> simp [h3, h5]
      · simp only [runProg]; split_ifs <;> simp [h2, h4, h6]
  | iter b i s ihb ihi ihs =>
      simp only [OracleProg.isOracleFree, Bool.and_eq_true] at hp
      obtain ⟨h1, h2⟩ := ihb hp.1.1 x
      obtain ⟨h3, h4⟩ := ihi hp.1.2 x
      have hstepEq : ∀ y, runProg s A y = runProg s B y := fun y => (ihs hp.2 y).1
      have hstepQ : ∀ y, (runProg s A y).queries = [] := fun y => (ihs hp.2 y).2
      have hiterQ : ∀ (k : Nat) (acc : ProgResult),
          acc.queries = [] → (runIter (runProg s A) x k acc).queries = [] := by
        intro k
        induction k with
        | zero => intro acc ha; exact ha
        | succ k ihk =>
            intro acc ha
            apply ihk
            simp [ha, hstepQ]
      refine ⟨?_, ?_⟩
      · simp only [runProg, h1, h3]
        exact runIter_congr hstepEq x _ _
      · simp only [runProg]
        exact hiterQ _ _ (by simp [h2, h4])
  | query _ => simp [OracleProg.isOracleFree] at hp

/-- An oracle program `p` is clocked in polynomial time `T` when its step count is bounded by
`T.eval x.length` uniformly across ALL oracles `A` and ALL inputs `x`. -/
def PolyTimeOracleProg (p : OracleProg) (T : PolyBound) : Prop :=
  ∀ (A : Lang) (x : Word), (runProg p A x).steps ≤ T.eval x.length

/-- An oracle-free program `p` runs in polynomial time `T`. -/
def PolyTimeProg (p : OracleProg) (T : PolyBound) : Prop :=
  p.isOracleFree = true ∧ ∀ (x : Word), (runProg p emptyOracle x).steps ≤ T.eval x.length

/-- Every `PolyTimeProg` is a `PolyTimeOracleProg` with the same bound. -/
theorem PolyTimeProg.toOracle {p : OracleProg} {T : PolyBound} (h : PolyTimeProg p T) :
    PolyTimeOracleProg p T := by
  intro A x
  rw [(runProg_eq_of_isOracleFree p h.1 A emptyOracle x).1]
  exact h.2 x

/-- Weakening a `PolyTimeProg` time bound pointwise. -/
theorem PolyTimeProg.mono {p : OracleProg} {T₁ T₂ : PolyBound}
    (h : PolyTimeProg p T₁) (hle : ∀ n, T₁.eval n ≤ T₂.eval n) :
    PolyTimeProg p T₂ :=
  ⟨h.1, fun x => Nat.le_trans (h.2 x) (hle x.length)⟩

/-- Helper lemma: bounding `runIter` step count given uniform step and output-size bounds on each
iteration. -/
theorem runIter_steps_le (runStep : Word → ProgResult) (x : Word)
    (S V : Nat)
    (hstep : ∀ y, y.length ≤ 2 * x.length + V + 2 →
      (runStep y).steps ≤ S ∧ (runStep y).val.length ≤ V) :
    ∀ (k : Nat) (acc : ProgResult), acc.val.length ≤ V →
      (runIter runStep x k acc).steps ≤
        acc.steps + k * (S + 2 * x.length + V + 3) ∧
      (runIter runStep x k acc).val.length ≤ V
  | 0, acc, hacc => ⟨by simp [runIter], hacc⟩
  | k + 1, acc, hacc => by
      have hlen : (pairWord x acc.val).length ≤ 2 * x.length + V + 2 := by
        rw [pairWord_length]; omega
      obtain ⟨hs, hv⟩ := hstep (pairWord x acc.val) hlen
      obtain ⟨hrec, hrecV⟩ := runIter_steps_le runStep x S V hstep k
        ⟨(runStep (pairWord x acc.val)).val,
          acc.steps + (runStep (pairWord x acc.val)).steps + 2 * x.length + acc.val.length + 3,
          acc.queries ++ (runStep (pairWord x acc.val)).queries⟩ hv
      refine ⟨?_, hrecV⟩
      calc (runIter runStep x (k + 1) acc).steps
          ≤ (acc.steps + (runStep (pairWord x acc.val)).steps + 2 * x.length + acc.val.length + 3) +
              k * (S + 2 * x.length + V + 3) := hrec
        _ ≤ acc.steps + (k + 1) * (S + 2 * x.length + V + 3) := by
            rw [Nat.add_mul, Nat.one_mul]
            omega

/-! ### Compositional `PolyTimeProg` Combinators -/

/-- Constant programs run in polynomial time. -/
theorem polyTimeProg_const (w : Word) :
    ∃ T, PolyTimeProg (.const w) T :=
  ⟨PolyBound.const (w.length + 1), rfl, fun _ => by simp [runProg]⟩

/-- The identity program runs in linear time. -/
theorem polyTimeProg_id :
    ∃ T, PolyTimeProg .id T :=
  ⟨PolyBound.linear, rfl, fun x => by simp [runProg]⟩

/-- `cons` preserves polynomial time. -/
theorem polyTimeProg_cons (b : Bool) {p : OracleProg} {T : PolyBound}
    (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.cons b p) T' :=
  ⟨T.add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have h2 := PolyBound.le_eval_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    omega⟩

/-- `isNil` preserves polynomial time. -/
theorem polyTimeProg_isNil {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.isNil p) T' :=
  ⟨T.add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have h2 := PolyBound.le_eval_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    omega⟩

/-- `head` preserves polynomial time. -/
theorem polyTimeProg_head {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.head p) T' :=
  ⟨T.add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have h2 := PolyBound.le_eval_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    omega⟩

/-- `tail` preserves polynomial time. -/
theorem polyTimeProg_tail {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.tail p) T' :=
  ⟨T.add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have h2 := PolyBound.le_eval_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at h2
    omega⟩

/-- `lenUnary` preserves polynomial time. -/
theorem polyTimeProg_lenUnary {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.lenUnary p) T' :=
  ⟨(T.scale 2).add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have hlen := runProg_val_length_le_steps p emptyOracle x
    have h2 := PolyBound.le_eval_add (T.scale 2) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at h2
    omega⟩

/-- `zeros` preserves polynomial time. -/
theorem polyTimeProg_zeros {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.zeros p) T' :=
  ⟨(T.scale 2).add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have hlen := runProg_val_length_le_steps p emptyOracle x
    have h2 := PolyBound.le_eval_add (T.scale 2) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at h2
    omega⟩

/-- `append` preserves polynomial time. -/
theorem polyTimeProg_append {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.append p q) T' :=
  ⟨((Tp.scale 2).add Tq).add (PolyBound.const 1), by simp [OracleProg.isOracleFree, hp.1, hq.1],
    fun x => by
      simp only [runProg]
      have h1 := hp.2 x
      have h2 := hq.2 x
      have hlen := runProg_val_length_le_steps p emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tp.scale 2) Tq x.length
      have ha2 := PolyBound.le_eval_add ((Tp.scale 2).add Tq) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `take` preserves polynomial time. -/
theorem polyTimeProg_take {n p : OracleProg} {Tn Tp : PolyBound}
    (hn : PolyTimeProg n Tn) (hp : PolyTimeProg p Tp) :
    ∃ T', PolyTimeProg (.take n p) T' :=
  ⟨((Tn.scale 2).add Tp).add (PolyBound.const 1), by simp [OracleProg.isOracleFree, hn.1, hp.1],
    fun x => by
      simp only [runProg]
      have h1 := hn.2 x
      have h2 := hp.2 x
      have hlen := runProg_val_length_le_steps n emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tn.scale 2) Tp x.length
      have ha2 := PolyBound.le_eval_add ((Tn.scale 2).add Tp) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `drop` preserves polynomial time. -/
theorem polyTimeProg_drop {n p : OracleProg} {Tn Tp : PolyBound}
    (hn : PolyTimeProg n Tn) (hp : PolyTimeProg p Tp) :
    ∃ T', PolyTimeProg (.drop n p) T' :=
  ⟨((Tn.scale 2).add Tp).add (PolyBound.const 1), by simp [OracleProg.isOracleFree, hn.1, hp.1],
    fun x => by
      simp only [runProg]
      have h1 := hn.2 x
      have h2 := hp.2 x
      have hlen := runProg_val_length_le_steps n emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tn.scale 2) Tp x.length
      have ha2 := PolyBound.le_eval_add ((Tn.scale 2).add Tp) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `pair` preserves polynomial time. -/
theorem polyTimeProg_pair {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.pair p q) T' :=
  ⟨((Tp.scale 3).add (Tq.scale 2)).add (PolyBound.const 3),
    by simp [OracleProg.isOracleFree, hp.1, hq.1], fun x => by
      simp only [runProg]
      have h1 := hp.2 x
      have h2 := hq.2 x
      have hl1 := runProg_val_length_le_steps p emptyOracle x
      have hl2 := runProg_val_length_le_steps q emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tp.scale 3) (Tq.scale 2) x.length
      have ha2 := PolyBound.le_eval_add ((Tp.scale 3).add (Tq.scale 2))
        (PolyBound.const 3) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `fst` preserves polynomial time. -/
theorem polyTimeProg_fst {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.fst p) T' :=
  ⟨(T.scale 2).add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have hl := runProg_val_length_le_steps p emptyOracle x
    have ha := PolyBound.le_eval_add (T.scale 2) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha
    omega⟩

/-- `snd` preserves polynomial time. -/
theorem polyTimeProg_snd {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.snd p) T' :=
  ⟨(T.scale 2).add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have hl := runProg_val_length_le_steps p emptyOracle x
    have ha := PolyBound.le_eval_add (T.scale 2) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha
    omega⟩

/-- `isPair` preserves polynomial time. -/
theorem polyTimeProg_isPair {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.isPair p) T' :=
  ⟨(T.scale 2).add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have hl := runProg_val_length_le_steps p emptyOracle x
    have ha := PolyBound.le_eval_add (T.scale 2) (PolyBound.const 1) x.length
    simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha
    omega⟩

/-- `eqWord` preserves polynomial time. -/
theorem polyTimeProg_eqWord {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.eqWord p q) T' :=
  ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hp.1, hq.1], fun x => by
      simp only [runProg]
      have h1 := hp.2 x; have h2 := hq.2 x
      have hl1 := runProg_val_length_le_steps p emptyOracle x
      have hl2 := runProg_val_length_le_steps q emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tp.scale 2) (Tq.scale 2) x.length
      have ha2 := PolyBound.le_eval_add ((Tp.scale 2).add (Tq.scale 2))
        (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `ltWord` preserves polynomial time. -/
theorem polyTimeProg_ltWord {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.ltWord p q) T' :=
  ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hp.1, hq.1], fun x => by
      simp only [runProg]
      have h1 := hp.2 x; have h2 := hq.2 x
      have hl1 := runProg_val_length_le_steps p emptyOracle x
      have hl2 := runProg_val_length_le_steps q emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tp.scale 2) (Tq.scale 2) x.length
      have ha2 := PolyBound.le_eval_add ((Tp.scale 2).add (Tq.scale 2))
        (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `lenLe` preserves polynomial time. -/
theorem polyTimeProg_lenLe {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.lenLe p q) T' :=
  ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hp.1, hq.1], fun x => by
      simp only [runProg]
      have h1 := hp.2 x; have h2 := hq.2 x
      have hl1 := runProg_val_length_le_steps p emptyOracle x
      have hl2 := runProg_val_length_le_steps q emptyOracle x
      have ha1 := PolyBound.le_eval_add (Tp.scale 2) (Tq.scale 2) x.length
      have ha2 := PolyBound.le_eval_add ((Tp.scale 2).add (Tq.scale 2))
        (PolyBound.const 1) x.length
      simp only [PolyBound.eval_scale, PolyBound.eval_const] at ha1 ha2
      omega⟩

/-- `notB` preserves polynomial time. -/
theorem polyTimeProg_notB {p : OracleProg} {T : PolyBound} (hp : PolyTimeProg p T) :
    ∃ T', PolyTimeProg (.notB p) T' :=
  ⟨T.add (PolyBound.const 1), hp.1, fun x => by
    simp only [runProg]
    have h1 := hp.2 x
    have ha := PolyBound.le_eval_add T (PolyBound.const 1) x.length
    simp only [PolyBound.eval_const] at ha
    omega⟩

/-- `andB` preserves polynomial time. -/
theorem polyTimeProg_andB {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.andB p q) T' :=
  ⟨(Tp.add Tq).add (PolyBound.const 1), by simp [OracleProg.isOracleFree, hp.1, hq.1],
    fun x => by
      simp only [runProg]
      have h1 := hp.2 x; have h2 := hq.2 x
      have ha1 := PolyBound.le_eval_add Tp Tq x.length
      have ha2 := PolyBound.le_eval_add (Tp.add Tq) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha2
      omega⟩

/-- `orB` preserves polynomial time. -/
theorem polyTimeProg_orB {p q : OracleProg} {Tp Tq : PolyBound}
    (hp : PolyTimeProg p Tp) (hq : PolyTimeProg q Tq) :
    ∃ T', PolyTimeProg (.orB p q) T' := by
  obtain ⟨Tn1, hn1⟩ := polyTimeProg_notB hp
  obtain ⟨Tn2, hn2⟩ := polyTimeProg_notB hq
  obtain ⟨Ta, ha⟩ := polyTimeProg_andB hn1 hn2
  exact polyTimeProg_notB ha

/-- Sequential composition `comp` preserves polynomial time. -/
theorem polyTimeProg_comp {g f : OracleProg} {Tg Tf : PolyBound}
    (hg : PolyTimeProg g Tg) (hf : PolyTimeProg f Tf) :
    ∃ T', PolyTimeProg (.comp g f) T' :=
  ⟨(Tf.add (Tg.comp Tf)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hg.1, hf.1], fun x => by
      simp only [runProg]
      have h1 := hf.2 x
      have hl : (runProg f emptyOracle x).val.length ≤ Tf.eval x.length :=
        Nat.le_trans (runProg_val_length_le_steps f emptyOracle x) h1
      have h2 : (runProg g emptyOracle (runProg f emptyOracle x).val).steps ≤
          (Tg.comp Tf).eval x.length :=
        Nat.le_trans (hg.2 _) (Nat.le_trans (Tg.eval_mono hl) (PolyBound.le_eval_comp Tg Tf x.length))
      have ha1 := PolyBound.le_eval_add Tf (Tg.comp Tf) x.length
      have ha2 := PolyBound.le_eval_add (Tf.add (Tg.comp Tf)) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha2
      omega⟩

/-- Conditional branching `ite` preserves polynomial time. -/
theorem polyTimeProg_ite {c t e : OracleProg} {Tc Tt Te : PolyBound}
    (hc : PolyTimeProg c Tc) (ht : PolyTimeProg t Tt) (he : PolyTimeProg e Te) :
    ∃ T', PolyTimeProg (.ite c t e) T' :=
  ⟨(Tc.add (Tt.maxBound Te)).add (PolyBound.const 1),
    by simp [OracleProg.isOracleFree, hc.1, ht.1, he.1], fun x => by
      simp only [runProg]
      have h1 := hc.2 x
      have ha1 := PolyBound.le_eval_add Tc (Tt.maxBound Te) x.length
      have ha2 := PolyBound.le_eval_add (Tc.add (Tt.maxBound Te)) (PolyBound.const 1) x.length
      simp only [PolyBound.eval_const] at ha2
      split_ifs <;> dsimp only
      · have h2 := ht.2 x
        have hm := PolyBound.le_eval_maxBound_left Tt Te x.length
        omega
      · have h2 := he.2 x
        have hm := PolyBound.le_eval_maxBound_right Tt Te x.length
        omega⟩

/-! ### Concrete Unary Polynomial Arithmetic in `OracleProg` -/

/-- Unary multiplication program: on input `pairWord u v`, outputs
`List.replicate (u.length * v.length) true`. -/
def unaryMulProg : OracleProg :=
  .iter (.snd .id) (.const []) (.append (.lenUnary (.fst (.fst .id))) (.snd .id))

/-- `unaryMulProg` is oracle-free. -/
@[simp] theorem unaryMulProg_isOracleFree : unaryMulProg.isOracleFree = true := rfl

private theorem runIter_unaryMul (x : Word) :
    ∀ (k : Nat) (acc : ProgResult),
      (runIter (runProg (.append (.lenUnary (.fst (.fst .id))) (.snd .id)) emptyOracle)
        x k acc).val = List.replicate (k * (fstWord x).length) true ++ acc.val
  | 0, acc => by simp [runIter]
  | k + 1, acc => by
      dsimp only [runIter]
      rw [runIter_unaryMul x k]
      simp only [runProg, fstWord_pairWord, sndWord_pairWord]
      rw [← List.append_assoc, ← List.replicate_add]
      congr 2
      rw [Nat.add_mul, Nat.one_mul]

/-- Exact semantics of `unaryMulProg` on a pair of words. -/
theorem runProg_unaryMulProg_val (u v : Word) :
    (runProg unaryMulProg emptyOracle (pairWord u v)).val =
      List.replicate (u.length * v.length) true := by
  change (runIter (runProg (.append (.lenUnary (.fst (.fst .id))) (.snd .id)) emptyOracle)
    (pairWord u v) (runProg (.snd .id) emptyOracle (pairWord u v)).val.length
    ⟨(runProg (.const []) emptyOracle (pairWord u v)).val,
      (runProg (.snd .id) emptyOracle (pairWord u v)).steps +
        (runProg (.const []) emptyOracle (pairWord u v)).steps + 1,
      (runProg (.snd .id) emptyOracle (pairWord u v)).queries ++
        (runProg (.const []) emptyOracle (pairWord u v)).queries⟩).val = _
  rw [runIter_unaryMul]
  simp [runProg, fstWord_pairWord, sndWord_pairWord, Nat.mul_comm]

/-- `unaryMulProg` runs in polynomial time on all inputs. -/
theorem polyTimeProg_unaryMulProg : ∃ T, PolyTimeProg unaryMulProg T := by
  refine ⟨⟨64, 3⟩, unaryMulProg_isOracleFree, fun x => ?_⟩
  let stepP := OracleProg.append (.lenUnary (.fst (.fst .id))) (.snd .id)
  have hf : (fstWord x).length ≤ x.length := fstWord_length_le x
  have hs : (sndWord x).length ≤ x.length := sndWord_length_le x
  have hiter : ∀ (k : Nat) (acc : ProgResult),
      acc.val.length ≤ k * x.length →
      ∀ (m : Nat),
      (runIter (runProg stepP emptyOracle) x m acc).steps ≤
        acc.steps + m * (20 * x.length + 10 * ((k + m) * x.length) + 40) ∧
      (runIter (runProg stepP emptyOracle) x m acc).val.length ≤ (k + m) * x.length := by
    intro k acc hacc m
    induction m generalizing k acc with
    | zero => exact ⟨by simp [runIter], by simpa [runIter] using hacc⟩
    | succ m ihm =>
        have hstepVal : (runProg stepP emptyOracle (pairWord x acc.val)).val.length ≤
            (k + 1) * x.length := by
          simp only [stepP, runProg, fstWord_pairWord, sndWord_pairWord,
            List.length_append, List.length_replicate]
          rw [Nat.add_mul, Nat.one_mul]
          omega
        have hstepSteps : (runProg stepP emptyOracle (pairWord x acc.val)).steps ≤
            16 * x.length + 8 * acc.val.length + 30 := by
          simp only [stepP, runProg, fstWord_pairWord, sndWord_pairWord,
            pairWord_length, List.length_replicate]
          omega
        let nextAcc : ProgResult :=
          ⟨(runProg stepP emptyOracle (pairWord x acc.val)).val,
            acc.steps + (runProg stepP emptyOracle (pairWord x acc.val)).steps +
              2 * x.length + acc.val.length + 3,
            acc.queries ++ (runProg stepP emptyOracle (pairWord x acc.val)).queries⟩
        obtain ⟨h1, h2⟩ := ihm (k + 1) nextAcc hstepVal
        have hkm : k + 1 + m = k + (m + 1) := by omega
        rw [hkm] at h1 h2
        refine ⟨?_, h2⟩
        have hacc_le : acc.val.length ≤ (k + (m + 1)) * x.length :=
          Nat.le_trans hacc (Nat.mul_le_mul_right _ (by omega))
        change (runIter (runProg stepP emptyOracle) x m nextAcc).steps ≤ _
        calc (runIter (runProg stepP emptyOracle) x m nextAcc).steps
            ≤ nextAcc.steps +
                m * (20 * x.length + 10 * ((k + (m + 1)) * x.length) + 40) := h1
          _ ≤ acc.steps + (m + 1) * (20 * x.length + 10 * ((k + (m + 1)) * x.length) + 40) := by
              dsimp only [nextAcc]
              have hmul : (m + 1) * (20 * x.length + 10 * ((k + (m + 1)) * x.length) + 40) =
                  m * (20 * x.length + 10 * ((k + (m + 1)) * x.length) + 40) +
                  (20 * x.length + 10 * ((k + (m + 1)) * x.length) + 40) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hmul]
              omega
  let initAcc : ProgResult :=
    ⟨(runProg (.const []) emptyOracle x).val,
      (runProg (.snd .id) emptyOracle x).steps + (runProg (.const []) emptyOracle x).steps + 1,
      (runProg (.snd .id) emptyOracle x).queries ++ (runProg (.const []) emptyOracle x).queries⟩
  obtain ⟨hsteps, _⟩ := hiter 0 initAcc (by simp [initAcc, runProg]) (sndWord x).length
  simp only [Nat.zero_add] at hsteps
  have hinitSteps : initAcc.steps = 2 * x.length + 4 := by
    simp [initAcc, runProg]; omega
  rw [hinitSteps] at hsteps
  have hbound1 : (sndWord x).length * (20 * x.length + 10 * ((sndWord x).length * x.length) + 40) ≤
      x.length * (20 * x.length + 10 * (x.length * x.length) + 40) :=
    Nat.mul_le_mul hs (Nat.add_le_add_right
      (Nat.add_le_add_left (Nat.mul_le_mul_left 10 (Nat.mul_le_mul_right _ hs)) _) _)
  have hpoly : (2 * x.length + 4) +
      x.length * (20 * x.length + 10 * (x.length * x.length) + 40) ≤ 64 * (x.length + 1) ^ 3 := by
    have : 64 * (x.length + 1) ^ 3 =
        64 * x.length ^ 3 + 192 * x.length ^ 2 + 192 * x.length + 64 := by ring
    rw [this]
    have hmul : x.length * (20 * x.length + 10 * (x.length * x.length) + 40) =
        10 * x.length ^ 3 + 20 * x.length ^ 2 + 40 * x.length := by ring
    rw [hmul]
    omega
  change (runIter (runProg stepP emptyOracle) x (runProg (.snd .id) emptyOracle x).val.length
    initAcc).steps ≤ 64 * (x.length + 1) ^ 3
  have hlenEq : (runProg (.snd .id) emptyOracle x).val.length = (sndWord x).length := by
    simp [runProg]
  rw [hlenEq]
  omega

/-- Concrete `OracleProg` computing the unary representation `List.replicate ((|x| + 1) ^ d) true`. -/
def unarySuccPowProg : Nat → OracleProg
  | 0 => .const [true]
  | d + 1 => .comp unaryMulProg (.pair (.cons true (.lenUnary .id)) (unarySuccPowProg d))

/-- `unarySuccPowProg d` is oracle-free for every `d`. -/
theorem unarySuccPowProg_isOracleFree (d : Nat) :
    (unarySuccPowProg d).isOracleFree = true := by
  induction d with
  | zero => rfl
  | succ d ih => simp [unarySuccPowProg, OracleProg.isOracleFree, ih]

/-- `unarySuccPowProg d` outputs `List.replicate ((x.length + 1) ^ d) true`. -/
theorem runProg_unarySuccPowProg_val (d : Nat) (x : Word) :
    (runProg (unarySuccPowProg d) emptyOracle x).val =
      List.replicate ((x.length + 1) ^ d) true := by
  induction d with
  | zero => rfl
  | succ d ih =>
      simp only [unarySuccPowProg, runProg]
      rw [runProg_unaryMulProg_val, ih]
      simp only [List.length_cons, List.length_replicate, Nat.pow_succ, Nat.mul_comm]

/-- `unarySuccPowProg d` runs in polynomial time for every fixed exponent `d`. -/
theorem polyTimeProg_unarySuccPowProg (d : Nat) :
    ∃ T, PolyTimeProg (unarySuccPowProg d) T := by
  induction d with
  | zero => exact polyTimeProg_const [true]
  | succ d ih =>
      obtain ⟨Td, hd⟩ := ih
      obtain ⟨Tid, hid⟩ := polyTimeProg_id
      obtain ⟨Tlu, hlu⟩ := polyTimeProg_lenUnary hid
      obtain ⟨Tcs, hcs⟩ := polyTimeProg_cons true hlu
      obtain ⟨Tpr, hpr⟩ := polyTimeProg_pair hcs hd
      obtain ⟨Tm, hm⟩ := polyTimeProg_unaryMulProg
      exact polyTimeProg_comp hm hpr

/-- Concrete `OracleProg` computing `List.replicate (b.eval x.length) true` in polynomial time. -/
def polyUnaryProg (b : PolyBound) : OracleProg :=
  .comp unaryMulProg (.pair (.const (List.replicate b.coeff true)) (unarySuccPowProg b.deg))

/-- `polyUnaryProg b` is oracle-free. -/
theorem polyUnaryProg_isOracleFree (b : PolyBound) :
    (polyUnaryProg b).isOracleFree = true := by
  simp [polyUnaryProg, OracleProg.isOracleFree, unarySuccPowProg_isOracleFree]

/-- `polyUnaryProg b` outputs the exact unary word of length `b.eval x.length`. -/
theorem runProg_polyUnaryProg_val (b : PolyBound) (x : Word) :
    (runProg (polyUnaryProg b) emptyOracle x).val =
      List.replicate (b.eval x.length) true := by
  simp only [polyUnaryProg, runProg]
  rw [runProg_unaryMulProg_val, runProg_unarySuccPowProg_val]
  simp [PolyBound.eval]

/-- `polyUnaryProg b` runs in polynomial time for every `PolyBound`. -/
theorem polyTimeProg_polyUnaryProg (b : PolyBound) :
    ∃ T, PolyTimeProg (polyUnaryProg b) T := by
  obtain ⟨Tc, hc⟩ := polyTimeProg_const (List.replicate b.coeff true)
  obtain ⟨Td, hd⟩ := polyTimeProg_unarySuccPowProg b.deg
  obtain ⟨Tpr, hpr⟩ := polyTimeProg_pair hc hd
  obtain ⟨Tm, hm⟩ := polyTimeProg_unaryMulProg
  exact polyTimeProg_comp hm hpr

/-! ## Section 3: Complexity Classes (`P`, `NP`, `UP`, `FewP`, `#P`, `Mod_p P`, `⊕P`, Relativized) -/

/-- Acceptance predicate of verifier `V` on input `x` and witness `w` relative to oracle `A`. -/
def acceptsRel (V : OracleProg) (A : Lang) (x w : Word) : Bool :=
  wordToBool (runProg V A (pairWord x w)).val

/-- Oracle-free acceptance predicate of verifier `V` on input `x` and witness `w`. -/
def accepts (V : OracleProg) (x w : Word) : Bool :=
  acceptsRel V emptyOracle x w

/-- Exact number of accepting witnesses of length `q.eval x.length` for verifier `V` relative to
oracle `A`. -/
def witnessCountRel (V : OracleProg) (A : Lang) (q : PolyBound) (x : Word) : Nat :=
  ((fixedLenWords (q.eval x.length)).filter (fun w => acceptsRel V A x w)).card

/-- Oracle-free accepting witness count of length `q.eval x.length`. -/
def witnessCount (V : OracleProg) (q : PolyBound) (x : Word) : Nat :=
  witnessCountRel V emptyOracle q x

/-- Oracle-free verifiers have identical witness counts under any oracle. -/
theorem witnessCountRel_eq_of_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true)
    (A : Lang) (q : PolyBound) (x : Word) :
    witnessCountRel V A q x = witnessCount V q x := by
  simp only [witnessCountRel, witnessCount, acceptsRel]
  congr 1
  refine Finset.filter_congr fun w _ => ?_
  rw [(runProg_eq_of_isOracleFree V hV A emptyOracle (pairWord x w)).1]

/-- Relativized polynomial time `P^A`: decided by a clocked polynomial-time `OracleProg` with
access to oracle `A`. -/
def InPRel (A L : Lang) : Prop :=
  ∃ (M : OracleProg) (T : PolyBound),
    PolyTimeOracleProg M T ∧
    ∀ x : Word, wordToBool (runProg M A x).val = L x

/-- Unrelativized polynomial time `P`: decided by an oracle-free polynomial-time `OracleProg`. -/
def InP (L : Lang) : Prop :=
  ∃ (M : OracleProg) (T : PolyBound),
    PolyTimeProg M T ∧
    ∀ x : Word, wordToBool (runProg M emptyOracle x).val = L x

/-- Nondeterministic polynomial time `NP`: existence of at least one accepting witness. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : OracleProg) (T q : PolyBound),
    PolyTimeProg V T ∧
    ∀ x : Word, L x = true ↔ 1 ≤ witnessCount V q x

/-- Unambiguous polynomial time `UP`: at most `1` accepting witness per input. -/
def InUP (L : Lang) : Prop :=
  ∃ (V : OracleProg) (T q : PolyBound),
    PolyTimeProg V T ∧
    (∀ x : Word, witnessCount V q x ≤ 1) ∧
    (∀ x : Word, L x = true ↔ 1 ≤ witnessCount V q x)

/-- Few-witness polynomial time `FewP` (Allender 1986; Cai–Hemachandra 1990): an `NP` verifier
whose accepting witness count is bounded by a fixed polynomial `b(|x|)` on every input `x`. -/
def InFewP (L : Lang) : Prop :=
  ∃ (V : OracleProg) (T q b : PolyBound),
    PolyTimeProg V T ∧
    (∀ x : Word, witnessCount V q x ≤ b.eval x.length) ∧
    (∀ x : Word, L x = true ↔ 1 ≤ witnessCount V q x)

/-- Valiant's counting class `#P`: functions equal to the accepting witness count of an
oracle-free polynomial-time verifier. -/
def InSharpP (f : Word → Nat) : Prop :=
  ∃ (V : OracleProg) (T q : PolyBound),
    PolyTimeProg V T ∧
    ∀ x : Word, f x = witnessCount V q x

/-- Relativized modular counting class `Mod_p P^A`: `L x = true` iff the accepting witness count
of a clocked polynomial-time oracle verifier `V^A` is nonzero modulo `p`. -/
def InModPRel (p : Nat) (A L : Lang) : Prop :=
  ∃ (V : OracleProg) (T q : PolyBound),
    PolyTimeOracleProg V T ∧
    ∀ x : Word, L x = true ↔ witnessCountRel V A q x % p ≠ 0

/-- Unrelativized modular counting class `Mod_p P`: `L x = true` iff `f x % p ≠ 0` for some
`f ∈ #P`. -/
def InModP (p : Nat) (L : Lang) : Prop :=
  ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, L x = true ↔ f x % p ≠ 0

/-- Relativized parity polynomial time `⊕P^A := Mod_2 P^A`. -/
abbrev InParityPRel (A L : Lang) : Prop := InModPRel 2 A L

/-- Parity polynomial time `⊕P := Mod_2 P`. -/
abbrev InParityP (L : Lang) : Prop := InModP 2 L

/-- `InParityP` accepts iff some `#P` witness count is odd (`f x % 2 = 1`). -/
theorem inParityP_iff_odd (L : Lang) :
    InParityP L ↔ ∃ f : Word → Nat, InSharpP f ∧ ∀ x : Word, L x = true ↔ f x % 2 = 1 := by
  constructor
  · rintro ⟨f, hf, hL⟩
    refine ⟨f, hf, fun x => (hL x).trans ⟨fun h => by omega, fun h => by omega⟩⟩
  · rintro ⟨f, hf, hL⟩
    refine ⟨f, hf, fun x => (hL x).trans ⟨fun h => by omega, fun h => by omega⟩⟩

/-- `InP ⊆ InPRel A` for every oracle `A`. -/
theorem inP_subset_inPRel (A : Lang) {L : Lang} (h : InP L) : InPRel A L := by
  obtain ⟨M, T, hM, hL⟩ := h
  refine ⟨M, T, hM.toOracle, fun x => ?_⟩
  rw [(runProg_eq_of_isOracleFree M hM.1 A emptyOracle x).1]
  exact hL x

/-- `InP ⊆ InUP` (witness length `0`, unique empty witness `[]`). -/
theorem inP_subset_inUP {L : Lang} (h : InP L) : InUP L := by
  obtain ⟨M, T, hM, hL⟩ := h
  obtain ⟨Tfst, hfst⟩ := polyTimeProg_fst (polyTimeProg_id.choose_spec)
  obtain ⟨Tc, hc⟩ := polyTimeProg_comp hM hfst
  refine ⟨.comp M (.fst .id), Tc, PolyBound.const 0, hc, ?_, ?_⟩
  · intro x
    simp only [witnessCount, witnessCountRel, PolyBound.eval_const]
    exact Nat.le_trans (Finset.card_filter_le _ _) (by simp)
  · intro x
    simp only [witnessCount, witnessCountRel, PolyBound.eval_const, fixedLenWords, acceptsRel,
      runProg, fstWord_pairWord]
    rw [Finset.filter_singleton]
    have hx := hL x
    by_cases hLx : L x = true
    · simp [hx, hLx]
    · have hfalse : L x = false := Bool.eq_false_iff.mpr hLx
      simp [hx, hfalse]

/-- `InUP ⊆ InFewP` (with constant witness ceiling `b(n) = 1`). -/
theorem inUP_subset_inFewP {L : Lang} (h : InUP L) : InFewP L := by
  obtain ⟨V, T, q, hV, hub, hacc⟩ := h
  exact ⟨V, T, q, PolyBound.const 1, hV, fun x => by simpa using hub x, hacc⟩

/-- `InFewP ⊆ InNP`. -/
theorem inFewP_subset_inNP {L : Lang} (h : InFewP L) : InNP L := by
  obtain ⟨V, T, q, _, hV, _, hacc⟩ := h
  exact ⟨V, T, q, hV, hacc⟩

/-- `InPRel A ⊆ InModPRel p A` for every modulus `p ≥ 2`. -/
theorem inPRel_subset_inModPRel {p : Nat} (hp : 2 ≤ p) {A L : Lang} (h : InPRel A L) :
    InModPRel p A L := by
  obtain ⟨M, T, hM, hL⟩ := h
  let V : OracleProg := .comp M (.fst .id)
  have hVT : PolyTimeOracleProg V ((PolyBound.linear.scale 3).add (T.comp (PolyBound.linear.scale 3))) := by
    intro B z
    simp only [V, runProg]
    have h1 : (fstWord z).length ≤ z.length := fstWord_length_le z
    have hM1 : (runProg M B (fstWord z)).steps ≤ T.eval z.length :=
      Nat.le_trans (hM B (fstWord z)) (T.eval_mono h1)
    have hlin : z.length ≤ (PolyBound.linear.scale 3).eval z.length := by
      simp [PolyBound.eval, PolyBound.linear, PolyBound.scale]; omega
    have hM2 : T.eval z.length ≤ (T.comp (PolyBound.linear.scale 3)).eval z.length :=
      Nat.le_trans (T.eval_mono hlin) (PolyBound.le_eval_comp _ _ _)
    have hadd := PolyBound.le_eval_add (PolyBound.linear.scale 3)
      (T.comp (PolyBound.linear.scale 3)) z.length
    have h3 : 2 * z.length + 3 ≤ (PolyBound.linear.scale 3).eval z.length := by
      simp [PolyBound.eval, PolyBound.linear, PolyBound.scale]; omega
    omega
  refine ⟨V, _, PolyBound.const 0, hVT, fun x => ?_⟩
  simp only [V, witnessCountRel, PolyBound.eval_const, fixedLenWords, acceptsRel, runProg,
    fstWord_pairWord, Finset.filter_singleton]
  have hx := hL x
  by_cases hLx : L x = true
  · simp [hx, hLx, Nat.mod_eq_of_lt (by omega : 1 < p)]
  · have hfalse : L x = false := Bool.eq_false_iff.mpr hLx
    simp [hx, hfalse]

/-- `InPRel A ⊆ InParityPRel A`. -/
theorem inPRel_subset_inParityPRel {A L : Lang} (h : InPRel A L) : InParityPRel A L :=
  inPRel_subset_inModPRel (by omega) h

/-- Every oracle-free `InModP p L` implies `InModPRel p A L` for every oracle `A`. -/
theorem inModP_subset_inModPRel {p : Nat} (A : Lang) {L : Lang} (h : InModP p L) :
    InModPRel p A L := by
  obtain ⟨f, ⟨V, T, q, hV, hf⟩, hL⟩ := h
  refine ⟨V, T, q, hV.toOracle, fun x => ?_⟩
  rw [witnessCountRel_eq_of_isOracleFree hV.1 A q x, ← hf x]
  exact hL x

/-! ## Section 4: Pure-`ℕ` Lucas's Theorem and Cai–Hemachandra Binomial Indicators -/

/-- Shifted Pascal congruence modulo a prime `p`:
`Nat.choose (n + p) k ≡ Nat.choose n k + (if p ≤ k then Nat.choose n (k - p) else 0) [MOD p]`.
Proved in pure `ℕ` from Vandermonde's identity (`Nat.add_choose_eq`) and `Nat.Prime.dvd_choose_self`. -/
theorem choose_add_prime_modEq {p : Nat} (hp : Nat.Prime p) (n k : Nat) :
    Nat.choose (n + p) k ≡
      Nat.choose n k + (if p ≤ k then Nat.choose n (k - p) else 0) [MOD p] := by
  rw [Nat.add_choose_eq]
  have hterm : ∀ ij ∈ Finset.antidiagonal k,
      (ij.2 = 0 ∨ ij.2 = p) ∨ p ∣ Nat.choose n ij.1 * Nat.choose p ij.2 := by
    intro ⟨a, b⟩ _
    by_cases hb0 : b = 0
    · exact Or.inl (Or.inl hb0)
    · by_cases hbp : b = p
      · exact Or.inl (Or.inr hbp)
      · right
        by_cases hlt : b < p
        · exact dvd_mul_of_dvd_right (hp.dvd_choose_self hb0 hlt) _
        · have hgt : p < b := by omega
          rw [Nat.choose_eq_zero_of_lt hgt, Nat.mul_zero]
          exact dvd_zero p
  have hmodSum :
      (∑ ij ∈ Finset.antidiagonal k, Nat.choose n ij.1 * Nat.choose p ij.2) % p =
      (∑ ij ∈ (Finset.antidiagonal k).filter (fun ij => ij.2 = 0 ∨ ij.2 = p),
        Nat.choose n ij.1 * Nat.choose p ij.2) % p := by
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.antidiagonal k)
      (fun ij => ij.2 = 0 ∨ ij.2 = p)]
    have hdvd : p ∣ ∑ ij ∈ (Finset.antidiagonal k).filter (fun ij => ¬(ij.2 = 0 ∨ ij.2 = p)),
        Nat.choose n ij.1 * Nat.choose p ij.2 := by
      refine Finset.dvd_sum fun ij hij => ?_
      have hmem := Finset.mem_filter.mp hij
      exact (hterm ij hmem.1).resolve_left hmem.2
    obtain ⟨t, ht⟩ := hdvd
    rw [ht, Nat.add_mul_mod_self_left]
  change (∑ ij ∈ Finset.antidiagonal k, Nat.choose n ij.1 * Nat.choose p ij.2) % p = _
  rw [hmodSum]
  congr 1
  by_cases hpk : p ≤ k
  · have hfilt : (Finset.antidiagonal k).filter (fun ij => ij.2 = 0 ∨ ij.2 = p) =
        {(k, 0), (k - p, p)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert,
        Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · left; omega
        · right; omega
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨by omega, Or.inl rfl⟩
        · exact ⟨by omega, Or.inr rfl⟩
    rw [hfilt, Finset.sum_pair (by intro h; have := (Prod.mk.inj h).2; exact hp.ne_zero this.symm)]
    simp [hpk]
  · have hfilt : (Finset.antidiagonal k).filter (fun ij => ij.2 = 0 ∨ ij.2 = p) = {(k, 0)} := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hab, rfl | rfl⟩
        · omega
        · omega
      · rintro ⟨rfl, rfl⟩
        exact ⟨by omega, Or.inl rfl⟩
    rw [hfilt, Finset.sum_singleton]
    simp [hpk]

/-- Helper induction for pure-`ℕ` Lucas's theorem: for any prime `p`, quotient `q`, remainder
`r < p`, and `k : ℕ`, `Nat.choose (q * p + r) k ≡ Nat.choose q (k / p) * Nat.choose r (k % p) [MOD p]`. -/
theorem lucas_step_aux {p : Nat} (hp : Nat.Prime p) (q : Nat) :
    ∀ {r : Nat}, r < p → ∀ k : Nat,
      Nat.choose (q * p + r) k ≡ Nat.choose q (k / p) * Nat.choose r (k % p) [MOD p] := by
  have hp_pos : 0 < p := hp.pos
  induction q with
  | zero =>
      intro r hr k
      simp only [Nat.zero_mul, Nat.zero_add]
      by_cases hkp : k < p
      · rw [Nat.div_eq_of_lt hkp, Nat.mod_eq_of_lt hkp, Nat.choose_zero_right, Nat.one_mul]
      · have hge : p ≤ k := Nat.le_of_not_lt hkp
        have hrk : r < k := lt_of_lt_of_le hr hge
        have hdiv : 0 < k / p := Nat.div_pos hge hp_pos
        rw [Nat.choose_eq_zero_of_lt hrk, Nat.choose_eq_zero_of_lt hdiv, Nat.zero_mul]
  | succ q ih =>
      intro r hr k
      have heq : (q + 1) * p + r = (q * p + r) + p := by ring
      rw [heq]
      refine (choose_add_prime_modEq hp (q * p + r) k).trans ?_
      by_cases hpk : p ≤ k
      · simp only [hpk, ↓reduceIte]
        have h1 := ih hr k
        have h2 := ih hr (k - p)
        have hdiv_sub : (k - p) / p = k / p - 1 := by
          have hstep : (k - p + p) / p = (k - p) / p + 1 := Nat.add_div_right (k - p) hp_pos
          rw [Nat.sub_add_cancel hpk] at hstep
          exact Nat.eq_sub_of_add_eq hstep.symm
        have hmod_sub : (k - p) % p = k % p := by
          have hk : k = (k - p) + p := (Nat.sub_add_cancel hpk).symm
          conv_rhs => rw [hk]
          rw [Nat.add_mod_right]
        rw [hdiv_sub, hmod_sub] at h2
        have hsum := h1.add h2
        refine hsum.trans ?_
        have hdiv_pos : 1 ≤ k / p := Nat.div_pos hpk hp_pos
        have hsucc : k / p = (k / p - 1) + 1 := (Nat.sub_add_cancel hdiv_pos).symm
        have hpascal : Nat.choose q (k / p) + Nat.choose q (k / p - 1) =
            Nat.choose (q + 1) (k / p) := by
          nth_rw 1 [hsucc]
          nth_rw 3 [hsucc]
          rw [Nat.add_comm, Nat.choose_succ_succ]
        rw [← Nat.add_mul, hpascal]
      · simp only [hpk, ↓reduceIte, Nat.add_zero]
        have hkp : k < p := Nat.lt_of_not_ge hpk
        have hdiv0 : k / p = 0 := Nat.div_eq_of_lt hkp
        refine (ih hr k).trans ?_
        rw [hdiv0, Nat.choose_zero_right, Nat.choose_zero_right]

/-- **Pure-`ℕ` Lucas's Step Theorem:** For every prime `p` and `n, k : ℕ`,
`Nat.choose n k ≡ Nat.choose (n / p) (k / p) * Nat.choose (n % p) (k % p) [MOD p]`. -/
theorem lucas_step_nat {p : Nat} (hp : Nat.Prime p) (n k : Nat) :
    Nat.choose n k ≡ Nat.choose (n / p) (k / p) * Nat.choose (n % p) (k % p) [MOD p] := by
  have hdecomp : n = (n / p) * p + n % p := by
    have := Nat.div_add_mod n p
    linarith
  conv_lhs => rw [hdecomp]
  exact lucas_step_aux hp (n / p) (Nat.mod_lt n hp.pos) k

/-- **Pure-`ℕ` Prime-Power Lucas Extraction (`lucas_choose_prime_pow`):**
For every prime `p` and every `j, m : ℕ`, the binomial coefficient `Nat.choose m (p ^ j)` is
congruent modulo `p` to the `j`-th base-`p` digit `(m / p ^ j) % p` of `m`. -/
theorem lucas_choose_prime_pow {p : Nat} (hp : Nat.Prime p) (j : Nat) :
    ∀ m : Nat, Nat.choose m (p ^ j) % p = (m / p ^ j) % p := by
  induction j with
  | zero =>
      intro m
      simp [Nat.choose_one_right]
  | succ j ih =>
      intro m
      have hstep := lucas_step_nat hp m (p ^ (j + 1))
      have hp_pos : 0 < p := hp.pos
      have hpow_div : p ^ (j + 1) / p = p ^ j := by
        rw [Nat.pow_succ, Nat.mul_div_cancel _ hp_pos]
      have hpow_mod : p ^ (j + 1) % p = 0 := by
        rw [Nat.pow_succ, Nat.mul_mod_left]
      rw [hpow_div, hpow_mod, Nat.choose_zero_right, Nat.mul_one] at hstep
      have hdiv : m / p ^ (j + 1) = (m / p) / p ^ j := by
        rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
      calc Nat.choose m (p ^ (j + 1)) % p
          = Nat.choose (m / p) (p ^ j) % p := hstep
        _ = ((m / p) / p ^ j) % p := ih (m / p)
        _ = (m / p ^ (j + 1)) % p := by rw [hdiv]

/-- Every positive integer `m < p ^ k` (for base `p ≥ 2`) has at least one nonzero base-`p` digit
at some index `j < k`. -/
theorem exists_nonzero_base_digit {p : Nat} (hp : 2 ≤ p) :
    ∀ (k m : Nat), 1 ≤ m → m < p ^ k → ∃ j < k, (m / p ^ j) % p ≠ 0 := by
  intro k
  induction k with
  | zero =>
      intro m hm hlt
      simp at hlt
      omega
  | succ k ih =>
      intro m hm hlt
      by_cases hm0 : m % p ≠ 0
      · exact ⟨0, Nat.succ_pos k, by simpa using hm0⟩
      · push Not at hm0
        have hp_pos : 0 < p := by omega
        have hdiv_pos : 1 ≤ m / p := by
          by_contra h0
          have hz : m / p = 0 := Nat.eq_zero_of_not_pos (fun hp' => h0 hp')
          have hdm := Nat.div_add_mod m p
          rw [hz, hm0] at hdm
          omega
        have hdiv_lt : m / p < p ^ k := by
          rw [Nat.div_lt_iff_lt_mul hp_pos, ← Nat.pow_succ]
          exact hlt
        obtain ⟨j, hj, hdig⟩ := ih (m / p) hdiv_pos hdiv_lt
        refine ⟨j + 1, Nat.succ_lt_succ hj, ?_⟩
        have hshift : m / p ^ (j + 1) = (m / p) / p ^ j := by
          rw [Nat.pow_succ', Nat.div_div_eq_div_mul]
        rwa [hshift]

/-- **Lucas Nonvanishing Witness:** For every prime `p` and every `1 ≤ m < p ^ k`, there exists an
index `j < k` such that `Nat.choose m (p ^ j) % p ≠ 0`. -/
theorem exists_lucas_choose_prime_pow_ne_zero {p : Nat} (hp : Nat.Prime p)
    {k m : Nat} (hm1 : 1 ≤ m) (hmk : m < p ^ k) :
    ∃ j < k, Nat.choose m (p ^ j) % p ≠ 0 := by
  obtain ⟨j, hj, hdig⟩ := exists_nonzero_base_digit hp.two_le k m hm1 hmk
  exact ⟨j, hj, by rwa [lucas_choose_prime_pow hp j m]⟩

/-- Fermat's Little Theorem in pure `ℕ` modular form: for prime `p` and `a % p ≠ 0`,
`a ^ (p - 1) % p = 1`. -/
theorem nat_fermat_mod_prime {p : Nat} (hp : Nat.Prime p) {a : Nat} (ha : a % p ≠ 0) :
    a ^ (p - 1) % p = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have haZ : (a : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    exact ha (Nat.mod_eq_zero_of_dvd h0)
  have hflt : ((a : ZMod p) ^ (p - 1)) = 1 := ZMod.pow_card_sub_one_eq_one haZ
  have hcast : ((a ^ (p - 1) : Nat) : ZMod p) = ((1 : Nat) : ZMod p) := by
    simpa [Nat.cast_pow, Nat.cast_one] using hflt
  rw [ZMod.natCast_eq_natCast_iff] at hcast
  change a ^ (p - 1) % p = 1 % p at hcast
  rwa [Nat.mod_eq_of_lt hp.one_lt] at hcast

/-- Single Cai–Hemachandra indicator factor in `ℕ` (always nonnegative, so directly `#P`-realizable):
`1 + (p - 1) * (Nat.choose m (p ^ j)) ^ (p - 1)`. Congruent to `1 - choose(m, p^j)^{p-1} (mod p)`. -/
def chFactorNat (p j m : Nat) : Nat :=
  1 + (p - 1) * (Nat.choose m (p ^ j)) ^ (p - 1)

/-- Full Cai–Hemachandra binomial indicator in `ℕ` (always nonnegative):
`1 + (p - 1) * ∏ j ∈ Finset.range k, chFactorNat p j m`. -/
def chIndicatorNat (p k m : Nat) : Nat :=
  1 + (p - 1) * ∏ j ∈ Finset.range k, chFactorNat p j m

/-- Cai–Hemachandra binomial indicator directly in `ZMod p`:
`1 - ∏ j ∈ Finset.range k, (1 - (Nat.choose m (p ^ j) : ZMod p) ^ (p - 1))`. -/
def chIndicatorZMod (p k m : Nat) : ZMod p :=
  1 - ∏ j ∈ Finset.range k, (1 - ((Nat.choose m (p ^ j) : ZMod p)) ^ (p - 1))

/-- Helper: in `ZMod p` for `p ≥ 1`, `((p - 1 : Nat) : ZMod p) = -1`. -/
theorem natCast_sub_one_zmod {p : Nat} (hp : 1 ≤ p) : ((p - 1 : Nat) : ZMod p) = -1 := by
  have h : ((p - 1 : Nat) : ZMod p) + 1 = 0 := by
    rw [← Nat.cast_add_one, Nat.sub_add_cancel hp, ZMod.natCast_self]
  exact eq_neg_of_add_eq_zero_left h

/-- The nonnegative `ℕ` indicator `chIndicatorNat` reduces modulo `p` to the exact `ZMod p`
indicator `chIndicatorZMod`. -/
theorem chIndicatorNat_cast_zmod {p : Nat} (hp : 1 ≤ p) (k m : Nat) :
    ((chIndicatorNat p k m : Nat) : ZMod p) = chIndicatorZMod p k m := by
  simp only [chIndicatorNat, chIndicatorZMod, chFactorNat, Nat.cast_add, Nat.cast_one,
    Nat.cast_mul, Nat.cast_prod, Nat.cast_pow, natCast_sub_one_zmod hp]
  rw [sub_eq_add_neg, neg_mul, one_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro j _
  ring

/-- **Cai–Hemachandra Exact Lucas Indicator Theorem (`ch90_lucas_indicator_exact`):**
For every prime `p` and window height `k : ℕ`:
1. `chIndicatorNat p k 0 % p = 0` (and `chIndicatorZMod p k 0 = 0`);
2. For every `1 ≤ m < p ^ k`, `chIndicatorNat p k m % p = 1` (and `chIndicatorZMod p k m = 1`). -/
theorem ch90_lucas_indicator_exact {p : Nat} (hp : Nat.Prime p) (k : Nat) :
    (chIndicatorNat p k 0 % p = 0 ∧ chIndicatorZMod p k 0 = 0) ∧
    (∀ m : Nat, 1 ≤ m → m < p ^ k →
      chIndicatorNat p k m % p = 1 ∧ chIndicatorZMod p k m = 1) := by
  have hp1 : 1 ≤ p := hp.one_le
  have hsub_pos : 0 < p - 1 := by have := hp.two_le; omega
  have hzeroNat : chIndicatorNat p k 0 % p = 0 := by
    have hprod : ∏ j ∈ Finset.range k, chFactorNat p j 0 = 1 := by
      apply Finset.prod_eq_one
      intro j _
      have hpow_pos : 0 < p ^ j := Nat.pow_pos hp.pos
      have hch : Nat.choose 0 (p ^ j) = 0 := Nat.choose_eq_zero_of_lt hpow_pos
      unfold chFactorNat
      rw [hch, Nat.zero_pow hsub_pos, Nat.mul_zero, Nat.add_zero]
    simp only [chIndicatorNat, hprod, Nat.mul_one]
    rw [Nat.add_comm, Nat.sub_add_cancel hp1, Nat.mod_self]
  have hzeroZ : chIndicatorZMod p k 0 = 0 := by
    rw [← chIndicatorNat_cast_zmod hp1, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_of_mod_eq_zero hzeroNat
  refine ⟨⟨hzeroNat, hzeroZ⟩, ?_⟩
  intro m hm1 hmk
  obtain ⟨j₀, hj₀, hne⟩ := exists_lucas_choose_prime_pow_ne_zero hp hm1 hmk
  have hflt : (Nat.choose m (p ^ j₀)) ^ (p - 1) % p = 1 := nat_fermat_mod_prime hp hne
  have hfac0 : p ∣ chFactorNat p j₀ m := by
    rw [Nat.dvd_iff_mod_eq_zero]
    unfold chFactorNat
    rw [Nat.add_mod, Nat.mul_mod, hflt, Nat.mul_one, Nat.mod_mod]
    have hlt1 : 1 < p := hp.one_lt
    have hlt2 : p - 1 < p := by have := hp.two_le; omega
    rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2, Nat.add_comm, Nat.sub_add_cancel hp1,
      Nat.mod_self]
  have hprod0 : p ∣ ∏ j ∈ Finset.range k, chFactorNat p j m :=
    dvd_trans hfac0 (Finset.dvd_prod_of_mem _ (Finset.mem_range.mpr hj₀))
  obtain ⟨q, hq⟩ := hprod0
  have honeNat : chIndicatorNat p k m % p = 1 := by
    unfold chIndicatorNat
    rw [hq]
    have : 1 + (p - 1) * (p * q) = 1 + p * ((p - 1) * q) := by ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hp.one_lt]
  have honeZ : chIndicatorZMod p k m = 1 := by
    rw [← chIndicatorNat_cast_zmod hp1]
    have hmod : chIndicatorNat p k m ≡ 1 [MOD p] := by
      change chIndicatorNat p k m % p = 1 % p
      rw [honeNat, Nat.mod_eq_of_lt hp.one_lt]
    simpa [Nat.cast_one] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  exact ⟨honeNat, honeZ⟩

/-! ## Section 5: Combinatorial `#P` Realization of `Nat.choose (#W) r` -/

/-- Splits a flat-concatenated word `w` into `r` consecutive chunks of length `m`. -/
def splitChunks (m : Nat) : Nat → Word → List Word
  | 0, _ => []
  | r + 1, w => w.take m :: splitChunks m r (w.drop m)

/-- `splitChunks m r w` always returns a list of length `r`. -/
@[simp] theorem splitChunks_length (m r : Nat) (w : Word) :
    (splitChunks m r w).length = r := by
  induction r generalizing w with
  | zero => rfl
  | succ r ih => simp [splitChunks, ih]

/-- When `w.length = r * m`, every chunk returned by `splitChunks m r w` has length `m`. -/
theorem mem_splitChunks_length {m r : Nat} {w : Word} (hw : w.length = r * m) :
    ∀ u ∈ splitChunks m r w, u.length = m := by
  induction r generalizing w with
  | zero => intro u hu; cases hu
  | succ r ih =>
      intro u hu
      simp only [splitChunks, List.mem_cons] at hu
      rcases hu with rfl | hmem
      · rw [List.length_take, hw, Nat.succ_mul]
        omega
      · refine ih (by rw [List.length_drop, hw, Nat.succ_mul]; omega) u hmem

/-- Concatenating `splitChunks m r w` recovers `w` whenever `w.length = r * m`. -/
theorem flatten_splitChunks {m r : Nat} {w : Word} (hw : w.length = r * m) :
    (splitChunks m r w).flatten = w := by
  induction r generalizing w with
  | zero =>
      simp only [Nat.zero_mul] at hw
      cases w with
      | nil => rfl
      | cons _ _ => simp at hw
  | succ r ih =>
      simp only [splitChunks, List.flatten_cons]
      have hdrop : (w.drop m).length = r * m := by
        rw [List.length_drop, hw, Nat.succ_mul]; omega
      rw [ih hdrop, List.take_append_drop]

/-- Splitting the flattening of a list of `r` words of exact length `m` recovers the list. -/
theorem splitChunks_flatten {m : Nat} : ∀ (ws : List Word),
    (∀ u ∈ ws, u.length = m) →
    splitChunks m ws.length ws.flatten = ws
  | [], _ => rfl
  | u :: us, hlen => by
      have hu : u.length = m := hlen u (List.mem_cons_self ..)
      have hus : ∀ v ∈ us, v.length = m := fun v hv => hlen v (List.mem_cons_of_mem u hv)
      simp only [List.length_cons, List.flatten_cons, splitChunks]
      have htake : (u ++ us.flatten).take m = u := by
        rw [← hu, List.take_left]
      have hdrop : (u ++ us.flatten).drop m = us.flatten := by
        rw [← hu, List.drop_left]
      rw [htake, hdrop, splitChunks_flatten us hus]

/-- Length of the flattening of a list of words of uniform length `m`. -/
theorem length_flatten_uniform {m : Nat} : ∀ (ws : List Word),
    (∀ u ∈ ws, u.length = m) → ws.flatten.length = ws.length * m
  | [], _ => by simp
  | u :: us, hlen => by
      have hu : u.length = m := hlen u (List.mem_cons_self ..)
      have hus : ∀ v ∈ us, v.length = m := fun v hv => hlen v (List.mem_cons_of_mem u hv)
      simp only [List.flatten_cons, List.length_append, List.length_cons, hu,
        length_flatten_uniform us hus, Nat.succ_mul]
      omega

/-- Executable check that a list of words is strictly increasing under `wordLt`. -/
def isStrictlyIncreasing : List Word → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => wordLt a b && isStrictlyIncreasing (b :: rest)

/-- `isStrictlyIncreasing ws = true` iff `ws` is `List.Pairwise` under `wordLt`. -/
theorem isStrictlyIncreasing_iff_pairwise : ∀ (ws : List Word),
    isStrictlyIncreasing ws = true ↔ ws.Pairwise (fun a b => wordLt a b = true)
  | [] => by simp [isStrictlyIncreasing]
  | [_] => by simp [isStrictlyIncreasing]
  | a :: b :: rest => by
      simp only [isStrictlyIncreasing, Bool.and_eq_true, List.pairwise_cons,
        isStrictlyIncreasing_iff_pairwise (b :: rest)]
      constructor
      · rintro ⟨hab, hb, hrest⟩
        refine ⟨fun c hc => ?_, hb, hrest⟩
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact hab
        · exact wordLt_trans hab (hb c hmem)
      · rintro ⟨ha, hb, hrest⟩
        exact ⟨ha b (List.mem_cons_self ..), hb, hrest⟩

/-- A strictly increasing list has no duplicate elements. -/
theorem nodup_of_isStrictlyIncreasing {ws : List Word}
    (h : isStrictlyIncreasing ws = true) : ws.Nodup := by
  have hp := (isStrictlyIncreasing_iff_pairwise ws).mp h
  exact hp.imp fun hab heq => by
    subst heq; rw [wordLt_irrefl] at hab; exact Bool.noConfusion hab

/-- Two strictly increasing lists with the same element set are equal. -/
theorem eq_of_isStrictlyIncreasing_of_toFinset_eq : ∀ {l₁ l₂ : List Word},
    isStrictlyIncreasing l₁ = true →
    isStrictlyIncreasing l₂ = true →
    l₁.toFinset = l₂.toFinset →
    l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], b :: bs, _, _, heq => by
      have hb : b ∈ ([] : List Word).toFinset := by rw [heq]; simp
      simp at hb
  | a :: as, [], _, _, heq => by
      have ha : a ∈ ([] : List Word).toFinset := by rw [← heq]; simp
      simp at ha
  | a :: as, b :: bs, h1, h2, heq => by
      have hp1 := List.pairwise_cons.mp ((isStrictlyIncreasing_iff_pairwise _).mp h1)
      have hp2 := List.pairwise_cons.mp ((isStrictlyIncreasing_iff_pairwise _).mp h2)
      have ha_mem : a ∈ b :: bs := by
        have : a ∈ (b :: bs).toFinset := by rw [← heq]; simp
        exact List.mem_toFinset.mp this
      have hb_mem : b ∈ a :: as := by
        have : b ∈ (a :: as).toFinset := by rw [heq]; simp
        exact List.mem_toFinset.mp this
      have hab : a = b := by
        rcases List.mem_cons.mp ha_mem with rfl | h_in_bs
        · rfl
        · rcases List.mem_cons.mp hb_mem with rfl | h_in_as
          · rfl
          · have hlt1 : wordLt a b = true := hp1.1 b h_in_as
            have hlt2 : wordLt b a = true := hp2.1 a h_in_bs
            have hasym := wordLt_asymm hlt1
            rw [hasym] at hlt2
            exact Bool.noConfusion hlt2
      subst hab
      congr 1
      have h1' : isStrictlyIncreasing as = true :=
        (isStrictlyIncreasing_iff_pairwise as).mpr hp1.2
      have h2' : isStrictlyIncreasing bs = true :=
        (isStrictlyIncreasing_iff_pairwise bs).mpr hp2.2
      have hnd1 := nodup_of_isStrictlyIncreasing h1
      have hnd2 := nodup_of_isStrictlyIncreasing h2
      have ha_not_as : a ∉ as := (List.nodup_cons.mp hnd1).1
      have ha_not_bs : a ∉ bs := (List.nodup_cons.mp hnd2).1
      refine eq_of_isStrictlyIncreasing_of_toFinset_eq h1' h2' ?_
      ext u
      simp only [List.mem_toFinset]
      constructor
      · intro hu
        have hne : u ≠ a := fun h => ha_not_as (h ▸ hu)
        have : u ∈ (a :: bs).toFinset := by rw [← heq]; simp [hu]
        exact (List.mem_cons.mp (List.mem_toFinset.mp this)).resolve_left hne
      · intro hu
        have hne : u ≠ a := fun h => ha_not_bs (h ▸ hu)
        have : u ∈ (a :: as).toFinset := by rw [heq]; simp [hu]
        exact (List.mem_cons.mp (List.mem_toFinset.mp this)).resolve_left hne

private local instance wordLe_isTrans : IsTrans Word (fun u v => wordLe u v = true) :=
  ⟨fun _ _ _ h1 h2 => wordLe_trans h1 h2⟩

private local instance wordLe_isAntisymm : Std.Antisymm (fun u v => wordLe u v = true) :=
  ⟨fun _ _ h1 h2 => wordLe_antisymm h1 h2⟩

private local instance wordLe_isTotal : Std.Total (fun u v => wordLe u v = true) :=
  ⟨fun u v => wordLe_total u v⟩

/-- Sorts any finite set of binary words into a strictly increasing list under `wordLt`. -/
def sortWords (T : Finset Word) : List Word :=
  T.sort (fun u v => wordLe u v = true)

/-- `sortWords T` is strictly increasing under `wordLt`. -/
theorem sortWords_isStrictlyIncreasing (T : Finset Word) :
    isStrictlyIncreasing (sortWords T) = true := by
  rw [isStrictlyIncreasing_iff_pairwise]
  have hle : (sortWords T).Pairwise (fun u v => wordLe u v = true) :=
    Finset.pairwise_sort T (fun u v => wordLe u v = true)
  have hnd : (sortWords T).Nodup := Finset.sort_nodup T (fun u v => wordLe u v = true)
  exact (hle.and hnd).imp fun ⟨hle', hne'⟩ => (wordLt_iff_wordLe_and_ne _ _).mpr ⟨hle', hne'⟩

/-- `sortWords T` has exact length `T.card`. -/
theorem sortWords_length (T : Finset Word) : (sortWords T).length = T.card := by
  exact Finset.length_sort (fun u v => wordLe u v = true)

/-- Elements of `sortWords T` are precisely the elements of `T`. -/
theorem mem_sortWords (T : Finset Word) (w : Word) : w ∈ sortWords T ↔ w ∈ T := by
  exact Finset.mem_sort (fun u v => wordLe u v = true)

/-- **Combinatorial Binomial Realization (`choose_sharpP_is_strictly_sorted_tuples`):**
For any finite set `S` of `m`-bit words and any `r : ℕ`, `Nat.choose S.card r` equals the exact
number of flat-concatenated `(r * m)`-bit strings whose `r` chunks of length `m` form a strictly
increasing tuple of elements of `S`. -/
theorem choose_sharpP_is_strictly_sorted_tuples (S : Finset Word) (m r : Nat)
    (hS : ∀ w ∈ S, w.length = m) :
    ((fixedLenWords (r * m)).filter (fun w =>
      let ws := splitChunks m r w
      isStrictlyIncreasing ws && ws.all (fun u => decide (u ∈ S)))).card =
    Nat.choose S.card r := by
  rw [← Finset.card_powersetCard r S]
  refine Finset.card_bij
    (fun w _ => (splitChunks m r w).toFinset)
    (fun w hw => ?_)
    (fun w₁ hw₁ w₂ hw₂ heq => ?_)
    (fun T hT => ?_)
  · simp only [Finset.mem_filter, mem_fixedLenWords, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hw
    rcases hw with ⟨hwlen, hinc, hall⟩
    rw [Finset.mem_powersetCard]
    refine ⟨?_, ?_⟩
    · intro u hu
      exact hall u (List.mem_toFinset.mp hu)
    · rw [List.toFinset_card_of_nodup (nodup_of_isStrictlyIncreasing hinc), splitChunks_length]
  · simp only [Finset.mem_filter, mem_fixedLenWords, Bool.and_eq_true] at hw₁ hw₂
    have hl : splitChunks m r w₁ = splitChunks m r w₂ :=
      eq_of_isStrictlyIncreasing_of_toFinset_eq hw₁.2.1 hw₂.2.1 heq
    rw [← flatten_splitChunks hw₁.1, ← flatten_splitChunks hw₂.1, hl]
  · rw [Finset.mem_powersetCard] at hT
    rcases hT with ⟨hTsub, hTcard⟩
    let ws := sortWords T
    have hwsLen : ws.length = r := by rw [sortWords_length, hTcard]
    have hwsMem : ∀ u ∈ ws, u.length = m := fun u hu =>
      hS u (hTsub ((mem_sortWords T u).mp hu))
    refine ⟨ws.flatten, ?_, ?_⟩
    · simp only [Finset.mem_filter, mem_fixedLenWords, Bool.and_eq_true, List.all_eq_true,
        decide_eq_true_eq]
      have hflatLen : ws.flatten.length = r * m := by
        rw [length_flatten_uniform ws hwsMem, hwsLen]
      have hsplit : splitChunks m r ws.flatten = ws := by
        rw [← hwsLen]
        exact splitChunks_flatten ws hwsMem
      refine ⟨hflatLen, ?_, ?_⟩
      · rw [hsplit]; exact sortWords_isStrictlyIncreasing T
      · rw [hsplit]; intro u hu; exact hTsub ((mem_sortWords T u).mp hu)
    · have hsplit : splitChunks m r ws.flatten = ws := by
        rw [← hwsLen]
        exact splitChunks_flatten ws hwsMem
      rw [hsplit]
      ext u
      simp [ws, mem_sortWords]

/-! ### Concrete `OracleProg` Verifier for Strictly Increasing Witness Tuples -/

/-- Step body of `checkSortedChunksProg V`.
Outer input is `env = pairWord x (pairWord uQ (pairWord uR w))`.
Accumulator is `acc = pairWord ok (pairWord hasPrev (pairWord prev rem))`. -/
def sortedChunksStep (V : OracleProg) : OracleProg :=
  let env := OracleProg.fst .id
  let acc := OracleProg.snd .id
  let x := OracleProg.fst env
  let uQ := OracleProg.fst (.snd env)
  let ok := OracleProg.fst acc
  let hasPrev := OracleProg.fst (.snd acc)
  let prev := OracleProg.fst (.snd (.snd acc))
  let rem := OracleProg.snd (.snd (.snd acc))
  let chunk := OracleProg.take uQ rem
  let rem' := OracleProg.drop uQ rem
  let vOk := OracleProg.comp V (.pair x chunk)
  let ordOk := OracleProg.ite hasPrev (.ltWord prev chunk) (.const [true])
  .ite ok
    (.pair (.andB vOk ordOk) (.pair (.const [true]) (.pair chunk rem')))
    acc

/-- Reusable oracle-free `OracleProg` taking `pairWord x (pairWord uQ (pairWord uR w))` and
returning `[true]` iff `w.length = uR.length * uQ.length` and the `uR.length` chunks of length
`uQ.length` in `w` form a strictly increasing list of witnesses accepted by `V(x, ·)`. -/
def checkSortedChunksProg (V : OracleProg) : OracleProg :=
  let uQ := OracleProg.fst (.snd .id)
  let uR := OracleProg.fst (.snd (.snd .id))
  let w := OracleProg.snd (.snd (.snd .id))
  let targetLen := OracleProg.comp unaryMulProg (.pair uR uQ)
  let lenOk := OracleProg.eqWord (.lenUnary w) targetLen
  let initAcc := OracleProg.pair (.const [true])
    (.pair (.const [false]) (.pair (.const []) w))
  let loopRes := OracleProg.iter uR initAcc (sortedChunksStep V)
  .ite lenOk (.fst loopRes) (.const [false])

/-- `sortedChunksStep V` is oracle-free whenever `V` is oracle-free. -/
theorem sortedChunksStep_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) :
    (sortedChunksStep V).isOracleFree = true := by
  simp [sortedChunksStep, OracleProg.isOracleFree, hV]

/-- `checkSortedChunksProg V` is oracle-free whenever `V` is oracle-free. -/
theorem checkSortedChunksProg_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true) :
    (checkSortedChunksProg V).isOracleFree = true := by
  simp [checkSortedChunksProg, OracleProg.isOracleFree, sortedChunksStep_isOracleFree hV]

/-- Helper loop invariant for `checkSortedChunksProg V` verifying both output semantics and
accumulator size. -/
private theorem runIter_sortedChunks (V : OracleProg) (x uQ uR w : Word) :
    ∀ (k : Nat) (ok : Bool) (hasPrev : Bool) (prev rem : Word),
      let env := pairWord x (pairWord uQ (pairWord uR w))
      let acc : ProgResult :=
        ⟨pairWord [ok] (pairWord [hasPrev] (pairWord prev rem)), 1, []⟩
      let res := runIter (runProg (sortedChunksStep V) emptyOracle) env k acc
      wordToBool (fstWord res.val) =
        (ok &&
          (match splitChunks uQ.length k rem with
           | [] => true
           | c :: cs =>
               (!hasPrev || wordLt prev c) &&
               isStrictlyIncreasing (c :: cs) &&
               (c :: cs).all (fun u => accepts V x u))) := by
  intro k
  induction k with
  | zero =>
      intro ok hasPrev prev rem
      simp [runIter, splitChunks, fstWord_pairWord]
  | succ k ih =>
      intro ok hasPrev prev rem
      dsimp only [runIter]
      have hstepVal :
          (runProg (sortedChunksStep V) emptyOracle
            (pairWord (pairWord x (pairWord uQ (pairWord uR w)))
              (pairWord [ok] (pairWord [hasPrev] (pairWord prev rem))))).val =
          if ok then
            let chunk := rem.take uQ.length
            let rem' := rem.drop uQ.length
            let vOk := accepts V x chunk
            let ordOk := if hasPrev then wordLt prev chunk else true
            pairWord [vOk && ordOk] (pairWord [true] (pairWord chunk rem'))
          else
            pairWord [false] (pairWord [hasPrev] (pairWord prev rem)) := by
        cases ok
        · simp [sortedChunksStep, runProg, fstWord_pairWord, sndWord_pairWord]
        · cases hasPrev <;>
            simp [sortedChunksStep, runProg, fstWord_pairWord, sndWord_pairWord,
              accepts, acceptsRel]
      have hignoreSteps : ∀ (s1 s2 : Nat) (q1 q2 : List Word) (v : Word),
          (runIter (runProg (sortedChunksStep V) emptyOracle)
            (pairWord x (pairWord uQ (pairWord uR w))) k ⟨v, s1, q1⟩).val =
          (runIter (runProg (sortedChunksStep V) emptyOracle)
            (pairWord x (pairWord uQ (pairWord uR w))) k ⟨v, s2, q2⟩).val := by
        clear ih
        intro s1 s2 q1 q2 v
        induction k generalizing v s1 s2 q1 q2 with
        | zero => rfl
        | succ k' ihk' =>
            simp only [runIter]
            exact ihk' _ _ _ _ _
      rw [hignoreSteps _ 1 _ []]
      rw [hstepVal]
      cases ok
      · simp only [Bool.false_and]
        have hfalse := ih false hasPrev prev rem
        simpa using hfalse
      · simp only [↓reduceIte, Bool.true_and]
        have hrec := ih (accepts V x (rem.take uQ.length) &&
          (if hasPrev then wordLt prev (rem.take uQ.length) else true))
          true (rem.take uQ.length) (rem.drop uQ.length)
        rw [hrec]
        cases hsp : splitChunks uQ.length k (rem.drop uQ.length) with
        | nil =>
            simp only [splitChunks, hsp, isStrictlyIncreasing, List.all_cons, List.all_nil]
            cases hasPrev <;> cases accepts V x (rem.take uQ.length) <;>
              cases wordLt prev (rem.take uQ.length) <;>
              simp
        | cons c₂ cs =>
            simp only [splitChunks, hsp, isStrictlyIncreasing, List.all_cons]
            cases hasPrev <;>
              cases accepts V x (rem.take uQ.length) <;>
              cases wordLt prev (rem.take uQ.length) <;>
              cases wordLt (rem.take uQ.length) c₂ <;>
              simp

/-- Exact functional specification of `checkSortedChunksProg V`. -/
theorem runProg_checkSortedChunksProg_val (V : OracleProg) (x uQ uR w : Word) :
    wordToBool (runProg (checkSortedChunksProg V) emptyOracle
      (pairWord x (pairWord uQ (pairWord uR w)))).val =
    (decide (w.length = uR.length * uQ.length) &&
      isStrictlyIncreasing (splitChunks uQ.length uR.length w) &&
      (splitChunks uQ.length uR.length w).all (fun u => accepts V x u)) := by
  simp only [checkSortedChunksProg, runProg, fstWord_pairWord, sndWord_pairWord]
  rw [runProg_unaryMulProg_val]
  have heq : (List.replicate w.length true == List.replicate (uR.length * uQ.length) true) =
      decide (w.length = uR.length * uQ.length) := by
    by_cases h : w.length = uR.length * uQ.length
    · simp [h]
    · simp only [h, decide_false, beq_eq_false_iff_ne, ne_eq]
      intro heq'
      have := congrArg List.length heq'
      simp at this
      exact h this
  rw [heq]
  by_cases hlen : w.length = uR.length * uQ.length
  · simp only [hlen, decide_true, wordToBool_singleton, ↓reduceIte, Bool.true_and]
    have hignore : ∀ (s1 s2 : Nat) (q1 q2 : List Word) (v : Word),
        (runIter (runProg (sortedChunksStep V) emptyOracle)
          (pairWord x (pairWord uQ (pairWord uR w))) uR.length ⟨v, s1, q1⟩).val =
        (runIter (runProg (sortedChunksStep V) emptyOracle)
          (pairWord x (pairWord uQ (pairWord uR w))) uR.length ⟨v, s2, q2⟩).val := by
      intro s1 s2 q1 q2 v
      generalize uR.length = k
      induction k generalizing v s1 s2 q1 q2 with
      | zero => rfl
      | succ k ihk => simp only [runIter]; exact ihk _ _ _ _ _
    rw [hignore _ 1 _ []]
    have hres := runIter_sortedChunks V x uQ uR w uR.length true false [] w
    rw [hres]
    cases splitChunks uQ.length uR.length w <;> simp [isStrictlyIncreasing]
  · simp [hlen]

/-- `checkSortedChunksProg V` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_checkSortedChunksProg {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) :
    ∃ T, PolyTimeProg (checkSortedChunksProg V) T := by
  obtain ⟨Tm, hm⟩ := polyTimeProg_unaryMulProg
  obtain ⟨Tstep, hstep⟩ : ∃ Ts, PolyTimeProg (sortedChunksStep V) Ts := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Tenv, henv⟩ := polyTimeProg_fst hid
    obtain ⟨Tacc, hacc⟩ := polyTimeProg_snd hid
    obtain ⟨Tx, hx⟩ := polyTimeProg_fst henv
    obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd henv
    obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
    obtain ⟨Tok, hok⟩ := polyTimeProg_fst hacc
    obtain ⟨Ta1, ha1⟩ := polyTimeProg_snd hacc
    obtain ⟨Thp, hhp⟩ := polyTimeProg_fst ha1
    obtain ⟨Ta2, ha2⟩ := polyTimeProg_snd ha1
    obtain ⟨Tprev, hprev⟩ := polyTimeProg_fst ha2
    obtain ⟨Trem, hrem⟩ := polyTimeProg_snd ha2
    obtain ⟨Tch, hch⟩ := polyTimeProg_take huQ hrem
    obtain ⟨Trm', hrm'⟩ := polyTimeProg_drop huQ hrem
    obtain ⟨Tpx, hpx⟩ := polyTimeProg_pair hx hch
    obtain ⟨Tv, hv⟩ := polyTimeProg_comp hV hpx
    obtain ⟨Tlt, hlt⟩ := polyTimeProg_ltWord hprev hch
    obtain ⟨Tct, hct⟩ := polyTimeProg_const [true]
    obtain ⟨Tord, hord⟩ := polyTimeProg_ite hhp hlt hct
    obtain ⟨Tand, hand⟩ := polyTimeProg_andB hv hord
    obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hch hrm'
    obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hct hp1
    obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair hand hp2
    exact polyTimeProg_ite hok hp3 hacc
  obtain ⟨Tcond, hcond⟩ : ∃ Tc, PolyTimeProg
      (.eqWord (.lenUnary (.snd (.snd (.snd .id))))
        (.comp unaryMulProg (.pair (.fst (.snd (.snd .id))) (.fst (.snd .id))))) Tc := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
    obtain ⟨TuQ, huQ⟩ := polyTimeProg_fst hs1
    obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
    obtain ⟨TuR, huR⟩ := polyTimeProg_fst hs2
    obtain ⟨Tw, hw⟩ := polyTimeProg_snd hs2
    obtain ⟨Tlu, hlu⟩ := polyTimeProg_lenUnary hw
    obtain ⟨Tpr, hpr⟩ := polyTimeProg_pair huR huQ
    obtain ⟨Ttl, htl⟩ := polyTimeProg_comp hm hpr
    exact polyTimeProg_eqWord hlu htl
  obtain ⟨Tbnd, hbnd⟩ : ∃ Tb, PolyTimeProg (.fst (.snd (.snd .id))) Tb := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
    obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
    exact polyTimeProg_fst hs2
  obtain ⟨Tini, hini⟩ : ∃ Ti, PolyTimeProg
      (.pair (.const [true])
        (.pair (.const [false]) (.pair (.const []) (.snd (.snd (.snd .id)))))) Ti := by
    obtain ⟨Tid, hid⟩ := polyTimeProg_id
    obtain ⟨Ts1, hs1⟩ := polyTimeProg_snd hid
    obtain ⟨Ts2, hs2⟩ := polyTimeProg_snd hs1
    obtain ⟨Tw, hw⟩ := polyTimeProg_snd hs2
    obtain ⟨Tc1, hc1⟩ := polyTimeProg_const [true]
    obtain ⟨Tc2, hc2⟩ := polyTimeProg_const [false]
    obtain ⟨Tc3, hc3⟩ := polyTimeProg_const []
    obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair hc3 hw
    obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair hc2 hp1
    exact polyTimeProg_pair hc1 hp2
  let Vbound : PolyBound := (PolyBound.linear.scale 3).add (PolyBound.const 14)
  let inBound : PolyBound := (PolyBound.linear.scale 5).add (PolyBound.const 16)
  let Sbound : PolyBound := Tstep.comp inBound
  let perIter : PolyBound := Sbound.add ((PolyBound.linear.scale 5).add (PolyBound.const 20))
  let loopTotal : PolyBound := PolyBound.linear.mul perIter
  let totalB : PolyBound :=
    ((Tcond.add (Tbnd.add Tini)).add (loopTotal.scale 2)).add
      ((PolyBound.linear.scale 6).add (PolyBound.const 60))
  refine ⟨totalB, checkSortedChunksProg_isOracleFree hV.1, fun z => ?_⟩
  have hsnd_le : (sndWord z).length ≤ z.length := sndWord_length_le z
  have hs2_le : (sndWord (sndWord z)).length ≤ z.length :=
    Nat.le_trans (sndWord_length_le _) hsnd_le
  have huR_le : (fstWord (sndWord (sndWord z))).length ≤ z.length :=
    Nat.le_trans (fstWord_length_le _) hs2_le
  have hw_le : (sndWord (sndWord (sndWord z))).length ≤ z.length :=
    Nat.le_trans (sndWord_length_le _) hs2_le
  have hstepInv : ∀ (acc : Word),
      acc.length ≤ 3 * z.length + 14 →
      (sndWord (sndWord (sndWord acc))).length ≤ z.length →
      (runProg (sortedChunksStep V) emptyOracle (pairWord z acc)).steps ≤
        Sbound.eval z.length ∧
      (runProg (sortedChunksStep V) emptyOracle (pairWord z acc)).val.length ≤
        3 * z.length + 14 ∧
      (sndWord (sndWord (sndWord
        (runProg (sortedChunksStep V) emptyOracle (pairWord z acc)).val))).length ≤
        z.length := by
    intro acc hacc hrem
    have hpairLen : (pairWord z acc).length ≤ inBound.eval z.length := by
      rw [pairWord_length]
      have h1 := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 16) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at h1
      dsimp only [inBound]
      omega
    have hS : (runProg (sortedChunksStep V) emptyOracle (pairWord z acc)).steps ≤
        Sbound.eval z.length :=
      Nat.le_trans (hstep.2 _)
        (Nat.le_trans (Tstep.eval_mono hpairLen) (PolyBound.le_eval_comp Tstep inBound z.length))
    refine ⟨hS, ?_⟩
    simp only [sortedChunksStep, runProg, fstWord_pairWord, sndWord_pairWord]
    by_cases hok' : wordToBool (fstWord acc) = true
    · simp only [hok', ↓reduceIte]
      refine ⟨?_, ?_⟩
      · simp only [pairWord_length, List.length_singleton, List.length_take, List.length_drop]
        omega
      · simp only [sndWord_pairWord, List.length_drop]
        omega
    · simp only [hok']
      exact ⟨hacc, hrem⟩
  have hiterBound : ∀ (k : Nat) (acc : ProgResult),
      acc.val.length ≤ 3 * z.length + 14 →
      (sndWord (sndWord (sndWord acc.val))).length ≤ z.length →
      (runIter (runProg (sortedChunksStep V) emptyOracle) z k acc).steps ≤
        acc.steps + k * (Sbound.eval z.length + 5 * z.length + 17) ∧
      (runIter (runProg (sortedChunksStep V) emptyOracle) z k acc).val.length ≤
        3 * z.length + 14 := by
    intro k
    induction k with
    | zero => intro acc ha _; exact ⟨by simp [runIter], ha⟩
    | succ k ihk =>
        intro acc ha hr
        obtain ⟨hS, hV', hR'⟩ := hstepInv acc.val ha hr
        let nextAcc : ProgResult :=
          ⟨(runProg (sortedChunksStep V) emptyOracle (pairWord z acc.val)).val,
            acc.steps + (runProg (sortedChunksStep V) emptyOracle (pairWord z acc.val)).steps +
              2 * z.length + acc.val.length + 3,
            acc.queries ++ (runProg (sortedChunksStep V) emptyOracle (pairWord z acc.val)).queries⟩
        obtain ⟨hrec, hrecV⟩ := ihk nextAcc hV' hR'
        refine ⟨?_, hrecV⟩
        change (runIter (runProg (sortedChunksStep V) emptyOracle) z k nextAcc).steps ≤ _
        calc (runIter (runProg (sortedChunksStep V) emptyOracle) z k nextAcc).steps
            ≤ nextAcc.steps +
                k * (Sbound.eval z.length + 5 * z.length + 17) := hrec
          _ ≤ acc.steps + (k + 1) * (Sbound.eval z.length + 5 * z.length + 17) := by
              dsimp only [nextAcc]
              have hmul : (k + 1) * (Sbound.eval z.length + 5 * z.length + 17) =
                  k * (Sbound.eval z.length + 5 * z.length + 17) +
                  (Sbound.eval z.length + 5 * z.length + 17) := by
                rw [Nat.add_mul, Nat.one_mul]
              rw [hmul]
              omega
  let condP : OracleProg :=
    .eqWord (.lenUnary (.snd (.snd (.snd .id))))
      (.comp unaryMulProg (.pair (.fst (.snd (.snd .id))) (.fst (.snd .id))))
  let bProg : OracleProg := .fst (.snd (.snd .id))
  let iProg : OracleProg :=
    .pair (.const [true]) (.pair (.const [false]) (.pair (.const []) (.snd (.snd (.snd .id)))))
  let loopP : OracleProg := .iter bProg iProg (sortedChunksStep V)
  have hcondS : (runProg condP emptyOracle z).steps ≤ Tcond.eval z.length := hcond.2 z
  have hbndS : (runProg bProg emptyOracle z).steps ≤ Tbnd.eval z.length := hbnd.2 z
  have hiniS : (runProg iProg emptyOracle z).steps ≤ Tini.eval z.length := hini.2 z
  have hadd1 := PolyBound.le_eval_add Tcond (Tbnd.add Tini) z.length
  have hadd2 := PolyBound.le_eval_add Tbnd Tini z.length
  have hadd3 := PolyBound.le_eval_add (Tcond.add (Tbnd.add Tini)) (loopTotal.scale 2) z.length
  have hadd4 := PolyBound.le_eval_add ((Tcond.add (Tbnd.add Tini)).add (loopTotal.scale 2))
    ((PolyBound.linear.scale 6).add (PolyBound.const 60)) z.length
  have hadd5 := PolyBound.le_eval_add (PolyBound.linear.scale 6) (PolyBound.const 60) z.length
  simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hadd3 hadd4 hadd5
  change (runProg (.ite condP (.fst loopP) (.const [false])) emptyOracle z).steps ≤
    totalB.eval z.length
  by_cases hc : wordToBool (runProg condP emptyOracle z).val = true
  · have hite : (runProg (.ite condP (.fst loopP) (.const [false])) emptyOracle z).steps =
        (runProg condP emptyOracle z).steps +
        ((runProg loopP emptyOracle z).steps + (runProg loopP emptyOracle z).val.length + 1) + 1 := by
      simp [runProg, hc]
    rw [hite]
    let initAcc : ProgResult :=
      ⟨(runProg iProg emptyOracle z).val,
        (runProg bProg emptyOracle z).steps + (runProg iProg emptyOracle z).steps + 1,
        (runProg bProg emptyOracle z).queries ++ (runProg iProg emptyOracle z).queries⟩
    have hiniVal : initAcc.val =
        pairWord [true] (pairWord [false] (pairWord [] (sndWord (sndWord (sndWord z))))) := by
      simp [initAcc, iProg, runProg]
    have hiniLen : initAcc.val.length ≤ 3 * z.length + 14 := by
      rw [hiniVal]
      simp only [pairWord_length, List.length_singleton, List.length_nil]
      omega
    have hiniRem : (sndWord (sndWord (sndWord initAcc.val))).length ≤ z.length := by
      rw [hiniVal]
      simp only [sndWord_pairWord]; exact hw_le
    obtain ⟨hlS, hlV⟩ := hiterBound (runProg bProg emptyOracle z).val.length initAcc hiniLen hiniRem
    have hloopEq : runProg loopP emptyOracle z =
        runIter (runProg (sortedChunksStep V) emptyOracle) z
          (runProg bProg emptyOracle z).val.length initAcc := rfl
    rw [hloopEq]
    have hbLen : (runProg bProg emptyOracle z).val.length =
        (fstWord (sndWord (sndWord z))).length := by
      simp [bProg, runProg]
    have hper : Sbound.eval z.length + 5 * z.length + 17 ≤ perIter.eval z.length := by
      have hp1 := PolyBound.le_eval_add Sbound
        ((PolyBound.linear.scale 5).add (PolyBound.const 20)) z.length
      have hp2 := PolyBound.le_eval_add (PolyBound.linear.scale 5) (PolyBound.const 20) z.length
      simp only [PolyBound.eval_scale, PolyBound.eval_linear, PolyBound.eval_const] at hp1 hp2
      dsimp only [perIter]
      omega
    have hloop : (runProg bProg emptyOracle z).val.length *
        (Sbound.eval z.length + 5 * z.length + 17) ≤ loopTotal.eval z.length := by
      rw [hbLen]
      simp only [loopTotal, PolyBound.eval_mul, PolyBound.eval_linear]
      exact Nat.mul_le_mul (by omega) hper
    have hinitSteps : initAcc.steps =
        (runProg bProg emptyOracle z).steps + (runProg iProg emptyOracle z).steps + 1 := rfl
    rw [hinitSteps] at hlS
    dsimp only [totalB]
    omega
  · have hite : (runProg (.ite condP (.fst loopP) (.const [false])) emptyOracle z).steps =
        (runProg condP emptyOracle z).steps + 2 + 1 := by
      simp [runProg, hc]
    rw [hite]
    dsimp only [totalB]
    omega

/-- Verifier for `Nat.choose (witnessCount V q x) (r.eval x.length)`: accepts `pairWord x w` iff
`w` encodes a strictly increasing `r.eval |x|`-tuple of `q.eval |x|`-bit `V`-witnesses. -/
def chooseTupleVerifier (V : OracleProg) (q r : PolyBound) : OracleProg :=
  let x := OracleProg.fst .id
  let w := OracleProg.snd .id
  let uQ := OracleProg.comp (polyUnaryProg q) x
  let uR := OracleProg.comp (polyUnaryProg r) x
  .ite (.isPair .id)
    (.comp (checkSortedChunksProg V) (.pair x (.pair uQ (.pair uR w))))
    (.const [false])

/-- `chooseTupleVerifier V q r` is oracle-free whenever `V` is oracle-free. -/
theorem chooseTupleVerifier_isOracleFree {V : OracleProg} (hV : V.isOracleFree = true)
    (q r : PolyBound) : (chooseTupleVerifier V q r).isOracleFree = true := by
  simp [chooseTupleVerifier, OracleProg.isOracleFree, polyUnaryProg_isOracleFree,
    checkSortedChunksProg_isOracleFree hV]

/-- `chooseTupleVerifier V q r` runs in polynomial time whenever `V` does. -/
theorem polyTimeProg_chooseTupleVerifier {V : OracleProg} {TV : PolyBound}
    (hV : PolyTimeProg V TV) (q r : PolyBound) :
    ∃ T, PolyTimeProg (chooseTupleVerifier V q r) T := by
  obtain ⟨Tid, hid⟩ := polyTimeProg_id
  obtain ⟨Tip, hip⟩ := polyTimeProg_isPair hid
  obtain ⟨Tx, hx⟩ := polyTimeProg_fst hid
  obtain ⟨Tw, hw⟩ := polyTimeProg_snd hid
  obtain ⟨Tq, hq⟩ := polyTimeProg_polyUnaryProg q
  obtain ⟨Tr, hr⟩ := polyTimeProg_polyUnaryProg r
  obtain ⟨TuQ, huQ⟩ := polyTimeProg_comp hq hx
  obtain ⟨TuR, huR⟩ := polyTimeProg_comp hr hx
  obtain ⟨Tp1, hp1⟩ := polyTimeProg_pair huR hw
  obtain ⟨Tp2, hp2⟩ := polyTimeProg_pair huQ hp1
  obtain ⟨Tp3, hp3⟩ := polyTimeProg_pair hx hp2
  obtain ⟨Tchk, hchk⟩ := polyTimeProg_checkSortedChunksProg hV
  obtain ⟨Tbody, hbody⟩ := polyTimeProg_comp hchk hp3
  obtain ⟨Tcf, hcf⟩ := polyTimeProg_const [false]
  exact polyTimeProg_ite hip hbody hcf

/-- Exact witness count of `chooseTupleVerifier V q r` equals
`Nat.choose (witnessCount V q x) (r.eval x.length)`. -/
theorem witnessCount_chooseTupleVerifier (V : OracleProg) (q r : PolyBound) (x : Word) :
    witnessCount (chooseTupleVerifier V q r) (r.mul q) x =
    Nat.choose (witnessCount V q x) (r.eval x.length) := by
  let S : Finset Word := (fixedLenWords (q.eval x.length)).filter (fun u => accepts V x u)
  have hS : ∀ u ∈ S, u.length = q.eval x.length := fun u hu =>
    mem_fixedLenWords.mp (Finset.mem_filter.mp hu).1
  have hcardS : S.card = witnessCount V q x := rfl
  rw [← hcardS, ← choose_sharpP_is_strictly_sorted_tuples S (q.eval x.length) (r.eval x.length) hS]
  simp only [witnessCount, witnessCountRel, PolyBound.eval_mul]
  congr 1
  ext w
  simp only [Finset.mem_filter, mem_fixedLenWords, acceptsRel, chooseTupleVerifier, runProg,
    isPairWord_pairWord, wordToBool_singleton, ↓reduceIte, fstWord_pairWord, sndWord_pairWord,
    runProg_polyUnaryProg_val]
  rw [runProg_checkSortedChunksProg_val]
  simp only [List.length_replicate, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  constructor
  · rintro ⟨hwlen, ⟨_, hinc⟩, hall⟩
    refine ⟨hwlen, hinc, fun u hu => ?_⟩
    have huLen : u.length = q.eval x.length := mem_splitChunks_length hwlen u hu
    exact Finset.mem_filter.mpr ⟨mem_fixedLenWords.mpr huLen, hall u hu⟩
  · rintro ⟨hwlen, hinc, hall⟩
    refine ⟨hwlen, ⟨hwlen, hinc⟩, fun u hu => ?_⟩
    exact (Finset.mem_filter.mp (hall u hu)).2

/-- **Binomial `#P` Closure (`choose_witnessCount_inSharpP`):**
If `f ∈ #P` and `r : PolyBound` is any polynomial degree bound, then
`fun x => Nat.choose (f x) (r.eval x.length)` is in `#P`. -/
theorem choose_witnessCount_inSharpP {f : Word → Nat} (hf : InSharpP f) (r : PolyBound) :
    InSharpP (fun x => Nat.choose (f x) (r.eval x.length)) := by
  obtain ⟨V, T, q, hV, hfeq⟩ := hf
  obtain ⟨T', hV'⟩ := polyTimeProg_chooseTupleVerifier hV q r
  refine ⟨chooseTupleVerifier V q r, T', r.mul q, hV', fun x => ?_⟩
  dsimp only
  rw [hfeq x]
  exact (witnessCount_chooseTupleVerifier V q r x).symm

end PNP.CH90LucasBinomialAndModPCore
