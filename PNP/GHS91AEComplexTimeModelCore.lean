/-
Copyright (c) 2026 Josh Liebow-Feeser.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Josh Liebow-Feeser
-/

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Size
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Clocked Deterministic Word-Program Model and Almost-Everywhere Time Complexity Core

This module establishes the concrete clocked deterministic word-program model (`DTMProg`) and
almost-everywhere time-complexity foundations for the formalization of John G. Geske, Dung T.
Huynh, and Joel I. Seiferas (1991), *"A note on almost-everywhere-complex sets and separating
deterministic-time-complexity classes"*, *Information and Computation* **92**(1):97–104
(`doi:10.1016/0890-5401(91)90022-t`).

## Architecture

1. **Binary Words, Bijective Length-Lex Indexing, and Growth Bounds:**
   - Binary words `Word := List Bool`, decision languages `Lang := Word → Bool`, complementation
     `complLang`, symmetric difference `symmDiffLang`, and finiteness/infiniteness predicates
     `IsFiniteLang`, `IsInfiniteLang`.
   - Bijective length-monotone indexing `wordOfIdx : Nat → Word` and `idxOfWord : Word → Nat`
     mapping `{0, 1}^m` onto `[2^m - 1, 2^(m+1) - 2]` with exact round-trip and monotonicity laws.
   - Tight simulation-gap predicate `TimeHierarchyGap t T` (`t(n) · log(t(n) + 2) = o(T(n))`),
     instantiated for all polynomial step gaps `(n+2)^k` vs. `(n+2)^(k+1)`, tight polylog gaps
     `(n+2)^k` vs. `(n+2)^k · (log((n+2)^k + 2) + 1)^2`, and exponential separation `2^(n/2)` vs.
     `2^(n+2)`.
2. **Concrete Clocked Deterministic Word-Program Model (`DTMProg`) & Gödel Numbering:**
   - General-purpose syntactic deterministic program AST `DTMProg` over values `Val` (`nat`, `word`,
     `pair`) with bit-length-charged unary/binary primitives, lexical binding, isolated subroutine
     invocation (`withInput`), general `whileLoop`, step-budgeted `budgetLoop`, statically clocked
     sub-execution (`clockExec`), and universal clocked simulation (`simUniversal`) charging exact
     Hennie–Stearns two-tape simulation overhead `hsSimCost`.
   - Effective injective Gödel numbering `encodeProg : DTMProg → Nat` and `decodeProg : Nat →
     DTMProg` with `decodeProg_encodeProg`.
   - Fuel-monotone, exact-step big-step evaluator `evalDTM` (`evalDTM_steps_le`, `evalDTM_mono`,
     `evalDTM_at_steps`, `evalDTM_unique`) and clocked decision interface `runClocked`, `Decides`,
     `DecidesWithin`, `TimeConstructible`, `InDTIME`, `InP`, `InE`, `InAEDTIME`, `InIODTIME`.
   - Concrete `DTMProg` combinators: constant machines, complementation (`InDTIME` complement
     closure), finite-exception patching, linear-time `0^*` / `1^+` recognizers, and time
     constructibility of `n + 1`, `(n + 2)^k`, tight log-squared bounds, `2^(n/2)`, and `2^(n+2)`.
3. **Almost-Everywhere Complexity, Bi-Immunity, & Whole-Domain Complexity Cores:**
   - Defines `IsImmunityDTIME`, `IsBiImmuneDTIME`, `IsAEHardDTIME`, `IsWholeDomainCore`,
     `IsPBiImmune`, `IsAEHardP`, and `SoundPartialDecider`.
   - Proves exact structural equivalences between whole-domain complexity cores, almost-everywhere
     time hardness, bi-immunity (for decidable languages with time-constructible bounds), finite
     domains of sound partial `DTIME(t)` deciders, and infinite two-sided disagreement with every
     `DTIME(t)` language.
-/

set_option autoImplicit false

namespace PNP.GHS91AEComplexTimeModelCore

/-! ## Section 1: Binary Words, Bijective Length-Lex Indexing, and Growth Bounds -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Complement of a binary language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Symmetric difference indicator of two binary languages. -/
def symmDiffLang (L S : Lang) : Lang := fun x => L x != S x

/-- Double complement returns the original language. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- A language is finite if all accepted words have length strictly below some bound `N`. -/
def IsFiniteLang (L : Lang) : Prop :=
  ∃ N : Nat, ∀ x : Word, N ≤ x.length → L x = false

/-- A language is infinite if it accepts words of arbitrarily large length. -/
def IsInfiniteLang (L : Lang) : Prop :=
  ∀ N : Nat, ∃ x : Word, N ≤ x.length ∧ L x = true

/-- `IsFiniteLang` and `IsInfiniteLang` are exact logical negations. -/
theorem not_isFiniteLang_iff_isInfiniteLang (L : Lang) :
    ¬ IsFiniteLang L ↔ IsInfiniteLang L := by
  constructor
  · intro hfin N
    by_contra hnone
    apply hfin
    refine ⟨N, fun x hx => ?_⟩
    cases hLx : L x with
    | false => rfl
    | true => exact False.elim (hnone ⟨x, hx, hLx⟩)
  · intro hinf ⟨N, hN⟩
    rcases hinf N with ⟨x, hx, hLx⟩
    rw [hN x hx] at hLx
    exact Bool.noConfusion hLx

/-- `IsInfiniteLang` is equivalent to `¬ IsFiniteLang`. -/
theorem not_isInfiniteLang_iff_isFiniteLang (L : Lang) :
    ¬ IsInfiniteLang L ↔ IsFiniteLang L := by
  rw [← not_isFiniteLang_iff_isInfiniteLang, not_not]

/-- Every total binary language has either infinitely many members or infinitely many non-members. -/
theorem isInfiniteLang_or_compl (L : Lang) :
    IsInfiniteLang L ∨ IsInfiniteLang (complLang L) := by
  by_cases h : IsInfiniteLang L
  · exact Or.inl h
  · right
    rw [not_isInfiniteLang_iff_isFiniteLang] at h
    rcases h with ⟨N, hN⟩
    intro M
    refine ⟨List.replicate (max N M) false, by simp, ?_⟩
    have hL := hN (List.replicate (max N M) false) (by simp)
    simp [complLang, hL]

/-- Bijective length-lexicographic index of a binary word: maps `{0,1}^m` onto
`[2^m - 1, 2^(m+1) - 2]`. -/
def idxOfWord : Word → Nat
  | [] => 0
  | b :: bs => 2 * idxOfWord bs + if b then 2 else 1

/-- Inverse of `idxOfWord`: decodes `n : Nat` into the `n`-th binary word in length-lex order. -/
def wordOfIdx : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: wordOfIdx (n / 2)
termination_by n => n

/-- Round-trip law: `idxOfWord (wordOfIdx n) = n`. -/
@[simp] theorem idxOfWord_wordOfIdx (n : Nat) : idxOfWord (wordOfIdx n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rw [wordOfIdx]; rfl
      | succ k =>
          rw [wordOfIdx, idxOfWord, ih (k / 2) (by omega)]
          rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
          · simp [h0]; omega
          · simp [h1]; omega

/-- Round-trip law: `wordOfIdx (idxOfWord w) = w`. -/
@[simp] theorem wordOfIdx_idxOfWord (w : Word) : wordOfIdx (idxOfWord w) = w := by
  induction w with
  | nil => rw [idxOfWord, wordOfIdx]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [idxOfWord, Bool.false_eq_true, ↓reduceIte]
          rw [wordOfIdx]
          have hmod : (2 * idxOfWord bs) % 2 = 0 := by omega
          have hdiv : (2 * idxOfWord bs) / 2 = idxOfWord bs := by omega
          simp [hmod, hdiv, ih]
      | true =>
          have hstep : 2 * idxOfWord bs + (if true then 2 else 1) = (2 * idxOfWord bs + 1) + 1 := by
            simp
          rw [idxOfWord, hstep, wordOfIdx]
          have hmod : (2 * idxOfWord bs + 1) % 2 = 1 := by omega
          have hdiv : (2 * idxOfWord bs + 1) / 2 = idxOfWord bs := by omega
          simp [hmod, hdiv, ih]

/-- Lower bound of the length-`m` index block: `2^|w| - 1 ≤ idxOfWord w`. -/
theorem two_pow_sub_one_le_idxOfWord (w : Word) : 2 ^ w.length - 1 ≤ idxOfWord w := by
  induction w with
  | nil => simp [idxOfWord]
  | cons b bs ih =>
      have hpow : 1 ≤ 2 ^ bs.length := Nat.one_le_pow _ _ (by omega)
      simp only [List.length_cons, Nat.pow_succ, idxOfWord]
      cases b <;> simp <;> omega

/-- Upper bound of the length-`m` index block: `idxOfWord w + 1 < 2^(|w| + 1)`. -/
theorem idxOfWord_add_one_lt_two_pow (w : Word) : idxOfWord w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [idxOfWord]
  | cons b bs ih =>
      simp only [List.length_cons, Nat.pow_succ, idxOfWord]
      cases b <;> simp <;> omega

/-- Length of `wordOfIdx n` is at most `n`. -/
theorem wordOfIdx_length_le (n : Nat) : (wordOfIdx n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rw [wordOfIdx]; simp
      | succ k =>
          rw [wordOfIdx, List.length_cons]
          have hsub := ih (k / 2) (by omega)
          omega

/-- Shorter words always receive strictly smaller bijective length-lex indices. -/
theorem idxOfWord_lt_of_length_lt {x y : Word} (h : x.length < y.length) :
    idxOfWord x < idxOfWord y := by
  have hx := idxOfWord_add_one_lt_two_pow x
  have hy := two_pow_sub_one_le_idxOfWord y
  have hp : 2 ^ (x.length + 1) ≤ 2 ^ y.length := Nat.pow_le_pow_right (by omega) h
  have h1 : 1 ≤ 2 ^ y.length := Nat.one_le_pow _ _ (by omega)
  omega

/-- Bijective length-lex decoding is length-monotone: `i ≤ j → |wordOfIdx i| ≤ |wordOfIdx j|`. -/
theorem wordOfIdx_length_mono {i j : Nat} (h : i ≤ j) :
    (wordOfIdx i).length ≤ (wordOfIdx j).length := by
  by_contra hgt
  have hlt : (wordOfIdx j).length < (wordOfIdx i).length := Nat.lt_of_not_le hgt
  have hidx := idxOfWord_lt_of_length_lt hlt
  rw [idxOfWord_wordOfIdx, idxOfWord_wordOfIdx] at hidx
  omega

/-- Exact threshold characterization: `|wordOfIdx n| < m ↔ n + 1 < 2^m`. -/
theorem wordOfIdx_length_lt_iff (n m : Nat) :
    (wordOfIdx n).length < m ↔ n + 1 < 2 ^ m := by
  constructor
  · intro hlt
    have h1 := idxOfWord_add_one_lt_two_pow (wordOfIdx n)
    rw [idxOfWord_wordOfIdx] at h1
    have h2 : 2 ^ ((wordOfIdx n).length + 1) ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) hlt
    omega
  · intro hlt
    by_contra hge
    have hmle : m ≤ (wordOfIdx n).length := Nat.le_of_not_lt hge
    have h1 := two_pow_sub_one_le_idxOfWord (wordOfIdx n)
    rw [idxOfWord_wordOfIdx] at h1
    have h2 : 2 ^ m ≤ 2 ^ (wordOfIdx n).length := Nat.pow_le_pow_right (by omega) hmle
    have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by omega)
    omega

/-- Helper: `m + 1 ≤ 2^m` for every natural number `m`. -/
theorem add_one_le_two_pow (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.pow_succ]; omega

/-- Helper: `Nat.size n ≤ n + 1` for every natural number `n`. -/
theorem nat_size_le_succ (n : Nat) : Nat.size n ≤ n + 1 := by
  apply Nat.size_le.mpr
  have h1 := add_one_le_two_pow n
  have h2 : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Helper: `Nat.size n ≤ Nat.log 2 (n + 2) + 2`. -/
theorem nat_size_le_log_add_two (n : Nat) : Nat.size n ≤ Nat.log 2 (n + 2) + 2 := by
  apply Nat.size_le.mpr
  have h1 : n + 2 < 2 ^ (Nat.log 2 (n + 2) + 1) := Nat.lt_pow_succ_log_self (by omega) (n + 2)
  have h2 : 2 ^ (Nat.log 2 (n + 2) + 1) ≤ 2 ^ (Nat.log 2 (n + 2) + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- Helper: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem nat_log_mul_le (a b : Nat) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
      have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
      have hmul : a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt h1 h2
      rw [← Nat.pow_add] at hmul
      have hexp : Nat.log 2 a + 1 + (Nat.log 2 b + 1) = Nat.log 2 a + Nat.log 2 b + 2 := by omega
      rw [hexp] at hmul
      have hlog := Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
      omega

/-- Helper: `Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1)`. -/
theorem nat_log_pow_le (a k : Nat) : Nat.log 2 (a ^ k) ≤ k * (Nat.log 2 a + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.pow_succ]
      have hmul := nat_log_mul_le (a ^ k) a
      nlinarith

/-- Helper: `2 * r + 2 ≤ 2^r` for all `r ≥ 3`. -/
theorem two_mul_add_two_le_two_pow (r : Nat) (hr : 3 ≤ r) : 2 * r + 2 ≤ 2 ^ r := by
  induction r with
  | zero => omega
  | succ r ih =>
      by_cases h3 : 3 ≤ r
      · have hih := ih h3
        rw [Nat.pow_succ]; omega
      · have hr2 : r = 2 := by omega
        subst hr2; decide

/-- Helper: linear growth `K * (m + 1)` is eventually dominated by `2^m`. -/
theorem two_pow_dominates_linear (K : Nat) :
    ∃ M : Nat, ∀ m : Nat, M ≤ m → K * (m + 1) ≤ 2 ^ m := by
  refine ⟨2 * K + 6, fun m hm => ?_⟩
  have h1 : K ≤ 2 ^ (m / 2) := by
    have ha := add_one_le_two_pow (m / 2)
    omega
  have h2 : m + 1 ≤ 2 ^ (m - m / 2) := by
    have hr : 3 ≤ m - m / 2 := by omega
    have hbr := two_mul_add_two_le_two_pow (m - m / 2) hr
    omega
  calc K * (m + 1)
      ≤ 2 ^ (m / 2) * 2 ^ (m - m / 2) := Nat.mul_le_mul h1 h2
    _ = 2 ^ (m / 2 + (m - m / 2)) := (Nat.pow_add 2 _ _).symm
    _ = 2 ^ m := by congr 1; omega

/-- Helper: `2^(m / 2)` eventually dominates `(m + 2)^d` for every degree `d`. -/
theorem two_pow_half_dominates_pow (d : Nat) :
    ∃ N : Nat, ∀ m : Nat, N ≤ m → (m + 2) ^ d ≤ 2 ^ (m / 2) := by
  set K := 2 * (d + 1)
  rcases two_pow_dominates_linear (2 * K) with ⟨M, hM⟩
  refine ⟨K * (M + 2) + 4, fun m hm => ?_⟩
  set t := m / K
  have hKpos : 0 < K := by dsimp [K]; omega
  have hMt : M ≤ t := by
    dsimp [t]
    have : M * K ≤ m := by nlinarith
    exact (Nat.le_div_iff_mul_le hKpos).mpr this
  have hlin : 2 * K * (t + 1) ≤ 2 ^ t := hM t hMt
  have hmle : m + 2 ≤ 2 * K * (t + 1) := by
    have hdiv := Nat.div_add_mod m K
    have hmod := Nat.mod_lt m hKpos
    have : m < K * (t + 1) := by dsimp [t]; nlinarith
    nlinarith
  have hbase : m + 2 ≤ 2 ^ t := le_trans hmle hlin
  have hpow : (m + 2) ^ d ≤ (2 ^ t) ^ d := Nat.pow_le_pow_left hbase d
  rw [← Nat.pow_mul] at hpow
  have hexp : t * d ≤ m / 2 := by
    have h1 : 2 * (t * d) ≤ K * t := by dsimp [K]; nlinarith
    have h2 : K * t ≤ m := Nat.mul_div_le m K
    omega
  exact le_trans hpow (Nat.pow_le_pow_right (by omega) hexp)

/-- Helper: `n + 2` eventually dominates `C * (Nat.log 2 (n + 2) + 1)` for every `C`. -/
theorem linear_dominates_log (C : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → C * (Nat.log 2 (n + 2) + 1) ≤ n + 2 := by
  rcases two_pow_dominates_linear C with ⟨M, hM⟩
  refine ⟨2 ^ M, fun n hn => ?_⟩
  have hlog : M ≤ Nat.log 2 (n + 2) := by
    have h1 : 2 ^ M ≤ n + 2 := by omega
    exact (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr h1
  have hdom : C * (Nat.log 2 (n + 2) + 1) ≤ 2 ^ (Nat.log 2 (n + 2)) := hM _ hlog
  have hpow : 2 ^ (Nat.log 2 (n + 2)) ≤ n + 2 := Nat.pow_log_le_self 2 (by omega)
  exact le_trans hdom hpow

/-- Helper: `(Nat.size m + 1) ^ 2 ≤ 36 * (m + 1)` for every natural number `m`. -/
theorem nat_size_sq_le_linear (m : Nat) : (Nat.size m + 1) ^ 2 ≤ 36 * (m + 1) := by
  have hsz : Nat.size m ≤ Nat.log 2 (m + 2) + 2 := nat_size_le_log_add_two m
  have hpow : 2 ^ Nat.log 2 (m + 2) ≤ m + 2 := Nat.pow_log_le_self 2 (by omega)
  have hsq : ∀ k : Nat, (k + 3) ^ 2 ≤ 12 * 2 ^ k := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
        by_cases hk : k < 3
        · rcases k with _ | _ | _ | _ <;> first | decide | omega
        · have h2k : 2 * k + 7 ≤ 12 * 2 ^ k := by
            have ha := add_one_le_two_pow k
            omega
          have hexp : (k + 1 + 3) ^ 2 = (k + 3) ^ 2 + (2 * k + 7) := by ring
          have h2succ : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ 2 k
          omega
  have h1 := hsq (Nat.log 2 (m + 2))
  have h2 : (Nat.size m + 1) ^ 2 ≤ (Nat.log 2 (m + 2) + 3) ^ 2 :=
    Nat.pow_le_pow_left (by omega) 2
  nlinarith

/-- Tight Hennie–Stearns / Geske–Huynh–Seiferas deterministic time hierarchy gap:
`t(n) · log(t(n) + 2) = o(T(n))`. -/
def TimeHierarchyGap (t T : Nat → Nat) : Prop :=
  ∀ C : Nat, ∃ N : Nat, ∀ n : Nat, N ≤ n →
    C * (t n + 1) * (Nat.log 2 (t n + 2) + 1) ≤ T n

/-- Every `TimeHierarchyGap t T` forces `T` to be unbounded above every constant. -/
theorem TimeHierarchyGap.unbounded {t T : Nat → Nat} (hgap : TimeHierarchyGap t T) (B : Nat) :
    ∃ N : Nat, ∀ n : Nat, N ≤ n → B ≤ T n := by
  rcases hgap B with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have h1 := hN n hn
  have hpos : 1 ≤ (t n + 1) * (Nat.log 2 (t n + 2) + 1) := by nlinarith
  have hB : B ≤ B * ((t n + 1) * (Nat.log 2 (t n + 2) + 1)) := Nat.le_mul_of_pos_right B hpos
  rw [← Nat.mul_assoc] at hB
  exact le_trans hB h1

/-- Polynomial step gap: `(n + 2)^k` vs. `(n + 2)^(k + 1)` satisfies `TimeHierarchyGap`
for every `k ≥ 1`. -/
theorem poly_timeHierarchyGap (k : Nat) (hk : 1 ≤ k) :
    TimeHierarchyGap (fun n => (n + 2) ^ k) (fun n => (n + 2) ^ (k + 1)) := by
  intro C
  rcases linear_dominates_log (2 * C * (k + 2)) with ⟨N, hN⟩
  refine ⟨N, fun n hn => ?_⟩
  have hpow1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have ht1 : (n + 2) ^ k + 1 ≤ 2 * (n + 2) ^ k := by omega
  have hlog : Nat.log 2 ((n + 2) ^ k + 2) + 1 ≤ (k + 2) * (Nat.log 2 (n + 2) + 1) := by
    have hpow2 : 2 ≤ (n + 2) ^ k := by
      have h1 : n + 2 ≤ (n + 2) ^ k := by
        simpa using Nat.pow_le_pow_right (show 1 ≤ n + 2 by omega) hk
      omega
    have hle : (n + 2) ^ k + 2 ≤ (n + 2) ^ (k + 1) := by
      rw [Nat.pow_succ]
      have h2 : 2 ≤ n + 2 := by omega
      have h3 : (n + 2) ^ k * 2 ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_left _ h2
      omega
    have hmono := Nat.log_mono_right (b := 2) hle
    have hlp := nat_log_pow_le (n + 2) (k + 1)
    nlinarith
  have hdom : 2 * C * (k + 2) * (Nat.log 2 (n + 2) + 1) ≤ n + 2 := hN n hn
  dsimp only
  rw [Nat.pow_succ]
  calc C * ((n + 2) ^ k + 1) * (Nat.log 2 ((n + 2) ^ k + 2) + 1)
      ≤ C * (2 * (n + 2) ^ k) * ((k + 2) * (Nat.log 2 (n + 2) + 1)) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left C ht1
        · exact hlog
    _ = (n + 2) ^ k * (2 * C * (k + 2) * (Nat.log 2 (n + 2) + 1)) := by ring
    _ ≤ (n + 2) ^ k * (n + 2) := Nat.mul_le_mul_left _ hdom

/-- Tight polylog gap: for any `k ≥ 1`, `t(n) = (n + 2)^k` vs.
`T(n) = (n + 2)^k * (Nat.log 2 ((n + 2)^k + 2) + 1)^2` satisfies `TimeHierarchyGap`. -/
theorem tight_log_sq_timeHierarchyGap (k : Nat) (hk : 1 ≤ k) :
    TimeHierarchyGap (fun n => (n + 2) ^ k)
      (fun n => (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) := by
  intro C
  refine ⟨2 ^ (2 * C), fun n hn => ?_⟩
  have hpow1 : 1 ≤ (n + 2) ^ k := Nat.one_le_pow _ _ (by omega)
  have ht1 : (n + 2) ^ k + 1 ≤ 2 * (n + 2) ^ k := by omega
  have hbase : 2 ^ (2 * C) ≤ (n + 2) ^ k + 2 := by
    have h1 : n + 2 ≤ (n + 2) ^ k := by
      have : (n + 2) ^ 1 ≤ (n + 2) ^ k := Nat.pow_le_pow_right (by omega) hk
      simpa using this
    omega
  have hlog : 2 * C ≤ Nat.log 2 ((n + 2) ^ k + 2) :=
    (Nat.le_log_iff_pow_le (by omega) (by omega)).mpr hbase
  have hlog1 : 2 * C ≤ Nat.log 2 ((n + 2) ^ k + 2) + 1 := by omega
  set L := Nat.log 2 ((n + 2) ^ k + 2) + 1
  calc C * ((n + 2) ^ k + 1) * L
      ≤ C * (2 * (n + 2) ^ k) * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_left C ht1)
    _ = (n + 2) ^ k * (2 * C * L) := by ring
    _ ≤ (n + 2) ^ k * (L * L) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right L hlog1)
    _ = (n + 2) ^ k * L ^ 2 := by ring

/-- Half-exponential vs. exponential gap: `2^(n/2)` vs. `2^(n+2)` satisfies `TimeHierarchyGap`. -/
theorem halfExp_timeHierarchyGap :
    TimeHierarchyGap (fun n => 2 ^ (n / 2)) (fun n => 2 ^ (n + 2)) := by
  intro C
  rcases two_pow_dominates_linear (2 * C) with ⟨M, hM⟩
  refine ⟨2 * (M + 4), fun n hn => ?_⟩
  have hpow1 : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by omega)
  have ht1 : 2 ^ (n / 2) + 1 ≤ 2 * 2 ^ (n / 2) := by omega
  have hlog : Nat.log 2 (2 ^ (n / 2) + 2) + 1 ≤ n / 2 + 3 := by
    have hlt : 2 ^ (n / 2) + 2 < 2 ^ (n / 2 + 2) := by
      rw [Nat.pow_succ, Nat.pow_succ]; omega
    have := Nat.log_lt_of_lt_pow (by omega) hlt
    omega
  have hMle : M ≤ n / 2 + 2 := by omega
  have hdom : 2 * C * (n / 2 + 3) ≤ 2 ^ (n / 2 + 2) := hM (n / 2 + 2) hMle
  have hexp : n / 2 + (n / 2 + 2) ≤ n + 2 := by omega
  calc C * (2 ^ (n / 2) + 1) * (Nat.log 2 (2 ^ (n / 2) + 2) + 1)
      ≤ C * (2 * 2 ^ (n / 2)) * (n / 2 + 3) := by
        apply Nat.mul_le_mul
        · exact Nat.mul_le_mul_left C ht1
        · exact hlog
    _ = 2 ^ (n / 2) * (2 * C * (n / 2 + 3)) := by ring
    _ ≤ 2 ^ (n / 2) * 2 ^ (n / 2 + 2) := Nat.mul_le_mul_left _ hdom
    _ = 2 ^ (n / 2 + (n / 2 + 2)) := (Nat.pow_add 2 _ _).symm
    _ ≤ 2 ^ (n + 2) := Nat.pow_le_pow_right (by omega) hexp

/-- Every polynomial `c * (n + 2)^k + c` is bounded by `c' * 2^(n/2) + c'` for a constant `c'`. -/
theorem poly_le_halfExp (c k : Nat) :
    ∃ c' : Nat, ∀ n : Nat, c * (n + 2) ^ k + c ≤ c' * 2 ^ (n / 2) + c' := by
  rcases two_pow_half_dominates_pow k with ⟨N, hN⟩
  refine ⟨c * (N + 2) ^ k + c + 1, fun n => ?_⟩
  by_cases hn : N ≤ n
  · have hdom := hN n hn
    have hmul : c * (n + 2) ^ k ≤ c * 2 ^ (n / 2) := Nat.mul_le_mul_left c hdom
    have hmul2 : c * 2 ^ (n / 2) ≤ (c * (N + 2) ^ k + c + 1) * 2 ^ (n / 2) :=
      Nat.mul_le_mul_right _ (by omega)
    omega
  · have hlt : n ≤ N := by omega
    have hpow : (n + 2) ^ k ≤ (N + 2) ^ k := Nat.pow_le_pow_left (by omega) k
    have hmul : c * (n + 2) ^ k ≤ c * (N + 2) ^ k := Nat.mul_le_mul_left c hpow
    have h2 : 1 ≤ 2 ^ (n / 2) := Nat.one_le_pow _ _ (by omega)
    have hmul2 : c * (N + 2) ^ k ≤ (c * (N + 2) ^ k + c + 1) * 2 ^ (n / 2) := by
      calc c * (N + 2) ^ k ≤ c * (N + 2) ^ k + c + 1 := by omega
        _ ≤ (c * (N + 2) ^ k + c + 1) * 2 ^ (n / 2) := Nat.le_mul_of_pos_right _ h2
    omega

/-! ## Section 2: Concrete Clocked Deterministic Word-Program Model (`DTMProg`) -/

/-- Runtime values manipulated by `DTMProg`: natural numbers, binary words, and pairs. -/
inductive Val : Type where
  -- Binary natural number value.
  | nat (n : Nat)
  -- Binary word value.
  | word (w : Word)
  -- Ordered pair value (supporting tuples and linked lists).
  | pair (a b : Val)
  deriving DecidableEq, Repr

/-- Extract a natural number from a `Val` (`0` on non-`nat`). -/
def Val.toNat : Val → Nat
  | .nat n => n
  | _ => 0

/-- Extract a binary word from a `Val` (`[]` on non-`word`). -/
def Val.toWord : Val → Word
  | .word w => w
  | _ => []

/-- Boolean interpretation of a `Val`: `true` iff `.nat (n + 1)`, `.word (true :: _)`, or `.pair`. -/
def Val.toBool : Val → Bool
  | .nat 0 => false
  | .nat (_ + 1) => true
  | .word (true :: _) => true
  | .word _ => false
  | .pair _ _ => true

/-- Boolean literal value (`1` for `true`, `0` for `false`). -/
def Val.ofBool (b : Bool) : Val := .nat (if b then 1 else 0)

/-- Round-trip boolean interpretation of `Val.ofBool`. -/
@[simp] theorem Val.toBool_ofBool (b : Bool) : (Val.ofBool b).toBool = b := by
  cases b <;> rfl

/-- Injective `Nat` encoding of `Val` for Gödel numbering of `DTMProg`. -/
def encodeVal : Val → Nat
  | .nat n => 3 * n
  | .word w => 3 * idxOfWord w + 1
  | .pair a b => 3 * Nat.pair (encodeVal a) (encodeVal b) + 2

/-- Left inverse of `encodeVal`. -/
def decodeVal (n : Nat) : Val :=
  if _h0 : n % 3 = 0 then
    .nat (n / 3)
  else if _h1 : n % 3 = 1 then
    .word (wordOfIdx (n / 3))
  else
    let p := Nat.unpair (n / 3)
    .pair (decodeVal p.1) (decodeVal p.2)
termination_by n
decreasing_by
  all_goals
    have h1 : (Nat.unpair (n / 3)).1 ≤ n / 3 := Nat.unpair_left_le (n / 3)
    have h2 : (Nat.unpair (n / 3)).2 ≤ n / 3 := Nat.unpair_right_le (n / 3)
    omega

/-- Round-trip law: `decodeVal (encodeVal v) = v`. -/
@[simp] theorem decodeVal_encodeVal (v : Val) : decodeVal (encodeVal v) = v := by
  induction v with
  | nat n =>
      rw [encodeVal, decodeVal]
      have hmod : (3 * n) % 3 = 0 := by omega
      have hdiv : (3 * n) / 3 = n := by omega
      simp [hmod, hdiv]
  | word w =>
      rw [encodeVal, decodeVal]
      have hmod : (3 * idxOfWord w + 1) % 3 = 1 := by omega
      have hdiv : (3 * idxOfWord w + 1) / 3 = idxOfWord w := by omega
      simp [hmod, hdiv]
  | pair a b iha ihb =>
      rw [encodeVal, decodeVal]
      have hmod : (3 * Nat.pair (encodeVal a) (encodeVal b) + 2) % 3 = 2 := by omega
      have hdiv : (3 * Nat.pair (encodeVal a) (encodeVal b) + 2) / 3 =
          Nat.pair (encodeVal a) (encodeVal b) := by omega
      simp [hmod, hdiv, iha, ihb]

/-- General-purpose unary deterministic operations of `DTMProg`. -/
inductive UOp : Type where
  -- Boolean negation of `Val.toBool`.
  | notBool
  -- Natural successor `n + 1`.
  | succ
  -- Natural predecessor `n - 1`.
  | pred
  -- Integer halving `n / 2`.
  | div2
  -- Integer parity `n % 2`.
  | mod2
  -- Integer floor base-2 logarithm `Nat.log 2 n`.
  | log2
  -- Bit length `Nat.size n`.
  | natSize
  -- Left projection of a pair.
  | fst
  -- Right projection of a pair.
  | snd
  -- Test whether a value is a `.pair`.
  | isPair
  -- Length of a binary word.
  | wordLen
  -- Leading bit of a word as `ofBool`.
  | wordHead
  -- Tail of a word.
  | wordTail
  -- Empty-word test returning `ofBool w.isEmpty`.
  | wordIsNil
  -- Bijective length-lex word decoding `wordOfIdx n`.
  | wordOfIdx
  -- Bijective length-lex word encoding `idxOfWord w`.
  | idxOfWord
  -- Cantor unpairing left component `(Nat.unpair n).1`.
  | unpairL
  -- Cantor unpairing right component `(Nat.unpair n).2`.
  | unpairR
  deriving DecidableEq, Repr

/-- Semantics of unary deterministic operations. -/
def evalUOp : UOp → Val → Val
  | .notBool, v => Val.ofBool (!v.toBool)
  | .succ, v => .nat (v.toNat + 1)
  | .pred, v => .nat (v.toNat - 1)
  | .div2, v => .nat (v.toNat / 2)
  | .mod2, v => .nat (v.toNat % 2)
  | .log2, v => .nat (Nat.log 2 v.toNat)
  | .natSize, v => .nat (Nat.size v.toNat)
  | .fst, .pair a _ => a
  | .fst, _ => .nat 0
  | .snd, .pair _ b => b
  | .snd, _ => .nat 0
  | .isPair, .pair _ _ => .nat 1
  | .isPair, _ => .nat 0
  | .wordLen, v => .nat v.toWord.length
  | .wordHead, v => Val.ofBool (match v.toWord with | b :: _ => b | [] => false)
  | .wordTail, v => .word v.toWord.tail
  | .wordIsNil, v => Val.ofBool v.toWord.isEmpty
  | .wordOfIdx, v => .word (wordOfIdx v.toNat)
  | .idxOfWord, v => .nat (idxOfWord v.toWord)
  | .unpairL, v => .nat (Nat.unpair v.toNat).1
  | .unpairR, v => .nat (Nat.unpair v.toNat).2

/-- Honest bit-length / word-length step cost (`≥ 1`) of each unary operation. -/
def uopCost : UOp → Val → Nat
  | .notBool, _ => 1
  | .succ, v => Nat.size v.toNat + 1
  | .pred, v => Nat.size v.toNat + 1
  | .div2, v => Nat.size v.toNat + 1
  | .mod2, _ => 1
  | .log2, v => Nat.size v.toNat + 1
  | .natSize, v => Nat.size v.toNat + 1
  | .fst, _ => 1
  | .snd, _ => 1
  | .isPair, _ => 1
  | .wordLen, v => v.toWord.length + 1
  | .wordHead, _ => 1
  | .wordTail, _ => 1
  | .wordIsNil, _ => 1
  | .wordOfIdx, v => Nat.size v.toNat + 1
  | .idxOfWord, v => v.toWord.length + 1
  | .unpairL, v => Nat.size v.toNat + 1
  | .unpairR, v => Nat.size v.toNat + 1

/-- Every unary operation charges at least `1` step. -/
theorem uopCost_pos (op : UOp) (v : Val) : 1 ≤ uopCost op v := by
  cases op <;> simp [uopCost]

/-- Injective encoding of `UOp` as a natural number. -/
def encodeUOp : UOp → Nat
  | .notBool => 0
  | .succ => 1
  | .pred => 2
  | .div2 => 3
  | .mod2 => 4
  | .log2 => 5
  | .natSize => 6
  | .fst => 7
  | .snd => 8
  | .isPair => 9
  | .wordLen => 10
  | .wordHead => 11
  | .wordTail => 12
  | .wordIsNil => 13
  | .wordOfIdx => 14
  | .idxOfWord => 15
  | .unpairL => 16
  | .unpairR => 17

/-- Left inverse of `encodeUOp`. -/
def decodeUOp : Nat → UOp
  | 0 => .notBool
  | 1 => .succ
  | 2 => .pred
  | 3 => .div2
  | 4 => .mod2
  | 5 => .log2
  | 6 => .natSize
  | 7 => .fst
  | 8 => .snd
  | 9 => .isPair
  | 10 => .wordLen
  | 11 => .wordHead
  | 12 => .wordTail
  | 13 => .wordIsNil
  | 14 => .wordOfIdx
  | 15 => .idxOfWord
  | 16 => .unpairL
  | _ => .unpairR

/-- Round-trip encoding law for `UOp`. -/
@[simp] theorem decodeUOp_encodeUOp (op : UOp) : decodeUOp (encodeUOp op) = op := by
  cases op <;> rfl

/-- General-purpose binary deterministic operations of `DTMProg`. -/
inductive BOp : Type where
  -- Natural addition `a + b`.
  | add
  -- Truncated subtraction `a - b`.
  | sub
  -- Natural multiplication `a * b`.
  | mul
  -- Natural division `a / b`.
  | div
  -- Natural remainder `a % b`.
  | mod
  -- Natural equality test.
  | eqNat
  -- Strict natural order test `a < b`.
  | ltNat
  -- Non-strict natural order test `a ≤ b`.
  | leNat
  -- Pair construction `.pair v₁ v₂`.
  | mkPair
  -- Binary word equality test.
  | eqWord
  -- Bit test `Nat.testBit mask idx`.
  | testBit
  -- Bit set `mask ||| (1 <<< idx)`.
  | setBit
  deriving DecidableEq, Repr

/-- Semantics of binary deterministic operations. -/
def evalBOp : BOp → Val → Val → Val
  | .add, v₁, v₂ => .nat (v₁.toNat + v₂.toNat)
  | .sub, v₁, v₂ => .nat (v₁.toNat - v₂.toNat)
  | .mul, v₁, v₂ => .nat (v₁.toNat * v₂.toNat)
  | .div, v₁, v₂ => .nat (v₁.toNat / v₂.toNat)
  | .mod, v₁, v₂ => .nat (v₁.toNat % v₂.toNat)
  | .eqNat, v₁, v₂ => Val.ofBool (v₁.toNat == v₂.toNat)
  | .ltNat, v₁, v₂ => Val.ofBool (v₁.toNat < v₂.toNat)
  | .leNat, v₁, v₂ => Val.ofBool (v₁.toNat ≤ v₂.toNat)
  | .mkPair, v₁, v₂ => .pair v₁ v₂
  | .eqWord, v₁, v₂ => Val.ofBool (v₁.toWord == v₂.toWord)
  | .testBit, v₁, v₂ => Val.ofBool (Nat.testBit v₁.toNat v₂.toNat)
  | .setBit, v₁, v₂ => .nat (v₁.toNat ||| (1 <<< v₂.toNat))

/-- Honest bit-length / word-length step cost (`≥ 1`) of each binary operation. -/
def bopCost : BOp → Val → Val → Nat
  | .add, v₁, v₂ => Nat.size v₁.toNat + Nat.size v₂.toNat + 1
  | .sub, v₁, v₂ => Nat.size v₁.toNat + Nat.size v₂.toNat + 1
  | .mul, v₁, v₂ => (Nat.size v₁.toNat + 1) * (Nat.size v₂.toNat + 1)
  | .div, v₁, v₂ => (Nat.size v₁.toNat + 1) * (Nat.size v₂.toNat + 1)
  | .mod, v₁, v₂ => (Nat.size v₁.toNat + 1) * (Nat.size v₂.toNat + 1)
  | .eqNat, v₁, v₂ => Nat.size v₁.toNat + Nat.size v₂.toNat + 1
  | .ltNat, v₁, v₂ => Nat.size v₁.toNat + Nat.size v₂.toNat + 1
  | .leNat, v₁, v₂ => Nat.size v₁.toNat + Nat.size v₂.toNat + 1
  | .mkPair, _, _ => 1
  | .eqWord, v₁, v₂ => v₁.toWord.length + v₂.toWord.length + 1
  | .testBit, _, v₂ => v₂.toNat + 1
  | .setBit, _, v₂ => v₂.toNat + 1

/-- Every binary operation charges at least `1` step. -/
theorem bopCost_pos (op : BOp) (v₁ v₂ : Val) : 1 ≤ bopCost op v₁ v₂ := by
  cases op <;> simp [bopCost]
  all_goals exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)

/-- Injective encoding of `BOp` as a natural number. -/
def encodeBOp : BOp → Nat
  | .add => 0
  | .sub => 1
  | .mul => 2
  | .div => 3
  | .mod => 4
  | .eqNat => 5
  | .ltNat => 6
  | .leNat => 7
  | .mkPair => 8
  | .eqWord => 9
  | .testBit => 10
  | .setBit => 11

/-- Left inverse of `encodeBOp`. -/
def decodeBOp : Nat → BOp
  | 0 => .add
  | 1 => .sub
  | 2 => .mul
  | 3 => .div
  | 4 => .mod
  | 5 => .eqNat
  | 6 => .ltNat
  | 7 => .leNat
  | 8 => .mkPair
  | 9 => .eqWord
  | 10 => .testBit
  | _ => .setBit

/-- Round-trip encoding law for `BOp`. -/
@[simp] theorem decodeBOp_encodeBOp (op : BOp) : decodeBOp (encodeBOp op) = op := by
  cases op <;> rfl

/-- Concrete syntactic clocked deterministic word-program AST. -/
inductive DTMProg : Type where
  -- De Bruijn environment variable lookup.
  | var (idx : Nat)
  -- Constant value literal.
  | const (v : Val)
  -- Bit-charged unary operation.
  | uop (op : UOp) (e : DTMProg)
  -- Bit-charged binary operation.
  | bop (op : BOp) (e₁ e₂ : DTMProg)
  -- Conditional branch testing `Val.toBool`.
  | ite (c t f : DTMProg)
  -- Local lexical binding pushing `v` onto index `0`.
  | letE (v body : DTMProg)
  -- Isolated subroutine call evaluating `body` in singleton environment `[arg]`.
  | withInput (argE body : DTMProg)
  -- General deterministic `while` loop updating state `s` at index `0` while `cond` is truthy.
  | whileLoop (initE condE bodyE : DTMProg)
  -- Budgeted `while` loop running for at most `bud` steps, returning the last completed state.
  | budgetLoop (budE initE condE bodyE : DTMProg)
  -- Statically clocked execution of fixed sub-program `body` on `[arg]` for at most `bud` steps,
  -- returning `(1, v)` on halt or `(0, 0)` on timeout at exact cost `bud + 1`.
  | clockExec (budE argE body : DTMProg)
  -- Universal clocked simulation of `decodeProg code` on `[arg]` for `bud` steps, charging the
  -- exact Hennie–Stearns two-tape simulation cost `hsSimCost (progSize M) bud`.
  | simUniversal (codeE argE budE : DTMProg)
  deriving DecidableEq, Repr

/-- Syntactic program size (`≥ 1`). -/
def progSize : DTMProg → Nat
  | .var _ => 1
  | .const _ => 1
  | .uop _ e => 1 + progSize e
  | .bop _ e₁ e₂ => 1 + progSize e₁ + progSize e₂
  | .ite c t f => 1 + progSize c + progSize t + progSize f
  | .letE v b => 1 + progSize v + progSize b
  | .withInput a b => 1 + progSize a + progSize b
  | .whileLoop i c b => 1 + progSize i + progSize c + progSize b
  | .budgetLoop u i c b => 1 + progSize u + progSize i + progSize c + progSize b
  | .clockExec u a b => 1 + progSize u + progSize a + progSize b
  | .simUniversal c a u => 1 + progSize c + progSize a + progSize u

/-- Exact Hennie–Stearns two-tape universal simulation step cost for simulating a program of size
`sz` for `bud` steps: `(sz + 1) * (bud + 1) * (Nat.log 2 (bud + 2) + 1)`. -/
def hsSimCost (sz bud : Nat) : Nat :=
  (sz + 1) * (bud + 1) * (Nat.log 2 (bud + 2) + 1)

/-- Hennie–Stearns universal simulation always strictly exceeds the simulated step budget `bud`. -/
theorem bud_lt_hsSimCost (sz bud : Nat) : bud < hsSimCost sz bud := by
  unfold hsSimCost
  have h1 : 1 ≤ sz + 1 := Nat.succ_pos sz
  have h2 : 1 ≤ Nat.log 2 (bud + 2) + 1 := Nat.succ_pos _
  have hmul : bud + 1 ≤ (sz + 1) * (bud + 1) * (Nat.log 2 (bud + 2) + 1) := by
    have ha : bud + 1 ≤ (sz + 1) * (bud + 1) := Nat.le_mul_of_pos_left _ h1
    exact le_trans ha (Nat.le_mul_of_pos_right _ h2)
  omega

/-- Effective injective Gödel numbering of `DTMProg` into `Nat`. -/
def encodeProg : DTMProg → Nat
  | .var idx => 11 * idx
  | .const v => 11 * encodeVal v + 1
  | .uop op e => 11 * Nat.pair (encodeUOp op) (encodeProg e) + 2
  | .bop op e₁ e₂ =>
      11 * Nat.pair (encodeBOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)) + 3
  | .ite c t f =>
      11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 4
  | .letE v b => 11 * Nat.pair (encodeProg v) (encodeProg b) + 5
  | .withInput a b => 11 * Nat.pair (encodeProg a) (encodeProg b) + 6
  | .whileLoop i c b =>
      11 * Nat.pair (encodeProg i) (Nat.pair (encodeProg c) (encodeProg b)) + 7
  | .budgetLoop u i c b =>
      11 * Nat.pair (Nat.pair (encodeProg u) (encodeProg i))
        (Nat.pair (encodeProg c) (encodeProg b)) + 8
  | .clockExec u a b =>
      11 * Nat.pair (encodeProg u) (Nat.pair (encodeProg a) (encodeProg b)) + 9
  | .simUniversal c a u =>
      11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg u)) + 10

/-- Left inverse of `encodeProg`: decodes any `Nat` into a valid `DTMProg`. -/
def decodeProg (n : Nat) : DTMProg :=
  if _h0 : n % 11 = 0 then .var (n / 11)
  else if _h1 : n % 11 = 1 then .const (decodeVal (n / 11))
  else if _h2 : n % 11 = 2 then
    let p := Nat.unpair (n / 11)
    .uop (decodeUOp p.1) (decodeProg p.2)
  else if _h3 : n % 11 = 3 then
    let p := Nat.unpair (n / 11)
    let r := Nat.unpair p.2
    .bop (decodeBOp p.1) (decodeProg r.1) (decodeProg r.2)
  else if _h4 : n % 11 = 4 then
    let p := Nat.unpair (n / 11)
    let r := Nat.unpair p.2
    .ite (decodeProg p.1) (decodeProg r.1) (decodeProg r.2)
  else if _h5 : n % 11 = 5 then
    let p := Nat.unpair (n / 11)
    .letE (decodeProg p.1) (decodeProg p.2)
  else if _h6 : n % 11 = 6 then
    let p := Nat.unpair (n / 11)
    .withInput (decodeProg p.1) (decodeProg p.2)
  else if _h7 : n % 11 = 7 then
    let p := Nat.unpair (n / 11)
    let r := Nat.unpair p.2
    .whileLoop (decodeProg p.1) (decodeProg r.1) (decodeProg r.2)
  else if _h8 : n % 11 = 8 then
    let p := Nat.unpair (n / 11)
    let r₁ := Nat.unpair p.1
    let r₂ := Nat.unpair p.2
    .budgetLoop (decodeProg r₁.1) (decodeProg r₁.2) (decodeProg r₂.1) (decodeProg r₂.2)
  else if _h9 : n % 11 = 9 then
    let p := Nat.unpair (n / 11)
    let r := Nat.unpair p.2
    .clockExec (decodeProg p.1) (decodeProg r.1) (decodeProg r.2)
  else
    let p := Nat.unpair (n / 11)
    let r := Nat.unpair p.2
    .simUniversal (decodeProg p.1) (decodeProg r.1) (decodeProg r.2)
termination_by n
decreasing_by
  all_goals
    have hq1 : (Nat.unpair (n / 11)).1 ≤ n / 11 := Nat.unpair_left_le (n / 11)
    have hq2 : (Nat.unpair (n / 11)).2 ≤ n / 11 := Nat.unpair_right_le (n / 11)
    try have hr1 : (Nat.unpair (Nat.unpair (n / 11)).2).1 ≤ (Nat.unpair (n / 11)).2 :=
      Nat.unpair_left_le _
    try have hr2 : (Nat.unpair (Nat.unpair (n / 11)).2).2 ≤ (Nat.unpair (n / 11)).2 :=
      Nat.unpair_right_le _
    try have hl1 : (Nat.unpair (Nat.unpair (n / 11)).1).1 ≤ (Nat.unpair (n / 11)).1 :=
      Nat.unpair_left_le _
    try have hl2 : (Nat.unpair (Nat.unpair (n / 11)).1).2 ≤ (Nat.unpair (n / 11)).1 :=
      Nat.unpair_right_le _
    omega

/-- Round-trip Gödel numbering law: `decodeProg (encodeProg M) = M`. -/
@[simp] theorem decodeProg_encodeProg (M : DTMProg) : decodeProg (encodeProg M) = M := by
  induction M with
  | var idx =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * idx) % 11 = 0 := by omega
      have h2 : (11 * idx) / 11 = idx := by omega
      simp [h1, h2]
  | const v =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * encodeVal v + 1) % 11 = 1 := by omega
      have h2 : (11 * encodeVal v + 1) / 11 = encodeVal v := by omega
      simp [h1, h2]
  | uop op e ih =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeUOp op) (encodeProg e) + 2) % 11 = 2 := by omega
      have h2 : (11 * Nat.pair (encodeUOp op) (encodeProg e) + 2) / 11 =
          Nat.pair (encodeUOp op) (encodeProg e) := by omega
      simp [h1, h2, ih]
  | bop op e₁ e₂ ih₁ ih₂ =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeBOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)) + 3) % 11 =
          3 := by omega
      have h2 : (11 * Nat.pair (encodeBOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)) + 3) / 11 =
          Nat.pair (encodeBOp op) (Nat.pair (encodeProg e₁) (encodeProg e₂)) := by omega
      simp [h1, h2, ih₁, ih₂]
  | ite c t f ihc iht ihf =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 4) % 11 =
          4 := by omega
      have h2 : (11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) + 4) / 11 =
          Nat.pair (encodeProg c) (Nat.pair (encodeProg t) (encodeProg f)) := by omega
      simp [h1, h2, ihc, iht, ihf]
  | letE v b ihv ihb =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg v) (encodeProg b) + 5) % 11 = 5 := by omega
      have h2 : (11 * Nat.pair (encodeProg v) (encodeProg b) + 5) / 11 =
          Nat.pair (encodeProg v) (encodeProg b) := by omega
      simp [h1, h2, ihv, ihb]
  | withInput a b iha ihb =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg a) (encodeProg b) + 6) % 11 = 6 := by omega
      have h2 : (11 * Nat.pair (encodeProg a) (encodeProg b) + 6) / 11 =
          Nat.pair (encodeProg a) (encodeProg b) := by omega
      simp [h1, h2, iha, ihb]
  | whileLoop i c b ihi ihc ihb =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg i) (Nat.pair (encodeProg c) (encodeProg b)) + 7) % 11 =
          7 := by omega
      have h2 : (11 * Nat.pair (encodeProg i) (Nat.pair (encodeProg c) (encodeProg b)) + 7) / 11 =
          Nat.pair (encodeProg i) (Nat.pair (encodeProg c) (encodeProg b)) := by omega
      simp [h1, h2, ihi, ihc, ihb]
  | budgetLoop u i c b ihu ihi ihc ihb =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (Nat.pair (encodeProg u) (encodeProg i))
          (Nat.pair (encodeProg c) (encodeProg b)) + 8) % 11 = 8 := by omega
      have h2 : (11 * Nat.pair (Nat.pair (encodeProg u) (encodeProg i))
          (Nat.pair (encodeProg c) (encodeProg b)) + 8) / 11 =
          Nat.pair (Nat.pair (encodeProg u) (encodeProg i))
            (Nat.pair (encodeProg c) (encodeProg b)) := by omega
      simp [h1, h2, ihu, ihi, ihc, ihb]
  | clockExec u a b ihu iha ihb =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg u) (Nat.pair (encodeProg a) (encodeProg b)) + 9) % 11 =
          9 := by omega
      have h2 : (11 * Nat.pair (encodeProg u) (Nat.pair (encodeProg a) (encodeProg b)) + 9) / 11 =
          Nat.pair (encodeProg u) (Nat.pair (encodeProg a) (encodeProg b)) := by omega
      simp [h1, h2, ihu, iha, ihb]
  | simUniversal c a u ihc iha ihu =>
      rw [encodeProg, decodeProg]
      have h1 : (11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg u)) + 10) % 11 =
          10 := by omega
      have h2 : (11 * Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg u)) + 10) / 11 =
          Nat.pair (encodeProg c) (Nat.pair (encodeProg a) (encodeProg u)) := by omega
      simp [h1, h2, ihc, iha, ihu]

private theorem lex_of_le_lt {a b c d : Nat} (h1 : a ≤ b) (h2 : c < d) :
    Prod.Lex (· < ·) (· < ·) (a, c) (b, d) := by
  by_cases hlt : a < b
  · exact Prod.Lex.left _ _ hlt
  · have heq : a = b := by omega
    subst heq
    exact Prod.Lex.right _ h2

mutual

/-- Clocked big-step evaluator for `DTMProg`. Returns `some (val, steps)` with `1 ≤ steps ≤ fuel`
when evaluation completes within `fuel` steps, and `none` on step-budget exhaustion. -/
def evalDTM (fuel : Nat) (env : List Val) (p : DTMProg) : Option (Val × Nat) :=
  match p with
  | .var idx =>
      if 1 ≤ fuel then some (env.getD idx (.nat 0), 1) else none
  | .const v =>
      if 1 ≤ fuel then some (v, 1) else none
  | .uop op e =>
      match evalDTM fuel env e with
      | none => none
      | some (v, s) =>
          let cost := uopCost op v
          if s + cost ≤ fuel then some (evalUOp op v, s + cost) else none
  | .bop op e₁ e₂ =>
      match evalDTM fuel env e₁ with
      | none => none
      | some (v₁, s₁) =>
          if _h1 : s₁ ≤ fuel then
            match evalDTM (fuel - s₁) env e₂ with
            | none => none
            | some (v₂, s₂) =>
                let cost := bopCost op v₁ v₂
                if s₁ + s₂ + cost ≤ fuel then some (evalBOp op v₁ v₂, s₁ + s₂ + cost) else none
          else none
  | .ite c t f =>
      match evalDTM fuel env c with
      | none => none
      | some (vc, sc) =>
          if _h1 : sc + 1 ≤ fuel then
            let branch := if vc.toBool then t else f
            match evalDTM (fuel - (sc + 1)) env branch with
            | none => none
            | some (vb, sb) =>
                if sc + sb + 1 ≤ fuel then some (vb, sc + sb + 1) else none
          else none
  | .letE v body =>
      match evalDTM fuel env v with
      | none => none
      | some (vv, sv) =>
          if _h1 : sv + 1 ≤ fuel then
            match evalDTM (fuel - (sv + 1)) (vv :: env) body with
            | none => none
            | some (vb, sb) =>
                if sv + sb + 1 ≤ fuel then some (vb, sv + sb + 1) else none
          else none
  | .withInput argE body =>
      match evalDTM fuel env argE with
      | none => none
      | some (va, sa) =>
          if _h1 : sa + 1 ≤ fuel then
            match evalDTM (fuel - (sa + 1)) [va] body with
            | none => none
            | some (vb, sb) =>
                if sa + sb + 1 ≤ fuel then some (vb, sa + sb + 1) else none
          else none
  | .whileLoop initE condE bodyE =>
      match evalDTM fuel env initE with
      | none => none
      | some (s0, si) =>
          if _h1 : si + 1 ≤ fuel then
            match evalWhile (fuel - (si + 1)) env s0 condE bodyE with
            | none => none
            | some (sf, sw) =>
                if si + sw + 1 ≤ fuel then some (sf, si + sw + 1) else none
          else none
  | .budgetLoop budE initE condE bodyE =>
      match evalDTM fuel env budE with
      | none => none
      | some (vb, sb) =>
          if _h1 : sb ≤ fuel then
            match evalDTM (fuel - sb) env initE with
            | none => none
            | some (s0, si) =>
                let B := vb.toNat
                if _h2 : sb + si + B + 1 ≤ fuel then
                  let sf := evalBudgetLoop B env s0 condE bodyE
                  some (sf, sb + si + B + 1)
                else none
          else none
  | .clockExec budE argE body =>
      match evalDTM fuel env budE with
      | none => none
      | some (vb, sb) =>
          if _h1 : sb ≤ fuel then
            match evalDTM (fuel - sb) env argE with
            | none => none
            | some (va, sa) =>
                let B := vb.toNat
                if _h2 : sb + sa + B + 1 ≤ fuel then
                  match evalDTM B [va] body with
                  | some (vr, _) => some (.pair (.nat 1) vr, sb + sa + B + 1)
                  | none => some (.pair (.nat 0) (.nat 0), sb + sa + B + 1)
                else none
          else none
  | .simUniversal codeE argE budE =>
      match evalDTM fuel env codeE with
      | none => none
      | some (vc, sc) =>
          if _h1 : sc ≤ fuel then
            match evalDTM (fuel - sc) env argE with
            | none => none
            | some (va, sa) =>
                if _h2 : sc + sa ≤ fuel then
                  match evalDTM (fuel - (sc + sa)) env budE with
                  | none => none
                  | some (vb, sb) =>
                      let M := decodeProg vc.toNat
                      let bud := vb.toNat
                      let ovh := hsSimCost (progSize M) bud
                      if _h3 : sc + sa + sb + ovh ≤ fuel then
                        have _ : bud < ovh := bud_lt_hsSimCost (progSize M) bud
                        match evalDTM bud [va] M with
                        | some (vr, _) => some (.pair (.nat 1) vr, sc + sa + sb + ovh)
                        | none => some (.pair (.nat 0) (.nat 0), sc + sa + sb + ovh)
                      else none
                else none
          else none
termination_by (fuel, sizeOf p + 1)
decreasing_by
  all_goals
    simp_wf
    first
    | exact Prod.Lex.left _ _ (by omega)
    | exact lex_of_le_lt (by omega) (by omega)

/-- Clocked evaluator for a general `while` loop, failing with `none` if `fuel` expires. -/
def evalWhile (fuel : Nat) (env : List Val) (state : Val) (condE bodyE : DTMProg) :
    Option (Val × Nat) :=
  if _h0 : 1 ≤ fuel then
    match evalDTM (fuel - 1) (state :: env) condE with
    | none => none
    | some (vc, sc) =>
        if !vc.toBool then
          if sc + 1 ≤ fuel then some (state, sc + 1) else none
        else
          if _h1 : sc + 1 ≤ fuel then
            match evalDTM (fuel - (sc + 1)) (state :: env) bodyE with
            | none => none
            | some (s', sb) =>
                if _h2 : sc + sb + 1 ≤ fuel then
                  match evalWhile (fuel - (sc + sb + 1)) env s' condE bodyE with
                  | none => none
                  | some (sf, sr) =>
                      if sc + sb + sr + 1 ≤ fuel then some (sf, sc + sb + sr + 1) else none
                else none
          else none
  else none
termination_by (fuel, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    omega

/-- Step-budgeted `while` loop returning the last completed state when inner budget `rem` runs
out (never aborting the enclosing computation). -/
def evalBudgetLoop (rem : Nat) (env : List Val) (state : Val) (condE bodyE : DTMProg) : Val :=
  if _h0 : 1 ≤ rem then
    match evalDTM (rem - 1) (state :: env) condE with
    | none => state
    | some (vc, sc) =>
        if !vc.toBool then
          state
        else
          if _h1 : sc + 1 ≤ rem then
            match evalDTM (rem - (sc + 1)) (state :: env) bodyE with
            | none => state
            | some (s', sb) =>
                if _h2 : sc + sb + 1 ≤ rem then
                  evalBudgetLoop (rem - (sc + sb + 1)) env s' condE bodyE
                else state
          else state
  else state
termination_by (rem, 0)
decreasing_by
  all_goals
    apply Prod.Lex.left
    omega

end

/-- Every halting `evalDTM` evaluation satisfies `steps ≤ fuel`, and every halting `evalWhile`
evaluation satisfies `steps ≤ fuel`. -/
theorem evalDTM_evalWhile_steps_le (fuel : Nat) :
    (∀ env p v s, evalDTM fuel env p = some (v, s) → s ≤ fuel) ∧
    (∀ env st c b v s, evalWhile fuel env st c b = some (v, s) → s ≤ fuel) := by
  constructor
  · intro env p v s h
    cases p with
    | var idx => simp only [evalDTM] at h; split at h <;> simp_all
    | const val => simp only [evalDTM] at h; split at h <;> simp_all
    | uop op e =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env e with
        | none => simp [h1] at h
        | some r1 => rcases r1 with ⟨v1, s1⟩; simp [h1] at h; omega
    | bop op e₁ e₂ =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env e₁ with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨v1, s1⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - s1) env e₂ with
            | none => simp [h2] at h
            | some r2 => rcases r2 with ⟨v2, s2⟩; simp [h2] at h; omega
    | ite c t f =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env c with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨vc, sc⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - (sc + 1)) env (if vc.toBool then t else f) with
            | none => simp [h2] at h
            | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
    | letE v' b =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env v' with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨vv, sv⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - (sv + 1)) (vv :: env) b with
            | none => simp [h2] at h
            | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
    | withInput a b =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env a with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨va, sa⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - (sa + 1)) [va] b with
            | none => simp [h2] at h
            | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
    | whileLoop i c b =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env i with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨s0, si⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalWhile (fuel - (si + 1)) env s0 c b with
            | none => simp [h2] at h
            | some r2 => rcases r2 with ⟨sf, sw⟩; simp [h2] at h; omega
    | budgetLoop u i c b =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env u with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨vb, sb⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - sb) env i with
            | none => simp [h2] at h
            | some r2 =>
                rcases r2 with ⟨s0, si⟩; simp only [h2] at h
                split at h
                · simp_all; omega
                · simp_all
    | clockExec u a b =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env u with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨vb, sb⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - sb) env a with
            | none => simp [h2] at h
            | some r2 =>
                rcases r2 with ⟨va, sa⟩; simp [h2] at h; rcases h with ⟨hle, h⟩
                cases h3 : evalDTM vb.toNat [va] b with
                | none => simp [h3] at h; omega
                | some r3 => rcases r3 with ⟨vr, sr⟩; simp [h3] at h; omega
    | simUniversal c a u =>
        simp only [evalDTM] at h
        cases h1 : evalDTM fuel env c with
        | none => simp [h1] at h
        | some r1 =>
            rcases r1 with ⟨vc, sc⟩; simp [h1] at h; rcases h with ⟨_, h⟩
            cases h2 : evalDTM (fuel - sc) env a with
            | none => simp [h2] at h
            | some r2 =>
                rcases r2 with ⟨va, sa⟩; simp [h2] at h; rcases h with ⟨_, h⟩
                cases h3 : evalDTM (fuel - (sc + sa)) env u with
                | none => simp [h3] at h
                | some r3 =>
                    rcases r3 with ⟨vb, sb⟩; simp [h3] at h; rcases h with ⟨hle, h⟩
                    cases h4 : evalDTM vb.toNat [va] (decodeProg vc.toNat) with
                    | none => simp [h4] at h; omega
                    | some r4 => rcases r4 with ⟨vr, sr⟩; simp [h4] at h; omega
  · intro env st c b v s h
    rw [evalWhile] at h
    split at h
    · cases h1 : evalDTM (fuel - 1) (st :: env) c with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vc, sc⟩
          simp only [h1] at h
          by_cases hvc : vc.toBool = false
          · simp [hvc] at h; omega
          · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · cases h2 : evalDTM (fuel - (sc + 1)) (st :: env) b with
              | none => simp [h2] at h
              | some r2 =>
                  rcases r2 with ⟨s', sb⟩
                  simp only [h2] at h
                  split at h
                  · cases h3 : evalWhile (fuel - (sc + sb + 1)) env s' c b with
                    | none => simp [h3] at h
                    | some r3 => rcases r3 with ⟨sf, sr⟩; simp [h3] at h; omega
                  · simp at h
            · simp at h
    · simp at h

/-- Step count bound for `evalDTM`. -/
theorem evalDTM_steps_le {fuel : Nat} {env : List Val} {p : DTMProg} {v : Val} {s : Nat}
    (h : evalDTM fuel env p = some (v, s)) : s ≤ fuel :=
  (evalDTM_evalWhile_steps_le fuel).1 env p v s h

/-- Step count bound for `evalWhile`. -/
theorem evalWhile_steps_le {fuel : Nat} {env : List Val} {st : Val} {c b : DTMProg}
    {v : Val} {s : Nat} (h : evalWhile fuel env st c b = some (v, s)) : s ≤ fuel :=
  (evalDTM_evalWhile_steps_le fuel).2 env st c b v s h

/-- Every halting `evalDTM` evaluation takes at least `1` step. -/
theorem evalDTM_steps_pos {fuel : Nat} {env : List Val} {p : DTMProg} {v : Val} {s : Nat}
    (h : evalDTM fuel env p = some (v, s)) : 1 ≤ s := by
  cases p with
  | var idx => simp only [evalDTM] at h; split at h <;> simp_all
  | const val => simp only [evalDTM] at h; split at h <;> simp_all
  | uop op e =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env e with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨v1, s1⟩; simp [h1] at h
          have := uopCost_pos op v1; omega
  | bop op e₁ e₂ =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env e₁ with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨v1, s1⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - s1) env e₂ with
          | none => simp [h2] at h
          | some r2 =>
              rcases r2 with ⟨v2, s2⟩; simp [h2] at h
              have := bopCost_pos op v1 v2; omega
  | ite c t f =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env c with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vc, sc⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - (sc + 1)) env (if vc.toBool then t else f) with
          | none => simp [h2] at h
          | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
  | letE v' b =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env v' with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vv, sv⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - (sv + 1)) (vv :: env) b with
          | none => simp [h2] at h
          | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
  | withInput a b =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env a with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨va, sa⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - (sa + 1)) [va] b with
          | none => simp [h2] at h
          | some r2 => rcases r2 with ⟨vb, sb⟩; simp [h2] at h; omega
  | whileLoop i c b =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env i with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨s0, si⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalWhile (fuel - (si + 1)) env s0 c b with
          | none => simp [h2] at h
          | some r2 => rcases r2 with ⟨sf, sw⟩; simp [h2] at h; omega
  | budgetLoop u i c b =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env u with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vb, sb⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - sb) env i with
          | none => simp [h2] at h
          | some r2 => rcases r2 with ⟨s0, si⟩; simp [h2] at h; omega
  | clockExec u a b =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env u with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vb, sb⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - sb) env a with
          | none => simp [h2] at h
          | some r2 =>
              rcases r2 with ⟨va, sa⟩; simp [h2] at h; rcases h with ⟨_, h⟩
              cases h3 : evalDTM vb.toNat [va] b with
              | none => simp [h3] at h; omega
              | some r3 => rcases r3 with ⟨vr, sr⟩; simp [h3] at h; omega
  | simUniversal c a u =>
      simp only [evalDTM] at h
      cases h1 : evalDTM fuel env c with
      | none => simp [h1] at h
      | some r1 =>
          rcases r1 with ⟨vc, sc⟩; simp [h1] at h; rcases h with ⟨_, h⟩
          cases h2 : evalDTM (fuel - sc) env a with
          | none => simp [h2] at h
          | some r2 =>
              rcases r2 with ⟨va, sa⟩; simp [h2] at h; rcases h with ⟨_, h⟩
              cases h3 : evalDTM (fuel - (sc + sa)) env u with
              | none => simp [h3] at h
              | some r3 =>
                  rcases r3 with ⟨vb, sb⟩; simp [h3] at h; rcases h with ⟨_, h⟩
                  have := bud_lt_hsSimCost (progSize (decodeProg vc.toNat)) vb.toNat
                  cases h4 : evalDTM vb.toNat [va] (decodeProg vc.toNat) with
                  | none => simp [h4] at h; omega
                  | some r4 => rcases r4 with ⟨vr, sr⟩; simp [h4] at h; omega

/-- Joint fuel-monotonicity and exact-step sufficiency for `evalDTM` and `evalWhile`, proved by
outer strong induction on `fuel` and inner structural induction on `p : DTMProg`. -/
theorem evalDTM_evalWhile_exact_fuel (fuel : Nat) :
    (∀ (c b : DTMProg) env st v s, evalWhile fuel env st c b = some (v, s) →
      ∀ f', s ≤ f' → evalWhile f' env st c b = some (v, s)) ∧
    (∀ (p : DTMProg) env v s, evalDTM fuel env p = some (v, s) →
      ∀ f', s ≤ f' → evalDTM f' env p = some (v, s)) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      have ihWhile : ∀ {f}, f < fuel →
          ∀ {c b env st v s}, evalWhile f env st c b = some (v, s) →
            ∀ f', s ≤ f' → evalWhile f' env st c b = some (v, s) :=
        fun hf c b env st v s h f' hf' => (ih _ hf).1 c b env st v s h f' hf'
      have ihDTM : ∀ {f}, f < fuel →
          ∀ {p env v s}, evalDTM f env p = some (v, s) →
            ∀ f', s ≤ f' → evalDTM f' env p = some (v, s) :=
        fun hf p env v s h f' hf' => (ih _ hf).2 p env v s h f' hf'
      constructor
      · intro c b env st v s h f' hf'
        rw [evalWhile] at h ⊢
        split at h
        · rename_i h0
          cases h1 : evalDTM (fuel - 1) (st :: env) c with
          | none => simp [h1] at h
          | some rc =>
              rcases rc with ⟨vc, sc⟩
              simp only [h1] at h
              by_cases hvc : vc.toBool = false
              · simp only [hvc, Bool.not_false, ↓reduceIte] at h
                split at h
                · rcases h with ⟨rfl, rfl⟩
                  have h1f : 1 ≤ f' := by omega
                  have hc : evalDTM (f' - 1) (st :: env) c = some (vc, sc) :=
                    ihDTM (by omega) h1 (f' - 1) (by omega)
                  simp only [h1f, ↓reduceDIte, hc, hvc, Bool.not_false, ↓reduceIte, hf']
                · simp at h
              · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
                split at h
                · rename_i hsc1
                  cases h2 : evalDTM (fuel - (sc + 1)) (st :: env) b with
                  | none => simp [h2] at h
                  | some rb =>
                      rcases rb with ⟨s', sb⟩
                      simp only [h2] at h
                      split at h
                      · rename_i hscb
                        cases h3 : evalWhile (fuel - (sc + sb + 1)) env s' c b with
                        | none => simp [h3] at h
                        | some rr =>
                            rcases rr with ⟨sf, sr⟩
                            simp only [h3] at h
                            split at h
                            · rcases h with ⟨rfl, rfl⟩
                              have h1f : 1 ≤ f' := by omega
                              have hc := ihDTM (by omega) h1 (f' - 1) (by omega)
                              have hsc1' : sc + 1 ≤ f' := by omega
                              have hb := ihDTM (by omega) h2 (f' - (sc + 1)) (by omega)
                              have hscb' : sc + sb + 1 ≤ f' := by omega
                              have hr := ihWhile (by omega) h3 (f' - (sc + sb + 1)) (by omega)
                              simp only [h1f, ↓reduceDIte, hc, hvc, Bool.not_true,
                                Bool.false_eq_true, ↓reduceIte, hsc1', hb, hscb', hr, hf']
                            · simp at h
                      · simp at h
                · simp at h
        · simp at h
      · intro p
        induction p with
        | var idx =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            split at h <;> simp_all
        | const val =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            split at h <;> simp_all
        | uop op e ihe =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env e with
            | none => simp [h1] at h
            | some r1 =>
                rcases r1 with ⟨v1, s1⟩
                simp only [h1] at h
                split at h
                · rcases h with ⟨rfl, rfl⟩
                  have he := ihe env v1 s1 h1 f' (by omega)
                  simp only [he, hf', ↓reduceIte]
                · simp at h
        | bop op e₁ e₂ ih₁ _ih₂ =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env e₁ with
            | none => simp [h1] at h
            | some r1 =>
                rcases r1 with ⟨v1, s1⟩
                have hs1pos := evalDTM_steps_pos h1
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - s1) env e₂ with
                  | none => simp [h2] at h
                  | some r2 =>
                      rcases r2 with ⟨v2, s2⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have he1 := ih₁ env v1 s1 h1 f' (by omega)
                        have hs1f : s1 ≤ f' := by omega
                        have he2 := ihDTM (by omega) h2 (f' - s1) (by omega)
                        simp only [he1, hs1f, ↓reduceDIte, he2, hf', ↓reduceIte]
                      · simp at h
                · simp at h
        | ite c t f ihc _iht _ihf =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env c with
            | none => simp [h1] at h
            | some rc =>
                rcases rc with ⟨vc, sc⟩
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - (sc + 1)) env (if vc.toBool then t else f) with
                  | none => simp [h2] at h
                  | some rb =>
                      rcases rb with ⟨vb, sb⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have hc := ihc env vc sc h1 f' (by omega)
                        have hsc : sc + 1 ≤ f' := by omega
                        have hb := ihDTM (by omega) h2 (f' - (sc + 1)) (by omega)
                        simp only [hc, hsc, ↓reduceDIte, hb, hf', ↓reduceIte]
                      · simp at h
                · simp at h
        | letE ve body ihv _ihb =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env ve with
            | none => simp [h1] at h
            | some rv =>
                rcases rv with ⟨vv, sv⟩
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - (sv + 1)) (vv :: env) body with
                  | none => simp [h2] at h
                  | some rb =>
                      rcases rb with ⟨vb, sb⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have hv := ihv env vv sv h1 f' (by omega)
                        have hsv : sv + 1 ≤ f' := by omega
                        have hb := ihDTM (by omega) h2 (f' - (sv + 1)) (by omega)
                        simp only [hv, hsv, ↓reduceDIte, hb, hf', ↓reduceIte]
                      · simp at h
                · simp at h
        | withInput argE body iha _ihb =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env argE with
            | none => simp [h1] at h
            | some ra =>
                rcases ra with ⟨va, sa⟩
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - (sa + 1)) [va] body with
                  | none => simp [h2] at h
                  | some rb =>
                      rcases rb with ⟨vb, sb⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have ha := iha env va sa h1 f' (by omega)
                        have hsa : sa + 1 ≤ f' := by omega
                        have hb := ihDTM (by omega) h2 (f' - (sa + 1)) (by omega)
                        simp only [ha, hsa, ↓reduceDIte, hb, hf', ↓reduceIte]
                      · simp at h
                · simp at h
        | whileLoop initE condE bodyE ihi _ihc _ihb =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env initE with
            | none => simp [h1] at h
            | some ri =>
                rcases ri with ⟨s0, si⟩
                simp only [h1] at h
                split at h
                · cases h2 : evalWhile (fuel - (si + 1)) env s0 condE bodyE with
                  | none => simp [h2] at h
                  | some rw0 =>
                      rcases rw0 with ⟨sf, sw⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have hi := ihi env s0 si h1 f' (by omega)
                        have hsi : si + 1 ≤ f' := by omega
                        have hw := ihWhile (by omega) h2 (f' - (si + 1)) (by omega)
                        simp only [hi, hsi, ↓reduceDIte, hw, hf', ↓reduceIte]
                      · simp at h
                · simp at h
        | budgetLoop budE initE condE bodyE ihu _ihi _ihc _ihb =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env budE with
            | none => simp [h1] at h
            | some rb =>
                rcases rb with ⟨vb, sb⟩
                have hsbpos := evalDTM_steps_pos h1
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - sb) env initE with
                  | none => simp [h2] at h
                  | some ri =>
                      rcases ri with ⟨s0, si⟩
                      simp only [h2] at h
                      split at h
                      · rcases h with ⟨rfl, rfl⟩
                        have hb := ihu env vb sb h1 f' (by omega)
                        have hsb : sb ≤ f' := by omega
                        have hi := ihDTM (by omega) h2 (f' - sb) (by omega)
                        simp only [hb, hsb, ↓reduceDIte, hi, hf']
                      · simp at h
                · simp at h
        | clockExec budE argE body ihu _iha _ihb =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env budE with
            | none => simp [h1] at h
            | some rb =>
                rcases rb with ⟨vb, sb⟩
                have hsbpos := evalDTM_steps_pos h1
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - sb) env argE with
                  | none => simp [h2] at h
                  | some ra =>
                      rcases ra with ⟨va, sa⟩
                      simp only [h2] at h
                      split at h
                      · have hs_eq : s = sb + sa + vb.toNat + 1 := by
                          cases h3 : evalDTM vb.toNat [va] body <;> simp_all
                        have hb := ihu env vb sb h1 f' (by omega)
                        have hsb : sb ≤ f' := by omega
                        have ha := ihDTM (by omega) h2 (f' - sb) (by omega)
                        have hbud : sb + sa + vb.toNat + 1 ≤ f' := by omega
                        simp only [hb, hsb, ↓reduceDIte, ha, hbud]
                        cases h3 : evalDTM vb.toNat [va] body <;> simp_all
                      · simp at h
                · simp at h
        | simUniversal codeE argE budE ihc _iha _ihu =>
            intro env v s h f' hf'
            simp only [evalDTM] at h ⊢
            cases h1 : evalDTM fuel env codeE with
            | none => simp [h1] at h
            | some rc =>
                rcases rc with ⟨vc, sc⟩
                have hscpos := evalDTM_steps_pos h1
                simp only [h1] at h
                split at h
                · cases h2 : evalDTM (fuel - sc) env argE with
                  | none => simp [h2] at h
                  | some ra =>
                      rcases ra with ⟨va, sa⟩
                      simp only [h2] at h
                      split at h
                      · cases h3 : evalDTM (fuel - (sc + sa)) env budE with
                        | none => simp [h3] at h
                        | some rb =>
                            rcases rb with ⟨vb, sb⟩
                            simp only [h3] at h
                            split at h
                            · have hs_eq : s = sc + sa + sb +
                                  hsSimCost (progSize (decodeProg vc.toNat)) vb.toNat := by
                                cases h4 : evalDTM vb.toNat [va] (decodeProg vc.toNat) <;>
                                  simp_all
                              have hc := ihc env vc sc h1 f' (by omega)
                              have hsc : sc ≤ f' := by omega
                              have ha := ihDTM (by omega) h2 (f' - sc) (by omega)
                              have hsca : sc + sa ≤ f' := by omega
                              have hb := ihDTM (by omega) h3 (f' - (sc + sa)) (by omega)
                              have hov : sc + sa + sb +
                                  hsSimCost (progSize (decodeProg vc.toNat)) vb.toNat ≤ f' := by
                                omega
                              simp only [hc, hsc, ↓reduceDIte, ha, hsca, hb, hov]
                              cases h4 : evalDTM vb.toNat [va] (decodeProg vc.toNat) <;>
                                simp_all
                            · simp at h
                      · simp at h
                · simp at h

/-- Exact-step sufficiency for `evalDTM`: any fuel `f' ≥ s` produces the identical result. -/
theorem evalDTM_of_steps_le {fuel f' : Nat} {env : List Val} {p : DTMProg} {v : Val} {s : Nat}
    (h : evalDTM fuel env p = some (v, s)) (hf' : s ≤ f') :
    evalDTM f' env p = some (v, s) :=
  (evalDTM_evalWhile_exact_fuel fuel).2 p env v s h f' hf'

/-- Fuel monotonicity for `evalDTM`. -/
theorem evalDTM_mono {fuel₁ fuel₂ : Nat} {env : List Val} {p : DTMProg} {v : Val} {s : Nat}
    (h : evalDTM fuel₁ env p = some (v, s)) (hle : fuel₁ ≤ fuel₂) :
    evalDTM fuel₂ env p = some (v, s) :=
  evalDTM_of_steps_le h (le_trans (evalDTM_steps_le h) hle)

/-- Uniqueness of halting `evalDTM` outputs and step counts across arbitrary fuel budgets. -/
theorem evalDTM_unique {f₁ f₂ : Nat} {env : List Val} {p : DTMProg} {v₁ v₂ : Val} {s₁ s₂ : Nat}
    (h₁ : evalDTM f₁ env p = some (v₁, s₁)) (h₂ : evalDTM f₂ env p = some (v₂, s₂)) :
    v₁ = v₂ ∧ s₁ = s₂ := by
  have hm₁ := evalDTM_mono h₁ (le_max_left f₁ f₂)
  have hm₂ := evalDTM_mono h₂ (le_max_right f₁ f₂)
  rw [hm₁] at hm₂
  rcases Option.some.inj hm₂ with hpair
  exact Prod.mk.inj hpair

/-- Compositional evaluation lemma for `.var`. -/
theorem evalDTM_var {f idx : Nat} {env : List Val} (hf : 1 ≤ f) :
    evalDTM f env (.var idx) = some (env.getD idx (.nat 0), 1) := by
  simp [evalDTM, hf]

/-- Compositional evaluation lemma for `.const`. -/
theorem evalDTM_const {f : Nat} {v : Val} {env : List Val} (hf : 1 ≤ f) :
    evalDTM f env (.const v) = some (v, 1) := by
  simp [evalDTM, hf]

/-- Compositional evaluation lemma for `.uop`. -/
theorem evalDTM_uop {f : Nat} {op : UOp} {e : DTMProg} {v : Val} {s : Nat} {env : List Val}
    (he : evalDTM f env e = some (v, s)) (hf : s + uopCost op v ≤ f) :
    evalDTM f env (.uop op e) = some (evalUOp op v, s + uopCost op v) := by
  simp [evalDTM, he, hf]

/-- Compositional evaluation lemma for `.bop`. -/
theorem evalDTM_bop {f : Nat} {op : BOp} {e₁ e₂ : DTMProg} {v₁ v₂ : Val} {s₁ s₂ : Nat}
    {env : List Val} (h1 : evalDTM f env e₁ = some (v₁, s₁))
    (h2 : evalDTM (f - s₁) env e₂ = some (v₂, s₂))
    (hf : s₁ + s₂ + bopCost op v₁ v₂ ≤ f) :
    evalDTM f env (.bop op e₁ e₂) = some (evalBOp op v₁ v₂, s₁ + s₂ + bopCost op v₁ v₂) := by
  have hs1 : s₁ ≤ f := evalDTM_steps_le h1
  simp [evalDTM, h1, hs1, h2, hf]

/-- Compositional evaluation lemma for `.ite` when the condition is truthy. -/
theorem evalDTM_ite_true {f : Nat} {c t f' : DTMProg} {vc vt : Val} {sc st : Nat}
    {env : List Val} (hc : evalDTM f env c = some (vc, sc)) (hvc : vc.toBool = true)
    (ht : evalDTM (f - (sc + 1)) env t = some (vt, st)) (hf : sc + st + 1 ≤ f) :
    evalDTM f env (.ite c t f') = some (vt, sc + st + 1) := by
  have hsc : sc + 1 ≤ f := by omega
  simp [evalDTM, hc, hsc, hvc, ht, hf]

/-- Compositional evaluation lemma for `.ite` when the condition is falsy. -/
theorem evalDTM_ite_false {f : Nat} {c t f' : DTMProg} {vc vf : Val} {sc sf : Nat}
    {env : List Val} (hc : evalDTM f env c = some (vc, sc)) (hvc : vc.toBool = false)
    (hfb : evalDTM (f - (sc + 1)) env f' = some (vf, sf)) (hf : sc + sf + 1 ≤ f) :
    evalDTM f env (.ite c t f') = some (vf, sc + sf + 1) := by
  have hsc : sc + 1 ≤ f := by omega
  simp [evalDTM, hc, hsc, hvc, hfb, hf]

/-- Compositional evaluation lemma for `.letE`. -/
theorem evalDTM_letE {f : Nat} {vE body : DTMProg} {vv vb : Val} {sv sb : Nat}
    {env : List Val} (hv : evalDTM f env vE = some (vv, sv))
    (hb : evalDTM (f - (sv + 1)) (vv :: env) body = some (vb, sb))
    (hf : sv + sb + 1 ≤ f) :
    evalDTM f env (.letE vE body) = some (vb, sv + sb + 1) := by
  have hsv : sv + 1 ≤ f := by omega
  simp [evalDTM, hv, hsv, hb, hf]

/-- Compositional evaluation lemma for `.withInput`. -/
theorem evalDTM_withInput {f : Nat} {argE body : DTMProg} {va vb : Val} {sa sb : Nat}
    {env : List Val} (ha : evalDTM f env argE = some (va, sa))
    (hb : evalDTM (f - (sa + 1)) [va] body = some (vb, sb))
    (hf : sa + sb + 1 ≤ f) :
    evalDTM f env (.withInput argE body) = some (vb, sa + sb + 1) := by
  have hsa : sa + 1 ≤ f := by omega
  simp [evalDTM, ha, hsa, hb, hf]

/-- Compositional evaluation lemma for `.whileLoop`. -/
theorem evalDTM_whileLoop {f : Nat} {initE condE bodyE : DTMProg} {s0 sf : Val} {si sw : Nat}
    {env : List Val} (hi : evalDTM f env initE = some (s0, si))
    (hw : evalWhile (f - (si + 1)) env s0 condE bodyE = some (sf, sw))
    (hf : si + sw + 1 ≤ f) :
    evalDTM f env (.whileLoop initE condE bodyE) = some (sf, si + sw + 1) := by
  have hsi : si + 1 ≤ f := by omega
  simp [evalDTM, hi, hsi, hw, hf]

/-- Compositional evaluation lemma for `.clockExec`. -/
theorem evalDTM_clockExec {f : Nat} {budE argE body : DTMProg} {vb va : Val} {sb sa : Nat}
    {env : List Val} (hb : evalDTM f env budE = some (vb, sb))
    (ha : evalDTM (f - sb) env argE = some (va, sa))
    (hf : sb + sa + vb.toNat + 1 ≤ f) :
    evalDTM f env (.clockExec budE argE body) =
      some (match evalDTM vb.toNat [va] body with
            | some (vr, _) => .pair (.nat 1) vr
            | none => .pair (.nat 0) (.nat 0), sb + sa + vb.toNat + 1) := by
  have hsb : sb ≤ f := evalDTM_steps_le hb
  simp only [evalDTM, hb, hsb, ↓reduceDIte, ha, hf]
  cases evalDTM vb.toNat [va] body <;> rfl

/-- Compositional evaluation lemma for `.budgetLoop`. -/
theorem evalDTM_budgetLoop {f : Nat} {budE initE condE bodyE : DTMProg} {vb s0 : Val}
    {sb si : Nat} {env : List Val} (hb : evalDTM f env budE = some (vb, sb))
    (hi : evalDTM (f - sb) env initE = some (s0, si))
    (hf : sb + si + vb.toNat + 1 ≤ f) :
    evalDTM f env (.budgetLoop budE initE condE bodyE) =
      some (evalBudgetLoop vb.toNat env s0 condE bodyE, sb + si + vb.toNat + 1) := by
  have hsb : sb ≤ f := evalDTM_steps_le hb
  simp only [evalDTM, hb, hsb, ↓reduceDIte, hi, hf]

/-- Compositional evaluation lemma for `.simUniversal`. -/
theorem evalDTM_simUniversal {f : Nat} {codeE argE budE : DTMProg} {vc va vb : Val}
    {sc sa sb : Nat} {env : List Val}
    (hc : evalDTM f env codeE = some (vc, sc))
    (ha : evalDTM (f - sc) env argE = some (va, sa))
    (hb : evalDTM (f - (sc + sa)) env budE = some (vb, sb))
    (hf : sc + sa + sb + hsSimCost (progSize (decodeProg vc.toNat)) vb.toNat ≤ f) :
    evalDTM f env (.simUniversal codeE argE budE) =
      some (match evalDTM vb.toNat [va] (decodeProg vc.toNat) with
            | some (vr, _) => .pair (.nat 1) vr
            | none => .pair (.nat 0) (.nat 0),
            sc + sa + sb + hsSimCost (progSize (decodeProg vc.toNat)) vb.toNat) := by
  have hsc : sc ≤ f := evalDTM_steps_le hc
  have hsca : sc + sa ≤ f := by omega
  simp only [evalDTM, hc, hsc, ↓reduceDIte, ha, hsca, hb, hf]
  cases evalDTM vb.toNat [va] (decodeProg vc.toNat) <;> rfl

/-- Unfolding lemma for `evalBudgetLoop` when the condition evaluates to `false`. -/
theorem evalBudgetLoop_stop {rem : Nat} {env : List Val} {st vc : Val} {sc : Nat}
    {condE bodyE : DTMProg} (h1 : 1 ≤ rem)
    (hc : evalDTM (rem - 1) (st :: env) condE = some (vc, sc)) (hvc : vc.toBool = false) :
    evalBudgetLoop rem env st condE bodyE = st := by
  rw [evalBudgetLoop]
  simp only [h1, ↓reduceDIte, hc, hvc, Bool.not_false, ↓reduceIte]

/-- Unfolding lemma for `evalBudgetLoop` when one iteration completes within `rem`. -/
theorem evalBudgetLoop_step {rem : Nat} {env : List Val} {st vc s' : Val} {sc sb : Nat}
    {condE bodyE : DTMProg} (hc : evalDTM (rem - 1) (st :: env) condE = some (vc, sc))
    (hvc : vc.toBool = true)
    (hb : evalDTM (rem - (sc + 1)) (st :: env) bodyE = some (s', sb))
    (hrem : sc + sb + 1 ≤ rem) :
    evalBudgetLoop rem env st condE bodyE =
      evalBudgetLoop (rem - (sc + sb + 1)) env s' condE bodyE := by
  have h1 : 1 ≤ rem := by omega
  have hsc : sc + 1 ≤ rem := by omega
  rw [evalBudgetLoop]
  simp only [h1, ↓reduceDIte, hc, hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc, hb, hrem]

/-- `evalBudgetLoop` returns the current state immediately when `rem = 0`. -/
theorem evalBudgetLoop_zero (env : List Val) (st : Val) (condE bodyE : DTMProg) :
    evalBudgetLoop 0 env st condE bodyE = st := by
  rw [evalBudgetLoop]; simp

/-- Clocked Boolean execution of `M : DTMProg` on binary word `x` with step clock `B`. -/
def runClocked (M : DTMProg) (x : Word) (B : Nat) : Option (Bool × Nat) :=
  (evalDTM B [Val.word x] M).map fun p => (p.1.toBool, p.2)

/-- Step bound for `runClocked`. -/
theorem runClocked_steps_le {M : DTMProg} {x : Word} {B : Nat} {b : Bool} {s : Nat}
    (h : runClocked M x B = some (b, s)) : s ≤ B := by
  unfold runClocked at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, s'⟩, hv, hpair⟩
  rcases Prod.mk.inj hpair with ⟨_, rfl⟩
  exact evalDTM_steps_le hv

/-- Fuel monotonicity for `runClocked`. -/
theorem runClocked_mono {M : DTMProg} {x : Word} {B₁ B₂ : Nat} {b : Bool} {s : Nat}
    (h : runClocked M x B₁ = some (b, s)) (hle : B₁ ≤ B₂) :
    runClocked M x B₂ = some (b, s) := by
  unfold runClocked at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, s'⟩, hv, hpair⟩
  rw [evalDTM_mono hv hle]
  simp [hpair]

/-- Exact characterization of timeout: `runClocked M x B = none` iff every halting execution of
`M` on `x` takes strictly more than `B` steps. -/
theorem runClocked_eq_none_iff (M : DTMProg) (x : Word) (B : Nat) :
    runClocked M x B = none ↔
      ∀ B' b s, runClocked M x B' = some (b, s) → B < s := by
  constructor
  · intro hnone B' b s hsome
    by_contra hle
    have hsB : s ≤ B := Nat.le_of_not_lt hle
    unfold runClocked at hsome hnone
    rcases Option.map_eq_some_iff.mp hsome with ⟨⟨v, s'⟩, hv, hpair⟩
    rcases Prod.mk.inj hpair with ⟨_, rfl⟩
    have hB := evalDTM_of_steps_le hv hsB
    rw [hB] at hnone
    simp at hnone
  · intro hgt
    cases h : runClocked M x B with
    | none => rfl
    | some p =>
        rcases p with ⟨b, s⟩
        have hsle := runClocked_steps_le h
        have hsgt := hgt B b s h
        omega

/-- `M` decides `L` within exact step bound `f : Nat → Nat`. -/
def DecidesWithin (M : DTMProg) (L : Lang) (f : Nat → Nat) : Prop :=
  ∀ x : Word, ∃ s : Nat, runClocked M x (f x.length) = some (L x, s)

/-- `M` is a total decider for `L` (halts on every input `x` with output `L x`). -/
def Decides (M : DTMProg) (L : Lang) : Prop :=
  ∀ x : Word, ∃ B s : Nat, runClocked M x B = some (L x, s)

/-- `L` is decidable by some total `DTMProg`. -/
def DecidableInDTM (L : Lang) : Prop :=
  ∃ M : DTMProg, Decides M L

/-- Every bounded-time decider is a total decider. -/
theorem DecidesWithin.toDecides {M : DTMProg} {L : Lang} {f : Nat → Nat}
    (h : DecidesWithin M L f) : Decides M L :=
  fun x => let ⟨s, hs⟩ := h x; ⟨f x.length, s, hs⟩

/-- Deterministic time class `DTIME(t)` over concrete `DTMProg` machines. -/
def InDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ M : DTMProg, ∃ c : Nat, DecidesWithin M L (fun n => c * t n + c)

/-- Every `InDTIME t` language is decidable. -/
theorem InDTIME.decidable {t : Nat → Nat} {L : Lang} (h : InDTIME t L) : DecidableInDTM L :=
  let ⟨M, _, hM⟩ := h; ⟨M, hM.toDecides⟩

/-- Monotonicity of `InDTIME` under linear-dominated time bounds. -/
theorem InDTIME.mono {t₁ t₂ : Nat → Nat} {L : Lang}
    (h : InDTIME t₁ L) (hdom : ∃ c₀ : Nat, ∀ n, t₁ n ≤ c₀ * t₂ n + c₀) :
    InDTIME t₂ L := by
  rcases h with ⟨M, c, hM⟩
  rcases hdom with ⟨c₀, hc₀⟩
  refine ⟨M, c * c₀ + c, fun x => ?_⟩
  rcases hM x with ⟨s, hs⟩
  refine ⟨s, runClocked_mono hs ?_⟩
  have := hc₀ x.length
  nlinarith

/-- Polynomial time class `P = ⋃_k DTIME((n + 2)^k)`. -/
def InP (L : Lang) : Prop :=
  ∃ k : Nat, InDTIME (fun n => (n + 2) ^ k) L

/-- Linear-exponential time class `E = ⋃_c DTIME(2^(c*n + c))`. -/
def InE (L : Lang) : Prop :=
  ∃ c : Nat, InDTIME (fun n => 2 ^ (c * n + c)) L

/-- Concrete time-constructibility witness for `t : Nat → Nat`: a `DTMProg` computing
`Val.nat (t |x|)` in at most `coeff * (t |x| + 1)` steps on every input word `x`. -/
structure TimeConstructible (t : Nat → Nat) where
  -- Program computing `t |x|` from `[Val.word x]`.
  prog : DTMProg
  -- Multiplicative step-bound constant (`≥ 1`).
  coeff : Nat
  -- Positivity of `coeff`.
  coeff_pos : 1 ≤ coeff
  -- Exact correctness and `O(t |x| + 1)` step bound.
  spec : ∀ x : Word, ∃ s ≤ coeff * (t x.length + 1),
    evalDTM (coeff * (t x.length + 1)) [Val.word x] prog = some (.nat (t x.length), s)

/-- `L` lies in `a.e.-DTIME(t)` if some total decider of `L` runs within `O(t)` on all sufficiently
large inputs. -/
def InAEDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ M : DTMProg, ∃ c N : Nat, Decides M L ∧
    ∀ x : Word, N ≤ x.length → ∃ s : Nat, runClocked M x (c * t x.length + c) = some (L x, s)

/-- Sound partial `DTIME(t)` decider for `L`: whenever `M` halts within `c * t(|x|) + c` steps,
its Boolean output agrees with `L x`. -/
def SoundPartialDecider (M : DTMProg) (L : Lang) (t : Nat → Nat) (c : Nat) : Prop :=
  ∀ x b s, runClocked M x (c * t x.length + c) = some (b, s) → b = L x

/-- `L` lies in `i.o.-DTIME(t)` if some sound partial `DTIME(t)` decider for `L` halts on
infinitely many inputs. -/
def InIODTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∃ M : DTMProg, ∃ c : Nat, SoundPartialDecider M L t c ∧
    IsInfiniteLang (fun x => (runClocked M x (c * t x.length + c)).isSome)

/-! ## Section 2b: Concrete `DTMProg` Combinators and Time-Constructible Bounds -/

/-- Constant Boolean program deciding `fun _ => b` in `1` step. -/
def constProg (b : Bool) : DTMProg := .const (Val.ofBool b)

/-- Every constant language lies in `InDTIME t` for any `t`. -/
theorem constLang_inDTIME (t : Nat → Nat) (b : Bool) : InDTIME t (fun _ => b) := by
  refine ⟨constProg b, 1, fun x => ⟨1, ?_⟩⟩
  simp [runClocked, constProg, evalDTM]

/-- Complementing program `¬ M`. -/
def complProg (M : DTMProg) : DTMProg := .uop .notBool M

/-- `InDTIME t` is closed under complementation for every `t`. -/
theorem InDTIME.compl {t : Nat → Nat} {L : Lang} (h : InDTIME t L) :
    InDTIME t (complLang L) := by
  rcases h with ⟨M, c, hM⟩
  refine ⟨complProg M, c + 1, fun x => ?_⟩
  rcases hM x with ⟨s, hs⟩
  unfold runClocked at hs ⊢
  rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, s'⟩, hv, hpair⟩
  rcases Prod.mk.inj hpair with ⟨hb, rfl⟩
  have hsle : s' ≤ c * t x.length + c := evalDTM_steps_le hv
  have hle : c * t x.length + c ≤ (c + 1) * t x.length + (c + 1) := by nlinarith
  have hv' := evalDTM_mono hv hle
  refine ⟨s' + 1, ?_⟩
  simp only [complProg, evalDTM, hv', uopCost, evalUOp]
  have hsum : s' + 1 ≤ (c + 1) * t x.length + (c + 1) := by nlinarith
  simp [hsum, complLang, hb]

/-- Linear-time `DTMProg` recognizing `1^+ = {x | x ≠ [] ∧ ∀ b ∈ x, b = true}`. -/
def allTrueNonEmptyProg : DTMProg :=
  .ite (.uop .wordIsNil (.var 0))
    (.const (.nat 0))
    (.uop .snd
      (.whileLoop
        (.bop .mkPair (.var 0) (.const (.nat 1)))
        (.ite (.uop .wordIsNil (.uop .fst (.var 0)))
          (.const (.nat 0))
          (.uop .snd (.var 0)))
        (.bop .mkPair
          (.uop .wordTail (.uop .fst (.var 0)))
          (.ite (.uop .wordHead (.uop .fst (.var 0)))
            (.const (.nat 1))
            (.const (.nat 0))))))

/-- Language `1^+` of all nonempty all-`true` words. -/
def allTrueNonEmptyLang : Lang :=
  fun x => !x.isEmpty && x.all id

/-- `allTrueNonEmptyLang` is infinite (contains `1^(n+1)` for every `n`). -/
theorem allTrueNonEmptyLang_infinite : IsInfiniteLang allTrueNonEmptyLang := by
  intro N
  refine ⟨List.replicate (N + 1) true, by simp, ?_⟩
  simp [allTrueNonEmptyLang]

/-- Helper loop evaluation with exact step bound `18 * w.length + 10` for `allTrueNonEmptyProg`. -/
private theorem allTrueNonEmpty_loop_exact (x w : Word) (ok : Bool) :
    ∃ (rem : Word) (s : Nat), s ≤ 18 * w.length + 10 ∧
      evalWhile (18 * w.length + 10) [Val.word x] (.pair (.word w) (Val.ofBool ok))
        (.ite (.uop .wordIsNil (.uop .fst (.var 0))) (.const (.nat 0)) (.uop .snd (.var 0)))
        (.bop .mkPair (.uop .wordTail (.uop .fst (.var 0)))
          (.ite (.uop .wordHead (.uop .fst (.var 0))) (.const (.nat 1)) (.const (.nat 0)))) =
      some (.pair (.word rem) (Val.ofBool (ok && w.all id)), s) := by
  induction w generalizing ok with
  | nil =>
      refine ⟨[], 6, by omega, ?_⟩
      rw [evalWhile]
      simp [evalDTM, evalUOp, uopCost, Val.ofBool, Val.toBool, Val.toWord]
  | cons b bs ih =>
      cases ok with
      | false =>
          refine ⟨b :: bs, 7, by simp, ?_⟩
          rw [evalWhile]
          simp [evalDTM, evalUOp, uopCost, Val.ofBool, Val.toBool, Val.toWord]
      | true =>
          rcases ih b with ⟨rem, s', hs', hloop⟩
          have hloop' := (evalDTM_evalWhile_exact_fuel (18 * bs.length + 10)).1 _ _ _ _ _ _
            hloop (18 * (bs.length + 1) + 10 - (6 + 9 + 1)) (by omega)
          refine ⟨rem, 6 + 9 + s' + 1, by simp; omega, ?_⟩
          rw [evalWhile]
          have hpos : 1 ≤ 18 * (bs.length + 1) + 10 := by omega
          simp only [List.length_cons, hpos, ↓reduceDIte]
          have hcond : evalDTM (18 * (bs.length + 1) + 10 - 1)
              [.pair (.word (b :: bs)) (Val.ofBool true), Val.word x]
              (.ite (.uop .wordIsNil (.uop .fst (.var 0)))
                (.const (.nat 0)) (.uop .snd (.var 0))) = some (.nat 1, 6) := by
            simp [evalDTM, evalUOp, uopCost, Val.ofBool, Val.toBool, Val.toWord]
          rw [hcond]
          have hsc : 6 + 1 ≤ 18 * (bs.length + 1) + 10 := by omega
          simp only [Val.toBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsc, ↓reduceDIte]
          have hbody : evalDTM (18 * (bs.length + 1) + 10 - (6 + 1))
              [.pair (.word (b :: bs)) (Val.ofBool true), Val.word x]
              (.bop .mkPair (.uop .wordTail (.uop .fst (.var 0)))
                (.ite (.uop .wordHead (.uop .fst (.var 0)))
                  (.const (.nat 1)) (.const (.nat 0)))) =
              some (.pair (.word bs) (Val.ofBool b), 9) := by
            have hL : evalDTM (18 * (bs.length + 1) + 10 - 7)
                [.pair (.word (b :: bs)) (Val.ofBool true), Val.word x]
                (.uop .wordTail (.uop .fst (.var 0))) = some (.word bs, 3) :=
              evalDTM_uop (evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega))
                (by dsimp [uopCost]; omega)
            have hH : evalDTM (18 * (bs.length + 1) + 10 - 7 - 3)
                [.pair (.word (b :: bs)) (Val.ofBool true), Val.word x]
                (.uop .wordHead (.uop .fst (.var 0))) = some (Val.ofBool b, 3) :=
              evalDTM_uop (evalDTM_uop (evalDTM_var (by omega)) (by dsimp [uopCost]; omega))
                (by dsimp [uopCost]; omega)
            have hR : evalDTM (18 * (bs.length + 1) + 10 - 7 - 3)
                [.pair (.word (b :: bs)) (Val.ofBool true), Val.word x]
                (.ite (.uop .wordHead (.uop .fst (.var 0)))
                  (.const (.nat 1)) (.const (.nat 0))) = some (Val.ofBool b, 5) := by
              cases b with
              | true => exact evalDTM_ite_true hH rfl (evalDTM_const (by omega)) (by omega)
              | false => exact evalDTM_ite_false hH rfl (evalDTM_const (by omega)) (by omega)
            exact evalDTM_bop hL hR (by dsimp [bopCost]; omega)
          rw [hbody]
          have hscb : 6 + 9 + 1 ≤ 18 * (bs.length + 1) + 10 := by omega
          simp only [hscb, ↓reduceDIte, hloop']
          have hsum : 6 + 9 + s' + 1 ≤ 18 * (bs.length + 1) + 10 := by omega
          simp [hsum, List.all_cons]

/-- `1^+` is decided in linear time `InDTIME (fun n => n + 1)`. -/
theorem allTrueNonEmptyLang_inDTIME_linear :
    InDTIME (fun n => n + 1) allTrueNonEmptyLang := by
  refine ⟨allTrueNonEmptyProg, 20, fun x => ?_⟩
  cases x with
  | nil =>
      refine ⟨4, ?_⟩
      simp [runClocked, allTrueNonEmptyProg, allTrueNonEmptyLang, evalDTM, evalUOp, uopCost,
        Val.toWord, Val.ofBool, Val.toBool]
  | cons b bs =>
      rcases allTrueNonEmpty_loop_exact (b :: bs) (b :: bs) true with ⟨rem, s, hs, hloop⟩
      set F := 20 * (bs.length + 1 + 1) + 20
      have hloop' := (evalDTM_evalWhile_exact_fuel (18 * (b :: bs).length + 10)).1 _ _ _ _ _ _
        hloop (F - (2 + 1) - (3 + 1)) (by simp [F] at hs ⊢; omega)
      refine ⟨2 + (3 + s + 1 + 1) + 1, ?_⟩
      unfold runClocked allTrueNonEmptyProg allTrueNonEmptyLang
      have hc : evalDTM F [Val.word (b :: bs)] (.uop .wordIsNil (.var 0)) =
          some (Val.ofBool false, 2) := by
        simp [evalDTM, evalUOp, uopCost, Val.toWord, Val.ofBool, F]
      have h2 : 2 + 1 ≤ F := by dsimp [F]; omega
      have hinit : evalDTM (F - (2 + 1)) [Val.word (b :: bs)]
          (.bop .mkPair (.var 0) (.const (.nat 1))) =
          some (.pair (.word (b :: bs)) (Val.ofBool true), 3) := by
        simp [evalDTM, evalBOp, bopCost, Val.ofBool, F]
      have hwl : evalDTM (F - (2 + 1)) [Val.word (b :: bs)]
          (.whileLoop (.bop .mkPair (.var 0) (.const (.nat 1)))
            (.ite (.uop .wordIsNil (.uop .fst (.var 0))) (.const (.nat 0)) (.uop .snd (.var 0)))
            (.bop .mkPair (.uop .wordTail (.uop .fst (.var 0)))
              (.ite (.uop .wordHead (.uop .fst (.var 0))) (.const (.nat 1)) (.const (.nat 0))))) =
          some (.pair (.word rem) (Val.ofBool (true && (b :: bs).all id)), 3 + s + 1) := by
        have h3 : 3 + 1 ≤ F - (2 + 1) := by dsimp [F]; omega
        have hsum : 3 + s + 1 ≤ F - (2 + 1) := by simp [F] at hs ⊢; omega
        simp only [evalDTM, hinit, h3, ↓reduceDIte, hloop', hsum, ↓reduceIte]
      have hsnd : evalDTM (F - (2 + 1)) [Val.word (b :: bs)]
          (.uop .snd
            (.whileLoop (.bop .mkPair (.var 0) (.const (.nat 1)))
              (.ite (.uop .wordIsNil (.uop .fst (.var 0))) (.const (.nat 0)) (.uop .snd (.var 0)))
              (.bop .mkPair (.uop .wordTail (.uop .fst (.var 0)))
                (.ite (.uop .wordHead (.uop .fst (.var 0)))
                  (.const (.nat 1)) (.const (.nat 0)))))) =
          some (Val.ofBool (true && (b :: bs).all id), 3 + s + 1 + 1) := by
        have hsum : 3 + s + 1 + 1 ≤ F - (2 + 1) := by simp [F] at hs ⊢; omega
        simp only [evalDTM, hwl, uopCost, evalUOp, hsum, ↓reduceIte]
      have htot : 2 + (3 + s + 1 + 1) + 1 ≤ F := by simp [F] at hs ⊢; omega
      change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM F [Val.word (b :: bs)] _) = _
      simp only [evalDTM, hc, h2, ↓reduceDIte, Val.toBool_ofBool, Bool.false_eq_true, ↓reduceIte,
        hsnd, htot, Option.map_some, List.isEmpty_cons, Bool.not_false, Bool.true_and]

/-- Finite-exception patching combinator: checks whether `var 0` matches any `(w, b)` in `ex`,
returning `b`, and otherwise runs `M`. -/
def patchFiniteProg (M : DTMProg) : List (Word × Bool) → DTMProg
  | [] => M
  | (w, b) :: rest =>
      .ite (.bop .eqWord (.var 0) (.const (.word w)))
        (.const (Val.ofBool b))
        (patchFiniteProg M rest)

/-- Exact evaluation and step overhead of `patchFiniteProg`. -/
theorem patchFiniteProg_spec (M : DTMProg) (L : Lang) (f : Nat → Nat) (hM : DecidesWithin M L f) :
    ∀ (ex : List (Word × Bool)),
      ∃ K : Nat, ∀ x : Word,
        ∃ s : Nat,
          runClocked (patchFiniteProg M ex) x (f x.length + K * (x.length + 1)) =
            some ((match ex.find? (fun p => p.1 == x) with
                   | some p => p.2
                   | none => L x), s) := by
  intro ex
  induction ex with
  | nil =>
      refine ⟨0, fun x => ?_⟩
      simpa [patchFiniteProg] using hM x
  | cons p rest ih =>
      rcases p with ⟨w, b⟩
      rcases ih with ⟨K, hK⟩
      refine ⟨K + w.length + 10, fun x => ?_⟩
      set B := f x.length + (K + w.length + 10) * (x.length + 1)
      have heq : evalDTM B [Val.word x] (.bop .eqWord (.var 0) (.const (.word w))) =
          some (Val.ofBool (x == w), x.length + w.length + 3) := by
        have h1 : 1 ≤ B := by dsimp [B]; nlinarith
        have hB2 : 2 ≤ B := by dsimp [B]; nlinarith
        have h2 : 1 ≤ B - 1 := by omega
        have h3 : 1 + 1 + (x.length + w.length + 1) ≤ B := by dsimp [B]; nlinarith
        have hv0 : evalDTM B [Val.word x] (.var 0) = some (.word x, 1) := evalDTM_var h1
        have hcw : evalDTM (B - 1) [Val.word x] (.const (.word w)) = some (.word w, 1) :=
          evalDTM_const h2
        have hb := evalDTM_bop (op := .eqWord) hv0 hcw (by simpa [bopCost, Val.toWord] using h3)
        simpa [evalBOp, bopCost, Val.toWord, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hb
      by_cases hwx : w = x
      · subst hwx
        refine ⟨(w.length + w.length + 3) + 1 + 1, ?_⟩
        unfold runClocked patchFiniteProg
        have h3 : w.length + w.length + 3 + 1 ≤ B := by dsimp [B]; nlinarith
        have h4 : 1 ≤ B - (w.length + w.length + 3 + 1) := by
          have : w.length + w.length + 3 + 2 ≤ B := by dsimp [B]; nlinarith
          omega
        have h5 : w.length + w.length + 3 + 1 + 1 ≤ B := by dsimp [B]; nlinarith
        have heval : evalDTM B [Val.word w]
            (.ite (.bop .eqWord (.var 0) (.const (.word w)))
              (.const (Val.ofBool b)) (patchFiniteProg M rest)) =
            some (Val.ofBool b, (w.length + w.length + 3) + 1 + 1) := by
          simp only [evalDTM, heq, h3, ↓reduceDIte, beq_self_eq_true, Val.toBool_ofBool,
            ↓reduceIte, h4, h5]
        change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B [Val.word w] _) = _
        rw [heval]; simp
      · rcases hK x with ⟨s', hs'⟩
        unfold runClocked at hs'
        rcases Option.map_eq_some_iff.mp hs' with ⟨⟨v', s''⟩, hv', hpair⟩
        rcases Prod.mk.inj hpair with ⟨hb', rfl⟩
        have hsle : s'' ≤ f x.length + K * (x.length + 1) := evalDTM_steps_le hv'
        have hrem : f x.length + K * (x.length + 1) ≤ B - (x.length + w.length + 3 + 1) := by
          have : f x.length + K * (x.length + 1) + (x.length + w.length + 3 + 1) ≤ B := by
            dsimp [B]; nlinarith
          omega
        have hv'' := evalDTM_mono hv' hrem
        have h3 : x.length + w.length + 3 + 1 ≤ B := by dsimp [B]; nlinarith
        have hsum : x.length + w.length + 3 + s'' + 1 ≤ B := by dsimp [B]; nlinarith
        have hne1 : (x == w) = false := beq_false_of_ne (Ne.symm hwx)
        have hne2 : (w == x) = false := beq_false_of_ne hwx
        refine ⟨(x.length + w.length + 3) + s'' + 1, ?_⟩
        unfold runClocked patchFiniteProg
        have heval : evalDTM B [Val.word x]
            (.ite (.bop .eqWord (.var 0) (.const (.word w)))
              (.const (Val.ofBool b)) (patchFiniteProg M rest)) =
            some (v', (x.length + w.length + 3) + s'' + 1) := by
          simp only [evalDTM, heq, h3, ↓reduceDIte, hne1, Val.toBool_ofBool, Bool.false_eq_true,
            ↓reduceIte, hv'', hsum]
        change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B [Val.word x] _) = _
        rw [heval]
        simp [hne2, hb']

/-- Linear-or-above time bound predicate: `n ≤ c * t(n) + c` for a constant `c`. -/
def LinearOrAbove (t : Nat → Nat) : Prop :=
  ∃ c : Nat, ∀ n : Nat, n ≤ c * t n + c

/-- Enumerate all binary words of length `< N`. -/
def wordsLtLen (N : Nat) : List Word :=
  (List.range (2 ^ N - 1)).map wordOfIdx

/-- Membership characterization of `wordsLtLen N`. -/
theorem mem_wordsLtLen_iff (N : Nat) (x : Word) :
    x ∈ wordsLtLen N ↔ x.length < N := by
  unfold wordsLtLen
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    rw [wordOfIdx_length_lt_iff]
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by omega)
    omega
  · intro hlt
    refine ⟨idxOfWord x, ?_, wordOfIdx_idxOfWord x⟩
    have h1 := idxOfWord_add_one_lt_two_pow x
    have h2 : 2 ^ (x.length + 1) ≤ 2 ^ N := Nat.pow_le_pow_right (by omega) hlt
    have hpos : 1 ≤ 2 ^ N := Nat.one_le_pow _ _ (by omega)
    omega

/-- `InDTIME t` is closed under finite language modifications whenever `LinearOrAbove t`. -/
theorem InDTIME.of_finite_symmDiff {t : Nat → Nat} {L₁ L₂ : Lang}
    (ht : LinearOrAbove t) (h₁ : InDTIME t L₁) (hfin : IsFiniteLang (symmDiffLang L₁ L₂)) :
    InDTIME t L₂ := by
  rcases h₁ with ⟨M, c, hM⟩
  rcases hfin with ⟨N, hN⟩
  rcases ht with ⟨ct, hct⟩
  let ex : List (Word × Bool) := (wordsLtLen N).map fun w => (w, L₂ w)
  rcases patchFiniteProg_spec M L₁ (fun n => c * t n + c) hM ex with ⟨K, hK⟩
  refine ⟨patchFiniteProg M ex, c + K * ct + K, fun x => ?_⟩
  rcases hK x with ⟨s, hs⟩
  have hB : c * t x.length + c + K * (x.length + 1) ≤
      (c + K * ct + K) * t x.length + (c + K * ct + K) := by
    have := hct x.length
    nlinarith
  have hs' := runClocked_mono hs hB
  have hout : (match ex.find? (fun p => p.1 == x) with
      | some p => p.2
      | none => L₁ x) = L₂ x := by
    cases hf : ex.find? (fun p => p.1 == x) with
    | some p =>
        have hmem := List.mem_of_find?_eq_some hf
        have hpred := List.find?_some hf
        simp only [ex, List.mem_map] at hmem
        rcases hmem with ⟨w, _, rfl⟩
        have hwx : w = x := by simpa using hpred
        subst hwx; rfl
    | none =>
        have hge : N ≤ x.length := by
          by_contra hlt
          have hmem : (x, L₂ x) ∈ ex := by
            simp only [ex, List.mem_map]
            exact ⟨x, (mem_wordsLtLen_iff N x).mpr (Nat.lt_of_not_le hlt), rfl⟩
          have hneg := List.find?_eq_none.mp hf (x, L₂ x) hmem
          simp at hneg
        have hsd := hN x hge
        unfold symmDiffLang at hsd
        cases hL1 : L₁ x <;> cases hL2 : L₂ x <;> simp_all
  rw [hout] at hs'
  exact ⟨s, hs'⟩

/-- Time-constructibility of the linear bound `n ↦ n + 1`. -/
def tc_linear : TimeConstructible (fun n => n + 1) where
  prog := .uop .succ (.uop .wordLen (.var 0))
  coeff := 4
  coeff_pos := by omega
  spec := fun x => by
    have hsz := nat_size_le_succ x.length
    refine ⟨1 + (x.length + 1) + (Nat.size x.length + 1), by omega, ?_⟩
    have hv0 : evalDTM (4 * (x.length + 1 + 1)) [Val.word x] (.var 0) = some (.word x, 1) :=
      evalDTM_var (by omega)
    have hlen : evalDTM (4 * (x.length + 1 + 1)) [Val.word x] (.uop .wordLen (.var 0)) =
        some (.nat x.length, 1 + (x.length + 1)) :=
      evalDTM_uop hv0 (by dsimp [uopCost, Val.toWord]; omega)
    exact evalDTM_uop hlen (by dsimp [uopCost, Val.toNat]; omega)

/-- Program computing `(x.length + 2) ^ k` by `k`-fold multiplication. -/
def polyPowProg : Nat → DTMProg
  | 0 => .const (.nat 1)
  | k + 1 => .bop .mul (polyPowProg k) (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2)))

/-- Explicit computable time-constructibility coefficient for `n ↦ (n + 2)^k`. -/
def polyCoeff : Nat → Nat
  | 0 => 1
  | k + 1 => polyCoeff k + 100 * (k + 1)

/-- `polyCoeff k ≥ 1` for every `k`. -/
theorem polyCoeff_pos (k : Nat) : 1 ≤ polyCoeff k := by
  induction k with
  | zero => simp [polyCoeff]
  | succ k ih => simp [polyCoeff]; omega

/-- Computable step bound for `polyPowProg k` with explicit `polyCoeff k`. -/
theorem polyPowProg_explicit_spec (k : Nat) (x : Word) :
    ∃ s ≤ polyCoeff k * ((x.length + 2) ^ k + 1),
      evalDTM (polyCoeff k * ((x.length + 2) ^ k + 1)) [Val.word x] (polyPowProg k) =
        some (.nat ((x.length + 2) ^ k), s) := by
  induction k with
  | zero =>
      exact ⟨1, by simp [polyCoeff], by simp [polyPowProg, polyCoeff, evalDTM]⟩
  | succ k ih =>
      rcases ih with ⟨s₁, hs₁, he₁⟩
      set n := x.length
      set F := polyCoeff (k + 1) * ((n + 2) ^ (k + 1) + 1)
      have hpc : 1 ≤ polyCoeff k := polyCoeff_pos k
      have hpow_le : (n + 2) ^ k ≤ (n + 2) ^ (k + 1) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      have hF₁ : polyCoeff k * ((n + 2) ^ k + 1) ≤ F := by
        dsimp [F, polyCoeff]
        have h1 := Nat.mul_le_mul_left (polyCoeff k) (show (n + 2) ^ k + 1 ≤ (n + 2) ^ (k + 1) + 1 by omega)
        have h2 := Nat.mul_le_mul_right ((n + 2) ^ (k + 1) + 1)
          (show polyCoeff k ≤ polyCoeff k + 100 * (k + 1) by omega)
        exact le_trans h1 h2
      have he₁' := evalDTM_mono he₁ hF₁
      have hsz_n : Nat.size n ≤ n + 1 := nat_size_le_succ n
      have hsz2 : Nat.size 2 = 2 := by decide
      set s₂ := (1 + (n + 1)) + 1 + (Nat.size n + 2 + 1)
      have hs₂_le : s₂ ≤ 2 * n + 7 := by dsimp [s₂]; omega
      have h1 : n + 2 ≤ (n + 2) ^ (k + 1) := by
        have : (n + 2) ^ 1 ≤ (n + 2) ^ (k + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        simpa using this
      have hF₂ : s₂ ≤ F - s₁ := by
        have : s₁ + s₂ ≤ F := by
          have h1' : s₁ ≤ polyCoeff k * ((n + 2) ^ (k + 1) + 1) :=
            le_trans hs₁ (Nat.mul_le_mul_left _ (by omega))
          have h2' : 100 * (k + 1) * ((n + 2) ^ (k + 1) + 1) ≥ 100 * (n + 2) := by
            have := Nat.mul_le_mul (show 1 ≤ k + 1 by omega) (show n + 2 ≤ (n + 2) ^ (k + 1) + 1 by omega)
            nlinarith
          have hFexp : F = polyCoeff k * ((n + 2) ^ (k + 1) + 1) +
              100 * (k + 1) * ((n + 2) ^ (k + 1) + 1) := by dsimp [F, polyCoeff]; ring
          omega
        omega
      have he₂ : evalDTM (F - s₁) [Val.word x]
          (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2))) =
          some (.nat (n + 2), s₂) := by
        have hwl : evalDTM (F - s₁) [Val.word x] (.uop .wordLen (.var 0)) =
            some (.nat n, 1 + (n + 1)) :=
          evalDTM_uop (evalDTM_var (by dsimp [s₂] at hF₂; omega))
            (by simp [uopCost, Val.toWord]; dsimp [s₂] at hF₂; omega)
        have hc2 : evalDTM (F - s₁ - (1 + (n + 1))) [Val.word x] (.const (.nat 2)) =
            some (.nat 2, 1) := evalDTM_const (by dsimp [s₂] at hF₂; omega)
        exact evalDTM_bop hwl hc2 (by simpa [bopCost, Val.toNat, hsz2, s₂] using hF₂)
      have hsz_pow : Nat.size ((n + 2) ^ k) + 1 ≤ (k + 1) * (Nat.size (n + 2) + 3) := by
        have hpow_sz : Nat.size ((n + 2) ^ k) ≤ k * Nat.size (n + 2) + 1 := by
          cases k with
          | zero => simp
          | succ k' =>
              apply Nat.size_le.mpr
              have hlt : (n + 2) ^ (k' + 1) < (2 ^ Nat.size (n + 2)) ^ (k' + 1) :=
                Nat.pow_lt_pow_left (Nat.lt_size_self (n + 2)) (by omega)
              rw [← Nat.pow_mul, Nat.mul_comm] at hlt
              have h2 : 2 ^ ((k' + 1) * Nat.size (n + 2)) ≤ 2 ^ ((k' + 1) * Nat.size (n + 2) + 1) :=
                Nat.pow_le_pow_right (by omega) (by omega)
              omega
        nlinarith
      have hcost : bopCost .mul (.nat ((n + 2) ^ k)) (.nat (n + 2)) ≤
          90 * (k + 1) * (n + 2) := by
        simp only [bopCost, Val.toNat]
        have hsq := nat_size_sq_le_linear (n + 2)
        have hlin : Nat.size (n + 2) + 1 ≤ n + 4 := by have := nat_size_le_succ (n + 2); omega
        have h3 : (Nat.size (n + 2) + 3) * (Nat.size (n + 2) + 1) ≤ 90 * (n + 2) := by nlinarith
        nlinarith
      have htot : s₁ + s₂ + bopCost .mul (.nat ((n + 2) ^ k)) (.nat (n + 2)) ≤ F := by
        have h1' : s₁ ≤ polyCoeff k * ((n + 2) ^ (k + 1) + 1) :=
          le_trans hs₁ (Nat.mul_le_mul_left _ (by omega))
        have h2' : 100 * (k + 1) * (n + 2) ≤ 100 * (k + 1) * ((n + 2) ^ (k + 1) + 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hFexp : F = polyCoeff k * ((n + 2) ^ (k + 1) + 1) +
            100 * (k + 1) * ((n + 2) ^ (k + 1) + 1) := by dsimp [F, polyCoeff]; ring
        have h3' : 10 * (n + 2) ≤ 10 * (k + 1) * (n + 2) :=
          Nat.mul_le_mul_right (n + 2) (show 10 ≤ 10 * (k + 1) by omega)
        have h90 : 90 * (k + 1) * (n + 2) + 10 * (k + 1) * (n + 2) = 100 * (k + 1) * (n + 2) := by
          ring
        omega
      refine ⟨s₁ + s₂ + bopCost .mul (.nat ((n + 2) ^ k)) (.nat (n + 2)), htot, ?_⟩
      simpa [polyPowProg, evalBOp, Val.toNat, Nat.pow_succ] using evalDTM_bop he₁' he₂ htot

/-- Fully computable `TimeConstructible` instance for `n ↦ (n + 2)^k`. -/
def tc_poly (k : Nat) : TimeConstructible (fun n => (n + 2) ^ k) where
  prog := polyPowProg k
  coeff := polyCoeff k
  coeff_pos := polyCoeff_pos k
  spec := polyPowProg_explicit_spec k

/-- Program computing `2^m` by repeated doubling (`whileLoop` decrementing counter `m`). -/
def twoPowLoopProg (mProg : DTMProg) : DTMProg :=
  .uop .snd
    (.whileLoop
      (.bop .mkPair mProg (.const (.nat 1)))
      (.uop .fst (.var 0))
      (.bop .mkPair
        (.uop .pred (.uop .fst (.var 0)))
        (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0)))))

/-- Exact loop invariant and quadratic-in-exponent step bound for `twoPowLoopProg`. -/
private theorem twoPowLoop_spec (env : List Val) (m acc : Nat) :
    ∃ s ≤ (m + 1) * (2 * (Nat.size acc + m) + 40),
      evalWhile ((m + 1) * (2 * (Nat.size acc + m) + 40)) env (.pair (.nat m) (.nat acc))
        (.uop .fst (.var 0))
        (.bop .mkPair (.uop .pred (.uop .fst (.var 0)))
          (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0)))) =
      some (.pair (.nat 0) (.nat (acc * 2 ^ m)), s) := by
  induction m generalizing acc with
  | zero =>
      refine ⟨3, by omega, ?_⟩
      rw [evalWhile]
      simp [evalDTM, evalUOp, uopCost, Val.toBool]
  | succ m ih =>
      rcases ih (acc + acc) with ⟨s', hs', hloop⟩
      have hsz_dbl : Nat.size (acc + acc) ≤ Nat.size acc + 1 := by
        apply Nat.size_le.mpr
        have hlt := Nat.lt_size_self acc
        rw [Nat.pow_succ]; omega
      set B := (m + 1 + 1) * (2 * (Nat.size acc + (m + 1)) + 40)
      have hsz_m : Nat.size (m + 1) ≤ m + 2 := nat_size_le_succ (m + 1)
      set sb := (1 + 1 + (Nat.size (m + 1) + 1)) +
          ((1 + 1) + (1 + 1) + (Nat.size acc + Nat.size acc + 1)) + 1
      have hsb_le : sb ≤ 2 * (Nat.size acc + m) + 15 := by dsimp [sb]; omega
      have hrem : (m + 1) * (2 * (Nat.size (acc + acc) + m) + 40) ≤ B - (2 + sb + 1) := by
        have h1 : 2 * (Nat.size (acc + acc) + m) + 40 ≤ 2 * (Nat.size acc + (m + 1)) + 40 := by
          omega
        have h2 : (m + 1) * (2 * (Nat.size (acc + acc) + m) + 40) ≤
            (m + 1) * (2 * (Nat.size acc + (m + 1)) + 40) := Nat.mul_le_mul_left _ h1
        have hsum_le : (m + 1) * (2 * (Nat.size (acc + acc) + m) + 40) + (2 + sb + 1) ≤ B := by
          dsimp [B]; nlinarith
        omega
      have hloop' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hloop
        (B - (2 + sb + 1)) (le_trans hs' hrem)
      have hacc_eq : (acc + acc) * 2 ^ m = acc * 2 ^ (m + 1) := by rw [Nat.pow_succ]; ring
      rw [hacc_eq] at hloop'
      have h2sb : 2 + sb + 1 ≤ B := by dsimp [B]; nlinarith
      refine ⟨2 + sb + s' + 1, by
        have := le_trans hs' hrem; omega, ?_⟩
      rw [evalWhile]
      have hpos : 1 ≤ B := by dsimp [B]; nlinarith
      have h2 : 2 + 1 ≤ B := by dsimp [B]; nlinarith
      have hsum : 2 + sb + s' + 1 ≤ B := by have := le_trans hs' hrem; omega
      have hc : evalDTM (B - 1) (.pair (.nat (m + 1)) (.nat acc) :: env) (.uop .fst (.var 0)) =
          some (.nat (m + 1), 2) := by
        have hv0 : evalDTM (B - 1) (.pair (.nat (m + 1)) (.nat acc) :: env) (.var 0) =
            some (.pair (.nat (m + 1)) (.nat acc), 1) := evalDTM_var (by omega)
        exact evalDTM_uop hv0 (by dsimp [uopCost]; omega)
      have hbody : evalDTM (B - (2 + 1)) (.pair (.nat (m + 1)) (.nat acc) :: env)
          (.bop .mkPair (.uop .pred (.uop .fst (.var 0)))
            (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0)))) =
          some (.pair (.nat m) (.nat (acc + acc)), sb) := by
        have hBrem : sb ≤ B - 3 := by omega
        have hL : evalDTM (B - 3) (.pair (.nat (m + 1)) (.nat acc) :: env)
            (.uop .pred (.uop .fst (.var 0))) = some (.nat m, 1 + 1 + (Nat.size (m + 1) + 1)) := by
          have hv0 : evalDTM (B - 3) (.pair (.nat (m + 1)) (.nat acc) :: env) (.var 0) =
              some (.pair (.nat (m + 1)) (.nat acc), 1) :=
            evalDTM_var (by dsimp [sb] at hBrem; omega)
          have hfst : evalDTM (B - 3) (.pair (.nat (m + 1)) (.nat acc) :: env)
              (.uop .fst (.var 0)) = some (.nat (m + 1), 1 + 1) :=
            evalDTM_uop hv0 (by dsimp [uopCost]; dsimp [sb] at hBrem; omega)
          exact evalDTM_uop hfst (by dsimp [uopCost, Val.toNat]; dsimp [sb] at hBrem; omega)
        have hS1 : evalDTM (B - 3 - (1 + 1 + (Nat.size (m + 1) + 1)))
            (.pair (.nat (m + 1)) (.nat acc) :: env)
            (.uop .snd (.var 0)) = some (.nat acc, 1 + 1) :=
          evalDTM_uop (evalDTM_var (by dsimp [sb] at hBrem; omega))
            (by dsimp [uopCost]; dsimp [sb] at hBrem; omega)
        have hS2 : evalDTM (B - 3 - (1 + 1 + (Nat.size (m + 1) + 1)) - (1 + 1))
            (.pair (.nat (m + 1)) (.nat acc) :: env)
            (.uop .snd (.var 0)) = some (.nat acc, 1 + 1) :=
          evalDTM_uop (evalDTM_var (by dsimp [sb] at hBrem; omega))
            (by dsimp [uopCost]; dsimp [sb] at hBrem; omega)
        have hR : evalDTM (B - 3 - (1 + 1 + (Nat.size (m + 1) + 1)))
            (.pair (.nat (m + 1)) (.nat acc) :: env)
            (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0))) =
            some (.nat (acc + acc), (1 + 1) + (1 + 1) + (Nat.size acc + Nat.size acc + 1)) :=
          evalDTM_bop hS1 hS2 (by dsimp [bopCost, Val.toNat]; dsimp [sb] at hBrem; omega)
        exact evalDTM_bop hL hR (by simpa [bopCost, sb] using hBrem)
      simp only [hpos, ↓reduceDIte, hc, Val.toBool, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        h2, hbody, h2sb, hloop', hsum]

/-- Helper: `(m + 1) * (2 * m + 42) ≤ 64 * 2^m` for every `m`. -/
private theorem quad_le_two_pow (m : Nat) : (m + 1) * (2 * m + 42) ≤ 64 * 2 ^ m := by
  induction m with
  | zero => omega
  | succ m ih =>
      have hpow : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
      rw [hpow]
      cases m with
      | zero => omega
      | succ m' => nlinarith

/-- Time-constructibility of `n ↦ 2^(n / 2)`. -/
def tc_halfExp : TimeConstructible (fun n => 2 ^ (n / 2)) where
  prog := twoPowLoopProg (.uop .div2 (.uop .wordLen (.var 0)))
  coeff := 80
  coeff_pos := by omega
  spec := fun x => by
    set n := x.length
    set F := 80 * (2 ^ (n / 2) + 1)
    have hsz_n := nat_size_le_succ n
    have hsz1 : Nat.size 1 = 1 := by decide
    rcases twoPowLoop_spec [Val.word x] (n / 2) 1 with ⟨s', hs', hloop⟩
    have hq := quad_le_two_pow (n / 2)
    have hs'_le : s' ≤ 64 * 2 ^ (n / 2) := by
      rw [hsz1] at hs'
      have : (n / 2 + 1) * (2 * (1 + n / 2) + 40) = (n / 2 + 1) * (2 * (n / 2) + 42) := by ring
      omega
    have hlin_exp : n ≤ 2 * 2 ^ (n / 2) + 2 := by
      have := add_one_le_two_pow (n / 2)
      omega
    set si := (1 + (n + 1) + (Nat.size n + 1)) + 1 + 1
    have hsi_le : si ≤ 2 * n + 6 := by dsimp [si]; omega
    have hrem : s' ≤ F - (si + 1) := by dsimp [F]; omega
    have hloop' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hloop (F - (si + 1)) hrem
    have hinit : evalDTM F [Val.word x]
        (.bop .mkPair (.uop .div2 (.uop .wordLen (.var 0))) (.const (.nat 1))) =
        some (.pair (.nat (n / 2)) (.nat 1), si) := by
      have hL : evalDTM F [Val.word x] (.uop .div2 (.uop .wordLen (.var 0))) =
          some (.nat (n / 2), 1 + (n + 1) + (Nat.size n + 1)) := by
        have hv0 : evalDTM F [Val.word x] (.var 0) = some (.word x, 1) :=
          evalDTM_var (by dsimp [F]; omega)
        have hwl0 : evalDTM F [Val.word x] (.uop .wordLen (.var 0)) = some (.nat n, 1 + (n + 1)) :=
          evalDTM_uop hv0 (by dsimp [uopCost, Val.toWord]; dsimp [F]; omega)
        exact evalDTM_uop hwl0 (by dsimp [uopCost, Val.toNat]; dsimp [F]; omega)
      exact evalDTM_bop hL (evalDTM_const (by dsimp [F]; omega))
        (by dsimp [bopCost, si]; dsimp [F]; omega)
    refine ⟨si + s' + 1 + 1, by dsimp [F]; omega, ?_⟩
    unfold twoPowLoopProg
    have hwl : evalDTM F [Val.word x]
        (.whileLoop (.bop .mkPair (.uop .div2 (.uop .wordLen (.var 0))) (.const (.nat 1)))
          (.uop .fst (.var 0))
          (.bop .mkPair (.uop .pred (.uop .fst (.var 0)))
            (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0))))) =
        some (.pair (.nat 0) (.nat (2 ^ (n / 2))), si + s' + 1) := by
      simpa using evalDTM_whileLoop hinit hloop' (by dsimp [F]; omega)
    exact evalDTM_uop hwl (by simp [uopCost]; dsimp [F]; omega)

/-- Time-constructibility of `n ↦ 2^(n + 2)`. -/
def tc_exp : TimeConstructible (fun n => 2 ^ (n + 2)) where
  prog := twoPowLoopProg (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2)))
  coeff := 80
  coeff_pos := by omega
  spec := fun x => by
    set n := x.length
    set F := 80 * (2 ^ (n + 2) + 1)
    have hsz_n := nat_size_le_succ n
    have hsz1 : Nat.size 1 = 1 := by decide
    have hsz2 : Nat.size 2 = 2 := by decide
    rcases twoPowLoop_spec [Val.word x] (n + 2) 1 with ⟨s', hs', hloop⟩
    have hq := quad_le_two_pow (n + 2)
    have hs'_le : s' ≤ 64 * 2 ^ (n + 2) := by
      rw [hsz1] at hs'
      have : (n + 2 + 1) * (2 * (1 + (n + 2)) + 40) = (n + 2 + 1) * (2 * (n + 2) + 42) := by ring
      omega
    have hlin_exp : n + 2 ≤ 2 ^ (n + 2) := le_trans (Nat.le_succ _) (add_one_le_two_pow (n + 2))
    set si := ((1 + (n + 1)) + 1 + (Nat.size n + 2 + 1)) + 1 + 1
    have hsi_le : si ≤ 2 * n + 9 := by dsimp [si]; omega
    have hrem : s' ≤ F - (si + 1) := by dsimp [F]; omega
    have hloop' := (evalDTM_evalWhile_exact_fuel _).1 _ _ _ _ _ _ hloop (F - (si + 1)) hrem
    have hinit : evalDTM F [Val.word x]
        (.bop .mkPair (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2))) (.const (.nat 1))) =
        some (.pair (.nat (n + 2)) (.nat 1), si) := by
      have hv0 : evalDTM F [Val.word x] (.var 0) = some (.word x, 1) :=
        evalDTM_var (by dsimp [F]; omega)
      have hwl0 : evalDTM F [Val.word x] (.uop .wordLen (.var 0)) = some (.nat n, 1 + (n + 1)) :=
        evalDTM_uop hv0 (by dsimp [uopCost, Val.toWord]; dsimp [F]; omega)
      have hL : evalDTM F [Val.word x] (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2))) =
          some (.nat (n + 2), (1 + (n + 1)) + 1 + (Nat.size n + 2 + 1)) :=
        evalDTM_bop hwl0 (evalDTM_const (by dsimp [F]; omega))
          (by dsimp [bopCost, Val.toNat]; rw [hsz2]; dsimp [F]; omega)
      exact evalDTM_bop hL (evalDTM_const (by dsimp [F]; omega))
        (by dsimp [bopCost, si]; dsimp [F]; omega)
    refine ⟨si + s' + 1 + 1, by dsimp [F]; omega, ?_⟩
    unfold twoPowLoopProg
    have hwl : evalDTM F [Val.word x]
        (.whileLoop
          (.bop .mkPair (.bop .add (.uop .wordLen (.var 0)) (.const (.nat 2))) (.const (.nat 1)))
          (.uop .fst (.var 0))
          (.bop .mkPair (.uop .pred (.uop .fst (.var 0)))
            (.bop .add (.uop .snd (.var 0)) (.uop .snd (.var 0))))) =
        some (.pair (.nat 0) (.nat (2 ^ (n + 2))), si + s' + 1) := by
      simpa using evalDTM_whileLoop hinit hloop' (by dsimp [F]; omega)
    exact evalDTM_uop hwl (by simp [uopCost]; dsimp [F]; omega)

/-- Time-constructibility of the tight log-squared bound
`n ↦ (n + 2)^k * (Nat.log 2 ((n + 2)^k + 2) + 1)^2`. -/
def tc_tightLogSq (k : Nat) :
    TimeConstructible (fun n => (n + 2) ^ k * (Nat.log 2 ((n + 2) ^ k + 2) + 1) ^ 2) where
  prog :=
    .letE (polyPowProg k)
      (.letE (.uop .succ (.uop .log2 (.bop .add (.var 0) (.const (.nat 2)))))
        (.bop .mul (.var 1) (.bop .mul (.var 0) (.var 0))))
  coeff := polyCoeff k + 200
  coeff_pos := by have := polyCoeff_pos k; omega
  spec := fun x => by
    set n := x.length
    set P := (n + 2) ^ k
    set L := Nat.log 2 (P + 2) + 1
    set F := (polyCoeff k + 200) * (P * L ^ 2 + 1)
    have hP1 : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hL1 : 1 ≤ L := by dsimp [L]; omega
    have hPL : P ≤ P * L ^ 2 := by
      have : 1 ≤ L ^ 2 := Nat.one_le_pow _ _ hL1
      nlinarith
    rcases polyPowProg_explicit_spec k x with ⟨sp, hsp, hep⟩
    have hFp : polyCoeff k * (P + 1) ≤ F := by dsimp [F]; nlinarith
    have hep' := evalDTM_mono hep hFp
    have hszP : Nat.size P ≤ L + 1 := nat_size_le_log_add_two P
    have hsz2 : Nat.size 2 = 2 := by decide
    have hszP2 : Nat.size (P + 2) ≤ L + 2 := by
      apply Nat.size_le.mpr
      have := Nat.lt_pow_succ_log_self (by omega : 1 < 2) (P + 2)
      have hpow : 2 ^ (Nat.log 2 (P + 2) + 1) ≤ 2 ^ (L + 2) :=
        Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by dsimp [L]; omega)
      omega
    have hszL0 : Nat.size (Nat.log 2 (P + 2)) ≤ L := nat_size_le_succ _
    have hszL : Nat.size L ≤ L + 1 := nat_size_le_succ L
    have hszL2 : Nat.size (L * L) ≤ 2 * L + 2 := by
      apply Nat.size_le.mpr
      have hlt := Nat.lt_size_self L
      have hmul : L * L < 2 ^ Nat.size L * 2 ^ Nat.size L := Nat.mul_lt_mul_of_lt_of_lt hlt hlt
      rw [← Nat.pow_add] at hmul
      have hpow : 2 ^ (Nat.size L + Nat.size L) ≤ 2 ^ (2 * L + 2) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hLsq_le : (L + 2) * (2 * L + 3) ≤ 15 * L ^ 2 := by nlinarith
    have hsp' : sp ≤ polyCoeff k * (P + 1) := hsp
    have hsp_PL : sp ≤ polyCoeff k * (P * L ^ 2 + 1) :=
      le_trans hsp' (Nat.mul_le_mul_left _ (by omega))
    have hFexp : F = polyCoeff k * (P * L ^ 2 + 1) + 200 * (P * L ^ 2 + 1) := by dsimp [F]; ring
    have hFrem : 200 * (P * L ^ 2 + 1) ≤ F - sp := by omega
    set sL := (1 + 1 + (Nat.size P + 2 + 1)) + (Nat.size (P + 2) + 1) +
        (Nat.size (Nat.log 2 (P + 2)) + 1)
    have hsL_le : sL ≤ 4 * L + 10 := by dsimp [sL]; omega
    set sM := 1 + (1 + 1 + (Nat.size L + 1) * (Nat.size L + 1)) +
        (Nat.size P + 1) * (Nat.size (L * L) + 1)
    have hsM_le : sM ≤ 25 * L ^ 2 + 10 := by
      dsimp [sM]
      have ha : (Nat.size L + 1) * (Nat.size L + 1) ≤ (L + 2) * (L + 2) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hb : (Nat.size P + 1) * (Nat.size (L * L) + 1) ≤ (L + 2) * (2 * L + 3) :=
        Nat.mul_le_mul (by omega) (by omega)
      nlinarith
    have hL2_le_PL2 : L ^ 2 ≤ P * L ^ 2 := Nat.le_mul_of_pos_left _ hP1
    have htot : sp + (sL + sM + 1) + 1 ≤ F := by
      have h1 : sL + sM + 2 ≤ 200 * (P * L ^ 2 + 1) := by nlinarith
      omega
    refine ⟨sp + (sL + sM + 1) + 1, htot, ?_⟩
    have hsp1 : sp + 1 ≤ F := by omega
    have hsL1 : sL + 1 ≤ F - (sp + 1) := by omega
    have hE1 : evalDTM (F - (sp + 1)) [.nat P, Val.word x]
        (.uop .succ (.uop .log2 (.bop .add (.var 0) (.const (.nat 2))))) =
        some (.nat L, sL) := by
      have hv0 : evalDTM (F - (sp + 1)) [.nat P, Val.word x] (.var 0) = some (.nat P, 1) :=
        evalDTM_var (by omega)
      have hc2 : evalDTM (F - (sp + 1) - 1) [.nat P, Val.word x] (.const (.nat 2)) =
          some (.nat 2, 1) := evalDTM_const (by omega)
      have hadd : evalDTM (F - (sp + 1)) [.nat P, Val.word x]
          (.bop .add (.var 0) (.const (.nat 2))) =
          some (.nat (P + 2), 1 + 1 + (Nat.size P + 2 + 1)) :=
        evalDTM_bop hv0 hc2 (by dsimp [bopCost, Val.toNat]; rw [hsz2]; dsimp [sL] at hsL_le; omega)
      have hlg : evalDTM (F - (sp + 1)) [.nat P, Val.word x]
          (.uop .log2 (.bop .add (.var 0) (.const (.nat 2)))) =
          some (.nat (Nat.log 2 (P + 2)),
            (1 + 1 + (Nat.size P + 2 + 1)) + (Nat.size (P + 2) + 1)) :=
        evalDTM_uop hadd (by dsimp [uopCost, Val.toNat]; dsimp [sL] at hsL_le; omega)
      exact evalDTM_uop hlg (by dsimp [uopCost, Val.toNat, sL]; dsimp [sL] at hsL_le; omega)
    have hE2 : evalDTM (F - (sp + 1) - (sL + 1)) [.nat L, .nat P, Val.word x]
        (.bop .mul (.var 1) (.bop .mul (.var 0) (.var 0))) =
        some (.nat (P * L ^ 2), sM) := by
      have hv1 : evalDTM (F - (sp + 1) - (sL + 1)) [.nat L, .nat P, Val.word x] (.var 1) =
          some (.nat P, 1) := evalDTM_var (by omega)
      have hv0a : evalDTM (F - (sp + 1) - (sL + 1) - 1) [.nat L, .nat P, Val.word x] (.var 0) =
          some (.nat L, 1) := evalDTM_var (by omega)
      have hv0b : evalDTM (F - (sp + 1) - (sL + 1) - 1 - 1) [.nat L, .nat P, Val.word x] (.var 0) =
          some (.nat L, 1) := evalDTM_var (by omega)
      have hLL : evalDTM (F - (sp + 1) - (sL + 1) - 1) [.nat L, .nat P, Val.word x]
          (.bop .mul (.var 0) (.var 0)) =
          some (.nat (L * L), 1 + 1 + (Nat.size L + 1) * (Nat.size L + 1)) :=
        evalDTM_bop hv0a hv0b (by dsimp [bopCost, Val.toNat]; dsimp [sM] at hsM_le; omega)
      have hmul : evalDTM (F - (sp + 1) - (sL + 1)) [.nat L, .nat P, Val.word x]
          (.bop .mul (.var 1) (.bop .mul (.var 0) (.var 0))) =
          some (.nat (P * (L * L)), sM) :=
        evalDTM_bop hv1 hLL (by dsimp [bopCost, Val.toNat, sM]; dsimp [sM] at hsM_le; omega)
      simpa [Nat.pow_two] using hmul
    have hmid : sL + sM + 1 ≤ F - (sp + 1) := by omega
    exact evalDTM_letE hep' (evalDTM_letE hE1 hE2 hmid) htot

/-! ## Section 3: Almost-Everywhere Complexity, Bi-Immunity, & Structural Equivalences -/

/-- `L` is `DTIME(t)`-immune if `L` is infinite and contains no infinite `DTIME(t)` subset. -/
def IsImmunityDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  IsInfiniteLang L ∧
    ∀ S : Lang, InDTIME t S → (∀ x : Word, S x = true → L x = true) → IsFiniteLang S

/-- `L` is `DTIME(t)`-bi-immune if both `L` and `complLang L` are `DTIME(t)`-immune. -/
def IsBiImmuneDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  IsImmunityDTIME t L ∧ IsImmunityDTIME t (complLang L)

/-- `L` is almost-everywhere `DTIME(t)`-hard if every total decider `M` of `L` exceeds every
constant-scaled bound `c * t(|x|) + c` on all sufficiently large inputs `x`. -/
def IsAEHardDTIME (t : Nat → Nat) (L : Lang) : Prop :=
  ∀ M : DTMProg, Decides M L → ∀ c : Nat,
    ∃ N : Nat, ∀ x : Word, N ≤ x.length → runClocked M x (c * t x.length + c) = none

/-- `L` has the whole domain `{0, 1}^*` as a `DTIME(t)`-complexity core if every decider `M` of `L`
halts within `c * t(|x|) + c` steps on only finitely many inputs `x`. -/
def IsWholeDomainCore (t : Nat → Nat) (L : Lang) : Prop :=
  ∀ M : DTMProg, Decides M L → ∀ c : Nat,
    IsFiniteLang (fun x => (runClocked M x (c * t x.length + c)).isSome)

/-- `L` is `P`-bi-immune if `L` is `DTIME((n + 2)^k)`-bi-immune for every degree `k`. -/
def IsPBiImmune (L : Lang) : Prop :=
  ∀ k : Nat, IsBiImmuneDTIME (fun n => (n + 2) ^ k) L

/-- `L` is almost-everywhere `P`-hard if `L` is almost-everywhere `DTIME((n + 2)^k)`-hard for
every degree `k`. -/
def IsAEHardP (L : Lang) : Prop :=
  ∀ k : Nat, IsAEHardDTIME (fun n => (n + 2) ^ k) L

/-- Exact structural equivalence: `IsWholeDomainCore t L ↔ IsAEHardDTIME t L`. -/
theorem isWholeDomainCore_iff_isAEHardDTIME (t : Nat → Nat) (L : Lang) :
    IsWholeDomainCore t L ↔ IsAEHardDTIME t L := by
  constructor
  · intro hcore M hM c
    rcases hcore M hM c with ⟨N, hN⟩
    refine ⟨N, fun x hx => ?_⟩
    have hf := hN x hx
    cases h : runClocked M x (c * t x.length + c) with
    | none => rfl
    | some _ => simp [h] at hf
  · intro hae M hM c
    rcases hae M hM c with ⟨N, hN⟩
    refine ⟨N, fun x hx => ?_⟩
    dsimp only
    rw [hN x hx]; rfl

/-- Statically clocked subset extractor: given `M`, time-constructible `P_t`, scaling constant `c`,
and target Boolean `want`, accepts `x` iff `M` halts on `x` within `c * t(|x|) + c` steps and
outputs `want`. -/
def clockedFilterProg (M P_t : DTMProg) (c : Nat) (want : Bool) : DTMProg :=
  .letE
    (.clockExec
      (.bop .add (.bop .mul (.const (.nat c)) P_t) (.const (.nat c)))
      (.var 0)
      M)
    (.ite (.uop .fst (.var 0))
      (if want then .uop .snd (.var 0) else .uop .notBool (.uop .snd (.var 0)))
      (.const (.nat 0)))

/-- Exact correctness and `InDTIME t` membership of `clockedFilterProg`. -/
theorem clockedFilterProg_inDTIME {t : Nat → Nat} (tc : TimeConstructible t)
    (M : DTMProg) (c : Nat) (want : Bool) :
    InDTIME t (fun x =>
      match runClocked M x (c * t x.length + c) with
      | some (b, _) => b == want
      | none => false) := by
  set C := tc.coeff + c + 200 * (Nat.size c + 2)
  refine ⟨clockedFilterProg M tc.prog c want, C, fun x => ?_⟩
  set n := x.length
  set tn := t n
  set B := c * tn + c
  set F := C * tn + C
  rcases tc.spec x with ⟨st, hst, het⟩
  have hst' : st ≤ tc.coeff * (tn + 1) := hst
  have hFexp : F = tc.coeff * (tn + 1) + c * (tn + 1) + 200 * (Nat.size c + 2) * (tn + 1) := by
    dsimp [F, C]; ring
  have hFt : tc.coeff * (tn + 1) ≤ F := by omega
  have hsz_t := nat_size_le_succ tn
  have hsz_ct : Nat.size (c * tn) ≤ Nat.size c + Nat.size tn + 1 := by
    apply Nat.size_le.mpr
    have h1 := Nat.lt_size_self c
    have h2 := Nat.lt_size_self tn
    have hmul := Nat.mul_lt_mul_of_lt_of_lt h1 h2
    rw [← Nat.pow_add] at hmul
    have hpow : 2 ^ (Nat.size c + Nat.size tn) ≤ 2 ^ (Nat.size c + Nat.size tn + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  set sBud := (1 + st + (Nat.size c + 1) * (Nat.size tn + 1)) + 1 +
      (Nat.size (c * tn) + Nat.size c + 1)
  have hsBud_le : sBud ≤ st + 6 * (Nat.size c + 2) * (tn + 1) := by
    dsimp [sBud]
    have h1 : (Nat.size c + 1) * (Nat.size tn + 1) ≤ (Nat.size c + 1) * (tn + 2) :=
      Nat.mul_le_mul_left _ (by omega)
    nlinarith
  have hBig : 6 * (Nat.size c + 2) * (tn + 1) + 100 ≤ 200 * (Nat.size c + 2) * (tn + 1) := by
    have : 1 ≤ (Nat.size c + 2) * (tn + 1) := by nlinarith
    nlinarith
  have hBud : evalDTM F [Val.word x]
      (.bop .add (.bop .mul (.const (.nat c)) tc.prog) (.const (.nat c))) =
      some (.nat B, sBud) := by
    have hF1 : 1 ≤ F := by omega
    have htle : tc.coeff * (tn + 1) ≤ F - 1 := by omega
    have het'' : evalDTM (F - 1) [Val.word x] tc.prog = some (.nat tn, st) :=
      evalDTM_mono het htle
    have h1 : 1 + st + (Nat.size c + 1) * (Nat.size tn + 1) ≤ F := by
      dsimp [sBud] at hsBud_le; omega
    have h2 : 1 ≤ F - (1 + st + (Nat.size c + 1) * (Nat.size tn + 1)) := by
      dsimp [sBud] at hsBud_le; omega
    have h3 : sBud ≤ F := by omega
    have hcc1 : evalDTM F [Val.word x] (.const (.nat c)) = some (.nat c, 1) := evalDTM_const hF1
    have hmul : evalDTM F [Val.word x] (.bop .mul (.const (.nat c)) tc.prog) =
        some (.nat (c * tn), 1 + st + (Nat.size c + 1) * (Nat.size tn + 1)) :=
      evalDTM_bop hcc1 het'' (by dsimp [bopCost, Val.toNat]; exact h1)
    have hcc2 : evalDTM (F - (1 + st + (Nat.size c + 1) * (Nat.size tn + 1))) [Val.word x]
        (.const (.nat c)) = some (.nat c, 1) := evalDTM_const h2
    exact evalDTM_bop hmul hcc2 (by dsimp [bopCost, Val.toNat]; exact h3)
  have hB_eq : B = c * (tn + 1) := by dsimp [B]; ring
  have hclk_le : sBud + 1 + B + 1 ≤ F := by omega
  have hFrem : 1 ≤ F - sBud := by omega
  have hclk_steps : sBud + 1 + B + 1 + 10 ≤ F := by omega
  have hclk_base := evalDTM_clockExec (body := M) hBud (evalDTM_var (idx := 0) hFrem) hclk_le
  unfold runClocked clockedFilterProg
  cases hM : evalDTM B [Val.word x] M with
  | none =>
      refine ⟨(sBud + 1 + B + 1) + 4 + 1, ?_⟩
      have hclk : evalDTM F [Val.word x]
          (.clockExec (.bop .add (.bop .mul (.const (.nat c)) tc.prog) (.const (.nat c)))
            (.var 0) M) = some (.pair (.nat 0) (.nat 0), sBud + 1 + B + 1) := by
        simpa [Val.toNat, hM] using hclk_base
      have hbody : evalDTM (F - (sBud + 1 + B + 1 + 1))
          [.pair (.nat 0) (.nat 0), Val.word x]
          (.ite (.uop .fst (.var 0))
            (if want then .uop .snd (.var 0) else .uop .notBool (.uop .snd (.var 0)))
            (.const (.nat 0))) = some (.nat 0, 4) := by
        have hv0 : evalDTM (F - (sBud + 1 + B + 1 + 1))
            [.pair (.nat 0) (.nat 0), Val.word x] (.var 0) = some (.pair (.nat 0) (.nat 0), 1) :=
          evalDTM_var (by omega)
        have hfst : evalDTM (F - (sBud + 1 + B + 1 + 1))
            [.pair (.nat 0) (.nat 0), Val.word x] (.uop .fst (.var 0)) = some (.nat 0, 2) :=
          evalDTM_uop hv0 (by dsimp [uopCost]; omega)
        exact evalDTM_ite_false hfst rfl (evalDTM_const (by omega)) (by omega)
      have htot : sBud + 1 + B + 1 + 4 + 1 ≤ F := by omega
      have hfull := evalDTM_letE hclk hbody htot
      have hM' : evalDTM (c * t x.length + c) [Val.word x] M = none := hM
      change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM F [Val.word x] _) = _
      rw [hfull]
      simp [hM', Val.toBool]
  | some p =>
      rcases p with ⟨vr, sr⟩
      have hclk : evalDTM F [Val.word x]
          (.clockExec (.bop .add (.bop .mul (.const (.nat c)) tc.prog) (.const (.nat c)))
            (.var 0) M) = some (.pair (.nat 1) vr, sBud + 1 + B + 1) := by
        simpa [Val.toNat, hM] using hclk_base
      have hM' : evalDTM (c * t x.length + c) [Val.word x] M = some (vr, sr) := hM
      have hv0a : evalDTM (F - (sBud + 1 + B + 1 + 1))
          [.pair (.nat 1) vr, Val.word x] (.var 0) = some (.pair (.nat 1) vr, 1) :=
        evalDTM_var (by omega)
      have hfst : evalDTM (F - (sBud + 1 + B + 1 + 1))
          [.pair (.nat 1) vr, Val.word x] (.uop .fst (.var 0)) = some (.nat 1, 2) :=
        evalDTM_uop hv0a (by dsimp [uopCost]; omega)
      have hv0b : evalDTM (F - (sBud + 1 + B + 1 + 1) - (2 + 1))
          [.pair (.nat 1) vr, Val.word x] (.var 0) = some (.pair (.nat 1) vr, 1) :=
        evalDTM_var (by omega)
      have hsnd : evalDTM (F - (sBud + 1 + B + 1 + 1) - (2 + 1))
          [.pair (.nat 1) vr, Val.word x] (.uop .snd (.var 0)) = some (vr, 2) :=
        evalDTM_uop hv0b (by dsimp [uopCost]; omega)
      cases want with
      | true =>
          refine ⟨(sBud + 1 + B + 1) + 5 + 1, ?_⟩
          have hbody : evalDTM (F - (sBud + 1 + B + 1 + 1))
              [.pair (.nat 1) vr, Val.word x]
              (.ite (.uop .fst (.var 0)) (.uop .snd (.var 0)) (.const (.nat 0))) =
              some (vr, 5) := evalDTM_ite_true hfst rfl hsnd (by omega)
          have htot : sBud + 1 + B + 1 + 5 + 1 ≤ F := by omega
          have hfull := evalDTM_letE hclk hbody htot
          change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM F [Val.word x] _) = _
          simp only [↓reduceIte]
          rw [hfull]; simp [hM']
      | false =>
          refine ⟨(sBud + 1 + B + 1) + 6 + 1, ?_⟩
          have hnot : evalDTM (F - (sBud + 1 + B + 1 + 1) - (2 + 1))
              [.pair (.nat 1) vr, Val.word x] (.uop .notBool (.uop .snd (.var 0))) =
              some (Val.ofBool (!vr.toBool), 3) :=
            evalDTM_uop hsnd (by dsimp [uopCost]; omega)
          have hbody : evalDTM (F - (sBud + 1 + B + 1 + 1))
              [.pair (.nat 1) vr, Val.word x]
              (.ite (.uop .fst (.var 0)) (.uop .notBool (.uop .snd (.var 0))) (.const (.nat 0))) =
              some (Val.ofBool (!vr.toBool), 6) := evalDTM_ite_true hfst rfl hnot (by omega)
          have htot : sBud + 1 + B + 1 + 6 + 1 ≤ F := by omega
          have hfull := evalDTM_letE hclk hbody htot
          change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM F [Val.word x] _) = _
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [hfull]; simp [hM']

/-- Every `DTIME(t)`-bi-immune language has `¬ InIODTIME t L` (every sound partial `DTIME(t)`
decider halts on only finitely many inputs). -/
theorem isBiImmuneDTIME_implies_not_inIODTIME {t : Nat → Nat} (tc : TimeConstructible t)
    {L : Lang} (hbi : IsBiImmuneDTIME t L) : ¬ InIODTIME t L := by
  rintro ⟨M, c, hsound, hinf⟩
  let Syes : Lang := fun x =>
    match runClocked M x (c * t x.length + c) with
    | some (b, _) => b == true
    | none => false
  let Sno : Lang := fun x =>
    match runClocked M x (c * t x.length + c) with
    | some (b, _) => b == false
    | none => false
  have hSyes_in : InDTIME t Syes := clockedFilterProg_inDTIME tc M c true
  have hSno_in : InDTIME t Sno := clockedFilterProg_inDTIME tc M c false
  have hSyes_sub : ∀ x, Syes x = true → L x = true := by
    intro x hx
    dsimp [Syes] at hx
    cases hr : runClocked M x (c * t x.length + c) with
    | none => simp [hr] at hx
    | some p =>
        rcases p with ⟨b, s⟩
        simp [hr] at hx
        subst hx
        exact (hsound x true s hr).symm
  have hSno_sub : ∀ x, Sno x = true → complLang L x = true := by
    intro x hx
    dsimp [Sno] at hx
    cases hr : runClocked M x (c * t x.length + c) with
    | none => simp [hr] at hx
    | some p =>
        rcases p with ⟨b, s⟩
        simp [hr] at hx
        subst hx
        have := hsound x false s hr
        simp [complLang, this.symm]
  rcases hbi.1.2 Syes hSyes_in hSyes_sub with ⟨N₁, hN₁⟩
  rcases hbi.2.2 Sno hSno_in hSno_sub with ⟨N₂, hN₂⟩
  rcases hinf (max N₁ N₂) with ⟨x, hx, hsome⟩
  have h1 := hN₁ x (le_trans (le_max_left _ _) hx)
  have h2 := hN₂ x (le_trans (le_max_right _ _) hx)
  cases hr : runClocked M x (c * t x.length + c) with
  | none => simp [hr] at hsome
  | some p =>
      rcases p with ⟨b, s⟩
      cases b
      · simp [Sno, hr] at h2
      · simp [Syes, hr] at h1

/-- Converse: if both `L` and `complLang L` are infinite and `¬ InIODTIME t L`, then `L` is
`DTIME(t)`-bi-immune. -/
theorem not_inIODTIME_implies_isBiImmuneDTIME {t : Nat → Nat} {L : Lang}
    (hinfL : IsInfiniteLang L) (hinfC : IsInfiniteLang (complLang L))
    (hnotIO : ¬ InIODTIME t L) : IsBiImmuneDTIME t L := by
  -- Helper: given `S ∈ InDTIME t` with `S ⊆ L`, build a sound partial decider halting on `S`
  have killSub : ∀ (want : Bool) (S : Lang), InDTIME t S →
      (∀ x, S x = true → L x = want) → IsFiniteLang S := by
    intro want S ⟨M, c, hM⟩ hsub
    by_contra hnotfin
    have hinfS : IsInfiniteLang S := (not_isFiniteLang_iff_isInfiniteLang S).mp hnotfin
    -- Program that returns `want` if `M` accepts `x`, and loops forever otherwise!
    let P : DTMProg :=
      .ite M (.const (Val.ofBool want))
        (.whileLoop (.const (.nat 1)) (.const (.nat 1)) (.const (.nat 1)))
    have hloop_div : ∀ fuel env,
        evalWhile fuel env (.nat 1) (.const (.nat 1)) (.const (.nat 1)) = none := by
      intro fuel
      induction fuel using Nat.strong_induction_on with
      | h fuel ih =>
          intro env
          rw [evalWhile]
          by_cases h1 : 1 ≤ fuel
          · simp only [h1, ↓reduceDIte, evalDTM]
            by_cases h2 : 1 ≤ fuel - 1
            · simp only [h2, ↓reduceIte, Val.toBool, Bool.not_true, Bool.false_eq_true]
              have h3 : 1 + 1 ≤ fuel := by omega
              simp only [h3, ↓reduceDIte]
              by_cases h4 : 1 ≤ fuel - (1 + 1)
              · simp only [h4, ↓reduceIte]
                have h5 : 1 + 1 + 1 ≤ fuel := by omega
                simp only [h5, ↓reduceDIte, ih (fuel - (1 + 1 + 1)) (by omega)]
              · simp only [h4, ↓reduceIte]
            · simp only [h2, ↓reduceIte]
          · simp only [h1, ↓reduceDIte]
    have hP_div : ∀ B x, (∃ s, runClocked M x B = some (false, s)) →
        runClocked P x B = none := by
      intro B x ⟨s, hs⟩
      unfold runClocked at hs ⊢
      rcases Option.map_eq_some_iff.mp hs with ⟨⟨v, s'⟩, hv, hpair⟩
      rcases Prod.mk.inj hpair with ⟨hb, rfl⟩
      have hwl_none : ∀ F, evalDTM F [Val.word x]
          (.whileLoop (.const (.nat 1)) (.const (.nat 1)) (.const (.nat 1))) = none := by
        intro F
        simp only [evalDTM]
        by_cases h1 : 1 ≤ F
        · simp only [h1, ↓reduceIte]
          by_cases h2 : 1 + 1 ≤ F
          · simp only [h2, ↓reduceDIte, hloop_div]
          · simp only [h2, ↓reduceDIte]
        · simp only [h1, ↓reduceIte]
      have hPeval : evalDTM B [Val.word x] P = none := by
        simp only [P, evalDTM, hv]
        by_cases h1 : s' + 1 ≤ B
        · simp only [h1, ↓reduceDIte, hb, Bool.false_eq_true, ↓reduceIte, hwl_none]
        · simp only [h1, ↓reduceDIte]
      rw [hPeval]; rfl
    apply hnotIO
    refine ⟨P, c + 4, ?_, ?_⟩
    · intro x b s hrun
      rcases hM x with ⟨sM, hsM⟩
      have hsM' := runClocked_mono hsM (show c * t x.length + c ≤ (c + 4) * t x.length + (c + 4)
        by nlinarith)
      cases hSx : S x with
      | false =>
          rw [hSx] at hsM'
          have hnone := hP_div _ x ⟨sM, hsM'⟩
          rw [hnone] at hrun
          simp at hrun
      | true =>
          rw [hSx] at hsM'
          unfold runClocked at hsM' hrun
          rcases Option.map_eq_some_iff.mp hsM' with ⟨⟨vM, sM'⟩, hvM, hpM⟩
          rcases Prod.mk.inj hpM with ⟨hbM, rfl⟩
          have hs0le : sM' ≤ c * t x.length + c := by
            rcases hM x with ⟨s0, hs0⟩
            unfold runClocked at hs0
            rcases Option.map_eq_some_iff.mp hs0 with ⟨⟨v0, s0'⟩, hv0, _⟩
            rcases evalDTM_unique hvM hv0 with ⟨_, rfl⟩
            exact evalDTM_steps_le hv0
          set B4 := (c + 4) * t x.length + (c + 4)
          have h1 : sM' + 1 ≤ B4 := by dsimp [B4]; nlinarith
          have h2 : 1 ≤ B4 - (sM' + 1) := by
            have : sM' + 2 ≤ B4 := by dsimp [B4]; nlinarith
            omega
          have h3 : sM' + 1 + 1 ≤ B4 := by dsimp [B4]; nlinarith
          have hPeval : evalDTM B4 [Val.word x] P = some (Val.ofBool want, sM' + 1 + 1) := by
            simp only [P, evalDTM, hvM, h1, ↓reduceDIte, hbM, ↓reduceIte, h2, h3]
          change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B4 [Val.word x] P) =
            some (b, s) at hrun
          rw [hPeval] at hrun
          simp at hrun
          rcases hrun with ⟨rfl, _⟩
          exact (hsub x hSx).symm
    · intro N
      rcases hinfS N with ⟨x, hx, hSx⟩
      rcases hM x with ⟨sM, hsM⟩
      rw [hSx] at hsM
      unfold runClocked at hsM
      rcases Option.map_eq_some_iff.mp hsM with ⟨⟨vM, sM'⟩, hvM, hpM⟩
      rcases Prod.mk.inj hpM with ⟨hbM, rfl⟩
      have hsle : sM' ≤ c * t x.length + c := evalDTM_steps_le hvM
      set B2 := (c + 4) * t x.length + (c + 4)
      have hle : c * t x.length + c ≤ B2 := by dsimp [B2]; nlinarith
      have hvM' := evalDTM_mono hvM hle
      have h1 : sM' + 1 ≤ B2 := by dsimp [B2]; nlinarith
      have h2 : 1 ≤ B2 - (sM' + 1) := by
        have : sM' + 2 ≤ B2 := by dsimp [B2]; nlinarith
        omega
      have h3 : sM' + 1 + 1 ≤ B2 := by dsimp [B2]; nlinarith
      refine ⟨x, hx, ?_⟩
      unfold runClocked
      have hPeval : evalDTM B2 [Val.word x] P = some (Val.ofBool want, sM' + 1 + 1) := by
        simp only [P, evalDTM, hvM', h1, ↓reduceDIte, hbM, ↓reduceIte, h2, h3]
      change (Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B2 [Val.word x] P)).isSome = true
      rw [hPeval]; rfl
  refine ⟨⟨hinfL, fun S hS hsub => killSub true S hS hsub⟩,
          ⟨hinfC, fun S hS hsub => killSub false S hS fun x hx => ?_⟩⟩
  have hc := hsub x hx
  simp only [complLang, Bool.not_eq_true'] at hc
  exact hc

/-- Exact equivalence between `DTIME(t)`-bi-immunity and `¬ InIODTIME t L` (for bi-infinite `L`
and time-constructible `t`). -/
theorem isBiImmuneDTIME_iff_not_inIODTIME {t : Nat → Nat} (tc : TimeConstructible t) {L : Lang} :
    IsBiImmuneDTIME t L ↔
      (IsInfiniteLang L ∧ IsInfiniteLang (complLang L) ∧ ¬ InIODTIME t L) :=
  ⟨fun h => ⟨h.1.1, h.2.1, isBiImmuneDTIME_implies_not_inIODTIME tc h⟩,
   fun ⟨h1, h2, h3⟩ => not_inIODTIME_implies_isBiImmuneDTIME h1 h2 h3⟩

/-- Every `DTIME(t)`-bi-immune language is almost-everywhere `DTIME(t)`-hard (for time-constructible
`t`). -/
theorem isBiImmuneDTIME_implies_isAEHardDTIME {t : Nat → Nat} (tc : TimeConstructible t)
    {L : Lang} (hbi : IsBiImmuneDTIME t L) : IsAEHardDTIME t L := by
  rw [← isWholeDomainCore_iff_isAEHardDTIME]
  intro M hM c
  by_contra hnotfin
  have hinf := (not_isFiniteLang_iff_isInfiniteLang _).mp hnotfin
  apply isBiImmuneDTIME_implies_not_inIODTIME tc hbi
  refine ⟨M, c, ?_, hinf⟩
  intro x b s hrun
  rcases hM x with ⟨B', s', hB'⟩
  unfold runClocked at hrun hB'
  rcases Option.map_eq_some_iff.mp hrun with ⟨⟨v1, s1⟩, hv1, hp1⟩
  rcases Option.map_eq_some_iff.mp hB' with ⟨⟨v2, s2⟩, hv2, hp2⟩
  rcases evalDTM_unique hv1 hv2 with ⟨rfl, rfl⟩
  rcases Prod.mk.inj hp1 with ⟨rfl, _⟩
  rcases Prod.mk.inj hp2 with ⟨h2, _⟩
  exact h2

/-- Short-circuiting an infinite `DTIME(t)` subset `S ⊆ L` (or `S ⊆ Lᶜ`) in front of any decider
for `L` refutes `IsAEHardDTIME t L`. -/
theorem isAEHardDTIME_implies_isBiImmuneDTIME {t : Nat → Nat} {L : Lang}
    (hdec : DecidableInDTM L) (hinfL : IsInfiniteLang L) (hinfC : IsInfiniteLang (complLang L))
    (hae : IsAEHardDTIME t L) : IsBiImmuneDTIME t L := by
  rcases hdec with ⟨M_L, hML⟩
  have killSub : ∀ (want : Bool) (S : Lang), InDTIME t S →
      (∀ x, S x = true → L x = want) → IsFiniteLang S := by
    intro want S ⟨M_S, c, hMS⟩ hsub
    by_contra hnotfin
    have hinfS := (not_isFiniteLang_iff_isInfiniteLang S).mp hnotfin
    let M' : DTMProg := .ite M_S (.const (Val.ofBool want)) M_L
    have hM'dec : Decides M' L := by
      intro x
      rcases hMS x with ⟨sS, hsS⟩
      unfold runClocked at hsS
      rcases Option.map_eq_some_iff.mp hsS with ⟨⟨vS, sS'⟩, hvS, hpS⟩
      rcases Prod.mk.inj hpS with ⟨hbS, rfl⟩
      have hsSle : sS' ≤ c * t x.length + c := evalDTM_steps_le hvS
      cases hSx : S x with
      | true =>
          rw [hSx] at hbS
          set B := c * t x.length + c + 2
          have h1 : sS' + 1 ≤ B := by dsimp [B]; omega
          have h2 : 1 ≤ B - (sS' + 1) := by dsimp [B]; omega
          have h3 : sS' + 1 + 1 ≤ B := by dsimp [B]; omega
          refine ⟨B, sS' + 1 + 1, ?_⟩
          unfold runClocked
          have hvS' := evalDTM_mono hvS (show c * t x.length + c ≤ B by dsimp [B]; omega)
          have hM'eval : evalDTM B [Val.word x] M' = some (Val.ofBool want, sS' + 1 + 1) := by
            simp only [M', evalDTM, hvS', h1, ↓reduceDIte, hbS, ↓reduceIte, h2, h3]
          rw [hM'eval, Option.map_some, Val.toBool_ofBool, hsub x hSx]
      | false =>
          rw [hSx] at hbS
          rcases hML x with ⟨BL, sL, hBL⟩
          unfold runClocked at hBL
          rcases Option.map_eq_some_iff.mp hBL with ⟨⟨vL, sL'⟩, hvL, hpL⟩
          rcases Prod.mk.inj hpL with ⟨hbL, rfl⟩
          have hsLle := evalDTM_steps_le hvL
          set B := c * t x.length + c + BL + 2
          have h1 : sS' + 1 ≤ B := by dsimp [B]; omega
          have h2 : sS' + sL' + 1 ≤ B := by dsimp [B]; omega
          refine ⟨B, sS' + sL' + 1, ?_⟩
          unfold runClocked
          have hvS' := evalDTM_mono hvS (show c * t x.length + c ≤ B by dsimp [B]; omega)
          have hvL' := evalDTM_mono hvL (show BL ≤ B - (sS' + 1) by dsimp [B]; omega)
          have hM'eval : evalDTM B [Val.word x] M' = some (vL, sS' + sL' + 1) := by
            simp only [M', evalDTM, hvS', h1, ↓reduceDIte, hbS, Bool.false_eq_true, ↓reduceIte,
              hvL', h2]
          rw [hM'eval, Option.map_some, hbL]
    rcases hae M' hM'dec (c + 2) with ⟨N, hN⟩
    rcases hinfS N with ⟨x, hx, hSx⟩
    have hnone := hN x hx
    rcases hMS x with ⟨sS, hsS⟩
    rw [hSx] at hsS
    unfold runClocked at hsS hnone
    rcases Option.map_eq_some_iff.mp hsS with ⟨⟨vS, sS'⟩, hvS, hpS⟩
    rcases Prod.mk.inj hpS with ⟨hbS, rfl⟩
    have hsSle : sS' ≤ c * t x.length + c := evalDTM_steps_le hvS
    set B2 := (c + 2) * t x.length + (c + 2)
    have hle : c * t x.length + c ≤ B2 := by dsimp [B2]; nlinarith
    have hvS' := evalDTM_mono hvS hle
    have h1 : sS' + 1 ≤ B2 := by dsimp [B2]; nlinarith
    have h2 : 1 ≤ B2 - (sS' + 1) := by
      have : sS' + 2 ≤ B2 := by dsimp [B2]; nlinarith
      omega
    have h3 : sS' + 1 + 1 ≤ B2 := by dsimp [B2]; nlinarith
    have hM'eval : evalDTM B2 [Val.word x] M' = some (Val.ofBool want, sS' + 1 + 1) := by
      simp only [M', evalDTM, hvS', h1, ↓reduceDIte, hbS, ↓reduceIte, h2, h3]
    change Option.map (fun p => (p.1.toBool, p.2)) (evalDTM B2 [Val.word x] M') = none at hnone
    rw [hM'eval] at hnone
    simp at hnone
  refine ⟨⟨hinfL, fun S hS hsub => killSub true S hS hsub⟩,
          ⟨hinfC, fun S hS hsub => killSub false S hS fun x hx => ?_⟩⟩
  have hc := hsub x hx
  simp only [complLang, Bool.not_eq_true'] at hc
  exact hc

/-- Exact structural equivalence for decidable bi-infinite languages with time-constructible `t`:
`IsBiImmuneDTIME t L ↔ IsAEHardDTIME t L`. -/
theorem isBiImmuneDTIME_iff_isAEHardDTIME {t : Nat → Nat} (tc : TimeConstructible t) {L : Lang}
    (hdec : DecidableInDTM L) (hinfL : IsInfiniteLang L) (hinfC : IsInfiniteLang (complLang L)) :
    IsBiImmuneDTIME t L ↔ IsAEHardDTIME t L :=
  ⟨isBiImmuneDTIME_implies_isAEHardDTIME tc,
   isAEHardDTIME_implies_isBiImmuneDTIME hdec hinfL hinfC⟩

/-- Bi-immunity implies infinite disagreement with every `S ∈ InDTIME t` (and two-sided infinite
intersection with `L` and `complLang L` for every infinite `S ∈ InDTIME t`, when
`LinearOrAbove t`). -/
theorem isBiImmuneDTIME_two_sided_disagreement {t : Nat → Nat} (ht : LinearOrAbove t)
    {L S : Lang} (hbi : IsBiImmuneDTIME t L) (hS : InDTIME t S) :
    IsInfiniteLang (symmDiffLang L S) ∧
    (IsInfiniteLang S →
      IsInfiniteLang (fun x => S x && L x) ∧ IsInfiniteLang (fun x => S x && !L x)) := by
  have htwo : IsInfiniteLang S →
      IsInfiniteLang (fun x => S x && L x) ∧ IsInfiniteLang (fun x => S x && !L x) := by
    intro hinfS
    constructor
    · by_contra hfin
      have ⟨N, hN⟩ := (not_isInfiniteLang_iff_isFiniteLang _).mp hfin
      let S' : Lang := fun x => if N ≤ x.length then S x else false
      have hdiff : IsFiniteLang (symmDiffLang S S') := by
        refine ⟨N, fun x hx => ?_⟩
        simp [symmDiffLang, S', hx]
      have hS'_in : InDTIME t S' := InDTIME.of_finite_symmDiff ht hS hdiff
      have hS'_sub : ∀ x, S' x = true → complLang L x = true := by
        intro x hx
        dsimp [S'] at hx
        split at hx
        · rename_i hge
          have h0 := hN x hge
          simp only [hx, Bool.true_and] at h0
          simp [complLang, h0]
        · exact Bool.noConfusion hx
      rcases hbi.2.2 S' hS'_in hS'_sub with ⟨N', hN'⟩
      rcases hinfS (max N N') with ⟨x, hx, hSx⟩
      have h1 := hN' x (le_trans (le_max_right _ _) hx)
      have h2 : N ≤ x.length := le_trans (le_max_left _ _) hx
      simp [S', h2, hSx] at h1
    · by_contra hfin
      have ⟨N, hN⟩ := (not_isInfiniteLang_iff_isFiniteLang _).mp hfin
      let S' : Lang := fun x => if N ≤ x.length then S x else false
      have hdiff : IsFiniteLang (symmDiffLang S S') := by
        refine ⟨N, fun x hx => ?_⟩
        simp [symmDiffLang, S', hx]
      have hS'_in : InDTIME t S' := InDTIME.of_finite_symmDiff ht hS hdiff
      have hS'_sub : ∀ x, S' x = true → L x = true := by
        intro x hx
        dsimp [S'] at hx
        split at hx
        · rename_i hge
          have h0 := hN x hge
          simp only [hx, Bool.true_and, Bool.not_eq_false'] at h0
          exact h0
        · exact Bool.noConfusion hx
      rcases hbi.1.2 S' hS'_in hS'_sub with ⟨N', hN'⟩
      rcases hinfS (max N N') with ⟨x, hx, hSx⟩
      have h1 := hN' x (le_trans (le_max_right _ _) hx)
      have h2 : N ≤ x.length := le_trans (le_max_left _ _) hx
      simp [S', h2, hSx] at h1
  refine ⟨?_, htwo⟩
  rcases isInfiniteLang_or_compl S with hinfS | hinfSC
  · intro N
    rcases (htwo hinfS).2 N with ⟨x, hx, hboth⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hboth
    exact ⟨x, hx, by simp [symmDiffLang, hboth.1, hboth.2]⟩
  · have hScompl : InDTIME t (complLang S) := hS.compl
    have hbiC : IsBiImmuneDTIME t (complLang L) := ⟨hbi.2, by simpa using hbi.1⟩
    -- Apply the same finite-patching argument to `complLang S`:
    by_contra hfin
    have ⟨N, hN⟩ := (not_isInfiniteLang_iff_isFiniteLang _).mp hfin
    let S' : Lang := fun x => if N ≤ x.length then complLang S x else false
    have hdiff : IsFiniteLang (symmDiffLang (complLang S) S') :=
      ⟨N, fun x hx => by simp [symmDiffLang, S', hx]⟩
    have hS'_in : InDTIME t S' := InDTIME.of_finite_symmDiff ht hScompl hdiff
    have hS'_sub : ∀ x, S' x = true → complLang L x = true := by
      intro x hx
      dsimp [S'] at hx
      split at hx
      · rename_i hge
        have hsd := hN x hge
        unfold symmDiffLang at hsd
        simp only [complLang, Bool.not_eq_true'] at hx ⊢
        cases hLx : L x <;> simp_all
      · exact Bool.noConfusion hx
    rcases hbi.2.2 S' hS'_in hS'_sub with ⟨N', hN'⟩
    rcases hinfSC (max N N') with ⟨x, hx, hSx⟩
    have h1 := hN' x (le_trans (le_max_right _ _) hx)
    have h2 : N ≤ x.length := le_trans (le_max_left _ _) hx
    simp [S', h2, hSx] at h1

/-- Impossibility of disagreeing almost everywhere with EVERY total `DTIME(t)` decider:
since `constFalse` and `constTrue` both lie in `InDTIME t` and partition `Word`, no total
language can agree with both on only finitely many inputs. -/
theorem no_total_lang_disagrees_ae_with_all_fast_machines (t : Nat → Nat) (L : Lang) :
    ¬ (∀ S : Lang, InDTIME t S → IsFiniteLang (fun x => L x == S x)) := by
  intro hall
  rcases hall (fun _ => false) (constLang_inDTIME t false) with ⟨N₁, hN₁⟩
  rcases hall (fun _ => true) (constLang_inDTIME t true) with ⟨N₂, hN₂⟩
  let x : Word := List.replicate (max N₁ N₂) false
  have h1 := hN₁ x (by simp [x])
  have h2 := hN₂ x (by simp [x])
  cases hLx : L x <;> simp [hLx] at h1 h2

end PNP.GHS91AEComplexTimeModelCore
