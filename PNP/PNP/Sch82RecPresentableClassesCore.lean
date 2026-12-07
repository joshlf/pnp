/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Schöning (1982): Concrete Clocked Programs, Recursively Presentable Classes, and Finite-Variation Closure

This module establishes the concrete clocked computational model, polynomial-time many-one
reducibility, and Schöning's two structural axioms (`RecPresentable` and `ClosedUnderFiniteVar`)
underlying our formalization of:

> Uwe Schöning,
> *"A uniform approach to obtain diagonal sets in complexity classes"*,
> *Theoretical Computer Science* **18**(1):95–103 (April 1982),
> `doi:10.1016/0304-3975(82)90114-1`.

This standalone clocked `WordProg` formalization complements `cslib-frontier`'s
`Classes/{RecursivelyPresentable,UniformDiagonalization,Ladner}.lean` by grounding every
enumeration, reduction, gap indicator, completeness theorem, and hierarchy separation in an
explicit step-counted syntax with bijective Gödel coding.

## Main Contents

1. **Binary Words, Self-Delimiting Pairing, Bijective Ranking, and Finite Variations (`Section 1`):**
   - `Word := List Bool`, `Lang := Word → Bool`, `unary`, bit-doubling self-delimiting
     `pairWord`/`unpairWord`, bijective base-2 `rankWord`/`unrankWord`, word enumerators
     `wordsOfLen`/`wordsUpTo`/`wordsStrictlyShorter`, `disjointUnion` (`A₁ ⊕ A₂`),
     `FiniteSymmDiff`, `Nontrivial`, `InfAndCoInf`, and exponential-over-polynomial domination.
2. **Concrete Clocked Word Programs (`WordProg`) and Transducers (`WordTrans`) (`Section 2`):**
   - Deterministic `DFA` runner, multi-head two-way finite automata (`LogSpaceMachine`,
     characterizing `L = DSPACE(log n)`), executable `3-CNF` evaluator (`CNF3`), mutually
     inductive `WordProg` and `WordTrans`, and bijective Gödel coding
     `encodeProg`/`decodeProg`, `encodeTrans`/`decodeTrans`.
3. **Step-Counted Operational Semantics & Soundness Invariants (`Section 3`):**
   - Exact fuel-recursive evaluators `evalWP` and `evalTrans`, prefix-verification loops
     `checkHardRedList` and `checkHardJoinRedList`, self-clocked lookback loop `evalGapLoop`,
     step and output-length bounds (`evalWP_steps_le`, `evalTrans_steps_le`,
     `evalTrans_output_len_le`), and fuel monotonicity (`evalWP_mono`, `evalTrans_mono`).
4. **Concrete Complexity Classes, Reducibility, and Gap-Loop `InP` Verification (`Section 4`):**
   - `DecidableLang`, `InL`, `InP`, `InNP`, `InCoNP`, `InEXP`, `PolyManyOneRed` (`≤_m^p`),
     `InL ⊆ InP ⊆ InNP ⊆ InEXP`, `InP ⊆ InCoNP ⊆ InEXP`, downward closure under `≤_m^p`,
     `sch82GapLang ∈ InP`, `cnfSatLang ∈ InNP`, and `not_inP_implies_infAndCoInf`.
5. **Schöning's Axioms: `RecPresentable` & `ClosedUnderFiniteVar` (`Section 5`):**
   - Defines `RecPresentable`, `ClosedUnderFiniteVar`, `PReducibleTo`, `ClassUnion`,
     `CountableUnion`, and `EffectiveRecPresentableSeq`, and proves
     `RecPresentable ∧ ClosedUnderFiniteVar` for `InL`, `InP`, `InNP`, `InCoNP`, `InEXP`,
     and `PReducibleTo B` (with completeness, `P ≠ EXP`, `HardIn`, and union presentability
     continuing in `PNP.Sch82UniformDiagonalizationCore`).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.Sch82

/-! ## Section 1: Binary Words, Pairing, Bijective Ranking, and Finite Variations -/

/-- Binary strings over `{false, true}` (`0 = false`, `1 = true`). -/
abbrev Word := List Bool

/-- Decision problems represented by their total characteristic predicate `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- A class of decision problems. -/
abbrev LangClass := Lang → Prop

/-- The empty language rejecting every string. -/
def emptyLang : Lang := fun _ => false

/-- The universal language accepting every string. -/
def fullLang : Lang := fun _ => true

/-- Unary string `1^n` of exact length `n`. -/
def unary (n : ℕ) : Word := List.replicate n true

/-- Exact length of `unary n`. -/
@[simp] theorem unary_length (n : ℕ) : (unary n).length = n := List.length_replicate

/-- Count of leading `true` bits in a binary word. -/
def leadingTrues : Word → ℕ
  | [] => 0
  | false :: _ => 0
  | true :: ws => leadingTrues ws + 1

/-- Leading `true`-count of `unary e ++ [false] ++ rest` is exactly `e`. -/
@[simp] theorem leadingTrues_unary_false (e : ℕ) (rest : Word) :
    leadingTrues (unary e ++ false :: rest) = e := by
  induction e with
  | zero => rfl
  | succ k ih =>
    change leadingTrues (true :: (unary k ++ false :: rest)) = k + 1
    simp [leadingTrues, ih]

/-- Self-delimiting bit-doubling pairing of two binary words:
each bit of `u` is doubled (`false ↦ 00`, `true ↦ 11`), followed by delimiter `01`, then `v`. -/
def pairWord : Word → Word → Word
  | [], v => false :: true :: v
  | b :: u, v => b :: b :: pairWord u v

/-- Exact length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 2 + v.length := by
  induction u with
  | nil => simp [pairWord]; omega
  | cons b us ih =>
    simp only [pairWord, List.length_cons, ih]
    omega

/-- Total linear-time inverse of `pairWord`. -/
def unpairWord : Word → Word × Word
  | [] => ([], [])
  | [_] => ([], [])
  | false :: true :: rest => ([], rest)
  | true :: false :: rest => ([], rest)
  | false :: false :: rest =>
    let (u, v) := unpairWord rest
    (false :: u, v)
  | true :: true :: rest =>
    let (u, v) := unpairWord rest
    (true :: u, v)

/-- `unpairWord` is an exact left inverse of `pairWord`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) : unpairWord (pairWord u v) = (u, v) := by
  induction u with
  | nil => rfl
  | cons b us ih =>
    cases b <;> simp [pairWord, unpairWord, ih]

/-- `unpairWord` never increases the sum of component lengths. -/
theorem unpairWord_length_le (w : Word) :
    (unpairWord w).1.length + (unpairWord w).2.length ≤ w.length := by
  match w with
  | [] => simp [unpairWord]
  | [_] => simp [unpairWord]
  | false :: true :: rest => simp [unpairWord]; omega
  | true :: false :: rest => simp [unpairWord]; omega
  | false :: false :: rest =>
    have ih := unpairWord_length_le rest
    simp only [unpairWord, List.length_cons] at ih ⊢
    omega
  | true :: true :: rest =>
    have ih := unpairWord_length_le rest
    simp only [unpairWord, List.length_cons] at ih ⊢
    omega

/-- Left projection length bound for `unpairWord`. -/
theorem unpairWord_fst_length_le (w : Word) : (unpairWord w).1.length ≤ w.length :=
  le_trans (Nat.le_add_right _ _) (unpairWord_length_le w)

/-- Right projection length bound for `unpairWord`. -/
theorem unpairWord_snd_length_le (w : Word) : (unpairWord w).2.length ≤ w.length :=
  le_trans (Nat.le_add_left _ _) (unpairWord_length_le w)

/-- Bijective base-2 ranking of binary words into `ℕ`. -/
def rankWord : Word → ℕ
  | [] => 0
  | b :: w => 2 * rankWord w + (if b then 2 else 1)

/-- Bijective base-2 unranking of `ℕ` onto `Word`. -/
def unrankWord : ℕ → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: unrankWord (n / 2)

/-- `unrankWord` is a left inverse of `rankWord`. -/
@[simp] theorem unrankWord_rankWord (w : Word) : unrankWord (rankWord w) = w := by
  induction w with
  | nil => simp [rankWord, unrankWord]
  | cons b ws ih =>
    cases b
    · change unrankWord (2 * rankWord ws + 1) = false :: ws
      rw [show 2 * rankWord ws + 1 = (2 * rankWord ws) + 1 from rfl, unrankWord]
      have hmod : (2 * rankWord ws) % 2 = 0 := by omega
      have hdiv : (2 * rankWord ws) / 2 = rankWord ws := by omega
      simp [hmod, hdiv, ih]
    · change unrankWord (2 * rankWord ws + 2) = true :: ws
      rw [show 2 * rankWord ws + 2 = (2 * rankWord ws + 1) + 1 from rfl, unrankWord]
      have hmod : (2 * rankWord ws + 1) % 2 = 1 := by omega
      have hdiv : (2 * rankWord ws + 1) / 2 = rankWord ws := by omega
      simp [hmod, hdiv, ih]

/-- `rankWord` is a left inverse of `unrankWord`. -/
@[simp] theorem rankWord_unrankWord (n : ℕ) : rankWord (unrankWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [unrankWord, rankWord]
    | succ m =>
      rw [unrankWord, rankWord]
      rw [ih (m / 2) (by omega)]
      by_cases hodd : m % 2 = 1
      · simp [hodd]; omega
      · have hev : m % 2 = 0 := by omega
        simp [hev]; omega

/-- Length of `unrankWord n` never exceeds `n`. -/
theorem unrankWord_length_le (n : ℕ) : (unrankWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => simp [unrankWord]
    | succ m =>
      rw [unrankWord, List.length_cons]
      have hle := ih (m / 2) (by omega)
      omega

/-- All binary words of exact length `n`. -/
def wordsOfLen : ℕ → List Word
  | 0 => [[]]
  | n + 1 =>
    let prev := wordsOfLen n
    prev.map (false :: ·) ++ prev.map (true :: ·)

/-- Exact count `2^n` of binary words of length `n`. -/
@[simp] theorem wordsOfLen_length (n : ℕ) : (wordsOfLen n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [wordsOfLen, ih, Nat.pow_succ]
    omega

/-- `w ∈ wordsOfLen n` holds iff `w.length = n`. -/
theorem mem_wordsOfLen_iff (n : ℕ) (w : Word) : w ∈ wordsOfLen n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsOfLen]
  | succ k ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [List.length_cons, (ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b bs =>
        have hbs : bs.length = k := by simpa using hlen
        cases b
        · exact Or.inl ⟨bs, (ih bs).mpr hbs, rfl⟩
        · exact Or.inr ⟨bs, (ih bs).mpr hbs, rfl⟩

/-- All binary words of length at most `n`. -/
def wordsUpTo : ℕ → List Word
  | 0 => wordsOfLen 0
  | n + 1 => wordsUpTo n ++ wordsOfLen (n + 1)

/-- `w ∈ wordsUpTo n` holds iff `w.length ≤ n`. -/
theorem mem_wordsUpTo_iff (n : ℕ) (w : Word) : w ∈ wordsUpTo n ↔ w.length ≤ n := by
  induction n with
  | zero => simp [wordsUpTo, mem_wordsOfLen_iff]
  | succ k ih => simp only [wordsUpTo, List.mem_append, ih, mem_wordsOfLen_iff]; omega

/-- `wordsUpTo n` is always nonempty (`[] ∈ wordsUpTo n`). -/
theorem wordsUpTo_length_pos (n : ℕ) : 0 < (wordsUpTo n).length := by
  induction n with
  | zero => simp [wordsUpTo, wordsOfLen]
  | succ k ih => simp only [wordsUpTo, List.length_append]; omega

/-- Upper bound `(wordsUpTo n).length ≤ 2 ^ (n + 1)`. -/
theorem wordsUpTo_length_le (n : ℕ) : (wordsUpTo n).length ≤ 2 ^ (n + 1) := by
  induction n with
  | zero => simp [wordsUpTo, wordsOfLen]
  | succ k ih =>
    simp only [wordsUpTo, List.length_append, wordsOfLen_length]
    have hpow : 2 ^ (k + 2) = 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
    omega

/-- All binary words of length strictly less than `n`. -/
def wordsStrictlyShorter : ℕ → List Word
  | 0 => []
  | n + 1 => wordsUpTo n

/-- `w ∈ wordsStrictlyShorter n` holds iff `w.length < n`. -/
theorem mem_wordsStrictlyShorter_iff (n : ℕ) (w : Word) :
    w ∈ wordsStrictlyShorter n ↔ w.length < n := by
  cases n with
  | zero => simp [wordsStrictlyShorter]
  | succ k => simp only [wordsStrictlyShorter, mem_wordsUpTo_iff]; omega

/-- Disjoint union (marked sum) `A₁ ⊕ A₂`: `0x ∈ A₁ ⊕ A₂ ↔ x ∈ A₁`, `1x ∈ A₁ ⊕ A₂ ↔ x ∈ A₂`,
and `ε ∉ A₁ ⊕ A₂`. -/
def disjointUnion (A₁ A₂ : Lang) : Lang
  | [] => false
  | false :: x => A₁ x
  | true :: x => A₂ x

/-- Two languages agree up to finitely many strings (`FiniteSymmDiff L₁ L₂`) when they
coincide on all sufficiently long strings. -/
def FiniteSymmDiff (L₁ L₂ : Lang) : Prop :=
  ∃ N : ℕ, ∀ x : Word, N < x.length → L₁ x = L₂ x

/-- `FiniteSymmDiff` is reflexive. -/
theorem finiteSymmDiff_refl (L : Lang) : FiniteSymmDiff L L := ⟨0, fun _ _ => rfl⟩

/-- `FiniteSymmDiff` is symmetric. -/
theorem finiteSymmDiff_symm {L₁ L₂ : Lang} (h : FiniteSymmDiff L₁ L₂) : FiniteSymmDiff L₂ L₁ :=
  let ⟨N, hN⟩ := h; ⟨N, fun x hx => (hN x hx).symm⟩

/-- `FiniteSymmDiff` is transitive. -/
theorem finiteSymmDiff_trans {L₁ L₂ L₃ : Lang}
    (h₁₂ : FiniteSymmDiff L₁ L₂) (h₂₃ : FiniteSymmDiff L₂ L₃) : FiniteSymmDiff L₁ L₃ := by
  obtain ⟨N₁, h₁⟩ := h₁₂
  obtain ⟨N₂, h₂⟩ := h₂₃
  refine ⟨max N₁ N₂, fun x hx => ?_⟩
  rw [h₁ x (lt_of_le_of_lt (le_max_left _ _) hx), h₂ x (lt_of_le_of_lt (le_max_right _ _) hx)]

/-- Finite variations commute with `disjointUnion` in the left argument. -/
theorem finiteSymmDiff_disjointUnion_left {L₁ L₂ A : Lang} (h : FiniteSymmDiff L₁ L₂) :
    FiniteSymmDiff (disjointUnion L₁ A) (disjointUnion L₂ A) := by
  obtain ⟨N, hN⟩ := h
  refine ⟨N + 1, fun x hx => ?_⟩
  cases x with
  | nil => simp at hx
  | cons b xs =>
    cases b
    · exact hN xs (by simpa using hx)
    · rfl

/-- A language is nontrivial if it accepts at least one string and rejects at least one string. -/
def Nontrivial (L : Lang) : Prop :=
  (∃ y_t : Word, L y_t = true) ∧ (∃ y_f : Word, L y_f = false)

/-- A language is infinite and co-infinite if for every length cutoff `N`, strings longer than
`N` exist both inside and outside `L`. -/
def InfAndCoInf (L : Lang) : Prop :=
  ∀ N : ℕ, (∃ x : Word, N < x.length ∧ L x = true) ∧ (∃ x : Word, N < x.length ∧ L x = false)

/-- Every infinite and co-infinite language is nontrivial. -/
theorem infAndCoInf_nontrivial {L : Lang} (h : InfAndCoInf L) : Nontrivial L := by
  obtain ⟨⟨yt, _, hyt⟩, ⟨yf, _, hyf⟩⟩ := h 0
  exact ⟨⟨yt, hyt⟩, ⟨yf, hyf⟩⟩

/-- Infinite and co-infinite languages remain infinite and co-infinite under finite variations. -/
theorem infAndCoInf_of_finiteSymmDiff {L₁ L₂ : Lang}
    (h₁ : InfAndCoInf L₁) (hdiff : FiniteSymmDiff L₁ L₂) : InfAndCoInf L₂ := by
  obtain ⟨M, hM⟩ := hdiff
  intro N
  obtain ⟨⟨xt, hxt_len, hxt⟩, ⟨xf, hxf_len, hxf⟩⟩ := h₁ (max N M)
  refine ⟨⟨xt, lt_of_le_of_lt (le_max_left _ _) hxt_len, ?_⟩,
    ⟨xf, lt_of_le_of_lt (le_max_left _ _) hxf_len, ?_⟩⟩
  · rw [← hM xt (lt_of_le_of_lt (le_max_right _ _) hxt_len), hxt]
  · rw [← hM xf (lt_of_le_of_lt (le_max_right _ _) hxf_len), hxf]

/-- Pairing 3 natural numbers via `Nat.pair`. -/
def pairTriple (a b c : ℕ) : ℕ := Nat.pair a (Nat.pair b c)

/-- Inverse of `pairTriple`. -/
def unpairTriple (n : ℕ) : ℕ × ℕ × ℕ :=
  let (a, bc) := Nat.unpair n; let (b, c) := Nat.unpair bc; (a, b, c)

/-- `unpairTriple` inverts `pairTriple`. -/
@[simp] theorem unpairTriple_pairTriple (a b c : ℕ) :
    unpairTriple (pairTriple a b c) = (a, b, c) := by simp [pairTriple, unpairTriple]

/-- Pairing 4 natural numbers via `Nat.pair`. -/
def pairQuad (a b c d : ℕ) : ℕ := Nat.pair a (Nat.pair b (Nat.pair c d))

/-- Inverse of `pairQuad`. -/
def unpairQuad (n : ℕ) : ℕ × ℕ × ℕ × ℕ :=
  let (a, r1) := Nat.unpair n; let (b, r2) := Nat.unpair r1
  let (c, d) := Nat.unpair r2; (a, b, c, d)

/-- `unpairQuad` inverts `pairQuad`. -/
@[simp] theorem unpairQuad_pairQuad (a b c d : ℕ) :
    unpairQuad (pairQuad a b c d) = (a, b, c, d) := by simp [pairQuad, unpairQuad]

/-- Every natural number `m` satisfies `m ≤ 2 ^ m`. -/
theorem nat_le_two_pow (m : ℕ) : m ≤ 2 ^ m := by
  induction m with
  | zero => decide
  | succ k ih =>
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
    rw [Nat.pow_succ]; omega

/-- Every natural number `m ≥ 4` satisfies `m * m ≤ 2 ^ m`. -/
theorem sq_le_two_pow {m : ℕ} (hm : 4 ≤ m) : m * m ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : (k + 1) * (k + 1) ≤ 2 * (k * k) := by nlinarith
    have hpow : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Exponential domination over polynomials with an arbitrary lower bound `N₀`:
for every `N₀, c, k`, there exists `N ≥ N₀` such that `c * (N + 1) ^ k ≤ 2 ^ N`. -/
theorem exists_two_pow_ge_poly (N₀ c k : ℕ) : ∃ N : ℕ, N₀ ≤ N ∧ c * (N + 1) ^ k ≤ 2 ^ N := by
  let b := max (N₀ + 4) (c + 2 * k + 4)
  refine ⟨2 ^ b, le_trans (by omega : N₀ ≤ b) (nat_le_two_pow b), ?_⟩
  have hb4 : 4 ≤ b := by omega
  have hc_le : c ≤ 2 ^ b := le_trans (by omega : c ≤ b) (nat_le_two_pow b)
  have hN1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
    have hpos : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
    have : 2 ^ (b + 1) = 2 ^ b + 2 ^ b := by ring
    omega
  have hmul : c * (2 ^ b + 1) ^ k ≤ 2 ^ b * (2 ^ (b + 1)) ^ k :=
    Nat.mul_le_mul hc_le (Nat.pow_le_pow_left hN1 k)
  have hcomb : 2 ^ b * (2 ^ (b + 1)) ^ k = 2 ^ (b + (b + 1) * k) := by
    rw [← Nat.pow_mul, ← Nat.pow_add]
  have hexp_le : b + (b + 1) * k ≤ 2 ^ b := by
    have hsq : b * b ≤ 2 ^ b := sq_le_two_pow hb4
    have h2k : 2 * k + 1 ≤ b := by omega
    nlinarith
  calc
    c * (2 ^ b + 1) ^ k ≤ 2 ^ b * (2 ^ (b + 1)) ^ k := hmul
    _ = 2 ^ (b + (b + 1) * k) := hcomb
    _ ≤ 2 ^ (2 ^ b) := Nat.pow_le_pow_right (by decide) hexp_le

/-- Polynomial closure under composition: `(a * (n + 1) ^ p + b) ^ q` is bounded by a
single-term polynomial in `n + 1`. -/
theorem poly_pow_bound (a b p q n : ℕ) :
    (a * (n + 1) ^ p + b) ^ q ≤ (a + b) ^ q * (n + 1) ^ (p * q) := by
  have h1 : 1 ≤ (n + 1) ^ p := Nat.one_le_pow p (n + 1) (Nat.succ_pos n)
  have hbase : a * (n + 1) ^ p + b ≤ (a + b) * (n + 1) ^ p := by nlinarith
  calc
    (a * (n + 1) ^ p + b) ^ q ≤ ((a + b) * (n + 1) ^ p) ^ q := Nat.pow_le_pow_left hbase q
    _ = (a + b) ^ q * ((n + 1) ^ p) ^ q := Nat.mul_pow _ _ _
    _ = (a + b) ^ q * (n + 1) ^ (p * q) := by rw [← Nat.pow_mul]

/-- Exact lookup in a finite `Word × Bool` association table (default `false`). -/
def lookupBoolTable : List (Word × Bool) → Word → Bool
  | [], _ => false
  | (k, v) :: rest, x => if k == x then v else lookupBoolTable rest x

/-- Build an exact finite lookup table for `L` on all words of length `< cutoff`. -/
def buildBoolTable (L : Lang) (cutoff : ℕ) : List (Word × Bool) :=
  (wordsStrictlyShorter cutoff).map (fun w => (w, L w))

/-- Looking up `x` in `buildBoolTable L cutoff` returns `L x` whenever `x.length < cutoff`. -/
theorem lookupBoolTable_buildBoolTable (L : Lang) (cutoff : ℕ) {x : Word}
    (hx : x.length < cutoff) :
    lookupBoolTable (buildBoolTable L cutoff) x = L x := by
  have hgen : ∀ (ws : List Word), x ∈ ws →
      lookupBoolTable (ws.map (fun w => (w, L w))) x = L x := by
    intro ws; induction ws with
    | nil => intro h; cases h
    | cons w ws ih =>
      intro hmem; simp only [List.map_cons, lookupBoolTable]
      by_cases heq : w = x
      · subst heq; simp
      · have hbeq : (w == x) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd rfl heq
        · exact ih hrest
  exact hgen (wordsStrictlyShorter cutoff) ((mem_wordsStrictlyShorter_iff cutoff x).mpr hx)

/-- Exact lookup in a finite `Word × Word` association table (default `[]`). -/
def lookupWordTable : List (Word × Word) → Word → Word
  | [], _ => []
  | (k, v) :: rest, x => if k == x then v else lookupWordTable rest x

/-- Build an exact finite word lookup table for `f : Word → Word` on all words of length `< cutoff`. -/
def buildWordTable (f : Word → Word) (cutoff : ℕ) : List (Word × Word) :=
  (wordsStrictlyShorter cutoff).map (fun w => (w, f w))

/-- Looking up `x` in `buildWordTable f cutoff` returns `f x` whenever `x.length < cutoff`. -/
theorem lookupWordTable_buildWordTable (f : Word → Word) (cutoff : ℕ) {x : Word}
    (hx : x.length < cutoff) :
    lookupWordTable (buildWordTable f cutoff) x = f x := by
  have hgen : ∀ (ws : List Word), x ∈ ws →
      lookupWordTable (ws.map (fun w => (w, f w))) x = f x := by
    intro ws; induction ws with
    | nil => intro h; cases h
    | cons w ws ih =>
      intro hmem; simp only [List.map_cons, lookupWordTable]
      by_cases heq : w = x
      · subst heq; simp
      · have hbeq : (w == x) = false := beq_false_of_ne heq
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
        rcases List.mem_cons.mp hmem with rfl | hrest
        · exact absurd rfl heq
        · exact ih hrest
  exact hgen (wordsStrictlyShorter cutoff) ((mem_wordsStrictlyShorter_iff cutoff x).mpr hx)

/-- Maximum length of values stored in a `Word × Word` table. -/
def maxWordTableValLen : List (Word × Word) → ℕ
  | [] => 0
  | (_, v) :: rest => max v.length (maxWordTableValLen rest)

/-- Any lookup in `tbl` returns a word of length at most `maxWordTableValLen tbl`. -/
theorem lookupWordTable_length_le (tbl : List (Word × Word)) (x : Word) :
    (lookupWordTable tbl x).length ≤ maxWordTableValLen tbl := by
  induction tbl with
  | nil => simp [lookupWordTable, maxWordTableValLen]
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩; simp only [lookupWordTable, maxWordTableValLen]
    by_cases heq : (k == x) = true
    · simp only [heq, ↓reduceIte]; exact le_max_left _ _
    · simp only [heq, ↓reduceIte]; exact le_trans ih (le_max_right _ _)

/-! ## Section 2: Machine Components, `WordProg`, `WordTrans`, and Bijective Gödel Coding -/

/-- Execute a finite-state DFA encoded by `numStates`, transition tables `trans0`/`trans1`,
and acceptance vector `accept` on binary word `x` starting from state `0`. -/
def runDFATable (numStates : ℕ) (trans0 trans1 : List ℕ) (accept : List Bool) (x : Word) : Bool :=
  if numStates = 0 then false
  else
    let finalState := x.foldl (fun st b => (if b then trans1 else trans0).getD st 0 % numStates) 0
    accept.getD finalState false

/-- Multi-head two-way deterministic finite automaton (`2DFA(k)` with constant finite-control
prefix lookup), characterizing deterministic log-space `L = DSPACE(log n)` (Hartmanis 1972). -/
structure LogSpaceMachine where
  -- Number of finite control states (actual state count is `numStates + 1`).
  numStates : ℕ
  -- Number of two-way read-only input heads (`k`).
  numHeads : ℕ
  -- Transition table indexed by `Nat.pair state symCode`.
  table : List ℕ
  -- Halting accepting state flags.
  accept : List Bool
  -- Halting rejecting state flags.
  reject : List Bool
  -- Constant finite-control prefix cutoff (`O(1)` space).
  prefixCutoff : ℕ
  -- Constant finite-control lookup table for strings shorter than `prefixCutoff`.
  prefixTable : List (Word × Bool)
  deriving Repr, DecidableEq

/-- Symbol code under head position `pos` on input `x` (`0` = endmarker, `1` = `false`, `2` = `true`). -/
def tapeSymCode (x : Word) (pos : ℕ) : ℕ :=
  if pos = 0 then 0
  else
    match x[pos - 1]? with
    | none => 0
    | some false => 1
    | some true => 2

/-- Encode the tuple of symbols under all heads in base 3. -/
def encodeHeadSyms (x : Word) : List ℕ → ℕ
  | [] => 0
  | pos :: rest => tapeSymCode x pos + 3 * encodeHeadSyms x rest

/-- Update head positions according to base-3 movement codes (`0` = left, `1` = stay, `2` = right). -/
def updateHeadPositions (maxPos : ℕ) : List ℕ → ℕ → List ℕ
  | [], _ => []
  | pos :: rest, code =>
    let nextPos := match code % 3 with | 0 => pos - 1 | 1 => pos | _ => min (pos + 1) maxPos
    nextPos :: updateHeadPositions maxPos rest (code / 3)

/-- Run the multi-head 2DFA transition loop for at most `steps` steps. -/
def runLogSpaceLoop (M : LogSpaceMachine) (x : Word) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => false
  | steps + 1, st, heads =>
    if M.accept.getD st false then true
    else if M.reject.getD st false then false
    else
      let entry := M.table.getD (Nat.pair st (encodeHeadSyms x heads)) 0
      let (nextSt, movesCode) := Nat.unpair entry
      runLogSpaceLoop M x steps (nextSt % (M.numStates + 1))
        (updateHeadPositions (x.length + 1) heads movesCode)

/-- Polynomial configuration-bounded step budget of `LogSpaceMachine` on inputs of length `n`. -/
def LogSpaceMachine.stepBound (M : LogSpaceMachine) (n : ℕ) : ℕ :=
  (M.numStates + 1) * (n + 2) ^ M.numHeads + n + 2

/-- Total polynomial-time decision procedure for a `LogSpaceMachine`. -/
def runLogSpace (M : LogSpaceMachine) (x : Word) : Bool :=
  if x.length < M.prefixCutoff then lookupBoolTable M.prefixTable x
  else
    runLogSpaceLoop M x ((M.numStates + 1) * (x.length + 2) ^ M.numHeads + 1) 0
      (List.replicate M.numHeads (min 1 (x.length + 1)))

/-- A propositional literal `(varIdx, positive)`. -/
abbrev Literal := ℕ × Bool

/-- A 3-CNF clause consisting of three literals. -/
abbrev Clause3 := Literal × Literal × Literal

/-- A 3-CNF formula represented as a list of 3-clauses. -/
abbrev CNF3 := List Clause3

/-- Evaluate a literal under assignment word `asgn`. -/
def evalLiteral (asgn : Word) (lit : Literal) : Bool := asgn.getD lit.1 false == lit.2

/-- Evaluate a 3-CNF clause under `asgn`. -/
def evalClause3 (asgn : Word) (c : Clause3) : Bool :=
  evalLiteral asgn c.1 || evalLiteral asgn c.2.1 || evalLiteral asgn c.2.2

/-- Evaluate a 3-CNF formula under `asgn`. -/
def evalCNF3 (asgn : Word) (φ : CNF3) : Bool := φ.all (evalClause3 asgn)

/-- Bijective encoding of `List ℕ` into `ℕ`. -/
def encodeListNat : List ℕ → ℕ
  | [] => 0
  | x :: xs => Nat.pair x (encodeListNat xs) + 1

/-- Left inverse of `encodeListNat`. -/
def decodeListNat (n : ℕ) : List ℕ :=
  match n with
  | 0 => []
  | m + 1 =>
    let x := (Nat.unpair m).1; let rest := (Nat.unpair m).2
    have _h : rest < m + 1 := Nat.lt_succ_of_le (Nat.unpair_right_le m)
    x :: decodeListNat rest
termination_by n

/-- `decodeListNat` inverts `encodeListNat`. -/
@[simp] theorem decodeListNat_encodeListNat (xs : List ℕ) :
    decodeListNat (encodeListNat xs) = xs := by
  induction xs with
  | nil => simp [encodeListNat, decodeListNat]
  | cons x xs ih => simp [encodeListNat, decodeListNat, ih]

/-- Bijective encoding of `List Bool` into `ℕ`. -/
def encodeListBool (bs : List Bool) : ℕ :=
  encodeListNat (bs.map fun b => if b then 1 else 0)

/-- Left inverse of `encodeListBool`. -/
def decodeListBool (n : ℕ) : List Bool := (decodeListNat n).map (fun k => decide (k = 1))

/-- `decodeListBool` inverts `encodeListBool`. -/
@[simp] theorem decodeListBool_encodeListBool (bs : List Bool) :
    decodeListBool (encodeListBool bs) = bs := by
  simp only [decodeListBool, encodeListBool, decodeListNat_encodeListNat, List.map_map]
  have hfn : ((fun k => decide (k = 1)) ∘ (fun b => if b then 1 else 0)) = id := by
    funext b; cases b <;> rfl
  rw [hfn, List.map_id]

/-- Bijective encoding of `List (Word × Bool)` into `ℕ`. -/
def encodeWordBoolTable (tbl : List (Word × Bool)) : ℕ :=
  encodeListNat (tbl.map fun p => Nat.pair (rankWord p.1) (if p.2 then 1 else 0))

/-- Left inverse of `encodeWordBoolTable`. -/
def decodeWordBoolTable (n : ℕ) : List (Word × Bool) :=
  (decodeListNat n).map fun k => let (r, b) := Nat.unpair k; (unrankWord r, decide (b = 1))

/-- `decodeWordBoolTable` inverts `encodeWordBoolTable`. -/
@[simp] theorem decodeWordBoolTable_encodeWordBoolTable (tbl : List (Word × Bool)) :
    decodeWordBoolTable (encodeWordBoolTable tbl) = tbl := by
  simp only [decodeWordBoolTable, encodeWordBoolTable, decodeListNat_encodeListNat, List.map_map]
  have hfn :
      ((fun k => let p := Nat.unpair k; (unrankWord p.1, decide (p.2 = 1))) ∘
        (fun p : Word × Bool => Nat.pair (rankWord p.1) (if p.2 then 1 else 0))) = id := by
    funext ⟨w, b⟩; cases b <;> simp
  rw [hfn, List.map_id]

/-- Bijective encoding of `List (Word × Word)` into `ℕ`. -/
def encodeWordWordTable (tbl : List (Word × Word)) : ℕ :=
  encodeListNat (tbl.map fun p => Nat.pair (rankWord p.1) (rankWord p.2))

/-- Left inverse of `encodeWordWordTable`. -/
def decodeWordWordTable (n : ℕ) : List (Word × Word) :=
  (decodeListNat n).map fun k => let (r1, r2) := Nat.unpair k; (unrankWord r1, unrankWord r2)

/-- `decodeWordWordTable` inverts `encodeWordWordTable`. -/
@[simp] theorem decodeWordWordTable_encodeWordWordTable (tbl : List (Word × Word)) :
    decodeWordWordTable (encodeWordWordTable tbl) = tbl := by
  simp only [decodeWordWordTable, encodeWordWordTable, decodeListNat_encodeListNat, List.map_map]
  have hfn :
      ((fun k => let p := Nat.unpair k; (unrankWord p.1, unrankWord p.2)) ∘
        (fun p : Word × Word => Nat.pair (rankWord p.1) (rankWord p.2))) = id := by
    funext ⟨w1, w2⟩; simp
  rw [hfn, List.map_id]

/-- Bijective encoding of `LogSpaceMachine` into `ℕ`. -/
def encodeLogSpace (M : LogSpaceMachine) : ℕ :=
  Nat.pair M.numStates
    (Nat.pair M.numHeads
      (Nat.pair (encodeListNat M.table)
        (Nat.pair (encodeListBool M.accept)
          (Nat.pair (encodeListBool M.reject)
            (Nat.pair M.prefixCutoff (encodeWordBoolTable M.prefixTable))))))

/-- Left inverse of `encodeLogSpace`. -/
def decodeLogSpace (n : ℕ) : LogSpaceMachine :=
  let (ns, r1) := Nat.unpair n; let (nh, r2) := Nat.unpair r1
  let (tb, r3) := Nat.unpair r2; let (ac, r4) := Nat.unpair r3
  let (rj, r5) := Nat.unpair r4; let (pc, pt) := Nat.unpair r5
  { numStates := ns, numHeads := nh, table := decodeListNat tb,
    accept := decodeListBool ac, reject := decodeListBool rj,
    prefixCutoff := pc, prefixTable := decodeWordBoolTable pt }

/-- `decodeLogSpace` inverts `encodeLogSpace`. -/
@[simp] theorem decodeLogSpace_encodeLogSpace (M : LogSpaceMachine) :
    decodeLogSpace (encodeLogSpace M) = M := by cases M; simp [encodeLogSpace, decodeLogSpace]

/-- Encode a single literal into `ℕ`. -/
def encodeLit (l : Literal) : ℕ := Nat.pair l.1 (if l.2 then 1 else 0)

/-- Decode a literal from `ℕ`. -/
def decodeLit (n : ℕ) : Literal := let (v, b) := Nat.unpair n; (v, decide (b = 1))

/-- `decodeLit` inverts `encodeLit`. -/
@[simp] theorem decodeLit_encodeLit (l : Literal) : decodeLit (encodeLit l) = l := by
  rcases l with ⟨v, b⟩; cases b <;> simp [encodeLit, decodeLit]

/-- Encode a `CNF3` formula into `ℕ`. -/
def encodeCNF3Nat (φ : CNF3) : ℕ :=
  encodeListNat (φ.map fun c => pairTriple (encodeLit c.1) (encodeLit c.2.1) (encodeLit c.2.2))

/-- Decode a `CNF3` formula from `ℕ`. -/
def decodeCNF3Nat (n : ℕ) : CNF3 :=
  (decodeListNat n).map fun k =>
    let (a, b, c) := unpairTriple k; (decodeLit a, decodeLit b, decodeLit c)

/-- `decodeCNF3Nat` inverts `encodeCNF3Nat`. -/
@[simp] theorem decodeCNF3Nat_encodeCNF3Nat (φ : CNF3) :
    decodeCNF3Nat (encodeCNF3Nat φ) = φ := by
  simp only [decodeCNF3Nat, encodeCNF3Nat, decodeListNat_encodeListNat, List.map_map]
  have hfn :
      ((fun k => let t := unpairTriple k; (decodeLit t.1, decodeLit t.2.1, decodeLit t.2.2)) ∘
        (fun c : Clause3 => pairTriple (encodeLit c.1) (encodeLit c.2.1) (encodeLit c.2.2))) = id := by
    funext ⟨l1, l2, l3⟩; simp
  rw [hfn, List.map_id]

/-- Encode a `(numVars, φ)` 3-CNF instance into a binary word of length at least `numVars`. -/
def encodeCNF3Inst (numVars : ℕ) (φ : CNF3) : Word :=
  pairWord (unary numVars) (unrankWord (encodeCNF3Nat φ))

/-- Concrete executable 3-CNF satisfiability language: accepts `x` iff some assignment word `w`
of length at most `|x|` satisfies the decoded 3-CNF formula in `(unpairWord x).2`. -/
def cnfSatLang (x : Word) : Bool :=
  (wordsUpTo x.length).any (fun w => evalCNF3 w (decodeCNF3Nat (rankWord (unpairWord x).2)))

-- Mutually inductive concrete clocked word decision programs and transducers.
mutual
  /-- Concrete deterministic clocked word decision programs with bijective Gödel coding. -/
  inductive WordProg : Type where
    -- Constant Boolean decider.
    | constB (b : Bool)
    -- Conditional branching combinator `if c(x) then p(x) else t(x)`.
    | iteP (c p t : WordProg)
    -- Concrete finite-state deterministic automaton (`DFA`).
    | dfaProg (numStates : ℕ) (trans0 trans1 : List ℕ) (accept : List Bool)
    -- Concrete multi-head 2DFA log-space machine (`L = DSPACE(log n)`).
    | logSpaceProg (M : LogSpaceMachine)
    -- Finite prefix-patch wrapper replacing `base` on inputs of length `< cutoff`.
    | patchFinite (cutoff : ℕ) (table : List (Word × Bool)) (base : WordProg)
    -- Precomposition `x ↦ p(f(x))` with a concrete transducer `f`.
    | precompTrans (f : WordTrans) (p : WordProg)
    -- Universal exponential-clocked simulator on `pairWord (unary e) (pairWord u (unary m))`.
    | univExpSim
    -- Universal `NP` verifier on `pairWord (pairWord (unary e) (pairWord u (unary m))) w`.
    | univNPVerifier
    -- Unconditional `EXP \ P` diagonalizer inverting `decodeProg (leadingTrues x)` at `2^|x|`.
    | expDiagProg
    -- Total universal enumerator for `InP`.
    | polyEnumProg
    -- Total universal enumerator for `InNP` via bounded witness enumeration.
    | npEnumProg
    -- Total universal enumerator for `InEXP`.
    | expEnumProg
    -- Total universal enumerator for `InL`.
    | logSpaceEnumProg
    -- Total universal enumerator for `PReducibleTo B` given a total decider `pB` for `B`.
    | pRedEnumProg (pB : WordProg)
    -- Schöning prefix-checking enumerator for `HardIn 𝒞 A := {L ∈ 𝒞 | A ≤_m^p L}`.
    | hardEnumProg (pA uC : WordProg)
    -- Prefix-checking enumerator for `HardJoinIn 𝒞 B A := {L ∈ 𝒞 | B ≤_m^p L ⊕ A}`.
    | hardJoinEnumProg (pB pA uC : WordProg)
    -- Schöning (1982) self-clocked lookback gap indicator deciding `gapSet ∈ InP`.
    | sch82GapProg (pA₁ pA₂ pU₁ pU₂ : WordProg)
    -- Polynomial-time verifier checking `(unpairWord x).2` satisfies the decoded 3-CNF formula.
    | cnfSatCheck
    -- Witness-length and step-budget guard on `pairWord u w` locking `p` to `c * (|u| + 1)^k`.
    | boundSnd (c k : ℕ) (p : WordProg)
    deriving Repr

  /-- Concrete deterministic clocked polynomial-time word transducers (`Word → Word`). -/
  inductive WordTrans : Type where
    -- Identity transducer `x ↦ x`.
    | idT
    -- Constant transducer `x ↦ w`.
    | constT (w : Word)
    -- Prepend one fixed bit `x ↦ b :: x`.
    | prependBitT (b : Bool)
    -- Drop the first bit (`[] ↦ []`, `b :: xs ↦ xs`).
    | tailT
    -- Conditional transducer `x ↦ if cond(x) then f₁(x) else f₂(x)`.
    | iteT (cond : WordProg) (f₁ f₂ : WordTrans)
    -- Sequential composition `x ↦ g(f(x))`.
    | compT (g f : WordTrans)
    -- Finite prefix-patch transducer replacing `base` on inputs of length `< cutoff`.
    | patchFiniteT (cutoff : ℕ) (table : List (Word × Word)) (base : WordTrans)
    -- Polynomial-time universal padding `x ↦ pairWord (unary e) (pairWord x (unary (c*(|x|+1)^k)))`.
    | padUniversalT (e c k : ℕ)
    -- Effective countable-union reindexing `pairWord (unary m) x ↦ pairWord (unary k) (pairWord (unary i) x)`.
    | reIndexPairT
    -- Left projection `w ↦ (unpairWord w).1`.
    | projLeftT
    -- Right projection `w ↦ (unpairWord w).2`.
    | projRightT
    -- Pair with a fixed left tag `x ↦ pairWord u x`.
    | pairLeftConstT (u : Word)
    -- Polynomial-clocked totalized simulator of `decodeTrans j` at budget `c * (|x| + 1)^k`.
    | clockedTrans (j c k : ℕ)
    -- Apply `f` to the left component of a pair: `pairWord x w ↦ pairWord (f x) w`.
    | mapLeftT (f : WordTrans)
    deriving Repr
end

/-- Derived Boolean negation combinator `¬p`. -/
def notP (p : WordProg) : WordProg := .iteP p (.constB false) (.constB true)

/-- Derived Boolean conjunction combinator `p ∧ q`. -/
def andP (p q : WordProg) : WordProg := .iteP p q (.constB false)

/-- Derived Boolean disjunction combinator `p ∨ q`. -/
def orP (p q : WordProg) : WordProg := .iteP p (.constB true) q

/-- DFA testing whether a word is empty (`[]`). -/
def isEmptyProg : WordProg := .dfaProg 2 [1, 1] [1, 1] [true, false]

/-- DFA testing whether a word begins with `true` (`true :: _`). -/
def startsWithTrueProg : WordProg := .dfaProg 3 [1, 1, 2] [2, 1, 2] [false, false, true]

/-- Derived case-split transducer on the leading bit (`[]`, `false :: xs`, `true :: xs`). -/
def branchBitT (fE fF fT : WordTrans) : WordTrans :=
  .iteT isEmptyProg fE (.iteT startsWithTrueProg (.compT fT .tailT) (.compT fF .tailT))

/-- Number of tag slots for `WordProg` Gödel numbering. -/
def progTagMod : ℕ := 20

/-- Number of tag slots for `WordTrans` Gödel numbering. -/
def transTagMod : ℕ := 14

-- Mutual Gödel encoders for `WordProg` and `WordTrans`.
mutual
  /-- Bijective Gödel numbering of `WordProg` into `ℕ`. -/
  def encodeProg : WordProg → ℕ
    | .constB false => 0
    | .constB true => 1
    | .iteP c p t => 2 + progTagMod * pairTriple (encodeProg c) (encodeProg p) (encodeProg t)
    | .dfaProg ns t0 t1 acc =>
      3 + progTagMod * pairQuad ns (encodeListNat t0) (encodeListNat t1) (encodeListBool acc)
    | .logSpaceProg M => 4 + progTagMod * encodeLogSpace M
    | .patchFinite co tbl base =>
      5 + progTagMod * pairTriple co (encodeWordBoolTable tbl) (encodeProg base)
    | .precompTrans f p => 6 + progTagMod * Nat.pair (encodeTrans f) (encodeProg p)
    | .univExpSim => 7
    | .univNPVerifier => 8
    | .expDiagProg => 9
    | .polyEnumProg => 10
    | .npEnumProg => 11
    | .expEnumProg => 12
    | .logSpaceEnumProg => 13
    | .pRedEnumProg pB => 14 + progTagMod * encodeProg pB
    | .hardEnumProg pA uC => 15 + progTagMod * Nat.pair (encodeProg pA) (encodeProg uC)
    | .hardJoinEnumProg pB pA uC =>
      16 + progTagMod * pairTriple (encodeProg pB) (encodeProg pA) (encodeProg uC)
    | .sch82GapProg pA₁ pA₂ pU₁ pU₂ =>
      17 + progTagMod * pairQuad (encodeProg pA₁) (encodeProg pA₂) (encodeProg pU₁) (encodeProg pU₂)
    | .cnfSatCheck => 18
    | .boundSnd c k p => 19 + progTagMod * pairTriple c k (encodeProg p)

  /-- Bijective Gödel numbering of `WordTrans` into `ℕ`. -/
  def encodeTrans : WordTrans → ℕ
    | .idT => 0
    | .constT w => 1 + transTagMod * rankWord w
    | .prependBitT b => 2 + transTagMod * (if b then 1 else 0)
    | .tailT => 3
    | .iteT cond f₁ f₂ =>
      4 + transTagMod * pairTriple (encodeProg cond) (encodeTrans f₁) (encodeTrans f₂)
    | .compT g f => 5 + transTagMod * Nat.pair (encodeTrans g) (encodeTrans f)
    | .patchFiniteT co tbl base =>
      6 + transTagMod * pairTriple co (encodeWordWordTable tbl) (encodeTrans base)
    | .padUniversalT e c k => 7 + transTagMod * pairTriple e c k
    | .reIndexPairT => 8
    | .projLeftT => 9
    | .projRightT => 10
    | .pairLeftConstT u => 11 + transTagMod * rankWord u
    | .clockedTrans j c k => 12 + transTagMod * pairTriple j c k
    | .mapLeftT f => 13 + transTagMod * encodeTrans f
end

/-- Non-recursive one-step Gödel decoder for `WordProg`. -/
def decodeProgStep (n : ℕ)
    (recP : (m : ℕ) → m < n → WordProg) (recT : (m : ℕ) → m < n → WordTrans) : WordProg :=
  let tag := n % progTagMod; let pay := n / progTagMod
  if hpay : pay < n then
    match tag with
    | 0 => .constB false
    | 1 => .constB true
    | 2 =>
      let a := (Nat.unpair pay).1; let bc := (Nat.unpair pay).2
      let b := (Nat.unpair bc).1; let c := (Nat.unpair bc).2
      have hbc : bc ≤ pay := Nat.unpair_right_le pay
      .iteP (recP a (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recP b (lt_of_le_of_lt (le_trans (Nat.unpair_left_le bc) hbc) hpay))
        (recP c (lt_of_le_of_lt (le_trans (Nat.unpair_right_le bc) hbc) hpay))
    | 3 =>
      let (ns, t0, t1, acc) := unpairQuad pay
      .dfaProg ns (decodeListNat t0) (decodeListNat t1) (decodeListBool acc)
    | 4 => .logSpaceProg (decodeLogSpace pay)
    | 5 =>
      let co := (Nat.unpair pay).1; let tb_b := (Nat.unpair pay).2
      let tb := (Nat.unpair tb_b).1; let b := (Nat.unpair tb_b).2
      .patchFinite co (decodeWordBoolTable tb)
        (recP b (lt_of_le_of_lt (le_trans (Nat.unpair_right_le tb_b) (Nat.unpair_right_le pay)) hpay))
    | 6 =>
      let f := (Nat.unpair pay).1; let p := (Nat.unpair pay).2
      .precompTrans (recT f (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recP p (lt_of_le_of_lt (Nat.unpair_right_le pay) hpay))
    | 7 => .univExpSim
    | 8 => .univNPVerifier
    | 9 => .expDiagProg
    | 10 => .polyEnumProg
    | 11 => .npEnumProg
    | 12 => .expEnumProg
    | 13 => .logSpaceEnumProg
    | 14 => .pRedEnumProg (recP pay hpay)
    | 15 =>
      let a := (Nat.unpair pay).1; let u := (Nat.unpair pay).2
      .hardEnumProg (recP a (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recP u (lt_of_le_of_lt (Nat.unpair_right_le pay) hpay))
    | 16 =>
      let b := (Nat.unpair pay).1; let au := (Nat.unpair pay).2
      let a := (Nat.unpair au).1; let u := (Nat.unpair au).2
      have hau : au ≤ pay := Nat.unpair_right_le pay
      .hardJoinEnumProg (recP b (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recP a (lt_of_le_of_lt (le_trans (Nat.unpair_left_le au) hau) hpay))
        (recP u (lt_of_le_of_lt (le_trans (Nat.unpair_right_le au) hau) hpay))
    | 17 =>
      let a1 := (Nat.unpair pay).1; let r1 := (Nat.unpair pay).2
      let a2 := (Nat.unpair r1).1; let r2 := (Nat.unpair r1).2
      let u1 := (Nat.unpair r2).1; let u2 := (Nat.unpair r2).2
      have hr1 : r1 ≤ pay := Nat.unpair_right_le pay
      have hr2 : r2 ≤ pay := le_trans (Nat.unpair_right_le r1) hr1
      .sch82GapProg
        (recP a1 (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recP a2 (lt_of_le_of_lt (le_trans (Nat.unpair_left_le r1) hr1) hpay))
        (recP u1 (lt_of_le_of_lt (le_trans (Nat.unpair_left_le r2) hr2) hpay))
        (recP u2 (lt_of_le_of_lt (le_trans (Nat.unpair_right_le r2) hr2) hpay))
    | 18 => .cnfSatCheck
    | 19 =>
      let c := (Nat.unpair pay).1; let kp := (Nat.unpair pay).2
      let k := (Nat.unpair kp).1; let p := (Nat.unpair kp).2
      .boundSnd c k
        (recP p (lt_of_le_of_lt (le_trans (Nat.unpair_right_le kp) (Nat.unpair_right_le pay)) hpay))
    | _ => .constB false
  else .constB false

/-- Non-recursive one-step Gödel decoder for `WordTrans`. -/
def decodeTransStep (n : ℕ)
    (recP : (m : ℕ) → m < n → WordProg) (recT : (m : ℕ) → m < n → WordTrans) : WordTrans :=
  let tag := n % transTagMod; let pay := n / transTagMod
  if hpay : pay < n then
    match tag with
    | 0 => .idT
    | 1 => .constT (unrankWord pay)
    | 2 => .prependBitT (decide (pay = 1))
    | 3 => .tailT
    | 4 =>
      let c := (Nat.unpair pay).1; let ff := (Nat.unpair pay).2
      let f1 := (Nat.unpair ff).1; let f2 := (Nat.unpair ff).2
      have hff : ff ≤ pay := Nat.unpair_right_le pay
      .iteT (recP c (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recT f1 (lt_of_le_of_lt (le_trans (Nat.unpair_left_le ff) hff) hpay))
        (recT f2 (lt_of_le_of_lt (le_trans (Nat.unpair_right_le ff) hff) hpay))
    | 5 =>
      let g := (Nat.unpair pay).1; let f := (Nat.unpair pay).2
      .compT (recT g (lt_of_le_of_lt (Nat.unpair_left_le pay) hpay))
        (recT f (lt_of_le_of_lt (Nat.unpair_right_le pay) hpay))
    | 6 =>
      let co := (Nat.unpair pay).1; let tb_b := (Nat.unpair pay).2
      let tb := (Nat.unpair tb_b).1; let b := (Nat.unpair tb_b).2
      .patchFiniteT co (decodeWordWordTable tb)
        (recT b (lt_of_le_of_lt (le_trans (Nat.unpair_right_le tb_b) (Nat.unpair_right_le pay)) hpay))
    | 7 => let (e, c, k) := unpairTriple pay; .padUniversalT e c k
    | 8 => .reIndexPairT
    | 9 => .projLeftT
    | 10 => .projRightT
    | 11 => .pairLeftConstT (unrankWord pay)
    | 12 => let (j, c, k) := unpairTriple pay; .clockedTrans j c k
    | 13 => .mapLeftT (recT pay hpay)
    | _ => .idT
  else .idT

/-- Simultaneous Gödel decoder constructed by well-founded recursion on `ℕ`. -/
def decodeBoth : ℕ → WordProg × WordTrans :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    (decodeProgStep n (fun m hm => (ih m hm).1) (fun m hm => (ih m hm).2),
     decodeTransStep n (fun m hm => (ih m hm).1) (fun m hm => (ih m hm).2))

/-- Total Gödel decoder `ℕ → WordProg` left-inverting `encodeProg`. -/
def decodeProg (n : ℕ) : WordProg := (decodeBoth n).1

/-- Total Gödel decoder `ℕ → WordTrans` left-inverting `encodeTrans`. -/
def decodeTrans (n : ℕ) : WordTrans := (decodeBoth n).2

/-- Exact unfolding equation for `decodeProg`. -/
theorem decodeProg_eq (n : ℕ) :
    decodeProg n = decodeProgStep n (fun m _ => decodeProg m) (fun m _ => decodeTrans m) := by
  unfold decodeProg decodeTrans decodeBoth; rw [WellFounded.fix_eq]

/-- Exact unfolding equation for `decodeTrans`. -/
theorem decodeTrans_eq (n : ℕ) :
    decodeTrans n = decodeTransStep n (fun m _ => decodeProg m) (fun m _ => decodeTrans m) := by
  unfold decodeProg decodeTrans decodeBoth; rw [WellFounded.fix_eq]

/-- Modular arithmetic helper for tag extraction. -/
theorem mod_tag_add_mul {m t pay : ℕ} (ht : t < m) : (t + m * pay) % m = t := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ht]

/-- Division helper for payload extraction. -/
theorem div_tag_add_mul {m t pay : ℕ} (ht : t < m) : (t + m * pay) / m = pay := by
  rw [Nat.add_mul_div_left t pay (lt_of_le_of_lt (Nat.zero_le t) ht),
    Nat.div_eq_of_lt ht, Nat.zero_add]

/-- Strict payload descent helper for Gödel decoding. -/
theorem pay_lt_tag_add_mul {m t pay : ℕ} (ht : 1 ≤ t) (hm : 2 ≤ m) : pay < t + m * pay := by
  nlinarith

-- Mutual left-inverse theorem for Gödel coding of `WordProg` and `WordTrans`.
mutual
  /-- `decodeProg` is a left inverse of `encodeProg`. -/
  theorem decodeProg_encodeProg : ∀ p : WordProg, decodeProg (encodeProg p) = p
    | .constB false => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .constB true => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .iteP c p t => by
      have ihc := decodeProg_encodeProg c; have ihp := decodeProg_encodeProg p; have iht := decodeProg_encodeProg t
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 2 < progTagMod), mod_tag_add_mul (by decide : 2 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 2) (by decide : 2 ≤ progTagMod), pairTriple, ihc, ihp, iht]
    | .dfaProg ns t0 t1 acc => by
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 3 < progTagMod), mod_tag_add_mul (by decide : 3 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 3) (by decide : 2 ≤ progTagMod)]
    | .logSpaceProg M => by
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 4 < progTagMod), mod_tag_add_mul (by decide : 4 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 4) (by decide : 2 ≤ progTagMod)]
    | .patchFinite co tbl base => by
      have ih := decodeProg_encodeProg base; rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 5 < progTagMod), mod_tag_add_mul (by decide : 5 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 5) (by decide : 2 ≤ progTagMod), pairTriple, ih]
    | .precompTrans f p => by
      have ihf := decodeTrans_encodeTrans f; have ihp := decodeProg_encodeProg p
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 6 < progTagMod), mod_tag_add_mul (by decide : 6 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 6) (by decide : 2 ≤ progTagMod), ihf, ihp]
    | .univExpSim => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .univNPVerifier => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .expDiagProg => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .polyEnumProg => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .npEnumProg => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .expEnumProg => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .logSpaceEnumProg => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .pRedEnumProg pB => by
      have ih := decodeProg_encodeProg pB; rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 14 < progTagMod), mod_tag_add_mul (by decide : 14 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 14) (by decide : 2 ≤ progTagMod), ih]
    | .hardEnumProg pA uC => by
      have iha := decodeProg_encodeProg pA; have ihu := decodeProg_encodeProg uC
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 15 < progTagMod), mod_tag_add_mul (by decide : 15 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 15) (by decide : 2 ≤ progTagMod), iha, ihu]
    | .hardJoinEnumProg pB pA uC => by
      have ihb := decodeProg_encodeProg pB; have iha := decodeProg_encodeProg pA; have ihu := decodeProg_encodeProg uC
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 16 < progTagMod), mod_tag_add_mul (by decide : 16 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 16) (by decide : 2 ≤ progTagMod), pairTriple, ihb, iha, ihu]
    | .sch82GapProg pA₁ pA₂ pU₁ pU₂ => by
      have ih1 := decodeProg_encodeProg pA₁; have ih2 := decodeProg_encodeProg pA₂
      have ih3 := decodeProg_encodeProg pU₁; have ih4 := decodeProg_encodeProg pU₂
      rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 17 < progTagMod), mod_tag_add_mul (by decide : 17 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 17) (by decide : 2 ≤ progTagMod), pairQuad, ih1, ih2, ih3, ih4]
    | .cnfSatCheck => by rw [encodeProg, decodeProg_eq]; simp [decodeProgStep, progTagMod]
    | .boundSnd c k p => by
      have ih := decodeProg_encodeProg p; rw [encodeProg, decodeProg_eq, decodeProgStep]
      simp [div_tag_add_mul (by decide : 19 < progTagMod), mod_tag_add_mul (by decide : 19 < progTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 19) (by decide : 2 ≤ progTagMod), pairTriple, ih]

  /-- `decodeTrans` is a left inverse of `encodeTrans`. -/
  theorem decodeTrans_encodeTrans : ∀ f : WordTrans, decodeTrans (encodeTrans f) = f
    | .idT => by rw [encodeTrans, decodeTrans_eq]; simp [decodeTransStep, transTagMod]
    | .constT w => by
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 1 < transTagMod), mod_tag_add_mul (by decide : 1 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 1) (by decide : 2 ≤ transTagMod)]
    | .prependBitT b => by
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp only [div_tag_add_mul (by decide : 2 < transTagMod), mod_tag_add_mul (by decide : 2 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 2) (by decide : 2 ≤ transTagMod), ↓reduceDIte]
      cases b <;> rfl
    | .tailT => by rw [encodeTrans, decodeTrans_eq]; simp [decodeTransStep, transTagMod]
    | .iteT cond f₁ f₂ => by
      have ihc := decodeProg_encodeProg cond; have ih1 := decodeTrans_encodeTrans f₁
      have ih2 := decodeTrans_encodeTrans f₂; rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 4 < transTagMod), mod_tag_add_mul (by decide : 4 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 4) (by decide : 2 ≤ transTagMod), pairTriple, ihc, ih1, ih2]
    | .compT g f => by
      have ihg := decodeTrans_encodeTrans g; have ihf := decodeTrans_encodeTrans f
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 5 < transTagMod), mod_tag_add_mul (by decide : 5 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 5) (by decide : 2 ≤ transTagMod), ihg, ihf]
    | .patchFiniteT co tbl base => by
      have ih := decodeTrans_encodeTrans base; rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 6 < transTagMod), mod_tag_add_mul (by decide : 6 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 6) (by decide : 2 ≤ transTagMod), pairTriple, ih]
    | .padUniversalT e c k => by
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 7 < transTagMod), mod_tag_add_mul (by decide : 7 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 7) (by decide : 2 ≤ transTagMod)]
    | .reIndexPairT => by rw [encodeTrans, decodeTrans_eq]; simp [decodeTransStep, transTagMod]
    | .projLeftT => by rw [encodeTrans, decodeTrans_eq]; simp [decodeTransStep, transTagMod]
    | .projRightT => by rw [encodeTrans, decodeTrans_eq]; simp [decodeTransStep, transTagMod]
    | .pairLeftConstT u => by
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 11 < transTagMod), mod_tag_add_mul (by decide : 11 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 11) (by decide : 2 ≤ transTagMod)]
    | .clockedTrans j c k => by
      rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 12 < transTagMod), mod_tag_add_mul (by decide : 12 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 12) (by decide : 2 ≤ transTagMod)]
    | .mapLeftT f => by
      have ih := decodeTrans_encodeTrans f; rw [encodeTrans, decodeTrans_eq, decodeTransStep]
      simp [div_tag_add_mul (by decide : 13 < transTagMod), mod_tag_add_mul (by decide : 13 < transTagMod),
        pay_lt_tag_add_mul (by decide : 1 ≤ 13) (by decide : 2 ≤ transTagMod), ih]
end

/-! ## Section 3: Step-Counted Operational Semantics & Soundness Invariants -/

/-- Prefix-verification loop for `hardEnumProg`: verifies `A(y) = L_i(clockedTrans j (c+1) k y)`
for every `y ∈ ys`. -/
def checkHardRedList {bound : ℕ}
    (evalP : WordProg → Word → (f : ℕ) → f < bound → Option Bool × ℕ)
    (evalT : WordTrans → Word → (f : ℕ) → f < bound → Option Word × ℕ)
    (pA uC : WordProg) (i j c k : ℕ) :
    List Word → (rem : ℕ) → rem < bound → Option Bool × ℕ
  | [], _, _ => (some true, 0)
  | y :: ys, rem, hrem =>
    let B := (c + 1) * (y.length + 1) ^ k
    if h1 : rem < B + 2 then (none, rem)
    else
      let z := match (evalT (decodeTrans j) y B (by omega)).1 with | some w => w | none => []
      let rem1 := rem - (B + 2)
      let (ra, sta) := evalP pA y rem1 (by omega)
      match ra with
      | none => (none, rem)
      | some ba =>
        if h2 : rem1 < sta + 1 then (none, rem)
        else
          let rem2 := rem1 - (sta + 1)
          let (ru, stu) := evalP uC (pairWord (unary i) z) rem2 (by omega)
          match ru with
          | none => (none, rem)
          | some bu =>
            if h3 : rem2 < stu + 1 then (none, rem)
            else if ba != bu then (some false, B + 2 + sta + 1 + stu + 1)
            else
              let (rr, str) := checkHardRedList evalP evalT pA uC i j c k ys (rem2 - (stu + 1)) (by omega)
              match rr with
              | none => (none, rem)
              | some res => (some res, B + 2 + sta + 1 + stu + 1 + str)

/-- Evaluate the disjoint-union membership query `(L_i ⊕ A)(z)` using `eP`. -/
def evalJoinWord {bound : ℕ}
    (evalP : WordProg → Word → (f : ℕ) → f < bound → Option Bool × ℕ)
    (pA uC : WordProg) (i : ℕ) (z : Word) (rem : ℕ) (hrem : rem < bound) : Option Bool × ℕ :=
  match z with
  | [] => (some false, 0)
  | false :: z' => evalP uC (pairWord (unary i) z') rem hrem
  | true :: z' => evalP pA z' rem hrem

/-- Prefix-verification loop for `hardJoinEnumProg`: verifies
`B(y) = (L_i ⊕ A)(clockedTrans j (c+1) k y)` for every `y ∈ ys`. -/
def checkHardJoinRedList {bound : ℕ}
    (evalP : WordProg → Word → (f : ℕ) → f < bound → Option Bool × ℕ)
    (evalT : WordTrans → Word → (f : ℕ) → f < bound → Option Word × ℕ)
    (pB pA uC : WordProg) (i j c k : ℕ) :
    List Word → (rem : ℕ) → rem < bound → Option Bool × ℕ
  | [], _, _ => (some true, 0)
  | y :: ys, rem, hrem =>
    let B := (c + 1) * (y.length + 1) ^ k
    if h1 : rem < B + 2 then (none, rem)
    else
      let z := match (evalT (decodeTrans j) y B (by omega)).1 with | some w => w | none => []
      let rem1 := rem - (B + 2)
      let (rb, stb) := evalP pB y rem1 (by omega)
      match rb with
      | none => (none, rem)
      | some bb =>
        if h2 : rem1 < stb + 1 then (none, rem)
        else
          let rem2 := rem1 - (stb + 1)
          let (ru, stu) := evalJoinWord evalP pA uC i z rem2 (by omega)
          match ru with
          | none => (none, rem)
          | some bu =>
            if h3 : rem2 < stu + 1 then (none, rem)
            else if bb != bu then (some false, B + 2 + stb + 1 + stu + 1)
            else
              let (rr, str) := checkHardJoinRedList evalP evalT pB pA uC i j c k ys
                (rem2 - (stu + 1)) (by omega)
              match rr with
              | none => (none, rem)
              | some res => (some res, B + 2 + stb + 1 + stu + 1 + str)

/-- Candidate cost `2 * B + idx + 2` charged by Schöning's self-clocked lookback search for
candidate `(idx, B) = Nat.unpair cand`. Always at least `2`. -/
def gapCandCost (cand : ℕ) : ℕ :=
  let (idx, B) := Nat.unpair cand; 2 * B + idx + 2

/-- Self-clocked lookback loop computing `gapSet` at input length `n` using strictly `< bound`
inner simulation budgets (where `n < bound`). Total inner work is bounded by `n`. -/
def evalGapLoop {bound : ℕ}
    (evalP : WordProg → Word → (f : ℕ) → f < bound → Option Bool × ℕ)
    (pA₁ pA₂ pU₁ pU₂ : WordProg) (n : ℕ) (hn : n < bound)
    (stage stageStart cand spent : ℕ) : Bool :=
  let (idx, B) := Nat.unpair cand
  let cStep := 2 * B + idx + 2
  if hgt : n < spent + cStep then stage % 2 == 0
  else
    have hB : B < bound := by omega
    let z := unrankWord idx; let k := stage / 2
    let (rA, _) := if stage % 2 = 0 then evalP pA₁ z B hB else evalP pA₂ z B hB
    let (rU, _) :=
      if stage % 2 = 0 then evalP pU₁ (pairWord (unary k) z) B hB
      else evalP pU₂ (pairWord (unary k) z) B hB
    let found :=
      match rA, rU with
      | some bA, some bU => decide (stageStart ≤ z.length ∧ bA ≠ bU)
      | _, _ => false
    let spent' := spent + cStep
    if found then
      let nextStart := max spent' (z.length + 1)
      if n < nextStart then stage % 2 == 0
      else
        have _hdec : n - nextStart < n - spent := by omega
        evalGapLoop evalP pA₁ pA₂ pU₁ pU₂ n hn (stage + 1) nextStart 0 nextStart
    else
      have _hdec : n - spent' < n - spent := by omega
      evalGapLoop evalP pA₁ pA₂ pU₁ pU₂ n hn stage stageStart (cand + 1) spent'
termination_by n - spent

/-- Non-recursive one-step evaluator for `WordProg` at fuel `fuel`. -/
def evalWPStep (fuel : ℕ)
    (recP : WordProg → Word → (f : ℕ) → f < fuel → Option Bool × ℕ)
    (recT : WordTrans → Word → (f : ℕ) → f < fuel → Option Word × ℕ)
    (p : WordProg) (x : Word) : Option Bool × ℕ :=
  match p with
  | .constB b => if fuel < 1 then (none, fuel) else (some b, 1)
  | .iteP pc p₁ p₂ =>
    if h : fuel < 1 then (none, fuel)
    else
      let (rc, stc) := recP pc x (fuel - 1) (by omega)
      match rc with
      | none => (none, fuel)
      | some bc =>
        if fuel - 1 < stc then (none, fuel)
        else
          let (rb, stb) := recP (if bc then p₁ else p₂) x (fuel - 1 - stc) (by omega)
          match rb with
          | none => (none, fuel)
          | some b => (some b, stc + stb + 1)
  | .dfaProg ns t0 t1 acc =>
    let need := x.length + 1
    if fuel < need then (none, fuel) else (some (runDFATable ns t0 t1 acc x), need)
  | .logSpaceProg M =>
    let need := M.stepBound x.length
    if fuel < need then (none, fuel) else (some (runLogSpace M x), need)
  | .patchFinite co tbl base =>
    let oh := x.length + tbl.length + 1
    if h : fuel < oh then (none, fuel)
    else if x.length < co then (some (lookupBoolTable tbl x), oh)
    else
      let (rb, stb) := recP base x (fuel - oh) (by omega)
      match rb with | none => (none, fuel) | some b => (some b, oh + stb)
  | .precompTrans f p₁ =>
    if h : fuel < 1 then (none, fuel)
    else
      let (rf, stf) := recT f x (fuel - 1) (by omega)
      match rf with
      | none => (none, fuel)
      | some y =>
        if fuel - 1 < stf then (none, fuel)
        else
          let (rp, stp) := recP p₁ y (fuel - 1 - stf) (by omega)
          match rp with | none => (none, fuel) | some b => (some b, stf + stp + 1)
  | .univExpSim =>
    let (eW, rest) := unpairWord x; let (u, mW) := unpairWord rest
    let B := 2 ^ mW.length; let need := B + x.length + 2
    if h : fuel < need then (none, fuel)
    else (some ((recP (decodeProg eW.length) u B (by omega)).1.getD false), need)
  | .univNPVerifier =>
    let (inst, w) := unpairWord x; let (eW, rest) := unpairWord inst
    let (u, mW) := unpairWord rest; let m := mW.length; let need := m + x.length + 2
    if h : fuel < need then (none, fuel)
    else if w.length ≤ m then
      (some ((recP (decodeProg eW.length) (pairWord u w) m (by omega)).1 == some true), need)
    else (some false, need)
  | .expDiagProg =>
    let B := 2 ^ x.length; let need := B + x.length + 2
    if h : fuel < need then (none, fuel)
    else
      let res := match (recP (decodeProg (leadingTrues x)) x B (by omega)).1 with
        | some b => !b | none => true
      (some res, need)
  | .polyEnumProg =>
    let (mW, x') := unpairWord x; let (e, c, k) := unpairTriple mW.length
    let B := (c + 1) * (x'.length + 1) ^ k; let need := B + x.length + 2
    if h : fuel < need then (none, fuel)
    else (some ((recP (decodeProg e) x' B (by omega)).1.getD false), need)
  | .npEnumProg =>
    let (mW, x') := unpairWord x; let (e, c, k) := unpairTriple mW.length
    let B := (c + 1) * (x'.length + 1) ^ k; let ws := wordsUpTo B
    let need := ws.length * (B + 2) + x.length + 2
    if h : fuel < need then (none, fuel)
    else
      have hpos : 0 < ws.length := wordsUpTo_length_pos B
      have hlt : B < fuel := by
        have h1 : B + 2 ≤ ws.length * (B + 2) := Nat.le_mul_of_pos_left (B + 2) hpos; omega
      (some (ws.any (fun w => (recP (decodeProg e) (pairWord x' w) B hlt).1 == some true)), need)
  | .expEnumProg =>
    let (mW, x') := unpairWord x; let (e, c, k) := unpairTriple mW.length
    let B := 2 ^ ((c + 1) * (x'.length + 1) ^ k); let need := B + x.length + 2
    if h : fuel < need then (none, fuel)
    else (some ((recP (decodeProg e) x' B (by omega)).1.getD false), need)
  | .logSpaceEnumProg =>
    let (mW, x') := unpairWord x; let M := decodeLogSpace mW.length
    let need := M.stepBound x'.length + x.length + 2
    if fuel < need then (none, fuel) else (some (runLogSpace M x'), need)
  | .pRedEnumProg pB =>
    let (mW, x') := unpairWord x; let (j, c, k) := unpairTriple mW.length
    let B := (c + 1) * (x'.length + 1) ^ k
    if h : fuel < B + 2 then (none, fuel)
    else
      let y := (recT (decodeTrans j) x' B (by omega)).1.getD []
      let (rb, stb) := recP pB y (fuel - (B + 2)) (by omega)
      match rb with | none => (none, fuel) | some b => (some b, B + 2 + stb)
  | .hardEnumProg pA uC =>
    if h : fuel < 1 then (none, fuel)
    else
      let (mW, x') := unpairWord x; let (i, j, c, k) := unpairQuad mW.length
      let (rc, stc) := checkHardRedList (bound := fuel) recP recT pA uC i j c k
        (wordsStrictlyShorter x'.length) (fuel - 1) (by omega)
      match rc with
      | none => (none, fuel)
      | some ok =>
        if fuel - 1 < stc then (none, fuel)
        else
          let (rf, stf) :=
            if ok then recP uC (pairWord (unary i) x') (fuel - 1 - stc) (by omega)
            else recP pA x' (fuel - 1 - stc) (by omega)
          match rf with | none => (none, fuel) | some b => (some b, stc + stf + 1)
  | .hardJoinEnumProg pB pA uC =>
    if h : fuel < 1 then (none, fuel)
    else
      let (mW, x') := unpairWord x; let (i, j, c, k) := unpairQuad mW.length
      let (rc, stc) := checkHardJoinRedList (bound := fuel) recP recT pB pA uC i j c k
        (wordsStrictlyShorter x'.length) (fuel - 1) (by omega)
      match rc with
      | none => (none, fuel)
      | some ok =>
        if fuel - 1 < stc then (none, fuel)
        else
          let (rf, stf) :=
            if ok then recP uC (pairWord (unary i) x') (fuel - 1 - stc) (by omega)
            else recP pB x' (fuel - 1 - stc) (by omega)
          match rf with | none => (none, fuel) | some b => (some b, stc + stf + 1)
  | .sch82GapProg pA₁ pA₂ pU₁ pU₂ =>
    let need := 2 * x.length + 2
    if h : fuel < need then (none, fuel)
    else (some (evalGapLoop (bound := fuel) recP pA₁ pA₂ pU₁ pU₂ x.length (by omega) 0 0 0 0), need)
  | .cnfSatCheck =>
    let need := x.length + 2
    if fuel < need then (none, fuel)
    else
      let (inst, w) := unpairWord x
      (some (decide (w.length ≤ inst.length) &&
        evalCNF3 w (decodeCNF3Nat (rankWord (unpairWord inst).2))), need)
  | .boundSnd c k p₁ =>
    let (u, w) := unpairWord x
    let B := c * (u.length + 1) ^ k
    let need := B + x.length + 2
    if h : fuel < need then (none, fuel)
    else
      let res := if w.length ≤ B then (recP p₁ (pairWord u w) B (by omega)).1 == some true else false
      (some res, need)

/-- Non-recursive one-step evaluator for `WordTrans` at fuel `fuel`. -/
def evalTransStep (fuel : ℕ)
    (recP : WordProg → Word → (f : ℕ) → f < fuel → Option Bool × ℕ)
    (recT : WordTrans → Word → (f : ℕ) → f < fuel → Option Word × ℕ)
    (f : WordTrans) (x : Word) : Option Word × ℕ :=
  match f with
  | .idT => if fuel < 1 then (none, fuel) else (some x, 1)
  | .constT w => let need := w.length + 1; if fuel < need then (none, fuel) else (some w, need)
  | .prependBitT b => if fuel < 1 then (none, fuel) else (some (b :: x), 1)
  | .tailT => if fuel < 1 then (none, fuel) else (some x.tail, 1)
  | .iteT cond f₁ f₂ =>
    if h : fuel < 1 then (none, fuel)
    else
      let (rc, stc) := recP cond x (fuel - 1) (by omega)
      match rc with
      | none => (none, fuel)
      | some bc =>
        if fuel - 1 < stc then (none, fuel)
        else
          let (rf, stf) := recT (if bc then f₁ else f₂) x (fuel - 1 - stc) (by omega)
          match rf with | none => (none, fuel) | some y => (some y, stc + stf + 1)
  | .compT g f₁ =>
    if h : fuel < 1 then (none, fuel)
    else
      let (rf, stf) := recT f₁ x (fuel - 1) (by omega)
      match rf with
      | none => (none, fuel)
      | some y =>
        if fuel - 1 < stf then (none, fuel)
        else
          let (rg, stg) := recT g y (fuel - 1 - stf) (by omega)
          match rg with | none => (none, fuel) | some z => (some z, stf + stg + 1)
  | .patchFiniteT co tbl base =>
    let oh := x.length + maxWordTableValLen tbl + 1
    if h : fuel < oh then (none, fuel)
    else if x.length < co then (some (lookupWordTable tbl x), oh)
    else
      let (rb, stb) := recT base x (fuel - oh) (by omega)
      match rb with | none => (none, fuel) | some y => (some y, oh + stb)
  | .padUniversalT e c k =>
    let padLen := c * (x.length + 1) ^ k
    let need := 2 * e + 4 + x.length + padLen + 1
    if fuel < need then (none, fuel)
    else (some (pairWord (unary e) (pairWord x (unary padLen))), need)
  | .reIndexPairT =>
    let (mW, x') := unpairWord x; let (k, i) := Nat.unpair mW.length
    let need := 2 * k + 2 * i + x.length + 5
    if fuel < need then (none, fuel)
    else (some (pairWord (unary k) (pairWord (unary i) x')), need)
  | .projLeftT =>
    let need := x.length + 1
    if fuel < need then (none, fuel) else (some (unpairWord x).1, need)
  | .projRightT =>
    let need := x.length + 1
    if fuel < need then (none, fuel) else (some (unpairWord x).2, need)
  | .pairLeftConstT u =>
    let need := 2 * u.length + 3
    if fuel < need then (none, fuel) else (some (pairWord u x), need)
  | .clockedTrans j c k =>
    let B := c * (x.length + 1) ^ k; let need := B + 2
    if h : fuel < need then (none, fuel)
    else (some ((recT (decodeTrans j) x B (by omega)).1.getD []), need)
  | .mapLeftT f₁ =>
    let (u, w) := unpairWord x; let oh := x.length + 3
    if h : fuel < oh then (none, fuel)
    else
      let (rf, stf) := recT f₁ u (fuel - oh) (by omega)
      match rf with
      | none => (none, fuel)
      | some u' =>
        if fuel < oh + 2 * stf + 2 then (none, fuel)
        else (some (pairWord u' w), oh + 2 * stf + 2)

/-- Simultaneous fuel-bounded evaluator constructed via `WellFounded.fix` on `ℕ`. -/
def evalBoth : ℕ →
    (WordProg → Word → Option Bool × ℕ) × (WordTrans → Word → Option Word × ℕ) :=
  WellFounded.fix Nat.lt_wfRel.wf fun fuel ih =>
    (evalWPStep fuel (fun p x f hf => (ih f hf).1 p x) (fun g x f hf => (ih f hf).2 g x),
     evalTransStep fuel (fun p x f hf => (ih f hf).1 p x) (fun g x f hf => (ih f hf).2 g x))

/-- Exact step-counted operational semantics for `WordProg`. -/
def evalWP (p : WordProg) (x : Word) (fuel : ℕ) : Option Bool × ℕ := (evalBoth fuel).1 p x

/-- Exact step-counted operational semantics for `WordTrans`. -/
def evalTrans (f : WordTrans) (x : Word) (fuel : ℕ) : Option Word × ℕ := (evalBoth fuel).2 f x

/-- Exact one-step unfolding equation for `evalWP`. -/
theorem evalWP_eq (p : WordProg) (x : Word) (fuel : ℕ) :
    evalWP p x fuel =
      evalWPStep fuel (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f) p x := by
  unfold evalWP evalTrans evalBoth; rw [WellFounded.fix_eq]

/-- Exact one-step unfolding equation for `evalTrans`. -/
theorem evalTrans_eq (f : WordTrans) (x : Word) (fuel : ℕ) :
    evalTrans f x fuel =
      evalTransStep fuel (fun q w f _ => evalWP q w f) (fun g w f _ => evalTrans g w f) f x := by
  unfold evalWP evalTrans evalBoth; rw [WellFounded.fix_eq]

/-- Congruence for `evalGapLoop`: depends only on `evalP` values at sub-budgets `B < n`. -/
theorem evalGapLoop_congr {b₁ b₂ : ℕ}
    {e₁ : WordProg → Word → (f : ℕ) → f < b₁ → Option Bool × ℕ}
    {e₂ : WordProg → Word → (f : ℕ) → f < b₂ → Option Bool × ℕ}
    (heq : ∀ q w f (h₁ : f < b₁) (h₂ : f < b₂), e₁ q w f h₁ = e₂ q w f h₂)
    (pA₁ pA₂ pU₁ pU₂ : WordProg) (n : ℕ) (hn₁ : n < b₁) (hn₂ : n < b₂)
    (stage stageStart cand spent : ℕ) :
    evalGapLoop e₁ pA₁ pA₂ pU₁ pU₂ n hn₁ stage stageStart cand spent =
      evalGapLoop e₂ pA₁ pA₂ pU₁ pU₂ n hn₂ stage stageStart cand spent := by
  induction hd : n - spent using Nat.strong_induction_on generalizing stage stageStart cand spent with
  | h d ih =>
    rw [evalGapLoop, evalGapLoop]
    dsimp only
    by_cases hgt : n < spent + (2 * (Nat.unpair cand).2 + (Nat.unpair cand).1 + 2)
    · simp only [hgt, ↓reduceDIte]
    · simp only [hgt, ↓reduceDIte]
      have hA : (if stage % 2 = 0 then
            e₁ pA₁ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)
          else e₁ pA₂ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)) =
          (if stage % 2 = 0 then
            e₂ pA₁ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)
          else e₂ pA₂ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)) := by
        by_cases hp : stage % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> exact heq _ _ _ _ _
      have hU : (if stage % 2 = 0 then
            e₁ pU₁ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2 (by omega)
          else e₁ pU₂ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2 (by omega)) =
          (if stage % 2 = 0 then
            e₂ pU₁ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2 (by omega)
          else e₂ pU₂ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
              (Nat.unpair cand).2 (by omega)) := by
        by_cases hp : stage % 2 = 0 <;> simp only [hp, ↓reduceIte] <;> exact heq _ _ _ _ _
      simp only [hA, hU]
      by_cases hf : (match (if stage % 2 = 0 then
              e₂ pA₁ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)
            else e₂ pA₂ (unrankWord (Nat.unpair cand).1) (Nat.unpair cand).2 (by omega)).1,
            (if stage % 2 = 0 then
              e₂ pU₁ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
                (Nat.unpair cand).2 (by omega)
            else e₂ pU₂ (pairWord (unary (stage / 2)) (unrankWord (Nat.unpair cand).1))
                (Nat.unpair cand).2 (by omega)).1 with
          | some bA, some bU =>
            decide (stageStart ≤ (unrankWord (Nat.unpair cand).1).length ∧ bA ≠ bU)
          | _, _ => false) = true
      · simp only [hf, ↓reduceIte]
        by_cases hnx : n < max (spent + (2 * (Nat.unpair cand).2 + (Nat.unpair cand).1 + 2))
            ((unrankWord (Nat.unpair cand).1).length + 1)
        · simp only [hnx, ↓reduceIte]
        · simp only [hnx, ↓reduceIte]
          exact ih _ (by omega) _ _ _ _ rfl
      · simp only [hf, ↓reduceIte]
        exact ih _ (by omega) _ _ _ _ rfl

/-- Helper step bound for flat `if fuel < need then (none, fuel) else (some v, need)` branches. -/
theorem flat_steps_le {α : Type} (fuel need : ℕ) (v : α) :
    (if fuel < need then (none, fuel) else (some v, need)).2 ≤ fuel := by
  by_cases h : fuel < need <;> simp only [h, ↓reduceIte] <;> omega

/-- Helper step bound for `dite` flat branches. -/
theorem dflat_steps_le {α : Type} (fuel need : ℕ) (v : ¬ fuel < need → α) :
    (if h : fuel < need then (none, fuel) else (some (v h), need)).2 ≤ fuel := by
  by_cases h : fuel < need <;> simp only [h, ↓reduceDIte] <;> omega

/-- Helper monotonicity for flat `if` branches. -/
theorem flat_mono {α : Type} {need f₁ f₂ st : ℕ} {v r : α} (hle : f₁ ≤ f₂)
    (h : (if f₁ < need then (none, f₁) else (some v, need)) = (some r, st)) :
    (if f₂ < need then (none, f₂) else (some v, need)) = (some r, st) := by
  by_cases h1 : f₁ < need
  · simp [h1] at h
  · have h2 : ¬ f₂ < need := by omega
    simp only [h1, h2, ↓reduceIte] at h ⊢; exact h

/-- Helper monotonicity for `dite` flat branches whose output is proof-irrelevant. -/
theorem dflat_mono {α : Type} {need f₁ f₂ st : ℕ}
    {v₁ : ¬ f₁ < need → α} {v₂ : ¬ f₂ < need → α} {r : α} (hle : f₁ ≤ f₂)
    (hv : ∀ (h₁ : ¬ f₁ < need) (h₂ : ¬ f₂ < need), v₁ h₁ = v₂ h₂)
    (h : (if h₁ : f₁ < need then (none, f₁) else (some (v₁ h₁), need)) = (some r, st)) :
    (if h₂ : f₂ < need then (none, f₂) else (some (v₂ h₂), need)) = (some r, st) := by
  by_cases h1 : f₁ < need
  · simp [h1] at h
  · have h2 : ¬ f₂ < need := by omega
    simp only [h1, h2, ↓reduceDIte] at h ⊢
    rw [← hv h1 h2]; exact h

/-- Simultaneous step-bound and transducer output-length invariants for `evalWP` and `evalTrans`. -/
theorem eval_bounds (fuel : ℕ) :
    (∀ p x, (evalWP p x fuel).2 ≤ fuel) ∧
    (∀ f x, (evalTrans f x fuel).2 ≤ fuel ∧
      ∀ y st, evalTrans f x fuel = (some y, st) → y.length ≤ x.length + st) := by
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
    have ihP : ∀ p x f, f < fuel → (evalWP p x f).2 ≤ f := fun p x f hf => (ih f hf).1 p x
    have ihT_st : ∀ g x f, f < fuel → (evalTrans g x f).2 ≤ f := fun g x f hf => ((ih f hf).2 g x).1
    have ihT_len : ∀ g x f y st, f < fuel → evalTrans g x f = (some y, st) → y.length ≤ x.length + st :=
      fun g x f y st hf h => ((ih f hf).2 g x).2 y st h
    constructor
    · intro p x; rw [evalWP_eq]
      cases p with
      | constB b => exact flat_steps_le fuel 1 b
      | iteP pc p₁ p₂ =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          cases hrc : evalWP pc x (fuel - 1) with
          | mk rc stc =>
            cases rc with
            | none => exact le_refl fuel
            | some bc =>
              dsimp only
              by_cases h2 : fuel - 1 < stc
              · simp only [h2, ↓reduceIte]; exact le_refl fuel
              · simp only [h2, ↓reduceIte]
                have hb := ihP (if bc then p₁ else p₂) x (fuel - 1 - stc) (by omega)
                cases hrb : evalWP (if bc then p₁ else p₂) x (fuel - 1 - stc) with
                | mk rb stb => rw [hrb] at hb; cases rb <;> dsimp only at hb ⊢ <;> omega
      | dfaProg ns t0 t1 acc => exact flat_steps_le fuel (x.length + 1) _
      | logSpaceProg M => exact flat_steps_le fuel (M.stepBound x.length) _
      | patchFinite co tbl base =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < x.length + tbl.length + 1
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          by_cases hcut : x.length < co
          · simp only [hcut, ↓reduceIte]; omega
          · simp only [hcut, ↓reduceIte]
            have hb := ihP base x (fuel - (x.length + tbl.length + 1)) (by omega)
            cases hrb : evalWP base x (fuel - (x.length + tbl.length + 1)) with
            | mk rb stb => rw [hrb] at hb; cases rb <;> dsimp only at hb ⊢ <;> omega
      | precompTrans f p₁ =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          cases hrf : evalTrans f x (fuel - 1) with
          | mk rf stf =>
            cases rf with
            | none => exact le_refl fuel
            | some y =>
              dsimp only
              by_cases h2 : fuel - 1 < stf
              · simp only [h2, ↓reduceIte]; exact le_refl fuel
              · simp only [h2, ↓reduceIte]
                have hp := ihP p₁ y (fuel - 1 - stf) (by omega)
                cases hrp : evalWP p₁ y (fuel - 1 - stf) with
                | mk rp stp => rw [hrp] at hp; cases rp <;> dsimp only at hp ⊢ <;> omega
      | univExpSim => exact dflat_steps_le fuel _ _
      | univNPVerifier =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < (unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 2
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          by_cases hlen : (unpairWord x).2.length ≤ (unpairWord (unpairWord (unpairWord x).1).2).2.length
          · simp only [hlen, ↓reduceIte]; omega
          · simp only [hlen, ↓reduceIte]; omega
      | expDiagProg => exact dflat_steps_le fuel _ _
      | polyEnumProg => exact dflat_steps_le fuel _ _
      | npEnumProg => exact dflat_steps_le fuel _ _
      | expEnumProg => exact dflat_steps_le fuel _ _
      | logSpaceEnumProg => exact flat_steps_le fuel _ _
      | pRedEnumProg pB =>
        dsimp only [evalWPStep]
        generalize hBdef : ((unpairTriple (unpairWord x).1.length).2.1 + 1) *
            ((unpairWord x).2.length + 1) ^ (unpairTriple (unpairWord x).1.length).2.2 = B
        by_cases h1 : fuel < B + 2
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          have hb := ihP pB ((evalTrans (decodeTrans (unpairTriple (unpairWord x).1.length).1)
            (unpairWord x).2 B).1.getD []) (fuel - (B + 2)) (by omega)
          cases hrb : evalWP pB _ (fuel - (B + 2)) with
          | mk rb stb => rw [hrb] at hb; cases rb <;> dsimp only at hb ⊢ <;> omega
      | hardEnumProg pA uC =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          cases hrc : checkHardRedList (bound := fuel) _ _ _ _ _ _ _ _ _ _ _ with
          | mk rc stc =>
            cases rc with
            | none => exact le_refl fuel
            | some ok =>
              dsimp only
              by_cases h2 : fuel - 1 < stc
              · simp only [h2, ↓reduceIte]; exact le_refl fuel
              · simp only [h2, ↓reduceIte]
                cases ok
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hf := ihP pA (unpairWord x).2 (fuel - 1 - stc) (by omega)
                  cases hrf : evalWP pA (unpairWord x).2 (fuel - 1 - stc) with
                  | mk rf stf => rw [hrf] at hf; cases rf <;> dsimp only at hf ⊢ <;> omega
                · simp only [↓reduceIte]
                  have hf := ihP uC (pairWord (unary (unpairQuad (unpairWord x).1.length).1) (unpairWord x).2)
                    (fuel - 1 - stc) (by omega)
                  cases hrf : evalWP uC (pairWord (unary (unpairQuad (unpairWord x).1.length).1) (unpairWord x).2)
                    (fuel - 1 - stc) with
                  | mk rf stf => rw [hrf] at hf; cases rf <;> dsimp only at hf ⊢ <;> omega
      | hardJoinEnumProg pB pA uC =>
        dsimp only [evalWPStep]
        by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact le_refl fuel
        · simp only [h1, ↓reduceDIte]
          cases hrc : checkHardJoinRedList (bound := fuel) _ _ _ _ _ _ _ _ _ _ _ _ with
          | mk rc stc =>
            cases rc with
            | none => exact le_refl fuel
            | some ok =>
              dsimp only
              by_cases h2 : fuel - 1 < stc
              · simp only [h2, ↓reduceIte]; exact le_refl fuel
              · simp only [h2, ↓reduceIte]
                cases ok
                · simp only [Bool.false_eq_true, ↓reduceIte]
                  have hf := ihP pB (unpairWord x).2 (fuel - 1 - stc) (by omega)
                  cases hrf : evalWP pB (unpairWord x).2 (fuel - 1 - stc) with
                  | mk rf stf => rw [hrf] at hf; cases rf <;> dsimp only at hf ⊢ <;> omega
                · simp only [↓reduceIte]
                  have hf := ihP uC (pairWord (unary (unpairQuad (unpairWord x).1.length).1) (unpairWord x).2)
                    (fuel - 1 - stc) (by omega)
                  cases hrf : evalWP uC (pairWord (unary (unpairQuad (unpairWord x).1.length).1) (unpairWord x).2)
                    (fuel - 1 - stc) with
                  | mk rf stf => rw [hrf] at hf; cases rf <;> dsimp only at hf ⊢ <;> omega
      | sch82GapProg pA₁ pA₂ pU₁ pU₂ => exact dflat_steps_le fuel _ _
      | cnfSatCheck => exact flat_steps_le fuel _ _
      | boundSnd c k p₁ => exact dflat_steps_le fuel _ _
    · intro f x; rw [evalTrans_eq]
      cases f with
      | idT =>
        dsimp only [evalTransStep]; by_cases h : fuel < 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]; exact ⟨by omega, fun y st heq => by cases heq; omega⟩
      | constT w =>
        dsimp only [evalTransStep]; by_cases h : fuel < w.length + 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]; exact ⟨by omega, fun y st heq => by cases heq; omega⟩
      | prependBitT b =>
        dsimp only [evalTransStep]; by_cases h : fuel < 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by cases heq; simp only [List.length_cons]; omega⟩
      | tailT =>
        dsimp only [evalTransStep]; by_cases h : fuel < 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by
            cases heq
            have ht : x.tail.length ≤ x.length := by cases x <;> simp
            omega⟩
      | iteT cond f₁ f₂ =>
        dsimp only [evalTransStep]; by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h1, ↓reduceDIte]
          cases hrc : evalWP cond x (fuel - 1) with
          | mk rc stc =>
            cases rc with
            | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
            | some bc =>
              dsimp only; by_cases h2 : fuel - 1 < stc
              · simp only [h2, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
              · simp only [h2, ↓reduceIte]
                have hst := ihT_st (if bc then f₁ else f₂) x (fuel - 1 - stc) (by omega)
                cases hrf : evalTrans (if bc then f₁ else f₂) x (fuel - 1 - stc) with
                | mk rf stf =>
                  rw [hrf] at hst; cases rf with
                  | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
                  | some y =>
                    have hlen := ihT_len (if bc then f₁ else f₂) x _ y stf (by omega) hrf
                    exact ⟨by dsimp only at hst ⊢; omega, fun y' st' heq => by cases heq; omega⟩
      | compT g f₁ =>
        dsimp only [evalTransStep]; by_cases h1 : fuel < 1
        · simp only [h1, ↓reduceDIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h1, ↓reduceDIte]
          cases hrf : evalTrans f₁ x (fuel - 1) with
          | mk rf stf =>
            cases rf with
            | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
            | some y =>
              dsimp only; by_cases h2 : fuel - 1 < stf
              · simp only [h2, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
              · simp only [h2, ↓reduceIte]
                have hlen1 := ihT_len f₁ x (fuel - 1) y stf (by omega) hrf
                have hst2 := ihT_st g y (fuel - 1 - stf) (by omega)
                cases hrg : evalTrans g y (fuel - 1 - stf) with
                | mk rg stg =>
                  rw [hrg] at hst2; cases rg with
                  | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
                  | some z =>
                    have hlen2 := ihT_len g y (fuel - 1 - stf) z stg (by omega) hrg
                    exact ⟨by dsimp only at hst2 ⊢; omega, fun z' st' heq => by cases heq; omega⟩
      | patchFiniteT co tbl base =>
        dsimp only [evalTransStep]; by_cases h1 : fuel < x.length + maxWordTableValLen tbl + 1
        · simp only [h1, ↓reduceDIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h1, ↓reduceDIte]; by_cases hcut : x.length < co
          · simp only [hcut, ↓reduceIte]
            exact ⟨by omega, fun y st heq => by
              cases heq; have hl := lookupWordTable_length_le tbl x; omega⟩
          · simp only [hcut, ↓reduceIte]
            have hst := ihT_st base x (fuel - (x.length + maxWordTableValLen tbl + 1)) (by omega)
            cases hrb : evalTrans base x (fuel - (x.length + maxWordTableValLen tbl + 1)) with
            | mk rb stb =>
              rw [hrb] at hst; cases rb with
              | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
              | some y =>
                have hlen := ihT_len base x _ y stb (by omega) hrb
                exact ⟨by dsimp only at hst ⊢; omega, fun y' st' heq => by cases heq; omega⟩
      | padUniversalT e c k =>
        dsimp only [evalTransStep]
        by_cases h : fuel < 2 * e + 4 + x.length + c * (x.length + 1) ^ k + 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by cases heq; simp only [pairWord_length, unary_length]; omega⟩
      | reIndexPairT =>
        dsimp only [evalTransStep]
        by_cases h : fuel < 2 * (Nat.unpair (unpairWord x).1.length).1 +
            2 * (Nat.unpair (unpairWord x).1.length).2 + x.length + 5
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by
            cases heq; have hsnd := unpairWord_snd_length_le x
            simp only [pairWord_length, unary_length]; omega⟩
      | projLeftT =>
        dsimp only [evalTransStep]; by_cases h : fuel < x.length + 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by cases heq; have := unpairWord_fst_length_le x; omega⟩
      | projRightT =>
        dsimp only [evalTransStep]; by_cases h : fuel < x.length + 1
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by cases heq; have := unpairWord_snd_length_le x; omega⟩
      | pairLeftConstT u =>
        dsimp only [evalTransStep]; by_cases h : fuel < 2 * u.length + 3
        · simp only [h, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceIte]
          exact ⟨by omega, fun y st heq => by cases heq; simp only [pairWord_length]; omega⟩
      | clockedTrans j c k =>
        dsimp only [evalTransStep]; by_cases h : fuel < c * (x.length + 1) ^ k + 2
        · simp only [h, ↓reduceDIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h, ↓reduceDIte]
          have hst := ihT_st (decodeTrans j) x (c * (x.length + 1) ^ k) (by omega)
          cases hr : evalTrans (decodeTrans j) x (c * (x.length + 1) ^ k) with
          | mk r st =>
            rw [hr] at hst; cases r with
            | none => exact ⟨by omega, fun y st' heq => by cases heq; simp⟩
            | some y =>
              have hlen := ihT_len (decodeTrans j) x _ y st (by omega) hr
              exact ⟨by omega, fun y' st' heq => by
                dsimp only [Option.getD] at heq hst
                cases heq; omega⟩
      | mapLeftT f₁ =>
        dsimp only [evalTransStep]; by_cases h1 : fuel < x.length + 3
        · simp only [h1, ↓reduceDIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
        · simp only [h1, ↓reduceDIte]
          cases hrf : evalTrans f₁ (unpairWord x).1 (fuel - (x.length + 3)) with
          | mk rf stf =>
            cases rf with
            | none => exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
            | some u' =>
              dsimp only; by_cases h2 : fuel < x.length + 3 + 2 * stf + 2
              · simp only [h2, ↓reduceIte]; exact ⟨le_refl fuel, fun _ _ heq => by simp at heq⟩
              · simp only [h2, ↓reduceIte]
                have hlen := ihT_len f₁ (unpairWord x).1 _ u' stf (by omega) hrf
                have hup := unpairWord_length_le x
                exact ⟨by omega, fun y' st' heq => by cases heq; simp only [pairWord_length]; omega⟩

/-- Step count of `evalWP` never exceeds the provided fuel. -/
theorem evalWP_steps_le (p : WordProg) (x : Word) (fuel : ℕ) : (evalWP p x fuel).2 ≤ fuel :=
  (eval_bounds fuel).1 p x

/-- Step count of `evalTrans` never exceeds the provided fuel. -/
theorem evalTrans_steps_le (f : WordTrans) (x : Word) (fuel : ℕ) : (evalTrans f x fuel).2 ≤ fuel :=
  ((eval_bounds fuel).2 f x).1

/-- Output length of a terminating `evalTrans` call is bounded by `|x| + steps`. -/
theorem evalTrans_output_len_le {f : WordTrans} {x y : Word} {fuel st : ℕ}
    (h : evalTrans f x fuel = (some y, st)) : y.length ≤ x.length + st :=
  ((eval_bounds fuel).2 f x).2 y st h

/-- Fuel monotonicity for `checkHardRedList` given monotone sub-evaluators. -/
theorem checkHardRedList_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    {eP₁ : WordProg → Word → (f : ℕ) → f < b₁ → Option Bool × ℕ}
    {eT₁ : WordTrans → Word → (f : ℕ) → f < b₁ → Option Word × ℕ}
    {eP₂ : WordProg → Word → (f : ℕ) → f < b₂ → Option Bool × ℕ}
    {eT₂ : WordTrans → Word → (f : ℕ) → f < b₂ → Option Word × ℕ}
    (hP : ∀ q w f₁ f₂ (h₁ : f₁ < b₁) (h₂ : f₂ < b₂) b st,
      f₁ ≤ f₂ → eP₁ q w f₁ h₁ = (some b, st) → eP₂ q w f₂ h₂ = (some b, st))
    (hT : ∀ g w f (h₁ : f < b₁) (h₂ : f < b₂), eT₁ g w f h₁ = eT₂ g w f h₂)
    (pA uC : WordProg) (i j c k : ℕ) (ys : List Word)
    {rem₁ rem₂ : ℕ} (hrem₁ : rem₁ < b₁) (hrem₂ : rem₂ < b₂) (hrem : rem₁ ≤ rem₂)
    {res : Bool} {st : ℕ}
    (heq : checkHardRedList eP₁ eT₁ pA uC i j c k ys rem₁ hrem₁ = (some res, st)) :
    checkHardRedList eP₂ eT₂ pA uC i j c k ys rem₂ hrem₂ = (some res, st) := by
  induction ys generalizing rem₁ rem₂ res st with
  | nil => simpa [checkHardRedList] using heq
  | cons y ys ih =>
    unfold checkHardRedList at heq ⊢; dsimp only at heq ⊢
    by_cases h1 : rem₁ < (c + 1) * (y.length + 1) ^ k + 2
    · simp [h1] at heq
    · have h1' : ¬ rem₂ < (c + 1) * (y.length + 1) ^ k + 2 := by omega
      simp only [h1, ↓reduceDIte] at heq; simp only [h1', ↓reduceDIte]
      have hz := hT (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k) (by omega) (by omega)
      simp only [← hz]
      cases hpa : eP₁ pA y (rem₁ - ((c + 1) * (y.length + 1) ^ k + 2)) (by omega) with
      | mk ra sta =>
        rw [hpa] at heq; cases ra with
        | none => simp at heq
        | some ba =>
          rw [hP pA y _ (rem₂ - ((c + 1) * (y.length + 1) ^ k + 2)) (by omega) (by omega)
            ba sta (by omega) hpa]
          dsimp only at heq ⊢
          by_cases h2 : rem₁ - ((c + 1) * (y.length + 1) ^ k + 2) < sta + 1
          · simp [h2] at heq
          · have h2' : ¬ rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) < sta + 1 := by omega
            simp only [h2, ↓reduceDIte] at heq; simp only [h2', ↓reduceDIte]
            cases hpu : eP₁ uC _ _ _ with
            | mk ru stu =>
              rw [hpu] at heq; cases ru with
              | none => simp at heq
              | some bu =>
                have hpu2 := hP uC _ _ (rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1))
                  (by omega) (by omega) bu stu (by omega) hpu
                simp only [hpu2]
                dsimp only at heq ⊢
                by_cases h3 : rem₁ - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) < stu + 1
                · simp [h3] at heq
                · have h3' : ¬ rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) < stu + 1 := by omega
                  simp only [h3, ↓reduceDIte] at heq; simp only [h3', ↓reduceDIte]
                  cases hne : (ba != bu)
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                    cases hrec : checkHardRedList eP₁ eT₁ pA uC i j c k ys _ _ with
                    | mk rr str =>
                      rw [hrec] at heq; cases rr with
                      | none => simp at heq
                      | some rres =>
                        have hrec2 := ih (rem₂ := rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (sta + 1) - (stu + 1))
                          (by omega) (by omega) (by omega) hrec
                        simp only [hrec2]; exact heq
                  · simp only [hne, ↓reduceIte] at heq ⊢; exact heq

/-- Fuel monotonicity for `evalJoinWord`. -/
theorem evalJoinWord_mono {b₁ b₂ : ℕ}
    {eP₁ : WordProg → Word → (f : ℕ) → f < b₁ → Option Bool × ℕ}
    {eP₂ : WordProg → Word → (f : ℕ) → f < b₂ → Option Bool × ℕ}
    (hP : ∀ q w f₁ f₂ (h₁ : f₁ < b₁) (h₂ : f₂ < b₂) b st,
      f₁ ≤ f₂ → eP₁ q w f₁ h₁ = (some b, st) → eP₂ q w f₂ h₂ = (some b, st))
    (pA uC : WordProg) (i : ℕ) (z : Word)
    {r₁ r₂ : ℕ} (h₁ : r₁ < b₁) (h₂ : r₂ < b₂) (hle : r₁ ≤ r₂) {b : Bool} {st : ℕ}
    (heq : evalJoinWord eP₁ pA uC i z r₁ h₁ = (some b, st)) :
    evalJoinWord eP₂ pA uC i z r₂ h₂ = (some b, st) := by
  cases z with
  | nil => exact heq
  | cons bit z' =>
    cases bit
    · exact hP uC (pairWord (unary i) z') r₁ r₂ h₁ h₂ b st hle heq
    · exact hP pA z' r₁ r₂ h₁ h₂ b st hle heq

/-- Fuel monotonicity for `checkHardJoinRedList` given monotone sub-evaluators. -/
theorem checkHardJoinRedList_mono {b₁ b₂ : ℕ} (hb : b₁ ≤ b₂)
    {eP₁ : WordProg → Word → (f : ℕ) → f < b₁ → Option Bool × ℕ}
    {eT₁ : WordTrans → Word → (f : ℕ) → f < b₁ → Option Word × ℕ}
    {eP₂ : WordProg → Word → (f : ℕ) → f < b₂ → Option Bool × ℕ}
    {eT₂ : WordTrans → Word → (f : ℕ) → f < b₂ → Option Word × ℕ}
    (hP : ∀ q w f₁ f₂ (h₁ : f₁ < b₁) (h₂ : f₂ < b₂) b st,
      f₁ ≤ f₂ → eP₁ q w f₁ h₁ = (some b, st) → eP₂ q w f₂ h₂ = (some b, st))
    (hT : ∀ g w f (h₁ : f < b₁) (h₂ : f < b₂), eT₁ g w f h₁ = eT₂ g w f h₂)
    (pB pA uC : WordProg) (i j c k : ℕ) (ys : List Word)
    {rem₁ rem₂ : ℕ} (hrem₁ : rem₁ < b₁) (hrem₂ : rem₂ < b₂) (hrem : rem₁ ≤ rem₂)
    {res : Bool} {st : ℕ}
    (heq : checkHardJoinRedList eP₁ eT₁ pB pA uC i j c k ys rem₁ hrem₁ = (some res, st)) :
    checkHardJoinRedList eP₂ eT₂ pB pA uC i j c k ys rem₂ hrem₂ = (some res, st) := by
  induction ys generalizing rem₁ rem₂ res st with
  | nil => simpa [checkHardJoinRedList] using heq
  | cons y ys ih =>
    unfold checkHardJoinRedList at heq ⊢; dsimp only at heq ⊢
    by_cases h1 : rem₁ < (c + 1) * (y.length + 1) ^ k + 2
    · simp [h1] at heq
    · have h1' : ¬ rem₂ < (c + 1) * (y.length + 1) ^ k + 2 := by omega
      simp only [h1, ↓reduceDIte] at heq; simp only [h1', ↓reduceDIte]
      have hz := hT (decodeTrans j) y ((c + 1) * (y.length + 1) ^ k) (by omega) (by omega)
      simp only [← hz]
      cases hpb : eP₁ pB y (rem₁ - ((c + 1) * (y.length + 1) ^ k + 2)) (by omega) with
      | mk rb stb =>
        rw [hpb] at heq; cases rb with
        | none => simp at heq
        | some bb =>
          have hpb2 := hP pB y _ (rem₂ - ((c + 1) * (y.length + 1) ^ k + 2)) (by omega) (by omega)
            bb stb (by omega) hpb
          simp only [hpb2]
          dsimp only at heq ⊢
          by_cases h2 : rem₁ - ((c + 1) * (y.length + 1) ^ k + 2) < stb + 1
          · simp [h2] at heq
          · have h2' : ¬ rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) < stb + 1 := by omega
            simp only [h2, ↓reduceDIte] at heq; simp only [h2', ↓reduceDIte]
            cases hpu : evalJoinWord eP₁ pA uC i _ _ _ with
            | mk ru stu =>
              rw [hpu] at heq; cases ru with
              | none => simp at heq
              | some bu =>
                have hpu2 := evalJoinWord_mono hP pA uC i _
                  (r₂ := rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1))
                  (by omega) (by omega) (by omega) hpu
                simp only [hpu2]; dsimp only at heq ⊢
                by_cases h3 : rem₁ - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) < stu + 1
                · simp [h3] at heq
                · have h3' : ¬ rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) < stu + 1 := by omega
                  simp only [h3, ↓reduceDIte] at heq; simp only [h3', ↓reduceDIte]
                  cases hne : (bb != bu)
                  · simp only [hne, Bool.false_eq_true, ↓reduceIte] at heq ⊢
                    cases hrec : checkHardJoinRedList eP₁ eT₁ pB pA uC i j c k ys _ _ with
                    | mk rr str =>
                      rw [hrec] at heq; cases rr with
                      | none => simp at heq
                      | some rres =>
                        have hrec2 := ih (rem₂ := rem₂ - ((c + 1) * (y.length + 1) ^ k + 2) - (stb + 1) - (stu + 1))
                          (by omega) (by omega) (by omega) hrec
                        simp only [hrec2]; exact heq
                  · simp only [hne, ↓reduceIte] at heq ⊢; exact heq

/-- Simultaneous exact-result-and-step fuel monotonicity for `evalWP` and `evalTrans`. -/
theorem eval_mono_both (fuel₁ : ℕ) :
    (∀ p x fuel₂ b st, fuel₁ ≤ fuel₂ → evalWP p x fuel₁ = (some b, st) →
      evalWP p x fuel₂ = (some b, st)) ∧
    (∀ f x fuel₂ y st, fuel₁ ≤ fuel₂ → evalTrans f x fuel₁ = (some y, st) →
      evalTrans f x fuel₂ = (some y, st)) := by
  induction fuel₁ using Nat.strong_induction_on with
  | h fuel₁ ih =>
    have ihP : ∀ p x f₁ f₂ b st, f₁ < fuel₁ → f₁ ≤ f₂ →
        evalWP p x f₁ = (some b, st) → evalWP p x f₂ = (some b, st) :=
      fun p x f₁ f₂ b st hlt hle heq => (ih f₁ hlt).1 p x f₂ b st hle heq
    have ihT : ∀ g x f₁ f₂ y st, f₁ < fuel₁ → f₁ ≤ f₂ →
        evalTrans g x f₁ = (some y, st) → evalTrans g x f₂ = (some y, st) :=
      fun g x f₁ f₂ y st hlt hle heq => (ih f₁ hlt).2 g x f₂ y st hle heq
    constructor
    · intro p x fuel₂ b st hle heq; rw [evalWP_eq] at heq ⊢
      cases p with
      | constB b₀ => exact flat_mono hle heq
      | iteP pc p₁ p₂ =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrc : evalWP pc x (fuel₁ - 1) with
          | mk rc stc =>
            rw [hrc] at heq; cases rc with
            | none => simp at heq
            | some bc =>
              rw [ihP pc x _ (fuel₂ - 1) bc stc (by omega) (by omega) hrc]; dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stc
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stc := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases hrb : evalWP (if bc then p₁ else p₂) x (fuel₁ - 1 - stc) with
                | mk rb stb =>
                  rw [hrb] at heq; cases rb with
                  | none => simp at heq
                  | some b' =>
                    rw [ihP (if bc then p₁ else p₂) x _ (fuel₂ - 1 - stc) b' stb (by omega) (by omega) hrb]
                    exact heq
      | dfaProg ns t0 t1 acc => exact flat_mono hle heq
      | logSpaceProg M => exact flat_mono hle heq
      | patchFinite co tbl base =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < x.length + tbl.length + 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < x.length + tbl.length + 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          by_cases hcut : x.length < co
          · simp only [hcut, ↓reduceIte] at heq ⊢; exact heq
          · simp only [hcut, ↓reduceIte] at heq ⊢
            cases hrb : evalWP base x (fuel₁ - (x.length + tbl.length + 1)) with
            | mk rb stb =>
              rw [hrb] at heq; cases rb with
              | none => simp at heq
              | some b' =>
                rw [ihP base x _ (fuel₂ - (x.length + tbl.length + 1)) b' stb (by omega) (by omega) hrb]
                exact heq
      | precompTrans f p₁ =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrf : evalTrans f x (fuel₁ - 1) with
          | mk rf stf =>
            rw [hrf] at heq; cases rf with
            | none => simp at heq
            | some y =>
              rw [ihT f x _ (fuel₂ - 1) y stf (by omega) (by omega) hrf]; dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stf
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stf := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases hrp : evalWP p₁ y (fuel₁ - 1 - stf) with
                | mk rp stp =>
                  rw [hrp] at heq; cases rp with
                  | none => simp at heq
                  | some b' =>
                    rw [ihP p₁ y _ (fuel₂ - 1 - stf) b' stp (by omega) (by omega) hrp]; exact heq
      | univExpSim => exact dflat_mono hle (fun _ _ => rfl) heq
      | univNPVerifier =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < (unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 2
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < (unpairWord (unpairWord (unpairWord x).1).2).2.length + x.length + 2 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          by_cases hlen : (unpairWord x).2.length ≤ (unpairWord (unpairWord (unpairWord x).1).2).2.length
          · simp only [hlen, ↓reduceIte] at heq ⊢; exact heq
          · simp only [hlen, ↓reduceIte] at heq ⊢; exact heq
      | expDiagProg => exact dflat_mono hle (fun _ _ => rfl) heq
      | polyEnumProg => exact dflat_mono hle (fun _ _ => rfl) heq
      | npEnumProg => exact dflat_mono hle (fun _ _ => rfl) heq
      | expEnumProg => exact dflat_mono hle (fun _ _ => rfl) heq
      | logSpaceEnumProg => exact flat_mono hle heq
      | pRedEnumProg pB =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < ((unpairTriple (unpairWord x).1.length).2.1 + 1) *
            ((unpairWord x).2.length + 1) ^ (unpairTriple (unpairWord x).1.length).2.2 + 2
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < ((unpairTriple (unpairWord x).1.length).2.1 + 1) *
              ((unpairWord x).2.length + 1) ^ (unpairTriple (unpairWord x).1.length).2.2 + 2 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrb : evalWP pB _ (fuel₁ - _) with
          | mk rb stb =>
            rw [hrb] at heq; cases rb with
            | none => simp at heq
            | some b' => rw [ihP pB _ _ (fuel₂ - _) b' stb (by omega) (by omega) hrb]; exact heq
      | hardEnumProg pA uC =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrc : checkHardRedList (bound := fuel₁) _ _ _ _ _ _ _ _ _ (fuel₁ - 1) (by omega) with
          | mk rc stc =>
            rw [hrc] at heq; cases rc with
            | none => simp at heq
            | some ok =>
              have hrc2 := checkHardRedList_mono hle
                (eP₁ := fun q w f _ => evalWP q w f) (eT₁ := fun g w f _ => evalTrans g w f)
                (eP₂ := fun q w f _ => evalWP q w f) (eT₂ := fun g w f _ => evalTrans g w f)
                (fun q w f1 f2 h1' _ b' st' hle' he' => ihP q w f1 f2 b' st' h1' hle' he')
                (fun _ _ _ _ _ => rfl) pA uC
                (unpairQuad (unpairWord x).1.length).1
                (unpairQuad (unpairWord x).1.length).2.1
                (unpairQuad (unpairWord x).1.length).2.2.1
                (unpairQuad (unpairWord x).1.length).2.2.2
                (wordsStrictlyShorter (unpairWord x).2.length)
                (rem₁ := fuel₁ - 1) (rem₂ := fuel₂ - 1) (by omega) (by omega) (by omega) hrc
              rw [hrc2]
              dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stc
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stc := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases ok
                · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
                  cases hrf : evalWP pA _ (fuel₁ - 1 - stc) with
                  | mk rf stf =>
                    rw [hrf] at heq; cases rf with
                    | none => simp at heq
                    | some b' => rw [ihP pA _ _ (fuel₂ - 1 - stc) b' stf (by omega) (by omega) hrf]; exact heq
                · simp only [↓reduceIte] at heq ⊢
                  cases hrf : evalWP uC _ (fuel₁ - 1 - stc) with
                  | mk rf stf =>
                    rw [hrf] at heq; cases rf with
                    | none => simp at heq
                    | some b' => rw [ihP uC _ _ (fuel₂ - 1 - stc) b' stf (by omega) (by omega) hrf]; exact heq
      | hardJoinEnumProg pB pA uC =>
        dsimp only [evalWPStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrc : checkHardJoinRedList (bound := fuel₁) _ _ _ _ _ _ _ _ _ _ (fuel₁ - 1) (by omega) with
          | mk rc stc =>
            rw [hrc] at heq; cases rc with
            | none => simp at heq
            | some ok =>
              have hrc2 := checkHardJoinRedList_mono hle
                (eP₁ := fun q w f _ => evalWP q w f) (eT₁ := fun g w f _ => evalTrans g w f)
                (eP₂ := fun q w f _ => evalWP q w f) (eT₂ := fun g w f _ => evalTrans g w f)
                (fun q w f1 f2 h1' _ b' st' hle' he' => ihP q w f1 f2 b' st' h1' hle' he')
                (fun _ _ _ _ _ => rfl) pB pA uC
                (unpairQuad (unpairWord x).1.length).1
                (unpairQuad (unpairWord x).1.length).2.1
                (unpairQuad (unpairWord x).1.length).2.2.1
                (unpairQuad (unpairWord x).1.length).2.2.2
                (wordsStrictlyShorter (unpairWord x).2.length)
                (rem₁ := fuel₁ - 1) (rem₂ := fuel₂ - 1) (by omega) (by omega) (by omega) hrc
              rw [hrc2]
              dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stc
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stc := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases ok
                · simp only [Bool.false_eq_true, ↓reduceIte] at heq ⊢
                  cases hrf : evalWP pB _ (fuel₁ - 1 - stc) with
                  | mk rf stf =>
                    rw [hrf] at heq; cases rf with
                    | none => simp at heq
                    | some b' => rw [ihP pB _ _ (fuel₂ - 1 - stc) b' stf (by omega) (by omega) hrf]; exact heq
                · simp only [↓reduceIte] at heq ⊢
                  cases hrf : evalWP uC _ (fuel₁ - 1 - stc) with
                  | mk rf stf =>
                    rw [hrf] at heq; cases rf with
                    | none => simp at heq
                    | some b' => rw [ihP uC _ _ (fuel₂ - 1 - stc) b' stf (by omega) (by omega) hrf]; exact heq
      | sch82GapProg pA₁ pA₂ pU₁ pU₂ =>
        exact dflat_mono hle (fun _ _ =>
          evalGapLoop_congr
            (e₁ := fun q w f _ => evalWP q w f) (e₂ := fun q w f _ => evalWP q w f)
            (fun _ _ _ _ _ => rfl) pA₁ pA₂ pU₁ pU₂ x.length (by omega) (by omega) 0 0 0 0) heq
      | cnfSatCheck => exact flat_mono hle heq
      | boundSnd c k p₁ => exact dflat_mono hle (fun _ _ => rfl) heq
    · intro f x fuel₂ y st hle heq; rw [evalTrans_eq] at heq ⊢
      cases f with
      | idT => exact flat_mono hle heq
      | constT w => exact flat_mono hle heq
      | prependBitT b => exact flat_mono hle heq
      | tailT => exact flat_mono hle heq
      | iteT cond f₁ f₂ =>
        dsimp only [evalTransStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrc : evalWP cond x (fuel₁ - 1) with
          | mk rc stc =>
            rw [hrc] at heq; cases rc with
            | none => simp at heq
            | some bc =>
              rw [ihP cond x _ (fuel₂ - 1) bc stc (by omega) (by omega) hrc]; dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stc
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stc := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases hrf : evalTrans (if bc then f₁ else f₂) x (fuel₁ - 1 - stc) with
                | mk rf stf =>
                  rw [hrf] at heq; cases rf with
                  | none => simp at heq
                  | some y' =>
                    rw [ihT (if bc then f₁ else f₂) x _ (fuel₂ - 1 - stc) y' stf (by omega) (by omega) hrf]
                    exact heq
      | compT g f₁ =>
        dsimp only [evalTransStep] at heq ⊢
        by_cases h1 : fuel₁ < 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrf : evalTrans f₁ x (fuel₁ - 1) with
          | mk rf stf =>
            rw [hrf] at heq; cases rf with
            | none => simp at heq
            | some y₁ =>
              rw [ihT f₁ x _ (fuel₂ - 1) y₁ stf (by omega) (by omega) hrf]; dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ - 1 < stf
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ - 1 < stf := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]
                cases hrg : evalTrans g y₁ (fuel₁ - 1 - stf) with
                | mk rg stg =>
                  rw [hrg] at heq; cases rg with
                  | none => simp at heq
                  | some z =>
                    rw [ihT g y₁ _ (fuel₂ - 1 - stf) z stg (by omega) (by omega) hrg]; exact heq
      | patchFiniteT co tbl base =>
        dsimp only [evalTransStep] at heq ⊢
        by_cases h1 : fuel₁ < x.length + maxWordTableValLen tbl + 1
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < x.length + maxWordTableValLen tbl + 1 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          by_cases hcut : x.length < co
          · simp only [hcut, ↓reduceIte] at heq ⊢; exact heq
          · simp only [hcut, ↓reduceIte] at heq ⊢
            cases hrb : evalTrans base x (fuel₁ - (x.length + maxWordTableValLen tbl + 1)) with
            | mk rb stb =>
              rw [hrb] at heq; cases rb with
              | none => simp at heq
              | some y' =>
                rw [ihT base x _ (fuel₂ - (x.length + maxWordTableValLen tbl + 1)) y' stb (by omega) (by omega) hrb]
                exact heq
      | padUniversalT e c k => exact flat_mono hle heq
      | reIndexPairT => exact flat_mono hle heq
      | projLeftT => exact flat_mono hle heq
      | projRightT => exact flat_mono hle heq
      | pairLeftConstT u => exact flat_mono hle heq
      | clockedTrans j c k => exact dflat_mono hle (fun _ _ => rfl) heq
      | mapLeftT f₁ =>
        dsimp only [evalTransStep] at heq ⊢
        by_cases h1 : fuel₁ < x.length + 3
        · simp [h1] at heq
        · have h2 : ¬ fuel₂ < x.length + 3 := by omega
          simp only [h1, ↓reduceDIte] at heq; simp only [h2, ↓reduceDIte]
          cases hrf : evalTrans f₁ (unpairWord x).1 (fuel₁ - (x.length + 3)) with
          | mk rf stf =>
            rw [hrf] at heq; cases rf with
            | none => simp at heq
            | some u' =>
              rw [ihT f₁ (unpairWord x).1 _ (fuel₂ - (x.length + 3)) u' stf (by omega) (by omega) hrf]
              dsimp only at heq ⊢
              by_cases hlt1 : fuel₁ < x.length + 3 + 2 * stf + 2
              · simp [hlt1] at heq
              · have hlt2 : ¬ fuel₂ < x.length + 3 + 2 * stf + 2 := by omega
                simp only [hlt1, ↓reduceIte] at heq; simp only [hlt2, ↓reduceIte]; exact heq

/-- Fuel monotonicity for `evalWP` (full pair form). -/
theorem evalWP_mono {p : WordProg} {x : Word} {f₁ f₂ st : ℕ} {b : Bool}
    (hle : f₁ ≤ f₂) (h : evalWP p x f₁ = (some b, st)) : evalWP p x f₂ = (some b, st) :=
  (eval_mono_both f₁).1 p x f₂ b st hle h

/-- Fuel monotonicity for `evalWP` (`.1` projection form). -/
theorem evalWP_mono_fst {p : WordProg} {x : Word} {f₁ f₂ : ℕ} {b : Bool}
    (hle : f₁ ≤ f₂) (h : (evalWP p x f₁).1 = some b) : (evalWP p x f₂).1 = some b :=
  congrArg Prod.fst (evalWP_mono hle (Prod.ext h rfl))

/-- Determinism of `evalWP`: any two terminating runs agree on their Boolean output. -/
theorem evalWP_det {p : WordProg} {x : Word} {f₁ f₂ : ℕ} {b₁ b₂ : Bool}
    (h₁ : (evalWP p x f₁).1 = some b₁) (h₂ : (evalWP p x f₂).1 = some b₂) : b₁ = b₂ := by
  have hm₁ := evalWP_mono_fst (le_max_left f₁ f₂) h₁
  have hm₂ := evalWP_mono_fst (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂; exact Option.some.inj hm₂

/-- Fuel monotonicity for `evalTrans` (full pair form). -/
theorem evalTrans_mono {f : WordTrans} {x y : Word} {f₁ f₂ st : ℕ}
    (hle : f₁ ≤ f₂) (h : evalTrans f x f₁ = (some y, st)) : evalTrans f x f₂ = (some y, st) :=
  (eval_mono_both f₁).2 f x f₂ y st hle h

/-- Fuel monotonicity for `evalTrans` (`.1` projection form). -/
theorem evalTrans_mono_fst {f : WordTrans} {x y : Word} {f₁ f₂ : ℕ}
    (hle : f₁ ≤ f₂) (h : (evalTrans f x f₁).1 = some y) : (evalTrans f x f₂).1 = some y :=
  congrArg Prod.fst (evalTrans_mono hle (Prod.ext h rfl))

/-- Determinism of `evalTrans`: any two terminating runs agree on their output word. -/
theorem evalTrans_det {f : WordTrans} {x y₁ y₂ : Word} {f₁ f₂ : ℕ}
    (h₁ : (evalTrans f x f₁).1 = some y₁) (h₂ : (evalTrans f x f₂).1 = some y₂) : y₁ = y₂ := by
  have hm₁ := evalTrans_mono_fst (le_max_left f₁ f₂) h₁
  have hm₂ := evalTrans_mono_fst (le_max_right f₁ f₂) h₂
  rw [hm₁] at hm₂; exact Option.some.inj hm₂

/-! ## Section 4: Concrete Complexity Classes, Reducibility, Completeness, and `P ≠ EXP` -/

/-- A `WordProg` `p` is total and decides `L` if on every input `x` it halts with `some (L x)`. -/
def TotalProg (p : WordProg) (L : Lang) : Prop :=
  ∀ x : Word, ∃ fuel : ℕ, (evalWP p x fuel).1 = some (L x)

/-- Decidable languages in the concrete `WordProg` model. -/
def DecidableLang (L : Lang) : Prop := ∃ p : WordProg, TotalProg p L

/-- Deterministic log-space `L = DSPACE(log n)` via multi-head 2DFAs (`LogSpaceMachine`). -/
def InL (L : Lang) : Prop := ∃ M : LogSpaceMachine, ∀ x : Word, runLogSpace M x = L x

/-- Deterministic polynomial time `P`: decided by a `WordProg` within `c * (|x| + 1)^k` steps. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ), 1 ≤ c ∧
    ∀ x : Word, (evalWP p x (c * (x.length + 1) ^ k)).1 = some (L x)

/-- Nondeterministic polynomial time `NP`: exists a `WordProg` verifier `v` and polynomial bound
`B(n) = c * (n + 1)^k` such that `x ∈ L ↔ ∃ w, |w| ≤ B(|x|) ∧ v(x, w)` accepts in `≤ B(|x|)` steps. -/
def InNP (L : Lang) : Prop :=
  ∃ (v : WordProg) (c k : ℕ), 1 ≤ c ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ c * (x.length + 1) ^ k ∧
        (evalWP v (pairWord x w) (c * (x.length + 1) ^ k)).1 = some true

/-- Complementary nondeterministic polynomial time `coNP`. -/
def InCoNP (L : Lang) : Prop := InNP (fun x => !L x)

/-- Deterministic exponential time `EXP = ⋃_k DTIME(2^(n^k))`. -/
def InEXP (L : Lang) : Prop :=
  ∃ (p : WordProg) (c k : ℕ), 1 ≤ c ∧
    ∀ x : Word, (evalWP p x (2 ^ (c * (x.length + 1) ^ k))).1 = some (L x)

/-- A concrete polynomial-time word transducer computing `g : Word → Word`. -/
def PolyTrans (f : WordTrans) (g : Word → Word) : Prop :=
  ∃ c k : ℕ, 1 ≤ c ∧ ∀ x : Word, (evalTrans f x (c * (x.length + 1) ^ k)).1 = some (g x)

/-- Concrete polynomial-time many-one reducibility `A ≤_m^p B`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ (f : WordTrans) (g : Word → Word), PolyTrans f g ∧ ∀ x : Word, A x = B (g x)

/-- `NP`-completeness under polynomial-time many-one reductions. -/
def IsNPComplete (L : Lang) : Prop := InNP L ∧ ∀ B : Lang, InNP B → PolyManyOneRed B L

/-- `EXP`-completeness under polynomial-time many-one reductions. -/
def IsEXPComplete (L : Lang) : Prop := InEXP L ∧ ∀ B : Lang, InEXP B → PolyManyOneRed B L

/-- Exact evaluation lemma for `WordProg.iteP`. -/
theorem evalWP_iteP {pc p₁ p₂ : WordProg} {x : Word} {fc fb fuel : ℕ} {bc b : Bool}
    (hc : (evalWP pc x fc).1 = some bc)
    (hb : (evalWP (if bc then p₁ else p₂) x fb).1 = some b)
    (hf : fc + fb + 1 ≤ fuel) :
    (evalWP (.iteP pc p₁ p₂) x fuel).1 = some b := by
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have h1 : ¬ fuel < 1 := by omega
  simp only [h1, ↓reduceDIte]
  have hcm : (evalWP pc x (fuel - 1)).1 = some bc := evalWP_mono_fst (by omega) hc
  have hcs : (evalWP pc x (fuel - 1)).2 ≤ fc := by
    have hmc := evalWP_mono (by omega : fc ≤ fuel - 1) (Prod.ext hc rfl)
    rw [hmc]; exact evalWP_steps_le pc x fc
  cases hrc : evalWP pc x (fuel - 1) with
  | mk rc stc =>
    rw [hrc] at hcm hcs; dsimp only at hcm hcs; subst hcm
    have hlt : ¬ fuel - 1 < stc := by omega
    simp only [hlt, ↓reduceIte]
    have hbm : (evalWP (if bc then p₁ else p₂) x (fuel - 1 - stc)).1 = some b :=
      evalWP_mono_fst (by omega) hb
    cases hrb : evalWP (if bc then p₁ else p₂) x (fuel - 1 - stc) with
    | mk rb stb => rw [hrb] at hbm; dsimp only at hbm; subst hbm; rfl

/-- Exact evaluation lemma for `notP`. -/
theorem evalWP_notP {p : WordProg} {x : Word} {fp fuel : ℕ} {b : Bool}
    (hp : (evalWP p x fp).1 = some b) (hf : fp + 2 ≤ fuel) :
    (evalWP (notP p) x fuel).1 = some (!b) := by
  refine evalWP_iteP hp ?_ (by omega : fp + 1 + 1 ≤ fuel)
  cases b <;> rw [evalWP_eq] <;> simp [evalWPStep]

/-- Exact evaluation lemma for `WordProg.precompTrans`. -/
theorem evalWP_precompTrans {f : WordTrans} {p : WordProg} {x y : Word} {ff fp fuel : ℕ} {b : Bool}
    (hf : (evalTrans f x ff).1 = some y) (hp : (evalWP p y fp).1 = some b)
    (hfuel : ff + fp + 1 ≤ fuel) :
    (evalWP (.precompTrans f p) x fuel).1 = some b := by
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have h1 : ¬ fuel < 1 := by omega
  simp only [h1, ↓reduceDIte]
  have hfm : (evalTrans f x (fuel - 1)).1 = some y := evalTrans_mono_fst (by omega) hf
  have hfs : (evalTrans f x (fuel - 1)).2 ≤ ff := by
    have hmf := evalTrans_mono (by omega : ff ≤ fuel - 1) (Prod.ext hf rfl)
    rw [hmf]; exact evalTrans_steps_le f x ff
  cases hrf : evalTrans f x (fuel - 1) with
  | mk rf stf =>
    rw [hrf] at hfm hfs; dsimp only at hfm hfs; subst hfm
    have hlt : ¬ fuel - 1 < stf := by omega
    simp only [hlt, ↓reduceIte]
    have hpm : (evalWP p y (fuel - 1 - stf)).1 = some b := evalWP_mono_fst (by omega) hp
    cases hrp : evalWP p y (fuel - 1 - stf) with
    | mk rp stp => rw [hrp] at hpm; dsimp only at hpm; subst hpm; rfl

/-- Exact evaluation lemma for `WordTrans.compT`. -/
theorem evalTrans_compT {g f : WordTrans} {x y z : Word} {ff fg fuel : ℕ}
    (hf : (evalTrans f x ff).1 = some y) (hg : (evalTrans g y fg).1 = some z)
    (hfuel : ff + fg + 1 ≤ fuel) :
    (evalTrans (.compT g f) x fuel).1 = some z := by
  rw [evalTrans_eq]; dsimp only [evalTransStep]
  have h1 : ¬ fuel < 1 := by omega
  simp only [h1, ↓reduceDIte]
  have hfm : (evalTrans f x (fuel - 1)).1 = some y := evalTrans_mono_fst (by omega) hf
  have hfs : (evalTrans f x (fuel - 1)).2 ≤ ff := by
    have hmf := evalTrans_mono (by omega : ff ≤ fuel - 1) (Prod.ext hf rfl)
    rw [hmf]; exact evalTrans_steps_le f x ff
  cases hrf : evalTrans f x (fuel - 1) with
  | mk rf stf =>
    rw [hrf] at hfm hfs; dsimp only at hfm hfs; subst hfm
    have hlt : ¬ fuel - 1 < stf := by omega
    simp only [hlt, ↓reduceIte]
    have hgm : (evalTrans g y (fuel - 1 - stf)).1 = some z := evalTrans_mono_fst (by omega) hg
    cases hrg : evalTrans g y (fuel - 1 - stf) with
    | mk rg stg => rw [hrg] at hgm; dsimp only at hgm; subst hgm; rfl

/-- Exact evaluation lemma for `WordTrans.iteT`. -/
theorem evalTrans_iteT {cond : WordProg} {f₁ f₂ : WordTrans} {x y : Word} {fc fb fuel : ℕ} {bc : Bool}
    (hc : (evalWP cond x fc).1 = some bc)
    (hb : (evalTrans (if bc then f₁ else f₂) x fb).1 = some y)
    (hfuel : fc + fb + 1 ≤ fuel) :
    (evalTrans (.iteT cond f₁ f₂) x fuel).1 = some y := by
  rw [evalTrans_eq]; dsimp only [evalTransStep]
  have h1 : ¬ fuel < 1 := by omega
  simp only [h1, ↓reduceDIte]
  have hcm : (evalWP cond x (fuel - 1)).1 = some bc := evalWP_mono_fst (by omega) hc
  have hcs : (evalWP cond x (fuel - 1)).2 ≤ fc := by
    have hmc := evalWP_mono (by omega : fc ≤ fuel - 1) (Prod.ext hc rfl)
    rw [hmc]; exact evalWP_steps_le cond x fc
  cases hrc : evalWP cond x (fuel - 1) with
  | mk rc stc =>
    rw [hrc] at hcm hcs; dsimp only at hcm hcs; subst hcm
    have hlt : ¬ fuel - 1 < stc := by omega
    simp only [hlt, ↓reduceIte]
    have hbm : (evalTrans (if bc then f₁ else f₂) x (fuel - 1 - stc)).1 = some y :=
      evalTrans_mono_fst (by omega) hb
    cases hrf : evalTrans (if bc then f₁ else f₂) x (fuel - 1 - stc) with
    | mk rf stf => rw [hrf] at hbm; dsimp only at hbm; subst hbm; rfl

/-- Exact evaluation lemma for `WordTrans.mapLeftT`. -/
theorem evalTrans_mapLeftT {f : WordTrans} {u w u' : Word} {ff fuel : ℕ}
    (hf : (evalTrans f u ff).1 = some u')
    (hfuel : (pairWord u w).length + 3 + 2 * ff + 2 ≤ fuel) :
    (evalTrans (.mapLeftT f) (pairWord u w) fuel).1 = some (pairWord u' w) := by
  rw [evalTrans_eq]; dsimp only [evalTransStep]
  have h1 : ¬ fuel < (pairWord u w).length + 3 := by omega
  simp only [h1, ↓reduceDIte, unpairWord_pairWord]
  have hfm : (evalTrans f u (fuel - ((pairWord u w).length + 3))).1 = some u' :=
    evalTrans_mono_fst (by omega) hf
  have hfs : (evalTrans f u (fuel - ((pairWord u w).length + 3))).2 ≤ ff := by
    have hmf := evalTrans_mono (by omega : ff ≤ fuel - ((pairWord u w).length + 3)) (Prod.ext hf rfl)
    rw [hmf]; exact evalTrans_steps_le f u ff
  cases hrf : evalTrans f u (fuel - ((pairWord u w).length + 3)) with
  | mk rf stf =>
    rw [hrf] at hfm hfs; dsimp only at hfm hfs; subst hfm
    have hlt : ¬ fuel < (pairWord u w).length + 3 + 2 * stf + 2 := by omega
    simp only [hlt, ↓reduceIte]

/-- Exact evaluation lemma for `WordProg.patchFinite`. -/
theorem evalWP_patchFinite {co : ℕ} {tbl : List (Word × Bool)} {base : WordProg}
    {x : Word} {fb fuel : ℕ} {b : Bool}
    (hfuel : x.length + tbl.length + 1 + fb ≤ fuel)
    (hbase : ¬ x.length < co → (evalWP base x fb).1 = some b) :
    (evalWP (.patchFinite co tbl base) x fuel).1 =
      some (if x.length < co then lookupBoolTable tbl x else b) := by
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have h1 : ¬ fuel < x.length + tbl.length + 1 := by omega
  simp only [h1, ↓reduceDIte]
  by_cases hcut : x.length < co
  · simp only [hcut, ↓reduceIte]
  · simp only [hcut, ↓reduceIte]
    have hbm := evalWP_mono_fst (by omega : fb ≤ fuel - (x.length + tbl.length + 1)) (hbase hcut)
    cases hrb : evalWP base x (fuel - (x.length + tbl.length + 1)) with
    | mk rb stb => rw [hrb] at hbm; dsimp only at hbm; subst hbm; rfl

/-- Exact evaluation lemma for `WordTrans.patchFiniteT`. -/
theorem evalTrans_patchFiniteT {co : ℕ} {tbl : List (Word × Word)} {base : WordTrans}
    {x y : Word} {fb fuel : ℕ}
    (hfuel : x.length + maxWordTableValLen tbl + 1 + fb ≤ fuel)
    (hbase : ¬ x.length < co → (evalTrans base x fb).1 = some y) :
    (evalTrans (.patchFiniteT co tbl base) x fuel).1 =
      some (if x.length < co then lookupWordTable tbl x else y) := by
  rw [evalTrans_eq]; dsimp only [evalTransStep]
  have h1 : ¬ fuel < x.length + maxWordTableValLen tbl + 1 := by omega
  simp only [h1, ↓reduceDIte]
  by_cases hcut : x.length < co
  · simp only [hcut, ↓reduceIte]
  · simp only [hcut, ↓reduceIte]
    have hbm := evalTrans_mono_fst (by omega : fb ≤ fuel - (x.length + maxWordTableValLen tbl + 1)) (hbase hcut)
    cases hrb : evalTrans base x (fuel - (x.length + maxWordTableValLen tbl + 1)) with
    | mk rb stb => rw [hrb] at hbm; dsimp only at hbm; subst hbm; rfl

/-- Exact evaluation of `isEmptyProg` in `|x| + 1` steps. -/
theorem evalWP_isEmptyProg (x : Word) {fuel : ℕ} (hf : x.length + 1 ≤ fuel) :
    (evalWP isEmptyProg x fuel).1 = some (decide (x = [])) := by
  rw [evalWP_eq]; dsimp only [isEmptyProg, evalWPStep]
  have h1 : ¬ fuel < x.length + 1 := by omega
  simp only [h1, ↓reduceIte, runDFATable]
  cases x with
  | nil => rfl
  | cons b bs =>
    have hfold : ∀ (w : Word), w.foldl (fun st (_ : Bool) => ([1, 1] : List ℕ)[st]?.getD 0 % 2) 1 = 1 := by
      intro w; induction w with
      | nil => rfl
      | cons _ ws ih => simpa using ih
    cases b <;> simp [hfold]

/-- Exact evaluation of `startsWithTrueProg` in `|x| + 1` steps. -/
theorem evalWP_startsWithTrueProg (x : Word) {fuel : ℕ} (hf : x.length + 1 ≤ fuel) :
    (evalWP startsWithTrueProg x fuel).1 = some (match x with | true :: _ => true | _ => false) := by
  rw [evalWP_eq]; dsimp only [startsWithTrueProg, evalWPStep]
  have h1 : ¬ fuel < x.length + 1 := by omega
  simp only [h1, ↓reduceIte, runDFATable]
  have hfold1 : ∀ (w : Word),
      w.foldl (fun st (b : Bool) => (if b then [2, 1, 2] else [1, 1, 2])[st]?.getD 0 % 3) 1 = 1 := by
    intro w; induction w with
    | nil => rfl
    | cons b ws ih => cases b <;> simpa using ih
  have hfold2 : ∀ (w : Word),
      w.foldl (fun st (b : Bool) => (if b then [2, 1, 2] else [1, 1, 2])[st]?.getD 0 % 3) 2 = 2 := by
    intro w; induction w with
    | nil => rfl
    | cons b ws ih => cases b <;> simpa using ih
  cases x with
  | nil => rfl
  | cons b bs => cases b <;> simp [hfold1, hfold2]

/-- Exact evaluation of `WordProg.boundSnd` on paired input `pairWord u w`. -/
theorem evalWP_boundSnd {c k : ℕ} {p : WordProg} {u w : Word} {fuel : ℕ}
    (hf : c * (u.length + 1) ^ k + (pairWord u w).length + 2 ≤ fuel) :
    (evalWP (.boundSnd c k p) (pairWord u w) fuel).1 =
      some (if w.length ≤ c * (u.length + 1) ^ k then
        (evalWP p (pairWord u w) (c * (u.length + 1) ^ k)).1 == some true else false) := by
  rw [evalWP_eq]; dsimp only [evalWPStep]; simp only [unpairWord_pairWord]
  have h1 : ¬ fuel < c * (u.length + 1) ^ k + (pairWord u w).length + 2 := by omega
  simp only [h1, ↓reduceDIte]

/-- Concrete gap indicator language computed by `sch82GapProg pA₁ pA₂ pU₁ pU₂`. -/
def sch82GapLang (pA₁ pA₂ pU₁ pU₂ : WordProg) (x : Word) : Bool :=
  evalGapLoop (bound := x.length + 1) (fun q w f _ => evalWP q w f) pA₁ pA₂ pU₁ pU₂
    x.length (Nat.lt_succ_self _) 0 0 0 0

/-- `sch82GapProg pA₁ pA₂ pU₁ pU₂` decides `sch82GapLang pA₁ pA₂ pU₁ pU₂` in `2 * |x| + 2` steps. -/
theorem evalWP_sch82GapProg (pA₁ pA₂ pU₁ pU₂ : WordProg) (x : Word) {fuel : ℕ}
    (hf : 2 * x.length + 2 ≤ fuel) :
    (evalWP (.sch82GapProg pA₁ pA₂ pU₁ pU₂) x fuel).1 = some (sch82GapLang pA₁ pA₂ pU₁ pU₂ x) := by
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have h1 : ¬ fuel < 2 * x.length + 2 := by omega
  simp only [h1, ↓reduceDIte, sch82GapLang]
  congr 1
  exact evalGapLoop_congr (e₁ := fun q w f _ => evalWP q w f) (e₂ := fun q w f _ => evalWP q w f)
    (fun _ _ _ _ _ => rfl) pA₁ pA₂ pU₁ pU₂ x.length (by omega) (Nat.lt_succ_self _) 0 0 0 0

/-- Every Schöning self-clocked lookback gap indicator lies in `InP` (linear time `2 * (|x| + 1)`). -/
theorem sch82GapLang_inP (pA₁ pA₂ pU₁ pU₂ : WordProg) :
    InP (sch82GapLang pA₁ pA₂ pU₁ pU₂) :=
  ⟨.sch82GapProg pA₁ pA₂ pU₁ pU₂, 2, 1, by omega, fun x =>
    evalWP_sch82GapProg pA₁ pA₂ pU₁ pU₂ x (by simp; omega)⟩

/-- Helper: every linear/polynomial sum `a * (n + 1)^p + b * (n + 1)^q + d` is bounded by
`(a + b + d) * (n + 1)^(max p q)`. -/
theorem poly_add_bound (a b d p q n : ℕ) :
    a * (n + 1) ^ p + b * (n + 1) ^ q + d ≤ (a + b + d) * (n + 1) ^ (max p q) := by
  have hp : (n + 1) ^ p ≤ (n + 1) ^ (max p q) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p q)
  have hq : (n + 1) ^ q ≤ (n + 1) ^ (max p q) :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right p q)
  have h1 : 1 ≤ (n + 1) ^ (max p q) := Nat.one_le_pow _ _ (Nat.succ_pos n)
  nlinarith

/-- `InL ⊆ InP`: every multi-head 2DFA runs in polynomial time `O((n + 2)^k)`. -/
theorem inL_subset_inP {L : Lang} (h : InL L) : InP L := by
  obtain ⟨M, hM⟩ := h
  refine ⟨.logSpaceProg M, (M.numStates + 1) * 2 ^ M.numHeads + 2, max M.numHeads 1, by omega, fun x => ?_⟩
  rw [evalWP_eq]; dsimp only [evalWPStep]
  have hpow2 : (x.length + 2) ^ M.numHeads ≤ (2 * (x.length + 1)) ^ M.numHeads :=
    Nat.pow_le_pow_left (by omega) M.numHeads
  have hmul : (2 * (x.length + 1)) ^ M.numHeads = 2 ^ M.numHeads * (x.length + 1) ^ M.numHeads :=
    Nat.mul_pow 2 (x.length + 1) M.numHeads
  have hm1 : (x.length + 1) ^ M.numHeads ≤ (x.length + 1) ^ max M.numHeads 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hm2 : (x.length + 1) ^ 1 ≤ (x.length + 1) ^ max M.numHeads 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)
  have hneed : M.stepBound x.length ≤
      ((M.numStates + 1) * 2 ^ M.numHeads + 2) * (x.length + 1) ^ max M.numHeads 1 := by
    unfold LogSpaceMachine.stepBound
    have : (M.numStates + 1) * (x.length + 2) ^ M.numHeads ≤
        (M.numStates + 1) * 2 ^ M.numHeads * (x.length + 1) ^ max M.numHeads 1 := by
      calc (M.numStates + 1) * (x.length + 2) ^ M.numHeads
          ≤ (M.numStates + 1) * (2 ^ M.numHeads * (x.length + 1) ^ M.numHeads) := by
            rw [← hmul]; exact Nat.mul_le_mul_left _ hpow2
        _ = ((M.numStates + 1) * 2 ^ M.numHeads) * (x.length + 1) ^ M.numHeads := by ring
        _ ≤ ((M.numStates + 1) * 2 ^ M.numHeads) * (x.length + 1) ^ max M.numHeads 1 :=
            Nat.mul_le_mul_left _ hm1
    simp only [pow_one] at hm2
    nlinarith
  have hnot : ¬ ((M.numStates + 1) * 2 ^ M.numHeads + 2) * (x.length + 1) ^ max M.numHeads 1 <
      M.stepBound x.length := by omega
  simp only [hnot, ↓reduceIte, hM x]

/-- Every language in `InP` is decidable (`InP ⊆ DecidableLang`). -/
theorem inP_subset_decidable {L : Lang} (h : InP L) : DecidableLang L := by
  obtain ⟨p, c, k, _, hp⟩ := h; exact ⟨p, fun x => ⟨c * (x.length + 1) ^ k, hp x⟩⟩

/-- Every language in `InEXP` is decidable (`InEXP ⊆ DecidableLang`). -/
theorem inEXP_subset_decidable {L : Lang} (h : InEXP L) : DecidableLang L := by
  obtain ⟨p, c, k, _, hp⟩ := h; exact ⟨p, fun x => ⟨2 ^ (c * (x.length + 1) ^ k), hp x⟩⟩

/-- `InP ⊆ InEXP`. -/
theorem inP_subset_inEXP {L : Lang} (h : InP L) : InEXP L := by
  obtain ⟨p, c, k, hc, hp⟩ := h
  exact ⟨p, c, k, hc, fun x => evalWP_mono_fst (nat_le_two_pow _) (hp x)⟩

/-- `emptyLang ∈ InP`. -/
theorem emptyLang_inP : InP emptyLang :=
  ⟨.constB false, 1, 0, le_refl 1, fun x => by rw [evalWP_eq]; simp [evalWPStep, emptyLang]⟩

/-- `fullLang ∈ InP`. -/
theorem fullLang_inP : InP fullLang :=
  ⟨.constB true, 1, 0, le_refl 1, fun x => by rw [evalWP_eq]; simp [evalWPStep, fullLang]⟩

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (h : InP L) : InP (fun x => !L x) := by
  obtain ⟨p, c, k, hc, hp⟩ := h
  refine ⟨notP p, c + 2, k, by omega, fun x => evalWP_notP (hp x) ?_⟩
  have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  nlinarith

/-- `InP` is closed under conditional branching `if G x then A₁ x else A₂ x`. -/
theorem inP_ite {G A₁ A₂ : Lang} (hG : InP G) (h₁ : InP A₁) (h₂ : InP A₂) :
    InP (fun x => if G x then A₁ x else A₂ x) := by
  obtain ⟨pG, cG, kG, _, hpG⟩ := hG
  obtain ⟨p₁, c₁, k₁, _, hp₁⟩ := h₁
  obtain ⟨p₂, c₂, k₂, _, hp₂⟩ := h₂
  refine ⟨.iteP pG p₁ p₂, cG + c₁ + c₂ + 1, max kG (max k₁ k₂), by omega, fun x => ?_⟩
  have hmG : (x.length + 1) ^ kG ≤ (x.length + 1) ^ max kG (max k₁ k₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hm1 : (x.length + 1) ^ k₁ ≤ (x.length + 1) ^ max kG (max k₁ k₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _))
  have hm2 : (x.length + 1) ^ k₂ ≤ (x.length + 1) ^ max kG (max k₁ k₂) :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _))
  have hpos : 1 ≤ (x.length + 1) ^ max kG (max k₁ k₂) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  cases hgx : G x
  · have hb : (evalWP (if false then p₁ else p₂) x (c₂ * (x.length + 1) ^ k₂)).1 = some (A₂ x) := hp₂ x
    simpa [hgx] using evalWP_iteP (by simpa [hgx] using hpG x) hb (by nlinarith)
  · have hb : (evalWP (if true then p₁ else p₂) x (c₁ * (x.length + 1) ^ k₁)).1 = some (A₁ x) := hp₁ x
    simpa [hgx] using evalWP_iteP (by simpa [hgx] using hpG x) hb (by nlinarith)

/-- `InP ⊆ InNP`. -/
theorem inP_subset_inNP {L : Lang} (h : InP L) : InNP L := by
  obtain ⟨p, c, k, hc, hp⟩ := h
  refine ⟨.precompTrans .projLeftT p, c + 4, max k 1, by omega, fun x => ?_⟩
  have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
  have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  constructor
  · intro hLx
    refine ⟨[], Nat.zero_le _, ?_⟩
    have hproj : (evalTrans .projLeftT (pairWord x []) ((pairWord x []).length + 1)).1 = some x := by
      rw [evalTrans_eq]; simp [evalTransStep]
    have hev := evalWP_precompTrans hproj (hp x) (fuel := (c + 4) * (x.length + 1) ^ max k 1)
      (by simp only [pairWord_length, List.length_nil]; nlinarith)
    rw [hLx] at hev; exact hev
  · rintro ⟨w, hw, hev⟩
    have hproj : (evalTrans .projLeftT (pairWord x w) ((pairWord x w).length + 1)).1 = some x := by
      rw [evalTrans_eq]; simp [evalTransStep]
    have htot := evalWP_precompTrans hproj (hp x)
      (fuel := (pairWord x w).length + 1 + c * (x.length + 1) ^ k + 1) (le_refl _)
    have hdet := evalWP_det hev htot
    exact hdet.symm

/-- `InP ⊆ InCoNP`. -/
theorem inP_subset_inCoNP {L : Lang} (h : InP L) : InCoNP L := inP_subset_inNP (inP_compl h)

/-- Power-of-two sum upper bound: if `a + 1 ≤ E` and `b + 1 ≤ E`, then `2^a + 2^b ≤ 2^E`. -/
theorem two_pow_add_le {a b E : ℕ} (ha : a + 1 ≤ E) (hb : b + 1 ≤ E) :
    2 ^ a + 2 ^ b ≤ 2 ^ E := by
  have h1 : 2 ^ a ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have h2 : 2 ^ b ≤ 2 ^ (E - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hE : E = (E - 1) + 1 := by omega
  have hsum : 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ E := by
    calc 2 ^ (E - 1) + 2 ^ (E - 1) = 2 ^ (E - 1) * 2 := by ring
      _ = 2 ^ ((E - 1) + 1) := (Nat.pow_succ 2 (E - 1)).symm
      _ = 2 ^ E := by rw [← hE]
  omega

/-- `InNP ⊆ InEXP`: deterministic brute-force witness enumeration decides any `NP` language
in exponential time `2^(O(n^k))`. -/
theorem inNP_subset_inEXP {L : Lang} (h : InNP L) : InEXP L := by
  obtain ⟨v, c, k, hc, hv⟩ := h
  let m := pairTriple (encodeProg v) (c - 1) k
  refine ⟨.precompTrans (.pairLeftConstT (unary m)) .npEnumProg, 4 * c + 4 * m + 16, max k 1, by omega,
    fun x => ?_⟩
  have hcm : (c - 1) + 1 = c := by omega
  let B := c * (x.length + 1) ^ k
  have hpair : (evalTrans (.pairLeftConstT (unary m)) x (2 * m + 3)).1 = some (pairWord (unary m) x) := by
    rw [evalTrans_eq]; simp [evalTransStep, unary_length]
  let needNP := (wordsUpTo B).length * (B + 2) + (pairWord (unary m) x).length + 2
  have hnp : (evalWP .npEnumProg (pairWord (unary m) x) needNP).1 = some (L x) := by
    rw [evalWP_eq]; dsimp only [evalWPStep, needNP, B, m]
    simp only [unpairWord_pairWord, unary_length, unpairTriple_pairTriple, hcm, decodeProg_encodeProg,
      Nat.lt_irrefl, ↓reduceDIte]
    congr 1; apply Bool.eq_iff_iff.mpr
    simp only [List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]
    exact (hv x).symm
  have hbound : 2 * m + 3 + needNP + 1 ≤ 2 ^ ((4 * c + 4 * m + 16) * (x.length + 1) ^ max k 1) := by
    have hws : (wordsUpTo B).length ≤ 2 ^ (B + 1) := wordsUpTo_length_le B
    have hB2 : B + 2 ≤ 2 ^ (B + 2) := nat_le_two_pow (B + 2)
    have hmul : (wordsUpTo B).length * (B + 2) ≤ 2 ^ (2 * B + 3) := by
      calc (wordsUpTo B).length * (B + 2) ≤ 2 ^ (B + 1) * 2 ^ (B + 2) := Nat.mul_le_mul hws hB2
        _ = 2 ^ (2 * B + 3) := by rw [← Nat.pow_add]; congr 1; omega
    have hrest : 2 * m + 3 + (pairWord (unary m) x).length + 2 + 1 ≤ 2 ^ (4 * m + x.length + 8) := by
      have hlen : 2 * m + 3 + (pairWord (unary m) x).length + 2 + 1 = 4 * m + x.length + 8 := by
        simp only [pairWord_length, unary_length]; omega
      rw [hlen]; exact nat_le_two_pow _
    have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hsum := two_pow_add_le
      (E := (4 * c + 4 * m + 16) * (x.length + 1) ^ max k 1)
      (a := 2 * B + 3) (b := 4 * m + x.length + 8)
      (by dsimp only [B]; nlinarith) (by nlinarith)
    dsimp only [needNP]; omega
  exact evalWP_precompTrans hpair hnp hbound

/-- `InCoNP ⊆ InEXP`. -/
theorem inCoNP_subset_inEXP {L : Lang} (h : InCoNP L) : InEXP L := by
  obtain ⟨p, c, k, hc, hp⟩ := inNP_subset_inEXP h
  refine ⟨notP p, c + 2, k, by omega, fun x => ?_⟩
  have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hle : 2 ^ (c * (x.length + 1) ^ k) + 2 ≤ 2 ^ ((c + 2) * (x.length + 1) ^ k) := by
    have h2 : 2 ≤ 2 ^ (c * (x.length + 1) ^ k) :=
      le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by nlinarith))
    have hsum := two_pow_add_le (a := c * (x.length + 1) ^ k) (b := 1)
      (E := (c + 2) * (x.length + 1) ^ k) (by nlinarith) (by nlinarith)
    omega
  simpa using evalWP_notP (hp x) hle

/-- Every language in `InNP` is decidable. -/
theorem inNP_subset_decidable {L : Lang} (h : InNP L) : DecidableLang L :=
  inEXP_subset_decidable (inNP_subset_inEXP h)

/-- Every language in `InCoNP` is decidable. -/
theorem inCoNP_subset_decidable {L : Lang} (h : InCoNP L) : DecidableLang L :=
  inEXP_subset_decidable (inCoNP_subset_inEXP h)

/-- `InNP` is closed under conditional branching on an `InP` guard `G`. -/
theorem inNP_ite {G A₁ A₂ : Lang} (hG : InP G) (h₁ : InNP A₁) (h₂ : InNP A₂) :
    InNP (fun x => if G x then A₁ x else A₂ x) := by
  obtain ⟨pG, cG, kG, _, hpG⟩ := hG
  obtain ⟨v₁, c₁, k₁, _, hv₁⟩ := h₁
  obtain ⟨v₂, c₂, k₂, _, hv₂⟩ := h₂
  let K := max (max kG 1) (max k₁ k₂)
  let C := 4 * (cG + c₁ + c₂ + 8)
  let vD := WordProg.iteP (.precompTrans .projLeftT pG) (.boundSnd c₁ k₁ v₁) (.boundSnd c₂ k₂ v₂)
  refine ⟨vD, C, K, by dsimp only [C]; omega, fun x => ?_⟩
  have h1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hmG : cG * (x.length + 1) ^ kG ≤ cG * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_left _ _)))
  have hm1 : x.length + 1 ≤ (x.length + 1) ^ K := by
    have hle : 1 ≤ K := le_trans (le_max_right kG 1) (le_max_left (max kG 1) (max k₁ k₂))
    simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) hle
  have hmk1 : c₁ * (x.length + 1) ^ k₁ ≤ c₁ * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hmk2 : c₂ * (x.length + 1) ^ k₂ ≤ c₂ * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hdetEv : ∀ (w : Word) (F : ℕ),
      2 * (pairWord x w).length + cG * (x.length + 1) ^ kG +
        max (c₁ * (x.length + 1) ^ k₁) (c₂ * (x.length + 1) ^ k₂) + 10 ≤ F →
      (evalWP vD (pairWord x w) F).1 =
        some (if G x then
          (if w.length ≤ c₁ * (x.length + 1) ^ k₁ then
            (evalWP v₁ (pairWord x w) (c₁ * (x.length + 1) ^ k₁)).1 == some true else false)
        else
          (if w.length ≤ c₂ * (x.length + 1) ^ k₂ then
            (evalWP v₂ (pairWord x w) (c₂ * (x.length + 1) ^ k₂)).1 == some true else false)) := by
    intro w F hF
    have hproj : (evalTrans .projLeftT (pairWord x w) ((pairWord x w).length + 1)).1 = some x := by
      rw [evalTrans_eq]; simp [evalTransStep]
    have hcond := evalWP_precompTrans hproj (hpG x)
      (fuel := (pairWord x w).length + 1 + cG * (x.length + 1) ^ kG + 1) (le_refl _)
    cases hgx : G x
    · have hb : (evalWP (if false then WordProg.boundSnd c₁ k₁ v₁ else .boundSnd c₂ k₂ v₂)
          (pairWord x w) (c₂ * (x.length + 1) ^ k₂ + (pairWord x w).length + 2)).1 = _ :=
        evalWP_boundSnd (c := c₂) (k := k₂) (p := v₂) (u := x) (w := w) (le_refl _)
      have hmax2 : c₂ * (x.length + 1) ^ k₂ ≤ max (c₁ * (x.length + 1) ^ k₁) (c₂ * (x.length + 1) ^ k₂) :=
        le_max_right _ _
      simpa [vD, hgx] using evalWP_iteP (by simpa [hgx] using hcond) hb
        (by simp only [pairWord_length] at hF ⊢; omega)
    · have hb : (evalWP (if true then WordProg.boundSnd c₁ k₁ v₁ else .boundSnd c₂ k₂ v₂)
          (pairWord x w) (c₁ * (x.length + 1) ^ k₁ + (pairWord x w).length + 2)).1 = _ :=
        evalWP_boundSnd (c := c₁) (k := k₁) (p := v₁) (u := x) (w := w) (le_refl _)
      have hmax1 : c₁ * (x.length + 1) ^ k₁ ≤ max (c₁ * (x.length + 1) ^ k₁) (c₂ * (x.length + 1) ^ k₂) :=
        le_max_left _ _
      simpa [vD, hgx] using evalWP_iteP (by simpa [hgx] using hcond) hb
        (by simp only [pairWord_length] at hF ⊢; omega)
  dsimp only
  constructor
  · intro hLx
    cases hgx : G x
    · rw [hgx] at hLx; simp only [Bool.false_eq_true, ↓reduceIte] at hLx
      obtain ⟨w, hw, hvw⟩ := (hv₂ x).mp hLx
      refine ⟨w, by dsimp only [C]; nlinarith, ?_⟩
      have hmax : max (c₁ * (x.length + 1) ^ k₁) (c₂ * (x.length + 1) ^ k₂) ≤
          (c₁ + c₂) * (x.length + 1) ^ K := by
        apply max_le <;> nlinarith
      have hev := hdetEv w (C * (x.length + 1) ^ K) (by
        simp only [pairWord_length]; dsimp only [C]; nlinarith)
      rw [hev, hgx]; simp [hw, hvw]
    · rw [hgx] at hLx; simp only [↓reduceIte] at hLx
      obtain ⟨w, hw, hvw⟩ := (hv₁ x).mp hLx
      refine ⟨w, by dsimp only [C]; nlinarith, ?_⟩
      have hmax : max (c₁ * (x.length + 1) ^ k₁) (c₂ * (x.length + 1) ^ k₂) ≤
          (c₁ + c₂) * (x.length + 1) ^ K := by
        apply max_le <;> nlinarith
      have hev := hdetEv w (C * (x.length + 1) ^ K) (by
        simp only [pairWord_length]; dsimp only [C]; nlinarith)
      rw [hev, hgx]; simp [hw, hvw]
  · rintro ⟨w, _, hvw⟩
    have htrue := evalWP_det hvw (hdetEv w _ (le_refl _))
    cases hgx : G x
    · rw [hgx] at htrue; simp only [Bool.false_eq_true, ↓reduceIte] at htrue ⊢
      by_cases hwl : w.length ≤ c₂ * (x.length + 1) ^ k₂
      · simp only [hwl, ↓reduceIte] at htrue
        exact (hv₂ x).mpr ⟨w, hwl, by simpa [beq_iff_eq] using htrue.symm⟩
      · simp [hwl] at htrue
    · rw [hgx] at htrue; simp only [↓reduceIte] at htrue ⊢
      by_cases hwl : w.length ≤ c₁ * (x.length + 1) ^ k₁
      · simp only [hwl, ↓reduceIte] at htrue
        exact (hv₁ x).mpr ⟨w, hwl, by simpa [beq_iff_eq] using htrue.symm⟩
      · simp [hwl] at htrue

/-- `InEXP` is closed under conditional branching on an `InP` guard `G`. -/
theorem inEXP_ite {G A₁ A₂ : Lang} (hG : InP G) (h₁ : InEXP A₁) (h₂ : InEXP A₂) :
    InEXP (fun x => if G x then A₁ x else A₂ x) := by
  obtain ⟨pG, cG, kG, _, hpG⟩ := hG
  obtain ⟨p₁, c₁, k₁, _, hp₁⟩ := h₁
  obtain ⟨p₂, c₂, k₂, _, hp₂⟩ := h₂
  let K := max kG (max k₁ k₂); let C := cG + c₁ + c₂ + 4
  refine ⟨.iteP pG p₁ p₂, C, K, by dsimp only [C]; omega, fun x => ?_⟩
  have h1 : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hmG : cG * (x.length + 1) ^ kG ≤ cG * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))
  have hm1 : c₁ * (x.length + 1) ^ k₁ ≤ c₁ * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_left _ _) (le_max_right _ _)))
  have hm2 : c₂ * (x.length + 1) ^ k₂ ≤ c₂ * (x.length + 1) ^ K :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) (le_trans (le_max_right _ _) (le_max_right _ _)))
  have hbound : ∀ m, m ≤ (c₁ + c₂) * (x.length + 1) ^ K →
      cG * (x.length + 1) ^ kG + 2 ^ m + 1 ≤ 2 ^ (C * (x.length + 1) ^ K) := by
    intro m hm
    have hG2 : cG * (x.length + 1) ^ kG + 1 ≤ 2 ^ (cG * (x.length + 1) ^ kG + 1) := nat_le_two_pow _
    have hsum := two_pow_add_le (a := cG * (x.length + 1) ^ kG + 1) (b := m)
      (E := C * (x.length + 1) ^ K) (by dsimp only [C]; nlinarith) (by dsimp only [C]; nlinarith)
    omega
  cases hgx : G x
  · simpa [hgx] using evalWP_iteP (by simpa [hgx] using hpG x)
      (by simpa using hp₂ x : (evalWP (if false then p₁ else p₂) x (2 ^ (c₂ * (x.length + 1) ^ k₂))).1 = some (A₂ x))
      (hbound _ (by nlinarith))
  · simpa [hgx] using evalWP_iteP (by simpa [hgx] using hpG x)
      (by simpa using hp₁ x : (evalWP (if true then p₁ else p₂) x (2 ^ (c₁ * (x.length + 1) ^ k₁))).1 = some (A₁ x))
      (hbound _ (by nlinarith))

/-- `PolyManyOneRed` is reflexive (`A ≤_m^p A`). -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨.idT, id, ⟨1, 0, le_refl 1, fun x => by rw [evalTrans_eq]; simp [evalTransStep]⟩, fun _ => rfl⟩

/-- Shared output-length and polynomial-composition bound for any polynomial-time transducer `f`. -/
theorem polyTrans_bound_compose {f : WordTrans} {g : Word → Word} {cf kf cB kB : ℕ}
    (hpf : ∀ x : Word, (evalTrans f x (cf * (x.length + 1) ^ kf)).1 = some (g x)) (x : Word) :
    let K' := max kf 1 * max kB 1
    (g x).length ≤ x.length + cf * (x.length + 1) ^ kf ∧
    cf * (x.length + 1) ^ kf ≤ cf * (x.length + 1) ^ K' ∧
    x.length + 1 ≤ (x.length + 1) ^ K' ∧
    1 ≤ (x.length + 1) ^ K' ∧
    cB * ((g x).length + 1) ^ kB ≤ cB * (cf + 2) ^ kB * (x.length + 1) ^ K' := by
  let K := max kf 1; let K' := K * max kB 1
  have hfx := hpf x
  have hst := evalTrans_steps_le f x (cf * (x.length + 1) ^ kf)
  have hlen : (g x).length ≤ x.length + cf * (x.length + 1) ^ kf :=
    le_trans (evalTrans_output_len_le (Prod.ext hfx rfl)) (Nat.add_le_add_left hst x.length)
  have hmkf : (x.length + 1) ^ kf ≤ (x.length + 1) ^ K :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
  have hm1 : x.length + 1 ≤ (x.length + 1) ^ K := by
    simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right kf 1)
  have h1K : 1 ≤ (x.length + 1) ^ K := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hy1 : (g x).length + 1 ≤ (cf + 2) * (x.length + 1) ^ K := by nlinarith
  have hy_pow : ((g x).length + 1) ^ kB ≤ (cf + 2) ^ kB * (x.length + 1) ^ (K * kB) := by
    calc ((g x).length + 1) ^ kB ≤ ((cf + 2) * (x.length + 1) ^ K) ^ kB := Nat.pow_le_pow_left hy1 kB
      _ = (cf + 2) ^ kB * ((x.length + 1) ^ K) ^ kB := Nat.mul_pow _ _ _
      _ = (cf + 2) ^ kB * (x.length + 1) ^ (K * kB) := by rw [← Nat.pow_mul]
  have hKkB : (x.length + 1) ^ (K * kB) ≤ (x.length + 1) ^ K' :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.mul_le_mul_left K (le_max_left _ _))
  have hK1 : (x.length + 1) ^ K ≤ (x.length + 1) ^ K' :=
    Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_mul_of_pos_right K (by omega))
  have h1big : 1 ≤ (x.length + 1) ^ K' := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hBg : cB * ((g x).length + 1) ^ kB ≤ cB * (cf + 2) ^ kB * (x.length + 1) ^ K' := by
    calc cB * ((g x).length + 1) ^ kB ≤ cB * ((cf + 2) ^ kB * (x.length + 1) ^ (K * kB)) :=
          Nat.mul_le_mul_left cB hy_pow
      _ = cB * (cf + 2) ^ kB * (x.length + 1) ^ (K * kB) := by ring
      _ ≤ cB * (cf + 2) ^ kB * (x.length + 1) ^ K' := Nat.mul_le_mul_left _ hKkB
  exact ⟨hlen, Nat.mul_le_mul_left cf (le_trans hmkf hK1), le_trans hm1 hK1, h1big, hBg⟩

/-- Composition of two polynomial-time transducers is polynomial-time. -/
theorem polyTrans_comp {f g : WordTrans} {hf_fn hg_fn : Word → Word}
    (hf : PolyTrans f hf_fn) (hg : PolyTrans g hg_fn) :
    PolyTrans (.compT g f) (fun x => hg_fn (hf_fn x)) := by
  obtain ⟨cf, kf, hcf, hpf⟩ := hf; obtain ⟨cg, kg, hcg, hpg⟩ := hg
  refine ⟨cf + cg * (cf + 2) ^ kg + 2, max kf 1 * max kg 1, by omega, fun x => ?_⟩
  obtain ⟨_, hcf', _, h1, hcg'⟩ := polyTrans_bound_compose (cB := cg) (kB := kg) hpf x
  exact evalTrans_compT (hpf x) (hpg (hf_fn x)) (by nlinarith)

/-- `PolyManyOneRed` is transitive (`A ≤_m^p B → B ≤_m^p C → A ≤_m^p C`). -/
theorem polyManyOneRed_trans {A B C : Lang} (h₁ : PolyManyOneRed A B) (h₂ : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  obtain ⟨f, gf, hpf, hAB⟩ := h₁; obtain ⟨g, gg, hpg, hBC⟩ := h₂
  exact ⟨.compT g f, fun x => gg (gf x), polyTrans_comp hpf hpg, fun x => (hAB x).trans (hBC (gf x))⟩

/-- Every language in `InP` reduces via `≤_m^p` to any nontrivial language `B`. -/
theorem polyManyOneRed_of_inP {A B : Lang} (hA : InP A) (hB : Nontrivial B) :
    PolyManyOneRed A B := by
  obtain ⟨p, c, k, hc, hp⟩ := hA; obtain ⟨⟨yt, hyt⟩, ⟨yf, hyf⟩⟩ := hB
  refine ⟨.iteT p (.constT yt) (.constT yf), fun x => if A x then yt else yf,
    ⟨c + max yt.length yf.length + 2, k, by omega, fun x => ?_⟩, fun x => ?_⟩
  · have h1 : 1 ≤ (x.length + 1) ^ k := Nat.one_le_pow _ _ (Nat.succ_pos _)
    cases hAx : A x
    · have hb : (evalTrans (if false then .constT yt else .constT yf) x (yf.length + 1)).1 = some yf := by
        rw [evalTrans_eq]; simp [evalTransStep]
      simpa [hAx] using evalTrans_iteT (by simpa [hAx] using hp x) hb (by nlinarith [le_max_right yt.length yf.length])
    · have hb : (evalTrans (if true then .constT yt else .constT yf) x (yt.length + 1)).1 = some yt := by
        rw [evalTrans_eq]; simp [evalTransStep]
      simpa [hAx] using evalTrans_iteT (by simpa [hAx] using hp x) hb (by nlinarith [le_max_left yt.length yf.length])
  · cases hAx : A x <;> simp [hAx, hyt, hyf]

/-- `InP` is downward closed under `≤_m^p`. -/
theorem inP_of_polyManyOneRed {A B : Lang} (hred : PolyManyOneRed A B) (hB : InP B) : InP A := by
  obtain ⟨f, g, ⟨cf, kf, _, hpf⟩, hAB⟩ := hred; obtain ⟨pB, cB, kB, _, hpB⟩ := hB
  refine ⟨.precompTrans f pB, cf + cB * (cf + 2) ^ kB + 2, max kf 1 * max kB 1, by omega, fun x => ?_⟩
  obtain ⟨_, hcf', _, h1, hBg⟩ := polyTrans_bound_compose (cB := cB) (kB := kB) hpf x
  rw [hAB x]; exact evalWP_precompTrans (hpf x) (hpB (g x)) (by nlinarith)

/-- `InNP` is downward closed under `≤_m^p`. -/
theorem inNP_of_polyManyOneRed {A B : Lang} (hred : PolyManyOneRed A B) (hB : InNP B) : InNP A := by
  obtain ⟨f, g, ⟨cf, kf, _, hpf⟩, hAB⟩ := hred; obtain ⟨vB, cB, kB, _, hvB⟩ := hB
  let K' := max kf 1 * max kB 1; let C := 6 * (cf + cB * (cf + 2) ^ kB + 12)
  let vA := WordProg.precompTrans (.mapLeftT f) (.boundSnd cB kB vB)
  refine ⟨vA, C, K', by dsimp only [C]; omega, fun x => ?_⟩
  obtain ⟨hlen, hcf', hm1, h1big, hBg⟩ := polyTrans_bound_compose (cB := cB) (kB := kB) hpf x
  have hdet : ∀ (w : Word) (F : ℕ),
      (pairWord x w).length + 3 + 2 * (cf * (x.length + 1) ^ kf) + 2 +
        (cB * ((g x).length + 1) ^ kB + (pairWord (g x) w).length + 2) + 1 ≤ F →
      (evalWP vA (pairWord x w) F).1 =
        some (if w.length ≤ cB * ((g x).length + 1) ^ kB then
          (evalWP vB (pairWord (g x) w) (cB * ((g x).length + 1) ^ kB)).1 == some true else false) := by
    intro w F hF
    exact evalWP_precompTrans (evalTrans_mapLeftT (w := w) (hpf x) (le_refl _))
      (evalWP_boundSnd (c := cB) (k := kB) (p := vB) (u := g x) (w := w) (le_refl _)) hF
  rw [hAB x, hvB (g x)]
  constructor
  · rintro ⟨w, hw, hvw⟩
    refine ⟨w, by dsimp only [C]; nlinarith, ?_⟩
    have hev := hdet w (C * (x.length + 1) ^ K') (by
      simp only [pairWord_length]; dsimp only [C]; nlinarith)
    rw [hev]; simp [hw, hvw]
  · rintro ⟨w, _, hvw⟩
    have htrue := evalWP_det hvw (hdet w _ (le_refl _))
    by_cases hwl : w.length ≤ cB * ((g x).length + 1) ^ kB
    · simp only [hwl, ↓reduceIte] at htrue
      exact ⟨w, hwl, by simpa [beq_iff_eq] using htrue.symm⟩
    · simp [hwl] at htrue

/-- `InCoNP` is downward closed under `≤_m^p`. -/
theorem inCoNP_of_polyManyOneRed {A B : Lang} (hred : PolyManyOneRed A B) (hB : InCoNP B) : InCoNP A := by
  obtain ⟨f, g, hpf, hAB⟩ := hred
  exact inNP_of_polyManyOneRed ⟨f, g, hpf, fun x => congrArg (!·) (hAB x)⟩ hB

/-- `InEXP` is downward closed under `≤_m^p`. -/
theorem inEXP_of_polyManyOneRed {A B : Lang} (hred : PolyManyOneRed A B) (hB : InEXP B) : InEXP A := by
  obtain ⟨f, g, ⟨cf, kf, _, hpf⟩, hAB⟩ := hred; obtain ⟨pB, cB, kB, _, hpB⟩ := hB
  let K' := max kf 1 * max kB 1; let C := cf + cB * (cf + 2) ^ kB + 4
  refine ⟨.precompTrans f pB, C, K', by dsimp only [C]; omega, fun x => ?_⟩
  obtain ⟨_, hcf', _, h1big, hBg⟩ := polyTrans_bound_compose (cB := cB) (kB := kB) hpf x
  have hE1 : cf * (x.length + 1) ^ kf + 1 ≤ 2 ^ (cf * (x.length + 1) ^ kf + 1) := nat_le_two_pow _
  have hnonneg : 0 ≤ cB * (cf + 2) ^ kB * (x.length + 1) ^ K' := Nat.zero_le _
  have hsum := two_pow_add_le (a := cf * (x.length + 1) ^ kf + 1) (b := cB * ((g x).length + 1) ^ kB)
    (E := C * (x.length + 1) ^ K')
    (by
      change cf * (x.length + 1) ^ kf + 1 + 1 ≤ (cf + cB * (cf + 2) ^ kB + 4) * (x.length + 1) ^ K'
      have h1' : 1 ≤ (x.length + 1) ^ K' := h1big
      have hcf'' : cf * (x.length + 1) ^ kf ≤ cf * (x.length + 1) ^ K' := hcf'
      nlinarith)
    (by
      change cB * ((g x).length + 1) ^ kB + 1 ≤ (cf + cB * (cf + 2) ^ kB + 4) * (x.length + 1) ^ K'
      have h1' : 1 ≤ (x.length + 1) ^ K' := h1big
      have hBg' : cB * ((g x).length + 1) ^ kB ≤ cB * (cf + 2) ^ kB * (x.length + 1) ^ K' := hBg
      nlinarith)
  rw [hAB x]
  exact evalWP_precompTrans (hpf x) (hpB (g x)) (by omega)

/-- Every language `(A₁ ∩ G) ∪ (A₂ \ G)` reduces via `≤_m^p` to `A₁ ⊕ A₂` whenever `G ∈ InP`. -/
theorem ite_red_disjointUnion {G : Lang} (hG : InP G) (A₁ A₂ : Lang) :
    PolyManyOneRed (fun x => if G x then A₁ x else A₂ x) (disjointUnion A₁ A₂) := by
  obtain ⟨pG, cG, kG, _, hpG⟩ := hG
  refine ⟨.iteT pG (.prependBitT false) (.prependBitT true),
    fun x => if G x then false :: x else true :: x,
    ⟨cG + 2, kG, by omega, fun x => ?_⟩, fun x => by cases hgx : G x <;> simp [hgx, disjointUnion]⟩
  have h1 : 1 ≤ (x.length + 1) ^ kG := Nat.one_le_pow _ _ (Nat.succ_pos _)
  cases hgx : G x
  · have hb : (evalTrans (if false then .prependBitT false else .prependBitT true) x 1).1 = some (true :: x) := by
      rw [evalTrans_eq]; simp [evalTransStep]
    simpa [hgx] using evalTrans_iteT (by simpa [hgx] using hpG x) hb (by nlinarith)
  · have hb : (evalTrans (if true then .prependBitT false else .prependBitT true) x 1).1 = some (false :: x) := by
      rw [evalTrans_eq]; simp [evalTransStep]
    simpa [hgx] using evalTrans_iteT (by simpa [hgx] using hpG x) hb (by nlinarith)

/-- Left injection `A₁ ≤_m^p A₁ ⊕ A₂`. -/
theorem disjointUnion_red_left (A₁ A₂ : Lang) : PolyManyOneRed A₁ (disjointUnion A₁ A₂) :=
  ⟨.prependBitT false, (false :: ·), ⟨1, 0, le_refl 1, fun x => by rw [evalTrans_eq]; simp [evalTransStep]⟩,
    fun _ => rfl⟩

/-- Right injection `A₂ ≤_m^p A₁ ⊕ A₂`. -/
theorem disjointUnion_red_right (A₁ A₂ : Lang) : PolyManyOneRed A₂ (disjointUnion A₁ A₂) :=
  ⟨.prependBitT true, (true :: ·), ⟨1, 0, le_refl 1, fun x => by rw [evalTrans_eq]; simp [evalTransStep]⟩,
    fun _ => rfl⟩

/-- Intersection with an `InP` set reduces to `A₁` whenever `A₁` has a rejecting string (`A₁ y_f = false`). -/
theorem and_gap_red_left {G A₁ : Lang} (hG : InP G) {yf : Word} (hyf : A₁ yf = false) :
    PolyManyOneRed (fun x => if G x then A₁ x else false) A₁ := by
  obtain ⟨pG, cG, kG, _, hpG⟩ := hG
  refine ⟨.iteT pG .idT (.constT yf), fun x => if G x then x else yf,
    ⟨cG + yf.length + 2, kG, by omega, fun x => ?_⟩, fun x => by cases hgx : G x <;> simp [hgx, hyf]⟩
  have h1 : 1 ≤ (x.length + 1) ^ kG := Nat.one_le_pow _ _ (Nat.succ_pos _)
  cases hgx : G x
  · have hb : (evalTrans (if false then .idT else .constT yf) x (yf.length + 1)).1 = some yf := by
      rw [evalTrans_eq]; simp [evalTransStep]
    simpa [hgx] using evalTrans_iteT (by simpa [hgx] using hpG x) hb (by nlinarith)
  · have hb : (evalTrans (if true then .idT else .constT yf) x 1).1 = some x := by
      rw [evalTrans_eq]; simp [evalTransStep]
    simpa [hgx] using evalTrans_iteT (by simpa [hgx] using hpG x) hb (by nlinarith)

/-- Every finite or co-finite language lies in `InP`, so any `L ∉ InP` is infinite and co-infinite. -/
theorem not_inP_implies_infAndCoInf {L : Lang} (hL : ¬ InP L) : InfAndCoInf L := by
  intro N
  constructor
  · by_contra hno
    have hno' : ∀ x : Word, N < x.length → L x ≠ true := fun x hx h => hno ⟨x, hx, h⟩
    have hP : InP L := by
      refine ⟨.patchFinite (N + 1) (buildBoolTable L (N + 1)) (.constB false),
        (buildBoolTable L (N + 1)).length + 3, 1, by omega, fun x => ?_⟩
      have hev := evalWP_patchFinite (co := N + 1) (tbl := buildBoolTable L (N + 1)) (base := .constB false)
        (x := x) (fb := 1) (b := false)
        (fuel := ((buildBoolTable L (N + 1)).length + 3) * (x.length + 1) ^ 1)
        (by simp; nlinarith) (fun _ => by rw [evalWP_eq]; simp [evalWPStep])
      rw [hev]; congr 1
      by_cases hlt : x.length < N + 1
      · simp [hlt, lookupBoolTable_buildBoolTable L (N + 1) hlt]
      · simp only [hlt, ↓reduceIte]
        cases hLx : L x with
        | false => rfl
        | true => exact absurd hLx (hno' x (by omega))
    exact hL hP
  · by_contra hno
    have hno' : ∀ x : Word, N < x.length → L x ≠ false := fun x hx h => hno ⟨x, hx, h⟩
    have hP : InP L := by
      refine ⟨.patchFinite (N + 1) (buildBoolTable L (N + 1)) (.constB true),
        (buildBoolTable L (N + 1)).length + 3, 1, by omega, fun x => ?_⟩
      have hev := evalWP_patchFinite (co := N + 1) (tbl := buildBoolTable L (N + 1)) (base := .constB true)
        (x := x) (fb := 1) (b := true)
        (fuel := ((buildBoolTable L (N + 1)).length + 3) * (x.length + 1) ^ 1)
        (by simp; nlinarith) (fun _ => by rw [evalWP_eq]; simp [evalWPStep])
      rw [hev]; congr 1
      by_cases hlt : x.length < N + 1
      · simp [hlt, lookupBoolTable_buildBoolTable L (N + 1) hlt]
      · simp only [hlt, ↓reduceIte]
        cases hLx : L x with
        | true => rfl
        | false => exact absurd hLx (hno' x (by omega))
    exact hL hP

/-- Concrete executable 3-CNF satisfiability `cnfSatLang` belongs to `InNP`. -/
theorem cnfSatLang_inNP : InNP cnfSatLang := by
  refine ⟨.cnfSatCheck, 4, 1, by omega, fun x => ?_⟩
  unfold cnfSatLang
  simp only [List.any_eq_true, mem_wordsUpTo_iff]
  constructor
  · rintro ⟨w, hw, hev⟩
    refine ⟨w, by simp; omega, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep]
    have hnot : ¬ 4 * (x.length + 1) ^ 1 < (pairWord x w).length + 2 := by
      simp only [pairWord_length, pow_one]; omega
    simp only [hnot, ↓reduceIte, unpairWord_pairWord, hw, decide_true, Bool.true_and, hev]
  · rintro ⟨w, _, hvw⟩
    have hbig : (evalWP .cnfSatCheck (pairWord x w) ((pairWord x w).length + 2)).1 =
        some (decide (w.length ≤ x.length) && evalCNF3 w (decodeCNF3Nat (rankWord (unpairWord x).2))) := by
      rw [evalWP_eq]; simp [evalWPStep, unpairWord_pairWord]
    have heq := (evalWP_det hvw hbig).symm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at heq
    exact ⟨w, heq.1, heq.2⟩

/-! ## Section 5: Schöning's Axioms — `RecPresentable` & `ClosedUnderFiniteVar` -/

/-- A class `𝒞` is **recursively presentable** (Schöning 1982, Definition p. 96) if there is a
total executable universal decider `u : WordProg` and an enumeration `enum : ℕ → Lang` such that
`u(1^i, x) = enum i x` for every index `i` and word `x`, and `𝒞 = {enum i | i ∈ ℕ}`. -/
def RecPresentable (𝒞 : LangClass) : Prop :=
  ∃ (u : WordProg) (enum : ℕ → Lang),
    (∀ (i : ℕ) (x : Word), ∃ fuel : ℕ, (evalWP u (pairWord (unary i) x) fuel).1 = some (enum i x)) ∧
    (∀ i : ℕ, 𝒞 (enum i)) ∧
    (∀ L : Lang, 𝒞 L → ∃ i : ℕ, ∀ x : Word, enum i x = L x)

/-- A class `𝒞` is **closed under finite variations** (Schöning 1982, Definition p. 96) if
modifying finitely many strings preserves membership in `𝒞`. -/
def ClosedUnderFiniteVar (𝒞 : LangClass) : Prop :=
  ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → (𝒞 L₁ ↔ 𝒞 L₂)

/-- The lower `≤_m^p`-cone `{L | L ≤_m^p B}` of languages polynomial-time many-one reducible to `B`. -/
def PReducibleTo (B : Lang) : LangClass := fun L => PolyManyOneRed L B

/-- Binary union of two complexity classes `𝒞₁ ∪ 𝒞₂`. -/
def ClassUnion (𝒞₁ 𝒞₂ : LangClass) : LangClass := fun L => 𝒞₁ L ∨ 𝒞₂ L

/-- Countable union `⋃_k 𝒞_k` of a family of complexity classes. -/
def CountableUnion (F : ℕ → LangClass) : LangClass := fun L => ∃ k : ℕ, F k L

/-- An effective sequence of recursively presentable classes witnessed by a single total 3-argument
decider `u(1^k, (1^i, x)) = enumSeq k i x`. -/
def EffectiveRecPresentableSeq (F : ℕ → LangClass) : Prop :=
  ∃ (u : WordProg) (enumSeq : ℕ → ℕ → Lang),
    (∀ (k i : ℕ) (x : Word), ∃ fuel : ℕ,
      (evalWP u (pairWord (unary k) (pairWord (unary i) x)) fuel).1 = some (enumSeq k i x)) ∧
    (∀ k i : ℕ, F k (enumSeq k i)) ∧
    (∀ (k : ℕ) (L : Lang), F k L → ∃ i : ℕ, ∀ x : Word, enumSeq k i x = L x)

/-- `InL` is recursively presentable via `WordProg.logSpaceEnumProg`. -/
theorem inL_recPresentable : RecPresentable InL := by
  refine ⟨.logSpaceEnumProg, fun m x => runLogSpace (decodeLogSpace m) x,
    fun m x => ⟨(decodeLogSpace m).stepBound x.length + (pairWord (unary m) x).length + 2, ?_⟩,
    fun m => ⟨decodeLogSpace m, fun _ => rfl⟩,
    fun L ⟨M, hM⟩ => ⟨encodeLogSpace M, fun x => by simp [hM x]⟩⟩
  rw [evalWP_eq]; simp [evalWPStep, unpairWord_pairWord, unary_length]

/-- `InL` is closed under finite variations via `LogSpaceMachine.prefixTable`. -/
theorem inL_closedUnderFiniteVar : ClosedUnderFiniteVar InL := by
  have hloop : ∀ (M : LogSpaceMachine) (cut : ℕ) (tbl : List (Word × Bool))
      (x : Word) (steps st : ℕ) (hs : List ℕ),
      runLogSpaceLoop { M with prefixCutoff := cut, prefixTable := tbl } x steps st hs =
        runLogSpaceLoop M x steps st hs := by
    intro M cut tbl x steps
    induction steps with
    | zero => intro _ _; rfl
    | succ k ih =>
      intro st hs; unfold runLogSpaceLoop; dsimp only
      split_ifs
      · rfl
      · rfl
      · exact ih _ _
  have hone : ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → InL L₁ → InL L₂ := by
    rintro L₁ L₂ ⟨N, hN⟩ ⟨M, hM⟩
    let cut := max (N + 1) M.prefixCutoff
    refine ⟨{ M with prefixCutoff := cut, prefixTable := buildBoolTable L₂ cut }, fun x => ?_⟩
    unfold runLogSpace; dsimp only
    by_cases hlt : x.length < cut
    · simp only [hlt, ↓reduceIte]; exact lookupBoolTable_buildBoolTable L₂ cut hlt
    · simp only [hlt, ↓reduceIte]
      have hgtN : N < x.length := by omega
      have hgeM : ¬ x.length < M.prefixCutoff := by omega
      have h1 := hM x; unfold runLogSpace at h1; simp only [hgeM, ↓reduceIte] at h1
      rw [hloop, h1, hN x hgtN]
  exact fun L₁ L₂ h => ⟨hone L₁ L₂ h, hone L₂ L₁ (finiteSymmDiff_symm h)⟩

/-- `InP` is recursively presentable via `WordProg.polyEnumProg`. -/
theorem inP_recPresentable : RecPresentable InP := by
  let enum : ℕ → Lang := fun m x =>
    let (e, c, k) := unpairTriple m
    (evalWP (decodeProg e) x ((c + 1) * (x.length + 1) ^ k)).1.getD false
  refine ⟨.polyEnumProg, enum, fun m x => ?_, fun m => ?_, fun L ⟨p, c, k, hc, hp⟩ => ?_⟩
  · let t := unpairTriple m
    refine ⟨(t.2.1 + 1) * (x.length + 1) ^ t.2.2 + (pairWord (unary m) x).length + 2, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, t]
    simp only [unpairWord_pairWord, unary_length, Nat.lt_irrefl, ↓reduceDIte]
  · let t := unpairTriple m
    refine ⟨.precompTrans (.pairLeftConstT (unary m)) .polyEnumProg,
      t.2.1 + 4 * m + 12, max t.2.2 1, by omega, fun x => ?_⟩
    have hpair : (evalTrans (.pairLeftConstT (unary m)) x (2 * m + 3)).1 = some (pairWord (unary m) x) := by
      rw [evalTrans_eq]; simp [evalTransStep, unary_length]
    have hpoly : (evalWP .polyEnumProg (pairWord (unary m) x)
        ((t.2.1 + 1) * (x.length + 1) ^ t.2.2 + (pairWord (unary m) x).length + 2)).1 = some (enum m x) := by
      rw [evalWP_eq]; dsimp only [evalWPStep, enum, t]
      simp only [unpairWord_pairWord, unary_length, Nat.lt_irrefl, ↓reduceDIte]
    have hm : (x.length + 1) ^ t.2.2 ≤ (x.length + 1) ^ max t.2.2 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max t.2.2 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right t.2.2 1)
    have h1 : 1 ≤ (x.length + 1) ^ max t.2.2 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    exact evalWP_precompTrans hpair hpoly (by simp only [pairWord_length, unary_length]; nlinarith)
  · refine ⟨pairTriple (encodeProg p) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    simp only [enum, unpairTriple_pairTriple, hcm, decodeProg_encodeProg, hp x, Option.getD_some]

/-- `InP` is closed under finite variations via `WordProg.patchFinite`. -/
theorem inP_closedUnderFiniteVar : ClosedUnderFiniteVar InP := by
  have hpow : ∀ (n p q : ℕ), p ≤ q → (n + 1) ^ p ≤ (n + 1) ^ q := fun n _ _ h =>
    Nat.pow_le_pow_right (Nat.succ_pos n) h
  have hone : ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → InP L₁ → InP L₂ := by
    rintro L₁ L₂ ⟨N, hN⟩ ⟨p, c, k, hc, hp⟩
    let tbl := buildBoolTable L₂ (N + 1)
    refine ⟨.patchFinite (N + 1) tbl p, c + tbl.length + 4, max k 1, by omega, fun x => ?_⟩
    have hmk := hpow x.length k (max k 1) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa only [pow_one] using hpow x.length 1 (max k 1) (le_max_right _ _)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hev := evalWP_patchFinite (co := N + 1) (tbl := tbl) (base := p) (x := x)
      (fb := c * (x.length + 1) ^ k) (b := L₁ x)
      (fuel := (c + tbl.length + 4) * (x.length + 1) ^ max k 1) (by nlinarith) (fun _ => hp x)
    rw [hev]; congr 1
    by_cases hlt : x.length < N + 1
    · simp only [hlt, ↓reduceIte]; exact lookupBoolTable_buildBoolTable L₂ (N + 1) hlt
    · simp only [hlt, ↓reduceIte]; exact hN x (by omega)
  exact fun L₁ L₂ h => ⟨hone L₁ L₂ h, hone L₂ L₁ (finiteSymmDiff_symm h)⟩

/-- `InNP` is recursively presentable via `WordProg.npEnumProg`. -/
theorem inNP_recPresentable : RecPresentable InNP := by
  let enum : ℕ → Lang := fun m x =>
    let (e, c, k) := unpairTriple m
    let B := (c + 1) * (x.length + 1) ^ k
    (wordsUpTo B).any (fun w => (evalWP (decodeProg e) (pairWord x w) B).1 == some true)
  refine ⟨.npEnumProg, enum, fun m x => ?_, fun m => ?_, fun L ⟨v, c, k, hc, hv⟩ => ?_⟩
  · let t := unpairTriple m; let B := (t.2.1 + 1) * (x.length + 1) ^ t.2.2
    refine ⟨(wordsUpTo B).length * (B + 2) + (pairWord (unary m) x).length + 2, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, B, t]
    simp only [unpairWord_pairWord, unary_length, Nat.lt_irrefl, ↓reduceDIte]
  · let t := unpairTriple m
    refine ⟨decodeProg t.1, t.2.1 + 1, t.2.2, by omega, fun x => ?_⟩
    simp only [enum, t, List.any_eq_true, beq_iff_eq, mem_wordsUpTo_iff]
  · refine ⟨pairTriple (encodeProg v) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    apply Bool.eq_iff_iff.mpr
    simp only [enum, unpairTriple_pairTriple, hcm, decodeProg_encodeProg, List.any_eq_true,
      beq_iff_eq, mem_wordsUpTo_iff]
    exact (hv x).symm

/-- `InNP` is closed under finite variations. -/
theorem inNP_closedUnderFiniteVar : ClosedUnderFiniteVar InNP := by
  have hone : ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → InNP L₁ → InNP L₂ := by
    rintro L₁ L₂ ⟨N, hN⟩ h₁
    let G : Lang := fun x => decide (x.length < N + 1)
    have hG : InP G := by
      refine ⟨.patchFinite (N + 1) (buildBoolTable G (N + 1)) (.constB false),
        (buildBoolTable G (N + 1)).length + 3, 1, by omega, fun x => ?_⟩
      have hev := evalWP_patchFinite (co := N + 1) (tbl := buildBoolTable G (N + 1))
        (base := .constB false) (x := x) (fb := 1) (b := false)
        (fuel := ((buildBoolTable G (N + 1)).length + 3) * (x.length + 1) ^ 1)
        (by simp; nlinarith) (fun _ => by rw [evalWP_eq]; simp [evalWPStep])
      rw [hev]; congr 1
      by_cases hlt : x.length < N + 1
      · simp [hlt, lookupBoolTable_buildBoolTable G (N + 1) hlt]
      · simp [G, hlt]
    have hfinP : InP (fun x => if G x then L₂ x else false) := by
      refine (inP_closedUnderFiniteVar emptyLang _ ⟨N, fun x hx => ?_⟩).mp emptyLang_inP
      have hgf : G x = false := by simp [G]; omega
      simp [hgf, emptyLang]
    have hite := inNP_ite hG (inP_subset_inNP hfinP) h₁
    have heq : (fun x => if G x then (if G x then L₂ x else false) else L₁ x) = L₂ := by
      funext x; by_cases hlt : x.length < N + 1
      · simp [G, hlt]
      · simp [G, hlt, hN x (by omega)]
    rwa [heq] at hite
  exact fun L₁ L₂ h => ⟨hone L₁ L₂ h, hone L₂ L₁ (finiteSymmDiff_symm h)⟩

/-- `InCoNP` is recursively presentable via `notP .npEnumProg`. -/
theorem inCoNP_recPresentable : RecPresentable InCoNP := by
  obtain ⟨u, enum, htot, hmem, hsurj⟩ := inNP_recPresentable
  refine ⟨notP u, fun i x => !(enum i x), fun i x => ?_, fun i => ?_, fun L hL => ?_⟩
  · obtain ⟨f, hf⟩ := htot i x; exact ⟨f + 2, evalWP_notP hf (le_refl _)⟩
  · show InNP (fun x => !(!(enum i x))); simpa using hmem i
  · obtain ⟨i, hi⟩ := hsurj (fun x => !L x) hL
    exact ⟨i, fun x => by dsimp only; rw [hi x]; simp⟩

/-- `InCoNP` is closed under finite variations. -/
theorem inCoNP_closedUnderFiniteVar : ClosedUnderFiniteVar InCoNP := fun L₁ L₂ ⟨N, hN⟩ =>
  inNP_closedUnderFiniteVar (fun x => !L₁ x) (fun x => !L₂ x) ⟨N, fun x hx => congrArg (!·) (hN x hx)⟩

/-- `InEXP` is recursively presentable via `WordProg.expEnumProg`. -/
theorem inEXP_recPresentable : RecPresentable InEXP := by
  let enum : ℕ → Lang := fun m x =>
    let (e, c, k) := unpairTriple m
    (evalWP (decodeProg e) x (2 ^ ((c + 1) * (x.length + 1) ^ k))).1.getD false
  refine ⟨.expEnumProg, enum, fun m x => ?_, fun m => ?_, fun L ⟨p, c, k, hc, hp⟩ => ?_⟩
  · let t := unpairTriple m
    refine ⟨2 ^ ((t.2.1 + 1) * (x.length + 1) ^ t.2.2) + (pairWord (unary m) x).length + 2, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, t]
    simp only [unpairWord_pairWord, unary_length, Nat.lt_irrefl, ↓reduceDIte]
  · let t := unpairTriple m
    refine ⟨.precompTrans (.pairLeftConstT (unary m)) .expEnumProg,
      t.2.1 + 4 * m + 16, max t.2.2 1, by omega, fun x => ?_⟩
    have hpair : (evalTrans (.pairLeftConstT (unary m)) x (2 * m + 3)).1 = some (pairWord (unary m) x) := by
      rw [evalTrans_eq]; simp [evalTransStep, unary_length]
    have hexp : (evalWP .expEnumProg (pairWord (unary m) x)
        (2 ^ ((t.2.1 + 1) * (x.length + 1) ^ t.2.2) + (pairWord (unary m) x).length + 2)).1 =
        some (enum m x) := by
      rw [evalWP_eq]; dsimp only [evalWPStep, enum, t]
      simp only [unpairWord_pairWord, unary_length, Nat.lt_irrefl, ↓reduceDIte]
    have hm : (x.length + 1) ^ t.2.2 ≤ (x.length + 1) ^ max t.2.2 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max t.2.2 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right t.2.2 1)
    have h1 : 1 ≤ (x.length + 1) ^ max t.2.2 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hrest : 2 * m + 3 + (pairWord (unary m) x).length + 2 + 1 ≤ 2 ^ (4 * m + x.length + 8) := by
      have hlen : 2 * m + 3 + (pairWord (unary m) x).length + 2 + 1 = 4 * m + x.length + 8 := by
        simp only [pairWord_length, unary_length]; omega
      rw [hlen]; exact nat_le_two_pow _
    have hsum := two_pow_add_le (a := (t.2.1 + 1) * (x.length + 1) ^ t.2.2)
      (b := 4 * m + x.length + 8)
      (E := (t.2.1 + 4 * m + 16) * (x.length + 1) ^ max t.2.2 1) (by nlinarith) (by nlinarith)
    exact evalWP_precompTrans hpair hexp (by omega)
  · refine ⟨pairTriple (encodeProg p) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    simp only [enum, unpairTriple_pairTriple, hcm, decodeProg_encodeProg, hp x, Option.getD_some]

/-- `InEXP` is closed under finite variations via `WordProg.patchFinite`. -/
theorem inEXP_closedUnderFiniteVar : ClosedUnderFiniteVar InEXP := by
  have hone : ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → InEXP L₁ → InEXP L₂ := by
    rintro L₁ L₂ ⟨N, hN⟩ ⟨p, c, k, hc, hp⟩
    let tbl := buildBoolTable L₂ (N + 1)
    refine ⟨.patchFinite (N + 1) tbl p, c + tbl.length + 6, max k 1, by omega, fun x => ?_⟩
    have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
    have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
      simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
    have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hoh : x.length + tbl.length + 1 ≤ 2 ^ (x.length + tbl.length + 1) := nat_le_two_pow _
    have hsum := two_pow_add_le (a := x.length + tbl.length + 1) (b := c * (x.length + 1) ^ k)
      (E := (c + tbl.length + 6) * (x.length + 1) ^ max k 1) (by nlinarith) (by nlinarith)
    have hev := evalWP_patchFinite (co := N + 1) (tbl := tbl) (base := p) (x := x)
      (fb := 2 ^ (c * (x.length + 1) ^ k)) (b := L₁ x)
      (fuel := 2 ^ ((c + tbl.length + 6) * (x.length + 1) ^ max k 1)) (by omega) (fun _ => hp x)
    rw [hev]; congr 1
    by_cases hlt : x.length < N + 1
    · simp only [hlt, ↓reduceIte]; exact lookupBoolTable_buildBoolTable L₂ (N + 1) hlt
    · simp only [hlt, ↓reduceIte]; exact hN x (by omega)
  exact fun L₁ L₂ h => ⟨hone L₁ L₂ h, hone L₂ L₁ (finiteSymmDiff_symm h)⟩

/-- For any decidable language `B`, the lower cone `PReducibleTo B = {L | L ≤_m^p B}` is
recursively presentable via `WordProg.pRedEnumProg`. -/
theorem pReducibleTo_recPresentable {B : Lang} (hB : DecidableLang B) :
    RecPresentable (PReducibleTo B) := by
  obtain ⟨pB, hpB⟩ := hB
  let enum : ℕ → Lang := fun m x =>
    let (j, c, k) := unpairTriple m
    B ((evalTrans (decodeTrans j) x ((c + 1) * (x.length + 1) ^ k)).1.getD [])
  refine ⟨.pRedEnumProg pB, enum, fun m x => ?_, fun m => ?_, fun L ⟨f, g, ⟨c, k, hc, hf⟩, hLB⟩ => ?_⟩
  · let t := unpairTriple m; let Bst := (t.2.1 + 1) * (x.length + 1) ^ t.2.2
    let y := (evalTrans (decodeTrans t.1) x Bst).1.getD []
    obtain ⟨fy, hfy⟩ := hpB y
    refine ⟨Bst + 2 + fy, ?_⟩
    rw [evalWP_eq]; dsimp only [evalWPStep, enum, Bst, y, t]
    simp only [unpairWord_pairWord, unary_length]
    have hnot : ¬ ((unpairTriple m).2.1 + 1) * (x.length + 1) ^ (unpairTriple m).2.2 + 2 + fy <
        ((unpairTriple m).2.1 + 1) * (x.length + 1) ^ (unpairTriple m).2.2 + 2 := by omega
    simp only [hnot, ↓reduceDIte]
    have hsub : ((unpairTriple m).2.1 + 1) * (x.length + 1) ^ (unpairTriple m).2.2 + 2 + fy -
        (((unpairTriple m).2.1 + 1) * (x.length + 1) ^ (unpairTriple m).2.2 + 2) = fy := by omega
    rw [hsub]; cases hrb : evalWP pB _ fy with
    | mk rb stb => rw [hrb] at hfy; dsimp only at hfy; subst hfy; rfl
  · let t := unpairTriple m
    refine ⟨.clockedTrans t.1 (t.2.1 + 1) t.2.2,
      fun x => (evalTrans (decodeTrans t.1) x ((t.2.1 + 1) * (x.length + 1) ^ t.2.2)).1.getD [],
      ⟨t.2.1 + 3, t.2.2, by omega, fun x => ?_⟩, fun _ => rfl⟩
    rw [evalTrans_eq]; dsimp only [evalTransStep]
    have h1 : 1 ≤ (x.length + 1) ^ t.2.2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hnot : ¬ (t.2.1 + 3) * (x.length + 1) ^ t.2.2 < (t.2.1 + 1) * (x.length + 1) ^ t.2.2 + 2 := by
      nlinarith
    simp only [hnot, ↓reduceDIte]
  · refine ⟨pairTriple (encodeTrans f) (c - 1) k, fun x => ?_⟩
    have hcm : (c - 1) + 1 = c := by omega
    simp only [enum, unpairTriple_pairTriple, hcm, decodeTrans_encodeTrans, hf x, Option.getD_some, hLB x]

/-- For any nontrivial language `B`, the lower cone `PReducibleTo B` is closed under finite variations. -/
theorem pReducibleTo_closedUnderFiniteVar {B : Lang} (hB : Nontrivial B) :
    ClosedUnderFiniteVar (PReducibleTo B) := by
  obtain ⟨⟨yt, hyt⟩, ⟨yf, hyf⟩⟩ := hB
  have hone : ∀ L₁ L₂ : Lang, FiniteSymmDiff L₁ L₂ → PolyManyOneRed L₁ B → PolyManyOneRed L₂ B := by
    rintro L₁ L₂ ⟨N, hN⟩ ⟨f, g, ⟨c, k, hc, hpf⟩, hLB⟩
    let tbl := buildWordTable (fun x => if L₂ x then yt else yf) (N + 1)
    refine ⟨.patchFiniteT (N + 1) tbl f,
      fun x => if x.length < N + 1 then (if L₂ x then yt else yf) else g x,
      ⟨c + maxWordTableValLen tbl + 4, max k 1, by omega, fun x => ?_⟩, fun x => ?_⟩
    · have hmk : (x.length + 1) ^ k ≤ (x.length + 1) ^ max k 1 :=
        Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _)
      have hm1 : x.length + 1 ≤ (x.length + 1) ^ max k 1 := by
        simpa only [pow_one] using Nat.pow_le_pow_right (Nat.succ_pos x.length) (le_max_right k 1)
      have h1 : 1 ≤ (x.length + 1) ^ max k 1 := Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hev := evalTrans_patchFiniteT (co := N + 1) (tbl := tbl) (base := f) (x := x)
        (y := g x) (fb := c * (x.length + 1) ^ k)
        (fuel := (c + maxWordTableValLen tbl + 4) * (x.length + 1) ^ max k 1)
        (by nlinarith) (fun _ => hpf x)
      rw [hev]; congr 1
      by_cases hlt : x.length < N + 1
      · simp only [hlt, ↓reduceIte]; exact lookupWordTable_buildWordTable _ (N + 1) hlt
      · simp only [hlt, ↓reduceIte]
    · by_cases hlt : x.length < N + 1
      · simp only [hlt, ↓reduceIte]; cases h2 : L₂ x <;> simp [hyt, hyf]
      · simp only [hlt, ↓reduceIte]; rw [← hN x (by omega), hLB x]
  exact fun L₁ L₂ h => ⟨hone L₁ L₂ h, hone L₂ L₁ (finiteSymmDiff_symm h)⟩

end PNP.Sch82
