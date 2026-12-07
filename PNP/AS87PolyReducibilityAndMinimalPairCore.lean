/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ambos-Spies (1987): Clocked Word & Oracle Machines, Polynomial Reducibilities, and Minimal Pairs

This module develops the concrete computational and lattice-theoretic foundation for
Klaus Ambos-Spies (1987), *"Minimal pairs for polynomial time reducibilities"*,
in *Computation Theory and Logic*, Lecture Notes in Computer Science **270**, pp. 1–13,
Springer, 1987 (`doi:10.1007/3-540-18170-9_149`).

## Contents

1. **Section 1 (Words, Codecs, `PolyBound`, and Tower-Gap Arithmetic):**
   - Binary words `Word := List Bool`, decision languages `Lang := Word → Bool`,
     self-delimiting linear-overhead pairing `pairWord`/`unpairWord`, LSB-first binary
     codec `natToWord`/`wordToNat`, fixed-width bit extraction `fixedBits`, bijective
     word enumeration `encodeWordNat`/`decodeWordNat`, monotone polynomial bounds
     `PolyBound`, and the super-polynomial tower-gap inequality
     `polyBound_lt_two_pow_sq`.
2. **Section 2 (Concrete Clocked Word Programs `WordProg` & Bijective Gödel Enumeration):**
   - Minimal general-purpose syntactic word-program AST `WordProg` with exact step-counted
     operational semantics `evalWordProg`, proved tight fuel monotonicity
     (`evalWordProg_of_steps_le`, `evalWordProg_mono`, `evalWordProg_tight`),
     output-length charge invariant (`evalWordProg_out_length_le`), bijective Gödel
     enumeration `encodeWordProg`/`decodeWordProg`, universal step-charged simulation
     (`WordProg.sim`), and reusable program combinators (`constWordProg`, `memListProg`,
     `polyEvalProg`).
3. **Section 3 (Clocked Adaptive Oracle Machines `OracleWordProg` & Complexity Classes):**
   - Concrete adaptive oracle machines `OracleWordProg` with bijective Gödel enumeration
     (`encodeOracleWordProg`/`decodeOracleWordProg`), exact fueled execution and query
     transcripts (`OracleWordProg.run`, `OracleWordProg.runTrace`), proved query-length
     bound (`oracleWordProg_query_length_le`), oracle agreement lemma
     (`oracleWordProg_runTrace_agree`), general oracle-to-program compilation
     (`compileOracleWithProg`, `compileOracleWithProg_polyBound`), complexity classes
     `InP`, `InNP`, `InE`, `InEXP`, polynomial many-one reducibility `PolyManyOneRed`
     (`≤_m^p`), polynomial Turing reducibility `PolyTuringRed` (`≤_T^p`), closure
     properties, and finite-difference invariance (`finiteDiff_preserves_inP`,
     `finiteDiff_preserves_polyTuringRed`).
4. **Section 4 (Minimal Pairs, Degree Lattice Foundations, & Look-Back Gap Interval Engine):**
   - Minimal pair predicates `IsMinimalPairM` and `IsMinimalPairT`, disjoint support
     `IsDisjointSupport`, tower-separated band predicate `PolyTimeGap`, lattice theorems
     (`isMinimalPairT_implies_isMinimalPairM`, `incomparable_of_minimalPairT`,
     `incomparable_of_minimalPairM`, `finiteDiff_preserves_minimalPairT`), the look-back
     gap exclusion engine (`polyTimeGap_at_most_one_side_active`), and the unified
     polynomial-time switcher theorem (`minimalPairT_of_gap_and_short_solvers`).
-/

set_option autoImplicit false

namespace PNP.AS87

/-! ## Section 1: Words, Codecs, `PolyBound`, and Tower-Gap Arithmetic -/

/-- Binary words over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language (or oracle) is a total Boolean predicate on binary words. -/
abbrev Lang := Word → Bool

/-- The constant-`false` empty language. -/
def emptyLang : Lang := fun _ => false

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !(L x)

/-- Double complement recovers the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x; simp [compLang]

/-- Self-delimiting linear-overhead pairing of two binary words: `1^{|x|} 0 x y`. -/
def pairWord (x y : Word) : Word :=
  List.replicate x.length true ++ (false :: (x ++ y))

/-- Counts the number of leading `true` bits in a word. -/
def countLeadingTrues : Word → Nat
  | [] => 0
  | true :: ws => countLeadingTrues ws + 1
  | false :: _ => 0

/-- Inverse of `pairWord`: recovers `(x, y)` from `1^{|x|} 0 x y`. -/
def unpairWord (w : Word) : Word × Word :=
  let k := countLeadingTrues w
  let rest := w.drop (k + 1)
  (rest.take k, rest.drop k)

/-- Exact length formula for `pairWord`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]; omega

/-- Leading `true` count of `List.replicate k true ++ (false :: rest)` is `k`. -/
theorem countLeadingTrues_replicate_false (k : Nat) (rest : Word) :
    countLeadingTrues (List.replicate k true ++ (false :: rest)) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [List.replicate_succ, List.cons_append, countLeadingTrues, ih]

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) : unpairWord (pairWord x y) = (x, y) := by
  have hcnt : countLeadingTrues (List.replicate x.length true ++ (false :: (x ++ y))) = x.length :=
    countLeadingTrues_replicate_false x.length (x ++ y)
  have hdrop : (List.replicate x.length true ++ (false :: (x ++ y))).drop (x.length + 1) = x ++ y := by
    have h2 : List.replicate x.length true ++ (false :: (x ++ y)) =
        (List.replicate x.length true ++ [false]) ++ (x ++ y) := by
      simp [List.append_assoc]
    rw [h2, List.drop_append]
    simp
  simp only [unpairWord, pairWord]
  rw [hcnt, hdrop]
  simp

/-- Both components of `unpairWord w` have lengths bounded by `w.length`. -/
theorem unpairWord_length_le (w : Word) :
    (unpairWord w).1.length ≤ w.length ∧ (unpairWord w).2.length ≤ w.length := by
  unfold unpairWord
  constructor <;> simp

/-- Sum of component lengths of `unpairWord w` is bounded by `w.length`. -/
theorem unpairWord_sum_length_le (w : Word) :
    (unpairWord w).1.length + (unpairWord w).2.length ≤ w.length := by
  unfold unpairWord
  simp only [List.length_take, List.length_drop]
  omega

/-- LSB-first canonical binary encoding of a natural number (no trailing `false`). -/
def natToWord (n : Nat) : Word :=
  if h : n = 0 then []
  else (n % 2 == 1) :: natToWord (n / 2)
termination_by n

/-- LSB-first binary decoding of a word to a natural number. -/
def wordToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * wordToNat bs

/-- `natToWord 0` is the empty word. -/
@[simp] theorem natToWord_zero : natToWord 0 = [] := by
  rw [natToWord]; simp

/-- Unfolding equation for `natToWord` on nonzero inputs. -/
theorem natToWord_pos {n : Nat} (hn : n ≠ 0) :
    natToWord n = (n % 2 == 1) :: natToWord (n / 2) := by
  rw [natToWord]; simp [hn]

/-- `natToWord 1` is `[true]`. -/
@[simp] theorem natToWord_one : natToWord 1 = [true] := by
  rw [natToWord_pos (by omega)]; simp

/-- `wordToNat` is a left inverse to `natToWord`. -/
@[simp] theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h : n = 0
      · subst h; simp [wordToNat]
      · rw [natToWord_pos h, wordToNat, ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h) (by omega))]
        cases hmod : n % 2 with
        | zero => simp; omega
        | succ r =>
            have hr : r = 0 := by omega
            subst hr; simp; omega

/-- Every word `w` decodes to a natural number strictly smaller than `2 ^ w.length`. -/
theorem wordToNat_lt_two_pow (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
      simp only [wordToNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Length of `natToWord n` is bounded by `k` whenever `n < 2 ^ k`. -/
theorem natToWord_length_le_of_lt_two_pow : ∀ (k n : Nat), n < 2 ^ k → (natToWord n).length ≤ k
  | 0, n, hn => by
      have : n = 0 := by simp at hn; omega
      subst this; simp
  | k + 1, n, hn => by
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [natToWord_pos h0, List.length_cons]
        have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
        have ih := natToWord_length_le_of_lt_two_pow k (n / 2) hdiv
        omega

/-- Every natural number `n` is strictly smaller than `2 ^ (Nat.log2 n + 1)`. -/
theorem lt_two_pow_log2_succ (n : Nat) : n < 2 ^ (Nat.log2 n + 1) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => exact Nat.zero_lt_succ 1
      | 1 => exact Nat.lt_succ_self 1
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega)
          omega

/-- Length of `natToWord n` is at most `Nat.log2 n + 1`. -/
theorem natToWord_length_le (n : Nat) : (natToWord n).length ≤ Nat.log2 n + 1 :=
  natToWord_length_le_of_lt_two_pow (Nat.log2 n + 1) n (lt_two_pow_log2_succ n)

/-- Length of `natToWord n` is at most `n`. -/
theorem natToWord_length_le_self (n : Nat) : (natToWord n).length ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; simp
      · rw [natToWord_pos h0, List.length_cons]
        have h1 := ih (n / 2) (Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega))
        omega

/-- Fixed-width `k`-bit LSB-first binary representation of `v`. -/
def fixedBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, v => (v % 2 == 1) :: fixedBits k (v / 2)

/-- `fixedBits k v` always has exact length `k`. -/
@[simp] theorem fixedBits_length (k v : Nat) : (fixedBits k v).length = k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih => simp [fixedBits, ih]

/-- `fixedBits w.length (wordToNat w)` recovers `w` identically. -/
theorem fixedBits_wordToNat (w : Word) : fixedBits w.length (wordToNat w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with
      | false =>
          have h1 : (2 * wordToNat bs) % 2 = 0 := by omega
          have h2 : (2 * wordToNat bs) / 2 = wordToNat bs := by omega
          simp [fixedBits, wordToNat, h1, h2, ih]
      | true =>
          have h1 : (1 + 2 * wordToNat bs) % 2 = 1 := by omega
          have h2 : (1 + 2 * wordToNat bs) / 2 = wordToNat bs := by omega
          simp [fixedBits, wordToNat, h1, h2, ih]

/-- Bijective encoding of binary words as natural numbers (`[] ↔ 0`, `false::w ↔ 2e+1`, `true::w ↔ 2e+2`). -/
def encodeWordNat : Word → Nat
  | [] => 0
  | b :: bs => 2 * encodeWordNat bs + (if b then 2 else 1)

/-- Bijective decoding of natural numbers back to binary words. -/
def decodeWordNat (n : Nat) : Word :=
  if h : n = 0 then []
  else (n % 2 == 0) :: decodeWordNat ((n - 1) / 2)
termination_by n

/-- `decodeWordNat` is a left inverse to `encodeWordNat`. -/
@[simp] theorem decodeWordNat_encodeWordNat (w : Word) : decodeWordNat (encodeWordNat w) = w := by
  induction w with
  | nil => rw [encodeWordNat, decodeWordNat]; simp
  | cons b bs ih =>
      cases b with
      | false =>
          rw [encodeWordNat, decodeWordNat]
          have hne : 2 * encodeWordNat bs + 1 ≠ 0 := by omega
          have hmod : (2 * encodeWordNat bs + 1) % 2 = 1 := by omega
          have hdiv : (2 * encodeWordNat bs + 1 - 1) / 2 = encodeWordNat bs := by omega
          simp only [hne, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hmod, hdiv, ih]
          rfl
      | true =>
          rw [encodeWordNat, decodeWordNat]
          have hne : 2 * encodeWordNat bs + 2 ≠ 0 := by omega
          have hmod : (2 * encodeWordNat bs + 2) % 2 = 0 := by omega
          have hdiv : (2 * encodeWordNat bs + 2 - 1) / 2 = encodeWordNat bs := by omega
          simp only [hne, ↓reduceDIte, ↓reduceIte, hmod, hdiv, ih]
          rfl

/-- `encodeWordNat` is a left inverse to `decodeWordNat`. -/
@[simp] theorem encodeWordNat_decodeWordNat (n : Nat) : encodeWordNat (decodeWordNat n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases h0 : n = 0
      · subst h0; rw [decodeWordNat]; simp [encodeWordNat]
      · rw [decodeWordNat]; simp only [h0, ↓reduceDIte, encodeWordNat]
        have hlt : (n - 1) / 2 < n := by omega
        rw [ih ((n - 1) / 2) hlt]
        cases hmod : n % 2 with
        | zero => simp; omega
        | succ r =>
            have hr : r = 0 := by omega
            subst hr; simp; omega

/-- Sharp upper bound `encodeWordNat w + 1 < 2 ^ (w.length + 1)`. -/
theorem encodeWordNat_succ_lt_two_pow (w : Word) : encodeWordNat w + 1 < 2 ^ (w.length + 1) := by
  induction w with
  | nil => simp [encodeWordNat]
  | cons b bs ih =>
      simp only [encodeWordNat, List.length_cons, Nat.pow_succ]
      cases b <;> simp <;> omega

/-- Upper bound `encodeWordNat w < 2 ^ (w.length + 1)`. -/
theorem encodeWordNat_lt_two_pow (w : Word) : encodeWordNat w < 2 ^ (w.length + 1) :=
  lt_of_le_of_lt (Nat.le_succ _) (encodeWordNat_succ_lt_two_pow w)

/-- Length of `decodeWordNat n` is bounded by `k` whenever `n < 2 ^ k`. -/
theorem decodeWordNat_length_le_of_lt_two_pow : ∀ (k n : Nat), n < 2 ^ k → (decodeWordNat n).length ≤ k
  | 0, n, hn => by
      have : n = 0 := by simp at hn; omega
      subst this; rw [decodeWordNat]; simp
  | k + 1, n, hn => by
      by_cases h0 : n = 0
      · subst h0; rw [decodeWordNat]; simp
      · rw [decodeWordNat]; simp only [h0, ↓reduceDIte, List.length_cons]
        have hdiv : (n - 1) / 2 < 2 ^ k := by rw [Nat.pow_succ] at hn; omega
        have ih := decodeWordNat_length_le_of_lt_two_pow k ((n - 1) / 2) hdiv
        omega

/-- Explicit monotone polynomial bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a polynomial bound at input length `n`. -/
def PolyBound.eval (b : PolyBound) (n : Nat) : Nat :=
  b.coeff * (n + 1) ^ b.deg

/-- Constant polynomial bound `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bound sum of two polynomial bounds. -/
def PolyBound.add (a b : PolyBound) : PolyBound :=
  ⟨a.coeff + b.coeff, max a.deg b.deg⟩

/-- Pointwise product of two polynomial bounds. -/
def PolyBound.mul (a b : PolyBound) : PolyBound :=
  ⟨a.coeff * b.coeff, a.deg + b.deg⟩

/-- Upper-bound composition dominating `a.eval (b.eval n)`. -/
def PolyBound.comp (a b : PolyBound) : PolyBound :=
  ⟨a.coeff * (b.coeff + 1) ^ a.deg, a.deg * b.deg⟩

/-- Polynomial bounds are monotone in `n`. -/
theorem PolyBound.eval_mono (b : PolyBound) {m n : Nat} (h : m ≤ n) :
    b.eval m ≤ b.eval n :=
  Nat.mul_le_mul_left b.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) b.deg)

/-- Evaluation of `PolyBound.const`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- Evaluation of a linear polynomial bound `PolyBound.mk c 1`. -/
@[simp] theorem PolyBound.eval_mk_one (c n : Nat) : (PolyBound.mk c 1).eval n = c * (n + 1) := by
  simp [PolyBound.eval]

/-- `PolyBound.add` dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (a b : PolyBound) (n : Nat) :
    a.eval n + b.eval n ≤ (a.add b).eval n := by
  simp only [PolyBound.eval, PolyBound.add, Nat.add_mul]
  have h1 : (n + 1) ^ a.deg ≤ (n + 1) ^ max a.deg b.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_left _ _)
  have h2 : (n + 1) ^ b.deg ≤ (n + 1) ^ max a.deg b.deg :=
    Nat.pow_le_pow_right (by omega) (le_max_right _ _)
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- `PolyBound.mul` equals the product of evaluations. -/
theorem PolyBound.eval_mul (a b : PolyBound) (n : Nat) :
    (a.mul b).eval n = a.eval n * b.eval n := by
  simp only [PolyBound.eval, PolyBound.mul, Nat.pow_add]
  ring

/-- `PolyBound.comp` dominates `a.eval (b.eval n)`. -/
theorem PolyBound.eval_comp_le (a b : PolyBound) (n : Nat) :
    a.eval (b.eval n) ≤ (a.comp b).eval n := by
  simp only [PolyBound.eval, PolyBound.comp]
  have hbase : b.coeff * (n + 1) ^ b.deg + 1 ≤ (b.coeff + 1) * (n + 1) ^ b.deg := by
    have hpos : 1 ≤ (n + 1) ^ b.deg := Nat.one_le_pow _ _ (by omega)
    nlinarith
  calc a.coeff * (b.coeff * (n + 1) ^ b.deg + 1) ^ a.deg
      ≤ a.coeff * ((b.coeff + 1) * (n + 1) ^ b.deg) ^ a.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = a.coeff * ((b.coeff + 1) ^ a.deg * ((n + 1) ^ b.deg) ^ a.deg) := by
        rw [Nat.mul_pow]
    _ = a.coeff * (b.coeff + 1) ^ a.deg * (n + 1) ^ (a.deg * b.deg) := by
        rw [← Nat.pow_mul, Nat.mul_comm b.deg a.deg, Nat.mul_assoc]

/-- Bijective encoding of `PolyBound` as a natural number. -/
def encodePolyBound (b : PolyBound) : Nat := Nat.pair b.coeff b.deg

/-- Bijective decoding of a natural number as a `PolyBound`. -/
def decodePolyBound (n : Nat) : PolyBound :=
  let p := Nat.unpair n
  ⟨p.1, p.2⟩

/-- Left inverse law for `PolyBound` coding. -/
@[simp] theorem decodePolyBound_encodePolyBound (b : PolyBound) :
    decodePolyBound (encodePolyBound b) = b := by
  cases b; simp [encodePolyBound, decodePolyBound]

/-- Right inverse law for `PolyBound` coding. -/
@[simp] theorem encodePolyBound_decodePolyBound (n : Nat) :
    encodePolyBound (decodePolyBound n) = n := by
  simp [encodePolyBound, decodePolyBound]

/-- Every natural number `c` is strictly smaller than `2 ^ c`. -/
theorem lt_two_pow_self (c : Nat) : c < 2 ^ c :=
  Nat.lt_two_pow_self

/-- Elementary bound `2 ^ (Nat.log2 n) ≤ n` for `n ≥ 1`. -/
theorem two_pow_log2_le {n : Nat} (hn : 1 ≤ n) : 2 ^ Nat.log2 n ≤ n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      match n with
      | 0 => omega
      | 1 => decide
      | n + 2 =>
          rw [Nat.log2_def]
          have hge : 2 ≤ n + 2 := by omega
          simp only [hge, ↓reduceIte, Nat.pow_succ]
          have h1 := ih ((n + 2) / 2) (by omega) (by omega)
          omega

/-- If `2 ^ k ≤ n`, then `k ≤ Nat.log2 n`. -/
theorem le_log2_of_two_pow_le {k n : Nat} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  by_contra hlt
  have h1 : Nat.log2 n + 1 ≤ k := by omega
  have h2 : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n
  have h3 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) h1
  omega

/-- If `k ≤ Nat.log2 n` and `1 ≤ n`, then `2 ^ k ≤ n`. -/
theorem two_pow_le_of_le_log2 {k n : Nat} (hn : 1 ≤ n) (h : k ≤ Nat.log2 n) : 2 ^ k ≤ n :=
  le_trans (Nat.pow_le_pow_right (by omega) h) (two_pow_log2_le hn)

/-- Exact threshold characterization for `k ≤ Nat.log2 n` when `1 ≤ n`. -/
theorem le_log2_iff_two_pow_le {k n : Nat} (hn : 1 ≤ n) : k ≤ Nat.log2 n ↔ 2 ^ k ≤ n :=
  ⟨two_pow_le_of_le_log2 hn, le_log2_of_two_pow_le⟩

/-- Super-polynomial tower-gap bound: whenever `e ≥ b.coeff + 2 * b.deg + 4` and
`n < 2 ^ (e + 1)`, we have `b.eval n < 2 ^ (e * e)`. -/
theorem polyBound_lt_two_pow_sq (b : PolyBound) {e n : Nat}
    (he : b.coeff + 2 * b.deg + 4 ≤ e) (hn : n < 2 ^ (e + 1)) :
    b.eval n < 2 ^ (e * e) := by
  have hnp1 : n + 1 ≤ 2 ^ (e + 1) := hn
  have hpow : (n + 1) ^ b.deg ≤ 2 ^ ((e + 1) * b.deg) := by
    calc (n + 1) ^ b.deg ≤ (2 ^ (e + 1)) ^ b.deg := Nat.pow_le_pow_left hnp1 _
      _ = 2 ^ ((e + 1) * b.deg) := (Nat.pow_mul 2 (e + 1) b.deg).symm
  have hcoeff : b.coeff < 2 ^ b.coeff := lt_two_pow_self b.coeff
  have hmul : b.coeff * (n + 1) ^ b.deg < 2 ^ (b.coeff + (e + 1) * b.deg) := by
    rw [Nat.pow_add]
    have hpos : 0 < 2 ^ ((e + 1) * b.deg) := Nat.pow_pos (by omega)
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hpow) (Nat.mul_lt_mul_of_pos_right hcoeff hpos)
  have hexp : b.coeff + (e + 1) * b.deg ≤ e * e := by
    nlinarith
  exact lt_of_lt_of_le hmul (Nat.pow_le_pow_right (by omega) hexp)

/-- Exponential growth dominates every fixed polynomial: for every `b : PolyBound`, there
exists a threshold `M₀` beyond which `b.eval m ≤ 2 ^ m`. -/
theorem polyBound_eventually_le_two_pow (b : PolyBound) :
    ∃ M₀ : Nat, ∀ m : Nat, M₀ ≤ m → b.eval m ≤ 2 ^ m := by
  refine ⟨2 ^ (b.coeff + 2 * b.deg + 6), fun m hm => ?_⟩
  have hm1 : 1 ≤ m := le_trans (Nat.one_le_pow _ _ (by omega)) hm
  have hlog : b.coeff + 2 * b.deg + 6 ≤ Nat.log2 m := le_log2_of_two_pow_le hm
  have hsq : (Nat.log2 m + 1) * (Nat.log2 m + 1) ≤ m := by
    have haux : ∀ k : Nat, 6 ≤ k → (k + 1) * (k + 1) ≤ 2 ^ k := by
      intro k hk
      induction k with
      | zero => omega
      | succ k ih =>
          by_cases h6 : k = 5
          · subst h6; decide
          · have hk6 : 6 ≤ k := by omega
            have hprev := ih hk6
            rw [Nat.pow_succ]
            nlinarith
    exact le_trans (haux (Nat.log2 m) (by omega)) (two_pow_log2_le hm1)
  have hlt : b.eval m < 2 ^ ((Nat.log2 m + 1) * (Nat.log2 m + 1)) := by
    apply polyBound_lt_two_pow_sq b (by omega)
    have := lt_two_pow_log2_succ m
    calc m < 2 ^ (Nat.log2 m + 1) := this
      _ ≤ 2 ^ (Nat.log2 m + 1 + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact le_trans (Nat.le_of_lt hlt) (Nat.pow_le_pow_right (by omega) hsq)

/-- Logarithmic-length exponential bound: for any `c, n, qLen : Nat` with `qLen ≤ Nat.log2 n`,
`2 ^ (c * (qLen + 1)) ≤ 2 ^ c * (n + 1) ^ c`. -/
theorem two_pow_linear_log_le_poly (c n qLen : Nat) (hq : qLen ≤ Nat.log2 n) :
    2 ^ (c * (qLen + 1)) ≤ (PolyBound.mk (2 ^ c) c).eval n := by
  simp only [PolyBound.eval]
  have hbase : 2 ^ qLen ≤ n + 1 := by
    by_cases hn : n = 0
    · subst hn
      have hq0 : qLen = 0 := by simpa using hq
      subst hq0; decide
    · exact le_trans (two_pow_le_of_le_log2 (by omega) hq) (by omega)
  calc 2 ^ (c * (qLen + 1))
      = (2 ^ (qLen + 1)) ^ c := by rw [Nat.mul_comm, Nat.pow_mul]
    _ = (2 * 2 ^ qLen) ^ c := by rw [Nat.pow_succ, Nat.mul_comm]
    _ = 2 ^ c * (2 ^ qLen) ^ c := Nat.mul_pow 2 (2 ^ qLen) c
    _ ≤ 2 ^ c * (n + 1) ^ c := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase c)

/-! ## Section 2: Concrete Clocked Word Programs (`WordProg`) & Bijective Gödel Enumeration -/

/-- Elementary bit-level integer arithmetic operations on binary-encoded natural numbers. -/
inductive NatOp where
  -- Addition `a + b`.
  | add
  -- Truncated subtraction `a - b`.
  | sub
  -- Multiplication `a * b`.
  | mul
  -- Euclidean quotient `a / b`.
  | div
  -- Euclidean remainder `a % b`.
  | mod
  -- Less-than-or-equal predicate `if a ≤ b then 1 else 0`.
  | le
  -- Equality predicate `if a = b then 1 else 0`.
  | eq
  -- Binary logarithm `Nat.log2 a`.
  | log2
  -- Left shift by 1 bit `2 * a`.
  | shl1
  -- Cantor pairing `Nat.pair a b`.
  | natPair
  -- First Cantor projection `(Nat.unpair a).1`.
  | natUnpair1
  -- Second Cantor projection `(Nat.unpair a).2`.
  | natUnpair2
  deriving DecidableEq, Repr

/-- Evaluates an elementary `NatOp` on natural-number operands `(a, b)`. -/
def evalNatOp : NatOp → Nat → Nat → Nat
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .div, a, b => a / b
  | .mod, a, b => a % b
  | .le, a, b => if a ≤ b then 1 else 0
  | .eq, a, b => if a = b then 1 else 0
  | .log2, a, _ => Nat.log2 a
  | .shl1, a, _ => 2 * a
  | .natPair, a, b => Nat.pair a b
  | .natUnpair1, a, _ => (Nat.unpair a).1
  | .natUnpair2, a, _ => (Nat.unpair a).2

/-- Encodes `NatOp` into `0..11`. -/
def NatOp.toIdx : NatOp → Nat
  | .add => 0 | .sub => 1 | .mul => 2 | .div => 3 | .mod => 4 | .le => 5
  | .eq => 6 | .log2 => 7 | .shl1 => 8 | .natPair => 9 | .natUnpair1 => 10 | .natUnpair2 => 11

/-- Decodes `0..11` into `NatOp`. -/
def NatOp.ofIdx : Nat → NatOp
  | 0 => .add | 1 => .sub | 2 => .mul | 3 => .div | 4 => .mod | 5 => .le
  | 6 => .eq | 7 => .log2 | 8 => .shl1 | 9 => .natPair | 10 => .natUnpair1 | _ => .natUnpair2

/-- Round-trip law for `NatOp.ofIdx`. -/
@[simp] theorem NatOp.ofIdx_toIdx (op : NatOp) : NatOp.ofIdx op.toIdx = op := by
  cases op <;> rfl

/-- Helper bound: `Nat.pair a b < 2 ^ (2 * n)` when `a < 2 ^ n` and `b < 2 ^ n`. -/
theorem natPair_lt_two_pow_two_mul {a b n : Nat} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    Nat.pair a b < 2 ^ (2 * n) := by
  have hmax : max a b + 1 ≤ 2 ^ n := by omega
  have h1 : Nat.pair a b < (max a b + 1) * (max a b + 1) := by
    unfold Nat.pair
    split_ifs with h
    · have : max a b = b := max_eq_right (le_of_lt h)
      rw [this]; nlinarith
    · have : max a b = a := max_eq_left (Nat.le_of_not_lt h)
      rw [this]; nlinarith
  have h2 : (max a b + 1) * (max a b + 1) ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hmax hmax
  have h3 : 2 ^ n * 2 ^ n = 2 ^ (2 * n) := by rw [← Nat.pow_add, Nat.two_mul]
  omega

/-- The binary bit-length of `evalNatOp op a b` is bounded by `(w.length + 2) ^ 2`. -/
theorem evalNatOp_word_length_le (op : NatOp) (w : Word) :
    (natToWord (evalNatOp op (wordToNat (unpairWord w).1) (wordToNat (unpairWord w).2))).length ≤
      (w.length + 2) * (w.length + 2) := by
  set a := wordToNat (unpairWord w).1
  set b := wordToNat (unpairWord w).2
  have hlen := unpairWord_length_le w
  have ha : a < 2 ^ w.length :=
    lt_of_lt_of_le (wordToNat_lt_two_pow _) (Nat.pow_le_pow_right (by omega) hlen.1)
  have hb : b < 2 ^ w.length :=
    lt_of_lt_of_le (wordToNat_lt_two_pow _) (Nat.pow_le_pow_right (by omega) hlen.2)
  have h2n : 2 * w.length + 1 ≤ (w.length + 2) * (w.length + 2) := by nlinarith
  have hbound : evalNatOp op a b < 2 ^ (2 * w.length + 1) := by
    cases op with
    | add =>
        simp only [evalNatOp]
        have : 2 ^ (w.length + 1) ≤ 2 ^ (2 * w.length + 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        rw [Nat.pow_succ] at this; omega
    | sub =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.sub_le a b)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    | mul =>
        simp only [evalNatOp]
        have hm : a * b < 2 ^ w.length * 2 ^ w.length := Nat.mul_lt_mul_of_lt_of_lt ha hb
        rw [← Nat.pow_add] at hm
        exact lt_of_lt_of_le hm (Nat.pow_le_pow_right (by omega) (by omega))
    | div =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.div_le_self a b)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    | mod =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.mod_le a b)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    | le =>
        simp only [evalNatOp]; split_ifs <;>
        exact lt_of_lt_of_le (by decide : _ < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    | eq =>
        simp only [evalNatOp]; split_ifs <;>
        exact lt_of_lt_of_le (by decide : _ < 2 ^ 1) (Nat.pow_le_pow_right (by omega) (by omega))
    | log2 =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.log2_le_self a)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    | shl1 =>
        simp only [evalNatOp]
        have : 2 * a < 2 ^ (w.length + 1) := by rw [Nat.pow_succ]; omega
        exact lt_of_lt_of_le this (Nat.pow_le_pow_right (by omega) (by omega))
    | natPair =>
        simp only [evalNatOp]
        exact lt_of_lt_of_le (natPair_lt_two_pow_two_mul ha hb)
          (Nat.pow_le_pow_right (by omega) (by omega))
    | natUnpair1 =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.unpair_left_le a)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
    | natUnpair2 =>
        simp only [evalNatOp]
        exact lt_of_le_of_lt (Nat.unpair_right_le a)
          (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by omega) (by omega)))
  exact le_trans (natToWord_length_le_of_lt_two_pow (2 * w.length + 1) _ hbound) h2n

/-- Concrete finite syntactic AST of deterministic step-counted word programs. -/
inductive WordProg where
  -- Identity map `x ↦ x`.
  | id
  -- Constant empty word `x ↦ []`.
  | constNil
  -- Constant `[false]`.
  | constFalse
  -- Constant `[true]`.
  | constTrue
  -- First projection of `unpairWord`.
  | fst
  -- Second projection of `unpairWord`.
  | snd
  -- Boolean negation of the head bit.
  | boolNot
  -- Boolean conjunction of head bits of `(unpairWord x).1` and `.2`.
  | boolAnd
  -- Boolean disjunction of head bits of `(unpairWord x).1` and `.2`.
  | boolOr
  -- Word equality test on `unpairWord x`.
  | wordEq
  -- Checks whether every bit of `x` is `true`.
  | allTrue
  -- Returns binary-encoded length `natToWord x.length`.
  | lenBin
  -- Reads bit `i` of word `w` from `pairWord w (natToWord i)`.
  | getBit
  -- Concatenates `(unpairWord x).1 ++ (unpairWord x).2`.
  | appendWord
  -- Produces fixed-width `k`-bit binary word of `v` from `pairWord (natToWord k) (natToWord v)`.
  | natToFixed
  -- Encodes input word bijectively to binary natural `natToWord (encodeWordNat x)`.
  | wordEncNat
  -- Decodes binary natural bijectively to word `decodeWordNat (wordToNat x)`.
  | wordDecNat
  -- Universal step-charged interpreter on `pairWord (natToWord e) (pairWord (natToWord t) w)`.
  | sim
  -- Elementary arithmetic operation on unpacked binary naturals.
  | natOp (op : NatOp)
  -- Constant natural number `natToWord n`.
  | constNat (n : Nat)
  -- Sequential composition `g ∘ f`.
  | comp (f g : WordProg)
  -- Pairing `x ↦ pairWord (f x) (g x)`.
  | pair (f g : WordProg)
  -- Conditional branch on `(c x).headD false`.
  | cond (c t e : WordProg)
  -- Bounded counted loop: on `pairWord (natToWord k) init`, iterates `body` on `(i, state)` for `i < k`.
  | loop (body : WordProg)
  deriving DecidableEq, Repr

/-- Bijective Gödel encoding `WordProg → Nat`. -/
def encodeWordProg : WordProg → Nat
  | .id => 0
  | .constNil => 1
  | .constFalse => 2
  | .constTrue => 3
  | .fst => 4
  | .snd => 5
  | .boolNot => 6
  | .boolAnd => 7
  | .boolOr => 8
  | .wordEq => 9
  | .allTrue => 10
  | .lenBin => 11
  | .getBit => 12
  | .appendWord => 13
  | .natToFixed => 14
  | .wordEncNat => 15
  | .wordDecNat => 16
  | .sim => 17
  | .natOp op => 18 + op.toIdx
  | .constNat n => 30 + 5 * n
  | .comp f g => 30 + 5 * Nat.pair (encodeWordProg f) (encodeWordProg g) + 1
  | .pair f g => 30 + 5 * Nat.pair (encodeWordProg f) (encodeWordProg g) + 2
  | .cond c t e =>
      30 + 5 * Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e)) + 3
  | .loop body => 30 + 5 * encodeWordProg body + 4

/-- Decodes nullary `WordProg` codes `0..29`. -/
def decodeWordProgNullary : Nat → WordProg
  | 0 => .id
  | 1 => .constNil
  | 2 => .constFalse
  | 3 => .constTrue
  | 4 => .fst
  | 5 => .snd
  | 6 => .boolNot
  | 7 => .boolAnd
  | 8 => .boolOr
  | 9 => .wordEq
  | 10 => .allTrue
  | 11 => .lenBin
  | 12 => .getBit
  | 13 => .appendWord
  | 14 => .natToFixed
  | 15 => .wordEncNat
  | 16 => .wordDecNat
  | 17 => .sim
  | k => .natOp (NatOp.ofIdx (k - 18))

/-- Bijective Gödel decoding `Nat → WordProg`. -/
def decodeWordProg (n : Nat) : WordProg :=
  if h : n < 30 then
    decodeWordProgNullary n
  else
    let q := (n - 30) / 5
    let r := (n - 30) % 5
    match r with
    | 0 => .constNat q
    | 1 =>
        let p := Nat.unpair q
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
        .comp (decodeWordProg p.1) (decodeWordProg p.2)
    | 2 =>
        let p := Nat.unpair q
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
        have h2 : p.2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
        .pair (decodeWordProg p.1) (decodeWordProg p.2)
    | 3 =>
        let p := Nat.unpair q
        let p2 := Nat.unpair p.2
        have h1 : p.1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
        have h2 : p2.1 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_left_le p.2) (Nat.unpair_right_le q)) (by omega)
        have h3 : p2.2 < n :=
          lt_of_le_of_lt (le_trans (Nat.unpair_right_le p.2) (Nat.unpair_right_le q)) (by omega)
        .cond (decodeWordProg p.1) (decodeWordProg p2.1) (decodeWordProg p2.2)
    | _ =>
        have h1 : q < n := by omega
        .loop (decodeWordProg q)
termination_by n

/-- Left inverse law: `decodeWordProg (encodeWordProg P) = P`. -/
@[simp] theorem decodeWordProg_encodeWordProg (P : WordProg) :
    decodeWordProg (encodeWordProg P) = P := by
  induction P with
  | id | constNil | constFalse | constTrue | fst | snd | boolNot | boolAnd | boolOr
  | wordEq | allTrue | lenBin | getBit | appendWord | natToFixed | wordEncNat
  | wordDecNat | sim =>
      rw [encodeWordProg, decodeWordProg]; simp [decodeWordProgNullary]
  | natOp op =>
      cases op <;>
        (rw [encodeWordProg, decodeWordProg]; simp [NatOp.toIdx, decodeWordProgNullary, NatOp.ofIdx])
  | constNat n =>
      rw [encodeWordProg, decodeWordProg]
      have hge : ¬(30 + 5 * n < 30) := by omega
      have hq : (30 + 5 * n - 30) / 5 = n := by omega
      have hr : (30 + 5 * n - 30) % 5 = 0 := by omega
      simp only [hge, ↓reduceDIte]; rw [hq, hr]; rfl
  | comp f g ihf ihg =>
      rw [encodeWordProg, decodeWordProg]
      set q0 := Nat.pair (encodeWordProg f) (encodeWordProg g)
      have hge : ¬(30 + 5 * q0 + 1 < 30) := by omega
      have hq : (30 + 5 * q0 + 1 - 30) / 5 = q0 := by omega
      have hr : (30 + 5 * q0 + 1 - 30) % 5 = 1 := by omega
      simp only [hge, ↓reduceDIte]; rw [hq, hr]; simp [q0, ihf, ihg]
  | pair f g ihf ihg =>
      rw [encodeWordProg, decodeWordProg]
      set q0 := Nat.pair (encodeWordProg f) (encodeWordProg g)
      have hge : ¬(30 + 5 * q0 + 2 < 30) := by omega
      have hq : (30 + 5 * q0 + 2 - 30) / 5 = q0 := by omega
      have hr : (30 + 5 * q0 + 2 - 30) % 5 = 2 := by omega
      simp only [hge, ↓reduceDIte]; rw [hq, hr]; simp [q0, ihf, ihg]
  | cond c t e ihc iht ihe =>
      rw [encodeWordProg, decodeWordProg]
      set q0 := Nat.pair (encodeWordProg c) (Nat.pair (encodeWordProg t) (encodeWordProg e))
      have hge : ¬(30 + 5 * q0 + 3 < 30) := by omega
      have hq : (30 + 5 * q0 + 3 - 30) / 5 = q0 := by omega
      have hr : (30 + 5 * q0 + 3 - 30) % 5 = 3 := by omega
      simp only [hge, ↓reduceDIte]; rw [hq, hr]; simp [q0, ihc, iht, ihe]
  | loop body ih =>
      rw [encodeWordProg, decodeWordProg]
      set q0 := encodeWordProg body
      have hge : ¬(30 + 5 * q0 + 4 < 30) := by omega
      have hq : (30 + 5 * q0 + 4 - 30) / 5 = q0 := by omega
      have hr : (30 + 5 * q0 + 4 - 30) % 5 = 4 := by omega
      simp only [hge, ↓reduceDIte]; rw [hq, hr]; simp [q0, ih]

/-- Right inverse law: `encodeWordProg (decodeWordProg n) = n`. -/
@[simp] theorem encodeWordProg_decodeWordProg (n : Nat) :
    encodeWordProg (decodeWordProg n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      by_cases hlt : n < 30
      · match n with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 | 17
        | 18 | 19 | 20 | 21 | 22 | 23 | 24 | 25 | 26 | 27 | 28 | 29 =>
            rw [decodeWordProg]; simp [decodeWordProgNullary, encodeWordProg, NatOp.ofIdx, NatOp.toIdx]
        | n + 30 => omega
      · rw [decodeWordProg]; simp only [hlt, ↓reduceDIte]
        set q := (n - 30) / 5
        set r := (n - 30) % 5
        have hdecomp : 30 + 5 * q + r = n := by omega
        have hrlt : r < 5 := by omega
        match hr : r with
        | 0 => simp only [encodeWordProg]; omega
        | 1 =>
            have h1 : (Nat.unpair q).1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
            have h2 : (Nat.unpair q).2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
            simp only [encodeWordProg, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
        | 2 =>
            have h1 : (Nat.unpair q).1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
            have h2 : (Nat.unpair q).2 < n := lt_of_le_of_lt (Nat.unpair_right_le q) (by omega)
            simp only [encodeWordProg, ih _ h1, ih _ h2, Nat.pair_unpair]; omega
        | 3 =>
            have h1 : (Nat.unpair q).1 < n := lt_of_le_of_lt (Nat.unpair_left_le q) (by omega)
            have h2 : (Nat.unpair (Nat.unpair q).2).1 < n :=
              lt_of_le_of_lt (le_trans (Nat.unpair_left_le _) (Nat.unpair_right_le q)) (by omega)
            have h3 : (Nat.unpair (Nat.unpair q).2).2 < n :=
              lt_of_le_of_lt (le_trans (Nat.unpair_right_le _) (Nat.unpair_right_le q)) (by omega)
            simp only [encodeWordProg, ih _ h1, ih _ h2, ih _ h3, Nat.pair_unpair]; omega
        | 4 =>
            have h1 : q < n := by omega
            simp only [encodeWordProg, ih _ h1]; omega
        | m + 5 => omega

/-- Step-charge helper returning `some (out, cost)` iff `cost ≤ fuel`. -/
def chargeOut (out : Word) (cost fuel : Nat) : Option (Word × Nat) :=
  if cost ≤ fuel then some (out, cost) else none

mutual
/-- Exact step-counted operational semantics `evalWordProg P x fuel`:
returns `some (out, steps)` iff `P` halts on `x` within `fuel` steps, using exact step
count `steps ≤ fuel` with `out.length ≤ steps`. -/
def evalWordProg (P : WordProg) (x : Word) (fuel : Nat) : Option (Word × Nat) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match P with
      | .id => chargeOut x (x.length + 1) (fuel + 1)
      | .constNil => chargeOut [] 1 (fuel + 1)
      | .constFalse => chargeOut [false] 2 (fuel + 1)
      | .constTrue => chargeOut [true] 2 (fuel + 1)
      | .fst => chargeOut (unpairWord x).1 (x.length + 1) (fuel + 1)
      | .snd => chargeOut (unpairWord x).2 (x.length + 1) (fuel + 1)
      | .boolNot => chargeOut [!(x.headD false)] 2 (fuel + 1)
      | .boolAnd =>
          let p := unpairWord x
          chargeOut [p.1.headD false && p.2.headD false] (x.length + 2) (fuel + 1)
      | .boolOr =>
          let p := unpairWord x
          chargeOut [p.1.headD false || p.2.headD false] (x.length + 2) (fuel + 1)
      | .wordEq =>
          let p := unpairWord x
          chargeOut [decide (p.1 = p.2)] (x.length + 2) (fuel + 1)
      | .allTrue => chargeOut [x.all (· == true)] (x.length + 1) (fuel + 1)
      | .lenBin => chargeOut (natToWord x.length) (x.length + 1) (fuel + 1)
      | .getBit =>
          let p := unpairWord x
          chargeOut [p.1.getD (wordToNat p.2) false] (x.length + 2) (fuel + 1)
      | .appendWord =>
          let p := unpairWord x
          chargeOut (p.1 ++ p.2) (x.length + 1) (fuel + 1)
      | .natToFixed =>
          let p := unpairWord x
          let k := wordToNat p.1
          let v := wordToNat p.2
          chargeOut (fixedBits k v) (k + x.length + 1) (fuel + 1)
      | .wordEncNat =>
          chargeOut (natToWord (encodeWordNat x)) (x.length + 2) (fuel + 1)
      | .wordDecNat =>
          chargeOut (decodeWordNat (wordToNat x)) (x.length + 2) (fuel + 1)
      | .sim =>
          let p1 := unpairWord x
          let e := wordToNat p1.1
          let p2 := unpairWord p1.2
          let t := wordToNat p2.1
          let w := p2.2
          let cost := (e + 1) * (t + 1) + w.length + 3
          if hcost : cost ≤ fuel + 1 then
            have _ht : t < fuel + 1 := by
              have h1 : 1 * (t + 1) ≤ (e + 1) * (t + 1) :=
                Nat.mul_le_mul_right (t + 1) (Nat.succ_pos e)
              omega
            match evalWordProg (decodeWordProg e) w t with
            | none => some ([false], cost)
            | some (out, _) => some ([true, out.headD false], cost)
          else none
      | .natOp op =>
          let p := unpairWord x
          let a := wordToNat p.1
          let b := wordToNat p.2
          chargeOut (natToWord (evalNatOp op a b)) ((x.length + 2) * (x.length + 2)) (fuel + 1)
      | .constNat n =>
          let w := natToWord n
          chargeOut w (w.length + 1) (fuel + 1)
      | .comp f g =>
          match evalWordProg f x fuel with
          | none => none
          | some (y, c1) =>
              match evalWordProg g y (fuel - c1) with
              | none => none
              | some (z, c2) =>
                  if c1 + c2 + 1 ≤ fuel + 1 then some (z, c1 + c2 + 1) else none
      | .pair f g =>
          match evalWordProg f x fuel with
          | none => none
          | some (y1, c1) =>
              match evalWordProg g x (fuel - c1) with
              | none => none
              | some (y2, c2) =>
                  let out := pairWord y1 y2
                  let cost := c1 + c2 + out.length + 1
                  if cost ≤ fuel + 1 then some (out, cost) else none
      | .cond c t e =>
          match evalWordProg c x fuel with
          | none => none
          | some (b, c1) =>
              let branch := if b.headD false then t else e
              match evalWordProg branch x (fuel - c1) with
              | none => none
              | some (z, c2) =>
                  if c1 + c2 + 1 ≤ fuel + 1 then some (z, c1 + c2 + 1) else none
      | .loop body =>
          let p := unpairWord x
          let k := wordToNat p.1
          let init := p.2
          if k = 0 then
            chargeOut init (init.length + 1) (fuel + 1)
          else
            match evalLoop body 0 k init fuel with
            | none => none
            | some (z, c) =>
                if c + 1 ≤ fuel + 1 then some (z, c + 1) else none
termination_by (fuel, 1)

/-- Counted loop helper for `WordProg.loop`: runs `body` on `(idx + j, state)` for `rem` rounds. -/
def evalLoop (body : WordProg) (idx rem : Nat) (state : Word) (fuel : Nat) :
    Option (Word × Nat) :=
  match rem with
  | 0 => some (state, 0)
  | rem + 1 =>
      match fuel with
      | 0 => none
      | fuel + 1 =>
          match evalWordProg body (pairWord (natToWord idx) state) fuel with
          | none => none
          | some (state', c1) =>
              match evalLoop body (idx + 1) rem state' (fuel - c1) with
              | none => none
              | some (z, c2) =>
                  if c1 + c2 + 1 ≤ fuel + 1 then some (z, c1 + c2 + 1) else none
termination_by (fuel, 0)
end

/-- Helper lemma for `chargeOut`: bounds and equality. -/
theorem chargeOut_spec {out : Word} {cost fuel : Nat} {r : Word × Nat}
    (h : chargeOut out cost fuel = some r) :
    r = (out, cost) ∧ cost ≤ fuel := by
  unfold chargeOut at h
  by_cases hc : cost ≤ fuel
  · simp [hc] at h; exact ⟨h.symm, hc⟩
  · simp [hc] at h

/-- Helper packaging the invariants for any primitive `chargeOut`-backed `WordProg` branch. -/
private theorem chargeOut_branch_inv {P : WordProg} {x target out : Word} {cost f steps : Nat}
    (heval : ∀ f' : Nat, evalWordProg P x (f' + 1) = chargeOut target cost (f' + 1))
    (hpos : 0 < cost) (hlen : target.length ≤ cost)
    (h : evalWordProg P x (f + 1) = some (out, steps)) :
    steps ≤ f + 1 ∧ out.length ≤ steps ∧
      ∀ fuel', steps ≤ fuel' → evalWordProg P x fuel' = some (out, steps) := by
  rw [heval f] at h
  obtain ⟨hEq, hle⟩ := chargeOut_spec h
  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
  refine ⟨hle, hlen, fun fuel' hff => ?_⟩
  cases fuel' with
  | zero => omega
  | succ f' => rw [heval f']; simp [chargeOut, hff]

/-- Simultaneous core invariants of `evalWordProg` and `evalLoop`:
(1) `steps ≤ fuel`, (2) `out.length ≤ steps` (for `evalWordProg`, and for `evalLoop` when
`rem > 0`), and (3) tight fuel monotonicity (`steps ≤ fuel'`). -/
theorem evalWordProg_and_loop_invariants (fuel : Nat) :
    (∀ (P : WordProg) (x : Word) (out : Word) (steps : Nat),
      evalWordProg P x fuel = some (out, steps) →
      steps ≤ fuel ∧ out.length ≤ steps ∧
        ∀ fuel', steps ≤ fuel' → evalWordProg P x fuel' = some (out, steps)) ∧
    (∀ (body : WordProg) (idx rem : Nat) (state out : Word) (steps : Nat),
      evalLoop body idx rem state fuel = some (out, steps) →
      steps ≤ fuel ∧ (rem = 0 ∨ out.length ≤ steps) ∧
        ∀ fuel', steps ≤ fuel' → evalLoop body idx rem state fuel' = some (out, steps)) := by
  induction fuel using Nat.strongRecOn with
  | ind fuel ih =>
      have hLoop : ∀ (body : WordProg) (idx rem : Nat) (state out : Word) (steps : Nat),
          evalLoop body idx rem state fuel = some (out, steps) →
          steps ≤ fuel ∧ (rem = 0 ∨ out.length ≤ steps) ∧
            ∀ fuel', steps ≤ fuel' → evalLoop body idx rem state fuel' = some (out, steps) := by
        intro body idx rem state out steps h
        cases rem with
        | zero =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            exact ⟨Nat.zero_le _, Or.inl rfl, fun _ _ => by simp [evalLoop]⟩
        | succ rem =>
            cases fuel with
            | zero => simp [evalLoop] at h
            | succ f =>
                simp only [evalLoop] at h
                cases h1 : evalWordProg body (pairWord (natToWord idx) state) f with
                | none => rw [h1] at h; cases h
                | some res1 =>
                    rcases res1 with ⟨st1, c1⟩
                    rw [h1] at h; dsimp only at h
                    have ih1 := (ih f (Nat.lt_succ_self f)).1 body _ st1 c1 h1
                    cases h2 : evalLoop body (idx + 1) rem st1 (f - c1) with
                    | none => rw [h2] at h; cases h
                    | some res2 =>
                        rcases res2 with ⟨z, c2⟩
                        rw [h2] at h; dsimp only at h
                        have hlt2 : f - c1 < f + 1 := by omega
                        have ih2 := (ih (f - c1) hlt2).2 body (idx + 1) rem st1 z c2 h2
                        split_ifs at h with hle
                        · injection h with hEq
                          rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                          refine ⟨hle, Or.inr ?_, fun fuel' hff => ?_⟩
                          · cases ih2.2.1 with
                            | inl hrem0 =>
                                subst hrem0
                                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at h2
                                rcases h2 with ⟨rfl, rfl⟩
                                have := ih1.2.1; omega
                            | inr hlen => omega
                          · cases fuel' with
                            | zero => omega
                            | succ f' =>
                                simp only [evalLoop]
                                rw [ih1.2.2 f' (by omega)]; dsimp only
                                rw [ih2.2.2 (f' - c1) (by omega)]; dsimp only
                                simp [hff]
      refine ⟨?_, hLoop⟩
      intro P x out steps h
      cases fuel with
      | zero => simp [evalWordProg] at h
      | succ f =>
          cases P with
          | id =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by omega) h
          | constNil =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | constFalse =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | constTrue =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | fst =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]) (by omega)
                (Nat.le_succ_of_le (unpairWord_length_le x).1) h
          | snd =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]) (by omega)
                (Nat.le_succ_of_le (unpairWord_length_le x).2) h
          | boolNot =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | boolAnd =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | boolOr =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | wordEq =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | allTrue =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | lenBin =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]) (by omega)
                (Nat.le_succ_of_le (natToWord_length_le_self x.length)) h
          | getBit =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by simp) h
          | appendWord =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega)
                (by simp only [List.length_append]; have := unpairWord_sum_length_le x; omega) h
          | natToFixed =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega)
                (by simp; omega) h
          | wordEncNat =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega)
                (le_trans (natToWord_length_le_of_lt_two_pow (x.length + 1) _ (encodeWordNat_lt_two_pow x))
                  (by omega)) h
          | wordDecNat =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega)
                (le_trans (decodeWordNat_length_le_of_lt_two_pow x.length _ (wordToNat_lt_two_pow x))
                  (by omega)) h
          | natOp op =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]) (by nlinarith)
                (evalNatOp_word_length_le op x) h
          | constNat n =>
              exact chargeOut_branch_inv (fun _ => by simp [evalWordProg]; rfl) (by omega) (by omega) h
          | sim =>
              simp only [evalWordProg] at h
              by_cases hcost : (wordToNat (unpairWord x).1 + 1) *
                  (wordToNat (unpairWord (unpairWord x).2).1 + 1) +
                  (unpairWord (unpairWord x).2).2.length + 3 ≤ f + 1
              · simp only [hcost, ↓reduceDIte] at h
                cases hsim : evalWordProg (decodeWordProg (wordToNat (unpairWord x).1))
                    (unpairWord (unpairWord x).2).2 (wordToNat (unpairWord (unpairWord x).2).1) with
                | none =>
                    rw [hsim] at h; injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    refine ⟨hcost, by simp only [List.length_cons, List.length_nil]; omega,
                      fun fuel' hff => ?_⟩
                    cases fuel' with
                    | zero => omega
                    | succ f' => simp only [evalWordProg, hff, ↓reduceDIte, hsim]
                | some res =>
                    rw [hsim] at h; injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    refine ⟨hcost, by simp only [List.length_cons, List.length_nil]; omega,
                      fun fuel' hff => ?_⟩
                    cases fuel' with
                    | zero => omega
                    | succ f' => simp only [evalWordProg, hff, ↓reduceDIte, hsim]
              · simp only [hcost, ↓reduceDIte] at h; cases h
          | comp f1 g1 =>
              simp only [evalWordProg] at h
              cases h1 : evalWordProg f1 x f with
              | none => rw [h1] at h; cases h
              | some res1 =>
                  rcases res1 with ⟨y, c1⟩
                  rw [h1] at h; dsimp only at h
                  have ih1 := (ih f (Nat.lt_succ_self f)).1 f1 x y c1 h1
                  cases h2 : evalWordProg g1 y (f - c1) with
                  | none => rw [h2] at h; cases h
                  | some res2 =>
                      rcases res2 with ⟨z, c2⟩
                      rw [h2] at h; dsimp only at h
                      have ih2 := (ih (f - c1) (by omega)).1 g1 y z c2 h2
                      split_ifs at h with hle
                      · injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                        refine ⟨hle, by have := ih2.2.1; omega, fun fuel' hff => ?_⟩
                        cases fuel' with
                        | zero => omega
                        | succ f' =>
                            simp only [evalWordProg]
                            rw [ih1.2.2 f' (by omega)]; dsimp only
                            rw [ih2.2.2 (f' - c1) (by omega)]; dsimp only
                            simp [hff]
          | pair f1 g1 =>
              simp only [evalWordProg] at h
              cases h1 : evalWordProg f1 x f with
              | none => rw [h1] at h; cases h
              | some res1 =>
                  rcases res1 with ⟨y1, c1⟩
                  rw [h1] at h; dsimp only at h
                  have ih1 := (ih f (Nat.lt_succ_self f)).1 f1 x y1 c1 h1
                  cases h2 : evalWordProg g1 x (f - c1) with
                  | none => rw [h2] at h; cases h
                  | some res2 =>
                      rcases res2 with ⟨y2, c2⟩
                      rw [h2] at h; dsimp only at h
                      have ih2 := (ih (f - c1) (by omega)).1 g1 x y2 c2 h2
                      split_ifs at h with hle
                      · injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                        refine ⟨hle, by omega, fun fuel' hff => ?_⟩
                        cases fuel' with
                        | zero => omega
                        | succ f' =>
                            simp only [evalWordProg]
                            rw [ih1.2.2 f' (by omega)]; dsimp only
                            rw [ih2.2.2 (f' - c1) (by omega)]; dsimp only
                            have hle' : c1 + c2 + (pairWord y1 y2).length + 1 ≤ f' + 1 := hff
                            simp only [hle', ↓reduceIte]
          | cond c1 t1 e1 =>
              simp only [evalWordProg] at h
              cases h1 : evalWordProg c1 x f with
              | none => rw [h1] at h; cases h
              | some res1 =>
                  rcases res1 with ⟨b, sc1⟩
                  rw [h1] at h; dsimp only at h
                  have ih1 := (ih f (Nat.lt_succ_self f)).1 c1 x b sc1 h1
                  cases h2 : evalWordProg (if b.headD false then t1 else e1) x (f - sc1) with
                  | none => rw [h2] at h; cases h
                  | some res2 =>
                      rcases res2 with ⟨z, sc2⟩
                      rw [h2] at h; dsimp only at h
                      have ih2 := (ih (f - sc1) (by omega)).1 _ x z sc2 h2
                      split_ifs at h with hle
                      · injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                        refine ⟨hle, by have := ih2.2.1; omega, fun fuel' hff => ?_⟩
                        cases fuel' with
                        | zero => omega
                        | succ f' =>
                            simp only [evalWordProg]
                            rw [ih1.2.2 f' (by omega)]; dsimp only
                            rw [ih2.2.2 (f' - sc1) (by omega)]; dsimp only
                            simp [hff]
          | loop body =>
              simp only [evalWordProg] at h
              split_ifs at h with hk0
              · obtain ⟨hEq, hle⟩ := chargeOut_spec h
                rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                refine ⟨hle, by omega, fun fuel' hff => ?_⟩
                cases fuel' with
                | zero => omega
                | succ f' =>
                    simp only [evalWordProg, hk0, ↓reduceIte, chargeOut]
                    have hle' : (unpairWord x).2.length + 1 ≤ f' + 1 := hff
                    simp only [hle', ↓reduceIte]
              · cases h1 : evalLoop body 0 (wordToNat (unpairWord x).1) (unpairWord x).2 f with
                | none => rw [h1] at h; cases h
                | some res1 =>
                    rcases res1 with ⟨z, c⟩
                    rw [h1] at h; dsimp only at h
                    have ih1 := (ih f (Nat.lt_succ_self f)).2 body 0
                      (wordToNat (unpairWord x).1) (unpairWord x).2 z c h1
                    split_ifs at h with hle
                    · injection h with hEq; rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                      refine ⟨hle, ?_, fun fuel' hff => ?_⟩
                      · cases ih1.2.1 with
                        | inl h0 => exact absurd h0 hk0
                        | inr hlen => omega
                      · cases fuel' with
                        | zero => omega
                        | succ f' =>
                            simp only [evalWordProg, hk0, ↓reduceIte]
                            rw [ih1.2.2 f' (by omega)]; dsimp only
                            simp [hff]

/-- Step count returned by `evalWordProg` never exceeds the provided `fuel`. -/
theorem evalWordProg_steps_le {P : WordProg} {x out : Word} {fuel steps : Nat}
    (h : evalWordProg P x fuel = some (out, steps)) : steps ≤ fuel :=
  ((evalWordProg_and_loop_invariants fuel).1 P x out steps h).1

/-- Output length of any halting `evalWordProg` run never exceeds its charged step count. -/
theorem evalWordProg_out_length_le {P : WordProg} {x out : Word} {fuel steps : Nat}
    (h : evalWordProg P x fuel = some (out, steps)) : out.length ≤ steps :=
  ((evalWordProg_and_loop_invariants fuel).1 P x out steps h).2.1

/-- Tight-fuel monotonicity of `evalWordProg`: any halting run succeeds at any fuel `≥ steps`. -/
theorem evalWordProg_of_steps_le {P : WordProg} {x out : Word} {fuel fuel' steps : Nat}
    (h : evalWordProg P x fuel = some (out, steps)) (hle : steps ≤ fuel') :
    evalWordProg P x fuel' = some (out, steps) :=
  ((evalWordProg_and_loop_invariants fuel).1 P x out steps h).2.2 fuel' hle

/-- Exact tight-fuel property of `evalWordProg`: `evalWordProg P x steps = some (out, steps)`. -/
theorem evalWordProg_tight {P : WordProg} {x out : Word} {fuel steps : Nat}
    (h : evalWordProg P x fuel = some (out, steps)) :
    evalWordProg P x steps = some (out, steps) :=
  evalWordProg_of_steps_le h (le_refl steps)

/-- Fuel monotonicity of `evalWordProg`: increasing fuel preserves any halting result. -/
theorem evalWordProg_mono {P : WordProg} {x out : Word} {fuel fuel' steps : Nat}
    (h : evalWordProg P x fuel = some (out, steps)) (hle : fuel ≤ fuel') :
    evalWordProg P x fuel' = some (out, steps) :=
  evalWordProg_of_steps_le h (le_trans (evalWordProg_steps_le h) hle)

/-- Tight-fuel monotonicity of `evalLoop`. -/
theorem evalLoop_of_steps_le {body : WordProg} {idx rem fuel fuel' steps : Nat} {state out : Word}
    (h : evalLoop body idx rem state fuel = some (out, steps)) (hle : steps ≤ fuel') :
    evalLoop body idx rem state fuel' = some (out, steps) :=
  ((evalWordProg_and_loop_invariants fuel).2 body idx rem state out steps h).2.2 fuel' hle

/-- Fuel monotonicity of `evalLoop`. -/
theorem evalLoop_mono {body : WordProg} {idx rem fuel fuel' steps : Nat} {state out : Word}
    (h : evalLoop body idx rem state fuel = some (out, steps)) (hle : fuel ≤ fuel') :
    evalLoop body idx rem state fuel' = some (out, steps) :=
  evalLoop_of_steps_le h
    (le_trans ((evalWordProg_and_loop_invariants fuel).2 body idx rem state out steps h).1 hle)

/-- Deterministic uniqueness of `evalWordProg` across any two sufficient fuel budgets. -/
theorem evalWordProg_det {P : WordProg} {x out₁ out₂ : Word} {f₁ f₂ s₁ s₂ : Nat}
    (h₁ : evalWordProg P x f₁ = some (out₁, s₁))
    (h₂ : evalWordProg P x f₂ = some (out₂, s₂)) :
    out₁ = out₂ ∧ s₁ = s₂ := by
  have h1 := evalWordProg_mono h₁ (le_max_left f₁ f₂)
  have h2 := evalWordProg_mono h₂ (le_max_right f₁ f₂)
  rw [h1] at h2; injection h2 with hEq; exact Prod.mk.inj hEq

/-- Boolean decision run of `WordProg`: returns `some (out.headD false)` iff `P` halts. -/
def WordProg.runBool (P : WordProg) (x : Word) (fuel : Nat) : Option Bool :=
  (evalWordProg P x fuel).map fun r => r.1.headD false

/-- Fuel monotonicity of `WordProg.runBool`. -/
theorem WordProg.runBool_mono {P : WordProg} {x : Word} {f₁ f₂ : Nat} {b : Bool}
    (h : P.runBool x f₁ = some b) (hle : f₁ ≤ f₂) : P.runBool x f₂ = some b := by
  unfold WordProg.runBool at h ⊢
  cases he : evalWordProg P x f₁ with
  | none => rw [he] at h; cases h
  | some r => rw [he] at h; rw [evalWordProg_mono he hle]; exact h

/-- Exact primitive evaluation lemma for `WordProg.natOp`. -/
theorem evalWordProg_natOp (op : NatOp) (x : Word) :
    evalWordProg (.natOp op) x ((x.length + 2) * (x.length + 2)) =
      some (natToWord (evalNatOp op (wordToNat (unpairWord x).1) (wordToNat (unpairWord x).2)),
        (x.length + 2) * (x.length + 2)) := by
  have hne : (x.length + 2) * (x.length + 2) ≠ 0 := by positivity
  obtain ⟨f, hf⟩ := Nat.exists_eq_succ_of_ne_zero hne
  have hf' : (x.length + 2) * (x.length + 2) = f + 1 := hf
  rw [hf']; simp only [evalWordProg, chargeOut, hf', le_refl, ↓reduceIte]

/-- Exact primitive evaluation lemma for `WordProg.natOp` on a paired binary-natural input. -/
theorem evalWordProg_natOp_pair (op : NatOp) (a b : Nat) :
    evalWordProg (.natOp op) (pairWord (natToWord a) (natToWord b))
      (((pairWord (natToWord a) (natToWord b)).length + 2) *
       ((pairWord (natToWord a) (natToWord b)).length + 2)) =
      some (natToWord (evalNatOp op a b),
        ((pairWord (natToWord a) (natToWord b)).length + 2) *
        ((pairWord (natToWord a) (natToWord b)).length + 2)) := by
  have h := evalWordProg_natOp op (pairWord (natToWord a) (natToWord b))
  simp only [unpairWord_pairWord, wordToNat_natToWord] at h
  exact h

/-- Exact primitive evaluation lemma for `WordProg.constNat`. -/
theorem evalWordProg_constNat (n : Nat) (x : Word) :
    evalWordProg (.constNat n) x ((natToWord n).length + 1) =
      some (natToWord n, (natToWord n).length + 1) := by
  simp [evalWordProg, chargeOut]

/-- Convenience composition helper: if `f` and `g` halt with exact costs `c₁, c₂`, then
`comp f g` halts in `c₁ + c₂ + 1` steps. -/
theorem evalWordProg_comp {f g : WordProg} {x y z : Word} {c1 c2 fuel : Nat}
    (hf : evalWordProg f x c1 = some (y, c1))
    (hg : evalWordProg g y c2 = some (z, c2))
    (hfuel : c1 + c2 + 1 ≤ fuel) :
    evalWordProg (.comp f g) x fuel = some (z, c1 + c2 + 1) := by
  cases fuel with
  | zero => omega
  | succ f' =>
      simp only [evalWordProg]
      rw [evalWordProg_mono hf (by omega)]; dsimp only
      rw [evalWordProg_mono hg (by omega)]; dsimp only
      simp [hfuel]

/-- Convenience pairing helper: if `f` and `g` halt with costs `c₁, c₂`, then `pair f g`
halts in `c₁ + c₂ + (pairWord y₁ y₂).length + 1` steps. -/
theorem evalWordProg_pair {f g : WordProg} {x y1 y2 : Word} {c1 c2 fuel : Nat}
    (hf : evalWordProg f x c1 = some (y1, c1))
    (hg : evalWordProg g x c2 = some (y2, c2))
    (hfuel : c1 + c2 + (pairWord y1 y2).length + 1 ≤ fuel) :
    evalWordProg (.pair f g) x fuel =
      some (pairWord y1 y2, c1 + c2 + (pairWord y1 y2).length + 1) := by
  cases fuel with
  | zero => omega
  | succ f' =>
      simp only [evalWordProg]
      rw [evalWordProg_mono hf (by omega)]; dsimp only
      rw [evalWordProg_mono hg (by omega)]; dsimp only
      simp only [hfuel, ↓reduceIte]

/-- Convenience conditional helper. -/
theorem evalWordProg_cond {c t e : WordProg} {x b z : Word} {c1 c2 fuel : Nat}
    (hc : evalWordProg c x c1 = some (b, c1))
    (hb : evalWordProg (if b.headD false then t else e) x c2 = some (z, c2))
    (hfuel : c1 + c2 + 1 ≤ fuel) :
    evalWordProg (.cond c t e) x fuel = some (z, c1 + c2 + 1) := by
  cases fuel with
  | zero => omega
  | succ f' =>
      simp only [evalWordProg]
      rw [evalWordProg_mono hc (by omega)]; dsimp only
      rw [evalWordProg_mono hb (by omega)]; dsimp only
      simp [hfuel]

/-- Conditional helper for the `true` branch. -/
theorem evalWordProg_cond_true {c : WordProg} (t e : WordProg) {x b z : Word} {c1 c2 fuel : Nat}
    (hc : evalWordProg c x c1 = some (b, c1)) (hb : b.headD false = true)
    (ht : evalWordProg t x c2 = some (z, c2)) (hfuel : c1 + c2 + 1 ≤ fuel) :
    evalWordProg (.cond c t e) x fuel = some (z, c1 + c2 + 1) :=
  evalWordProg_cond hc (by rw [hb]; exact ht) hfuel

/-- Conditional helper for the `false` branch. -/
theorem evalWordProg_cond_false {c : WordProg} (t e : WordProg) {x b z : Word} {c1 c2 fuel : Nat}
    (hc : evalWordProg c x c1 = some (b, c1)) (hb : b.headD false = false)
    (he : evalWordProg e x c2 = some (z, c2)) (hfuel : c1 + c2 + 1 ≤ fuel) :
    evalWordProg (.cond c t e) x fuel = some (z, c1 + c2 + 1) :=
  evalWordProg_cond hc (by rw [hb]; exact he) hfuel

/-- Convenience `sim` helper: simulating `P` on `w` for budget `t` succeeds whenever
`(encodeWordProg P + 1) * (t + 1) + w.length + 3 ≤ fuel`. -/
theorem evalWordProg_sim (P : WordProg) (w : Word) (t fuel : Nat)
    (hfuel : (encodeWordProg P + 1) * (t + 1) + w.length + 3 ≤ fuel) :
    evalWordProg .sim (pairWord (natToWord (encodeWordProg P)) (pairWord (natToWord t) w)) fuel =
      some (match P.runBool w t with | none => [false] | some b => [true, b],
        (encodeWordProg P + 1) * (t + 1) + w.length + 3) := by
  cases fuel with
  | zero => omega
  | succ f' =>
      simp only [evalWordProg, unpairWord_pairWord, wordToNat_natToWord,
        decodeWordProg_encodeWordProg, WordProg.runBool]
      simp only [hfuel, ↓reduceDIte]
      cases evalWordProg P w t with
      | none => rfl
      | some r => rfl

/-- Syntactic program producing a fixed constant word `w : Word`. -/
def constWordProg (w : Word) : WordProg :=
  .comp (.constNat (encodeWordNat w)) .wordDecNat

/-- Exact evaluation and linear step bound for `constWordProg w`. -/
theorem evalWordProg_constWordProg (w x : Word) :
    ∃ c, c ≤ 2 * w.length + 6 ∧ evalWordProg (constWordProg w) x c = some (w, c) := by
  set n := encodeWordNat w
  set wn := natToWord n
  have hwn : wn.length ≤ w.length + 1 :=
    natToWord_length_le_of_lt_two_pow (w.length + 1) n (encodeWordNat_lt_two_pow w)
  have h1 := evalWordProg_constNat n x
  have h2 : evalWordProg .wordDecNat wn (wn.length + 2) = some (w, wn.length + 2) := by
    simp [evalWordProg, chargeOut, wn, n]
  exact ⟨(wn.length + 1) + (wn.length + 2) + 1, by omega, evalWordProg_comp h1 h2 (le_refl _)⟩

/-- Syntactic program checking membership of the input word in a finite list `ws : List Word`. -/
def memListProg : List Word → WordProg
  | [] => .constFalse
  | w :: ws =>
      .cond (.comp (.pair .id (constWordProg w)) .wordEq) .constTrue (memListProg ws)

/-- Exact evaluation and linear-in-`|x|` step bound for `memListProg ws`. -/
theorem memListProg_spec (ws : List Word) :
    ∃ K : Nat, ∀ x : Word, ∃ c,
      c ≤ K * (x.length + 1) ∧
      evalWordProg (memListProg ws) x c = some ([decide (x ∈ ws)], c) := by
  induction ws with
  | nil =>
      refine ⟨2, fun x => ⟨2, by omega, ?_⟩⟩
      simp [memListProg, evalWordProg, chargeOut]
  | cons w ws ih =>
      obtain ⟨K, hK⟩ := ih
      refine ⟨K + 6 * w.length + 26, fun x => ?_⟩
      obtain ⟨cw, hcw, hEw⟩ := evalWordProg_constWordProg w x
      have hid : evalWordProg .id x (x.length + 1) = some (x, x.length + 1) := by
        simp [evalWordProg, chargeOut]
      have hpair := evalWordProg_pair hid hEw (le_refl _)
      set p := pairWord x w
      have heq : evalWordProg .wordEq p (p.length + 2) =
          some ([decide (x = w)], p.length + 2) := by
        simp [evalWordProg, chargeOut, p]
      have hcmp := evalWordProg_comp hpair heq (le_refl _)
      have hpL : p.length = 2 * x.length + 1 + w.length := pairWord_length x w
      by_cases hxw : x = w
      · have htrue : evalWordProg .constTrue x 2 = some ([true], 2) := by
          simp [evalWordProg, chargeOut]
        have hcond := evalWordProg_cond_true .constTrue (memListProg ws) hcmp
          (by simp [hxw]) htrue (le_refl _)
        have hmem : decide (x ∈ w :: ws) = true := by simp [hxw]
        refine ⟨_, ?_, by rw [hmem]; exact hcond⟩
        nlinarith
      · obtain ⟨cr, hcr, hEr⟩ := hK x
        have hcond := evalWordProg_cond_false .constTrue (memListProg ws) hcmp
          (by simp [hxw]) hEr (le_refl _)
        have hmem : decide (x ∈ w :: ws) = decide (x ∈ ws) := by simp [hxw]
        refine ⟨_, ?_, by rw [hmem]; exact hcond⟩
        nlinarith

/-- Syntactic program computing `natToWord (x ^ d)` from `natToWord x` by `d` multiplications. -/
def powNatProg : Nat → WordProg
  | 0 => .constNat 1
  | d + 1 => .comp (.pair .id (powNatProg d)) (.natOp .mul)

/-- Exact evaluation and polynomial step bound for `powNatProg d`. -/
theorem powNatProg_spec (d : Nat) :
    ∃ B : PolyBound, ∀ n : Nat, ∃ c,
      c ≤ B.eval n ∧
      evalWordProg (powNatProg d) (natToWord n) c = some (natToWord (n ^ d), c) := by
  induction d with
  | zero =>
      refine ⟨PolyBound.const 4, fun n => ⟨2, by simp, ?_⟩⟩
      simpa [powNatProg] using evalWordProg_constNat 1 (natToWord n)
  | succ d ih =>
      obtain ⟨B, hB⟩ := ih
      let B2 : PolyBound := PolyBound.add B (PolyBound.mk (4 * (d + 3) * (d + 3) + 30) 2)
      refine ⟨B2, fun n => ?_⟩
      obtain ⟨c1, hc1, hE1⟩ := hB n
      have hlenN : (natToWord n).length ≤ n := natToWord_length_le_self n
      have hpowLen : (natToWord (n ^ d)).length ≤ d * (n + 1) + 1 := by
        have hlt : n ^ d < 2 ^ (d * (n + 1) + 1) := by
          have hn2 : n ≤ 2 ^ (n + 1) :=
            Nat.le_of_lt (lt_of_lt_of_le (lt_two_pow_self n) (Nat.pow_le_pow_right (by omega) (by omega)))
          calc n ^ d ≤ (2 ^ (n + 1)) ^ d := Nat.pow_le_pow_left hn2 d
            _ = 2 ^ ((n + 1) * d) := (Nat.pow_mul 2 (n + 1) d).symm
            _ = 2 ^ (d * (n + 1)) := by rw [Nat.mul_comm]
            _ < 2 ^ (d * (n + 1) + 1) := by
                rw [Nat.pow_succ]
                have := Nat.pow_pos (a := 2) (n := d * (n + 1)) (by omega); omega
        exact natToWord_length_le_of_lt_two_pow _ _ hlt
      have hid : evalWordProg .id (natToWord n) ((natToWord n).length + 1) =
          some (natToWord n, (natToWord n).length + 1) := by
        simp [evalWordProg, chargeOut]
      have hp := evalWordProg_pair hid hE1 (le_refl _)
      set w := pairWord (natToWord n) (natToWord (n ^ d))
      have hmul : evalWordProg (.natOp .mul) w ((w.length + 2) * (w.length + 2)) =
          some (natToWord (n * n ^ d), (w.length + 2) * (w.length + 2)) :=
        evalWordProg_natOp_pair .mul n (n ^ d)
      have hcmp := evalWordProg_comp hp hmul (le_refl _)
      have hpowEq : n * n ^ d = n ^ (d + 1) := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpowEq] at hcmp
      refine ⟨_, ?_, hcmp⟩
      have hwlen : w.length ≤ (d + 3) * (n + 1) := by simp only [w, pairWord_length]; nlinarith
      have hsq : (w.length + 2) * (w.length + 2) ≤
          (d + 3) * (d + 3) * (n + 1) ^ 2 + 4 * (d + 3) * (n + 1) + 4 := by
        have : w.length + 2 ≤ (d + 3) * (n + 1) + 2 := by omega
        calc (w.length + 2) * (w.length + 2)
            ≤ ((d + 3) * (n + 1) + 2) * ((d + 3) * (n + 1) + 2) := Nat.mul_le_mul this this
          _ = (d + 3) * (d + 3) * (n + 1) ^ 2 + 4 * (d + 3) * (n + 1) + 4 := by ring
      have hadd : B.eval n + (4 * (d + 3) * (d + 3) + 30) * (n + 1) ^ 2 ≤ B2.eval n := by
        simpa [B2, PolyBound.eval] using
          PolyBound.eval_add_le B (PolyBound.mk (4 * (d + 3) * (d + 3) + 30) 2) n
      have hlin : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
      have h1le : 1 ≤ (n + 1) ^ 2 := by nlinarith
      nlinarith

/-- Syntactic program computing `natToWord (b.eval n)` from `natToWord n`. -/
def polyEvalProg (b : PolyBound) : WordProg :=
  .comp
    (.pair (.constNat b.coeff)
      (.comp (.comp (.pair .id (.constNat 1)) (.natOp .add)) (powNatProg b.deg)))
    (.natOp .mul)

/-- Exact evaluation and polynomial step bound for `polyEvalProg b`. -/
theorem polyEvalProg_spec (b : PolyBound) :
    ∃ B : PolyBound, ∀ n : Nat, ∃ c,
      c ≤ B.eval n ∧
      evalWordProg (polyEvalProg b) (natToWord n) c = some (natToWord (b.eval n), c) := by
  obtain ⟨Bp, hBp⟩ := powNatProg_spec b.deg
  let BShift : PolyBound := PolyBound.comp Bp PolyBound.lin
  let BFin : PolyBound :=
    PolyBound.add BShift (PolyBound.mk (4 * (b.coeff + b.deg + 5) * (b.coeff + b.deg + 5) + 60) 2)
  refine ⟨BFin, fun n => ?_⟩
  have h1 := evalWordProg_constNat b.coeff (natToWord n)
  have hid : evalWordProg .id (natToWord n) ((natToWord n).length + 1) =
      some (natToWord n, (natToWord n).length + 1) := by
    simp [evalWordProg, chargeOut]
  have hone : evalWordProg (.constNat 1) (natToWord n) 2 = some (natToWord 1, 2) := by
    simpa using evalWordProg_constNat 1 (natToWord n)
  have hp1 := evalWordProg_pair hid hone (le_refl _)
  set w1 := pairWord (natToWord n) (natToWord 1)
  have hadd1 : evalWordProg (.natOp .add) w1 ((w1.length + 2) * (w1.length + 2)) =
      some (natToWord (n + 1), (w1.length + 2) * (w1.length + 2)) :=
    evalWordProg_natOp_pair .add n 1
  have hnp1 := evalWordProg_comp hp1 hadd1 (le_refl _)
  obtain ⟨cp, hcp, hEp⟩ := hBp (n + 1)
  have hpow := evalWordProg_comp hnp1 hEp (le_refl _)
  have hp2 := evalWordProg_pair h1 hpow (le_refl _)
  set w2 := pairWord (natToWord b.coeff) (natToWord ((n + 1) ^ b.deg))
  have hmul : evalWordProg (.natOp .mul) w2 ((w2.length + 2) * (w2.length + 2)) =
      some (natToWord (b.eval n), (w2.length + 2) * (w2.length + 2)) :=
    evalWordProg_natOp_pair .mul b.coeff ((n + 1) ^ b.deg)
  have hfin := evalWordProg_comp hp2 hmul (le_refl _)
  refine ⟨_, ?_, hfin⟩
  have hcpS : cp ≤ BShift.eval n := by
    have := PolyBound.eval_comp_le Bp PolyBound.lin n
    simp only [PolyBound.eval_lin] at this
    exact le_trans hcp this
  have hlenN : (natToWord n).length ≤ n := natToWord_length_le_self n
  have hlenC : (natToWord b.coeff).length ≤ b.coeff := natToWord_length_le_self b.coeff
  have hlenPow : (natToWord ((n + 1) ^ b.deg)).length ≤ b.deg * (n + 2) + 1 := by
    have hlt : (n + 1) ^ b.deg < 2 ^ (b.deg * (n + 2) + 1) := by
      have hn2 : n + 1 ≤ 2 ^ (n + 2) :=
        Nat.le_of_lt (lt_of_lt_of_le (lt_two_pow_self (n + 1)) (Nat.pow_le_pow_right (by omega) (by omega)))
      calc (n + 1) ^ b.deg ≤ (2 ^ (n + 2)) ^ b.deg := Nat.pow_le_pow_left hn2 b.deg
        _ = 2 ^ ((n + 2) * b.deg) := (Nat.pow_mul 2 (n + 2) b.deg).symm
        _ = 2 ^ (b.deg * (n + 2)) := by rw [Nat.mul_comm]
        _ < 2 ^ (b.deg * (n + 2) + 1) := by
            rw [Nat.pow_succ]; have := Nat.pow_pos (a := 2) (n := b.deg * (n + 2)) (by omega); omega
    exact natToWord_length_le_of_lt_two_pow _ _ hlt
  have hw1 : w1.length ≤ 2 * n + 2 := by
    simp only [w1, pairWord_length, natToWord_one, List.length_singleton]; omega
  have hw2 : w2.length ≤ 2 * b.coeff + 2 + b.deg * (n + 2) := by
    simp only [w2, pairWord_length]; omega
  have hw2c : w2.length + 2 ≤ 2 * (b.coeff + b.deg + 4) * (n + 1) := by nlinarith
  have hsq2 : (w2.length + 2) * (w2.length + 2) ≤
      4 * (b.coeff + b.deg + 4) * (b.coeff + b.deg + 4) * (n + 1) ^ 2 := by
    calc (w2.length + 2) * (w2.length + 2)
        ≤ (2 * (b.coeff + b.deg + 4) * (n + 1)) * (2 * (b.coeff + b.deg + 4) * (n + 1)) :=
          Nat.mul_le_mul hw2c hw2c
      _ = 4 * (b.coeff + b.deg + 4) * (b.coeff + b.deg + 4) * (n + 1) ^ 2 := by ring
  have hsq1 : (w1.length + 2) * (w1.length + 2) ≤ 16 * (n + 1) ^ 2 := by
    have : w1.length + 2 ≤ 4 * (n + 1) := by omega
    calc (w1.length + 2) * (w1.length + 2) ≤ (4 * (n + 1)) * (4 * (n + 1)) := Nat.mul_le_mul this this
      _ = 16 * (n + 1) ^ 2 := by ring
  have haddF : BShift.eval n +
      (4 * (b.coeff + b.deg + 5) * (b.coeff + b.deg + 5) + 60) * (n + 1) ^ 2 ≤ BFin.eval n := by
    simpa [BFin, PolyBound.eval] using PolyBound.eval_add_le BShift
      (PolyBound.mk (4 * (b.coeff + b.deg + 5) * (b.coeff + b.deg + 5) + 60) 2) n
  have h1le : 1 ≤ (n + 1) ^ 2 := by nlinarith
  have hlin : n + 1 ≤ (n + 1) ^ 2 := by nlinarith
  nlinarith

/-! ## Section 3: Clocked Adaptive Oracle Machines (`OracleWordProg`) & Complexity Classes -/

/-- Concrete adaptive oracle word machine: executes `queryBound.eval |x|` adaptive oracle
rounds using `WordProg` subroutines, with every step and query length explicitly charged. -/
structure OracleWordProg where
  -- Maps input `x` to the initial state word `state₀`.
  initProg : WordProg
  -- Maps `pairWord x state` to the next oracle query word `q`.
  queryProg : WordProg
  -- Maps `pairWord x (pairWord state [ans])` to the next state word `state'`.
  stepProg : WordProg
  -- Maps `pairWord x state` to the final output word (head bit is the decision).
  outProg : WordProg
  -- Polynomial bound on the number of adaptive oracle queries as a function of `|x|`.
  queryBound : PolyBound
  deriving DecidableEq, Repr

/-- Bijective Gödel encoding `OracleWordProg → Nat`. -/
def encodeOracleWordProg (M : OracleWordProg) : Nat :=
  Nat.pair (encodeWordProg M.initProg)
    (Nat.pair (encodeWordProg M.queryProg)
      (Nat.pair (encodeWordProg M.stepProg)
        (Nat.pair (encodeWordProg M.outProg) (encodePolyBound M.queryBound))))

/-- Bijective Gödel decoding `Nat → OracleWordProg`. -/
def decodeOracleWordProg (n : Nat) : OracleWordProg :=
  let p1 := Nat.unpair n
  let p2 := Nat.unpair p1.2
  let p3 := Nat.unpair p2.2
  let p4 := Nat.unpair p3.2
  ⟨decodeWordProg p1.1, decodeWordProg p2.1, decodeWordProg p3.1,
    decodeWordProg p4.1, decodePolyBound p4.2⟩

/-- Left inverse law for `OracleWordProg` coding. -/
@[simp] theorem decodeOracleWordProg_encodeOracleWordProg (M : OracleWordProg) :
    decodeOracleWordProg (encodeOracleWordProg M) = M := by
  cases M; simp [encodeOracleWordProg, decodeOracleWordProg]

/-- Right inverse law for `OracleWordProg` coding. -/
@[simp] theorem encodeOracleWordProg_decodeOracleWordProg (n : Nat) :
    encodeOracleWordProg (decodeOracleWordProg n) = n := by
  simp [encodeOracleWordProg, decodeOracleWordProg]

/-- Adaptive oracle execution loop returning `(finalState, totalSteps, queryList)`. -/
def oracleLoopRun (M : OracleWordProg) (O : Lang) (x : Word) :
    Nat → Word → Nat → Option (Word × Nat × List Word)
  | 0, st, _ => some (st, 0, [])
  | k + 1, st, fuel =>
      match evalWordProg M.queryProg (pairWord x st) fuel with
      | none => none
      | some (q, cq) =>
          let ans := O q
          match evalWordProg M.stepProg (pairWord x (pairWord st [ans])) (fuel - cq - 1) with
          | none => none
          | some (st', cs) =>
              if cq + 1 + cs ≤ fuel then
                match oracleLoopRun M O x k st' (fuel - (cq + 1 + cs)) with
                | none => none
                | some (stF, cRest, qs) =>
                    if cq + 1 + cs + cRest ≤ fuel then
                      some (stF, cq + 1 + cs + cRest, q :: qs)
                    else none
              else none

/-- Full fueled execution of `OracleWordProg` returning `(decision, totalSteps, queryTranscript)`. -/
def OracleWordProg.runTrace (M : OracleWordProg) (O : Lang) (x : Word) (fuel : Nat) :
    Option (Bool × Nat × List Word) :=
  match evalWordProg M.initProg x fuel with
  | none => none
  | some (st0, c0) =>
      match oracleLoopRun M O x (M.queryBound.eval x.length) st0 (fuel - c0) with
      | none => none
      | some (stF, cLoop, qs) =>
          if c0 + cLoop ≤ fuel then
            match evalWordProg M.outProg (pairWord x stF) (fuel - (c0 + cLoop)) with
            | none => none
            | some (out, cOut) =>
                if c0 + cLoop + cOut ≤ fuel then
                  some (out.headD false, c0 + cLoop + cOut, qs)
                else none
          else none

/-- Decision-only fueled execution of `OracleWordProg`. -/
def OracleWordProg.run (M : OracleWordProg) (O : Lang) (x : Word) (fuel : Nat) : Option Bool :=
  (M.runTrace O x fuel).map fun r => r.1

/-- Loop invariants: step bound, query-length bound (`q.length ≤ fuel`), and fuel monotonicity. -/
theorem oracleLoopRun_invariants (M : OracleWordProg) (O : Lang) (x : Word) :
    ∀ (k : Nat) (st stF : Word) (fuel steps : Nat) (qs : List Word),
      oracleLoopRun M O x k st fuel = some (stF, steps, qs) →
      steps ≤ fuel ∧ (∀ q ∈ qs, q.length ≤ steps) ∧
        (∀ fuel', fuel ≤ fuel' → oracleLoopRun M O x k st fuel' = some (stF, steps, qs)) := by
  intro k
  induction k with
  | zero =>
      intro st stF fuel steps qs h
      simp only [oracleLoopRun, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      exact ⟨Nat.zero_le _, by simp, fun _ _ => rfl⟩
  | succ k ih =>
      intro st stF fuel steps qs h
      simp only [oracleLoopRun] at h
      cases hq : evalWordProg M.queryProg (pairWord x st) fuel with
      | none => rw [hq] at h; cases h
      | some rq =>
          rcases rq with ⟨q, cq⟩
          rw [hq] at h; dsimp only at h
          have hqLen : q.length ≤ cq := evalWordProg_out_length_le hq
          cases hs : evalWordProg M.stepProg (pairWord x (pairWord st [O q])) (fuel - cq - 1) with
          | none => rw [hs] at h; cases h
          | some rs =>
              rcases rs with ⟨st', cs⟩
              rw [hs] at h; dsimp only at h
              split_ifs at h with h1
              · cases hr : oracleLoopRun M O x k st' (fuel - (cq + 1 + cs)) with
                | none => rw [hr] at h; cases h
                | some rr =>
                    rcases rr with ⟨sf, cr, qsr⟩
                    rw [hr] at h; dsimp only at h
                    split_ifs at h with h2
                    · injection h with hEq
                      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                      have ihr := ih st' sf (fuel - (cq + 1 + cs)) cr qsr hr
                      refine ⟨h2, ?_, fun fuel' hff => ?_⟩
                      · intro u hu
                        rcases List.mem_cons.mp hu with rfl | hu'
                        · omega
                        · have := ihr.2.1 u hu'; omega
                      · simp only [oracleLoopRun]
                        rw [evalWordProg_mono hq hff]; dsimp only
                        rw [evalWordProg_mono hs (by omega)]; dsimp only
                        have h1' : cq + 1 + cs ≤ fuel' := by omega
                        simp only [h1', ↓reduceIte]
                        rw [ihr.2.2 (fuel' - (cq + 1 + cs)) (by omega)]; dsimp only
                        have h2' : cq + 1 + cs + cr ≤ fuel' := by omega
                        simp [h2']

/-- Exact query-length bound for `OracleWordProg.runTrace`: every query issued within
`fuel` steps has length at most `steps ≤ fuel`. -/
theorem oracleWordProg_query_length_le {M : OracleWordProg} {O : Lang} {x : Word}
    {fuel steps : Nat} {b : Bool} {qs : List Word}
    (h : M.runTrace O x fuel = some (b, steps, qs)) :
    steps ≤ fuel ∧ ∀ q ∈ qs, q.length ≤ steps := by
  unfold OracleWordProg.runTrace at h
  cases h0 : evalWordProg M.initProg x fuel with
  | none => rw [h0] at h; cases h
  | some r0 =>
      rcases r0 with ⟨st0, c0⟩
      rw [h0] at h; dsimp only at h
      cases hl : oracleLoopRun M O x (M.queryBound.eval x.length) st0 (fuel - c0) with
      | none => rw [hl] at h; cases h
      | some rl =>
          rcases rl with ⟨stF, cL, qsl⟩
          rw [hl] at h; dsimp only at h
          have ihl := oracleLoopRun_invariants M O x _ st0 stF (fuel - c0) cL qsl hl
          split_ifs at h with h1
          · cases ho : evalWordProg M.outProg (pairWord x stF) (fuel - (c0 + cL)) with
            | none => rw [ho] at h; cases h
            | some ro =>
                rcases ro with ⟨out, cO⟩
                rw [ho] at h; dsimp only at h
                split_ifs at h with h2
                · injection h with hEq
                  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                  rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                  exact ⟨h2, fun q hq => le_trans (ihl.2.1 q hq) (by omega)⟩

/-- Oracle agreement for `oracleLoopRun`. -/
theorem oracleLoopRun_agree (M : OracleWordProg) (O₁ O₂ : Lang) (x : Word) :
    ∀ (k : Nat) (st stF : Word) (fuel steps : Nat) (qs : List Word),
      oracleLoopRun M O₁ x k st fuel = some (stF, steps, qs) →
      (∀ q ∈ qs, O₁ q = O₂ q) →
      oracleLoopRun M O₂ x k st fuel = some (stF, steps, qs) := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ h _; exact h
  | succ k ih =>
      intro st stF fuel steps qs h hAg
      simp only [oracleLoopRun] at h ⊢
      cases hq : evalWordProg M.queryProg (pairWord x st) fuel with
      | none => rw [hq] at h; cases h
      | some rq =>
          rcases rq with ⟨q, cq⟩
          rw [hq] at h; dsimp only at h
          cases hs : evalWordProg M.stepProg (pairWord x (pairWord st [O₁ q])) (fuel - cq - 1) with
          | none => rw [hs] at h; cases h
          | some rs =>
              rcases rs with ⟨st', cs⟩
              rw [hs] at h; dsimp only at h
              split_ifs at h with h1
              · cases hr : oracleLoopRun M O₁ x k st' (fuel - (cq + 1 + cs)) with
                | none => rw [hr] at h; cases h
                | some rr =>
                    rcases rr with ⟨sf, cr, qsr⟩
                    rw [hr] at h; dsimp only at h
                    split_ifs at h with h2
                    · injection h with hEq
                      rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                      rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                      have hqEq : O₁ q = O₂ q := hAg q (List.mem_cons_self ..)
                      dsimp only; rw [← hqEq, hs]; dsimp only
                      simp only [h1, ↓reduceIte]
                      rw [ih st' sf _ cr qsr hr (fun u hu => hAg u (List.mem_cons_of_mem q hu))]
                      dsimp only; simp [h2]

/-- Oracle agreement for `OracleWordProg.runTrace`: agreeing on all queried strings
preserves the exact run trace. -/
theorem oracleWordProg_runTrace_agree {M : OracleWordProg} {O₁ O₂ : Lang} {x : Word}
    {fuel steps : Nat} {b : Bool} {qs : List Word}
    (h : M.runTrace O₁ x fuel = some (b, steps, qs))
    (hAg : ∀ q ∈ qs, O₁ q = O₂ q) :
    M.runTrace O₂ x fuel = some (b, steps, qs) := by
  unfold OracleWordProg.runTrace at h ⊢
  cases h0 : evalWordProg M.initProg x fuel with
  | none => rw [h0] at h; cases h
  | some r0 =>
      rcases r0 with ⟨st0, c0⟩
      rw [h0] at h; dsimp only at h
      cases hl : oracleLoopRun M O₁ x (M.queryBound.eval x.length) st0 (fuel - c0) with
      | none => rw [hl] at h; cases h
      | some rl =>
          rcases rl with ⟨stF, cL, qsl⟩
          rw [hl] at h; dsimp only at h
          split_ifs at h with h1
          · cases ho : evalWordProg M.outProg (pairWord x stF) (fuel - (c0 + cL)) with
            | none => rw [ho] at h; cases h
            | some ro =>
                rcases ro with ⟨out, cO⟩
                rw [ho] at h; dsimp only at h
                split_ifs at h with h2
                · injection h with hEq
                  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                  rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                  dsimp only
                  rw [oracleLoopRun_agree M O₁ O₂ x _ st0 stF _ cL qsl hl hAg]; dsimp only
                  simp only [h1, ↓reduceIte, ho, h2]

/-- Compiles an adaptive `OracleWordProg` `M` together with a context-aware `WordProg`
oracle simulator `Q` (receiving `pairWord x q`) into a pure `WordProg` using `WordProg.loop`. -/
def compileOracleWithProg (M : OracleWordProg) (Q : WordProg) : WordProg :=
  let getXS : WordProg := .snd
  let getX : WordProg := .comp .snd .fst
  let getSt : WordProg := .comp .snd .snd
  let runQ : WordProg := .comp getXS M.queryProg
  let runAns : WordProg := .comp (.pair getX runQ) Q
  let nextSt : WordProg := .comp (.pair getX (.pair getSt runAns)) M.stepProg
  let body : WordProg := .pair getX nextSt
  let initLoopInput : WordProg :=
    .pair (.comp .lenBin (polyEvalProg M.queryBound)) (.pair .id M.initProg)
  .comp (.comp initLoopInput (.loop body)) M.outProg

/-- Exact correctness and polynomial step-bound theorem for `compileOracleWithProg`. -/
theorem compileOracleWithProg_spec (M : OracleWordProg) (Q : WordProg) :
    ∃ cPoly : PolyBound,
      ∀ (O : Lang) (x : Word) (fM fQ steps : Nat) (b : Bool) (qs : List Word),
        M.runTrace O x fM = some (b, steps, qs) →
        (∀ q ∈ qs, ∃ cq, cq ≤ fQ ∧
          evalWordProg Q (pairWord x q) cq = some ([O q], cq)) →
        ∃ c, c ≤ cPoly.eval x.length +
            (M.queryBound.eval x.length + 1) *
              (fQ + 30 * fM + 50 * x.length + 16 * M.queryBound.eval x.length + 120) +
            30 * fM + 50 * x.length + 120 ∧
          (compileOracleWithProg M Q).runBool x c = some b := by
  obtain ⟨Bq, hBq⟩ := polyEvalProg_spec M.queryBound
  refine ⟨Bq, fun O x fM fQ steps b qs hM hQ => ?_⟩
  unfold OracleWordProg.runTrace at hM
  cases h0 : evalWordProg M.initProg x fM with
  | none => rw [h0] at hM; cases hM
  | some r0 =>
      rcases r0 with ⟨st0, c0⟩
      rw [h0] at hM; dsimp only at hM
      have hc0 : c0 ≤ fM := evalWordProg_steps_le h0
      have hst0L : st0.length ≤ c0 := evalWordProg_out_length_le h0
      cases hl : oracleLoopRun M O x (M.queryBound.eval x.length) st0 (fM - c0) with
      | none => rw [hl] at hM; cases hM
      | some rl =>
          rcases rl with ⟨stF, cL, qsl⟩
          rw [hl] at hM; dsimp only at hM
          split_ifs at hM with h1
          · cases ho : evalWordProg M.outProg (pairWord x stF) (fM - (c0 + cL)) with
            | none => rw [ho] at hM; cases hM
            | some ro =>
                rcases ro with ⟨out, cO⟩
                rw [ho] at hM; dsimp only at hM
                split_ifs at hM with h2
                · injection hM with hEq
                  rcases Prod.mk.inj hEq with ⟨rfl, hEq2⟩
                  rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                  have hcO : cO ≤ fM - (c0 + cL) := evalWordProg_steps_le ho
                  let getXS : WordProg := .snd
                  let getX : WordProg := .comp .snd .fst
                  let getSt : WordProg := .comp .snd .snd
                  let runQ : WordProg := .comp getXS M.queryProg
                  let runAns : WordProg := .comp (.pair getX runQ) Q
                  let nextSt : WordProg := .comp (.pair getX (.pair getSt runAns)) M.stepProg
                  let body : WordProg := .pair getX nextSt
                  have hLoopSim : ∀ (k idx remF cLk : Nat) (st stFk : Word) (qsk : List Word),
                      remF ≤ fM → st.length ≤ fM →
                      oracleLoopRun M O x k st remF = some (stFk, cLk, qsk) →
                      (∀ q ∈ qsk, ∃ cq, cq ≤ fQ ∧
                        evalWordProg Q (pairWord x q) cq = some ([O q], cq)) →
                      ∃ cSim,
                        cSim ≤ k * (fQ + 30 * fM + 50 * x.length + 16 * (idx + k) + 120) ∧
                        evalLoop body idx k (pairWord x st) cSim =
                          some (pairWord x stFk, cSim) := by
                    intro k
                    induction k with
                    | zero =>
                        intro idx remF cLk st stFk qsk _ _ hlk _
                        simp only [oracleLoopRun, Option.some.injEq, Prod.mk.injEq] at hlk
                        rcases hlk with ⟨rfl, rfl, rfl⟩
                        exact ⟨0, Nat.zero_le _, by simp [evalLoop]⟩
                    | succ k ih =>
                        intro idx remF cLk st stFk qsk hremF hstL hlk hQk
                        simp only [oracleLoopRun] at hlk
                        cases hq' : evalWordProg M.queryProg (pairWord x st) remF with
                        | none => rw [hq'] at hlk; cases hlk
                        | some rq =>
                            rcases rq with ⟨q, cq⟩
                            rw [hq'] at hlk; dsimp only at hlk
                            have hcq : cq ≤ remF := evalWordProg_steps_le hq'
                            have hqL : q.length ≤ cq := evalWordProg_out_length_le hq'
                            cases hs' : evalWordProg M.stepProg
                                (pairWord x (pairWord st [O q])) (remF - cq - 1) with
                            | none => rw [hs'] at hlk; cases hlk
                            | some rs =>
                                rcases rs with ⟨st', cs⟩
                                rw [hs'] at hlk; dsimp only at hlk
                                have hcs : cs ≤ remF - cq - 1 := evalWordProg_steps_le hs'
                                have hst'L : st'.length ≤ cs := evalWordProg_out_length_le hs'
                                split_ifs at hlk with h1k
                                · cases hrk : oracleLoopRun M O x k st' (remF - (cq + 1 + cs)) with
                                  | none => rw [hrk] at hlk; cases hlk
                                  | some rrk =>
                                      rcases rrk with ⟨sf, cr, qsr⟩
                                      rw [hrk] at hlk; dsimp only at hlk
                                      split_ifs at hlk with h2k
                                      · injection hlk with hEqk
                                        rcases Prod.mk.inj hEqk with ⟨rfl, hEq2k⟩
                                        rcases Prod.mk.inj hEq2k with ⟨rfl, rfl⟩
                                        obtain ⟨cAns, hcAns, hEAns⟩ := hQk q (List.mem_cons_self ..)
                                        set xs := pairWord x st
                                        set inp := pairWord (natToWord idx) xs
                                        have h_getXS : evalWordProg getXS inp (inp.length + 1) =
                                            some (xs, inp.length + 1) := by
                                          simp [getXS, evalWordProg, chargeOut, inp]
                                        have h_fstXS : evalWordProg .fst xs (xs.length + 1) =
                                            some (x, xs.length + 1) := by
                                          simp [evalWordProg, chargeOut, xs]
                                        have h_sndXS : evalWordProg .snd xs (xs.length + 1) =
                                            some (st, xs.length + 1) := by
                                          simp [evalWordProg, chargeOut, xs]
                                        have h_getX := evalWordProg_comp h_getXS h_fstXS (le_refl _)
                                        have h_getSt := evalWordProg_comp h_getXS h_sndXS (le_refl _)
                                        have h_runQ :=
                                          evalWordProg_comp h_getXS (evalWordProg_tight hq') (le_refl _)
                                        have h_pairXQ := evalWordProg_pair h_getX h_runQ (le_refl _)
                                        have h_runAns := evalWordProg_comp h_pairXQ hEAns (le_refl _)
                                        have h_pairStAns :=
                                          evalWordProg_pair h_getSt h_runAns (le_refl _)
                                        have h_pairXStAns :=
                                          evalWordProg_pair h_getX h_pairStAns (le_refl _)
                                        have h_nextSt :=
                                          evalWordProg_comp h_pairXStAns (evalWordProg_tight hs') (le_refl _)
                                        have h_body := evalWordProg_pair h_getX h_nextSt (le_refl _)
                                        obtain ⟨cRest, hcRest, hERest⟩ := ih (idx + 1)
                                          (remF - (cq + 1 + cs)) cr st' sf qsr
                                          (by omega) (by omega) hrk
                                          (fun u hu => hQk u (List.mem_cons_of_mem q hu))
                                        set cB := (inp.length + 1 + (xs.length + 1) + 1) +
                                          ((inp.length + 1 + (xs.length + 1) + 1) +
                                            ((inp.length + 1 + (xs.length + 1) + 1) +
                                              (((inp.length + 1 + (xs.length + 1) + 1) +
                                                (inp.length + 1 + cq + 1) +
                                                (pairWord x q).length + 1) + cAns + 1) +
                                              (pairWord st [O q]).length + 1) +
                                            (pairWord x (pairWord st [O q])).length + 1 + cs + 1) +
                                          (pairWord x st').length + 1
                                        have hStep : evalLoop body idx (k + 1) xs (cB + cRest + 1) =
                                            some (pairWord x sf, cB + cRest + 1) := by
                                          simp only [evalLoop]
                                          rw [evalWordProg_of_steps_le h_body (by omega)]; dsimp only
                                          have hsub : cB + cRest - cB = cRest := by omega
                                          rw [hsub, hERest]; dsimp only; simp
                                        refine ⟨cB + cRest + 1, ?_, hStep⟩
                                        have hidxL : (natToWord idx).length ≤ idx :=
                                          natToWord_length_le_self idx
                                        have hxsL : xs.length = 2 * x.length + 1 + st.length := by
                                          simp [xs]
                                        have hinpL : inp.length ≤ 2 * idx + 1 + xs.length := by
                                          simp only [inp, pairWord_length]; omega
                                        have hxqL : (pairWord x q).length = 2 * x.length + 1 + q.length := by
                                          simp
                                        have hstAL : (pairWord st [O q]).length = 2 * st.length + 2 := by
                                          simp
                                        have hxstAL : (pairWord x (pairWord st [O q])).length =
                                            2 * x.length + 1 + (2 * st.length + 2) := by simp
                                        have hxst'L : (pairWord x st').length = 2 * x.length + 1 + st'.length := by
                                          simp
                                        have hcB_bound : cB + 1 ≤
                                            fQ + 30 * fM + 50 * x.length + 16 * (idx + (k + 1)) + 120 := by
                                          omega
                                        have hidxEq : idx + 1 + k = idx + (k + 1) := by omega
                                        rw [hidxEq] at hcRest
                                        have hmul : (k + 1) * (fQ + 30 * fM + 50 * x.length +
                                            16 * (idx + (k + 1)) + 120) =
                                            (fQ + 30 * fM + 50 * x.length + 16 * (idx + (k + 1)) + 120) +
                                            k * (fQ + 30 * fM + 50 * x.length + 16 * (idx + (k + 1)) + 120) := by
                                          ring
                                        omega
                  set K := M.queryBound.eval x.length
                  obtain ⟨cK, hcK, hEK⟩ := hBq x.length
                  have hLenB : evalWordProg .lenBin x (x.length + 1) =
                      some (natToWord x.length, x.length + 1) := by
                    simp [evalWordProg, chargeOut]
                  have hGetK := evalWordProg_comp hLenB hEK (le_refl _)
                  have hIdX : evalWordProg .id x (x.length + 1) = some (x, x.length + 1) := by
                    simp [evalWordProg, chargeOut]
                  have hPairInit := evalWordProg_pair hIdX (evalWordProg_tight h0) (le_refl _)
                  have hInitLoop := evalWordProg_pair hGetK hPairInit (le_refl _)
                  obtain ⟨cSim, hcSim, hESim⟩ := hLoopSim K 0 (fM - c0) cL st0 stF qsl
                    (by omega) (by omega) hl hQ
                  have hLoopProg : ∃ cLp,
                      cLp ≤ cSim + 2 * x.length + fM + 5 ∧
                      evalWordProg (.loop body) (pairWord (natToWord K) (pairWord x st0)) cLp =
                        some (pairWord x stF, cLp) := by
                    by_cases hK0 : K = 0
                    · rw [hK0] at hl ⊢
                      simp only [oracleLoopRun, Option.some.injEq, Prod.mk.injEq] at hl
                      rcases hl with ⟨rfl, rfl, rfl⟩
                      refine ⟨(pairWord x st0).length + 1, by simp only [pairWord_length]; omega, ?_⟩
                      simp [evalWordProg, chargeOut, wordToNat]
                    · refine ⟨cSim + 1, by omega, ?_⟩
                      simp only [evalWordProg, unpairWord_pairWord, wordToNat_natToWord, hK0, ↓reduceIte]
                      rw [hESim]; simp
                  obtain ⟨cLp, hcLp, hELp⟩ := hLoopProg
                  have hComp1 := evalWordProg_comp hInitLoop hELp (le_refl _)
                  have hComp2 := evalWordProg_comp hComp1 (evalWordProg_tight ho) (le_refl _)
                  refine ⟨_, ?_, by unfold WordProg.runBool compileOracleWithProg; rw [hComp2]; rfl⟩
                  have hKL : (natToWord (M.queryBound.eval x.length)).length ≤ K :=
                    natToWord_length_le_self K
                  have h1m : (K + 1) * (fQ + 30 * fM + 50 * x.length + 16 * K + 120) =
                      K * (fQ + 30 * fM + 50 * x.length + 16 * K + 120) +
                      (fQ + 30 * fM + 50 * x.length + 16 * K + 120) := by ring
                  have hzero : 0 + K = K := Nat.zero_add K
                  rw [hzero] at hcSim
                  simp only [pairWord_length]
                  omega

/-- Packaged polynomial upper bound for `compileOracleWithProg_spec`. -/
theorem compileOracleWithProg_polyBound (M : OracleWordProg) (Q : WordProg)
    (bM bQ : PolyBound) :
    ∃ bTot : PolyBound,
      ∀ (O : Lang) (x : Word) (steps : Nat) (b : Bool) (qs : List Word),
        M.runTrace O x (bM.eval x.length) = some (b, steps, qs) →
        (∀ q ∈ qs, ∃ cq, cq ≤ bQ.eval x.length ∧
          evalWordProg Q (pairWord x q) cq = some ([O q], cq)) →
        (compileOracleWithProg M Q).runBool x (bTot.eval x.length) = some b := by
  obtain ⟨cPoly, hComp⟩ := compileOracleWithProg_spec M Q
  let p16 : PolyBound := PolyBound.add (PolyBound.mul (PolyBound.const 16) M.queryBound) (PolyBound.const 120)
  let p50 : PolyBound := PolyBound.add (PolyBound.mk 50 1) p16
  let p30 : PolyBound := PolyBound.add (PolyBound.mul (PolyBound.const 30) bM) p50
  let perStep : PolyBound := PolyBound.add bQ p30
  let t50 : PolyBound := PolyBound.add (PolyBound.mk 50 1) (PolyBound.const 120)
  let t30 : PolyBound := PolyBound.add (PolyBound.mul (PolyBound.const 30) bM) t50
  let tMul : PolyBound := PolyBound.mul (PolyBound.add M.queryBound (PolyBound.const 1)) perStep
  let tMid : PolyBound := PolyBound.add tMul t30
  let bTot : PolyBound := PolyBound.add cPoly tMid
  refine ⟨bTot, fun O x steps b qs hM hQ => ?_⟩
  obtain ⟨c, hc, hRun⟩ := hComp O x (bM.eval x.length) (bQ.eval x.length) steps b qs hM hQ
  apply WordProg.runBool_mono hRun
  have hP1 := PolyBound.eval_add_le (PolyBound.mul (PolyBound.const 16) M.queryBound)
    (PolyBound.const 120) x.length
  have hP2 := PolyBound.eval_add_le (PolyBound.mk 50 1) p16 x.length
  have hP3 := PolyBound.eval_add_le (PolyBound.mul (PolyBound.const 30) bM) p50 x.length
  have hP4 := PolyBound.eval_add_le bQ p30 x.length
  have h50x : (PolyBound.mk 50 1).eval x.length = 50 * (x.length + 1) := by simp [PolyBound.eval]
  have hPer : bQ.eval x.length + 30 * bM.eval x.length + 50 * x.length +
      16 * M.queryBound.eval x.length + 120 ≤ perStep.eval x.length := by
    simp only [perStep, p30, p50, p16, PolyBound.eval_mul, PolyBound.eval_const, h50x] at hP1 hP2 hP3 hP4 ⊢
    omega
  have hK1 := PolyBound.eval_add_le M.queryBound (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hK1
  have hMul : (M.queryBound.eval x.length + 1) *
      (bQ.eval x.length + 30 * bM.eval x.length + 50 * x.length +
        16 * M.queryBound.eval x.length + 120) ≤ tMul.eval x.length := by
    simp only [tMul, PolyBound.eval_mul]; exact Nat.mul_le_mul hK1 hPer
  have hTail1 := PolyBound.eval_add_le (PolyBound.mk 50 1) (PolyBound.const 120) x.length
  have hTail2 := PolyBound.eval_add_le (PolyBound.mul (PolyBound.const 30) bM) t50 x.length
  have hT1 := PolyBound.eval_add_le tMul t30 x.length
  have hT2 := PolyBound.eval_add_le cPoly tMid x.length
  simp only [bTot, tMid, t30, t50, PolyBound.eval_mul, PolyBound.eval_const, h50x]
    at hTail1 hTail2 hT1 hT2 ⊢
  omega

/-! ### Complexity Classes (`InP`, `InNP`, `InE`, `InEXP`) and Polynomial Reducibilities -/

/-- Polynomial-time decidable languages (`P`): decided by a concrete `WordProg` within a
polynomial step bound `b.eval |x|`. -/
def InP (L : Lang) : Prop :=
  ∃ (P : WordProg) (b : PolyBound), ∀ x : Word, P.runBool x (b.eval x.length) = some (L x)

/-- Nondeterministic polynomial-time languages (`NP`): verified by a concrete `WordProg`
on `(x, w)` for witnesses `w` of polynomial length `|w| ≤ wLen.eval |x|`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (b wLen : PolyBound),
    (∀ x w : Word, w.length ≤ wLen.eval x.length →
      ∃ ans : Bool, V.runBool (pairWord x w) (b.eval x.length) = some ans) ∧
    (∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ wLen.eval x.length ∧
        V.runBool (pairWord x w) (b.eval x.length) = some true)

/-- Linear-exponent deterministic time (`E = DTIME(2^{O(n)})`). -/
def InE (L : Lang) : Prop :=
  ∃ (P : WordProg) (c : Nat), ∀ x : Word, P.runBool x (2 ^ (c * (x.length + 1))) = some (L x)

/-- Polynomial-exponent deterministic time (`EXP = DTIME(2^{poly(n)})`). -/
def InEXP (L : Lang) : Prop :=
  ∃ (P : WordProg) (b : PolyBound), ∀ x : Word, P.runBool x (2 ^ (b.eval x.length)) = some (L x)

/-- Polynomial-time many-one reducibility (`A ≤_m^p B`): computed by a concrete `WordProg`
transducer halting within `b.eval |x|` steps. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ (f : WordProg) (b : PolyBound), ∀ x : Word,
    ∃ (y : Word) (steps : Nat),
      evalWordProg f x (b.eval x.length) = some (y, steps) ∧ A x = B y

/-- Polynomial-time Turing reducibility (`A ≤_T^p B`): decided by a concrete adaptive
`OracleWordProg` halting within `b.eval |x|` total charged steps. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ (M : OracleWordProg) (b : PolyBound), ∀ x : Word,
    M.run B x (b.eval x.length) = some (A x)

/-- Basic inclusion `P ⊆ NP`: ignore the witness and run the `P` decider. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨P, b, hP⟩
  refine ⟨.comp .fst P, PolyBound.add b (PolyBound.mk 4 1), PolyBound.const 0, ?_, ?_⟩
  · intro x w hw
    have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (by simpa using hw))
    subst hw0
    have hPx := hP x
    unfold WordProg.runBool at hPx
    cases he : evalWordProg P x (b.eval x.length) with
    | none => rw [he] at hPx; cases hPx
    | some r =>
        rcases r with ⟨out, c⟩
        rw [he] at hPx
        have hc : c ≤ b.eval x.length := evalWordProg_steps_le he
        have hfst : evalWordProg .fst (pairWord x []) ((pairWord x []).length + 1) =
            some (x, (pairWord x []).length + 1) := by
          simp [evalWordProg, chargeOut]
        have hcmp := evalWordProg_comp hfst (evalWordProg_tight he) (le_refl _)
        have hadd := PolyBound.eval_add_le b (PolyBound.mk 4 1) x.length
        simp only [PolyBound.eval_mk_one] at hadd
        have hle : (pairWord x []).length + 1 + c + 1 ≤
            (PolyBound.add b (PolyBound.mk 4 1)).eval x.length := by
          simp only [pairWord_length, List.length_nil]; omega
        refine ⟨out.headD false, ?_⟩
        unfold WordProg.runBool; rw [evalWordProg_mono hcmp hle]; rfl
  · intro x
    have hPx := hP x
    unfold WordProg.runBool at hPx
    cases he : evalWordProg P x (b.eval x.length) with
    | none => rw [he] at hPx; cases hPx
    | some r =>
        rcases r with ⟨out, c⟩
        rw [he] at hPx; injection hPx with hOut; dsimp only at hOut
        have hc : c ≤ b.eval x.length := evalWordProg_steps_le he
        have hEval : ∀ w : Word, w.length ≤ 0 →
            (WordProg.comp .fst P).runBool (pairWord x w)
              ((PolyBound.add b (PolyBound.mk 4 1)).eval x.length) = some (L x) := by
          intro w hw
          have hw0 : w = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hw)
          subst hw0
          have hfst : evalWordProg .fst (pairWord x []) ((pairWord x []).length + 1) =
              some (x, (pairWord x []).length + 1) := by
            simp [evalWordProg, chargeOut]
          have hcmp := evalWordProg_comp hfst (evalWordProg_tight he) (le_refl _)
          have hadd := PolyBound.eval_add_le b (PolyBound.mk 4 1) x.length
          simp only [PolyBound.eval_mk_one] at hadd
          have hle : (pairWord x []).length + 1 + c + 1 ≤
              (PolyBound.add b (PolyBound.mk 4 1)).eval x.length := by
            simp only [pairWord_length, List.length_nil]; omega
          unfold WordProg.runBool; rw [evalWordProg_mono hcmp hle]; exact congrArg some hOut
        constructor
        · intro hLx; exact ⟨[], by simp, by simpa [hLx] using hEval [] (by simp)⟩
        · rintro ⟨w, hw, hV⟩
          have hw0 : w.length ≤ 0 := by simpa using hw
          rw [hEval w hw0] at hV; injection hV

/-- Basic inclusion `P ⊆ E`: every polynomial bound is dominated by `2 ^ (c * (n + 1))`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨P, b, hP⟩
  refine ⟨P, b.coeff + b.deg + 1, fun x => ?_⟩
  have hle : b.eval x.length ≤ 2 ^ ((b.coeff + b.deg + 1) * (x.length + 1)) := by
    simp only [PolyBound.eval]
    have h1 : b.coeff ≤ 2 ^ (b.coeff * (x.length + 1)) :=
      le_trans (Nat.le_of_lt (lt_two_pow_self b.coeff))
        (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right _ (by omega)))
    have h2 : (x.length + 1) ^ b.deg ≤ 2 ^ (b.deg * (x.length + 1)) := by
      calc (x.length + 1) ^ b.deg
          ≤ (2 ^ (x.length + 1)) ^ b.deg :=
            Nat.pow_le_pow_left (Nat.le_of_lt (lt_two_pow_self (x.length + 1))) _
        _ = 2 ^ ((x.length + 1) * b.deg) := (Nat.pow_mul 2 _ _).symm
        _ = 2 ^ (b.deg * (x.length + 1)) := by rw [Nat.mul_comm]
    calc b.coeff * (x.length + 1) ^ b.deg
        ≤ 2 ^ (b.coeff * (x.length + 1)) * 2 ^ (b.deg * (x.length + 1)) := Nat.mul_le_mul h1 h2
      _ = 2 ^ (b.coeff * (x.length + 1) + b.deg * (x.length + 1)) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ ((b.coeff + b.deg + 1) * (x.length + 1)) :=
          Nat.pow_le_pow_right (by omega) (by nlinarith)
  exact WordProg.runBool_mono (hP x) hle

/-- Basic inclusion `E ⊆ EXP`. -/
theorem inE_subset_inEXP {L : Lang} (hL : InE L) : InEXP L := by
  rcases hL with ⟨P, c, hP⟩
  exact ⟨P, PolyBound.mk c 1, fun x => by simpa [PolyBound.eval] using hP x⟩

/-- Basic inclusion `P ⊆ EXP`. -/
theorem inP_subset_inEXP {L : Lang} (hL : InP L) : InEXP L :=
  inE_subset_inEXP (inP_subset_inE hL)

/-- `InP` is closed under Boolean complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (compLang L) := by
  rcases hL with ⟨P, b, hP⟩
  refine ⟨.comp P .boolNot, PolyBound.add b (PolyBound.const 4), fun x => ?_⟩
  have hPx := hP x
  unfold WordProg.runBool at hPx ⊢
  cases he : evalWordProg P x (b.eval x.length) with
  | none => rw [he] at hPx; cases hPx
  | some r =>
      rcases r with ⟨out, c⟩
      rw [he] at hPx; injection hPx with hOut; dsimp only at hOut
      have hc : c ≤ b.eval x.length := evalWordProg_steps_le he
      have hnot : evalWordProg .boolNot out 2 = some ([!(out.headD false)], 2) := by
        simp [evalWordProg, chargeOut]
      have hcmp := evalWordProg_comp (evalWordProg_tight he) hnot (le_refl _)
      have hadd := PolyBound.eval_add_le b (PolyBound.const 4) x.length
      simp only [PolyBound.eval_const] at hadd
      rw [evalWordProg_mono hcmp (by omega)]
      simp only [Option.map_some, List.headD_cons, compLang, hOut]

/-- `InP` is closed under intersection. -/
theorem inP_inter {A B : Lang} (hA : InP A) (hB : InP B) : InP (fun x => A x && B x) := by
  rcases hA with ⟨PA, bA, hPA⟩
  rcases hB with ⟨PB, bB, hPB⟩
  let PA1 : WordProg := .comp (.comp PA .boolNot) .boolNot
  let PB1 : WordProg := .comp (.comp PB .boolNot) .boolNot
  let PAnd : WordProg := .comp (.pair PA1 PB1) .boolAnd
  let bTot : PolyBound := PolyBound.add (PolyBound.add bA bB) (PolyBound.const 30)
  refine ⟨PAnd, bTot, fun x => ?_⟩
  have hAx := hPA x; have hBx := hPB x
  unfold WordProg.runBool at hAx hBx ⊢
  cases heA : evalWordProg PA x (bA.eval x.length) with
  | none => rw [heA] at hAx; cases hAx
  | some rA =>
      rcases rA with ⟨outA, cA⟩; rw [heA] at hAx; injection hAx with hOA; dsimp only at hOA
      cases heB : evalWordProg PB x (bB.eval x.length) with
      | none => rw [heB] at hBx; cases hBx
      | some rB =>
          rcases rB with ⟨outB, cB⟩; rw [heB] at hBx; injection hBx with hOB; dsimp only at hOB
          have hcA := evalWordProg_steps_le heA; have hcB := evalWordProg_steps_le heB
          have hnA1 : evalWordProg .boolNot outA 2 = some ([!(outA.headD false)], 2) := by
            simp [evalWordProg, chargeOut]
          have hnA2 : evalWordProg .boolNot [!(outA.headD false)] 2 = some ([A x], 2) := by
            rw [hOA]; simp [evalWordProg, chargeOut]
          have hA1 := evalWordProg_comp (evalWordProg_comp (evalWordProg_tight heA) hnA1 (le_refl _))
            hnA2 (le_refl _)
          have hnB1 : evalWordProg .boolNot outB 2 = some ([!(outB.headD false)], 2) := by
            simp [evalWordProg, chargeOut]
          have hnB2 : evalWordProg .boolNot [!(outB.headD false)] 2 = some ([B x], 2) := by
            rw [hOB]; simp [evalWordProg, chargeOut]
          have hB1 := evalWordProg_comp (evalWordProg_comp (evalWordProg_tight heB) hnB1 (le_refl _))
            hnB2 (le_refl _)
          have hPair := evalWordProg_pair hA1 hB1 (le_refl _)
          set pw := pairWord [A x] [B x]
          have hAnd : evalWordProg .boolAnd pw (pw.length + 2) =
              some ([A x && B x], pw.length + 2) := by
            simp [evalWordProg, chargeOut, pw]
          have hFin := evalWordProg_comp hPair hAnd (le_refl _)
          have hpw : pw.length = 4 := by simp [pw]
          have hadd1 := PolyBound.eval_add_le bA bB x.length
          have hadd2 := PolyBound.eval_add_le (PolyBound.add bA bB) (PolyBound.const 30) x.length
          simp only [PolyBound.eval_const] at hadd2
          have hTotLe : (cA + 2 + 1 + 2 + 1) + (cB + 2 + 1 + 2 + 1) + pw.length + 1 + (pw.length + 2) + 1 ≤
              bTot.eval x.length := by
            simp only [bTot]; omega
          rw [evalWordProg_mono hFin hTotLe]; rfl

/-- `InNP` is closed under intersection with any `InP` mask (`A ∈ NP, M ∈ P → A ∩ M ∈ NP`). -/
theorem inNP_inter_inP {A M : Lang} (hA : InNP A) (hM : InP M) : InNP (fun x => A x && M x) := by
  rcases hA with ⟨V, bV, wLen, hVtot, hViff⟩
  rcases hM with ⟨PM, bM, hPM⟩
  let V1 : WordProg := .comp (.comp V .boolNot) .boolNot
  let PM1 : WordProg := .comp (.comp (.comp .fst PM) .boolNot) .boolNot
  let Vnew : WordProg := .comp (.pair V1 PM1) .boolAnd
  let bNew : PolyBound :=
    PolyBound.add (PolyBound.add bV bM)
      (PolyBound.add (PolyBound.mk 4 1) (PolyBound.add wLen (PolyBound.const 40)))
  have hEval : ∀ x w : Word, w.length ≤ wLen.eval x.length →
      ∃ ansV : Bool,
        V.runBool (pairWord x w) (bV.eval x.length) = some ansV ∧
        Vnew.runBool (pairWord x w) (bNew.eval x.length) = some (ansV && M x) := by
    intro x w hw
    obtain ⟨ansV, hV⟩ := hVtot x w hw
    refine ⟨ansV, hV, ?_⟩
    have hMx := hPM x
    unfold WordProg.runBool at hV hMx ⊢
    cases heV : evalWordProg V (pairWord x w) (bV.eval x.length) with
    | none => rw [heV] at hV; cases hV
    | some rV =>
        rcases rV with ⟨outV, cV⟩; rw [heV] at hV; injection hV with hOV; dsimp only at hOV
        cases heM : evalWordProg PM x (bM.eval x.length) with
        | none => rw [heM] at hMx; cases hMx
        | some rM =>
            rcases rM with ⟨outM, cM⟩; rw [heM] at hMx; injection hMx with hOM; dsimp only at hOM
            have hcV := evalWordProg_steps_le heV; have hcM := evalWordProg_steps_le heM
            have hnV1 : evalWordProg .boolNot outV 2 = some ([!(outV.headD false)], 2) := by
              simp [evalWordProg, chargeOut]
            have hnV2 : evalWordProg .boolNot [!(outV.headD false)] 2 = some ([ansV], 2) := by
              rw [hOV]; simp [evalWordProg, chargeOut]
            have hV1 := evalWordProg_comp
              (evalWordProg_comp (evalWordProg_tight heV) hnV1 (le_refl _)) hnV2 (le_refl _)
            have hfst : evalWordProg .fst (pairWord x w) ((pairWord x w).length + 1) =
                some (x, (pairWord x w).length + 1) := by
              simp [evalWordProg, chargeOut]
            have hM0 := evalWordProg_comp hfst (evalWordProg_tight heM) (le_refl _)
            have hnM1 : evalWordProg .boolNot outM 2 = some ([!(outM.headD false)], 2) := by
              simp [evalWordProg, chargeOut]
            have hnM2 : evalWordProg .boolNot [!(outM.headD false)] 2 = some ([M x], 2) := by
              rw [hOM]; simp [evalWordProg, chargeOut]
            have hM1 := evalWordProg_comp (evalWordProg_comp hM0 hnM1 (le_refl _)) hnM2 (le_refl _)
            have hPair := evalWordProg_pair hV1 hM1 (le_refl _)
            set pw := pairWord [ansV] [M x]
            have hAnd : evalWordProg .boolAnd pw (pw.length + 2) =
                some ([ansV && M x], pw.length + 2) := by
              simp [evalWordProg, chargeOut, pw]
            have hFin := evalWordProg_comp hPair hAnd (le_refl _)
            have hpw : pw.length = 4 := by simp [pw]
            have hpwL : (pairWord x w).length = 2 * x.length + 1 + w.length := pairWord_length x w
            have h1 := PolyBound.eval_add_le bV bM x.length
            have h2 := PolyBound.eval_add_le wLen (PolyBound.const 40) x.length
            have h3 := PolyBound.eval_add_le (PolyBound.mk 4 1)
              (PolyBound.add wLen (PolyBound.const 40)) x.length
            have h4 := PolyBound.eval_add_le (PolyBound.add bV bM)
              (PolyBound.add (PolyBound.mk 4 1) (PolyBound.add wLen (PolyBound.const 40))) x.length
            simp only [bNew, PolyBound.eval_mk_one, PolyBound.eval_const]
              at h2 h3 h4 ⊢
            rw [evalWordProg_mono hFin (by omega)]; rfl
  refine ⟨Vnew, bNew, wLen, fun x w hw => ?_, fun x => ?_⟩
  · obtain ⟨ansV, _, hNew⟩ := hEval x w hw; exact ⟨ansV && M x, hNew⟩
  · constructor
    · intro hAM
      have hAx : A x = true := by cases hA1 : A x <;> simp [hA1] at hAM ⊢
      have hMx : M x = true := by cases hM1 : M x <;> simp [hM1] at hAM ⊢
      obtain ⟨w, hw, hVw⟩ := (hViff x).mp hAx
      obtain ⟨ansV, hV1, hNew⟩ := hEval x w hw
      rw [hVw] at hV1; injection hV1 with hAns
      exact ⟨w, hw, by simpa [← hAns, hMx] using hNew⟩
    · rintro ⟨w, hw, hNew⟩
      obtain ⟨ansV, hV1, hNew2⟩ := hEval x w hw
      rw [hNew] at hNew2; injection hNew2 with hEq
      have hAns : ansV = true := by cases ansV <;> simp at hEq; rfl
      have hMx : M x = true := by cases hM1 : M x <;> simp [hAns, hM1] at hEq; rfl
      have hAx : A x = true := (hViff x).mpr ⟨w, hw, by simpa [hAns] using hV1⟩
      simp [hAx, hMx]

/-- Reflexivity of `PolyManyOneRed` (`A ≤_m^p A`). -/
theorem polyManyOneRed_refl (A : Lang) : PolyManyOneRed A A :=
  ⟨.id, PolyBound.lin, fun x => ⟨x, x.length + 1, by simp [evalWordProg, chargeOut], rfl⟩⟩

/-- Transitivity of `PolyManyOneRed` (`A ≤_m^p B ∧ B ≤_m^p C → A ≤_m^p C`). -/
theorem polyManyOneRed_trans {A B C : Lang} (hAB : PolyManyOneRed A B) (hBC : PolyManyOneRed B C) :
    PolyManyOneRed A C := by
  rcases hAB with ⟨f, bf, hf⟩
  rcases hBC with ⟨g, bg, hg⟩
  refine ⟨.comp f g, PolyBound.add bf (PolyBound.add (PolyBound.comp bg bf) (PolyBound.const 2)),
    fun x => ?_⟩
  obtain ⟨y, cf, hEf, hAy⟩ := hf x
  have hcf : cf ≤ bf.eval x.length := evalWordProg_steps_le hEf
  have hyL : y.length ≤ bf.eval x.length := le_trans (evalWordProg_out_length_le hEf) hcf
  obtain ⟨z, cg, hEg, hBz⟩ := hg y
  have hcg : cg ≤ bg.eval y.length := evalWordProg_steps_le hEg
  have hcg2 : cg ≤ (PolyBound.comp bg bf).eval x.length :=
    le_trans (le_trans hcg (bg.eval_mono hyL)) (PolyBound.eval_comp_le bg bf x.length)
  have hcmp := evalWordProg_comp (evalWordProg_tight hEf) (evalWordProg_tight hEg) (le_refl _)
  have hadd1 := PolyBound.eval_add_le (PolyBound.comp bg bf) (PolyBound.const 2) x.length
  have hadd2 := PolyBound.eval_add_le bf
    (PolyBound.add (PolyBound.comp bg bf) (PolyBound.const 2)) x.length
  simp only [PolyBound.eval_const] at hadd1
  exact ⟨z, cf + cg + 1, evalWordProg_mono hcmp (by omega), hAy.trans hBz⟩

/-- Every polynomial many-one reduction induces a 1-query polynomial Turing reduction. -/
theorem polyManyOneRed_implies_polyTuringRed {A B : Lang} (h : PolyManyOneRed A B) :
    PolyTuringRed A B := by
  rcases h with ⟨f, bf, hf⟩
  let M : OracleWordProg :=
    { initProg := .constNil
      queryProg := .comp .fst f
      stepProg := .comp .snd .snd
      outProg := .snd
      queryBound := PolyBound.const 1 }
  refine ⟨M, PolyBound.add bf ((PolyBound.mk 8 1).add (PolyBound.const 20)), fun x => ?_⟩
  obtain ⟨y, cf, hEf, hAy⟩ := hf x
  have hcf : cf ≤ bf.eval x.length := evalWordProg_steps_le hEf
  have hinit : evalWordProg M.initProg x 1 = some ([], 1) := by
    simp [M, evalWordProg, chargeOut]
  have hfst : evalWordProg .fst (pairWord x []) ((pairWord x []).length + 1) =
      some (x, (pairWord x []).length + 1) := by
    simp [evalWordProg, chargeOut]
  have hq := evalWordProg_comp hfst (evalWordProg_tight hEf) (le_refl _)
  set cq := (pairWord x []).length + 1 + cf + 1
  set wStep := pairWord x (pairWord [] [B y])
  have hs1 : evalWordProg .snd wStep (wStep.length + 1) =
      some (pairWord [] [B y], wStep.length + 1) := by
    simp [evalWordProg, chargeOut, wStep]
  have hs2 : evalWordProg .snd (pairWord [] [B y]) ((pairWord [] [B y]).length + 1) =
      some ([B y], (pairWord [] [B y]).length + 1) := by
    simp [evalWordProg, chargeOut]
  have hstep := evalWordProg_comp hs1 hs2 (le_refl _)
  set cs := wStep.length + 1 + ((pairWord [] [B y]).length + 1) + 1
  set wOut := pairWord x [B y]
  have hout : evalWordProg M.outProg wOut (wOut.length + 1) = some ([B y], wOut.length + 1) := by
    simp [M, evalWordProg, chargeOut, wOut]
  set F := (PolyBound.add bf ((PolyBound.mk 8 1).add (PolyBound.const 20))).eval x.length
  have hadd1 := PolyBound.eval_add_le (PolyBound.mk 8 1) (PolyBound.const 20) x.length
  have hadd2 := PolyBound.eval_add_le bf ((PolyBound.mk 8 1).add (PolyBound.const 20)) x.length
  simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at hadd1 hadd2
  have hwL : wStep.length = 2 * x.length + 3 := by simp [wStep]
  have hwO : wOut.length = 2 * x.length + 2 := by simp [wOut]
  have hp0 : (pairWord x []).length = 2 * x.length + 1 := by simp
  have hpB : (pairWord [] [B y]).length = 2 := by simp
  have hF : 1 + (cq + 1 + cs) + (wOut.length + 1) ≤ F := by omega
  unfold OracleWordProg.run OracleWordProg.runTrace
  rw [evalWordProg_mono hinit (by omega)]; dsimp only
  have hqB : M.queryBound.eval x.length = 1 := by simp [M]
  rw [hqB]; simp only [oracleLoopRun]
  rw [evalWordProg_mono hq (by omega)]; dsimp only
  rw [evalWordProg_mono hstep (by omega)]; dsimp only
  have hc1 : cq + 1 + cs ≤ F - 1 := by omega
  simp only [hc1, ↓reduceIte, Nat.add_zero]
  have hc2 : 1 + (cq + 1 + cs) ≤ F := by omega
  simp only [hc2, ↓reduceIte]
  rw [evalWordProg_mono hout (by omega)]; dsimp only
  simp only [hF, ↓reduceIte, Option.map_some, List.headD_cons, hAy]

/-- Reflexivity of `PolyTuringRed` (`A ≤_T^p A`). -/
theorem polyTuringRed_refl (A : Lang) : PolyTuringRed A A :=
  polyManyOneRed_implies_polyTuringRed (polyManyOneRed_refl A)

/-- Downward closure of `InP` under `PolyTuringRed` (`C ≤_T^p A ∧ A ∈ P → C ∈ P`). -/
theorem inP_of_polyTuringRed_inP {C A : Lang} (hRed : PolyTuringRed C A) (hA : InP A) : InP C := by
  rcases hRed with ⟨M, bM, hM⟩
  rcases hA with ⟨PA, bA, hPA⟩
  let Q : WordProg := .comp (.comp (.comp .snd PA) .boolNot) .boolNot
  let bQ : PolyBound := PolyBound.add (PolyBound.comp bA bM)
    (PolyBound.add (PolyBound.mk 4 1) (PolyBound.add bM (PolyBound.const 20)))
  obtain ⟨bTot, hTot⟩ := compileOracleWithProg_polyBound M Q bM bQ
  refine ⟨compileOracleWithProg M Q, bTot, fun x => ?_⟩
  have hMx := hM x
  unfold OracleWordProg.run at hMx
  cases hT : M.runTrace A x (bM.eval x.length) with
  | none => rw [hT] at hMx; cases hMx
  | some rT =>
      rcases rT with ⟨ans, sM, qs⟩
      rw [hT] at hMx; injection hMx with hAns; subst hAns
      have hQlen := oracleWordProg_query_length_le hT
      refine hTot A x sM (C x) qs hT fun q hq => ?_
      have hqL : q.length ≤ bM.eval x.length := le_trans (hQlen.2 q hq) hQlen.1
      have hPAq := hPA q
      unfold WordProg.runBool at hPAq
      cases heA : evalWordProg PA q (bA.eval q.length) with
      | none => rw [heA] at hPAq; cases hPAq
      | some rA =>
          rcases rA with ⟨outA, cA⟩; rw [heA] at hPAq; injection hPAq with hOA; dsimp only at hOA
          have hcA : cA ≤ (PolyBound.comp bA bM).eval x.length :=
            le_trans (le_trans (evalWordProg_steps_le heA) (bA.eval_mono hqL))
              (PolyBound.eval_comp_le bA bM x.length)
          have hsnd : evalWordProg .snd (pairWord x q) ((pairWord x q).length + 1) =
              some (q, (pairWord x q).length + 1) := by
            simp [evalWordProg, chargeOut]
          have h1 := evalWordProg_comp hsnd (evalWordProg_tight heA) (le_refl _)
          have hn1 : evalWordProg .boolNot outA 2 = some ([!(outA.headD false)], 2) := by
            simp [evalWordProg, chargeOut]
          have hn2 : evalWordProg .boolNot [!(outA.headD false)] 2 = some ([A q], 2) := by
            rw [hOA]; simp [evalWordProg, chargeOut]
          have hFin := evalWordProg_comp (evalWordProg_comp h1 hn1 (le_refl _)) hn2 (le_refl _)
          refine ⟨_, ?_, hFin⟩
          have h1b := PolyBound.eval_add_le bM (PolyBound.const 20) x.length
          have h2b := PolyBound.eval_add_le (PolyBound.mk 4 1)
            (PolyBound.add bM (PolyBound.const 20)) x.length
          have h3b := PolyBound.eval_add_le (PolyBound.comp bA bM)
            (PolyBound.add (PolyBound.mk 4 1) (PolyBound.add bM (PolyBound.const 20))) x.length
          simp only [bQ, PolyBound.eval_mk_one, PolyBound.eval_const, pairWord_length]
            at h1b h2b h3b ⊢
          omega

/-- Downward closure of `InP` under `PolyManyOneRed` (`C ≤_m^p A ∧ A ∈ P → C ∈ P`). -/
theorem inP_of_polyManyOneRed_inP {C A : Lang} (hRed : PolyManyOneRed C A) (hA : InP A) : InP C :=
  inP_of_polyTuringRed_inP (polyManyOneRed_implies_polyTuringRed hRed) hA

/-- Every language in `P` is `≤_T^p`-reducible to any oracle `B`. -/
theorem inP_polyTuringRed_any {A : Lang} (hA : InP A) (B : Lang) : PolyTuringRed A B := by
  rcases hA with ⟨P, b, hP⟩
  let M : OracleWordProg :=
    { initProg := .constNil
      queryProg := .constNil
      stepProg := .constNil
      outProg := .comp .fst P
      queryBound := PolyBound.const 0 }
  refine ⟨M, PolyBound.add b ((PolyBound.mk 4 1).add (PolyBound.const 10)), fun x => ?_⟩
  have hPx := hP x
  unfold WordProg.runBool at hPx
  cases he : evalWordProg P x (b.eval x.length) with
  | none => rw [he] at hPx; cases hPx
  | some r =>
      rcases r with ⟨out, c⟩; rw [he] at hPx; injection hPx with hOut; dsimp only at hOut
      have hc := evalWordProg_steps_le he
      have hinit : evalWordProg M.initProg x 1 = some ([], 1) := by
        simp [M, evalWordProg, chargeOut]
      have hfst : evalWordProg .fst (pairWord x []) ((pairWord x []).length + 1) =
          some (x, (pairWord x []).length + 1) := by
        simp [evalWordProg, chargeOut]
      have hout := evalWordProg_comp hfst (evalWordProg_tight he) (le_refl _)
      have h1 := PolyBound.eval_add_le (PolyBound.mk 4 1) (PolyBound.const 10) x.length
      have h2 := PolyBound.eval_add_le b ((PolyBound.mk 4 1).add (PolyBound.const 10)) x.length
      simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at h1 h2
      have hp0 : (pairWord x []).length = 2 * x.length + 1 := by simp
      unfold OracleWordProg.run OracleWordProg.runTrace
      rw [evalWordProg_mono hinit (by omega)]; dsimp only
      have hqB : M.queryBound.eval x.length = 0 := by simp [M]
      rw [hqB]; simp only [oracleLoopRun, Nat.add_zero]
      have hle1 : 1 ≤ (PolyBound.add b ((PolyBound.mk 4 1).add (PolyBound.const 10))).eval x.length := by
        omega
      simp only [hle1, ↓reduceIte]
      rw [evalWordProg_mono hout (by omega)]; dsimp only
      have hle2 : 1 + ((pairWord x []).length + 1 + c + 1) ≤
          (PolyBound.add b ((PolyBound.mk 4 1).add (PolyBound.const 10))).eval x.length := by
        omega
      simp only [hle2, ↓reduceIte, Option.map_some, hOut]

/-- Two languages differ on finitely many inputs (`FiniteDiff A B`) if there is an explicit
finite list `diffs : List Word` containing every word where `A` and `B` disagree. -/
def FiniteDiff (A B : Lang) : Prop :=
  ∃ diffs : List Word, ∀ x : Word, A x ≠ B x → x ∈ diffs

/-- `FiniteDiff` is symmetric. -/
theorem finiteDiff_symm {A B : Lang} (h : FiniteDiff A B) : FiniteDiff B A := by
  rcases h with ⟨ds, hds⟩; exact ⟨ds, fun x hne => hds x (Ne.symm hne)⟩

/-- Explicit list of all binary words of exact length `k`. -/
def wordsOfLength : Nat → List Word
  | 0 => [[]]
  | k + 1 => (wordsOfLength k).map (false :: ·) ++ (wordsOfLength k).map (true :: ·)

/-- Every word of length `k` belongs to `wordsOfLength k`. -/
theorem mem_wordsOfLength {w : Word} : w ∈ wordsOfLength w.length := by
  induction w with
  | nil => simp [wordsOfLength]
  | cons b bs ih => cases b <;> simp [wordsOfLength, ih]

/-- Explicit list of all binary words of length `< N`. -/
def wordsLtLength : Nat → List Word
  | 0 => []
  | n + 1 => wordsOfLength n ++ wordsLtLength n

/-- Every word of length `< N` belongs to `wordsLtLength N`. -/
theorem mem_wordsLtLength {w : Word} {N : Nat} (h : w.length < N) : w ∈ wordsLtLength N := by
  induction N with
  | zero => omega
  | succ N ih =>
      simp only [wordsLtLength, List.mem_append]
      by_cases heq : w.length = N
      · left; rw [← heq]; exact mem_wordsOfLength
      · right; exact ih (by omega)

/-- Agreement beyond a length threshold `N₀` implies `FiniteDiff`. -/
theorem finiteDiff_of_agree_ge {A B : Lang} (N₀ : Nat)
    (h : ∀ x : Word, N₀ ≤ x.length → A x = B x) : FiniteDiff A B := by
  refine ⟨wordsLtLength N₀, fun x hne => ?_⟩
  by_contra hnot
  have hge : N₀ ≤ x.length := by
    by_contra hlt; exact hnot (mem_wordsLtLength (by omega))
  exact hne (h x hge)

/-- `InP` is preserved under finite modifications (`FiniteDiff A B → (InP A ↔ InP B)`). -/
theorem finiteDiff_preserves_inP {A B : Lang} (hDiff : FiniteDiff A B) : InP A ↔ InP B := by
  have hDir : ∀ (L₁ L₂ : Lang), FiniteDiff L₁ L₂ → InP L₁ → InP L₂ := by
    intro L₁ L₂ ⟨ds, hds⟩ ⟨P₁, b₁, hP₁⟩
    let flipList : List Word := ds.filter fun w => decide (L₁ w ≠ L₂ w)
    let P₂ : WordProg := .cond (memListProg flipList) (.comp P₁ .boolNot) P₁
    obtain ⟨K, hK⟩ := memListProg_spec flipList
    refine ⟨P₂, PolyBound.add b₁ (PolyBound.add (PolyBound.mk K 1) (PolyBound.const 10)), fun x => ?_⟩
    obtain ⟨cm, hcm, hEm⟩ := hK x
    have hP1x := hP₁ x
    unfold WordProg.runBool at hP1x ⊢
    cases he1 : evalWordProg P₁ x (b₁.eval x.length) with
    | none => rw [he1] at hP1x; cases hP1x
    | some r1 =>
        rcases r1 with ⟨out1, c1⟩; rw [he1] at hP1x; injection hP1x with hO1; dsimp only at hO1
        have hc1 := evalWordProg_steps_le he1
        have hMemIff : x ∈ flipList ↔ L₁ x ≠ L₂ x := by
          simp only [flipList, List.mem_filter, decide_eq_true_eq]
          exact ⟨fun h => h.2, fun h => ⟨hds x h, h⟩⟩
        have hadd1 := PolyBound.eval_add_le (PolyBound.mk K 1) (PolyBound.const 10) x.length
        have hadd2 := PolyBound.eval_add_le b₁
          (PolyBound.add (PolyBound.mk K 1) (PolyBound.const 10)) x.length
        simp only [PolyBound.eval_mk_one, PolyBound.eval_const] at hadd1 hadd2
        by_cases hMem : x ∈ flipList
        · have hne : L₁ x ≠ L₂ x := hMemIff.mp hMem
          have hnot : evalWordProg .boolNot out1 2 = some ([!(out1.headD false)], 2) := by
            simp [evalWordProg, chargeOut]
          have hcmp := evalWordProg_comp (evalWordProg_tight he1) hnot (le_refl _)
          have hcond := evalWordProg_cond_true (.comp P₁ .boolNot) P₁ hEm
            (by simp [hMem]) hcmp (le_refl _)
          rw [evalWordProg_mono hcond (by omega)]
          have hflip : Bool.not (L₁ x) = L₂ x := by cases hL1 : L₁ x <;> cases hL2 : L₂ x <;> simp_all
          simp only [Option.map_some, List.headD_cons, hO1]
          exact congrArg some hflip
        · have heq : L₁ x = L₂ x := by by_contra hne; exact hMem (hMemIff.mpr hne)
          have hcond := evalWordProg_cond_false (.comp P₁ .boolNot) P₁ hEm
            (by simp [hMem]) (evalWordProg_tight he1) (le_refl _)
          rw [evalWordProg_mono hcond (by omega)]; exact congrArg some (hO1.trans heq)
  exact ⟨hDir A B hDiff, hDir B A (finiteDiff_symm hDiff)⟩

/-- `PolyTuringRed C A` is preserved under finite modifications of the oracle `A`. -/
theorem finiteDiff_preserves_polyTuringRed {C A B : Lang} (hDiff : FiniteDiff A B) :
    PolyTuringRed C A ↔ PolyTuringRed C B := by
  have hDir : ∀ (O₁ O₂ : Lang), FiniteDiff O₁ O₂ → PolyTuringRed C O₁ → PolyTuringRed C O₂ := by
    intro O₁ O₂ ⟨ds, hds⟩ ⟨M, bM, hM⟩
    let flipList : List Word := ds.filter fun w => decide (O₁ w ≠ O₂ w)
    obtain ⟨K, hK⟩ := memListProg_spec flipList
    let getX : WordProg := .fst
    let getSt : WordProg := .comp .snd .fst
    let getAns : WordProg := .comp .snd .snd
    let recomputeQ : WordProg := .comp (.pair getX getSt) M.queryProg
    let isDiff : WordProg := .comp recomputeQ (memListProg flipList)
    let fixedAns : WordProg := .cond isDiff (.comp getAns .boolNot) getAns
    let M' : OracleWordProg :=
      { initProg := M.initProg
        queryProg := M.queryProg
        stepProg := .comp (.pair getX (.pair getSt fixedAns)) M.stepProg
        outProg := M.outProg
        queryBound := M.queryBound }
    let perRound : PolyBound :=
      PolyBound.add (PolyBound.mul (PolyBound.const (K + 40)) bM)
        (PolyBound.add (PolyBound.mk 40 1) (PolyBound.const (K + 120)))
    let bM' : PolyBound :=
      PolyBound.add bM (PolyBound.mul (PolyBound.add M.queryBound (PolyBound.const 1)) perRound)
    refine ⟨M', bM', fun x => ?_⟩
    have hMx := hM x
    unfold OracleWordProg.run at hMx ⊢
    cases hT : M.runTrace O₁ x (bM.eval x.length) with
    | none => rw [hT] at hMx; cases hMx
    | some rT =>
        rcases rT with ⟨ans, sM, qs⟩; rw [hT] at hMx; injection hMx with hAns; subst hAns
        unfold OracleWordProg.runTrace at hT ⊢
        cases h0 : evalWordProg M.initProg x (bM.eval x.length) with
        | none => rw [h0] at hT; cases hT
        | some r0 =>
            rcases r0 with ⟨st0, c0⟩; rw [h0] at hT; dsimp only at hT
            have hc0 := evalWordProg_steps_le h0; have hst0L := evalWordProg_out_length_le h0
            cases hl : oracleLoopRun M O₁ x (M.queryBound.eval x.length) st0
                (bM.eval x.length - c0) with
            | none => rw [hl] at hT; cases hT
            | some rl =>
                rcases rl with ⟨stF, cL, qsl⟩; rw [hl] at hT; dsimp only at hT
                split_ifs at hT with h1
                · cases ho : evalWordProg M.outProg (pairWord x stF)
                      (bM.eval x.length - (c0 + cL)) with
                  | none => rw [ho] at hT; cases hT
                  | some ro =>
                      rcases ro with ⟨out, cO⟩; rw [ho] at hT; dsimp only at hT
                      split_ifs at hT with h2
                      · injection hT with hEq
                        rcases Prod.mk.inj hEq with ⟨hOutEq, hEq2⟩
                        rcases Prod.mk.inj hEq2 with ⟨rfl, rfl⟩
                        have hLoop' : ∀ (k remF cLk : Nat) (st stFk : Word) (qsk : List Word),
                            remF ≤ bM.eval x.length → st.length ≤ bM.eval x.length →
                            oracleLoopRun M O₁ x k st remF = some (stFk, cLk, qsk) →
                            ∃ cL',
                              cL' ≤ cLk + k * ((K + 40) * bM.eval x.length + 40 * x.length + K + 120) ∧
                              oracleLoopRun M' O₂ x k st cL' = some (stFk, cL', qsk) := by
                          intro k
                          induction k with
                          | zero =>
                              intro remF cLk st stFk qsk _ _ hlk
                              simp only [oracleLoopRun, Option.some.injEq, Prod.mk.injEq] at hlk
                              rcases hlk with ⟨rfl, rfl, rfl⟩
                              exact ⟨0, Nat.zero_le _, rfl⟩
                          | succ k ih =>
                              intro remF cLk st stFk qsk hremF hstL hlk
                              simp only [oracleLoopRun] at hlk
                              cases hq : evalWordProg M.queryProg (pairWord x st) remF with
                              | none => rw [hq] at hlk; cases hlk
                              | some rq =>
                                  rcases rq with ⟨q, cq⟩; rw [hq] at hlk; dsimp only at hlk
                                  have hcq := evalWordProg_steps_le hq
                                  have hqL := evalWordProg_out_length_le hq
                                  cases hs : evalWordProg M.stepProg
                                      (pairWord x (pairWord st [O₁ q])) (remF - cq - 1) with
                                  | none => rw [hs] at hlk; cases hlk
                                  | some rs =>
                                      rcases rs with ⟨st', cs⟩; rw [hs] at hlk; dsimp only at hlk
                                      have hcs := evalWordProg_steps_le hs
                                      have hst'L := evalWordProg_out_length_le hs
                                      split_ifs at hlk with h1k
                                      · cases hr : oracleLoopRun M O₁ x k st'
                                            (remF - (cq + 1 + cs)) with
                                        | none => rw [hr] at hlk; cases hlk
                                        | some rr =>
                                            rcases rr with ⟨sf, cr, qsr⟩
                                            rw [hr] at hlk; dsimp only at hlk
                                            split_ifs at hlk with h2k
                                            · injection hlk with hEqk
                                              rcases Prod.mk.inj hEqk with ⟨rfl, hEq2k⟩
                                              rcases Prod.mk.inj hEq2k with ⟨rfl, rfl⟩
                                              set wS := pairWord x (pairWord st [O₂ q])
                                              have hGX : evalWordProg getX wS (wS.length + 1) =
                                                  some (x, wS.length + 1) := by
                                                simp [getX, evalWordProg, chargeOut, wS]
                                              have hSnd1 : evalWordProg .snd wS (wS.length + 1) =
                                                  some (pairWord st [O₂ q], wS.length + 1) := by
                                                simp [evalWordProg, chargeOut, wS]
                                              have hFst2 : evalWordProg .fst (pairWord st [O₂ q])
                                                  ((pairWord st [O₂ q]).length + 1) =
                                                  some (st, (pairWord st [O₂ q]).length + 1) := by
                                                simp [evalWordProg, chargeOut]
                                              have hSnd2 : evalWordProg .snd (pairWord st [O₂ q])
                                                  ((pairWord st [O₂ q]).length + 1) =
                                                  some ([O₂ q], (pairWord st [O₂ q]).length + 1) := by
                                                simp [evalWordProg, chargeOut]
                                              have hGSt := evalWordProg_comp hSnd1 hFst2 (le_refl _)
                                              have hGAns := evalWordProg_comp hSnd1 hSnd2 (le_refl _)
                                              have hPXSt := evalWordProg_pair hGX hGSt (le_refl _)
                                              have hRecQ := evalWordProg_comp hPXSt
                                                (evalWordProg_tight hq) (le_refl _)
                                              obtain ⟨cm, hcm, hEm⟩ := hK q
                                              have hIsD := evalWordProg_comp hRecQ hEm (le_refl _)
                                              have hMemIff : q ∈ flipList ↔ O₁ q ≠ O₂ q := by
                                                simp only [flipList, List.mem_filter, decide_eq_true_eq]
                                                exact ⟨fun h => h.2, fun h => ⟨hds q h, h⟩⟩
                                              have hFixed : ∃ cF,
                                                  cF ≤ 4 * wS.length + 3 * (pairWord st [O₂ q]).length +
                                                    (pairWord x st).length + cq + cm + 20 ∧
                                                  evalWordProg fixedAns wS cF = some ([O₁ q], cF) := by
                                                by_cases hMem : q ∈ flipList
                                                · have hne : O₁ q ≠ O₂ q := hMemIff.mp hMem
                                                  have hfl : Bool.not (O₂ q) = O₁ q := by
                                                    cases h1b : O₁ q <;> cases h2b : O₂ q <;> simp_all
                                                  have hnot : evalWordProg .boolNot [O₂ q] 2 =
                                                      some ([O₁ q], 2) := by
                                                    rw [← hfl]; simp [evalWordProg, chargeOut]
                                                  have hN := evalWordProg_comp hGAns hnot (le_refl _)
                                                  have hC := evalWordProg_cond_true (.comp getAns .boolNot)
                                                    getAns hIsD (by simp [hMem]) hN (le_refl _)
                                                  exact ⟨_, by omega, hC⟩
                                                · have heq : O₁ q = O₂ q := by
                                                    by_contra hne; exact hMem (hMemIff.mpr hne)
                                                  have hC := evalWordProg_cond_false (.comp getAns .boolNot)
                                                    getAns hIsD (by simp [hMem]) hGAns (le_refl _)
                                                  have hstEq : (pairWord st [O₁ q]).length =
                                                      (pairWord st [O₂ q]).length := by simp
                                                  rw [← heq] at hC
                                                  exact ⟨_, by omega, hC⟩
                                              obtain ⟨cF, hcF, hEF⟩ := hFixed
                                              have hPStF := evalWordProg_pair hGSt hEF (le_refl _)
                                              have hPXStF := evalWordProg_pair hGX hPStF (le_refl _)
                                              have hStep' := evalWordProg_comp hPXStF
                                                (evalWordProg_tight hs) (le_refl _)
                                              obtain ⟨cR', hcR', hER'⟩ := ih (remF - (cq + 1 + cs)) cr
                                                st' sf qsr (by omega) (by omega) hr
                                              set cs' := (wS.length + 1) +
                                                ((wS.length + 1 + ((pairWord st [O₂ q]).length + 1) + 1) + cF +
                                                  (pairWord st [O₁ q]).length + 1) +
                                                (pairWord x (pairWord st [O₁ q])).length + 1 + cs + 1
                                              refine ⟨cq + 1 + cs' + cR', ?_, ?_⟩
                                              · have hwSL : wS.length = 2 * x.length + 1 + (2 * st.length + 2) := by
                                                  simp [wS]
                                                have hpSt1 : (pairWord st [O₂ q]).length = 2 * st.length + 2 := by
                                                  simp
                                                have hpSt2 : (pairWord st [O₁ q]).length = 2 * st.length + 2 := by
                                                  simp
                                                have hpXSt : (pairWord x st).length = 2 * x.length + 1 + st.length := by
                                                  simp
                                                have hpXSt1 : (pairWord x (pairWord st [O₁ q])).length =
                                                    2 * x.length + 1 + (2 * st.length + 2) := by simp
                                                have hKmul : K * (q.length + 1) ≤ K * (bM.eval x.length + 1) :=
                                                  Nat.mul_le_mul_left K (by omega)
                                                have hKexp : K * (bM.eval x.length + 1) = K * bM.eval x.length + K := by
                                                  ring
                                                have h1m : (k + 1) * ((K + 40) * bM.eval x.length +
                                                    40 * x.length + K + 120) =
                                                    ((K + 40) * bM.eval x.length + 40 * x.length + K + 120) +
                                                    k * ((K + 40) * bM.eval x.length + 40 * x.length + K + 120) := by
                                                  ring
                                                have h40 : (K + 40) * bM.eval x.length =
                                                    K * bM.eval x.length + 40 * bM.eval x.length := by ring
                                                omega
                                              · simp only [oracleLoopRun]
                                                rw [evalWordProg_of_steps_le hq (by omega)]; dsimp only
                                                rw [evalWordProg_of_steps_le hStep' (by omega)]; dsimp only
                                                have hleA : cq + 1 + cs' ≤ cq + 1 + cs' + cR' := by omega
                                                simp only [hleA, ↓reduceIte]
                                                have hsub : cq + 1 + cs' + cR' - (cq + 1 + cs') = cR' := by omega
                                                rw [hsub, hER']; dsimp only; simp
                        obtain ⟨cL', hcL', hEL'⟩ := hLoop' (M.queryBound.eval x.length)
                          (bM.eval x.length - c0) cL st0 stF qsl (by omega) (by omega) hl
                        have hTotLe : c0 + cL' + cO ≤ bM'.eval x.length := by
                          have hP1 := PolyBound.eval_add_le (PolyBound.mk 40 1) (PolyBound.const (K + 120)) x.length
                          have hP2 := PolyBound.eval_add_le (PolyBound.mul (PolyBound.const (K + 40)) bM)
                            (PolyBound.add (PolyBound.mk 40 1) (PolyBound.const (K + 120))) x.length
                          have hK1 := PolyBound.eval_add_le M.queryBound (PolyBound.const 1) x.length
                          have hT := PolyBound.eval_add_le bM
                            (PolyBound.mul (PolyBound.add M.queryBound (PolyBound.const 1)) perRound) x.length
                          have h40x : (PolyBound.mk 40 1).eval x.length = 40 * (x.length + 1) := by
                            simp [PolyBound.eval]
                          have hPer : (K + 40) * bM.eval x.length + 40 * x.length + K + 120 ≤
                              perRound.eval x.length := by
                            simp only [perRound, PolyBound.eval_mul, PolyBound.eval_const, h40x]
                              at hP1 hP2 ⊢; omega
                          have hMul : M.queryBound.eval x.length *
                              ((K + 40) * bM.eval x.length + 40 * x.length + K + 120) ≤
                              (PolyBound.add M.queryBound (PolyBound.const 1)).eval x.length *
                              perRound.eval x.length :=
                            Nat.mul_le_mul
                              (le_trans (Nat.le_succ _)
                                (by simp only [PolyBound.eval_const] at hK1; omega))
                              hPer
                          simp only [bM', PolyBound.eval_mul] at hT ⊢
                          omega
                        rw [evalWordProg_of_steps_le h0 (by omega)]; dsimp only
                        have hlM := (oracleLoopRun_invariants M' O₂ x (M.queryBound.eval x.length)
                          st0 stF cL' cL' qsl hEL').2.2 (bM'.eval x.length - c0) (by omega)
                        change (match oracleLoopRun M' O₂ x (M.queryBound.eval x.length) st0
                            (bM'.eval x.length - c0) with
                          | none => none
                          | some (stF, cLoop, qs) =>
                              if c0 + cLoop ≤ bM'.eval x.length then
                                match evalWordProg M.outProg (pairWord x stF)
                                    (bM'.eval x.length - (c0 + cLoop)) with
                                | none => none
                                | some (out, cOut) =>
                                    if c0 + cLoop + cOut ≤ bM'.eval x.length then
                                      some (out.headD false, c0 + cLoop + cOut, qs)
                                    else none
                              else none).map (fun r : Bool × Nat × List Word => r.1) = some (C x)
                        rw [hlM]; dsimp only
                        have hle1 : c0 + cL' ≤ bM'.eval x.length := by omega
                        simp only [hle1, ↓reduceIte]
                        rw [evalWordProg_of_steps_le ho (by omega)]; dsimp only
                        simp only [hTotLe, ↓reduceIte, Option.map_some]
                        exact congrArg some hOutEq
  exact ⟨hDir A B hDiff, hDir B A (finiteDiff_symm hDiff)⟩

/-! ## Section 4: Minimal Pairs, Degree Lattice Foundations, & Look-Back Gap Interval Engine -/

/-- `(A, B)` is a `≤_m^p`-minimal pair iff neither lies in `P` and every common `≤_m^p` lower
bound lies in `P`. -/
def IsMinimalPairM (A B : Lang) : Prop :=
  ¬InP A ∧ ¬InP B ∧ ∀ C : Lang, PolyManyOneRed C A → PolyManyOneRed C B → InP C

/-- `(A, B)` is a `≤_T^p`-minimal pair iff neither lies in `P` and every common `≤_T^p` lower
bound lies in `P`. -/
def IsMinimalPairT (A B : Lang) : Prop :=
  ¬InP A ∧ ¬InP B ∧ ∀ C : Lang, PolyTuringRed C A → PolyTuringRed C B → InP C

/-- Two languages have disjoint support if no word belongs to both. -/
def IsDisjointSupport (A B : Lang) : Prop :=
  ∀ x : Word, ¬(A x = true ∧ B x = true)

/-- Super-polynomial tower-gap separation between active lengths of `A` and `B`:
no length hosts both `A` and `B`, and any two active lengths `a, b` on opposite sides
satisfy `2 ^ ((min a b) ^ 2) ≤ max a b`. -/
def PolyTimeGap (A B : Lang) : Prop :=
  ∀ (a b : Nat),
    (∃ x : Word, x.length = a ∧ A x = true) →
    (∃ y : Word, y.length = b ∧ B y = true) →
    a ≠ b ∧ (a < b → 2 ^ (a * a) ≤ b) ∧ (b < a → 2 ^ (b * b) ≤ a)

/-- Every `≤_T^p`-minimal pair is also a `≤_m^p`-minimal pair. -/
theorem isMinimalPairT_implies_isMinimalPairM {A B : Lang} (h : IsMinimalPairT A B) :
    IsMinimalPairM A B :=
  ⟨h.1, h.2.1, fun C hCA hCB =>
    h.2.2 C (polyManyOneRed_implies_polyTuringRed hCA) (polyManyOneRed_implies_polyTuringRed hCB)⟩

/-- Any `≤_T^p`-minimal pair consists of `≤_T^p`-incomparable languages (`A ≰_T^p B ∧ B ≰_T^p A`). -/
theorem incomparable_of_minimalPairT {A B : Lang} (h : IsMinimalPairT A B) :
    ¬PolyTuringRed A B ∧ ¬PolyTuringRed B A :=
  ⟨fun hAB => h.1 (h.2.2 A (polyTuringRed_refl A) hAB),
   fun hBA => h.2.1 (h.2.2 B hBA (polyTuringRed_refl B))⟩

/-- Any `≤_m^p`-minimal pair consists of `≤_m^p`-incomparable languages (`A ≰_m^p B ∧ B ≰_m^p A`). -/
theorem incomparable_of_minimalPairM {A B : Lang} (h : IsMinimalPairM A B) :
    ¬PolyManyOneRed A B ∧ ¬PolyManyOneRed B A :=
  ⟨fun hAB => h.1 (h.2.2 A (polyManyOneRed_refl A) hAB),
   fun hBA => h.2.1 (h.2.2 B hBA (polyManyOneRed_refl B))⟩

/-- `≤_T^p`-minimal pairs are invariant under finite modifications of either component. -/
theorem finiteDiff_preserves_minimalPairT {A A' B B' : Lang}
    (hA : FiniteDiff A A') (hB : FiniteDiff B B') :
    IsMinimalPairT A B ↔ IsMinimalPairT A' B' := by
  constructor
  · rintro ⟨hAnP, hBnP, hMin⟩
    refine ⟨fun h => hAnP ((finiteDiff_preserves_inP hA).mpr h),
      fun h => hBnP ((finiteDiff_preserves_inP hB).mpr h), fun C hCA' hCB' => ?_⟩
    exact hMin C ((finiteDiff_preserves_polyTuringRed hA).mpr hCA')
      ((finiteDiff_preserves_polyTuringRed hB).mpr hCB')
  · rintro ⟨hAnP, hBnP, hMin⟩
    refine ⟨fun h => hAnP ((finiteDiff_preserves_inP hA).mp h),
      fun h => hBnP ((finiteDiff_preserves_inP hB).mp h), fun C hCA hCB => ?_⟩
    exact hMin C ((finiteDiff_preserves_polyTuringRed hA).mp hCA)
      ((finiteDiff_preserves_polyTuringRed hB).mp hCB)

/-- `PolyTimeGap` implies disjoint support. -/
theorem polyTimeGap_implies_disjointSupport {A B : Lang} (h : PolyTimeGap A B) :
    IsDisjointSupport A B := by
  intro x ⟨hAx, hBx⟩
  exact (h x.length x.length ⟨x, rfl, hAx⟩ ⟨x, rfl, hBx⟩).1 rfl

/-- **Look-Back Gap Interval Engine (`polyTimeGap_at_most_one_side_active`):**
If `PolyTimeGap A B`, then for every polynomial bound `p : PolyBound` and every length
`n ≥ 2 ^ (p.coeff + 2 * p.deg + 4)`, the query window `[Nat.log2 n, p.eval n]` CANNOT
contain both an `A`-active length and a `B`-active length. -/
theorem polyTimeGap_at_most_one_side_active {A B : Lang} (hGap : PolyTimeGap A B)
    (p : PolyBound) {n : Nat} (hn : 2 ^ (p.coeff + 2 * p.deg + 4) ≤ n) :
    (∀ q : Word, Nat.log2 n ≤ q.length → q.length ≤ p.eval n → A q = false) ∨
    (∀ q : Word, Nat.log2 n ≤ q.length → q.length ≤ p.eval n → B q = false) := by
  by_contra hBoth
  rw [not_or] at hBoth
  have hLog : p.coeff + 2 * p.deg + 4 ≤ Nat.log2 n := le_log2_of_two_pow_le hn
  have hExA : ∃ qA : Word, Nat.log2 n ≤ qA.length ∧ qA.length ≤ p.eval n ∧ A qA = true := by
    by_contra hNo; apply hBoth.1; intro q h1 h2
    cases hAq : A q with | false => rfl | true => exfalso; exact hNo ⟨q, h1, h2, hAq⟩
  have hExB : ∃ qB : Word, Nat.log2 n ≤ qB.length ∧ qB.length ≤ p.eval n ∧ B qB = true := by
    by_contra hNo; apply hBoth.2; intro q h1 h2
    cases hBq : B q with | false => rfl | true => exfalso; exact hNo ⟨q, h1, h2, hBq⟩
  obtain ⟨qA, hA1, hA2, hAt⟩ := hExA
  obtain ⟨qB, hB1, hB2, hBt⟩ := hExB
  obtain ⟨hne, hAB, hBA⟩ := hGap qA.length qB.length ⟨qA, rfl, hAt⟩ ⟨qB, rfl, hBt⟩
  have hnLt : n < 2 ^ (Nat.log2 n + 1) := lt_two_pow_log2_succ n
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have hPow := hAB hlt
    have hnA : n < 2 ^ (qA.length + 1) :=
      lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hpLt := polyBound_lt_two_pow_sq p (by omega) hnA
    omega
  · have hPow := hBA hgt
    have hnB : n < 2 ^ (qB.length + 1) :=
      lt_of_lt_of_le hnLt (Nat.pow_le_pow_right (by omega) (by omega))
    have hpLt := polyBound_lt_two_pow_sq p (by omega) hnB
    omega

/-- **Unified Polynomial-Time Switcher Theorem (`minimalPairT_of_gap_and_short_solvers`):**
Suppose `A ∉ P`, `B ∉ P`, short-query solvers `PA, PB` evaluate `A q` and `B q` in
`poly(|x|)` time for `|q| < Nat.log2 |x|`, and for every polynomial horizon `p : PolyBound`
a `P`-time switcher `S` selects (for `|x| ≥ N₀`) which side is identically `false` on
`[Nat.log2 |x|, p.eval |x|]`. Then `(A, B)` is a `≤_T^p`-minimal pair. -/
theorem minimalPairT_of_gap_and_short_solvers {A B : Lang}
    (hAnP : ¬InP A) (hBnP : ¬InP B)
    (hShortA : ∃ (PA : WordProg) (bSA : PolyBound),
      ∀ (x q : Word), q.length < Nat.log2 x.length →
        ∃ c, c ≤ bSA.eval x.length ∧ evalWordProg PA q c = some ([A q], c))
    (hShortB : ∃ (PB : WordProg) (bSB : PolyBound),
      ∀ (x q : Word), q.length < Nat.log2 x.length →
        ∃ c, c ≤ bSB.eval x.length ∧ evalWordProg PB q c = some ([B q], c))
    (hSwitch : ∀ (p : PolyBound), ∃ (S : WordProg) (bS : PolyBound) (N₀ : Nat),
      ∀ x : Word, N₀ ≤ x.length →
        ∃ (choice : Bool) (c : Nat),
          c ≤ bS.eval x.length ∧
          evalWordProg S x c = some ([choice], c) ∧
          (choice = false → ∀ q : Word, Nat.log2 x.length ≤ q.length → q.length ≤ p.eval x.length → A q = false) ∧
          (choice = true → ∀ q : Word, Nat.log2 x.length ≤ q.length → q.length ≤ p.eval x.length → B q = false)) :
    IsMinimalPairT A B := by
  refine ⟨hAnP, hBnP, fun C hCA hCB => ?_⟩
  rcases hCA with ⟨MA, bA, hMA⟩
  rcases hCB with ⟨MB, bB, hMB⟩
  rcases hShortA with ⟨PA, bSA, hPA⟩
  rcases hShortB with ⟨PB, bSB, hPB⟩
  let pMax : PolyBound := PolyBound.add bA bB
  obtain ⟨S, bS, N₀, hSw⟩ := hSwitch pMax
  let isShortQ : WordProg :=
    .comp
      (.pair
        (.comp (.pair (.comp .snd .lenBin) (.constNat 1)) (.natOp .add))
        (.comp (.pair (.comp .fst .lenBin) (.constNat 0)) (.natOp .log2)))
      (.natOp .le)
  let QA : WordProg := .cond isShortQ (.comp .snd PA) .constFalse
  let QB : WordProg := .cond isShortQ (.comp .snd PB) .constFalse
  let simA : WordProg := compileOracleWithProg MA QA
  let simB : WordProg := compileOracleWithProg MB QB
  let Pmain : WordProg := .cond S simB simA
  have hIsShort : ∃ Bsh : PolyBound, ∀ (x q : Word), q.length ≤ pMax.eval x.length →
      ∃ c, c ≤ Bsh.eval x.length ∧
        evalWordProg isShortQ (pairWord x q) c =
          some (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0), c) := by
    let Bsh : PolyBound :=
      PolyBound.mul (PolyBound.const 200)
        (PolyBound.mul (PolyBound.add pMax (PolyBound.mk 4 1))
          (PolyBound.add pMax (PolyBound.mk 4 1)))
    refine ⟨Bsh, fun x q hq => ?_⟩
    set w := pairWord x q
    have hFst : evalWordProg .fst w (w.length + 1) = some (x, w.length + 1) := by
      simp [evalWordProg, chargeOut, w]
    have hSnd : evalWordProg .snd w (w.length + 1) = some (q, w.length + 1) := by
      simp [evalWordProg, chargeOut, w]
    have hLenX : evalWordProg .lenBin x (x.length + 1) = some (natToWord x.length, x.length + 1) := by
      simp [evalWordProg, chargeOut]
    have hLenQ : evalWordProg .lenBin q (q.length + 1) = some (natToWord q.length, q.length + 1) := by
      simp [evalWordProg, chargeOut]
    have hFLen := evalWordProg_comp hFst hLenX (le_refl _)
    have hSLen := evalWordProg_comp hSnd hLenQ (le_refl _)
    have hC1 : evalWordProg (.constNat 1) w 2 = some (natToWord 1, 2) := by
      simpa using evalWordProg_constNat 1 w
    have hC0 : evalWordProg (.constNat 0) w 1 = some (natToWord 0, 1) := by
      simpa using evalWordProg_constNat 0 w
    have hP1 := evalWordProg_pair hSLen hC1 (le_refl _)
    set w1 := pairWord (natToWord q.length) (natToWord 1)
    have hAdd : evalWordProg (.natOp .add) w1 ((w1.length + 2) * (w1.length + 2)) =
        some (natToWord (q.length + 1), (w1.length + 2) * (w1.length + 2)) :=
      evalWordProg_natOp_pair .add q.length 1
    have hLHS := evalWordProg_comp hP1 hAdd (le_refl _)
    have hP2 := evalWordProg_pair hFLen hC0 (le_refl _)
    set w2 := pairWord (natToWord x.length) (natToWord 0)
    have hLog : evalWordProg (.natOp .log2) w2 ((w2.length + 2) * (w2.length + 2)) =
        some (natToWord (Nat.log2 x.length), (w2.length + 2) * (w2.length + 2)) :=
      evalWordProg_natOp_pair .log2 x.length 0
    have hRHS := evalWordProg_comp hP2 hLog (le_refl _)
    have hP3 := evalWordProg_pair hLHS hRHS (le_refl _)
    set w3 := pairWord (natToWord (q.length + 1)) (natToWord (Nat.log2 x.length))
    have hLe : evalWordProg (.natOp .le) w3 ((w3.length + 2) * (w3.length + 2)) =
        some (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0),
          (w3.length + 2) * (w3.length + 2)) :=
      evalWordProg_natOp_pair .le (q.length + 1) (Nat.log2 x.length)
    have hFin := evalWordProg_comp hP3 hLe (le_refl _)
    refine ⟨_, ?_, hFin⟩
    have hL1 := natToWord_length_le_self q.length
    have hL2 := natToWord_length_le_self x.length
    have hL3 := natToWord_length_le_self (q.length + 1)
    have hL4 : (natToWord (Nat.log2 x.length)).length ≤ x.length :=
      le_trans (natToWord_length_le_self _) (Nat.log2_le_self _)
    set U := (PolyBound.add pMax (PolyBound.mk 4 1)).eval x.length
    have hM : pMax.eval x.length + 4 * (x.length + 1) ≤ U := by
      simpa [U] using PolyBound.eval_add_le pMax (PolyBound.mk 4 1) x.length
    have hwL : w.length ≤ U := by simp only [w, pairWord_length]; omega
    have hw1L : w1.length + 2 ≤ 3 * U := by
      simp only [w1, pairWord_length, natToWord_one, List.length_singleton]; omega
    have hw2L : w2.length + 2 ≤ 3 * U := by
      simp only [w2, pairWord_length, natToWord_zero, List.length_nil]; omega
    have hw3L : w3.length + 2 ≤ 3 * U := by simp only [w3, pairWord_length]; omega
    have hsq1 : (w1.length + 2) * (w1.length + 2) ≤ 9 * (U * U) := by nlinarith
    have hsq2 : (w2.length + 2) * (w2.length + 2) ≤ 9 * (U * U) := by nlinarith
    have hsq3 : (w3.length + 2) * (w3.length + 2) ≤ 9 * (U * U) := by nlinarith
    have hUpos : 1 ≤ U := by omega
    have hUle : U ≤ U * U := Nat.le_mul_self U
    have hBsh : Bsh.eval x.length = 200 * (U * U) := by
      simp [Bsh, U, PolyBound.eval_mul, PolyBound.eval_const]
    omega
  obtain ⟨Bsh, hBsh⟩ := hIsShort
  let tailQ : PolyBound := (PolyBound.mk 4 1).add (PolyBound.const 20)
  let pTailQ : PolyBound := PolyBound.add pMax tailQ
  let fQA : PolyBound := PolyBound.add Bsh (PolyBound.add bSA pTailQ)
  let fQB : PolyBound := PolyBound.add Bsh (PolyBound.add bSB pTailQ)
  obtain ⟨bSimA, hSimA⟩ := compileOracleWithProg_polyBound MA QA bA fQA
  obtain ⟨bSimB, hSimB⟩ := compileOracleWithProg_polyBound MB QB bB fQB
  let bMain : PolyBound := PolyBound.add bS (PolyBound.add (PolyBound.add bSimA bSimB) (PolyBound.const 10))
  have hMainGe : ∀ x : Word, N₀ ≤ x.length → Pmain.runBool x (bMain.eval x.length) = some (C x) := by
    intro x hxN
    obtain ⟨choice, cSw, hcSw, hESw, hZeroA, hZeroB⟩ := hSw x hxN
    have hPmaxLe : bA.eval x.length + bB.eval x.length ≤ pMax.eval x.length :=
      PolyBound.eval_add_le bA bB x.length
    have hMainAdd1 := PolyBound.eval_add_le bSimA bSimB x.length
    have hMainAdd2 := PolyBound.eval_add_le (PolyBound.add bSimA bSimB) (PolyBound.const 10) x.length
    have hMainAdd3 := PolyBound.eval_add_le bS
      (PolyBound.add (PolyBound.add bSimA bSimB) (PolyBound.const 10)) x.length
    simp only [PolyBound.eval_const] at hMainAdd2
    cases choice with
    | false =>
        have hMAx := hMA x; unfold OracleWordProg.run at hMAx
        cases hT : MA.runTrace A x (bA.eval x.length) with
        | none => rw [hT] at hMAx; cases hMAx
        | some rT =>
            rcases rT with ⟨ans, sM, qs⟩; rw [hT] at hMAx; injection hMAx with hAns; subst hAns
            have hQlen := oracleWordProg_query_length_le hT
            have hRunA := hSimA A x sM (C x) qs hT fun q hq => by
              have hqLeA : q.length ≤ bA.eval x.length := le_trans (hQlen.2 q hq) hQlen.1
              have hqLeM : q.length ≤ pMax.eval x.length := le_trans hqLeA (by omega)
              obtain ⟨csh, hcsh, hEsh⟩ := hBsh x q hqLeM
              have h1 := PolyBound.eval_add_le (PolyBound.mk 4 1) (PolyBound.const 20) x.length
              have h2 := PolyBound.eval_add_le pMax tailQ x.length
              have h3 := PolyBound.eval_add_le bSA pTailQ x.length
              have h4 := PolyBound.eval_add_le Bsh (PolyBound.add bSA pTailQ) x.length
              have h4x : (PolyBound.mk 4 1).eval x.length = 4 * (x.length + 1) := by
                simp [PolyBound.eval]
              have hfQA : Bsh.eval x.length + bSA.eval x.length + pMax.eval x.length +
                  4 * (x.length + 1) + 20 ≤ fQA.eval x.length := by
                simp only [fQA, pTailQ, tailQ, PolyBound.eval_const, h4x] at h1 h2 h3 h4 ⊢; omega
              by_cases hlt : q.length < Nat.log2 x.length
              · have hcond1 : q.length + 1 ≤ Nat.log2 x.length := by omega
                have hhd : (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0)).headD false = true := by
                  simp [hcond1]
                obtain ⟨cPA, hcPA, hEPA⟩ := hPA x q hlt
                have hsnd : evalWordProg .snd (pairWord x q) ((pairWord x q).length + 1) =
                    some (q, (pairWord x q).length + 1) := by
                  simp [evalWordProg, chargeOut]
                have hBr := evalWordProg_comp hsnd hEPA (le_refl _)
                have hC := evalWordProg_cond_true (.comp .snd PA) .constFalse hEsh hhd hBr (le_refl _)
                exact ⟨_, by simp only [pairWord_length]; omega, hC⟩
              · have hcond0 : ¬(q.length + 1 ≤ Nat.log2 x.length) := by omega
                have hhd : (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0)).headD false = false := by
                  simp [hcond0]
                have hAqF : A q = false := hZeroA rfl q (by omega) hqLeM
                have hF : evalWordProg .constFalse (pairWord x q) 2 = some ([false], 2) := by
                  simp [evalWordProg, chargeOut]
                have hC := evalWordProg_cond_false (.comp .snd PA) .constFalse hEsh hhd hF (le_refl _)
                rw [← hAqF] at hC; exact ⟨_, by omega, hC⟩
            unfold WordProg.runBool at hRunA ⊢
            cases hEA : evalWordProg simA x (bSimA.eval x.length) with
            | none => rw [hEA] at hRunA; cases hRunA
            | some rA =>
                rcases rA with ⟨outA, sA⟩; rw [hEA] at hRunA; injection hRunA with hOA; dsimp only at hOA
                have hsA := evalWordProg_steps_le hEA
                have hCond := evalWordProg_cond_false simB simA hESw rfl
                  (evalWordProg_tight hEA) (le_refl _)
                have hLeMain : cSw + sA + 1 ≤ bMain.eval x.length := by
                  simp only [bMain]; omega
                rw [evalWordProg_mono hCond hLeMain]; exact congrArg some hOA
    | true =>
        have hMBx := hMB x; unfold OracleWordProg.run at hMBx
        cases hT : MB.runTrace B x (bB.eval x.length) with
        | none => rw [hT] at hMBx; cases hMBx
        | some rT =>
            rcases rT with ⟨ans, sM, qs⟩; rw [hT] at hMBx; injection hMBx with hAns; subst hAns
            have hQlen := oracleWordProg_query_length_le hT
            have hRunB := hSimB B x sM (C x) qs hT fun q hq => by
              have hqLeB : q.length ≤ bB.eval x.length := le_trans (hQlen.2 q hq) hQlen.1
              have hqLeM : q.length ≤ pMax.eval x.length := le_trans hqLeB (by omega)
              obtain ⟨csh, hcsh, hEsh⟩ := hBsh x q hqLeM
              have h1 := PolyBound.eval_add_le (PolyBound.mk 4 1) (PolyBound.const 20) x.length
              have h2 := PolyBound.eval_add_le pMax tailQ x.length
              have h3 := PolyBound.eval_add_le bSB pTailQ x.length
              have h4 := PolyBound.eval_add_le Bsh (PolyBound.add bSB pTailQ) x.length
              have h4x : (PolyBound.mk 4 1).eval x.length = 4 * (x.length + 1) := by
                simp [PolyBound.eval]
              have hfQB : Bsh.eval x.length + bSB.eval x.length + pMax.eval x.length +
                  4 * (x.length + 1) + 20 ≤ fQB.eval x.length := by
                simp only [fQB, pTailQ, tailQ, PolyBound.eval_const, h4x] at h1 h2 h3 h4 ⊢; omega
              by_cases hlt : q.length < Nat.log2 x.length
              · have hcond1 : q.length + 1 ≤ Nat.log2 x.length := by omega
                have hhd : (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0)).headD false = true := by
                  simp [hcond1]
                obtain ⟨cPB, hcPB, hEPB⟩ := hPB x q hlt
                have hsnd : evalWordProg .snd (pairWord x q) ((pairWord x q).length + 1) =
                    some (q, (pairWord x q).length + 1) := by
                  simp [evalWordProg, chargeOut]
                have hBr := evalWordProg_comp hsnd hEPB (le_refl _)
                have hC := evalWordProg_cond_true (.comp .snd PB) .constFalse hEsh hhd hBr (le_refl _)
                exact ⟨_, by simp only [pairWord_length]; omega, hC⟩
              · have hcond0 : ¬(q.length + 1 ≤ Nat.log2 x.length) := by omega
                have hhd : (natToWord (if q.length + 1 ≤ Nat.log2 x.length then 1 else 0)).headD false = false := by
                  simp [hcond0]
                have hBqF : B q = false := hZeroB rfl q (by omega) hqLeM
                have hF : evalWordProg .constFalse (pairWord x q) 2 = some ([false], 2) := by
                  simp [evalWordProg, chargeOut]
                have hC := evalWordProg_cond_false (.comp .snd PB) .constFalse hEsh hhd hF (le_refl _)
                rw [← hBqF] at hC; exact ⟨_, by omega, hC⟩
            unfold WordProg.runBool at hRunB ⊢
            cases hEB : evalWordProg simB x (bSimB.eval x.length) with
            | none => rw [hEB] at hRunB; cases hRunB
            | some rB =>
                rcases rB with ⟨outB, sB⟩; rw [hEB] at hRunB; injection hRunB with hOB; dsimp only at hOB
                have hsB := evalWordProg_steps_le hEB
                have hCond := evalWordProg_cond_true simB simA hESw rfl
                  (evalWordProg_tight hEB) (le_refl _)
                have hLeMain : cSw + sB + 1 ≤ bMain.eval x.length := by
                  simp only [bMain]; omega
                rw [evalWordProg_mono hCond hLeMain]; exact congrArg some hOB
  -- Patch the finitely many inputs `|x| < N₀` via `memListProg`
  let posShort : List Word := (wordsLtLength N₀).filter fun w => C w
  let isShortXStrict : WordProg :=
    .comp (.pair (.comp (.pair .lenBin (.constNat 1)) (.natOp .add)) (.constNat N₀)) (.natOp .le)
  let Pfinal : WordProg := .cond isShortXStrict (memListProg posShort) Pmain
  obtain ⟨Ksh, hKsh⟩ := memListProg_spec posShort
  let bTest : PolyBound := PolyBound.add (PolyBound.mk (30 * (N₀ + 6) * (N₀ + 6) + 100) 2) (PolyBound.const 50)
  let bKTest : PolyBound := PolyBound.add (PolyBound.mk Ksh 1) bTest
  let bFinal : PolyBound := PolyBound.add bMain bKTest
  refine ⟨Pfinal, bFinal, fun x => ?_⟩
  have hLenX : evalWordProg .lenBin x (x.length + 1) = some (natToWord x.length, x.length + 1) := by
    simp [evalWordProg, chargeOut]
  have hC1 : evalWordProg (.constNat 1) x 2 = some (natToWord 1, 2) := by
    simpa using evalWordProg_constNat 1 x
  have hP1 := evalWordProg_pair hLenX hC1 (le_refl _)
  set w1 := pairWord (natToWord x.length) (natToWord 1)
  have hAdd : evalWordProg (.natOp .add) w1 ((w1.length + 2) * (w1.length + 2)) =
      some (natToWord (x.length + 1), (w1.length + 2) * (w1.length + 2)) :=
    evalWordProg_natOp_pair .add x.length 1
  have hLHS := evalWordProg_comp hP1 hAdd (le_refl _)
  have hCN := evalWordProg_constNat N₀ x
  have hP2 := evalWordProg_pair hLHS hCN (le_refl _)
  set w2 := pairWord (natToWord (x.length + 1)) (natToWord N₀)
  have hLe : evalWordProg (.natOp .le) w2 ((w2.length + 2) * (w2.length + 2)) =
      some (natToWord (if x.length + 1 ≤ N₀ then 1 else 0), (w2.length + 2) * (w2.length + 2)) :=
    evalWordProg_natOp_pair .le (x.length + 1) N₀
  have hTest := evalWordProg_comp hP2 hLe (le_refl _)
  have hTestBound :
      ((x.length + 1 + 2 + w1.length + 1) + (w1.length + 2) * (w1.length + 2) + 1 +
        ((natToWord N₀).length + 1) + w2.length + 1) + (w2.length + 2) * (w2.length + 2) + 1 ≤
      (PolyBound.mk (30 * (N₀ + 6) * (N₀ + 6) + 100) 2).eval x.length := by
    have hL1 := natToWord_length_le_self x.length
    have hL2 := natToWord_length_le_self (x.length + 1)
    have hLN := natToWord_length_le_self N₀
    have hw1 : w1.length + 2 ≤ 4 * (x.length + 1) := by
      simp only [w1, pairWord_length, natToWord_one, List.length_singleton]; omega
    have hw2 : w2.length + 2 ≤ (N₀ + 6) * (x.length + 1) := by
      simp only [w2, pairWord_length]; nlinarith
    have hsq1 : (w1.length + 2) * (w1.length + 2) ≤ 16 * (x.length + 1) ^ 2 := by nlinarith
    have hsq2 : (w2.length + 2) * (w2.length + 2) ≤ (N₀ + 6) * (N₀ + 6) * (x.length + 1) ^ 2 := by
      have : (w2.length + 2) * (w2.length + 2) ≤ ((N₀ + 6) * (x.length + 1)) * ((N₀ + 6) * (x.length + 1)) :=
        Nat.mul_le_mul hw2 hw2
      nlinarith
    simp only [PolyBound.eval]
    have h1le : 1 ≤ (x.length + 1) ^ 2 := by nlinarith
    have hlin : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
    nlinarith
  have hF1 := PolyBound.eval_add_le (PolyBound.mk (30 * (N₀ + 6) * (N₀ + 6) + 100) 2)
    (PolyBound.const 50) x.length
  have hF2 := PolyBound.eval_add_le (PolyBound.mk Ksh 1) bTest x.length
  have hF3 := PolyBound.eval_add_le bMain bKTest x.length
  simp only [bFinal, bKTest, bTest, PolyBound.eval_const] at hF1 hF2 hF3 ⊢
  by_cases hlt : x.length < N₀
  · have hcond1 : x.length + 1 ≤ N₀ := by omega
    have hhd : (natToWord (if x.length + 1 ≤ N₀ then 1 else 0)).headD false = true := by
      simp [hcond1]
    obtain ⟨cm, hcm, hEm⟩ := hKsh x
    have hCond := evalWordProg_cond_true (memListProg posShort) Pmain hTest hhd hEm (le_refl _)
    have hMem : decide (x ∈ posShort) = C x := by
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, posShort, List.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨mem_wordsLtLength hlt, h⟩⟩
    unfold WordProg.runBool
    have hKev : Ksh * (x.length + 1) = (PolyBound.mk Ksh 1).eval x.length := by simp [PolyBound.eval]
    rw [evalWordProg_mono hCond (by omega)]; simp [hMem]
  · have hcond0 : ¬(x.length + 1 ≤ N₀) := by omega
    have hhd : (natToWord (if x.length + 1 ≤ N₀ then 1 else 0)).headD false = false := by
      simp [hcond0]
    have hMain := hMainGe x (by omega)
    unfold WordProg.runBool at hMain ⊢
    cases hEM : evalWordProg Pmain x (bMain.eval x.length) with
    | none => rw [hEM] at hMain; cases hMain
    | some rM =>
        rcases rM with ⟨outM, sM⟩; rw [hEM] at hMain; injection hMain with hOM; dsimp only at hOM
        have hsM := evalWordProg_steps_le hEM
        have hCond := evalWordProg_cond_false (memListProg posShort) Pmain hTest hhd
          (evalWordProg_tight hEM) (le_refl _)
        rw [evalWordProg_mono hCond (by omega)]; exact congrArg some hOM

end PNP.AS87
