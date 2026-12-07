/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bellare–Goldwasser (1994): Concrete Search-vs-Decision Model and Prefix Self-Reduction

This module builds the foundational clocked polynomial-time word-program, oracle-machine, and
`NP`-relation framework for **Mihir Bellare & Shafi Goldwasser (1994)**,
*"The Complexity of Decision Versus Search"*, *SIAM Journal on Computing* **23**(1):97–119
(`doi:10.1137/s0097539792228289`).

## Main Components

1. **Binary words, prefix-free pairing, and unary/binary codecs (Section 1).**
   Binary words `Word := List Bool`, decision languages `Lang := Word → Bool`, search relations
   `SearchRel := Word → Word → Bool`, self-delimiting pairing `pairWord`/`fstWord`/`sndWord`,
   unary lengths `unary n`, and LSB-first binary naturals `natOfBits`/`natToBits`.
2. **Concrete clocked `WordProg` and adaptive `OracleWordProg` algebra (Section 2).**
   A Cobham-style polynomial-time program algebra `WordProg` with explicit polynomial step cost
   `WordProg.cost`, universal polynomial clock theorem `WordProg.exists_clock`, and an adaptive
   polynomial-time oracle-machine algebra `OracleWordProg` with explicit query transcripts
   `OracleWordProg.queries`, transcript agreement (`eval_eq_of_oracle_agree`), and polynomial-time
   oracle inlining (`OracleWordProg.inline`).
3. **Complexity classes `P`, `FP`, `NP`, `UP`, `NPRelation`, and `FPReducesToDecision` (Section 3).**
   Defines `InFP`, `InP`, `InNP`, `InUP`, `NPRelation R`, induced decision language
   `decisionLang R := fun x => decide (∃ y, R x y = true)`, `SearchInFP R`,
   `FPReducesToDecision R` (`Search(R) ≤_T^p L_R` via `OracleWordProg`), and polynomial-time
   many-one reductions (`PolyManyOneRed`) and `NP`-completeness (`NPCompleteLang`).
4. **Classical positive side: prefix self-reduction and `CNF-SAT` (Section 4).**
   - Formalizes `DownwardSelfReducible` and `PrefixSelfReducible` `NP` relations, proving
     `bg94_self_reducible_search_reduces_to_decision`: every prefix-self-reducible `NP` relation
     satisfies `Search(R) ≤_T^p L_R` via bit-by-bit adaptive prefix querying.
   - Instantiates this concretely on `CNF-SAT` (`CNFFormula`, `cnfSatRel`, `cnfSatLang`,
     `cnfPrefixSatLang`) with an explicit `WordProg` CNF evaluator (`cnfEvalProg`), proving
     `cnfSatRel_isNPRelation` and `bg94_sat_search_reduces_to_decision` (`Search(SAT) ≤_T^p SAT`
     via variable-by-variable restriction queries).
   - Proves `bg94_np_complete_search_reduces_to_decision`: whenever `L_R` is `NP`-complete under
     polynomial-time many-one reductions (so the prefix-extension language of `R` reduces to `L_R`),
     `Search(R) ≤_T^p L_R` holds in `P^{L_R}`.
   - Proves the exact **Collapse Equivalence** (`bg94_p_eq_np_collapse_equiv`): `P = NP` implies
     every `NP` relation is solvable in `FP` (`∀ R, NPRelation R → SearchInFP R`), and conversely
     `∀ R, NPRelation R → SearchInFP R` implies `P = NP`.

## Scope Notes

- `WordProg` and `OracleWordProg` are concrete syntactic Cobham-style polynomial-time algebras
  with explicit step costs (`WordProg.cost`, `OracleWordProg.cost`) and finite query transcripts.
  Equivalence with multitape Turing machines is not mechanized; all complexity classes (`InP`,
  `InFP`, `InNP`, `InUP`, `FPReducesToDecision`) are defined natively over these clocked models.
-/

set_option autoImplicit false

namespace PNP.BG94

/-! ## Section 1: Binary Words, Prefix-Free Pairing, and Unary/Binary Codecs -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language as a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- A binary search relation on `(instance, witness)` word pairs. -/
abbrev SearchRel : Type := Word → Word → Bool

/-- Complement of a decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Reads the Boolean truth value of a word from its leading bit (`false` on `[]`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` on a singleton recovers its bit. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` on the empty word is `false`. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- Length of `unary n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- `unary (n + 1)` equals `true :: unary n`. -/
theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- `unary` is injective. -/
theorem unary_inj {m n : Nat} (h : unary m = unary n) : m = n := by
  have := congrArg List.length h
  simpa using this

/-- Every bit of `unary n` is `true`. -/
@[simp] theorem unary_all_id (n : Nat) : (unary n).all id = true := by
  induction n with
  | zero => rfl
  | succ n ih => simp [unary, List.replicate_succ]

/-- Bit-doubling prefix-free encoding of a word, terminated by `true`. -/
def dblBits : Word → Word
  | [] => [true]
  | b :: bs => false :: b :: dblBits bs

/-- Exact length of `dblBits w`. -/
@[simp] theorem dblBits_length (w : Word) : (dblBits w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => simp [dblBits, ih]; omega

/-- Self-delimiting pairing of two words. -/
def pairWord (x y : Word) : Word := dblBits x ++ y

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]

/-- Extracts the first component of a `pairWord`-encoded pair. -/
def fstWord : Word → Word
  | false :: b :: rest => b :: fstWord rest
  | _ => []

/-- Extracts the second component of a `pairWord`-encoded pair. -/
def sndWord : Word → Word
  | true :: rest => rest
  | false :: _ :: rest => sndWord rest
  | _ => []

/-- `fstWord` inverts `pairWord` on the left. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [pairWord, dblBits, List.cons_append, fstWord]
    exact congrArg (b :: ·) ih

/-- `sndWord` inverts `pairWord` on the right. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  induction x with
  | nil => rfl
  | cons b bs ih =>
    simp only [pairWord, dblBits, List.cons_append, sndWord]
    exact ih

/-- `pairWord` is injective. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ :=
  ⟨by simpa using congrArg fstWord h, by simpa using congrArg sndWord h⟩

/-- Length bound for `fstWord`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  match w with
  | [] => simp [fstWord]
  | [true] => simp [fstWord]
  | [false] => simp [fstWord]
  | true :: _ :: _ => simp [fstWord]
  | false :: b :: rest =>
    simp only [fstWord, List.length_cons]
    have ih := fstWord_length_le rest
    omega

/-- Length bound for `sndWord`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  match w with
  | [] => simp [sndWord]
  | true :: rest => simp [sndWord]
  | [false] => simp [sndWord]
  | false :: _ :: rest =>
    simp only [sndWord, List.length_cons]
    have ih := sndWord_length_le rest
    omega

/-- LSB-first binary decoding of a word to a natural number. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Canonical LSB-first binary encoding of a natural number (`0 ↦ []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => ((n + 1) % 2 == 1) :: natToBits ((n + 1) / 2)

/-- `natOfBits` inverts `natToBits`. -/
@[simp] theorem natOfBits_natToBits (n : Nat) : natOfBits (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits, natOfBits]
    | succ k =>
      have hlt : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      simp only [natToBits, natOfBits, ih _ hlt]
      rcases Nat.mod_two_eq_zero_or_one (k + 1) with hmod | hmod <;> simp [hmod] <;> omega

/-- Every word `w` satisfies `natOfBits w < 2 ^ w.length`. -/
theorem natOfBits_lt_two_pow (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Length bound: if `n < 2 ^ k` then `(natToBits n).length ≤ k`. -/
theorem natToBits_length_le_of_lt_two_pow : ∀ {k n : Nat}, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, 0, _ => by simp [natToBits]
  | 0, n + 1, h => by simp at h
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, n + 1, h => by
    simp only [natToBits, List.length_cons]
    have hdiv : (n + 1) / 2 < 2 ^ k := by
      rw [pow_succ] at h
      omega
    exact Nat.add_le_add_right (natToBits_length_le_of_lt_two_pow hdiv) 1

/-- Fixed-width `k`-bit LSB-first encoding of a natural number. -/
def fixedBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: fixedBits k (n / 2)

/-- Exact length of `fixedBits k n`. -/
@[simp] theorem fixedBits_length (k n : Nat) : (fixedBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [fixedBits, ih]

/-- `natOfBits (fixedBits k n) = n % 2 ^ k`. -/
theorem natOfBits_fixedBits (k n : Nat) : natOfBits (fixedBits k n) = n % 2 ^ k := by
  induction k generalizing n with
  | zero => simp [fixedBits, natOfBits, Nat.mod_one]
  | succ k ih =>
    simp only [fixedBits, natOfBits, ih, pow_succ']
    rw [Nat.mod_mul]
    rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h]

/-- `fixedBits k` is inverted by `natOfBits` on `[0, 2 ^ k)`. -/
theorem natOfBits_fixedBits_of_lt {k n : Nat} (h : n < 2 ^ k) : natOfBits (fixedBits k n) = n := by
  rw [natOfBits_fixedBits, Nat.mod_eq_of_lt h]

/-- `fixedBits` reconstructs any word from its length and `natOfBits`. -/
theorem fixedBits_natOfBits (w : Word) : fixedBits w.length (natOfBits w) = w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons, fixedBits, natOfBits]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.mul_mod_right,
        Nat.mul_div_right _ (by decide : 0 < 2)]
      simpa using ih
    | true =>
      have hmod : (1 + 2 * natOfBits bs) % 2 = 1 := by omega
      have hdiv : (1 + 2 * natOfBits bs) / 2 = natOfBits bs := by omega
      simp [hmod, hdiv, ih]

/-- Self-delimiting encoding of a list of words. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | x :: xs => true :: pairWord x (encodeWordList xs)

/-- Exact length of `encodeWordList (x :: xs)`. -/
@[simp] theorem encodeWordList_cons_length (x : Word) (xs : List Word) :
    (encodeWordList (x :: xs)).length = 2 * x.length + 2 + (encodeWordList xs).length := by
  simp [encodeWordList]; omega

/-- Decoder for `encodeWordList`. -/
def decodeWordList : Word → List Word
  | true :: rest =>
    let x := fstWord rest
    let tail := sndWord rest
    if _ : tail.length < (true :: rest).length then
      x :: decodeWordList tail
    else []
  | _ => []
termination_by w => w.length

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (xs : List Word) :
    decodeWordList (encodeWordList xs) = xs := by
  induction xs with
  | nil => simp [encodeWordList, decodeWordList]
  | cons x xs ih =>
    rw [encodeWordList, decodeWordList]
    simp only [fstWord_pairWord, sndWord_pairWord]
    have hlt : (encodeWordList xs).length < (true :: pairWord x (encodeWordList xs)).length := by
      simp [pairWord_length]; omega
    simp only [hlt, ↓reduceDIte, ih]

/-- Length of `decodeWordList w` is bounded by `w.length`. -/
theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  match w with
  | [] => simp [decodeWordList]
  | false :: _ => simp [decodeWordList]
  | true :: rest =>
    rw [decodeWordList]
    split_ifs with hlt
    · simp only [List.length_cons]
      have ih := decodeWordList_length_le (sndWord rest)
      have hs := sndWord_length_le rest
      omega
    · simp
termination_by w.length
decreasing_by exact hlt

/-- Every element in `decodeWordList w` has length at most `w.length`. -/
theorem mem_decodeWordList_length_le {w x : Word} (hx : x ∈ decodeWordList w) :
    x.length ≤ w.length := by
  match w with
  | [] => simp [decodeWordList] at hx
  | false :: _ => simp [decodeWordList] at hx
  | true :: rest =>
    rw [decodeWordList] at hx
    split_ifs at hx with hlt
    · simp only [List.mem_cons] at hx
      rcases hx with rfl | htail
      · have := fstWord_length_le rest; simp; omega
      · have ih := mem_decodeWordList_length_le htail
        have hs := sndWord_length_le rest
        simp; omega
    · simp at hx
termination_by w.length
decreasing_by exact hlt

/-! ## Section 2: Polynomial Bounds, Clocked `WordProg`, and Adaptive `OracleWordProg` -/

/-- Explicit monotone polynomial bound `n ↦ coeff * (n + 1) ^ deg` with `coeff ≥ 1`. -/
structure PolyBound where
  coeff : Nat
  deg : Nat
  coeff_pos : 0 < coeff := by decide

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- `PolyBound.eval` is always at least `1`. -/
theorem PolyBound.eval_pos (p : PolyBound) (n : Nat) : 1 ≤ p.eval n := by
  have hpow : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow p.deg (n + 1) (Nat.succ_pos n)
  have hmul : 1 * 1 ≤ p.coeff * (n + 1) ^ p.deg := Nat.mul_le_mul p.coeff_pos hpow
  simpa [PolyBound.eval] using hmul

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n :=
  Nat.mul_le_mul_left p.coeff (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) p.deg)

/-- Constant polynomial bound `c + 1`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c + 1, 0, Nat.succ_pos c⟩

/-- Evaluation of `PolyBound.const c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c + 1 := by
  simp [PolyBound.const, PolyBound.eval]

/-- Linear polynomial bound `n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1, Nat.succ_pos 0⟩

/-- Evaluation of `PolyBound.lin`. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.lin, PolyBound.eval]

/-- Sum majorant of two polynomial bounds. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg, Nat.add_pos_left p.coeff_pos q.coeff⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  have hp : p.eval n ≤ p.coeff * (n + 1) ^ max p.deg q.deg := Nat.mul_le_mul_left _ h1
  have hq : q.eval n ≤ q.coeff * (n + 1) ^ max p.deg q.deg := Nat.mul_le_mul_left _ h2
  calc p.eval n + q.eval n
      ≤ p.coeff * (n + 1) ^ max p.deg q.deg + q.coeff * (n + 1) ^ max p.deg q.deg :=
        Nat.add_le_add hp hq
    _ = (p.add q).eval n := by simp [PolyBound.add, PolyBound.eval, Nat.add_mul]

/-- Product of two polynomial bounds. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg, Nat.mul_pos p.coeff_pos q.coeff_pos⟩

/-- Exact evaluation of `p.mul q`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  simp only [PolyBound.mul, PolyBound.eval, pow_add]
  ring

/-- Composition majorant of two polynomial bounds. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg,
    Nat.mul_pos p.coeff_pos (Nat.pow_pos (Nat.succ_pos q.coeff))⟩

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow q.deg (n + 1) (Nat.succ_pos n)
  have hq1 : q.eval n + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    simp only [PolyBound.eval, Nat.add_mul, Nat.one_mul]
    omega
  have hpow : (q.eval n + 1) ^ p.deg ≤ ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left hq1 p.deg
  calc p.eval (q.eval n)
      = p.coeff * (q.eval n + 1) ^ p.deg := rfl
    _ ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.mul_le_mul_left _ hpow
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by rw [Nat.mul_pow]
    _ = (p.coeff * (q.coeff + 1) ^ p.deg) * (n + 1) ^ (p.deg * q.deg) := by
          rw [← pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]
    _ = (p.comp q).eval n := rfl

/-- Bounded forward length-clamped iteration helper for `WordProg`. -/
def iterUpEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, init => init.take clampLen
  | k + 1, init =>
    let prev := iterUpEval stepFn orig clampLen k init
    (stepFn (pairWord orig (pairWord (unary k) prev))).take clampLen

/-- Step-cost accumulator for `iterUpEval`. -/
def iterUpCost (stepFn : Word → Word) (stepCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, init => init.length + 1
  | k + 1, init =>
    let prev := iterUpEval stepFn orig clampLen k init
    iterUpCost stepFn stepCost orig clampLen k init +
      stepCost (pairWord orig (pairWord (unary k) prev)) + clampLen + 1

/-- Output length of `iterUpEval` is always bounded by `clampLen`. -/
theorem iterUpEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word), (iterUpEval stepFn orig clampLen k init).length ≤ clampLen
  | 0, init => by simp [iterUpEval]
  | k + 1, init => by simp [iterUpEval]

/-- Concrete Cobham-style polynomial-time word-program algebra. Every program terminates with
explicitly bounded polynomial step cost (`WordProg.exists_clock`). -/
inductive WordProg : Type where
  | id : WordProg
  | const : Word → WordProg
  | comp : WordProg → WordProg → WordProg
  | pair : WordProg → WordProg → WordProg
  | fst : WordProg
  | snd : WordProg
  | ite : WordProg → WordProg → WordProg → WordProg
  | app : WordProg → WordProg → WordProg
  | eqW : WordProg → WordProg → WordProg
  | lenLt : WordProg → WordProg → WordProg
  | unaryLen : WordProg → WordProg
  | mulLen : WordProg → WordProg → WordProg
  | takeW : WordProg → WordProg → WordProg
  | dropW : WordProg → WordProg → WordProg
  | getBit : WordProg → WordProg → WordProg
  | testBitU : WordProg → WordProg → WordProg
  | lenList : WordProg → WordProg
  | nthList : WordProg → WordProg → WordProg
  | allList : WordProg → WordProg
  | anyList : WordProg → WordProg
  | iterUp : WordProg → WordProg → WordProg → WordProg → WordProg

/-- Denotational semantics of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .comp p q, w => p.eval (q.eval w)
  | .pair p q, w => pairWord (p.eval w) (q.eval w)
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .ite c t e, w => if wordToBool (c.eval w) then t.eval w else e.eval w
  | .app p q, w => p.eval w ++ q.eval w
  | .eqW p q, w => [decide (p.eval w = q.eval w)]
  | .lenLt p q, w => [decide ((p.eval w).length < (q.eval w).length)]
  | .unaryLen p, w => unary (p.eval w).length
  | .mulLen p q, w => unary ((p.eval w).length * (q.eval w).length)
  | .takeW p q, w => (q.eval w).take (p.eval w).length
  | .dropW p q, w => (q.eval w).drop (p.eval w).length
  | .getBit p q, w => [(q.eval w).getD (p.eval w).length false]
  | .testBitU p q, w => [(q.eval w).length.testBit (p.eval w).length]
  | .lenList p, w => unary (decodeWordList (p.eval w)).length
  | .nthList p q, w => (decodeWordList (q.eval w)).getD (p.eval w).length []
  | .allList pred, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    [xs.all fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .anyList pred, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    [xs.any fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .iterUp b c i s, w =>
    iterUpEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)

/-- Boolean acceptance of a `WordProg`. -/
def WordProg.accepts (p : WordProg) (w : Word) : Bool :=
  wordToBool (p.eval w)

/-- Explicit polynomial step-cost model for `WordProg`. -/
def WordProg.cost : WordProg → Word → Nat
  | .id, w => w.length + 1
  | .const c, _ => c.length + 1
  | .comp p q, w => q.cost w + p.cost (q.eval w) + 1
  | .pair p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + (q.eval w).length + 2
  | .fst, w => w.length + 1
  | .snd, w => w.length + 1
  | .ite c t e, w => c.cost w + (if wordToBool (c.eval w) then t.cost w else e.cost w) + 1
  | .app p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .eqW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenLt p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .unaryLen p, w => p.cost w + (p.eval w).length + 1
  | .mulLen p q, w => p.cost w + q.cost w + (p.eval w).length * (q.eval w).length + 1
  | .takeW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .dropW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .getBit p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .testBitU p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenList p, w => p.cost w + (p.eval w).length + 1
  | .nthList p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .allList pred, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    w.length + 1 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .anyList pred, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    w.length + 1 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .iterUp b c i s, w =>
    b.cost w + c.cost w + i.cost w +
      iterUpCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) + 1

private theorem list_sum_map_le {α : Type} (xs : List α) (f : α → Nat) (B : Nat)
    (hB : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have ha := hB a (List.mem_cons_self ..)
    have has := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

private theorem iterUpCost_le (stepFn : Word → Word) (stepCost : Word → Nat) (orig : Word)
    (clampLen : Nat) (B : Nat) :
    ∀ (k : Nat) (init : Word),
      (∀ j < k, ∀ acc : Word, acc.length ≤ clampLen →
        stepCost (pairWord orig (pairWord (unary j) acc)) ≤ B) →
      iterUpCost stepFn stepCost orig clampLen k init ≤
        init.length + 1 + k * (B + clampLen + 1)
  | 0, init, _ => by simp [iterUpCost]
  | k + 1, init, hB => by
    rw [iterUpCost]
    have ih := iterUpCost_le stepFn stepCost orig clampLen B k init
      (fun j hj acc hacc => hB j (Nat.lt_succ_of_lt hj) acc hacc)
    have hstep := hB k (Nat.lt_succ_self k) (iterUpEval stepFn orig clampLen k init)
      (iterUpEval_length_le stepFn orig clampLen k init)
    simp only [Nat.add_mul, Nat.one_mul]
    omega

/-- **Universal Polynomial Clock Theorem for `WordProg`:**
Every `WordProg` admits an explicit `PolyBound` simultaneously dominating its output length and
step cost on every input. -/
theorem WordProg.exists_clock (p : WordProg) :
    ∃ pb : PolyBound, ∀ w : Word,
      (p.eval w).length ≤ pb.eval w.length ∧ p.cost w ≤ pb.eval w.length := by
  induction p with
  | id =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    simp [WordProg.eval, WordProg.cost]
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const]
    exact ⟨by omega, by omega⟩
  | comp p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨(Pq.add (Pp.comp Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hq := hPq w
    have hp := hPp (q.eval w)
    have hcomp : Pp.eval (q.eval w).length ≤ (Pp.comp Pq).eval w.length :=
      le_trans (Pp.mono hq.1) (Pp.eval_comp_le Pq w.length)
    have hsum1 := Pq.eval_add_le (Pp.comp Pq) w.length
    have hsum2 := (Pq.add (Pp.comp Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | pair p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pp.add Pq)).add (Pq.add (PolyBound.const 2)), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pp.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pp.add Pq) w.length
    have h4 := Pq.eval_add_le (PolyBound.const 2) w.length
    have h5 := ((Pp.add Pp).add (Pp.add Pq)).eval_add_le (Pq.add (PolyBound.const 2)) w.length
    simp only [WordProg.eval, WordProg.cost, pairWord_length, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | fst =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := fstWord_length_le w
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_lin]
    exact ⟨by omega, by omega⟩
  | snd =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := sndWord_length_le w
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_lin]
    exact ⟨by omega, by omega⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨Pc, hPc⟩ := ihc
    obtain ⟨Pt, hPt⟩ := iht
    obtain ⟨Pe, hPe⟩ := ihe
    refine ⟨(Pc.add (Pt.add Pe)).add (PolyBound.const 1), fun w => ?_⟩
    have hc := hPc w
    have ht := hPt w
    have he := hPe w
    have h1 := Pt.eval_add_le Pe w.length
    have h2 := Pc.eval_add_le (Pt.add Pe) w.length
    have h3 := (Pc.add (Pt.add Pe)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    split_ifs <;> exact ⟨by omega, by omega⟩
  | app p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_append, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | eqW p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | lenLt p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | unaryLen p ihp =>
    obtain ⟨Pp, hPp⟩ := ihp
    refine ⟨(Pp.add Pp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, unary_length, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | mulLen p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pq).add (Pp.mul Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have hmul : (p.eval w).length * (q.eval w).length ≤ (Pp.mul Pq).eval w.length := by
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul hp.1 hq.1
    have h1 := Pp.eval_add_le Pq w.length
    have h2 := (Pp.add Pq).eval_add_le (Pp.mul Pq) w.length
    have h3 := ((Pp.add Pq).add (Pp.mul Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, unary_length, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | takeW p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    have ht : ((q.eval w).take (p.eval w).length).length ≤ (q.eval w).length := by simp
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | dropW p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    have hd : ((q.eval w).drop (p.eval w).length).length ≤ (q.eval w).length := by simp
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | getBit p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | testBitU p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | lenList p ihp =>
    obtain ⟨Pp, hPp⟩ := ihp
    refine ⟨(Pp.add Pp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hdec := decodeWordList_length_le (p.eval w)
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le (PolyBound.const 1) w.length
    simp only [WordProg.eval, WordProg.cost, unary_length, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | nthList p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 1) w.length
    have hnth : ((decodeWordList (q.eval w)).getD (p.eval w).length []).length ≤
        (q.eval w).length := by
      rw [List.getD_eq_getElem?_getD]
      cases hget : (decodeWordList (q.eval w))[(p.eval w).length]? with
      | none => simp
      | some elem =>
        simp only [Option.getD_some]
        exact mem_decodeWordList_length_le (List.mem_of_getElem? hget)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | allList pred ih =>
    obtain ⟨Pp, hPp⟩ := ih
    let InB : PolyBound := ⟨3, 1, by decide⟩
    let StepB := (Pp.comp InB).add (PolyBound.const 1)
    refine ⟨PolyBound.lin.add (PolyBound.lin.mul StepB), fun w => ?_⟩
    have hsum : ((decodeWordList (sndWord w)).map fun x => pred.cost (pairWord (fstWord w) x) + 1).sum ≤
        (decodeWordList (sndWord w)).length * StepB.eval w.length := by
      apply list_sum_map_le
      intro x hx
      have hfst := fstWord_length_le w
      have hxlen : x.length ≤ w.length :=
        le_trans (mem_decodeWordList_length_le hx) (sndWord_length_le w)
      have hin : (pairWord (fstWord w) x).length ≤ InB.eval w.length := by
        simp only [pairWord_length, InB, PolyBound.eval, pow_one]; omega
      have hc := le_trans (hPp _).2 (le_trans (Pp.mono hin) (Pp.eval_comp_le InB w.length))
      have hs := (Pp.comp InB).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hs
      dsimp only [StepB]; omega
    have hlen_xs : (decodeWordList (sndWord w)).length ≤ w.length :=
      le_trans (decodeWordList_length_le _) (sndWord_length_le w)
    have hmul : (decodeWordList (sndWord w)).length * StepB.eval w.length ≤
        (PolyBound.lin.mul StepB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd := PolyBound.lin.eval_add_le (PolyBound.lin.mul StepB) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_lin] at *
    exact ⟨by omega, by omega⟩
  | anyList pred ih =>
    obtain ⟨Pp, hPp⟩ := ih
    let InB : PolyBound := ⟨3, 1, by decide⟩
    let StepB := (Pp.comp InB).add (PolyBound.const 1)
    refine ⟨PolyBound.lin.add (PolyBound.lin.mul StepB), fun w => ?_⟩
    have hsum : ((decodeWordList (sndWord w)).map fun x => pred.cost (pairWord (fstWord w) x) + 1).sum ≤
        (decodeWordList (sndWord w)).length * StepB.eval w.length := by
      apply list_sum_map_le
      intro x hx
      have hfst := fstWord_length_le w
      have hxlen : x.length ≤ w.length :=
        le_trans (mem_decodeWordList_length_le hx) (sndWord_length_le w)
      have hin : (pairWord (fstWord w) x).length ≤ InB.eval w.length := by
        simp only [pairWord_length, InB, PolyBound.eval, pow_one]; omega
      have hc := le_trans (hPp _).2 (le_trans (Pp.mono hin) (Pp.eval_comp_le InB w.length))
      have hs := (Pp.comp InB).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hs
      dsimp only [StepB]; omega
    have hlen_xs : (decodeWordList (sndWord w)).length ≤ w.length :=
      le_trans (decodeWordList_length_le _) (sndWord_length_le w)
    have hmul : (decodeWordList (sndWord w)).length * StepB.eval w.length ≤
        (PolyBound.lin.mul StepB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd := PolyBound.lin.eval_add_le (PolyBound.lin.mul StepB) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_singleton, PolyBound.eval_lin] at *
    exact ⟨by omega, by omega⟩
  | iterUp b c i s ihb ihc ihi ihs =>
    obtain ⟨Pb, hPb⟩ := ihb
    obtain ⟨Pc, hPc⟩ := ihc
    obtain ⟨Pi, hPi⟩ := ihi
    obtain ⟨Ps, hPs⟩ := ihs
    let InB := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).add (Pc.add (PolyBound.const 2))
    let StepB := ((Ps.comp InB).add Pc).add (PolyBound.const 1)
    let Base := (Pb.add Pc).add (Pi.add Pi)
    refine ⟨(Base.add (Pb.mul StepB)).add (PolyBound.const 2), fun w => ?_⟩
    have hb := hPb w
    have hc := hPc w
    have hi := hPi w
    have hIn : ∀ j < (b.eval w).length, ∀ acc : Word, acc.length ≤ (c.eval w).length →
        (pairWord w (pairWord (unary j) acc)).length ≤ InB.eval w.length := by
      intro j hj acc hacc
      have h1 := PolyBound.lin.eval_add_le PolyBound.lin w.length
      have h2 := Pb.eval_add_le Pb w.length
      have h3 := (PolyBound.lin.add PolyBound.lin).eval_add_le (Pb.add Pb) w.length
      have h4 := Pc.eval_add_le (PolyBound.const 2) w.length
      have h5 := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).eval_add_le
        (Pc.add (PolyBound.const 2)) w.length
      simp only [InB, pairWord_length, unary_length, PolyBound.eval_lin, PolyBound.eval_const] at *
      omega
    have hIterCost : iterUpCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
        (i.eval w).length + 1 + (b.eval w).length * StepB.eval w.length := by
      have hraw := iterUpCost_le s.eval s.cost w (c.eval w).length ((Ps.comp InB).eval w.length)
        (b.eval w).length (i.eval w) (fun j hj acc hacc =>
          le_trans (hPs _).2 (le_trans (Ps.mono (hIn j hj acc hacc)) (Ps.eval_comp_le InB w.length)))
      have hs1 := (Ps.comp InB).eval_add_le Pc w.length
      have hs2 := ((Ps.comp InB).add Pc).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hs2
      have hstep : (Ps.comp InB).eval w.length + (c.eval w).length + 1 ≤ StepB.eval w.length := by
        dsimp only [StepB]; omega
      have hmul := Nat.mul_le_mul_left (b.eval w).length hstep
      omega
    have hIterLen := iterUpEval_length_le s.eval w (c.eval w).length (b.eval w).length (i.eval w)
    have hBase1 := Pb.eval_add_le Pc w.length
    have hBase2 := Pi.eval_add_le Pi w.length
    have hBase3 := (Pb.add Pc).eval_add_le (Pi.add Pi) w.length
    have hBase_ge : Pb.eval w.length + Pc.eval w.length + 2 * Pi.eval w.length ≤ Base.eval w.length := by
      dsimp only [Base]; omega
    have hMul : (b.eval w).length * StepB.eval w.length ≤ (Pb.mul StepB).eval w.length := by
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul_right _ hb.1
    have hTot1 := Base.eval_add_le (Pb.mul StepB) w.length
    have hTot2 := (Base.add (Pb.mul StepB)).eval_add_le (PolyBound.const 2) w.length
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩

/-! ### Derived `WordProg` Combinators -/

/-- Boolean negation combinator on `WordProg`. -/
def WordProg.notB (p : WordProg) : WordProg :=
  .ite p (.const [false]) (.const [true])

/-- Exact acceptance of `WordProg.notB`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    p.notB.accepts w = !p.accepts w := by
  unfold WordProg.notB WordProg.accepts
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- Boolean conjunction combinator on `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg :=
  .ite p (.ite q (.const [true]) (.const [false])) (.const [false])

/-- Exact acceptance of `WordProg.andB`. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  unfold WordProg.andB WordProg.accepts
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- Boolean disjunction combinator on `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg :=
  .ite p (.const [true]) (.ite q (.const [true]) (.const [false]))

/-- Exact acceptance of `WordProg.orB`. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  unfold WordProg.orB WordProg.accepts
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- Syntactic `WordProg` computing `unary ((|w| + 1) ^ k)`. -/
def powUnaryProg : Nat → WordProg
  | 0 => .const [true]
  | k + 1 => .mulLen (.app (.unaryLen .id) (.const [true])) (powUnaryProg k)

/-- Exact evaluation of `powUnaryProg k`. -/
@[simp] theorem powUnaryProg_eval (k : Nat) (w : Word) :
    (powUnaryProg k).eval w = unary ((w.length + 1) ^ k) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [powUnaryProg, WordProg.eval, ih, List.length_append, unary_length,
      List.length_singleton, pow_succ']

/-- Syntactic `WordProg` computing `unary (pb.eval |w|)`. -/
def polyUnaryProg (pb : PolyBound) : WordProg :=
  .mulLen (.const (unary pb.coeff)) (powUnaryProg pb.deg)

/-- Exact evaluation of `polyUnaryProg pb`. -/
@[simp] theorem polyUnaryProg_eval (pb : PolyBound) (w : Word) :
    (polyUnaryProg pb).eval w = unary (pb.eval w.length) := by
  simp [polyUnaryProg, WordProg.eval, PolyBound.eval]

/-- Bounded adaptive oracle iteration helper for `OracleWordProg`. -/
def oracleIterEval (O : Lang) (stepFn : Lang → Word → Word) (orig : Word) (clampLen : Nat) :
    Nat → Word → Word
  | 0, init => init.take clampLen
  | k + 1, init =>
    let prev := oracleIterEval O stepFn orig clampLen k init
    (stepFn O (pairWord orig (pairWord (unary k) prev))).take clampLen

/-- Query-transcript accumulator for `oracleIterEval`. -/
def oracleIterQueries (O : Lang) (stepFn : Lang → Word → Word)
    (stepQ : Lang → Word → List Word) (orig : Word) (clampLen : Nat) :
    Nat → Word → List Word
  | 0, _ => []
  | k + 1, init =>
    let prev := oracleIterEval O stepFn orig clampLen k init
    oracleIterQueries O stepFn stepQ orig clampLen k init ++
      stepQ O (pairWord orig (pairWord (unary k) prev))

/-- Output length of `oracleIterEval` is always bounded by `clampLen`. -/
theorem oracleIterEval_length_le (O : Lang) (stepFn : Lang → Word → Word) (orig : Word)
    (clampLen : Nat) :
    ∀ (k : Nat) (init : Word), (oracleIterEval O stepFn orig clampLen k init).length ≤ clampLen
  | 0, init => by simp [oracleIterEval]
  | k + 1, init => by simp [oracleIterEval]

/-- Concrete adaptive polynomial-time decision-oracle machine algebra (`P^O` / `FP^O`).
Queries a Boolean decision oracle `O : Lang` adaptively, including inside bounded length-clamped
iteration `iterUp`, with an explicit query transcript and polynomial query-count bound. -/
inductive OracleWordProg : Type where
  | pure : WordProg → OracleWordProg
  | comp : OracleWordProg → OracleWordProg → OracleWordProg
  | pair : OracleWordProg → OracleWordProg → OracleWordProg
  | ite : OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg
  | query : OracleWordProg → OracleWordProg
  | iterUp : WordProg → WordProg → OracleWordProg → OracleWordProg → OracleWordProg

/-- Denotational semantics of `OracleWordProg` relative to Boolean oracle `O : Lang`. -/
def OracleWordProg.eval (O : Lang) : OracleWordProg → Word → Word
  | .pure p, w => p.eval w
  | .comp p q, w => p.eval O (q.eval O w)
  | .pair p q, w => pairWord (p.eval O w) (q.eval O w)
  | .ite c t e, w => if wordToBool (c.eval O w) then t.eval O w else e.eval O w
  | .query q, w => [O (q.eval O w)]
  | .iterUp b c i s, w =>
    oracleIterEval O s.eval w (c.eval w).length (b.eval w).length (i.eval O w)

/-- Boolean acceptance of an `OracleWordProg` relative to `O`. -/
def OracleWordProg.accepts (O : Lang) (p : OracleWordProg) (w : Word) : Bool :=
  wordToBool (p.eval O w)

/-- Exact list of oracle queries issued during `p.eval O w`. -/
def OracleWordProg.queries (O : Lang) : OracleWordProg → Word → List Word
  | .pure _, _ => []
  | .comp p q, w => q.queries O w ++ p.queries O (q.eval O w)
  | .pair p q, w => p.queries O w ++ q.queries O w
  | .ite c t e, w => c.queries O w ++ (if wordToBool (c.eval O w) then t.queries O w else e.queries O w)
  | .query q, w => q.queries O w ++ [q.eval O w]
  | .iterUp b c i s, w =>
    i.queries O w ++ oracleIterQueries O s.eval s.queries w (c.eval w).length (b.eval w).length (i.eval O w)

private theorem oracleIter_agree (O₁ O₂ : Lang) (stepFn : Lang → Word → Word)
    (stepQ : Lang → Word → List Word) (orig : Word) (clampLen : Nat)
    (hstep : ∀ w, (∀ q ∈ stepQ O₁ w, O₁ q = O₂ q) →
      stepFn O₁ w = stepFn O₂ w ∧ stepQ O₁ w = stepQ O₂ w) :
    ∀ (k : Nat) (init : Word),
      (∀ q ∈ oracleIterQueries O₁ stepFn stepQ orig clampLen k init, O₁ q = O₂ q) →
      oracleIterEval O₁ stepFn orig clampLen k init = oracleIterEval O₂ stepFn orig clampLen k init ∧
      oracleIterQueries O₁ stepFn stepQ orig clampLen k init =
        oracleIterQueries O₂ stepFn stepQ orig clampLen k init
  | 0, init, _ => ⟨rfl, rfl⟩
  | k + 1, init, hagree => by
    have hprev_ag : ∀ q ∈ oracleIterQueries O₁ stepFn stepQ orig clampLen k init, O₁ q = O₂ q :=
      fun q hq => hagree q (List.mem_append_left _ hq)
    obtain ⟨heval_k, hq_k⟩ := oracleIter_agree O₁ O₂ stepFn stepQ orig clampLen hstep k init hprev_ag
    have hcur_ag : ∀ q ∈ stepQ O₁ (pairWord orig (pairWord (unary k)
        (oracleIterEval O₁ stepFn orig clampLen k init))), O₁ q = O₂ q :=
      fun q hq => hagree q (List.mem_append_right _ hq)
    obtain ⟨hstep_e, hstep_q⟩ := hstep _ hcur_ag
    refine ⟨?_, ?_⟩
    · simp only [oracleIterEval, ← heval_k, hstep_e]
    · simp only [oracleIterQueries, ← heval_k, hq_k, hstep_q]

/-- **Transcript Agreement Lemma:** if two oracles `O₁, O₂` agree on every query asked during
`p.eval O₁ w`, then `p` produces the identical output and identical query transcript under `O₂`. -/
theorem OracleWordProg.eval_and_queries_eq_of_agree (p : OracleWordProg) (O₁ O₂ : Lang) (w : Word)
    (hagree : ∀ q ∈ p.queries O₁ w, O₁ q = O₂ q) :
    p.eval O₁ w = p.eval O₂ w ∧ p.queries O₁ w = p.queries O₂ w := by
  induction p generalizing w with
  | pure f => exact ⟨rfl, rfl⟩
  | comp p q ihp ihq =>
    have hq_ag : ∀ u ∈ q.queries O₁ w, O₁ u = O₂ u :=
      fun u hu => hagree u (List.mem_append_left _ hu)
    obtain ⟨hqe, hqq⟩ := ihq w hq_ag
    have hp_ag : ∀ u ∈ p.queries O₁ (q.eval O₁ w), O₁ u = O₂ u :=
      fun u hu => hagree u (List.mem_append_right _ hu)
    obtain ⟨hpe, hpq⟩ := ihp (q.eval O₁ w) hp_ag
    refine ⟨?_, ?_⟩
    · simp only [OracleWordProg.eval, ← hqe, hpe]
    · simp only [OracleWordProg.queries, ← hqe, hqq, hpq]
  | pair p q ihp ihq =>
    obtain ⟨hpe, hpq⟩ := ihp w (fun u hu => hagree u (List.mem_append_left _ hu))
    obtain ⟨hqe, hqq⟩ := ihq w (fun u hu => hagree u (List.mem_append_right _ hu))
    exact ⟨by simp [OracleWordProg.eval, hpe, hqe], by simp [OracleWordProg.queries, hpq, hqq]⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨hce, hcq⟩ := ihc w (fun u hu => hagree u (List.mem_append_left _ hu))
    by_cases hcond : wordToBool (c.eval O₁ w) = true
    · have hcond2 : wordToBool (c.eval O₂ w) = true := hce ▸ hcond
      obtain ⟨hte, htq⟩ := iht w (fun u hu =>
        hagree u (by simp [OracleWordProg.queries, hcond, hu]))
      exact ⟨by simp [OracleWordProg.eval, hcond, hcond2, hte],
             by simp [OracleWordProg.queries, hcond, hcond2, hcq, htq]⟩
    · have hcond1 : wordToBool (c.eval O₁ w) = false := Bool.eq_false_iff.mpr hcond
      have hcond2 : wordToBool (c.eval O₂ w) = false := hce ▸ hcond1
      obtain ⟨hee, heq⟩ := ihe w (fun u hu =>
        hagree u (by simp [OracleWordProg.queries, hcond1, hu]))
      exact ⟨by simp [OracleWordProg.eval, hcond1, hcond2, hee],
             by simp [OracleWordProg.queries, hcond1, hcond2, hcq, heq]⟩
  | query q ihq =>
    obtain ⟨hqe, hqq⟩ := ihq w (fun u hu => hagree u (List.mem_append_left _ hu))
    have hself : O₁ (q.eval O₁ w) = O₂ (q.eval O₁ w) :=
      hagree _ (by simp [OracleWordProg.queries])
    exact ⟨by simp [OracleWordProg.eval, ← hqe, hself],
           by simp [OracleWordProg.queries, ← hqe, hqq]⟩
  | iterUp b c i s ihi ihs =>
    obtain ⟨hie, hiq⟩ := ihi w (fun u hu => hagree u (List.mem_append_left _ hu))
    have hiter_ag : ∀ u ∈ oracleIterQueries O₁ s.eval s.queries w (c.eval w).length
        (b.eval w).length (i.eval O₁ w), O₁ u = O₂ u :=
      fun u hu => hagree u (List.mem_append_right _ hu)
    obtain ⟨he, hq⟩ := oracleIter_agree O₁ O₂ s.eval s.queries w (c.eval w).length
      (fun u hu => ihs u hu) (b.eval w).length (i.eval O₁ w) hiter_ag
    exact ⟨by simp only [OracleWordProg.eval, ← hie, he],
           by simp only [OracleWordProg.queries, ← hie, hiq, hq]⟩

/-- Every `OracleWordProg` has an oracle-independent polynomial bound simultaneously dominating
its output length and query count on every input and every Boolean oracle `O`. -/
theorem OracleWordProg.exists_poly_bound (p : OracleWordProg) :
    ∃ pb : PolyBound, ∀ (O : Lang) (w : Word),
      (p.eval O w).length ≤ pb.eval w.length ∧ (p.queries O w).length ≤ pb.eval w.length := by
  induction p with
  | pure f =>
    obtain ⟨Pf, hPf⟩ := f.exists_clock
    refine ⟨Pf, fun O w => ⟨(hPf w).1, by simp [OracleWordProg.queries]⟩⟩
  | comp p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pq.add (Pp.comp Pq), fun O w => ?_⟩
    have hq := hPq O w
    have hp := hPp O (q.eval O w)
    have hcomp : Pp.eval (q.eval O w).length ≤ (Pp.comp Pq).eval w.length :=
      le_trans (Pp.mono hq.1) (Pp.eval_comp_le Pq w.length)
    have hadd := Pq.eval_add_le (Pp.comp Pq) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append]
    exact ⟨by omega, by omega⟩
  | pair p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add Pq).add (PolyBound.const 1), fun O w => ?_⟩
    have hp := hPp O w
    have hq := hPq O w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le Pq w.length
    have h3 := ((Pp.add Pp).add Pq).eval_add_le (PolyBound.const 1) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, pairWord_length, List.length_append,
      PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨Pc, hPc⟩ := ihc
    obtain ⟨Pt, hPt⟩ := iht
    obtain ⟨Pe, hPe⟩ := ihe
    refine ⟨Pc.add (Pt.add Pe), fun O w => ?_⟩
    have hc := hPc O w
    have ht := hPt O w
    have he := hPe O w
    have h1 := Pt.eval_add_le Pe w.length
    have h2 := Pc.eval_add_le (Pt.add Pe) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append]
    split_ifs <;> exact ⟨by omega, by omega⟩
  | query q ihq =>
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨Pq.add (PolyBound.const 1), fun O w => ?_⟩
    have hq := hPq O w
    have h1 := Pq.eval_add_le (PolyBound.const 1) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_singleton,
      List.length_append, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | iterUp b c i s ihi ihs =>
    obtain ⟨Pb, hPb⟩ := b.exists_clock
    obtain ⟨Pc, hPc⟩ := c.exists_clock
    obtain ⟨Pi, hPi⟩ := ihi
    obtain ⟨Ps, hPs⟩ := ihs
    let InB := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).add (Pc.add (PolyBound.const 2))
    let StepQ := Ps.comp InB
    refine ⟨(Pc.add Pi).add (Pb.mul StepQ), fun O w => ?_⟩
    have hb := hPb w
    have hc := hPc w
    have hi := hPi O w
    have hIn : ∀ j < (b.eval w).length, ∀ acc : Word, acc.length ≤ (c.eval w).length →
        (pairWord w (pairWord (unary j) acc)).length ≤ InB.eval w.length := by
      intro j hj acc hacc
      have h1 := PolyBound.lin.eval_add_le PolyBound.lin w.length
      have h2 := Pb.eval_add_le Pb w.length
      have h3 := (PolyBound.lin.add PolyBound.lin).eval_add_le (Pb.add Pb) w.length
      have h4 := Pc.eval_add_le (PolyBound.const 2) w.length
      have h5 := ((PolyBound.lin.add PolyBound.lin).add (Pb.add Pb)).eval_add_le
        (Pc.add (PolyBound.const 2)) w.length
      simp only [InB, pairWord_length, unary_length, PolyBound.eval_lin, PolyBound.eval_const] at *
      omega
    have hIterQ : ∀ k ≤ (b.eval w).length,
        (oracleIterQueries O s.eval s.queries w (c.eval w).length k (i.eval O w)).length ≤
          k * StepQ.eval w.length := by
      intro k hk
      induction k with
      | zero => simp [oracleIterQueries]
      | succ k ih =>
        rw [oracleIterQueries, List.length_append]
        have ih' := ih (by omega)
        have hstep := (hPs O (pairWord w (pairWord (unary k)
          (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w))))).2
        have hin := hIn k (by omega)
          (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w))
          (oracleIterEval_length_le O s.eval w (c.eval w).length k (i.eval O w))
        have hcomp : Ps.eval (pairWord w (pairWord (unary k)
            (oracleIterEval O s.eval w (c.eval w).length k (i.eval O w)))).length ≤
            StepQ.eval w.length :=
          le_trans (Ps.mono hin) (Ps.eval_comp_le InB w.length)
        simp only [Nat.add_mul, Nat.one_mul]
        omega
    have hIterLen := oracleIterEval_length_le O s.eval w (c.eval w).length (b.eval w).length (i.eval O w)
    have hQ := hIterQ (b.eval w).length (le_refl _)
    have hMul : (b.eval w).length * StepQ.eval w.length ≤ (Pb.mul StepQ).eval w.length := by
      rw [PolyBound.eval_mul]
      exact Nat.mul_le_mul_right _ hb.1
    have h1 := Pc.eval_add_le Pi w.length
    have h2 := (Pc.add Pi).eval_add_le (Pb.mul StepQ) w.length
    simp only [OracleWordProg.eval, OracleWordProg.queries, List.length_append]
    exact ⟨by omega, by omega⟩

/-- Exact polynomial-time oracle inlining: replacing every oracle query by a `WordProg` `D`
compiles an `OracleWordProg` into a pure `WordProg`. -/
def OracleWordProg.inline (D : WordProg) : OracleWordProg → WordProg
  | .pure p => p
  | .comp p q => .comp (p.inline D) (q.inline D)
  | .pair p q => .pair (p.inline D) (q.inline D)
  | .ite c t e => .ite (c.inline D) (t.inline D) (e.inline D)
  | .query q => .ite (.comp D (q.inline D)) (.const [true]) (.const [false])
  | .iterUp b c i s => .iterUp b c (i.inline D) (s.inline D)

private theorem inline_iter_eq (D : WordProg) (O : Lang) (hD : ∀ x, D.accepts x = O x)
    (s : OracleWordProg) (ihs : ∀ w, (s.inline D).eval w = s.eval O w)
    (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word),
      iterUpEval (s.inline D).eval orig clampLen k init =
        oracleIterEval O s.eval orig clampLen k init
  | 0, init => rfl
  | k + 1, init => by
    simp only [iterUpEval, oracleIterEval, inline_iter_eq D O hD s ihs orig clampLen k init, ihs]

/-- Inlining a `WordProg` decider for `O` preserves exact `OracleWordProg` semantics. -/
theorem OracleWordProg.inline_eval (D : WordProg) (O : Lang) (hD : ∀ x, D.accepts x = O x)
    (p : OracleWordProg) :
    ∀ w : Word, (p.inline D).eval w = p.eval O w := by
  induction p with
  | pure f => intro w; rfl
  | comp p q ihp ihq => intro w; simp [OracleWordProg.inline, WordProg.eval, OracleWordProg.eval, ihp, ihq]
  | pair p q ihp ihq => intro w; simp [OracleWordProg.inline, WordProg.eval, OracleWordProg.eval, ihp, ihq]
  | ite c t e ihc iht ihe =>
    intro w; simp [OracleWordProg.inline, WordProg.eval, OracleWordProg.eval, ihc, iht, ihe]
  | query q ihq =>
    intro w
    simp only [OracleWordProg.inline, WordProg.eval, OracleWordProg.eval, ihq]
    have h := hD (q.eval O w)
    unfold WordProg.accepts at h
    rw [h]
    cases O (q.eval O w) <;> rfl
  | iterUp b c i s ihi ihs =>
    intro w
    simp only [OracleWordProg.inline, WordProg.eval, OracleWordProg.eval, ihi]
    exact inline_iter_eq D O hD s ihs w (c.eval w).length (b.eval w).length (i.eval O w)

/-- Exact polynomial-time oracle inlining with an explicit context `ctx`:
`(p.inlineCtx D).eval (pairWord ctx w) = p.eval (fun q => D.accepts (pairWord ctx q)) w`. -/
def OracleWordProg.inlineCtx (D : WordProg) : OracleWordProg → WordProg
  | .pure p => .comp p .snd
  | .comp p q => .comp (p.inlineCtx D) (.pair .fst (q.inlineCtx D))
  | .pair p q => .pair (p.inlineCtx D) (q.inlineCtx D)
  | .ite c t e => .ite (c.inlineCtx D) (t.inlineCtx D) (e.inlineCtx D)
  | .query q => .ite (.comp D (.pair .fst (q.inlineCtx D))) (.const [true]) (.const [false])
  | .iterUp b c i s =>
    .iterUp (.comp b .snd) (.comp c .snd) (i.inlineCtx D)
      (.comp (s.inlineCtx D) (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))

private theorem inlineCtx_iter_eq (D : WordProg) (ctx : Word) (s : OracleWordProg)
    (ihs : ∀ w, (s.inlineCtx D).eval (pairWord ctx w) = s.eval (fun q => D.accepts (pairWord ctx q)) w)
    (w : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word),
      iterUpEval
        (WordProg.comp (s.inlineCtx D)
          (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd))).eval
        (pairWord ctx w) clampLen k init =
        oracleIterEval (fun q => D.accepts (pairWord ctx q)) s.eval w clampLen k init
  | 0, init => rfl
  | k + 1, init => by
    have ih := inlineCtx_iter_eq D ctx s ihs w clampLen k init
    rw [iterUpEval, oracleIterEval, ih]
    simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord, ihs]

/-- Inlining a context-parameterized `WordProg` decider `D` preserves exact `OracleWordProg`
semantics relative to `fun q => D.accepts (pairWord ctx q)`. -/
theorem OracleWordProg.inlineCtx_eval (D : WordProg) (p : OracleWordProg) :
    ∀ (ctx w : Word),
      (p.inlineCtx D).eval (pairWord ctx w) = p.eval (fun q => D.accepts (pairWord ctx q)) w := by
  induction p with
  | pure f => intro ctx w; simp [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval]
  | comp p q ihp ihq =>
    intro ctx w
    simp [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval, ihp, ihq]
  | pair p q ihp ihq =>
    intro ctx w
    simp [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval, ihp, ihq]
  | ite c t e ihc iht ihe =>
    intro ctx w
    simp [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval, ihc, iht, ihe]
  | query q ihq =>
    intro ctx w
    simp only [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval, fstWord_pairWord, ihq]
    unfold WordProg.accepts
    cases wordToBool (D.eval (pairWord ctx (q.eval (fun q => wordToBool (D.eval (pairWord ctx q))) w))) <;> rfl
  | iterUp b c i s ihi ihs =>
    intro ctx w
    simp only [OracleWordProg.inlineCtx, WordProg.eval, OracleWordProg.eval, sndWord_pairWord, ihi]
    exact inlineCtx_iter_eq D ctx s (fun u => ihs ctx u) w (c.eval w).length (b.eval w).length
      (i.eval (fun q => D.accepts (pairWord ctx q)) w)

/-- Composing an `OracleWordProg` with a polynomial-time query reduction `f : WordProg`:
replaces every query `q` to `O₂` by `O₁ (f.eval q)`. -/
def OracleWordProg.mapQueries (f : WordProg) : OracleWordProg → OracleWordProg
  | .pure p => .pure p
  | .comp p q => .comp (p.mapQueries f) (q.mapQueries f)
  | .pair p q => .pair (p.mapQueries f) (q.mapQueries f)
  | .ite c t e => .ite (c.mapQueries f) (t.mapQueries f) (e.mapQueries f)
  | .query q => .query (.comp (.pure f) (q.mapQueries f))
  | .iterUp b c i s => .iterUp b c (i.mapQueries f) (s.mapQueries f)

private theorem mapQueries_iter_eq (f : WordProg) (O₁ O₂ : Lang)
    (hred : ∀ x, O₂ x = O₁ (f.eval x))
    (s : OracleWordProg) (ihs : ∀ w, (s.mapQueries f).eval O₁ w = s.eval O₂ w)
    (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word),
      oracleIterEval O₁ (s.mapQueries f).eval orig clampLen k init =
        oracleIterEval O₂ s.eval orig clampLen k init
  | 0, init => rfl
  | k + 1, init => by
    simp only [oracleIterEval, mapQueries_iter_eq f O₁ O₂ hred s ihs orig clampLen k init, ihs]

/-- Exact evaluation of `OracleWordProg.mapQueries`. -/
theorem OracleWordProg.mapQueries_eval (f : WordProg) (O₁ O₂ : Lang)
    (hred : ∀ x, O₂ x = O₁ (f.eval x)) (p : OracleWordProg) :
    ∀ w : Word, (p.mapQueries f).eval O₁ w = p.eval O₂ w := by
  induction p with
  | pure g => intro w; rfl
  | comp p q ihp ihq =>
    intro w; simp [OracleWordProg.mapQueries, OracleWordProg.eval, ihp, ihq]
  | pair p q ihp ihq =>
    intro w; simp [OracleWordProg.mapQueries, OracleWordProg.eval, ihp, ihq]
  | ite c t e ihc iht ihe =>
    intro w; simp [OracleWordProg.mapQueries, OracleWordProg.eval, ihc, iht, ihe]
  | query q ihq =>
    intro w; simp [OracleWordProg.mapQueries, OracleWordProg.eval, ihq, hred]
  | iterUp b c i s ihi ihs =>
    intro w
    simp only [OracleWordProg.mapQueries, OracleWordProg.eval, ihi]
    exact mapQueries_iter_eq f O₁ O₂ hred s ihs w (c.eval w).length (b.eval w).length (i.eval O₂ w)

/-! ## Section 3: Complexity Classes (`P`, `FP`, `NP`, `UP`, `NPRelation`, `FPReducesToDecision`) -/

/-- A word function `f : Word → Word` lies in `FP` if computed by a clocked `WordProg`. -/
def InFP (f : Word → Word) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.eval x = f x

/-- A decision language `L : Lang` lies in `P` if decided by a clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.accepts x = L x

/-- A binary relation `R : SearchRel` is an **`NP` relation** (`NPRelation R`) when it is
polynomially balanced (`R x y = true → |y| ≤ pb.eval |x|`) and verifiable by a clocked `WordProg`
on `pairWord x y`. -/
def NPRelation (R : SearchRel) : Prop :=
  ∃ (pb : PolyBound) (V : WordProg),
    (∀ x y : Word, R x y = true → y.length ≤ pb.eval x.length) ∧
    (∀ x y : Word, V.accepts (pairWord x y) = R x y)

/-- The decision language `L_R := {x | ∃ y, R x y = true}` induced by a search relation `R`. -/
noncomputable def decisionLang (R : SearchRel) : Lang :=
  fun x => @decide (∃ y : Word, R x y = true) (Classical.propDecidable _)

/-- Exact characterization of `decisionLang R x = true`. -/
theorem decisionLang_eq_true_iff (R : SearchRel) (x : Word) :
    decisionLang R x = true ↔ ∃ y : Word, R x y = true := by
  unfold decisionLang
  exact @decide_eq_true_iff _ (Classical.propDecidable _)

/-- Exact characterization of `decisionLang R x = false`. -/
theorem decisionLang_eq_false_iff (R : SearchRel) (x : Word) :
    decisionLang R x = false ↔ ∀ y : Word, R x y = false := by
  unfold decisionLang
  rw [decide_eq_false_iff_not]
  constructor
  · intro h y
    exact Bool.eq_false_iff.mpr fun hy => h ⟨y, hy⟩
  · rintro h ⟨y, hy⟩
    rw [h y] at hy
    exact Bool.noConfusion hy

/-- A decision language `L` lies in `NP` if it is `decisionLang R` for some `NPRelation R`. -/
def InNP (L : Lang) : Prop :=
  ∃ R : SearchRel, NPRelation R ∧ ∀ x : Word, L x = decisionLang R x

/-- A binary relation `R` is unambiguous (`UniqueWitness R`) if every instance has at most one
valid witness. -/
def UniqueWitness (R : SearchRel) : Prop :=
  ∀ x y₁ y₂ : Word, R x y₁ = true → R x y₂ = true → y₁ = y₂

/-- A decision language `L` lies in `UP` if it is `decisionLang R` for an unambiguous `NP`
relation `R`. -/
def InUP (L : Lang) : Prop :=
  ∃ R : SearchRel, NPRelation R ∧ UniqueWitness R ∧ ∀ x : Word, L x = decisionLang R x

/-- Every `P` language lies in `UP` (using the empty witness `[]`). -/
theorem inP_subset_inUP {L : Lang} (hL : InP L) : InUP L := by
  obtain ⟨D, hD⟩ := hL
  let R : SearchRel := fun x y => L x && decide (y = [])
  refine ⟨R, ?_, ?_, ?_⟩
  · refine ⟨PolyBound.const 0, (WordProg.comp D .fst).andB (.eqW .snd (.const [])), ?_, ?_⟩
    · intro x y hy
      simp only [R, Bool.and_eq_true, decide_eq_true_eq] at hy
      simp [hy.2]
    · intro x y
      rw [WordProg.accepts_andB]
      have h1 : (WordProg.comp D .fst).accepts (pairWord x y) = L x := by
        simpa [WordProg.accepts, WordProg.eval] using hD x
      have h2 : (WordProg.eqW .snd (.const [])).accepts (pairWord x y) = decide (y = []) := by
        simp [WordProg.accepts, WordProg.eval]
      rw [h1, h2]
  · intro x y₁ y₂ h1 h2
    simp only [R, Bool.and_eq_true, decide_eq_true_eq] at h1 h2
    exact h1.2.trans h2.2.symm
  · intro x
    cases hLx : L x with
    | true =>
      symm
      rw [decisionLang_eq_true_iff]
      exact ⟨[], by simp [R, hLx]⟩
    | false =>
      symm
      rw [decisionLang_eq_false_iff]
      intro y
      simp [R, hLx]

/-- Every `UP` language lies in `NP`. -/
theorem inUP_subset_inNP {L : Lang} (hL : InUP L) : InNP L :=
  let ⟨R, hR, _, hEq⟩ := hL; ⟨R, hR, hEq⟩

/-- Every `P` language lies in `NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L :=
  inUP_subset_inNP (inP_subset_inUP hL)

/-- The **Search Problem** `SearchProblem R` is the specification that a solver `S : Word → Word`
outputs a valid witness `R x (S x) = true` on every `x ∈ L_R`. -/
def SolvesSearch (R : SearchRel) (S : Word → Word) : Prop :=
  ∀ x : Word, (∃ y : Word, R x y = true) → R x (S x) = true

/-- **`Search(R) ∈ FP`** (`SearchInFP R`): there exists a clocked polynomial-time `WordProg`
solving the search problem for `R`. -/
def SearchInFP (R : SearchRel) : Prop :=
  ∃ S : WordProg, SolvesSearch R S.eval

/-- **`Search(R) ≤_T^p O`** (`SearchReducesToOracle R O`): there exists an adaptive
polynomial-time oracle machine `M : OracleWordProg` solving `Search(R)` with oracle `O`. -/
def SearchReducesToOracle (R : SearchRel) (O : Lang) : Prop :=
  ∃ M : OracleWordProg, SolvesSearch R (M.eval O)

/-- **`Search(R) ≤_T^p L_R`** (`FPReducesToDecision R`): Bellare–Goldwasser's central predicate
asking whether the search problem for `R` reduces in deterministic polynomial time to its own
decision language `L_R = decisionLang R`. -/
def FPReducesToDecision (R : SearchRel) : Prop :=
  SearchReducesToOracle R (decisionLang R)

/-- **`Search(R) ∈ FP^{NP}`** (`SearchInFPNP R`): there exists an `NP` language `O` such that
`Search(R) ≤_T^p O`. -/
def SearchInFPNP (R : SearchRel) : Prop :=
  ∃ O : Lang, InNP O ∧ SearchReducesToOracle R O

/-- If `Search(R) ∈ FP`, then `Search(R) ≤_T^p L_R` (making zero oracle queries). -/
theorem searchInFP_implies_fpReducesToDecision {R : SearchRel} (h : SearchInFP R) :
    FPReducesToDecision R := by
  obtain ⟨S, hS⟩ := h
  exact ⟨.pure S, hS⟩

/-- **Inlining Lemma (`searchInFP_of_reduces_to_inP`):**
If `Search(R) ≤_T^p O` and `O ∈ P`, then `Search(R) ∈ FP`. In particular, whenever `L_R ∈ P`,
`Search(R) ≤_T^p L_R` collapses completely to `Search(R) ∈ FP` (`FP^{L_R} = FP`). -/
theorem searchInFP_of_reduces_to_inP {R : SearchRel} {O : Lang}
    (hRed : SearchReducesToOracle R O) (hO : InP O) :
    SearchInFP R := by
  obtain ⟨M, hM⟩ := hRed
  obtain ⟨D, hD⟩ := hO
  refine ⟨M.inline D, fun x hx => ?_⟩
  rw [M.inline_eval D O hD x]
  exact hM x hx

/-- Direct specialization to `L_R ∈ P`: `L_R ∈ P → (Search(R) ≤_T^p L_R ↔ Search(R) ∈ FP)`. -/
theorem fpReducesToDecision_iff_searchInFP_of_decisionInP {R : SearchRel}
    (hP : InP (decisionLang R)) :
    FPReducesToDecision R ↔ SearchInFP R :=
  ⟨fun h => searchInFP_of_reduces_to_inP h hP, searchInFP_implies_fpReducesToDecision⟩

/-- Polynomial-time many-one (`Karp`) reduction `L₁ ≤_m^p L₂`. -/
def PolyManyOneRed (L₁ L₂ : Lang) : Prop :=
  ∃ f : WordProg, ∀ x : Word, L₁ x = L₂ (f.eval x)

/-- If `Search(R) ≤_T^p O₂` and `O₂ ≤_m^p O₁`, then `Search(R) ≤_T^p O₁`. -/
theorem searchReducesToOracle_of_manyOne {R : SearchRel} {O₁ O₂ : Lang}
    (hSearch : SearchReducesToOracle R O₂) (hRed : PolyManyOneRed O₂ O₁) :
    SearchReducesToOracle R O₁ := by
  obtain ⟨M, hM⟩ := hSearch
  obtain ⟨f, hf⟩ := hRed
  refine ⟨M.mapQueries f, fun x hx => ?_⟩
  rw [M.mapQueries_eval f O₁ O₂ hf x]
  exact hM x hx

/-- A language `L` is `NP`-complete (`NPCompleteLang L`) if `L ∈ NP` and every `NP` language
reduces to `L` via `PolyManyOneRed`. -/
def NPCompleteLang (L : Lang) : Prop :=
  InNP L ∧ ∀ L' : Lang, InNP L' → PolyManyOneRed L' L

/-- **`NP`-Complete Search Relation:** an `NP` relation `R` whose decision language `L_R` is
`NP`-complete. -/
def NPCompleteSearch (R : SearchRel) : Prop :=
  NPRelation R ∧ NPCompleteLang (decisionLang R)

/-! ## Section 4: Prefix Extension, Bit-by-Bit Self-Reduction, `CNF-SAT`, and `P = NP` Collapse -/

/-- Exact prefix-extension decision language for `R`: given `pairWord x p`, accepts iff there
exists a valid witness `y` for `x` with prefix `p` (i.e. `y.take p.length = p` and `p.length ≤ y.length`). -/
noncomputable def prefixExtLang (R : SearchRel) : Lang :=
  fun w =>
    let x := fstWord w
    let p := sndWord w
    @decide (∃ y : Word, R x y = true ∧ p.length ≤ y.length ∧ y.take p.length = p)
      (Classical.propDecidable _)

/-- Characterization of `prefixExtLang R (pairWord x p) = true`. -/
theorem prefixExtLang_eq_true_iff (R : SearchRel) (x p : Word) :
    prefixExtLang R (pairWord x p) = true ↔
      ∃ y : Word, R x y = true ∧ p.length ≤ y.length ∧ y.take p.length = p := by
  simp [prefixExtLang]

/-- Exact witness-length-bounded prefix-extension relation `prefixExtRel R`, verifying that `y`
is a witness for `fstWord w` extending prefix `sndWord w`. -/
def prefixExtRel (R : SearchRel) : SearchRel :=
  fun w y =>
    let x := fstWord w
    let p := sndWord w
    R x y && decide (p.length ≤ y.length) && decide (y.take p.length = p)

/-- For every `NP` relation `R`, its prefix-extension relation `prefixExtRel R` is an `NP`
relation. -/
theorem prefixExtRel_isNPRelation {R : SearchRel} (hR : NPRelation R) :
    NPRelation (prefixExtRel R) := by
  obtain ⟨pb, V, hbal, hV⟩ := hR
  let xP : WordProg := .comp .fst .fst
  let pP : WordProg := .comp .snd .fst
  let yP : WordProg := .snd
  let checkR : WordProg := .comp V (.pair xP yP)
  let checkLen : WordProg := (WordProg.lenLt yP pP).notB
  let checkPref : WordProg := .eqW (.takeW pP yP) pP
  refine ⟨pb, (checkR.andB checkLen).andB checkPref, ?_, ?_⟩
  · intro w y hy
    simp only [prefixExtRel, Bool.and_eq_true, decide_eq_true_eq] at hy
    exact le_trans (hbal (fstWord w) y hy.1.1) (pb.mono (fstWord_length_le w))
  · intro w y
    simp only [WordProg.accepts_andB, WordProg.accepts_notB, checkR, checkLen, checkPref, xP, pP, yP]
    have h1 : (WordProg.comp V (.pair (.comp .fst .fst) .snd)).accepts (pairWord w y) =
        R (fstWord w) y := by
      simpa [WordProg.accepts, WordProg.eval] using hV (fstWord w) y
    have h2 : (!((WordProg.lenLt .snd (.comp .snd .fst)).accepts (pairWord w y))) =
        decide ((sndWord w).length ≤ y.length) := by
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton]
      by_cases h : y.length < (sndWord w).length
      · have hnot : ¬ (sndWord w).length ≤ y.length := by omega
        simp [h, hnot]
      · have hle : (sndWord w).length ≤ y.length := by omega
        simp [h, hle]
    have h3 : (WordProg.eqW (.takeW (.comp .snd .fst) .snd) (.comp .snd .fst)).accepts
        (pairWord w y) = decide (y.take (sndWord w).length = sndWord w) := by
      simp [WordProg.accepts, WordProg.eval]
    rw [h1, h2, h3]
    rfl

/-- For every `NP` relation `R`, `prefixExtLang R` lies in `NP`. -/
theorem prefixExtLang_inNP {R : SearchRel} (hR : NPRelation R) :
    InNP (prefixExtLang R) := by
  refine ⟨prefixExtRel R, prefixExtRel_isNPRelation hR, fun w => ?_⟩
  unfold prefixExtLang decisionLang
  apply decide_eq_decide.mpr
  simp [prefixExtRel, and_assoc]

/-- Syntactic bit-by-bit prefix-search `OracleWordProg` querying `prefixExtLang R`.
Given `V` (verifying `R`) and polynomial witness bound `pb`, at step `k` it keeps `acc` if
`V` already accepts `(x, acc)`; otherwise it tests whether `acc ++ [false]` extends to a witness
and appends `false` or `true` accordingly. -/
def prefixSearchProg (pb : PolyBound) (V : WordProg) : OracleWordProg :=
  let origP : WordProg := .fst
  let accP : WordProg := .comp .snd .snd
  let isValid : WordProg := .comp V (.pair origP accP)
  let tryZero : WordProg := .app accP (.const [false])
  let tryOne : WordProg := .app accP (.const [true])
  let qZero : OracleWordProg := .query (.pure (.pair origP tryZero))
  let stepProg : OracleWordProg :=
    .ite (.pure isValid) (.pure accP)
      (.ite qZero (.pure tryZero) (.pure tryOne))
  .iterUp (polyUnaryProg pb) (polyUnaryProg pb) (.pure (.const [])) stepProg

/-- **Universal Bit-by-Bit Prefix Search Theorem (`bg94_prefix_search_reduces_to_prefixExt`):**
For EVERY `NP` relation `R`, `Search(R)` reduces in deterministic polynomial time to
`prefixExtLang R` (`SearchReducesToOracle R (prefixExtLang R)`). -/
theorem bg94_prefix_search_reduces_to_prefixExt {R : SearchRel} (hR : NPRelation R) :
    SearchReducesToOracle R (prefixExtLang R) := by
  obtain ⟨pb, V, hbal, hV⟩ := hR
  refine ⟨prefixSearchProg pb V, fun x hx => ?_⟩
  set B := pb.eval x.length
  let origP : WordProg := .fst
  let accP : WordProg := .comp .snd .snd
  let isValid : WordProg := .comp V (.pair origP accP)
  let tryZero : WordProg := .app accP (.const [false])
  let tryOne : WordProg := .app accP (.const [true])
  let stepProg : OracleWordProg :=
    .ite (.pure isValid) (.pure accP)
      (.ite (.query (.pure (.pair origP tryZero))) (.pure tryZero) (.pure tryOne))
  have hinv : ∀ k ≤ B,
      let acc := oracleIterEval (prefixExtLang R) stepProg.eval x B k []
      (R x acc = true) ∨
        (acc.length = k ∧ ∃ y : Word, R x y = true ∧ k ≤ y.length ∧ y.take k = acc) := by
    intro k hk
    induction k with
    | zero =>
      right
      obtain ⟨y, hy⟩ := hx
      exact ⟨by simp [oracleIterEval], y, hy, Nat.zero_le _, by simp [oracleIterEval]⟩
    | succ k ih =>
      obtain hdone | ⟨hlen, y, hy, hky, htake⟩ := ih (by omega)
      · left
        set acc := oracleIterEval (prefixExtLang R) stepProg.eval x B k []
        have hv : wordToBool (V.eval (pairWord x acc)) = true := by
          simpa [WordProg.accepts] using (hV x acc).trans hdone
        have hstep_eq : stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc)) = acc := by
          show (if wordToBool (V.eval (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
              (sndWord (sndWord (pairWord x (pairWord (unary k) acc)))))) then _ else _) = acc
          simp only [fstWord_pairWord, sndWord_pairWord, hv, ↓reduceIte]
          simp [accP, OracleWordProg.eval, WordProg.eval]
        have hacc_le : acc.length ≤ B := oracleIterEval_length_le _ _ _ _ _ _
        change R x ((stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc))).take B) = true
        rw [hstep_eq, List.take_of_length_le hacc_le]
        exact hdone
      · set acc := oracleIterEval (prefixExtLang R) stepProg.eval x B k []
        by_cases haccValid : R x acc = true
        · left
          have hv : wordToBool (V.eval (pairWord x acc)) = true := by
            simpa [WordProg.accepts] using (hV x acc).trans haccValid
          have hstep_eq : stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc)) = acc := by
            show (if wordToBool (V.eval (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
                (sndWord (sndWord (pairWord x (pairWord (unary k) acc)))))) then _ else _) = acc
            simp only [fstWord_pairWord, sndWord_pairWord, hv, ↓reduceIte]
            simp [accP, OracleWordProg.eval, WordProg.eval]
          have hacc_le : acc.length ≤ B := by omega
          change R x ((stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc))).take B) = true
          rw [hstep_eq, List.take_of_length_le hacc_le]
          exact haccValid
        · have hvFalse : wordToBool (V.eval (pairWord x acc)) = false := by
            have := hV x acc
            unfold WordProg.accepts at this
            rw [this]
            exact Bool.eq_false_iff.mpr haccValid
          have hlt_y : k < y.length := by
            by_contra hge
            have heq_len : y.length = k := by omega
            have hy_eq : y = acc := by simpa [← heq_len] using htake
            exact haccValid (hy_eq ▸ hy)
          by_cases hq : prefixExtLang R (pairWord x (acc ++ [false])) = true
          · right
            have hstep_eq : stepProg.eval (prefixExtLang R)
                (pairWord x (pairWord (unary k) acc)) = acc ++ [false] := by
              show (if wordToBool (V.eval (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
                  (sndWord (sndWord (pairWord x (pairWord (unary k) acc)))))) then _ else _) = _
              simp only [fstWord_pairWord, sndWord_pairWord, hvFalse, Bool.false_eq_true, ↓reduceIte]
              show (if wordToBool [prefixExtLang R (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
                  (sndWord (sndWord (pairWord x (pairWord (unary k) acc))) ++ [false]))] then _ else _) = _
              simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hq, ↓reduceIte]
              simp [tryZero, accP, OracleWordProg.eval, WordProg.eval]
            have hlen1 : (acc ++ [false]).length = k + 1 := by simp [hlen]
            have hle1 : (acc ++ [false]).length ≤ B := by omega
            have hnext : oracleIterEval (prefixExtLang R) stepProg.eval x B (k + 1) [] = acc ++ [false] := by
              change (stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc))).take B = _
              rw [hstep_eq, List.take_of_length_le hle1]
            rw [hnext]
            obtain ⟨y0, hy0, hy0len, hy0take⟩ := (prefixExtLang_eq_true_iff R x _).mp hq
            exact ⟨hlen1, y0, hy0, by omega, by simpa [hlen1] using hy0take⟩
          · right
            have hqFalse : prefixExtLang R (pairWord x (acc ++ [false])) = false :=
              Bool.eq_false_iff.mpr hq
            have hstep_eq : stepProg.eval (prefixExtLang R)
                (pairWord x (pairWord (unary k) acc)) = acc ++ [true] := by
              show (if wordToBool (V.eval (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
                  (sndWord (sndWord (pairWord x (pairWord (unary k) acc)))))) then _ else _) = _
              simp only [fstWord_pairWord, sndWord_pairWord, hvFalse, Bool.false_eq_true, ↓reduceIte]
              show (if wordToBool [prefixExtLang R (pairWord (fstWord (pairWord x (pairWord (unary k) acc)))
                  (sndWord (sndWord (pairWord x (pairWord (unary k) acc))) ++ [false]))] then _ else _) = _
              simp only [fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, hqFalse,
                Bool.false_eq_true, ↓reduceIte]
              simp [tryOne, accP, OracleWordProg.eval, WordProg.eval]
            have hlen1 : (acc ++ [true]).length = k + 1 := by simp [hlen]
            have hle1 : (acc ++ [true]).length ≤ B := by omega
            have hnext : oracleIterEval (prefixExtLang R) stepProg.eval x B (k + 1) [] = acc ++ [true] := by
              change (stepProg.eval (prefixExtLang R) (pairWord x (pairWord (unary k) acc))).take B = _
              rw [hstep_eq, List.take_of_length_le hle1]
            rw [hnext]
            have hbit : y[k]'hlt_y = true := by
              cases hb : y[k]'hlt_y with
              | true => rfl
              | false =>
                exfalso
                apply hq
                rw [prefixExtLang_eq_true_iff]
                refine ⟨y, hy, by simp [hlen]; omega, ?_⟩
                have hlen0 : (acc ++ [false]).length = k + 1 := by simp [hlen]
                rw [hlen0, List.take_succ_eq_append_getElem hlt_y, htake, hb]
            refine ⟨hlen1, y, hy, by omega, ?_⟩
            rw [List.take_succ_eq_append_getElem hlt_y, htake, hbit]
  have hfinal := hinv B (le_refl B)
  have heval : (prefixSearchProg pb V).eval (prefixExtLang R) x =
      oracleIterEval (prefixExtLang R) stepProg.eval x B B [] := by
    simp only [prefixSearchProg, OracleWordProg.eval, polyUnaryProg_eval, unary_length,
      WordProg.eval]
    rfl
  rw [heval]
  rcases hfinal with hdone | ⟨hlen, y, hy, hBy, htake⟩
  · exact hdone
  · have hy_le : y.length ≤ B := hbal x y hy
    have hy_eq_len : y.length = B := by omega
    have hy_eq : y = oracleIterEval (prefixExtLang R) stepProg.eval x B B [] := by
      simpa [← hy_eq_len] using htake
    exact hy_eq ▸ hy

/-- **Prefix Self-Reducible Relation (`PrefixSelfReducible R`):**
An `NP` relation whose prefix-extension decision language `prefixExtLang R` reduces in polynomial
time (`PolyManyOneRed`) to its own decision language `decisionLang R`. -/
def PrefixSelfReducible (R : SearchRel) : Prop :=
  NPRelation R ∧ PolyManyOneRed (prefixExtLang R) (decisionLang R)

/-- **Classical Positive Theorem 1 (`bg94_self_reducible_search_reduces_to_decision`):**
For EVERY prefix-self-reducible `NP` relation `R`, search reduces in deterministic polynomial time
to decision (`Search(R) ≤_T^p L_R`). -/
theorem bg94_self_reducible_search_reduces_to_decision {R : SearchRel}
    (hSR : PrefixSelfReducible R) :
    FPReducesToDecision R :=
  searchReducesToOracle_of_manyOne
    (bg94_prefix_search_reduces_to_prefixExt hSR.1)
    hSR.2

/-- **Classical Positive Theorem 2 (`bg94_np_complete_search_reduces_to_decision`):**
For EVERY `NP` relation `R` whose decision language `L_R` is `NP`-complete, search reduces in
deterministic polynomial time to `L_R` (`Search(R) ≤_T^p L_R`), because `prefixExtLang R ∈ NP`
many-one reduces to `L_R`. -/
theorem bg94_np_complete_search_reduces_to_decision {R : SearchRel}
    (hNPC : NPCompleteSearch R) :
    FPReducesToDecision R :=
  bg94_self_reducible_search_reduces_to_decision
    ⟨hNPC.1, hNPC.2.2 (prefixExtLang R) (prefixExtLang_inNP hNPC.1)⟩

/-- **Exact Collapse Equivalence (`bg94_p_eq_np_collapse_equiv`):**
`P = NP` holds if and only if EVERY `NP` relation's search problem is solvable in `FP`.
In particular, under `P = NP`, `Search(R) ∈ FP ⊆ FP^{L_R}` holds for EVERY `NP` relation `R` —
leaving open whether `Search(R) ≤_T^p L_R` holds universally when `P ≠ NP`. -/
theorem bg94_p_eq_np_collapse_equiv :
    (∀ L : Lang, InNP L → InP L) ↔ (∀ R : SearchRel, NPRelation R → SearchInFP R) := by
  constructor
  · intro hPeqNP R hR
    have hPrefP : InP (prefixExtLang R) := hPeqNP (prefixExtLang R) (prefixExtLang_inNP hR)
    exact searchInFP_of_reduces_to_inP (bg94_prefix_search_reduces_to_prefixExt hR) hPrefP
  · intro hAllFP L hL
    obtain ⟨R, hR, hEq⟩ := hL
    obtain ⟨pb, V, hbal, hV⟩ := hR
    obtain ⟨S, hS⟩ := hAllFP R ⟨pb, V, hbal, hV⟩
    refine ⟨.comp V (.pair .id S), fun x => ?_⟩
    have hacc : (WordProg.comp V (.pair .id S)).accepts x = R x (S.eval x) := by
      simpa [WordProg.accepts, WordProg.eval] using hV x (S.eval x)
    rw [hacc, hEq x]
    cases hDec : decisionLang R x with
    | true =>
      exact hS x ((decisionLang_eq_true_iff R x).mp hDec)
    | false =>
      exact (decisionLang_eq_false_iff R x).mp hDec (S.eval x)

/-! ### Concrete Instantiation on `CNF-SAT` (`Search(SAT) ≤_T^p SAT`) -/

/-- A CNF literal: variable index `var` and polarity (`pos = true` for `x_i`, `false` for `¬x_i`). -/
structure CNFLit where
  var : Nat
  pos : Bool
  deriving DecidableEq, Repr

/-- A CNF clause is a disjunction of literals. -/
abbrev CNFClause := List CNFLit

/-- A CNF formula carries a variable count `numVars` and a list of clauses. -/
structure CNFFormula where
  numVars : Nat
  clauses : List CNFClause
  deriving DecidableEq, Repr

/-- Evaluates a single CNF literal under an assignment word `a` (out-of-range defaults to `false`). -/
def evalCNFLit (a : Word) (lit : CNFLit) : Bool :=
  a.getD lit.var false == lit.pos

/-- Evaluates a CNF clause under assignment word `a`. -/
def evalCNFClause (a : Word) (cl : CNFClause) : Bool :=
  cl.any (evalCNFLit a)

/-- Evaluates a CNF formula under assignment word `a`. -/
def evalCNF (φ : CNFFormula) (a : Word) : Bool :=
  φ.clauses.all (evalCNFClause a)

/-- Word encoding of a CNF literal as `pairWord (unary lit.var) [lit.pos]`. -/
def encodeCNFLit (lit : CNFLit) : Word :=
  pairWord (unary lit.var) [lit.pos]

/-- Word encoding of a CNF clause via `encodeWordList`. -/
def encodeCNFClause (cl : CNFClause) : Word :=
  encodeWordList (cl.map encodeCNFLit)

/-- Word encoding of a CNF formula as `pairWord (unary φ.numVars) (encodeWordList clauses)`. -/
def encodeCNF (φ : CNFFormula) : Word :=
  pairWord (unary φ.numVars) (encodeWordList (φ.clauses.map encodeCNFClause))

/-- Raw-word CNF literal evaluator matching `encodeCNFLit`. -/
def evalCNFLitWord (a litW : Word) : Bool :=
  a.getD (fstWord litW).length false == wordToBool (sndWord litW)

/-- Raw-word CNF clause evaluator matching `encodeCNFClause`. -/
def evalCNFClauseWord (a clW : Word) : Bool :=
  (decodeWordList clW).any (evalCNFLitWord a)

/-- Raw-word CNF evaluator matching `encodeCNF`. -/
def evalCNFWord (x a : Word) : Bool :=
  (decodeWordList (sndWord x)).all (evalCNFClauseWord a)

/-- `evalCNFLitWord` agrees with `evalCNFLit` on encoded literals. -/
@[simp] theorem evalCNFLitWord_encode (a : Word) (lit : CNFLit) :
    evalCNFLitWord a (encodeCNFLit lit) = evalCNFLit a lit := by
  simp [evalCNFLitWord, encodeCNFLit, evalCNFLit]

/-- `evalCNFClauseWord` agrees with `evalCNFClause` on encoded clauses. -/
@[simp] theorem evalCNFClauseWord_encode (a : Word) (cl : CNFClause) :
    evalCNFClauseWord a (encodeCNFClause cl) = evalCNFClause a cl := by
  simp [evalCNFClauseWord, encodeCNFClause, evalCNFClause, List.any_map, Function.comp_def]

/-- `evalCNFWord` agrees with `evalCNF` on encoded formulas. -/
@[simp] theorem evalCNFWord_encode (φ : CNFFormula) (a : Word) :
    evalCNFWord (encodeCNF φ) a = evalCNF φ a := by
  simp [evalCNFWord, encodeCNF, evalCNF, List.all_map, Function.comp_def]

/-- Concrete `CNF-SAT` search relation on binary words: `y` is a satisfying assignment of exact
length `(fstWord x).length` for the encoded CNF formula `x`. -/
def cnfSatRel : SearchRel :=
  fun x y => decide (y.length = (fstWord x).length) && evalCNFWord x y

/-- Concrete `CNF-SAT` decision language `L_{cnfSatRel}`. -/
noncomputable def cnfSatLang : Lang := decisionLang cnfSatRel

/-- Concrete `WordProg` verifying `cnfSatRel` on `pairWord x y`. -/
def cnfSatVerifierProg : WordProg :=
  let litProg : WordProg :=
    -- Input is `pairWord a litW`.
    .eqW (.getBit (.comp .fst .snd) .fst) (.ite (.comp .snd .snd) (.const [true]) (.const [false]))
  let clauseProg : WordProg :=
    -- Input is `pairWord a clW`.
    .anyList litProg
  let formulaProg : WordProg :=
    -- Input is `pairWord a clausesW`.
    .allList clauseProg
  let lenCheck : WordProg :=
    .eqW (.unaryLen .snd) (.unaryLen (.comp .fst .fst))
  let satCheck : WordProg :=
    .comp formulaProg (.pair .snd (.comp .snd .fst))
  lenCheck.andB satCheck

/-- Exact acceptance of `cnfSatVerifierProg`. -/
theorem cnfSatVerifierProg_accepts (x y : Word) :
    cnfSatVerifierProg.accepts (pairWord x y) = cnfSatRel x y := by
  unfold cnfSatVerifierProg cnfSatRel
  rw [WordProg.accepts_andB]
  have hlen : (WordProg.eqW (.unaryLen .snd) (.unaryLen (.comp .fst .fst))).accepts
      (pairWord x y) = decide (y.length = (fstWord x).length) := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton]
    exact decide_eq_decide.mpr ⟨unary_inj, fun h => congrArg unary h⟩
  have hsat : (WordProg.comp (.allList (.anyList
      (.eqW (.getBit (.comp .fst .snd) .fst)
        (.ite (.comp .snd .snd) (.const [true]) (.const [false])))))
      (.pair .snd (.comp .snd .fst))).accepts (pairWord x y) = evalCNFWord x y := by
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      wordToBool_singleton, evalCNFWord]
    congr 1
    funext clW
    simp only [evalCNFClauseWord]
    congr 1
    funext litW
    simp only [evalCNFLitWord]
    cases hpos : wordToBool (sndWord litW) <;>
      cases hbit : y.getD (fstWord litW).length false <;> decide
  rw [hlen, hsat]

/-- **`cnfSatRel` is a concrete `NP` relation (`cnfSatRel_isNPRelation`).** -/
theorem cnfSatRel_isNPRelation : NPRelation cnfSatRel := by
  refine ⟨PolyBound.lin, cnfSatVerifierProg, ?_, cnfSatVerifierProg_accepts⟩
  intro x y hy
  simp only [cnfSatRel, Bool.and_eq_true, decide_eq_true_eq] at hy
  have hf := fstWord_length_le x
  simp only [PolyBound.eval_lin]
  omega

/-- Unit-clause list pinning the first `p.length` variables of a CNF formula to the bits of `p`,
starting at variable offset `idx`. -/
def prefixUnitClauses (idx : Nat) : Word → List Word
  | [] => []
  | b :: bs => encodeCNFClause [⟨idx, b⟩] :: prefixUnitClauses (idx + 1) bs

/-- Evaluating `prefixUnitClauses idx p` under assignment `y` holds iff every bit `j < p.length`
satisfies `y.getD (idx + j) false = p[j]`. -/
theorem eval_prefixUnitClauses (y : Word) :
    ∀ (idx : Nat) (p : Word),
      (prefixUnitClauses idx p).all (evalCNFClauseWord y) = true ↔
        ∀ (j : Nat) (hj : j < p.length), y.getD (idx + j) false = p[j]
  | _, [] => by simp [prefixUnitClauses]
  | idx, b :: bs => by
    simp only [prefixUnitClauses, List.all_cons, Bool.and_eq_true, evalCNFClauseWord_encode,
      evalCNFClause, List.any_cons, List.any_nil, Bool.or_false, evalCNFLit, beq_iff_eq,
      eval_prefixUnitClauses y (idx + 1) bs]
    constructor
    · rintro ⟨h0, hrest⟩ j hj
      cases j with
      | zero => simpa using h0
      | succ j =>
        have hlt : j < bs.length := by simpa using hj
        simpa [Nat.add_assoc, Nat.add_comm 1 j] using hrest j hlt
    · intro hall
      refine ⟨by simpa using hall 0 (Nat.succ_pos _), fun j hj => ?_⟩
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using hall (j + 1) (Nat.succ_lt_succ hj)

/-- Checking `y.take p.length = p` (when `p.length ≤ y.length`) is equivalent to matching every
index `j < p.length` via `y.getD j false`. -/
theorem take_eq_iff_getD {y p : Word} (hle : p.length ≤ y.length) :
    y.take p.length = p ↔ ∀ (j : Nat) (hj : j < p.length), y.getD j false = p[j] := by
  constructor
  · intro htake j hj
    have hlt : j < y.length := Nat.lt_of_lt_of_le hj hle
    have hget : (y.take p.length)[j]'(by simp [List.length_take, Nat.min_eq_left hle, hj]) = p[j] := by
      simp [htake]
    rw [List.getElem_take] at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    exact hget
  · intro hall
    apply List.ext_getElem
    · simp [List.length_take, Nat.min_eq_left hle]
    · intro j hj1 hj2
      have hlt : j < y.length := Nat.lt_of_lt_of_le hj2 hle
      rw [List.getElem_take]
      have hg := hall j hj2
      rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some] at hg

/-- Concatenates an encoded prefix of unit clauses onto an existing encoded clause list word
`clausesW` (the same representation as `encodeWordList (prefixUnitClauses 0 p ++ decodeWordList clausesW)`). -/
def prependUnitClausesWord (p clausesW : Word) : Word :=
  encodeWordList (prefixUnitClauses 0 p ++ decodeWordList clausesW)

/-- Concrete `WordProg` computing `prependUnitClausesWord p clausesW` via bounded backward-free
`iterUp` over `p` (building from index `p.length - 1` down to `0`). -/
def prependUnitClausesProg : WordProg :=
  -- Input is `pairWord p clausesW`.
  -- At step `k < |p|`, let `idx = |p| - 1 - k` (computed by `dropW (app (unary k) [true]) (unaryLen p)`),
  -- fetch bit `b = p.getD idx false`, form unit clause `[⟨idx, b⟩]`, and prepend it to `acc`.
  let pP : WordProg := .comp .fst .fst
  let kP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let idxP : WordProg := .dropW (.app kP (.const [true])) (.unaryLen pP)
  let bitP : WordProg := .getBit idxP pP
  let litW : WordProg := .pair idxP bitP
  let unitClause : WordProg := .app (.const [true]) (.pair litW (.const [false]))
  let stepP : WordProg := .app (.const [true]) (.pair unitClause accP)
  let boundP : WordProg := .unaryLen .fst
  let clampP : WordProg :=
    .app (.mulLen (.const (unary 10)) (.mulLen (.app boundP (.const [true]))
      (.app boundP (.const [true]))))
      (.app (.const (unary 20)) (.unaryLen .snd))
  .iterUp boundP clampP .snd stepP

private theorem prepend_encode_decode (cl rest : Word) :
    decodeWordList (true :: pairWord cl rest) = cl :: decodeWordList rest := by
  rw [decodeWordList]
  simp only [fstWord_pairWord, sndWord_pairWord]
  have hlt : rest.length < (true :: pairWord cl rest).length := by
    simp [pairWord_length]; omega
  simp only [hlt, ↓reduceDIte]

private theorem prefixUnitClauses_drop (p : Word) :
    ∀ (k : Nat), k ≤ p.length →
      prefixUnitClauses (p.length - k) (p.drop (p.length - k)) =
        match k with
        | 0 => []
        | k' + 1 =>
          encodeCNFClause [⟨p.length - (k' + 1), p.getD (p.length - (k' + 1)) false⟩] ::
            prefixUnitClauses (p.length - k') (p.drop (p.length - k'))
  | 0, _ => by simp [prefixUnitClauses]
  | k' + 1, hk => by
    have hlt : p.length - (k' + 1) < p.length := by omega
    have hdrop : p.drop (p.length - (k' + 1)) =
        p[p.length - (k' + 1)] :: p.drop (p.length - (k' + 1) + 1) :=
      List.drop_eq_getElem_cons hlt
    have hidx : p.length - (k' + 1) + 1 = p.length - k' := by omega
    rw [hdrop, prefixUnitClauses, hidx]
    congr 2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
    rfl

private theorem prefixUnitClauses_step_length (idx : Nat) (b : Bool) :
    (encodeCNFClause [⟨idx, b⟩]).length = 4 * idx + 7 := by
  simp [encodeCNFClause, encodeCNFLit, encodeWordList, pairWord_length]
  omega

/-- Exact decoding invariant of `prependUnitClausesProg`: prepending the unit clauses for `p`
onto `clausesW` produces a clause list word decoding to
`prefixUnitClauses 0 p ++ decodeWordList clausesW`. -/
theorem decodeWordList_prependUnitClausesProg (p clausesW : Word) :
    decodeWordList (prependUnitClausesProg.eval (pairWord p clausesW)) =
      prefixUnitClauses 0 p ++ decodeWordList clausesW := by
  set orig := pairWord p clausesW
  set clamp := 10 * ((p.length + 1) * (p.length + 1)) + (20 + clausesW.length)
  let pP : WordProg := .comp .fst .fst
  let kP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let idxP : WordProg := .dropW (.app kP (.const [true])) (.unaryLen pP)
  let bitP : WordProg := .getBit idxP pP
  let litW : WordProg := .pair idxP bitP
  let unitClause : WordProg := .app (.const [true]) (.pair litW (.const [false]))
  let stepP : WordProg := .app (.const [true]) (.pair unitClause accP)
  have heval_eq : prependUnitClausesProg.eval orig =
      iterUpEval stepP.eval orig clamp p.length clausesW := by
    change iterUpEval stepP.eval orig
      ((WordProg.app (.mulLen (.const (unary 10))
        (.mulLen (.app (.unaryLen .fst) (.const [true])) (.app (.unaryLen .fst) (.const [true]))))
        (.app (.const (unary 20)) (.unaryLen .snd))).eval orig).length
      ((WordProg.unaryLen .fst).eval orig).length (WordProg.snd.eval orig) = _
    have hc : ((WordProg.app (.mulLen (.const (unary 10))
        (.mulLen (.app (.unaryLen .fst) (.const [true])) (.app (.unaryLen .fst) (.const [true]))))
        (.app (.const (unary 20)) (.unaryLen .snd))).eval orig).length = clamp := by
      simp [orig, WordProg.eval, clamp]
    have hb : ((WordProg.unaryLen .fst).eval orig).length = p.length := by
      simp [orig, WordProg.eval]
    have hi : WordProg.snd.eval orig = clausesW := by
      simp [orig, WordProg.eval]
    rw [hc, hb, hi]
  rw [heval_eq]
  have hinv : ∀ k ≤ p.length,
      let acc := iterUpEval stepP.eval orig clamp k clausesW
      decodeWordList acc =
        prefixUnitClauses (p.length - k) (p.drop (p.length - k)) ++ decodeWordList clausesW ∧
      acc.length ≤ clausesW.length + k * (8 * p.length + 16) := by
    intro k hk
    induction k with
    | zero =>
      have hcl : clausesW.length ≤ clamp := by dsimp only [clamp]; omega
      simp [iterUpEval, List.take_of_length_le hcl, prefixUnitClauses]
    | succ k ih =>
      obtain ⟨hdec, hlen⟩ := ih (by omega)
      set prev := iterUpEval stepP.eval orig clamp k clausesW
      have hidx_eval : (unary p.length).drop (k + 1) = unary (p.length - (k + 1)) := by
        simp [unary, List.drop_replicate]
      have hstep : stepP.eval (pairWord orig (pairWord (unary k) prev)) =
          true :: pairWord (encodeCNFClause [⟨p.length - (k + 1),
            p.getD (p.length - (k + 1)) false⟩]) prev := by
        simp only [stepP, unitClause, litW, bitP, idxP, accP, kP, pP, WordProg.eval, orig,
          fstWord_pairWord, sndWord_pairWord, List.length_append, unary_length,
          List.length_singleton, hidx_eval]
        rfl
      have huc_len := prefixUnitClauses_step_length (p.length - (k + 1))
        (p.getD (p.length - (k + 1)) false)
      have hnew_len : (true :: pairWord (encodeCNFClause [⟨p.length - (k + 1),
          p.getD (p.length - (k + 1)) false⟩]) prev).length ≤
          clausesW.length + (k + 1) * (8 * p.length + 16) := by
        simp only [List.length_cons, pairWord_length, huc_len, Nat.add_mul, Nat.one_mul]
        omega
      have hle_clamp : clausesW.length + (k + 1) * (8 * p.length + 16) ≤ clamp := by
        have h1 : (k + 1) * (8 * p.length + 16) ≤ (p.length + 1) * (8 * p.length + 16) :=
          Nat.mul_le_mul_right _ (by omega)
        have h2 : (p.length + 1) * (8 * p.length + 16) ≤
            10 * ((p.length + 1) * (p.length + 1)) + 20 := by
          nlinarith
        dsimp only [clamp]
        omega
      have htake_id : iterUpEval stepP.eval orig clamp (k + 1) clausesW =
          true :: pairWord (encodeCNFClause [⟨p.length - (k + 1),
            p.getD (p.length - (k + 1)) false⟩]) prev := by
        change (stepP.eval (pairWord orig (pairWord (unary k) prev))).take clamp = _
        rw [hstep]
        exact List.take_of_length_le (le_trans hnew_len hle_clamp)
      refine ⟨?_, ?_⟩
      · rw [htake_id, prepend_encode_decode, hdec, prefixUnitClauses_drop p (k + 1) hk]
        rfl
      · rw [htake_id]
        exact hnew_len
  simpa using (hinv p.length (le_refl _)).1

/-- Unsatisfiable 0-variable CNF word encoding `⊥` (one empty clause `[]`). -/
def unsatCNFWord : Word := encodeCNF ⟨0, [[]]⟩

/-- `unsatCNFWord` is not in `cnfSatLang`. -/
theorem cnfSatLang_unsatCNFWord : cnfSatLang unsatCNFWord = false := by
  rw [cnfSatLang, decisionLang_eq_false_iff]
  intro y
  simp [cnfSatRel, unsatCNFWord, evalCNF, evalCNFClause]

/-- Polynomial-time self-reduction map `prefixExtLang cnfSatRel ≤_m^p cnfSatLang`:
given `w = pairWord x p`, if `|p| ≤ |fstWord x|` then it prepends the unit clauses pinning the
first `|p|` variables to `p`; otherwise it outputs `unsatCNFWord`. -/
def cnfPrefixToSatProg : WordProg :=
  let xP : WordProg := .fst
  let pP : WordProg := .snd
  let nP : WordProg := .comp .fst xP
  let clP : WordProg := .comp .snd xP
  let newCl : WordProg := .comp prependUnitClausesProg (.pair pP clP)
  .ite (.lenLt nP pP) (.const unsatCNFWord) (.pair nP newCl)

/-- **Exact `CNF-SAT` Prefix Self-Reduction (`cnfSatRel_prefixSelfReducible`):**
`prefixExtLang cnfSatRel ≤_m^p cnfSatLang` via `cnfPrefixToSatProg`, establishing that `cnfSatRel`
is prefix-self-reducible. -/
theorem cnfSatRel_prefixSelfReducible : PrefixSelfReducible cnfSatRel := by
  refine ⟨cnfSatRel_isNPRelation, cnfPrefixToSatProg, fun w => ?_⟩
  set x := fstWord w
  set p := sndWord w
  by_cases hlt : (fstWord x).length < p.length
  · have hleft : prefixExtLang cnfSatRel w = false := by
      unfold prefixExtLang
      rw [decide_eq_false_iff_not]
      rintro ⟨y, hy, hpy, _⟩
      simp only [cnfSatRel, Bool.and_eq_true, decide_eq_true_eq] at hy
      have hy1 : y.length = (fstWord x).length := hy.1
      have hpy' : p.length ≤ y.length := hpy
      omega
    have hright : cnfPrefixToSatProg.eval w = unsatCNFWord := by
      simp [cnfPrefixToSatProg, WordProg.eval, x, p, hlt]
    rw [hleft, hright]
    exact cnfSatLang_unsatCNFWord.symm
  · have hle : p.length ≤ (fstWord x).length := by omega
    have hright_eval : cnfPrefixToSatProg.eval w =
        pairWord (fstWord x) (prependUnitClausesProg.eval (pairWord p (sndWord x))) := by
      simp [cnfPrefixToSatProg, WordProg.eval, x, p, hlt]
    rw [hright_eval]
    unfold prefixExtLang decisionLang
    apply decide_eq_decide.mpr
    constructor
    · rintro ⟨y, hy, hpy, htake⟩
      refine ⟨y, ?_⟩
      simp only [cnfSatRel, Bool.and_eq_true, decide_eq_true_eq] at hy ⊢
      refine ⟨by simpa [x] using hy.1, ?_⟩
      unfold evalCNFWord
      rw [sndWord_pairWord, decodeWordList_prependUnitClausesProg, List.all_append,
        Bool.and_eq_true]
      refine ⟨(eval_prefixUnitClauses y 0 p).mpr ?_, hy.2⟩
      intro j hj
      simpa using (take_eq_iff_getD hpy).mp htake j hj
    · rintro ⟨y, hy⟩
      simp only [cnfSatRel, Bool.and_eq_true, decide_eq_true_eq, fstWord_pairWord] at hy
      unfold evalCNFWord at hy
      rw [sndWord_pairWord, decodeWordList_prependUnitClausesProg, List.all_append,
        Bool.and_eq_true] at hy
      have hpy : p.length ≤ y.length := by omega
      refine ⟨y, ?_, hpy, ?_⟩
      · simp only [cnfSatRel, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨hy.1, hy.2.2⟩
      · exact (take_eq_iff_getD hpy).mpr (fun j hj => by
          simpa using (eval_prefixUnitClauses y 0 p).mp hy.2.1 j hj)

/-- **Concrete `Search(SAT) ≤_T^p SAT` Theorem (`bg94_sat_search_reduces_to_decision`):**
For the concrete `CNF-SAT` search relation `cnfSatRel`, search reduces in deterministic
polynomial time to its decision language `cnfSatLang` via exact bit-by-bit prefix fixing. -/
theorem bg94_sat_search_reduces_to_decision : FPReducesToDecision cnfSatRel :=
  bg94_self_reducible_search_reduces_to_decision cnfSatRel_prefixSelfReducible

end PNP.BG94
