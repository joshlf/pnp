/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Log
import Mathlib.Data.Nat.Pairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Allender–Wilson (1990): Width-Bounded Oracle Circuits, Logspace RST Machines, and Binary Search

This module builds the concrete circuit, machine, and query-accounting foundation for
Eric Allender and Christopher B. Wilson (1990), *"Width-bounded reducibility and binary search
over complexity classes"*, *Proceedings of the Fifth Annual IEEE Structure in Complexity Theory
Conference (SCT '90)*, pp. 122–129 (`doi:10.1109/sct.1990.113961`).

## Main Contents

1. **Words, Bounds, and Codecs (`Section 1`):**
   - Binary words `Word := List Bool`, decision languages `Lang := Word → Bool`, `PolyBound`,
     `LogBound` (with exact exponential-to-polynomial conversion `LogBound.pow2_le_poly`),
     LSB-first bit-vector codecs `bitsOfNat` / `natOfBits`, and self-delimiting `pairWord` /
     `unpairWord`.
2. **Concrete Unbounded-Fan-In Oracle Circuit AST (`Section 2`):**
   - `OracleCircuitW` over `{const, input, not, and, or, oracle}` with strictly local leaves,
     explicit `maxOracleWidth`, `circuitDepth`, `oracleDepth`, `circuitSize`, `oracleGateCount`,
     collected `querySet`, exact oracle congruence `eval_congr_on_querySet`, and zero-width
     oracle erasure `eval_eq_of_maxOracleWidth_zero`.
3. **Concrete Clocked `WordProg`, `OracleWordProg`, `ParOracleWordProg`, and `LogSpaceOracleProg`
   (`Section 3`):**
   - Syntactic polynomial-time program AST `WordProg` over `NatExpr` with intrinsic step cost
     `steps`, structural polynomial upper bound `timeBound`, and unconditional
     `WordProg.steps_le_timeBound`, defining `InP` and `InNP` without abstract wrappers.
   - Concrete adaptive `OracleWordProg` (`InPWith`, `InPWithLog`, `InPNPLog`, `InPWithConst`) and
     parallel `ParOracleWordProg` (`InPParWith`, `InPParNP`) with exact query-tree congruence.
   - Concrete clocked deterministic logspace oracle machines `LogSpaceOracleProg` enforcing the
     Ruzzo–Simon–Tompa (1984) deterministic write-only resettable oracle-tape discipline
     (`InLRST`, `InL`), with oracle-independent polynomial query pool `rstQueryPool` of size
     `≤ 2 ^ widthBound.eval n`.
   - Concrete uniform width-bounded layered oracle circuits `LayeredWidthCircuit`, `AC0Width`,
     `NC1Width`, and `PWidthRed`.
4. **Binary-Search Tree and Prefix-Width Query Accounting Lemmas (`Section 4`):**
   - Executable binary search `binSearchLo` and `binSearchTrace`, exact convergence in
     `Nat.log 2 (m + 1) + 1` queries (`binSearchLo_exact`), 1-indexed heap prefix encoding
     `heapPrefix` for logarithmic query-tree compression (`adaptive_log_queryTree_poly`), and the
     exact census uniqueness lemma `subset_eq_of_count_ge`.
5. **AST Substitution, Environment Clipping, Constant-Depth DNF Compilation, and Countable Encodings
   (`Section 5`):**
   - Syntactic substitution `NatExpr.subst01`, `LocalExpr.substAll`, `LocalExpr.substStatePair`;
     environment clipping `NatExpr.clipEnv` and `WordProg.clipEnv`; constant-depth oracle-free DNF
     compilation `dnfTerm` / `dnfCircuit`; and injective Cantor-pairing encodings `encNatExpr`,
     `encLocalExpr`, `encWordProg`.
-/

set_option autoImplicit false

namespace PNP.AW90

/-! ## Section 1: Words, Polynomial and Logarithmic Bounds, and Codecs -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Pointwise Boolean complement of a language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complementation is the identity on Boolean languages. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x
  simp [complLang]

/-- Concrete polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading nonnegative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial `n ↦ c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial `n ↦ n + 1`. -/
def PolyBound.idPlusOne : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bound sum of two polynomials. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact pointwise product of two polynomials. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Polynomial upper bound on the composition `n ↦ p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Polynomial that is at least `max 1 (p.eval n)` everywhere. -/
def PolyBound.atLeastOne (p : PolyBound) : PolyBound :=
  ⟨p.coeff + 1, p.deg⟩

/-- Constant polynomial evaluates to `c`. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Linear polynomial `idPlusOne` evaluates to `n + 1`. -/
@[simp] theorem PolyBound.eval_idPlusOne (n : Nat) : PolyBound.idPlusOne.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.idPlusOne]

/-- Every `PolyBound` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {a b : Nat} (h : a ≤ b) :
    p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- Pointwise sum lower bound for `PolyBound.add`. -/
theorem PolyBound.le_add_eval (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right _ _)
  calc
    p.coeff * (n + 1) ^ p.deg + q.coeff * (n + 1) ^ q.deg
        ≤ p.coeff * (n + 1) ^ max p.deg q.deg + q.coeff * (n + 1) ^ max p.deg q.deg :=
          Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)
    _ = (p.coeff + q.coeff) * (n + 1) ^ max p.deg q.deg := by ring

/-- Exact evaluation formula for `PolyBound.mul`. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.eval PolyBound.mul
  rw [pow_add]
  ring

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have hq : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpos : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have hpow : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.pow_le_pow_left hq p.deg
  rw [mul_pow, ← pow_mul] at hpow
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg)) :=
          Nat.mul_le_mul_left _ hpow
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by ring

/-- `atLeastOne` is positive and dominates `p.eval n`. -/
theorem PolyBound.one_le_atLeastOne (p : PolyBound) (n : Nat) :
    1 ≤ p.atLeastOne.eval n ∧ p.eval n ≤ p.atLeastOne.eval n := by
  unfold PolyBound.eval PolyBound.atLeastOne
  have hpos : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  constructor
  · calc
      1 ≤ 1 * (n + 1) ^ p.deg := by simpa using hpos
      _ ≤ (p.coeff + 1) * (n + 1) ^ p.deg := Nat.mul_le_mul_right _ (by omega)
  · exact Nat.mul_le_mul_right _ (Nat.le_succ _)

/-- Concrete logarithmic upper bound `n ↦ coeff * (Nat.log 2 (n + 1) + 1) + offset`. -/
structure LogBound where
  -- Multiplier on `Nat.log 2 (n + 1) + 1`.
  coeff : Nat
  -- Additive constant offset.
  offset : Nat
  deriving DecidableEq, Repr

/-- Evaluate a `LogBound` at input length `n`. -/
def LogBound.eval (l : LogBound) (n : Nat) : Nat :=
  l.coeff * (Nat.log 2 (n + 1) + 1) + l.offset

/-- Constant logarithmic bound `n ↦ c`. -/
def LogBound.const (c : Nat) : LogBound := ⟨0, c⟩

/-- Pointwise sum of two `LogBound`s. -/
def LogBound.add (a b : LogBound) : LogBound :=
  ⟨a.coeff + b.coeff, a.offset + b.offset⟩

/-- Scale a `LogBound` by a natural factor `k`. -/
def LogBound.scale (k : Nat) (l : LogBound) : LogBound :=
  ⟨k * l.coeff, k * l.offset⟩

/-- Exact evaluation of `LogBound.add`. -/
theorem LogBound.eval_add (a b : LogBound) (n : Nat) :
    (a.add b).eval n = a.eval n + b.eval n := by
  unfold LogBound.eval LogBound.add
  ring

/-- Polynomial upper bound dominating `2 ^ (l.eval n)`. -/
def LogBound.powPoly (l : LogBound) : PolyBound :=
  ⟨2 ^ (l.coeff + l.offset), l.coeff⟩

/-- Every `LogBound` exponentiates to a concrete `PolyBound`: `2 ^ l.eval n ≤ l.powPoly.eval n`. -/
theorem LogBound.pow2_le_poly (l : LogBound) (n : Nat) :
    2 ^ l.eval n ≤ l.powPoly.eval n := by
  unfold LogBound.eval LogBound.powPoly PolyBound.eval
  have hlog : 2 ^ Nat.log 2 (n + 1) ≤ n + 1 :=
    Nat.pow_log_le_self 2 (Nat.succ_ne_zero n)
  have hstep : 2 ^ (Nat.log 2 (n + 1) + 1) ≤ 2 * (n + 1) := by
    rw [pow_succ, Nat.mul_comm]
    exact Nat.mul_le_mul_left 2 hlog
  have hpow : (2 ^ (Nat.log 2 (n + 1) + 1)) ^ l.coeff ≤ (2 * (n + 1)) ^ l.coeff :=
    Nat.pow_le_pow_left hstep l.coeff
  calc
    2 ^ (l.coeff * (Nat.log 2 (n + 1) + 1) + l.offset)
        = 2 ^ l.offset * (2 ^ (Nat.log 2 (n + 1) + 1)) ^ l.coeff := by
          rw [pow_add, Nat.mul_comm l.coeff, pow_mul, Nat.mul_comm]
    _ ≤ 2 ^ l.offset * (2 * (n + 1)) ^ l.coeff := Nat.mul_le_mul_left _ hpow
    _ = 2 ^ (l.coeff + l.offset) * (n + 1) ^ l.coeff := by
          rw [mul_pow, pow_add]; ring

/-- Log bound dominating `Nat.log 2 (p.eval n + 1) + 1` for any polynomial `p`. -/
def PolyBound.logUpper (p : PolyBound) : LogBound :=
  ⟨p.deg, Nat.log 2 (p.coeff + 1) + 2⟩

/-- Helper: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem nat_log2_mul_le (a b : Nat) :
    Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have h1 : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by omega) a
  have h2 : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by omega) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc
      a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt h1 h2
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
        rw [← pow_add]; congr 1; omega
  have hlt : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    Nat.log_lt_of_lt_pow (Nat.mul_ne_zero ha hb) hmul
  omega

/-- Helper: `Nat.log 2 (a ^ d) ≤ d * (Nat.log 2 a + 1)`. -/
theorem nat_log2_pow_le (a d : Nat) :
    Nat.log 2 (a ^ d) ≤ d * (Nat.log 2 a + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ]
    have hm := nat_log2_mul_le (a ^ d) a
    calc
      Nat.log 2 (a ^ d * a) ≤ Nat.log 2 (a ^ d) + Nat.log 2 a + 1 := hm
      _ ≤ d * (Nat.log 2 a + 1) + Nat.log 2 a + 1 := by omega
      _ = (d + 1) * (Nat.log 2 a + 1) := by ring

/-- Exact logarithmic upper bound on `Nat.log 2 (p.eval n + 1) + 1`. -/
theorem PolyBound.log2_eval_succ_le (p : PolyBound) (n : Nat) :
    Nat.log 2 (p.eval n + 1) + 1 ≤ p.logUpper.eval n := by
  unfold PolyBound.eval PolyBound.logUpper LogBound.eval
  dsimp only
  have hpos : 1 ≤ (n + 1) ^ p.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hle : p.coeff * (n + 1) ^ p.deg + 1 ≤ (p.coeff + 1) * (n + 1) ^ p.deg := by nlinarith
  have h1 : Nat.log 2 (p.coeff * (n + 1) ^ p.deg + 1) ≤
      Nat.log 2 ((p.coeff + 1) * (n + 1) ^ p.deg) := Nat.log_mono_right hle
  have h2 := nat_log2_mul_le (p.coeff + 1) ((n + 1) ^ p.deg)
  have h3 := nat_log2_pow_le (n + 1) p.deg
  omega

/-- LSB-first binary word of length `k` representing `m mod 2^k`. -/
def bitsOfNat (k m : Nat) : Word :=
  List.ofFn (fun i : Fin k => m.testBit i.val)

/-- Length of `bitsOfNat k m` is `k`. -/
@[simp] theorem bitsOfNat_length (k m : Nat) : (bitsOfNat k m).length = k := by
  simp [bitsOfNat]

/-- Bit `i` of `bitsOfNat k m` for `i < k`. -/
theorem bitsOfNat_getD {k m i : Nat} (hi : i < k) :
    (bitsOfNat k m).getD i false = m.testBit i := by
  unfold bitsOfNat
  rw [List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [hi]

/-- LSB-first natural number decoded from a binary word. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- `natOfBits` of a word of length `k` is strictly less than `2 ^ k`. -/
theorem natOfBits_lt (w : Word) : natOfBits w < 2 ^ w.length := by
  induction w with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Bit `i` of `natOfBits w` equals `w.getD i false`. -/
theorem testBit_natOfBits (w : Word) (i : Nat) :
    (natOfBits w).testBit i = w.getD i false := by
  induction w generalizing i with
  | nil => simp [natOfBits]
  | cons b bs ih =>
    cases i with
    | zero =>
      cases b <;> simp [natOfBits]
    | succ i =>
      simp only [natOfBits, List.getD_cons_succ]
      rw [Nat.testBit_succ]
      have hdiv : ((if b then 1 else 0) + 2 * natOfBits bs) / 2 = natOfBits bs := by
        cases b with
        | false => simp
        | true => simp; omega
      rw [hdiv, ih]

/-- `natOfBits (bitsOfNat k m) = m % 2 ^ k`. -/
theorem natOfBits_bitsOfNat_mod (k m : Nat) :
    natOfBits (bitsOfNat k m) = m % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_natOfBits, Nat.testBit_mod_two_pow]
  by_cases hi : i < k
  · rw [bitsOfNat_getD hi]
    simp [hi]
  · simp only [hi, decide_false, Bool.false_and]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    rfl

/-- `natOfBits` is a left inverse to `bitsOfNat k` on `{m | m < 2 ^ k}`. -/
theorem natOfBits_bitsOfNat {k m : Nat} (hm : m < 2 ^ k) :
    natOfBits (bitsOfNat k m) = m := by
  rw [natOfBits_bitsOfNat_mod, Nat.mod_eq_of_lt hm]

/-- `bitsOfNat w.length (natOfBits w) = w`. -/
@[simp] theorem bitsOfNat_natOfBits (w : Word) :
    bitsOfNat w.length (natOfBits w) = w := by
  apply List.ext_getElem
  · simp
  · intro i hi1 hi2
    simp only [bitsOfNat, List.getElem_ofFn, testBit_natOfBits, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_getElem hi2]
    rfl

/-- Injectivity of `bitsOfNat k` on `{m | m < 2 ^ k}`. -/
theorem bitsOfNat_inj {k a b : Nat} (ha : a < 2 ^ k) (hb : b < 2 ^ k)
    (h : bitsOfNat k a = bitsOfNat k b) : a = b := by
  have := congrArg natOfBits h
  rw [natOfBits_bitsOfNat ha, natOfBits_bitsOfNat hb] at this
  exact this

/-- Index of the first `false` bit in a word (or `w.length` if all bits are `true`). -/
def firstFalseIdx : Word → Nat
  | [] => 0
  | false :: _ => 0
  | true :: bs => 1 + firstFalseIdx bs

/-- `firstFalseIdx` on `1^k 0 rest` returns `k`. -/
@[simp] theorem firstFalseIdx_unary (k : Nat) (rest : Word) :
    firstFalseIdx (List.replicate k true ++ false :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, firstFalseIdx]
    omega

/-- Self-delimiting pairing of two binary words: `1^{|u|} 0 u v`. -/
def pairWord (u v : Word) : Word :=
  List.replicate u.length true ++ false :: (u ++ v)

/-- Length of `pairWord u v` is `2 * |u| + 1 + |v|`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + 1 + v.length := by
  simp [pairWord]
  omega

/-- Left inverse to `pairWord`. -/
def unpairWord (w : Word) : Word × Word :=
  let len := firstFalseIdx w
  ((w.drop (len + 1)).take len, w.drop (2 * len + 1))

/-- Exact inversion `unpairWord (pairWord u v) = (u, v)`. -/
@[simp] theorem unpairWord_pairWord (u v : Word) :
    unpairWord (pairWord u v) = (u, v) := by
  unfold unpairWord pairWord
  have hidx : firstFalseIdx (List.replicate u.length true ++ false :: (u ++ v)) = u.length :=
    firstFalseIdx_unary u.length (u ++ v)
  rw [hidx]
  dsimp only
  have hdrop1 : (List.replicate u.length true ++ false :: (u ++ v)).drop (u.length + 1) = u ++ v := by
    have h1 : List.replicate u.length true ++ false :: (u ++ v) =
        (List.replicate u.length true ++ [false]) ++ (u ++ v) := by
      simp [List.append_assoc]
    rw [h1, List.drop_left' (by simp)]
  have hdrop2 : (List.replicate u.length true ++ false :: (u ++ v)).drop (2 * u.length + 1) = v := by
    have h2 : List.replicate u.length true ++ false :: (u ++ v) =
        (List.replicate u.length true ++ [false] ++ u) ++ v := by
      simp [List.append_assoc]
    rw [h2, List.drop_left' (by simp; omega)]
  rw [hdrop1, hdrop2, List.take_left]

/-- `pairWord` is injective in both coordinates. -/
theorem pairWord_inj {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have := congrArg unpairWord h
  simpa using this

/-- Bit-level formula for `pairWord u v`. -/
theorem getD_pairWord (u v : Word) (k : Nat) :
    (pairWord u v).getD k false =
      if k < u.length then true
      else if k = u.length then false
      else if k < 2 * u.length + 1 then u.getD (k - (u.length + 1)) false
      else v.getD (k - (2 * u.length + 1)) false := by
  unfold pairWord
  simp only [List.getD_eq_getElem?_getD]
  by_cases h1 : k < u.length
  · simp only [h1, ↓reduceIte]
    rw [List.getElem?_append_left (by simp [h1])]
    simp [h1]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : k = u.length
    · subst h2
      simp only [↓reduceIte]
      rw [List.getElem?_append_right (by simp)]
      simp
    · simp only [h2, ↓reduceIte]
      by_cases h3 : k < 2 * u.length + 1
      · simp only [h3, ↓reduceIte]
        have ha : List.replicate u.length true ++ false :: (u ++ v) =
            (List.replicate u.length true ++ [false]) ++ (u ++ v) := by simp [List.append_assoc]
        rw [ha, List.getElem?_append_right (by simp; omega)]
        have hlen : (List.replicate u.length true ++ [false]).length = u.length + 1 := by simp
        rw [hlen, List.getElem?_append_left (by omega)]
      · simp only [h3, ↓reduceIte]
        have ha : List.replicate u.length true ++ false :: (u ++ v) =
            (List.replicate u.length true ++ [false] ++ u) ++ v := by simp [List.append_assoc]
        rw [ha, List.getElem?_append_right (by simp; omega)]
        have hlen : (List.replicate u.length true ++ [false] ++ u).length = 2 * u.length + 1 := by
          simp; omega
        rw [hlen]

/-- Encode `(x, k)` for a natural index `k` of fixed bit-width `b`: `pairWord x (bitsOfNat b k)`. -/
def encodeInputIndex (x : Word) (b k : Nat) : Word :=
  pairWord x (bitsOfNat b k)

/-- `encodeInputIndex` is injective on `k < 2 ^ b`. -/
theorem encodeInputIndex_inj {x₁ x₂ : Word} {b k₁ k₂ : Nat}
    (hk₁ : k₁ < 2 ^ b) (hk₂ : k₂ < 2 ^ b)
    (h : encodeInputIndex x₁ b k₁ = encodeInputIndex x₂ b k₂) : x₁ = x₂ ∧ k₁ = k₂ := by
  obtain ⟨hx, hb⟩ := pairWord_inj h
  exact ⟨hx, bitsOfNat_inj hk₁ hk₂ hb⟩

/-! ## Section 2: Concrete Unbounded-Fan-In Oracle Circuit AST (`OracleCircuitW`) -/

/-- Concrete unbounded-fan-in Boolean oracle circuit AST.
Leaves are strictly `const b` or single input bit `input idx`, so no computation is hidden in
leaves. An `.oracle qs` gate queries the oracle on the bit-vector produced by `qs` whenever
`qs` is non-empty; a degenerate 0-width gate `.oracle []` carries zero query wires and outputs
`false`. -/
inductive OracleCircuitW where
  -- Constant Boolean leaf.
  | const (b : Bool)
  -- Single input bit `x.getD idx false`.
  | input (idx : Nat)
  -- Boolean negation gate.
  | not (c : OracleCircuitW)
  -- Unbounded-fan-in conjunction gate.
  | and (cs : List OracleCircuitW)
  -- Unbounded-fan-in disjunction gate.
  | or (cs : List OracleCircuitW)
  -- Oracle gate querying `A` on the bit-string formed by `qs` (inactive if `qs = []`).
  | oracle (qs : List OracleCircuitW)
  deriving Repr

mutual
  /-- Executable evaluation of an `OracleCircuitW` with oracle `A` on input `x`. -/
  def OracleCircuitW.eval (A : Lang) (x : Word) : OracleCircuitW → Bool
    | .const b => b
    | .input idx => x.getD idx false
    | .not c => !(OracleCircuitW.eval A x c)
    | .and cs => OracleCircuitW.evalAndList A x cs
    | .or cs => OracleCircuitW.evalOrList A x cs
    | .oracle [] => false
    | .oracle (q :: qs) => A (OracleCircuitW.eval A x q :: OracleCircuitW.evalList A x qs)

  /-- Evaluate a list of subcircuits to a word of output bits. -/
  def OracleCircuitW.evalList (A : Lang) (x : Word) : List OracleCircuitW → Word
    | [] => []
    | c :: cs => OracleCircuitW.eval A x c :: OracleCircuitW.evalList A x cs

  /-- Conjunction over a list of subcircuits. -/
  def OracleCircuitW.evalAndList (A : Lang) (x : Word) : List OracleCircuitW → Bool
    | [] => true
    | c :: cs => OracleCircuitW.eval A x c && OracleCircuitW.evalAndList A x cs

  /-- Disjunction over a list of subcircuits. -/
  def OracleCircuitW.evalOrList (A : Lang) (x : Word) : List OracleCircuitW → Bool
    | [] => false
    | c :: cs => OracleCircuitW.eval A x c || OracleCircuitW.evalOrList A x cs
end

/-- `evalList` equals `List.map (eval A x)`. -/
theorem OracleCircuitW.evalList_eq_map (A : Lang) (x : Word) (cs : List OracleCircuitW) :
    OracleCircuitW.evalList A x cs = cs.map (OracleCircuitW.eval A x) := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [OracleCircuitW.evalList, ih]

/-- `evalAndList` equals `true` iff every subcircuit evaluates to `true`. -/
theorem OracleCircuitW.evalAndList_eq_true (A : Lang) (x : Word) (cs : List OracleCircuitW) :
    OracleCircuitW.evalAndList A x cs = true ↔ ∀ c ∈ cs, OracleCircuitW.eval A x c = true := by
  induction cs with
  | nil => simp [OracleCircuitW.evalAndList]
  | cons c cs ih => simp [OracleCircuitW.evalAndList, ih]

/-- `evalOrList` equals `true` iff some subcircuit evaluates to `true`. -/
theorem OracleCircuitW.evalOrList_eq_true (A : Lang) (x : Word) (cs : List OracleCircuitW) :
    OracleCircuitW.evalOrList A x cs = true ↔ ∃ c ∈ cs, OracleCircuitW.eval A x c = true := by
  induction cs with
  | nil => simp [OracleCircuitW.evalOrList]
  | cons c cs ih => simp [OracleCircuitW.evalOrList, ih]

mutual
  /-- Maximum oracle-gate query width (`qs.length`) across all oracle gates in the circuit. -/
  def OracleCircuitW.maxOracleWidth : OracleCircuitW → Nat
    | .const _ => 0
    | .input _ => 0
    | .not c => OracleCircuitW.maxOracleWidth c
    | .and cs => OracleCircuitW.maxOracleWidthList cs
    | .or cs => OracleCircuitW.maxOracleWidthList cs
    | .oracle qs => max qs.length (OracleCircuitW.maxOracleWidthList qs)

  /-- Maximum oracle-gate width over a list of subcircuits. -/
  def OracleCircuitW.maxOracleWidthList : List OracleCircuitW → Nat
    | [] => 0
    | c :: cs => max (OracleCircuitW.maxOracleWidth c) (OracleCircuitW.maxOracleWidthList cs)
end

mutual
  /-- Gate depth of an `OracleCircuitW` (leaves have depth `0`). -/
  def OracleCircuitW.circuitDepth : OracleCircuitW → Nat
    | .const _ => 0
    | .input _ => 0
    | .not c => 1 + OracleCircuitW.circuitDepth c
    | .and cs => 1 + OracleCircuitW.circuitDepthList cs
    | .or cs => 1 + OracleCircuitW.circuitDepthList cs
    | .oracle qs => 1 + OracleCircuitW.circuitDepthList qs

  /-- Maximum gate depth over a list of subcircuits. -/
  def OracleCircuitW.circuitDepthList : List OracleCircuitW → Nat
    | [] => 0
    | c :: cs => max (OracleCircuitW.circuitDepth c) (OracleCircuitW.circuitDepthList cs)
end

mutual
  /-- Maximum number of nested oracle gates along any root-to-leaf path. -/
  def OracleCircuitW.oracleDepth : OracleCircuitW → Nat
    | .const _ => 0
    | .input _ => 0
    | .not c => OracleCircuitW.oracleDepth c
    | .and cs => OracleCircuitW.oracleDepthList cs
    | .or cs => OracleCircuitW.oracleDepthList cs
    | .oracle [] => 0
    | .oracle (q :: qs) => 1 + max (OracleCircuitW.oracleDepth q) (OracleCircuitW.oracleDepthList qs)

  /-- Maximum oracle depth over a list of subcircuits. -/
  def OracleCircuitW.oracleDepthList : List OracleCircuitW → Nat
    | [] => 0
    | c :: cs => max (OracleCircuitW.oracleDepth c) (OracleCircuitW.oracleDepthList cs)
end

mutual
  /-- Total number of AST nodes (circuit size) in an `OracleCircuitW`. -/
  def OracleCircuitW.circuitSize : OracleCircuitW → Nat
    | .const _ => 1
    | .input _ => 1
    | .not c => 1 + OracleCircuitW.circuitSize c
    | .and cs => 1 + OracleCircuitW.circuitSizeList cs
    | .or cs => 1 + OracleCircuitW.circuitSizeList cs
    | .oracle qs => 1 + OracleCircuitW.circuitSizeList qs

  /-- Total size over a list of subcircuits. -/
  def OracleCircuitW.circuitSizeList : List OracleCircuitW → Nat
    | [] => 0
    | c :: cs => OracleCircuitW.circuitSize c + OracleCircuitW.circuitSizeList cs
end

mutual
  /-- Total count of active (non-empty) oracle gates in an `OracleCircuitW`. -/
  def OracleCircuitW.oracleGateCount : OracleCircuitW → Nat
    | .const _ => 0
    | .input _ => 0
    | .not c => OracleCircuitW.oracleGateCount c
    | .and cs => OracleCircuitW.oracleGateCountList cs
    | .or cs => OracleCircuitW.oracleGateCountList cs
    | .oracle [] => 0
    | .oracle (q :: qs) =>
      1 + OracleCircuitW.oracleGateCount q + OracleCircuitW.oracleGateCountList qs

  /-- Total active oracle gate count over a list of subcircuits. -/
  def OracleCircuitW.oracleGateCountList : List OracleCircuitW → Nat
    | [] => 0
    | c :: cs => OracleCircuitW.oracleGateCount c + OracleCircuitW.oracleGateCountList cs
end

mutual
  /-- Exact list of all oracle queries issued while evaluating `c` on `(A, x)`. -/
  def OracleCircuitW.querySet (A : Lang) (x : Word) : OracleCircuitW → List Word
    | .const _ => []
    | .input _ => []
    | .not c => OracleCircuitW.querySet A x c
    | .and cs => OracleCircuitW.querySetList A x cs
    | .or cs => OracleCircuitW.querySetList A x cs
    | .oracle [] => []
    | .oracle (q :: qs) =>
      (OracleCircuitW.eval A x q :: OracleCircuitW.evalList A x qs) ::
        (OracleCircuitW.querySet A x q ++ OracleCircuitW.querySetList A x qs)

  /-- Exact list of oracle queries issued across a list of subcircuits. -/
  def OracleCircuitW.querySetList (A : Lang) (x : Word) : List OracleCircuitW → List Word
    | [] => []
    | c :: cs => OracleCircuitW.querySet A x c ++ OracleCircuitW.querySetList A x cs
end

mutual
  /-- Erase all oracle gates of width `0` (replacing `.oracle []` by `.const false`). -/
  def OracleCircuitW.eraseZeroOracles : OracleCircuitW → OracleCircuitW
    | .const b => .const b
    | .input idx => .input idx
    | .not c => .not (OracleCircuitW.eraseZeroOracles c)
    | .and cs => .and (OracleCircuitW.eraseZeroOraclesList cs)
    | .or cs => .or (OracleCircuitW.eraseZeroOraclesList cs)
    | .oracle [] => .const false
    | .oracle (q :: qs) =>
      .oracle (OracleCircuitW.eraseZeroOracles q :: OracleCircuitW.eraseZeroOraclesList qs)

  /-- Map `eraseZeroOracles` over a list of subcircuits. -/
  def OracleCircuitW.eraseZeroOraclesList : List OracleCircuitW → List OracleCircuitW
    | [] => []
    | c :: cs => OracleCircuitW.eraseZeroOracles c :: OracleCircuitW.eraseZeroOraclesList cs
end

mutual
  /-- Oracle congruence for `OracleCircuitW`: if `A` and `B` agree on every query in
  `c.querySet A x`, then `c.eval A x = c.eval B x`. -/
  theorem OracleCircuitW.eval_congr_on_querySet (A B : Lang) (x : Word) :
      (c : OracleCircuitW) →
      (∀ q ∈ OracleCircuitW.querySet A x c, A q = B q) →
      OracleCircuitW.eval A x c = OracleCircuitW.eval B x c
    | .const _, _ => rfl
    | .input _, _ => rfl
    | .not c, h => by
      simp only [OracleCircuitW.eval]
      rw [OracleCircuitW.eval_congr_on_querySet A B x c h]
    | .and cs, h =>
      (OracleCircuitW.evalList_congr_on_querySet A B x cs h).2.1
    | .or cs, h =>
      (OracleCircuitW.evalList_congr_on_querySet A B x cs h).2.2
    | .oracle [], _ => rfl
    | .oracle (q0 :: qs0), h => by
      simp only [OracleCircuitW.querySet, List.mem_cons, List.mem_append] at h
      have hq0 := OracleCircuitW.eval_congr_on_querySet A B x q0
        (fun w hw => h w (Or.inr (Or.inl hw)))
      have hqs0 := (OracleCircuitW.evalList_congr_on_querySet A B x qs0
        (fun w hw => h w (Or.inr (Or.inr hw)))).1
      have htop : A (OracleCircuitW.eval A x q0 :: OracleCircuitW.evalList A x qs0) =
          B (OracleCircuitW.eval A x q0 :: OracleCircuitW.evalList A x qs0) :=
        h _ (Or.inl rfl)
      simp only [OracleCircuitW.eval]
      rw [← hq0, ← hqs0, htop]

  /-- List-level oracle congruence for `OracleCircuitW`. -/
  theorem OracleCircuitW.evalList_congr_on_querySet (A B : Lang) (x : Word) :
      (cs : List OracleCircuitW) →
      (∀ q ∈ OracleCircuitW.querySetList A x cs, A q = B q) →
      OracleCircuitW.evalList A x cs = OracleCircuitW.evalList B x cs ∧
      OracleCircuitW.evalAndList A x cs = OracleCircuitW.evalAndList B x cs ∧
      OracleCircuitW.evalOrList A x cs = OracleCircuitW.evalOrList B x cs
    | [], _ => ⟨rfl, rfl, rfl⟩
    | c :: cs, h => by
      simp only [OracleCircuitW.querySetList, List.mem_append] at h
      have hc := OracleCircuitW.eval_congr_on_querySet A B x c (fun q hq => h q (Or.inl hq))
      obtain ⟨hL, hA, hO⟩ := OracleCircuitW.evalList_congr_on_querySet A B x cs
        (fun q hq => h q (Or.inr hq))
      exact ⟨by simp [OracleCircuitW.evalList, hc, hL],
        by simp [OracleCircuitW.evalAndList, hc, hA],
        by simp [OracleCircuitW.evalOrList, hc, hO]⟩
end

mutual
  /-- Every query issued by `c` has length bounded by `c.maxOracleWidth`. -/
  theorem OracleCircuitW.querySet_length_le_maxOracleWidth (A : Lang) (x : Word) :
      (c : OracleCircuitW) → ∀ q ∈ c.querySet A x, q.length ≤ c.maxOracleWidth
    | .const _, _, hq => by simp [OracleCircuitW.querySet] at hq
    | .input _, _, hq => by simp [OracleCircuitW.querySet] at hq
    | .not c, q, hq => OracleCircuitW.querySet_length_le_maxOracleWidth A x c q hq
    | .and cs, q, hq => OracleCircuitW.querySetList_length_le_maxOracleWidth A x cs q hq
    | .or cs, q, hq => OracleCircuitW.querySetList_length_le_maxOracleWidth A x cs q hq
    | .oracle [], _, hq => by simp [OracleCircuitW.querySet] at hq
    | .oracle (q0 :: qs0), q, hq => by
      simp only [OracleCircuitW.querySet, List.mem_cons, List.mem_append] at hq
      simp only [OracleCircuitW.maxOracleWidth, List.length_cons, OracleCircuitW.maxOracleWidthList]
      rcases hq with rfl | hq0 | hqs0
      · simp only [List.length_cons, OracleCircuitW.evalList_eq_map, List.length_map]
        exact le_max_left _ _
      · exact le_trans (OracleCircuitW.querySet_length_le_maxOracleWidth A x q0 q hq0)
          (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact le_trans (OracleCircuitW.querySetList_length_le_maxOracleWidth A x qs0 q hqs0)
          (le_trans (le_max_right _ _) (le_max_right _ _))

  /-- List-level query-length bound by `maxOracleWidthList`. -/
  theorem OracleCircuitW.querySetList_length_le_maxOracleWidth (A : Lang) (x : Word) :
      (cs : List OracleCircuitW) →
      ∀ q ∈ OracleCircuitW.querySetList A x cs, q.length ≤ OracleCircuitW.maxOracleWidthList cs
    | [], _, hq => by simp [OracleCircuitW.querySetList] at hq
    | c :: cs, q, hq => by
      simp only [OracleCircuitW.querySetList, List.mem_append] at hq
      simp only [OracleCircuitW.maxOracleWidthList]
      rcases hq with h1 | h2
      · exact le_trans (OracleCircuitW.querySet_length_le_maxOracleWidth A x c q h1) (le_max_left _ _)
      · exact le_trans (OracleCircuitW.querySetList_length_le_maxOracleWidth A x cs q h2)
          (le_max_right _ _)
end

mutual
  /-- Zero-width oracle circuits have empty `querySet`. -/
  theorem OracleCircuitW.querySet_empty_of_maxOracleWidth_zero (A : Lang) (x : Word) :
      (c : OracleCircuitW) → c.maxOracleWidth = 0 → c.querySet A x = []
    | .const _, _ => rfl
    | .input _, _ => rfl
    | .not c, hw => OracleCircuitW.querySet_empty_of_maxOracleWidth_zero A x c hw
    | .and cs, hw => OracleCircuitW.querySetList_empty_of_maxOracleWidth_zero A x cs hw
    | .or cs, hw => OracleCircuitW.querySetList_empty_of_maxOracleWidth_zero A x cs hw
    | .oracle [], _ => rfl
    | .oracle (_ :: _), hw => by simp [OracleCircuitW.maxOracleWidth] at hw

  /-- List-level zero-width empty querySet lemma. -/
  theorem OracleCircuitW.querySetList_empty_of_maxOracleWidth_zero (A : Lang) (x : Word) :
      (cs : List OracleCircuitW) →
      OracleCircuitW.maxOracleWidthList cs = 0 →
      OracleCircuitW.querySetList A x cs = []
    | [], _ => rfl
    | c :: cs, hw => by
      simp only [OracleCircuitW.maxOracleWidthList, Nat.max_eq_zero_iff] at hw
      simp only [OracleCircuitW.querySetList]
      rw [OracleCircuitW.querySet_empty_of_maxOracleWidth_zero A x c hw.1,
        OracleCircuitW.querySetList_empty_of_maxOracleWidth_zero A x cs hw.2]
      rfl
end

/-- Zero-width oracle circuits are completely independent of the oracle `A`. -/
theorem OracleCircuitW.eval_eq_of_maxOracleWidth_zero
    (c : OracleCircuitW) (hw : c.maxOracleWidth = 0) (A B : Lang) (x : Word) :
    c.eval A x = c.eval B x := by
  apply OracleCircuitW.eval_congr_on_querySet
  rw [OracleCircuitW.querySet_empty_of_maxOracleWidth_zero A x c hw]
  intro q hq
  cases hq

/-! ## Section 3: Concrete Clocked `WordProg`, Oracle Programs, and Logspace RST Machines -/

/-- Concrete syntactic natural-number index and length expressions over `(x, w, env)`. -/
inductive NatExpr where
  -- Constant natural number.
  | const (c : Nat)
  -- Length `x.length` of the input word.
  | inLen
  -- Length `w.length` of the auxiliary/witness word.
  | witLen
  -- Environment variable `env.getD idx 0`.
  | var (idx : Nat)
  -- Addition `a + b`.
  | add (a b : NatExpr)
  -- Truncating subtraction `a - b`.
  | sub (a b : NatExpr)
  -- Multiplication `a * b`.
  | mul (a b : NatExpr)
  -- Integer division `a / b`.
  | div (a b : NatExpr)
  -- Remainder `a % b`.
  | mod (a b : NatExpr)
  -- Evaluate polynomial `p` at `e`.
  | poly (p : PolyBound) (e : NatExpr)
  -- Evaluate logarithmic bound `l` at `e`.
  | logBound (l : LogBound) (e : NatExpr)
  -- Floor base-`2` logarithm `Nat.log 2 e`.
  | log2 (e : NatExpr)
  -- Power of two `2 ^ Nat.log 2 e` (bounded by `max 1 e`).
  | pow2Log (e : NatExpr)
  -- First `false` index in `x.drop off`.
  | firstFalseIn (off : NatExpr)
  -- First `false` index in `w.drop off`.
  | firstFalseWit (off : NatExpr)
  -- Left component of Cantor pairing inverse `(Nat.unpair e).1`.
  | unpairL (e : NatExpr)
  -- Right component of Cantor pairing inverse `(Nat.unpair e).2`.
  | unpairR (e : NatExpr)
  deriving DecidableEq, Repr

/-- Executable evaluation of a `NatExpr` on `(x, w, env)`. -/
def NatExpr.eval : NatExpr → Word → Word → List Nat → Nat
  | .const c, _, _, _ => c
  | .inLen, x, _, _ => x.length
  | .witLen, _, w, _ => w.length
  | .var i, _, _, env => env.getD i 0
  | .add a b, x, w, env => a.eval x w env + b.eval x w env
  | .sub a b, x, w, env => a.eval x w env - b.eval x w env
  | .mul a b, x, w, env => a.eval x w env * b.eval x w env
  | .div a b, x, w, env => a.eval x w env / b.eval x w env
  | .mod a b, x, w, env => a.eval x w env % b.eval x w env
  | .poly p e, x, w, env => p.eval (e.eval x w env)
  | .logBound l e, x, w, env => l.eval (e.eval x w env)
  | .log2 e, x, w, env => Nat.log 2 (e.eval x w env)
  | .pow2Log e, x, w, env => 2 ^ Nat.log 2 (e.eval x w env)
  | .firstFalseIn off, x, w, env => firstFalseIdx (x.drop (off.eval x w env))
  | .firstFalseWit off, x, w, env => firstFalseIdx (w.drop (off.eval x w env))
  | .unpairL e, x, w, env => (Nat.unpair (e.eval x w env)).1
  | .unpairR e, x, w, env => (Nat.unpair (e.eval x w env)).2

/-- Structural polynomial upper bound on `NatExpr.eval x w env` as a function of
`N = max (max x.length w.length) (env.foldl max 0)`. -/
def NatExpr.valBound : NatExpr → PolyBound
  | .const c => PolyBound.const c
  | .inLen => PolyBound.idPlusOne
  | .witLen => PolyBound.idPlusOne
  | .var _ => PolyBound.idPlusOne
  | .add a b => a.valBound.add b.valBound
  | .sub a _ => a.valBound
  | .mul a b => a.valBound.mul b.valBound
  | .div a _ => a.valBound
  | .mod a _ => a.valBound
  | .poly p e => p.comp e.valBound
  | .logBound l e =>
      (PolyBound.const l.coeff).mul (e.valBound.add (PolyBound.const 1)) |>.add (PolyBound.const l.offset)
  | .log2 e => e.valBound
  | .pow2Log e => e.valBound.atLeastOne
  | .firstFalseIn _ => PolyBound.idPlusOne
  | .firstFalseWit _ => PolyBound.idPlusOne
  | .unpairL e => e.valBound
  | .unpairR e => e.valBound

/-- Combined size measure of the evaluation context `(x, w, env)`. -/
def ctxSize (x w : Word) (env : List Nat) : Nat :=
  max (max x.length w.length) (env.foldl max 0)

/-- Every `env.getD i 0` is bounded by `env.foldl max 0`. -/
theorem getD_le_foldl_max (env : List Nat) (i : Nat) :
    env.getD i 0 ≤ env.foldl max 0 := by
  have hgen : ∀ (acc : Nat), env.getD i 0 ≤ env.foldl max acc ∨ False := by
    intro acc
    left
    induction env generalizing i acc with
    | nil => simp
    | cons a as ih =>
      cases i with
      | zero =>
        simp only [List.getD_cons_zero, List.foldl_cons]
        have hmono : ∀ (l : List Nat) (u : Nat), u ≤ l.foldl max u := by
          intro l
          induction l with
          | nil => intro u; exact le_rfl
          | cons b bs ihb =>
            intro u
            simp only [List.foldl_cons]
            exact le_trans (le_max_left u b) (ihb _)
        exact le_trans (le_max_right acc a) (hmono as (max acc a))
      | succ i =>
        simp only [List.getD_cons_succ, List.foldl_cons]
        exact ih i (max acc a)
  exact (hgen 0).elim id False.elim

/-- `firstFalseIdx w ≤ w.length`. -/
theorem firstFalseIdx_le_length (w : Word) : firstFalseIdx w ≤ w.length := by
  induction w with
  | nil => simp [firstFalseIdx]
  | cons b bs ih =>
    cases b with
    | false => simp [firstFalseIdx]
    | true => simp [firstFalseIdx]; omega

/-- `Nat.log 2 m ≤ m` for every `m`. -/
theorem nat_log2_le_self (m : Nat) : Nat.log 2 m ≤ m := by
  cases m with
  | zero => simp
  | succ m =>
    have h1 : Nat.log 2 (m + 1) < 2 ^ Nat.log 2 (m + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
    omega

/-- Unconditional structural polynomial bound on `NatExpr.eval`. -/
theorem NatExpr.eval_le_valBound (e : NatExpr) (x w : Word) (env : List Nat) :
    e.eval x w env ≤ e.valBound.eval (ctxSize x w env) := by
  induction e with
  | const c => simp [NatExpr.eval, NatExpr.valBound]
  | inLen =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_idPlusOne, ctxSize]
    omega
  | witLen =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_idPlusOne, ctxSize]
    omega
  | var i =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_idPlusOne, ctxSize]
    have h := getD_le_foldl_max env i
    omega
  | add a b iha ihb =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.add_le_add iha ihb) (PolyBound.le_add_eval _ _ _)
  | sub a b iha _ =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.sub_le _ _) iha
  | mul a b iha ihb =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_mul]
    exact Nat.mul_le_mul iha ihb
  | div a b iha _ =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.div_le_self _ _) iha
  | mod a b iha _ =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.mod_le _ _) iha
  | poly p e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (p.eval_mono ihe) (p.eval_comp_le e.valBound _)
  | logBound l e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound, LogBound.eval]
    have hlog : Nat.log 2 (e.eval x w env + 1) ≤ e.eval x w env + 1 := nat_log2_le_self _
    have h1 : Nat.log 2 (e.eval x w env + 1) + 1 ≤
        (e.valBound.add (PolyBound.const 1)).eval (ctxSize x w env) + 1 := by
      have ha := PolyBound.le_add_eval e.valBound (PolyBound.const 1) (ctxSize x w env)
      simp only [PolyBound.eval_const] at ha
      omega
    have h2 : Nat.log 2 (e.eval x w env + 1) ≤ e.valBound.eval (ctxSize x w env) := by
      cases he : e.eval x w env with
      | zero => simp
      | succ m =>
        have hlt : Nat.log 2 (m + 1 + 1) ≤ m + 1 := by
          have : Nat.log 2 (m + 1 + 1) < 2 ^ Nat.log 2 (m + 1 + 1) := Nat.lt_two_pow_self
          have : 2 ^ Nat.log 2 (m + 1 + 1) ≤ m + 1 + 1 := Nat.pow_log_le_self 2 (by omega)
          omega
        rw [he] at ihe
        omega
    have hadd1 : e.valBound.eval (ctxSize x w env) + 1 ≤
        (e.valBound.add (PolyBound.const 1)).eval (ctxSize x w env) := by
      simpa using PolyBound.le_add_eval e.valBound (PolyBound.const 1) (ctxSize x w env)
    have hmul : l.coeff * (Nat.log 2 (e.eval x w env + 1) + 1) ≤
        ((PolyBound.const l.coeff).mul (e.valBound.add (PolyBound.const 1))).eval (ctxSize x w env) := by
      rw [PolyBound.eval_mul, PolyBound.eval_const]
      exact Nat.mul_le_mul_left _ (by omega)
    have hsum := PolyBound.le_add_eval
      ((PolyBound.const l.coeff).mul (e.valBound.add (PolyBound.const 1)))
      (PolyBound.const l.offset) (ctxSize x w env)
    simp only [PolyBound.eval_const] at hsum
    omega
  | log2 e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (nat_log2_le_self _) ihe
  | pow2Log e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound]
    have h1 := e.valBound.one_le_atLeastOne (ctxSize x w env)
    cases h : e.eval x w env with
    | zero => simpa using h1.1
    | succ m =>
      have hp : 2 ^ Nat.log 2 (m + 1) ≤ m + 1 := Nat.pow_log_le_self 2 (Nat.succ_ne_zero m)
      omega
  | firstFalseIn off _ =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_idPlusOne, ctxSize]
    have h := firstFalseIdx_le_length (x.drop (off.eval x w env))
    simp only [List.length_drop] at h
    omega
  | firstFalseWit off _ =>
    simp only [NatExpr.eval, NatExpr.valBound, PolyBound.eval_idPlusOne, ctxSize]
    have h := firstFalseIdx_le_length (w.drop (off.eval x w env))
    simp only [List.length_drop] at h
    omega
  | unpairL e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.unpair_left_le _) ihe
  | unpairR e ihe =>
    simp only [NatExpr.eval, NatExpr.valBound]
    exact le_trans (Nat.unpair_right_le _) ihe

/-- Concrete countable syntactic polynomial-time word program AST.
Evaluates on `(x : Word, w : Word, env : List Nat) → Bool`, with intrinsic step counter `steps`
and unconditional structural polynomial time bound `WordProg.steps_le_timeBound`. -/
inductive WordProg where
  -- Constant Boolean output.
  | const (b : Bool)
  -- Read bit `i` of input word `x` (default `false`).
  | inBit (i : NatExpr)
  -- Read bit `i` of auxiliary/witness word `w` (default `false`).
  | witBit (i : NatExpr)
  -- Numeric comparison `a ≤ b`.
  | le (a b : NatExpr)
  -- Numeric equality `a = b`.
  | eq (a b : NatExpr)
  -- Boolean negation.
  | neg (p : WordProg)
  -- Boolean conjunction.
  | conj (p q : WordProg)
  -- Boolean disjunction.
  | disj (p q : WordProg)
  -- Boolean exclusive-OR.
  | xor (p q : WordProg)
  -- Conditional branch.
  | ite (c t e : WordProg)
  -- Push a local natural-number binding onto `env`.
  | letNat (v : NatExpr) (body : WordProg)
  -- Reset environment to `[]`.
  | withEnv0 (body : WordProg)
  -- Reset environment to `[v.eval x w env]`.
  | withEnv1 (v : NatExpr) (body : WordProg)
  -- Slice both input and witness words before running `body`.
  | subSlice (xOff xLen wOff wLen : NatExpr) (body : WordProg)
  -- Swap `x` and `w` before running `body`.
  | swapWords (body : WordProg)
  -- Build a new word `y` of length `len` whose `i`-th bit is `bitProg` on `(x, w, i :: env)`,
  -- then run `body` with `(x, y, env)`.
  | buildWit (len : NatExpr) (bitProg : WordProg) (body : WordProg)
  -- Universal bounded loop: `∀ i < bound, body x w (i :: env) = true`.
  | allRange (bound : NatExpr) (body : WordProg)
  -- Existential bounded loop: `∃ i < bound, body x w (i :: env) = true`.
  | anyRange (bound : NatExpr) (body : WordProg)
  -- Bounded counting predicate: `|{i < bound | body x w (i :: env) = true}| ≥ thresh`.
  | countGe (bound thresh : NatExpr) (body : WordProg)
  -- Bitwise test `(n.testBit bit)`.
  | testBit (n bit : NatExpr)
  deriving DecidableEq, Repr

/-- Executable evaluation of a `WordProg` on `(x, w, env)`. -/
def WordProg.eval : WordProg → Word → Word → List Nat → Bool
  | .const b, _, _, _ => b
  | .inBit i, x, w, env => x.getD (i.eval x w env) false
  | .witBit i, x, w, env => w.getD (i.eval x w env) false
  | .le a b, x, w, env => decide (a.eval x w env ≤ b.eval x w env)
  | .eq a b, x, w, env => decide (a.eval x w env = b.eval x w env)
  | .neg p, x, w, env => !(p.eval x w env)
  | .conj p q, x, w, env => p.eval x w env && q.eval x w env
  | .disj p q, x, w, env => p.eval x w env || q.eval x w env
  | .xor p q, x, w, env => Bool.xor (p.eval x w env) (q.eval x w env)
  | .ite c t e, x, w, env => if c.eval x w env then t.eval x w env else e.eval x w env
  | .letNat v body, x, w, env => body.eval x w (v.eval x w env :: env)
  | .withEnv0 body, x, w, _ => body.eval x w []
  | .withEnv1 v body, x, w, env => body.eval x w [v.eval x w env]
  | .subSlice xOff xLen wOff wLen body, x, w, env =>
      let x' := (x.drop (xOff.eval x w env)).take (xLen.eval x w env)
      let w' := (w.drop (wOff.eval x w env)).take (wLen.eval x w env)
      body.eval x' w' env
  | .swapWords body, x, w, env => body.eval w x env
  | .buildWit len bitProg body, x, w, env =>
      let m := len.eval x w env
      let y := List.ofFn (fun i : Fin m => bitProg.eval x w (i.val :: env))
      body.eval x y env
  | .allRange bound body, x, w, env =>
      let m := bound.eval x w env
      (List.range m).all (fun i => body.eval x w (i :: env))
  | .anyRange bound body, x, w, env =>
      let m := bound.eval x w env
      (List.range m).any (fun i => body.eval x w (i :: env))
  | .countGe bound thresh body, x, w, env =>
      let m := bound.eval x w env
      let t := thresh.eval x w env
      let cnt := ((List.range m).filter (fun i => body.eval x w (i :: env))).length
      decide (t ≤ cnt)
  | .testBit n bit, x, w, env => (n.eval x w env).testBit (bit.eval x w env)

/-- Intrinsic step cost of executing a `WordProg` on `(x, w, env)`. -/
def WordProg.steps : WordProg → Word → Word → List Nat → Nat
  | .const _, _, _, _ => 1
  | .inBit _, _, _, _ => 1
  | .witBit _, _, _, _ => 1
  | .le _ _, _, _, _ => 1
  | .eq _ _, _, _, _ => 1
  | .neg p, x, w, env => 1 + p.steps x w env
  | .conj p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .disj p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .xor p q, x, w, env => 1 + p.steps x w env + q.steps x w env
  | .ite c t e, x, w, env =>
      1 + c.steps x w env + (if c.eval x w env then t.steps x w env else e.steps x w env)
  | .letNat v body, x, w, env => 1 + body.steps x w (v.eval x w env :: env)
  | .withEnv0 body, x, w, _ => 1 + body.steps x w []
  | .withEnv1 v body, x, w, env => 1 + body.steps x w [v.eval x w env]
  | .subSlice xOff xLen wOff wLen body, x, w, env =>
      let x' := (x.drop (xOff.eval x w env)).take (xLen.eval x w env)
      let w' := (w.drop (wOff.eval x w env)).take (wLen.eval x w env)
      1 + body.steps x' w' env
  | .swapWords body, x, w, env => 1 + body.steps w x env
  | .buildWit len bitProg body, x, w, env =>
      let m := len.eval x w env
      let y := List.ofFn (fun i : Fin m => bitProg.eval x w (i.val :: env))
      1 + ((List.range m).map (fun i => bitProg.steps x w (i :: env))).sum + body.steps x y env
  | .allRange bound body, x, w, env =>
      let m := bound.eval x w env
      1 + ((List.range m).map (fun i => body.steps x w (i :: env))).sum
  | .anyRange bound body, x, w, env =>
      let m := bound.eval x w env
      1 + ((List.range m).map (fun i => body.steps x w (i :: env))).sum
  | .countGe bound _ body, x, w, env =>
      let m := bound.eval x w env
      1 + ((List.range m).map (fun i => body.steps x w (i :: env))).sum
  | .testBit _ _, _, _, _ => 1

/-- Structural polynomial upper bound on `WordProg.steps x w env` as a function of
`ctxSize x w env`. -/
def WordProg.timeBound : WordProg → PolyBound
  | .const _ => PolyBound.const 1
  | .inBit _ => PolyBound.const 1
  | .witBit _ => PolyBound.const 1
  | .le _ _ => PolyBound.const 1
  | .eq _ _ => PolyBound.const 1
  | .neg p => (PolyBound.const 1).add p.timeBound
  | .conj p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .disj p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .xor p q => (PolyBound.const 1).add (p.timeBound.add q.timeBound)
  | .ite c t e => (PolyBound.const 1).add (c.timeBound.add (t.timeBound.add e.timeBound))
  | .letNat v body =>
      (PolyBound.const 1).add (body.timeBound.comp (PolyBound.idPlusOne.add v.valBound))
  | .withEnv0 body => (PolyBound.const 1).add body.timeBound
  | .withEnv1 v body =>
      (PolyBound.const 1).add (body.timeBound.comp (PolyBound.idPlusOne.add v.valBound))
  | .subSlice _ _ _ _ body => (PolyBound.const 1).add body.timeBound
  | .swapWords body => (PolyBound.const 1).add body.timeBound
  | .buildWit len bitProg body =>
      let grow := PolyBound.idPlusOne.add len.valBound
      (PolyBound.const 1).add
        ((len.valBound.mul (bitProg.timeBound.comp grow)).add (body.timeBound.comp grow))
  | .allRange bound body =>
      let grow := PolyBound.idPlusOne.add bound.valBound
      (PolyBound.const 1).add (bound.valBound.mul (body.timeBound.comp grow))
  | .anyRange bound body =>
      let grow := PolyBound.idPlusOne.add bound.valBound
      (PolyBound.const 1).add (bound.valBound.mul (body.timeBound.comp grow))
  | .countGe bound _ body =>
      let grow := PolyBound.idPlusOne.add bound.valBound
      (PolyBound.const 1).add (bound.valBound.mul (body.timeBound.comp grow))
  | .testBit _ _ => PolyBound.const 1

private theorem foldl_max_cons_le (a : Nat) (env : List Nat) :
    (a :: env).foldl max 0 ≤ max a (env.foldl max 0) := by
  have hgen : ∀ (l : List Nat) (u v : Nat), u ≤ v → l.foldl max u ≤ l.foldl max v := by
    intro l
    induction l with
    | nil => intro _ _ h; exact h
    | cons b bs ih =>
      intro u v h
      simp only [List.foldl_cons]
      exact ih _ _ (max_le_max h le_rfl)
  have hshift : ∀ (l : List Nat) (u : Nat), l.foldl max u = max u (l.foldl max 0) := by
    intro l
    induction l with
    | nil => intro u; simp
    | cons b bs ih =>
      intro u
      simp only [List.foldl_cons]
      rw [ih (max u b), ih (max 0 b)]
      simp [Nat.max_assoc]
  simp only [List.foldl_cons, Nat.zero_max]
  rw [hshift env a]

private theorem sum_map_range_le {m B : Nat} {f : Nat → Nat} (h : ∀ i < m, f i ≤ B) :
    ((List.range m).map f).sum ≤ m * B := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
    have h1 := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 := h m (Nat.lt_succ_self m)
    have h3 : (m + 1) * B = m * B + B := by ring
    omega

/-- Unconditional polynomial step bound for every `WordProg`. -/
theorem WordProg.steps_le_timeBound (p : WordProg) (x w : Word) (env : List Nat) :
    p.steps x w env ≤ p.timeBound.eval (ctxSize x w env) := by
  induction p generalizing x w env with
  | const _ => simp [WordProg.steps, WordProg.timeBound]
  | inBit _ => simp [WordProg.steps, WordProg.timeBound]
  | witBit _ => simp [WordProg.steps, WordProg.timeBound]
  | le _ _ => simp [WordProg.steps, WordProg.timeBound]
  | eq _ _ => simp [WordProg.steps, WordProg.timeBound]
  | testBit _ _ => simp [WordProg.steps, WordProg.timeBound]
  | neg p ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have h1 := ih x w env
    have h2 := PolyBound.le_add_eval (PolyBound.const 1) p.timeBound (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | conj p q ihp ihq =>
    simp only [WordProg.steps, WordProg.timeBound]
    have h1 := ihp x w env
    have h2 := ihq x w env
    have h3 := PolyBound.le_add_eval p.timeBound q.timeBound (ctxSize x w env)
    have h4 := PolyBound.le_add_eval (PolyBound.const 1) (p.timeBound.add q.timeBound) (ctxSize x w env)
    simp only [PolyBound.eval_const] at h4
    omega
  | disj p q ihp ihq =>
    simp only [WordProg.steps, WordProg.timeBound]
    have h1 := ihp x w env
    have h2 := ihq x w env
    have h3 := PolyBound.le_add_eval p.timeBound q.timeBound (ctxSize x w env)
    have h4 := PolyBound.le_add_eval (PolyBound.const 1) (p.timeBound.add q.timeBound) (ctxSize x w env)
    simp only [PolyBound.eval_const] at h4
    omega
  | xor p q ihp ihq =>
    simp only [WordProg.steps, WordProg.timeBound]
    have h1 := ihp x w env
    have h2 := ihq x w env
    have h3 := PolyBound.le_add_eval p.timeBound q.timeBound (ctxSize x w env)
    have h4 := PolyBound.le_add_eval (PolyBound.const 1) (p.timeBound.add q.timeBound) (ctxSize x w env)
    simp only [PolyBound.eval_const] at h4
    omega
  | ite c t e ihc iht ihe =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hc := ihc x w env
    have ht := iht x w env
    have he := ihe x w env
    have hte := PolyBound.le_add_eval t.timeBound e.timeBound (ctxSize x w env)
    have hcte := PolyBound.le_add_eval c.timeBound (t.timeBound.add e.timeBound) (ctxSize x w env)
    have hall := PolyBound.le_add_eval (PolyBound.const 1)
      (c.timeBound.add (t.timeBound.add e.timeBound)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at hall
    split_ifs <;> omega
  | letNat v body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hv := v.eval_le_valBound x w env
    have hsz : ctxSize x w (v.eval x w env :: env) ≤
        (PolyBound.idPlusOne.add v.valBound).eval (ctxSize x w env) := by
      have ha := PolyBound.le_add_eval PolyBound.idPlusOne v.valBound (ctxSize x w env)
      simp only [PolyBound.eval_idPlusOne] at ha
      have hf := foldl_max_cons_le (v.eval x w env) env
      unfold ctxSize at *
      omega
    have h1 := le_trans (ih x w (v.eval x w env :: env))
      (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have h2 := PolyBound.le_add_eval (PolyBound.const 1)
      (body.timeBound.comp (PolyBound.idPlusOne.add v.valBound)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | withEnv0 body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hsz : ctxSize x w [] ≤ ctxSize x w env := by
      unfold ctxSize; simp only [List.foldl_nil]; omega
    have h1 := le_trans (ih x w []) (body.timeBound.eval_mono hsz)
    have h2 := PolyBound.le_add_eval (PolyBound.const 1) body.timeBound (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | withEnv1 v body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hv := v.eval_le_valBound x w env
    have hsz : ctxSize x w [v.eval x w env] ≤
        (PolyBound.idPlusOne.add v.valBound).eval (ctxSize x w env) := by
      have ha := PolyBound.le_add_eval PolyBound.idPlusOne v.valBound (ctxSize x w env)
      simp only [PolyBound.eval_idPlusOne] at ha
      unfold ctxSize at *
      simp only [List.foldl_cons, List.foldl_nil, Nat.zero_max]
      omega
    have h1 := le_trans (ih x w [v.eval x w env])
      (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have h2 := PolyBound.le_add_eval (PolyBound.const 1)
      (body.timeBound.comp (PolyBound.idPlusOne.add v.valBound)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | subSlice xOff xLen wOff wLen body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hsz : ctxSize ((x.drop (xOff.eval x w env)).take (xLen.eval x w env))
        ((w.drop (wOff.eval x w env)).take (wLen.eval x w env)) env ≤ ctxSize x w env := by
      unfold ctxSize
      have h1 : ((x.drop (xOff.eval x w env)).take (xLen.eval x w env)).length ≤ x.length := by
        simp only [List.length_take, List.length_drop]; omega
      have h2 : ((w.drop (wOff.eval x w env)).take (wLen.eval x w env)).length ≤ w.length := by
        simp only [List.length_take, List.length_drop]; omega
      omega
    have h1 := le_trans (ih _ _ env) (body.timeBound.eval_mono hsz)
    have h2 := PolyBound.le_add_eval (PolyBound.const 1) body.timeBound (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | swapWords body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    have hsz : ctxSize w x env = ctxSize x w env := by
      unfold ctxSize; rw [Nat.max_comm w.length x.length]
    have h1 := ih w x env
    rw [hsz] at h1
    have h2 := PolyBound.le_add_eval (PolyBound.const 1) body.timeBound (ctxSize x w env)
    simp only [PolyBound.eval_const] at h2
    omega
  | buildWit len bitProg body ihbit ihbody =>
    simp only [WordProg.steps, WordProg.timeBound]
    set m := len.eval x w env
    set grow := PolyBound.idPlusOne.add len.valBound
    have hm : m ≤ len.valBound.eval (ctxSize x w env) := len.eval_le_valBound x w env
    have hha : ctxSize x w env + 1 + len.valBound.eval (ctxSize x w env) ≤
        grow.eval (ctxSize x w env) := by
      simpa [grow] using PolyBound.le_add_eval PolyBound.idPlusOne len.valBound (ctxSize x w env)
    have hloop : ((List.range m).map (fun i => bitProg.steps x w (i :: env))).sum ≤
        (len.valBound.mul (bitProg.timeBound.comp grow)).eval (ctxSize x w env) := by
      rw [PolyBound.eval_mul]
      refine le_trans (sum_map_range_le fun i hi => ?_) (Nat.mul_le_mul_right _ hm)
      have hsz : ctxSize x w (i :: env) ≤ grow.eval (ctxSize x w env) := by
        have hf := foldl_max_cons_le i env
        unfold ctxSize at *
        omega
      exact le_trans (ihbit x w (i :: env))
        (le_trans (bitProg.timeBound.eval_mono hsz) (bitProg.timeBound.eval_comp_le _ _))
    have hbody : body.steps x (List.ofFn (fun i : Fin m => bitProg.eval x w (i.val :: env))) env ≤
        (body.timeBound.comp grow).eval (ctxSize x w env) := by
      have hsz : ctxSize x (List.ofFn (fun i : Fin m => bitProg.eval x w (i.val :: env))) env ≤
          grow.eval (ctxSize x w env) := by
        unfold ctxSize at *
        simp only [List.length_ofFn]
        omega
      exact le_trans (ihbody _ _ env)
        (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have hsum1 := PolyBound.le_add_eval (len.valBound.mul (bitProg.timeBound.comp grow))
      (body.timeBound.comp grow) (ctxSize x w env)
    have hsum2 := PolyBound.le_add_eval (PolyBound.const 1)
      ((len.valBound.mul (bitProg.timeBound.comp grow)).add (body.timeBound.comp grow))
      (ctxSize x w env)
    simp only [PolyBound.eval_const] at hsum2
    omega
  | allRange bound body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    set m := bound.eval x w env
    set grow := PolyBound.idPlusOne.add bound.valBound
    have hm : m ≤ bound.valBound.eval (ctxSize x w env) := bound.eval_le_valBound x w env
    have hha : ctxSize x w env + 1 + bound.valBound.eval (ctxSize x w env) ≤
        grow.eval (ctxSize x w env) := by
      simpa [grow] using PolyBound.le_add_eval PolyBound.idPlusOne bound.valBound (ctxSize x w env)
    have hloop : ((List.range m).map (fun i => body.steps x w (i :: env))).sum ≤
        (bound.valBound.mul (body.timeBound.comp grow)).eval (ctxSize x w env) := by
      rw [PolyBound.eval_mul]
      refine le_trans (sum_map_range_le fun i hi => ?_) (Nat.mul_le_mul_right _ hm)
      have hsz : ctxSize x w (i :: env) ≤ grow.eval (ctxSize x w env) := by
        have hf := foldl_max_cons_le i env
        unfold ctxSize at *
        omega
      exact le_trans (ih x w (i :: env))
        (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have hsum := PolyBound.le_add_eval (PolyBound.const 1)
      (bound.valBound.mul (body.timeBound.comp grow)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at hsum
    omega
  | anyRange bound body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    set m := bound.eval x w env
    set grow := PolyBound.idPlusOne.add bound.valBound
    have hm : m ≤ bound.valBound.eval (ctxSize x w env) := bound.eval_le_valBound x w env
    have hha : ctxSize x w env + 1 + bound.valBound.eval (ctxSize x w env) ≤
        grow.eval (ctxSize x w env) := by
      simpa [grow] using PolyBound.le_add_eval PolyBound.idPlusOne bound.valBound (ctxSize x w env)
    have hloop : ((List.range m).map (fun i => body.steps x w (i :: env))).sum ≤
        (bound.valBound.mul (body.timeBound.comp grow)).eval (ctxSize x w env) := by
      rw [PolyBound.eval_mul]
      refine le_trans (sum_map_range_le fun i hi => ?_) (Nat.mul_le_mul_right _ hm)
      have hsz : ctxSize x w (i :: env) ≤ grow.eval (ctxSize x w env) := by
        have hf := foldl_max_cons_le i env
        unfold ctxSize at *
        omega
      exact le_trans (ih x w (i :: env))
        (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have hsum := PolyBound.le_add_eval (PolyBound.const 1)
      (bound.valBound.mul (body.timeBound.comp grow)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at hsum
    omega
  | countGe bound _ body ih =>
    simp only [WordProg.steps, WordProg.timeBound]
    set m := bound.eval x w env
    set grow := PolyBound.idPlusOne.add bound.valBound
    have hm : m ≤ bound.valBound.eval (ctxSize x w env) := bound.eval_le_valBound x w env
    have hha : ctxSize x w env + 1 + bound.valBound.eval (ctxSize x w env) ≤
        grow.eval (ctxSize x w env) := by
      simpa [grow] using PolyBound.le_add_eval PolyBound.idPlusOne bound.valBound (ctxSize x w env)
    have hloop : ((List.range m).map (fun i => body.steps x w (i :: env))).sum ≤
        (bound.valBound.mul (body.timeBound.comp grow)).eval (ctxSize x w env) := by
      rw [PolyBound.eval_mul]
      refine le_trans (sum_map_range_le fun i hi => ?_) (Nat.mul_le_mul_right _ hm)
      have hsz : ctxSize x w (i :: env) ≤ grow.eval (ctxSize x w env) := by
        have hf := foldl_max_cons_le i env
        unfold ctxSize at *
        omega
      exact le_trans (ih x w (i :: env))
        (le_trans (body.timeBound.eval_mono hsz) (body.timeBound.eval_comp_le _ _))
    have hsum := PolyBound.le_add_eval (PolyBound.const 1)
      (bound.valBound.mul (body.timeBound.comp grow)) (ctxSize x w env)
    simp only [PolyBound.eval_const] at hsum
    omega

/-- Concrete deterministic polynomial-time class `P`. -/
def InP (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.eval x [] [] = L x

/-- Concrete nondeterministic polynomial-time class `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (v : WordProg) (wb : PolyBound),
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length = wb.eval x.length ∧ v.eval x w [] = true

/-- Every language in `P` belongs to `NP` (with witness length `0`). -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨p, hp⟩
  refine ⟨.subSlice (.const 0) .inLen (.const 0) (.const 0) p, PolyBound.const 0, fun x => ?_⟩
  simp only [WordProg.eval, NatExpr.eval, List.drop_zero, List.take_length, List.take_zero,
    PolyBound.eval_const, hp]
  exact ⟨fun h => ⟨[], rfl, h⟩, fun ⟨_, _, h⟩ => h⟩

/-- Concrete adaptive polynomial-time oracle program making `k` adaptive queries to `A`.
At round `t < k`, `queryLen` gives the query length, `queryBit` computes bit `j` of the `t`-th
query from `(x, hist, [t, j])` (where `hist` is the chronological list of prior oracle answers),
and `finalize` computes the output bit from `(x, hist, [])`. -/
structure OracleWordProg where
  -- Length of each oracle query given `(x, hist, [t])`.
  queryLen : NatExpr
  -- Bit `j` of the `t`-th oracle query given `(x, hist, [j, t])`.
  queryBit : WordProg
  -- Final decision bit given `(x, hist, [])`.
  finalize : WordProg
  deriving DecidableEq, Repr

/-- Compute the `t`-th oracle query word given input `x` and prior answer history `hist`. -/
def OracleWordProg.makeQuery (P : OracleWordProg) (x hist : Word) (t : Nat) : Word :=
  let len := P.queryLen.eval x hist [t]
  List.ofFn (fun j : Fin len => P.queryBit.eval x hist [j.val, t])

/-- Chronological list of the first `k` oracle answers produced by `P` on `(A, x)`. -/
def OracleWordProg.evalAnswers (P : OracleWordProg) (A : Lang) (x : Word) : Nat → Word
  | 0 => []
  | k + 1 =>
      let hist := P.evalAnswers A x k
      let q := P.makeQuery x hist k
      hist ++ [A q]

/-- Length of `evalAnswers P A x k` is `k`. -/
@[simp] theorem OracleWordProg.evalAnswers_length (P : OracleWordProg) (A : Lang) (x : Word)
    (k : Nat) : (P.evalAnswers A x k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [OracleWordProg.evalAnswers, ih]

/-- Evaluate adaptive oracle program `P` with budget `k` queries on `(A, x)`. -/
def OracleWordProg.eval (P : OracleWordProg) (A : Lang) (x : Word) (k : Nat) : Bool :=
  P.finalize.eval x (P.evalAnswers A x k) []

/-- All prefixes of length `d` in `{false, true}^d`. -/
def allWordsOfLen : Nat → List Word
  | 0 => [[]]
  | d + 1 => (allWordsOfLen d).map (false :: ·) ++ (allWordsOfLen d).map (true :: ·)

/-- Cardinality of `allWordsOfLen d` is `2 ^ d`. -/
@[simp] theorem allWordsOfLen_length (d : Nat) : (allWordsOfLen d).length = 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp [allWordsOfLen, ih, pow_succ]
    omega

/-- Every word of length `d` belongs to `allWordsOfLen d`. -/
theorem mem_allWordsOfLen {w : Word} : w ∈ allWordsOfLen w.length := by
  induction w with
  | nil => simp [allWordsOfLen]
  | cons b bs ih =>
    cases b <;> simp [allWordsOfLen, ih]

/-- Complete oracle-independent query tree of `P` on `x` up to `k` adaptive queries:
lists every query `P.makeQuery x hist t` across all `t < k` and all `hist ∈ {false, true}^t`. -/
def OracleWordProg.queryTree (P : OracleWordProg) (x : Word) : Nat → List Word
  | 0 => []
  | k + 1 => P.queryTree x k ++ (allWordsOfLen k).map (fun hist => P.makeQuery x hist k)

/-- Exact size of the `k`-query adaptive tree: `(P.queryTree x k).length = 2 ^ k - 1`. -/
theorem OracleWordProg.queryTree_length (P : OracleWordProg) (x : Word) (k : Nat) :
    (P.queryTree x k).length = 2 ^ k - 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [OracleWordProg.queryTree, List.length_append, List.length_map,
      allWordsOfLen_length, ih, pow_succ]
    have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

/-- Oracle congruence on `queryTree`: if `A` and `B` agree on every word in `P.queryTree x k`,
then `P` receives identical answers and outputs identically on `(A, x)` and `(B, x)`. -/
theorem OracleWordProg.evalAnswers_congr (P : OracleWordProg) (A B : Lang) (x : Word) (k : Nat)
    (h : ∀ q ∈ P.queryTree x k, A q = B q) :
    P.evalAnswers A x k = P.evalAnswers B x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [OracleWordProg.queryTree, List.mem_append, List.mem_map] at h
    have hprev := ih (fun q hq => h q (Or.inl hq))
    simp only [OracleWordProg.evalAnswers, hprev]
    have hmem : P.evalAnswers B x k ∈ allWordsOfLen k := by
      have h1 : P.evalAnswers B x k ∈ allWordsOfLen (P.evalAnswers B x k).length :=
        mem_allWordsOfLen
      simpa [P.evalAnswers_length] using h1
    have hq : A (P.makeQuery x (P.evalAnswers B x k) k) =
        B (P.makeQuery x (P.evalAnswers B x k) k) :=
      h _ (Or.inr ⟨P.evalAnswers B x k, hmem, rfl⟩)
    rw [hq]

/-- Adaptive oracle program evaluation congruence on `queryTree`. -/
theorem OracleWordProg.eval_congr (P : OracleWordProg) (A B : Lang) (x : Word) (k : Nat)
    (h : ∀ q ∈ P.queryTree x k, A q = B q) :
    P.eval A x k = P.eval B x k := by
  unfold OracleWordProg.eval
  rw [P.evalAnswers_congr A B x k h]

/-- Relativized polynomial-time class `P^A` (polynomially many adaptive queries). -/
def InPWith (A : Lang) (L : Lang) : Prop :=
  ∃ (P : OracleWordProg) (qb : PolyBound), ∀ x : Word, P.eval A x (qb.eval x.length) = L x

/-- Relativized `P^{A[O(log n)]}` (logarithmically many adaptive queries). -/
def InPWithLog (A : Lang) (L : Lang) : Prop :=
  ∃ (P : OracleWordProg) (lb : LogBound), ∀ x : Word, P.eval A x (lb.eval x.length) = L x

/-- Relativized `P^{A[O(1)]}` (constantly many adaptive queries). -/
def InPWithConst (A : Lang) (L : Lang) : Prop :=
  ∃ (P : OracleWordProg) (k : Nat), ∀ x : Word, P.eval A x k = L x

/-- Binary-search complexity class `P^{NP[O(log n)]}` (`Θ_2^P`). -/
def InPNPLog (L : Lang) : Prop :=
  ∃ A : Lang, InNP A ∧ InPWithLog A L

/-- Unrestricted adaptive `P^{NP}` (`Δ_2^P`). -/
def InPNP (L : Lang) : Prop :=
  ∃ A : Lang, InNP A ∧ InPWith A L

/-- Concrete parallel (non-adaptive) polynomial-time oracle program `P_{||}^A`. -/
structure ParOracleWordProg where
  -- Number of parallel queries `m(n) = numQueries.eval n`.
  numQueries : PolyBound
  -- Length of the `i`-th parallel query given `(x, [], [i])`.
  queryLen : NatExpr
  -- Bit `j` of the `i`-th parallel query given `(x, [], [j, i])`.
  queryBit : WordProg
  -- Post-processing Boolean output given `(x, ansVec, [])`.
  combine : WordProg
  deriving DecidableEq, Repr

/-- Compute the `i`-th parallel query word on input `x`. -/
def ParOracleWordProg.makeQuery (P : ParOracleWordProg) (x : Word) (i : Nat) : Word :=
  let len := P.queryLen.eval x [] [i]
  List.ofFn (fun j : Fin len => P.queryBit.eval x [] [j.val, i])

/-- Full oracle-independent list of parallel queries on input `x`. -/
def ParOracleWordProg.queryList (P : ParOracleWordProg) (x : Word) : List Word :=
  List.ofFn (fun i : Fin (P.numQueries.eval x.length) => P.makeQuery x i.val)

/-- Length of `P.queryList x` is `P.numQueries.eval x.length`. -/
@[simp] theorem ParOracleWordProg.queryList_length (P : ParOracleWordProg) (x : Word) :
    (P.queryList x).length = P.numQueries.eval x.length := by
  simp [ParOracleWordProg.queryList]

/-- Evaluate parallel oracle program `P` on `(A, x)`. -/
def ParOracleWordProg.eval (P : ParOracleWordProg) (A : Lang) (x : Word) : Bool :=
  let ans := (P.queryList x).map A
  P.combine.eval x ans []

/-- Oracle congruence for `ParOracleWordProg`. -/
theorem ParOracleWordProg.eval_congr (P : ParOracleWordProg) (A B : Lang) (x : Word)
    (h : ∀ q ∈ P.queryList x, A q = B q) :
    P.eval A x = P.eval B x := by
  unfold ParOracleWordProg.eval
  have hmap : (P.queryList x).map A = (P.queryList x).map B :=
    List.map_congr_left h
  rw [hmap]

/-- Relativized parallel-query class `P_{||}^A`. -/
def InPParWith (A : Lang) (L : Lang) : Prop :=
  ∃ P : ParOracleWordProg, ∀ x : Word, P.eval A x = L x

/-- Parallel-query class `P_{||}^{NP}`. -/
def InPParNP (L : Lang) : Prop :=
  ∃ A : Lang, InNP A ∧ InPParWith A L

/-! ### Concrete Logspace Oracle Machines (`LogSpaceOracleProg`, Ruzzo–Simon–Tompa `L_{RST}^A`) -/

/-- Concrete syntactic logspace local expression AST.
Evaluates deterministically on `(x : Word, state : Nat, ansBit : Bool, param : Nat) → Bool`
without any oracle access or nondeterminism, capturing `DLOGTIME`/logspace local transitions
and deterministic RST query-bit generation. -/
inductive LocalExpr where
  -- Constant Boolean.
  | const (b : Bool)
  -- Read input bit `x.getD idx false`.
  | inBit (idx : NatExpr)
  -- Read bit `b` of the `w`-bit work-tape state `state.testBit b`.
  | stateBit (b : NatExpr)
  -- Read the oracle answer bit from the just-completed query.
  | ansBit
  -- Numeric comparison `a ≤ b` over `(x, [], [param, state])`.
  | le (a b : NatExpr)
  -- Numeric equality `a = b` over `(x, [], [param, state])`.
  | eq (a b : NatExpr)
  -- Bit test `(a.testBit b)`.
  | testBit (a b : NatExpr)
  -- Negation.
  | not (e : LocalExpr)
  -- Conjunction.
  | and (a b : LocalExpr)
  -- Disjunction.
  | or (a b : LocalExpr)
  -- Conditional branch.
  | ite (c t f : LocalExpr)
  deriving DecidableEq, Repr

/-- Executable evaluation of a `LocalExpr` on `(x, state, ans, param)`. -/
def LocalExpr.eval (x : Word) (state : Nat) (ans : Bool) (param : Nat) : LocalExpr → Bool
  | .const b => b
  | .inBit idx => x.getD (idx.eval x [] [param, state]) false
  | .stateBit b => state.testBit (b.eval x [] [param, state])
  | .ansBit => ans
  | .le a b => decide (a.eval x [] [param, state] ≤ b.eval x [] [param, state])
  | .eq a b => decide (a.eval x [] [param, state] = b.eval x [] [param, state])
  | .testBit a b => (a.eval x [] [param, state]).testBit (b.eval x [] [param, state])
  | .not e => !(LocalExpr.eval x state ans param e)
  | .and a b => LocalExpr.eval x state ans param a && LocalExpr.eval x state ans param b
  | .or a b => LocalExpr.eval x state ans param a || LocalExpr.eval x state ans param b
  | .ite c t f =>
      if LocalExpr.eval x state ans param c then LocalExpr.eval x state ans param t
      else LocalExpr.eval x state ans param f

/-- Syntactic predicate ensuring a `LocalExpr` does not depend on `ansBit` (used to enforce
deterministic RST query construction prior to oracle invocation). -/
def LocalExpr.isQueryIndependent : LocalExpr → Bool
  | .const _ => true
  | .inBit _ => true
  | .stateBit _ => true
  | .ansBit => false
  | .le _ _ => true
  | .eq _ _ => true
  | .testBit _ _ => true
  | .not e => e.isQueryIndependent
  | .and a b => a.isQueryIndependent && b.isQueryIndependent
  | .or a b => a.isQueryIndependent && b.isQueryIndependent
  | .ite c t f => c.isQueryIndependent && t.isQueryIndependent && f.isQueryIndependent

/-- Query-independent `LocalExpr`s evaluate identically regardless of `ans`. -/
theorem LocalExpr.eval_congr_ans (e : LocalExpr) (h : e.isQueryIndependent = true)
    (x : Word) (state param : Nat) (a₁ a₂ : Bool) :
    e.eval x state a₁ param = e.eval x state a₂ param := by
  induction e with
  | const _ => rfl
  | inBit _ => rfl
  | stateBit _ => rfl
  | ansBit => simp [LocalExpr.isQueryIndependent] at h
  | le _ _ => rfl
  | eq _ _ => rfl
  | testBit _ _ => rfl
  | not e ih =>
    simp only [LocalExpr.eval]
    rw [ih h]
  | and a b iha ihb =>
    simp only [LocalExpr.isQueryIndependent, Bool.and_eq_true] at h
    simp only [LocalExpr.eval, iha h.1, ihb h.2]
  | or a b iha ihb =>
    simp only [LocalExpr.isQueryIndependent, Bool.and_eq_true] at h
    simp only [LocalExpr.eval, iha h.1, ihb h.2]
  | ite c t f ihc iht ihf =>
    simp only [LocalExpr.isQueryIndependent, Bool.and_eq_true] at h
    simp only [LocalExpr.eval, ihc h.1.1, iht h.1.2, ihf h.2]

/-- Concrete clocked deterministic logspace oracle machine obeying the Ruzzo–Simon–Tompa (1984)
resettable deterministic query-tape discipline.
The machine maintains a `w(n) = widthBound.eval n`-bit work-tape state `state < 2 ^ w(n)` across
`stepBound.eval n` steps. At each step:
1. `askQuery` determines (from `x, state` only) whether a query is issued;
2. `queryLen` and `queryBit` deterministically write a query `q` onto the write-only oracle tape
   (strictly independent of any oracle answer or nondeterminism), query `A q`, and immediately
   reset the oracle tape;
3. `nextStateBit` computes each bit `i < w(n)` of the next work-tape state from `(x, state, ans)`. -/
structure LogSpaceOracleProg where
  -- Logarithmic work-tape bit-width bound `w(n) = O(log n)`.
  widthBound : LogBound
  -- Polynomial step count `T(n)`.
  stepBound : PolyBound
  -- Initial work-tape state (taken modulo `2 ^ w(n)`).
  initState : Nat
  -- Query-length expression evaluated on `(x, [], [0, state])`.
  queryLen : NatExpr
  -- Predicate deciding whether state `state` issues an oracle query.
  askQuery : LocalExpr
  -- Deterministic RST query-bit generator (bit `j` at `param = j`).
  queryBit : LocalExpr
  -- Next work-tape state bit `i < w(n)` given `(x, state, ans, i)`.
  nextStateBit : LocalExpr
  -- Acceptance predicate on final work-tape state.
  acceptProg : LocalExpr
  deriving DecidableEq, Repr

/-- Deterministic RST query word constructed by `M` from `(x, state)` on its resettable
write-only oracle tape (strictly independent of the oracle `A`). -/
def LogSpaceOracleProg.buildQuery (M : LogSpaceOracleProg) (x : Word) (state : Nat) : Word :=
  let len := M.queryLen.eval x [] [0, state]
  List.ofFn (fun j : Fin len => M.queryBit.eval x state false j.val)

/-- Single clocked step of `M` on `(A, x)` from `w`-bit work state `state`, with mandatory
RST oracle-tape reset after the query. -/
def LogSpaceOracleProg.step (M : LogSpaceOracleProg) (A : Lang) (x : Word) (state : Nat) : Nat :=
  let w := M.widthBound.eval x.length
  let ans := if M.askQuery.eval x state false 0 then A (M.buildQuery x state) else false
  natOfBits (List.ofFn (fun i : Fin w => M.nextStateBit.eval x state ans i.val))

/-- Every step preserves the `w(n)`-bit space bound `state < 2 ^ w(n)`. -/
theorem LogSpaceOracleProg.step_lt (M : LogSpaceOracleProg) (A : Lang) (x : Word) (state : Nat) :
    M.step A x state < 2 ^ (M.widthBound.eval x.length) := by
  unfold LogSpaceOracleProg.step
  have h := natOfBits_lt (List.ofFn (fun i : Fin (M.widthBound.eval x.length) =>
    M.nextStateBit.eval x state
      (if M.askQuery.eval x state false 0 then A (M.buildQuery x state) else false) i.val))
  simpa using h

/-- Execute `t` clocked steps of `M` on `(A, x)`. -/
def LogSpaceOracleProg.runSteps (M : LogSpaceOracleProg) (A : Lang) (x : Word) : Nat → Nat
  | 0 => M.initState % 2 ^ (M.widthBound.eval x.length)
  | t + 1 => M.step A x (M.runSteps A x t)

/-- Space invariant: after any number of steps `t`, `M.runSteps A x t < 2 ^ w(n)`. -/
theorem LogSpaceOracleProg.runSteps_lt (M : LogSpaceOracleProg) (A : Lang) (x : Word) (t : Nat) :
    M.runSteps A x t < 2 ^ (M.widthBound.eval x.length) := by
  cases t with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos _)
  | succ t => exact M.step_lt A x _

/-- Final Boolean output of `M` on `(A, x)`. -/
def LogSpaceOracleProg.eval (M : LogSpaceOracleProg) (A : Lang) (x : Word) : Bool :=
  M.acceptProg.eval x (M.runSteps A x (M.stepBound.eval x.length)) false 0

/-- Complete oracle-independent RST query pool of `M` on `x`: every query that `M` can
construct from any of the `2 ^ w(n)` work-tape states. -/
def LogSpaceOracleProg.rstQueryPool (M : LogSpaceOracleProg) (x : Word) : List Word :=
  List.ofFn (fun s : Fin (2 ^ (M.widthBound.eval x.length)) => M.buildQuery x s.val)

/-- Cardinality of `M.rstQueryPool x` is `2 ^ w(n) ≤ M.widthBound.powPoly.eval n`. -/
theorem LogSpaceOracleProg.rstQueryPool_length (M : LogSpaceOracleProg) (x : Word) :
    (M.rstQueryPool x).length = 2 ^ (M.widthBound.eval x.length) ∧
    (M.rstQueryPool x).length ≤ M.widthBound.powPoly.eval x.length := by
  refine ⟨by simp [LogSpaceOracleProg.rstQueryPool], ?_⟩
  simpa [LogSpaceOracleProg.rstQueryPool] using M.widthBound.pow2_le_poly x.length

/-- Oracle congruence for `LogSpaceOracleProg`: if `A` and `B` agree on every word in
`M.rstQueryPool x`, then `M` follows the exact same trajectory and outputs identically. -/
theorem LogSpaceOracleProg.runSteps_congr (M : LogSpaceOracleProg) (A B : Lang) (x : Word)
    (h : ∀ q ∈ M.rstQueryPool x, A q = B q) (t : Nat) :
    M.runSteps A x t = M.runSteps B x t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    simp only [LogSpaceOracleProg.runSteps, ih]
    unfold LogSpaceOracleProg.step
    have hlt : M.runSteps B x t < 2 ^ (M.widthBound.eval x.length) := M.runSteps_lt B x t
    have hmem : M.buildQuery x (M.runSteps B x t) ∈ M.rstQueryPool x := by
      unfold LogSpaceOracleProg.rstQueryPool
      rw [List.mem_ofFn]
      exact ⟨⟨M.runSteps B x t, hlt⟩, rfl⟩
    rw [h _ hmem]

/-- Evaluation congruence of `LogSpaceOracleProg` on its oracle-independent `rstQueryPool`. -/
theorem LogSpaceOracleProg.eval_congr (M : LogSpaceOracleProg) (A B : Lang) (x : Word)
    (h : ∀ q ∈ M.rstQueryPool x, A q = B q) :
    M.eval A x = M.eval B x := by
  unfold LogSpaceOracleProg.eval
  rw [M.runSteps_congr A B x h]

/-- Ruzzo–Simon–Tompa deterministic logspace oracle class `L_{RST}^A`. -/
def InLRST (A : Lang) (L : Lang) : Prop :=
  ∃ M : LogSpaceOracleProg, ∀ x : Word, M.eval A x = L x

/-- Unrelativized deterministic logspace `L` (a `LogSpaceOracleProg` making no oracle queries). -/
def InL (L : Lang) : Prop :=
  ∃ M : LogSpaceOracleProg, M.askQuery = .const false ∧ ∀ x : Word, M.eval (fun _ => false) x = L x

/-- `L ⊆ L_{RST}^A` for every oracle `A`. -/
theorem inL_subset_inLRST {L : Lang} (hL : InL L) (A : Lang) : InLRST A L := by
  rcases hL with ⟨M, hask, hM⟩
  refine ⟨M, fun x => ?_⟩
  have hrun : ∀ t, M.runSteps A x t = M.runSteps (fun _ => false) x t := by
    intro t
    induction t with
    | zero => rfl
    | succ t ih =>
      simp only [LogSpaceOracleProg.runSteps, ih, LogSpaceOracleProg.step, hask, LocalExpr.eval]
      rfl
  unfold LogSpaceOracleProg.eval at hM ⊢
  rw [hrun, hM]

/-! ### Layered Width-Bounded Oracle Circuits (`LayeredWidthCircuit`, `AC0Width`, `NC1Width`, `PWidthRed`) -/

/-- One stage of a width-`w` layered oracle circuit: reads the input `x` and the `w`-bit state
bus `bus : Fin w → Bool`, optionally forms a deterministic oracle query from `(x, bus)` using
oracle-free subcircuits, queries `A`, and updates all `w` bus wires using bounded-depth
subcircuits over `(x, bus, oracleAns)`.
In each `OracleCircuitW` inside a stage, input wire indices are laid out as:
- wire `0..w-1`: the `w` incoming bus bits,
- wire `w`: the oracle answer bit (only used in `nextBusBits`; `false` in `askGate`/`queryBits`),
- wire `w + 1 + j`: input word bit `x.getD j false`. -/
structure WidthLayer (w : Nat) where
  -- Oracle-free circuit deciding whether this layer activates its oracle gate.
  askGate : OracleCircuitW
  -- Oracle-free circuits computing each bit of the layer's oracle query.
  queryBits : List OracleCircuitW
  -- `w` oracle-free circuits computing the outgoing `w`-bit bus from `(bus, ans, x)`.
  nextBusBits : Fin w → OracleCircuitW
  -- Certification that `askGate` uses no nested oracle gates.
  ask_oracleFree : askGate.maxOracleWidth = 0
  -- Certification that every query-bit circuit uses no nested oracle gates.
  query_oracleFree : ∀ c ∈ queryBits, c.maxOracleWidth = 0
  -- Certification that every bus-update circuit uses no nested oracle gates.
  next_oracleFree : ∀ i : Fin w, (nextBusBits i).maxOracleWidth = 0

/-- Pack `(bus, ans, x)` into the wire vector consumed by a `WidthLayer w`. -/
def layerWireWord (w : Nat) (bus : Nat) (ans : Bool) (x : Word) : Word :=
  bitsOfNat w bus ++ ans :: x

/-- Evaluate a single `WidthLayer w` on `(A, x, bus)`, returning the updated `w`-bit bus. -/
def WidthLayer.eval (w : Nat) (L : WidthLayer w) (A : Lang) (x : Word) (bus : Nat) : Nat :=
  let preWire := layerWireWord w bus false x
  let doAsk := L.askGate.eval (fun _ => false) preWire
  let q := L.queryBits.map (fun c => c.eval (fun _ => false) preWire)
  let ans := if doAsk then A q else false
  let postWire := layerWireWord w bus ans x
  natOfBits (List.ofFn (fun i : Fin w => (L.nextBusBits i).eval (fun _ => false) postWire))

/-- Maximum circuit depth inside a single `WidthLayer w`. -/
def WidthLayer.layerDepth (w : Nat) (L : WidthLayer w) : Nat :=
  max L.askGate.circuitDepth
    (max (OracleCircuitW.circuitDepthList L.queryBits)
      (OracleCircuitW.circuitDepthList (List.ofFn L.nextBusBits)))

/-- Concrete layered width-bounded oracle circuit of bus width `w` and `depth` stages. -/
structure LayeredWidthCircuit (w depth : Nat) where
  -- Initial `w`-bit bus value (modulo `2 ^ w`).
  initBus : Nat
  -- Sequence of `depth` layers.
  layers : Fin depth → WidthLayer w
  -- Oracle-free output circuit reading `(finalBus, false, x)`.
  outputGate : OracleCircuitW
  -- Certification that `outputGate` is oracle-free.
  output_oracleFree : outputGate.maxOracleWidth = 0

/-- Execute `t ≤ depth` layers of a `LayeredWidthCircuit`. -/
def LayeredWidthCircuit.runBus {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (A : Lang) (x : Word) : (t : Nat) → t ≤ depth → Nat
  | 0, _ => C.initBus % 2 ^ w
  | t + 1, ht =>
      let prev := C.runBus A x t (Nat.le_of_succ_le ht)
      (C.layers ⟨t, ht⟩).eval w A x prev

/-- Every intermediate bus value is strictly below `2 ^ w`. -/
theorem LayeredWidthCircuit.runBus_lt {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (A : Lang) (x : Word) (t : Nat) (ht : t ≤ depth) :
    C.runBus A x t ht < 2 ^ w := by
  cases t with
  | zero => exact Nat.mod_lt _ (Nat.two_pow_pos w)
  | succ t =>
    unfold LayeredWidthCircuit.runBus WidthLayer.eval
    have h := natOfBits_lt (List.ofFn (fun i : Fin w =>
      ((C.layers ⟨t, ht⟩).nextBusBits i).eval (fun _ => false)
        (layerWireWord w (C.runBus A x t (Nat.le_of_succ_le ht))
          (if (C.layers ⟨t, ht⟩).askGate.eval (fun _ => false)
                (layerWireWord w (C.runBus A x t (Nat.le_of_succ_le ht)) false x) then
            A ((C.layers ⟨t, ht⟩).queryBits.map
              (fun c => c.eval (fun _ => false)
                (layerWireWord w (C.runBus A x t (Nat.le_of_succ_le ht)) false x)))
          else false) x)))
    simpa using h

/-- Evaluate a `LayeredWidthCircuit` on `(A, x)`. -/
def LayeredWidthCircuit.eval {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (A : Lang) (x : Word) : Bool :=
  let finalBus := C.runBus A x depth le_rfl
  C.outputGate.eval (fun _ => false) (layerWireWord w finalBus false x)

/-- Complete oracle-independent query pool of a `LayeredWidthCircuit w depth` on input `x`:
all queries constructible across all `depth` layers and all `2 ^ w` bus values. -/
def LayeredWidthCircuit.queryPool {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (x : Word) : List Word :=
  (List.ofFn fun ℓ : Fin depth =>
    List.ofFn fun s : Fin (2 ^ w) =>
      let preWire := layerWireWord w s.val false x
      (C.layers ℓ).queryBits.map (fun c => c.eval (fun _ => false) preWire)).flatten

/-- Exact size of `C.queryPool x` is `depth * 2 ^ w`. -/
theorem LayeredWidthCircuit.queryPool_length {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (x : Word) : (C.queryPool x).length = depth * 2 ^ w := by
  unfold LayeredWidthCircuit.queryPool
  rw [List.length_flatten]
  have hmap : (List.ofFn fun ℓ : Fin depth =>
      List.ofFn fun s : Fin (2 ^ w) =>
        let preWire := layerWireWord w s.val false x
        (C.layers ℓ).queryBits.map (fun c => c.eval (fun _ => false) preWire)).map List.length =
      List.replicate depth (2 ^ w) := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp
  rw [hmap]
  clear hmap C
  induction depth with
  | zero => simp
  | succ d ih =>
    simp [List.replicate_succ, ih, Nat.succ_mul]
    omega

/-- Oracle congruence for `LayeredWidthCircuit` on its `queryPool`. -/
theorem LayeredWidthCircuit.eval_congr {w depth : Nat} (C : LayeredWidthCircuit w depth)
    (A B : Lang) (x : Word) (h : ∀ q ∈ C.queryPool x, A q = B q) :
    C.eval A x = C.eval B x := by
  have hrun : ∀ (t : Nat) (ht : t ≤ depth), C.runBus A x t ht = C.runBus B x t ht := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      simp only [LayeredWidthCircuit.runBus, ih (Nat.le_of_succ_le ht)]
      unfold WidthLayer.eval
      dsimp only
      set s := C.runBus B x t (Nat.le_of_succ_le ht)
      have hs : s < 2 ^ w := C.runBus_lt B x t (Nat.le_of_succ_le ht)
      have hmem : (C.layers ⟨t, ht⟩).queryBits.map
          (fun c => c.eval (fun _ => false) (layerWireWord w s false x)) ∈ C.queryPool x := by
        unfold LayeredWidthCircuit.queryPool
        rw [List.mem_flatten]
        refine ⟨List.ofFn fun u : Fin (2 ^ w) =>
            (C.layers ⟨t, ht⟩).queryBits.map
              (fun c => c.eval (fun _ => false) (layerWireWord w u.val false x)), ?_, ?_⟩
        · rw [List.mem_ofFn]
          exact ⟨⟨t, ht⟩, rfl⟩
        · rw [List.mem_ofFn]
          exact ⟨⟨s, hs⟩, rfl⟩
      rw [h _ hmem]
  unfold LayeredWidthCircuit.eval
  rw [hrun depth le_rfl]

/-- Uniform `w(n)`-width `AC^0` oracle circuit family:
each layer has constant circuit depth `≤ d0`, bus width `w(n)`, polynomial stage count
`stageBound.eval n`, and every layer's local transition and query bits are `DLOGTIME`/logspace
uniformly specified by concrete `LocalExpr`s (with zero hidden computation). -/
structure AC0Width (wBound : Nat → Nat) where
  -- Polynomial number of layers `D(n)`.
  stageBound : PolyBound
  -- Constant per-layer circuit depth bound `d0`.
  constLayerDepth : Nat
  -- Concrete circuit family for each input length `n`.
  circuit : (n : Nat) → LayeredWidthCircuit (wBound n) (stageBound.eval n)
  -- Uniform constant-depth certificate for every layer.
  depth_le : ∀ (n : Nat) (ℓ : Fin (stageBound.eval n)),
    ((circuit n).layers ℓ).layerDepth (wBound n) ≤ constLayerDepth
  -- Uniform logspace/DLOGTIME descriptor: initial bus, query length, ask, queryBit, nextBusBit,
  -- and output are uniformly generated as a function of `(n, ℓ, bus, ans, param)`.
  initBusDesc : Nat
  queryLenDesc : NatExpr
  askDesc : LocalExpr
  queryBitDesc : LocalExpr
  nextBusBitDesc : LocalExpr
  outputDesc : LocalExpr
  -- Exact semantic agreement between the uniform circuit family and its `LocalExpr` descriptor.
  init_agree : ∀ n : Nat, (circuit n).initBus = initBusDesc
  ask_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat),
    bus < 2 ^ wBound x.length →
    ((circuit x.length).layers ℓ).askGate.eval (fun _ => false)
        (layerWireWord (wBound x.length) bus false x) =
      askDesc.eval x bus false ℓ.val
  query_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat),
    bus < 2 ^ wBound x.length →
    ((circuit x.length).layers ℓ).queryBits.map
        (fun c => c.eval (fun _ => false) (layerWireWord (wBound x.length) bus false x)) =
      List.ofFn (fun j : Fin (queryLenDesc.eval x [] [ℓ.val, bus]) =>
        queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
  next_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat) (ans : Bool)
      (i : Fin (wBound x.length)),
    bus < 2 ^ wBound x.length →
    (((circuit x.length).layers ℓ).nextBusBits i).eval (fun _ => false)
        (layerWireWord (wBound x.length) bus ans x) =
      nextBusBitDesc.eval x bus ans (Nat.pair ℓ.val i.val)
  output_agree : ∀ (x : Word) (bus : Nat),
    bus < 2 ^ wBound x.length →
    (circuit x.length).outputGate.eval (fun _ => false)
        (layerWireWord (wBound x.length) bus false x) =
      outputDesc.eval x bus false 0

/-- Uniform `w(n)`-width `NC^1` oracle circuit family (per-layer depth `O(log n)`). -/
structure NC1Width (wBound : Nat → Nat) where
  -- Polynomial number of layers `D(n)`.
  stageBound : PolyBound
  -- Logarithmic per-layer circuit depth bound `O(log n)`.
  logLayerDepth : LogBound
  -- Concrete circuit family for each input length `n`.
  circuit : (n : Nat) → LayeredWidthCircuit (wBound n) (stageBound.eval n)
  -- Uniform `O(log n)` per-layer depth certificate.
  depth_le : ∀ (n : Nat) (ℓ : Fin (stageBound.eval n)),
    ((circuit n).layers ℓ).layerDepth (wBound n) ≤ logLayerDepth.eval n
  -- Uniform descriptor fields.
  initBusDesc : Nat
  queryLenDesc : NatExpr
  askDesc : LocalExpr
  queryBitDesc : LocalExpr
  nextBusBitDesc : LocalExpr
  outputDesc : LocalExpr
  -- Exact semantic agreement with the uniform descriptor.
  init_agree : ∀ n : Nat, (circuit n).initBus = initBusDesc
  ask_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat),
    bus < 2 ^ wBound x.length →
    ((circuit x.length).layers ℓ).askGate.eval (fun _ => false)
        (layerWireWord (wBound x.length) bus false x) =
      askDesc.eval x bus false ℓ.val
  query_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat),
    bus < 2 ^ wBound x.length →
    ((circuit x.length).layers ℓ).queryBits.map
        (fun c => c.eval (fun _ => false) (layerWireWord (wBound x.length) bus false x)) =
      List.ofFn (fun j : Fin (queryLenDesc.eval x [] [ℓ.val, bus]) =>
        queryBitDesc.eval x bus false (Nat.pair ℓ.val j.val))
  next_agree : ∀ (x : Word) (ℓ : Fin (stageBound.eval x.length)) (bus : Nat) (ans : Bool)
      (i : Fin (wBound x.length)),
    bus < 2 ^ wBound x.length →
    (((circuit x.length).layers ℓ).nextBusBits i).eval (fun _ => false)
        (layerWireWord (wBound x.length) bus ans x) =
      nextBusBitDesc.eval x bus ans (Nat.pair ℓ.val i.val)
  output_agree : ∀ (x : Word) (bus : Nat),
    bus < 2 ^ wBound x.length →
    (circuit x.length).outputGate.eval (fun _ => false)
        (layerWireWord (wBound x.length) bus false x) =
      outputDesc.eval x bus false 0

/-- Polynomial-size width-`w(n)` oracle circuit reduction (`PWidthRed`). -/
structure PWidthRed (wBound : Nat → Nat) where
  -- Polynomial stage count.
  stageBound : PolyBound
  -- Polynomial per-layer size bound.
  sizeBound : PolyBound
  -- Concrete layered circuit family.
  circuit : (n : Nat) → LayeredWidthCircuit (wBound n) (stageBound.eval n)
  -- Per-layer output gate size certificate.
  output_size_le : ∀ n : Nat, (circuit n).outputGate.circuitSize ≤ sizeBound.eval n

/-- Language class decided by uniform `O(log n)`-width `AC^0` oracle circuits. -/
def InAC0LogWidth (A : Lang) (L : Lang) : Prop :=
  ∃ (wb : LogBound) (F : AC0Width wb.eval), ∀ x : Word, (F.circuit x.length).eval A x = L x

/-- Language class decided by uniform `O(log n)`-width `NC^1` oracle circuits. -/
def InNC1LogWidth (A : Lang) (L : Lang) : Prop :=
  ∃ (wb : LogBound) (F : NC1Width wb.eval), ∀ x : Word, (F.circuit x.length).eval A x = L x

/-- Language class decided by uniform `O(1)`-width `AC^0` oracle circuits. -/
def InAC0ConstWidth (A : Lang) (L : Lang) : Prop :=
  ∃ (w0 : Nat) (F : AC0Width (fun _ => w0)), ∀ x : Word, (F.circuit x.length).eval A x = L x

/-! ## Section 4: Binary-Search Tree and Prefix-Width Query Accounting Lemmas -/

/-- Executable binary search for the largest `k ∈ [lo, hi)` satisfying monotone non-increasing `T`.
Maintains invariant `T lo = true` and `T hi = false` while `lo < hi`. -/
def binSearchStep (T : Nat → Bool) (lo hi : Nat) : Nat × Nat :=
  if lo + 1 < hi then
    let mid := (lo + hi) / 2
    if T mid then (mid, hi) else (lo, mid)
  else
    (lo, hi)

/-- Iterate `binSearchStep` for `rounds` steps and return `(lo, hi)`. -/
def binSearchInterval (T : Nat → Bool) (lo hi : Nat) : Nat → Nat × Nat
  | 0 => (lo, hi)
  | r + 1 =>
      let p := binSearchInterval T lo hi r
      binSearchStep T p.1 p.2

/-- Lower endpoint returned by `rounds` steps of binary search on `[lo, hi)`. -/
def binSearchLo (T : Nat → Bool) (lo hi rounds : Nat) : Nat :=
  (binSearchInterval T lo hi rounds).1

/-- Explicit trace of `(midpoint, answer)` pairs queried during `rounds` steps of binary search. -/
def binSearchTrace (T : Nat → Bool) (lo hi : Nat) : Nat → List (Nat × Bool)
  | 0 => []
  | r + 1 =>
      let p := binSearchInterval T lo hi r
      let prev := binSearchTrace T lo hi r
      if p.1 + 1 < p.2 then
        let mid := (p.1 + p.2) / 2
        prev ++ [(mid, T mid)]
      else
        prev

/-- Length of `binSearchTrace` is at most `rounds`. -/
theorem binSearchTrace_length_le (T : Nat → Bool) (lo hi rounds : Nat) :
    (binSearchTrace T lo hi rounds).length ≤ rounds := by
  induction rounds with
  | zero => simp [binSearchTrace]
  | succ r ih =>
    simp only [binSearchTrace]
    split_ifs
    · simp; omega
    · exact Nat.le_succ_of_le ih

/-- One binary-search step preserves `T lo = true`, `T hi = false`, `lo < hi`, and halves
`hi - lo` (`2 * (hi' - lo') ≤ hi - lo + 1`, or `hi' - lo' = 1`). -/
theorem binSearchStep_invariant (T : Nat → Bool) {lo hi : Nat}
    (hlt : lo < hi) (hlo : T lo = true) (hhi : T hi = false) :
    let p := binSearchStep T lo hi
    p.1 < p.2 ∧ T p.1 = true ∧ T p.2 = false ∧
      (hi - lo ≤ 1 → p.2 - p.1 = 1) ∧
      (1 < hi - lo → 2 * (p.2 - p.1) ≤ hi - lo + 1) := by
  unfold binSearchStep
  by_cases hgap : lo + 1 < hi
  · simp only [hgap, ↓reduceIte]
    set mid := (lo + hi) / 2
    have hmid1 : lo < mid := by omega
    have hmid2 : mid < hi := by omega
    cases hT : T mid with
    | true =>
      simp only [↓reduceIte]
      refine ⟨hmid2, hT, hhi, fun h => by omega, fun _ => by omega⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨hmid1, hlo, hT, fun h => by omega, fun _ => by omega⟩
  · simp only [hgap, ↓reduceIte]
    refine ⟨hlt, hlo, hhi, fun _ => by omega, fun h => by omega⟩

/-- Interval width decay: if `hi - lo ≤ 2 ^ r`, then after `r` rounds of binary search,
`hi' - lo' = 1`. -/
theorem binSearchInterval_width_decay (T : Nat → Bool) (r : Nat) :
    ∀ {lo hi : Nat}, lo < hi → T lo = true → T hi = false → hi - lo ≤ 2 ^ r →
      let p := binSearchInterval T lo hi r
      p.1 < p.2 ∧ T p.1 = true ∧ T p.2 = false ∧ p.2 - p.1 = 1 := by
  induction r with
  | zero =>
    intro lo hi hlt hlo hhi hle
    simp only [binSearchInterval, pow_zero] at hle ⊢
    exact ⟨hlt, hlo, hhi, by omega⟩
  | succ r ih =>
    intro lo hi hlt hlo hhi hle
    have hstep := binSearchStep_invariant T hlt hlo hhi
    set p1 := binSearchStep T lo hi
    have hwidth : p1.2 - p1.1 ≤ 2 ^ r := by
      by_cases h1 : hi - lo ≤ 1
      · have heq := hstep.2.2.2.1 h1
        have hpos : 1 ≤ 2 ^ r := Nat.one_le_two_pow
        omega
      · have h2 := hstep.2.2.2.2 (by omega)
        rw [pow_succ] at hle
        omega
    have hshift : ∀ (k a b : Nat),
        binSearchInterval T a b (k + 1) = binSearchInterval T (binSearchStep T a b).1
          (binSearchStep T a b).2 k := by
      intro k
      induction k with
      | zero => intro a b; rfl
      | succ k ihk =>
        intro a b
        change binSearchStep T (binSearchInterval T a b (k + 1)).1
          (binSearchInterval T a b (k + 1)).2 = _
        rw [ihk a b]
        rfl
    rw [hshift r lo hi]
    exact ih hstep.1 hstep.2.1 hstep.2.2.1 hwidth

/-- Exact convergence of `binSearchLo`: for any monotone non-increasing `T : Nat → Bool` with
`T 0 = true` and `T (m + 1) = false`, `Nat.log 2 (m + 1) + 1` rounds find the unique threshold
`k* ≤ m` satisfying `T k* = true ∧ T (k* + 1) = false`. -/
theorem binSearchLo_exact (T : Nat → Bool) (m : Nat)
    (h0 : T 0 = true) (hm : T (m + 1) = false) :
    let R := Nat.log 2 (m + 1) + 1
    let k := binSearchLo T 0 (m + 1) R
    k ≤ m ∧ T k = true ∧ T (k + 1) = false ∧ (binSearchTrace T 0 (m + 1) R).length ≤ R := by
  set R := Nat.log 2 (m + 1) + 1
  have hle : m + 1 - 0 ≤ 2 ^ R := by
    have hlt : m + 1 < 2 ^ R := Nat.lt_pow_succ_log_self (by omega) (m + 1)
    omega
  have hconv := binSearchInterval_width_decay T R (Nat.succ_pos m) h0 hm hle
  set p := binSearchInterval T 0 (m + 1) R
  have hp2 : p.2 = p.1 + 1 := by omega
  have hbound : p.1 ≤ m := by
    by_contra hgt
    have hge : m + 1 ≤ p.1 := by omega
    have hmon : ∀ r lo hi, (binSearchInterval T lo hi r).2 ≤ hi := by
      intro r
      induction r with
      | zero => intro _ _; exact le_rfl
      | succ r ihr =>
        intro lo hi
        simp only [binSearchInterval]
        have hstep_le : ∀ a b, (binSearchStep T a b).2 ≤ b := by
          intro a b
          unfold binSearchStep
          by_cases h1 : a + 1 < b
          · simp only [h1, ↓reduceIte]
            cases T ((a + b) / 2) with
            | false => simp; omega
            | true => simp
          · simp only [h1, ↓reduceIte]; exact le_rfl
        exact le_trans (hstep_le _ _) (ihr lo hi)
    have hle2 : p.2 ≤ m + 1 := hmon R 0 (m + 1)
    omega
  refine ⟨hbound, hconv.2.1, ?_, binSearchTrace_length_le T 0 (m + 1) R⟩
  simpa [binSearchLo, hp2] using hconv.2.2.1

/-- Uniqueness of the threshold point for a monotone non-increasing Boolean function. -/
theorem monotone_threshold_unique (T : Nat → Bool)
    (hmono : ∀ a b, a ≤ b → T b = true → T a = true)
    {k₁ k₂ : Nat} (h1 : T k₁ = true ∧ T (k₁ + 1) = false)
    (h2 : T k₂ = true ∧ T (k₂ + 1) = false) : k₁ = k₂ := by
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := hmono (k₁ + 1) k₂ (by omega) h2.1
    rw [h1.2] at h
    cases h
  · have h := hmono (k₂ + 1) k₁ (by omega) h1.1
    rw [h2.2] at h
    cases h

/-- Census uniqueness lemma: if `flags` has the same length as `truth`, is pointwise `≤ truth`,
and contains at least as many `true` entries as `truth`, then `flags = truth`. -/
theorem subset_eq_of_count_ge :
    ∀ {flags truth : Word},
      flags.length = truth.length →
      (∀ i : Nat, flags.getD i false = true → truth.getD i false = true) →
      truth.count true ≤ flags.count true →
      flags = truth
  | [], [], _, _, _ => rfl
  | [], _ :: _, hlen, _, _ => by simp at hlen
  | _ :: _, [], hlen, _, _ => by simp at hlen
  | f :: fs, t :: ts, hlen, hsub, hcnt => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hhead : f = true → t = true := hsub 0
    have htail_sub : ∀ i : Nat, fs.getD i false = true → ts.getD i false = true :=
      fun i hi => hsub (i + 1) hi
    have htail_le : fs.count true ≤ ts.count true := by
      clear hcnt hhead hsub f t
      induction fs generalizing ts with
      | nil => simp
      | cons a as ih =>
        cases ts with
        | nil => simp at hlen
        | cons b bs =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          have hab : a = true → b = true := htail_sub 0
          have hsub' : ∀ i, as.getD i false = true → bs.getD i false = true :=
            fun i hi => htail_sub (i + 1) hi
          have iht := ih bs hlen hsub'
          cases a <;> cases b
          · simp; omega
          · simp; omega
          · exact False.elim (Bool.false_ne_true (hab rfl))
          · simp; omega
    cases f <;> cases t
    · simp at hcnt
      congr 1
      exact subset_eq_of_count_ge hlen htail_sub hcnt
    · simp at hcnt
      omega
    · exact False.elim (Bool.false_ne_true (hhead rfl))
    · simp at hcnt
      congr 1
      exact subset_eq_of_count_ge hlen htail_sub (by omega)

/-- 1-indexed binary-heap prefix decoder: maps heap node `u ≥ 1` of depth `d = Nat.log 2 u` to
the length-`d` answer-history prefix from root `1` to `u` (`false ↦ 2u`, `true ↦ 2u + 1`). -/
def heapPrefix (u : Nat) : Word :=
  let d := Nat.log 2 u
  List.ofFn (fun i : Fin d => u.testBit (d - 1 - i.val))

/-- Length of `heapPrefix u` is `Nat.log 2 u`. -/
@[simp] theorem heapPrefix_length (u : Nat) : (heapPrefix u).length = Nat.log 2 u := by
  simp [heapPrefix]

/-- Root node `1` decodes to the empty prefix `[]`. -/
@[simp] theorem heapPrefix_one : heapPrefix 1 = [] := by
  simp [heapPrefix]

/-- Stepping from heap node `u ≥ 1` with answer bit `b` appends `b` to `heapPrefix u`. -/
theorem heapPrefix_step {u : Nat} (hu : 1 ≤ u) (b : Bool) :
    heapPrefix (2 * u + if b then 1 else 0) = heapPrefix u ++ [b] := by
  set v := 2 * u + if b then 1 else 0
  have hlog : Nat.log 2 v = Nat.log 2 u + 1 := by
    have h1 : 2 ^ Nat.log 2 u ≤ u := Nat.pow_log_le_self 2 (by omega)
    have h2 : u < 2 ^ (Nat.log 2 u + 1) := Nat.lt_pow_succ_log_self (by omega) u
    have hv1 : 2 ^ (Nat.log 2 u + 1) ≤ v := by
      rw [pow_succ]; cases b <;> simp [v] <;> omega
    have hv2 : v < 2 ^ (Nat.log 2 u + 2) := by
      rw [pow_succ]; cases b <;> simp [v] <;> omega
    have hge : Nat.log 2 u + 1 ≤ Nat.log 2 v := Nat.le_log_of_pow_le (by omega) hv1
    have hlt : Nat.log 2 v < Nat.log 2 u + 2 := Nat.log_lt_of_lt_pow (by omega) hv2
    omega
  apply List.ext_getElem
  · simp [heapPrefix, hlog]
  · intro i hi1 hi2
    simp only [heapPrefix, List.getElem_ofFn, hlog, Fin.val_cast]
    by_cases hlast : i < Nat.log 2 u
    · rw [List.getElem_append_left (by simp [hlast])]
      simp only [List.getElem_ofFn]
      have hsub : Nat.log 2 u + 1 - 1 - i = (Nat.log 2 u - 1 - i) + 1 := by omega
      rw [hsub, Nat.testBit_succ]
      have hdiv : v / 2 = u := by
        cases b with
        | false => simp [v]
        | true => simp [v]; omega
      rw [hdiv]
    · have hi_eq : i = Nat.log 2 u := by
        simp only [heapPrefix, List.length_ofFn, hlog] at hi1
        omega
      subst hi_eq
      rw [List.getElem_append_right (by simp)]
      simp only [List.length_ofFn, Nat.sub_self, List.getElem_cons_zero]
      have hsub : Nat.log 2 u + 1 - 1 - Nat.log 2 u = 0 := by omega
      rw [hsub]
      cases b <;> simp [v]

/-- Forward heap node corresponding to chronological answer history `hist`. -/
def heapNodeOfHist (hist : Word) : Nat :=
  hist.foldl (fun u b => 2 * u + if b then 1 else 0) 1

/-- Range invariant: `2 ^ hist.length ≤ heapNodeOfHist hist < 2 ^ (hist.length + 1)`. -/
theorem heapNodeOfHist_bounds (hist : Word) :
    2 ^ hist.length ≤ heapNodeOfHist hist ∧ heapNodeOfHist hist < 2 ^ (hist.length + 1) := by
  have hgen : ∀ (bs : Word) (u : Nat) (d : Nat),
      2 ^ d ≤ u → u < 2 ^ (d + 1) →
      2 ^ (d + bs.length) ≤ bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) u ∧
      bs.foldl (fun acc b => 2 * acc + if b then 1 else 0) u < 2 ^ (d + bs.length + 1) := by
    intro bs
    induction bs with
    | nil => intro u d h1 h2; simpa using ⟨h1, h2⟩
    | cons b bs ih =>
      intro u d h1 h2
      simp only [List.foldl_cons, List.length_cons]
      have hlo : 2 ^ (d + 1) ≤ 2 * u + if b then 1 else 0 := by
        rw [pow_succ]; cases b <;> simp <;> omega
      have hhi : 2 * u + (if b then 1 else 0) < 2 ^ (d + 2) := by
        rw [pow_succ]; cases b <;> simp <;> omega
      have hres := ih (2 * u + if b then 1 else 0) (d + 1) hlo hhi
      have heq1 : d + 1 + bs.length = d + (bs.length + 1) := by omega
      rw [heq1] at hres
      exact hres
  simpa [heapNodeOfHist] using hgen hist 1 0 (by simp) (by simp)

/-- Appending one bit to `hist` advances `heapNodeOfHist` by `2 * u + b`. -/
theorem heapNodeOfHist_append_singleton (hist : Word) (b : Bool) :
    heapNodeOfHist (hist ++ [b]) = 2 * heapNodeOfHist hist + if b then 1 else 0 := by
  simp [heapNodeOfHist]

/-- `heapPrefix` is an exact left inverse to `heapNodeOfHist`. -/
theorem heapPrefix_heapNodeOfHist (hist : Word) :
    heapPrefix (heapNodeOfHist hist) = hist := by
  induction hist using List.reverseRecOn with
  | nil => simp [heapNodeOfHist]
  | append_singleton hs b ih =>
    rw [heapNodeOfHist_append_singleton]
    have hpos : 1 ≤ heapNodeOfHist hs :=
      le_trans Nat.one_le_two_pow (heapNodeOfHist_bounds hs).1
    rw [heapPrefix_step hpos b, ih]

/-- `Nat.log 2 (heapNodeOfHist hist) = hist.length`. -/
theorem log2_heapNodeOfHist (hist : Word) :
    Nat.log 2 (heapNodeOfHist hist) = hist.length := by
  have h := congrArg List.length (heapPrefix_heapNodeOfHist hist)
  simpa using h

/-- Prefix-width query accounting: every `O(log n)`-adaptive oracle program over `A` has a
complete query tree of polynomial size `≤ 2 ^ lb.eval n - 1 < lb.powPoly.eval n`. -/
theorem adaptive_log_queryTree_poly (P : OracleWordProg) (lb : LogBound) (x : Word) :
    (P.queryTree x (lb.eval x.length)).length = 2 ^ (lb.eval x.length) - 1 ∧
    (P.queryTree x (lb.eval x.length)).length ≤ lb.powPoly.eval x.length := by
  refine ⟨P.queryTree_length x (lb.eval x.length), ?_⟩
  rw [P.queryTree_length]
  exact le_trans (Nat.sub_le _ _) (lb.pow2_le_poly x.length)

/-! ## Section 5: AST Substitution, Environment Clipping, DNF Circuits, and Countable Encodings -/

/-- Simultaneously substitute `var 0 ↦ e0` and `var 1 ↦ e1` inside a `NatExpr`. -/
def NatExpr.subst01 : NatExpr → NatExpr → NatExpr → NatExpr
  | .const c, _, _ => .const c
  | .inLen, _, _ => .inLen
  | .witLen, _, _ => .witLen
  | .var 0, e0, _ => e0
  | .var 1, _, e1 => e1
  | .var (k + 2), _, _ => .var (k + 2)
  | .add a b, e0, e1 => .add (a.subst01 e0 e1) (b.subst01 e0 e1)
  | .sub a b, e0, e1 => .sub (a.subst01 e0 e1) (b.subst01 e0 e1)
  | .mul a b, e0, e1 => .mul (a.subst01 e0 e1) (b.subst01 e0 e1)
  | .div a b, e0, e1 => .div (a.subst01 e0 e1) (b.subst01 e0 e1)
  | .mod a b, e0, e1 => .mod (a.subst01 e0 e1) (b.subst01 e0 e1)
  | .poly p a, e0, e1 => .poly p (a.subst01 e0 e1)
  | .logBound l a, e0, e1 => .logBound l (a.subst01 e0 e1)
  | .log2 a, e0, e1 => .log2 (a.subst01 e0 e1)
  | .pow2Log a, e0, e1 => .pow2Log (a.subst01 e0 e1)
  | .firstFalseIn a, e0, e1 => .firstFalseIn (a.subst01 e0 e1)
  | .firstFalseWit a, e0, e1 => .firstFalseWit (a.subst01 e0 e1)
  | .unpairL a, e0, e1 => .unpairL (a.subst01 e0 e1)
  | .unpairR a, e0, e1 => .unpairR (a.subst01 e0 e1)

/-- Semantic soundness of `NatExpr.subst01` on two-element environments `[v0, v1]`. -/
theorem NatExpr.eval_subst01 (e e0 e1 : NatExpr) (x w : Word) (env : List Nat)
    (henv : env.length ≤ 2) :
    (e.subst01 e0 e1).eval x w env = e.eval x w [e0.eval x w env, e1.eval x w env] := by
  induction e with
  | const _ => rfl
  | inLen => rfl
  | witLen => rfl
  | var k =>
    cases k with
    | zero => simp [NatExpr.subst01, NatExpr.eval]
    | succ k =>
      cases k with
      | zero => simp [NatExpr.subst01, NatExpr.eval]
      | succ k =>
        simp only [NatExpr.subst01, NatExpr.eval]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp)]
  | add _ _ iha ihb => simp [NatExpr.subst01, NatExpr.eval, iha, ihb]
  | sub _ _ iha ihb => simp [NatExpr.subst01, NatExpr.eval, iha, ihb]
  | mul _ _ iha ihb => simp [NatExpr.subst01, NatExpr.eval, iha, ihb]
  | div _ _ iha ihb => simp [NatExpr.subst01, NatExpr.eval, iha, ihb]
  | mod _ _ iha ihb => simp [NatExpr.subst01, NatExpr.eval, iha, ihb]
  | poly _ _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | logBound _ _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | log2 _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | pow2Log _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | firstFalseIn _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | firstFalseWit _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | unpairL _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]
  | unpairR _ ih => simp [NatExpr.subst01, NatExpr.eval, ih]

/-- Substitute `(param, state) ↦ (pExpr, sExpr)` and optional `ansBit` inside a `LocalExpr`. -/
def LocalExpr.substAll : LocalExpr → NatExpr → NatExpr → LocalExpr → LocalExpr
  | .const b, _, _, _ => .const b
  | .inBit idx, sExpr, pExpr, _ => .inBit (idx.subst01 pExpr sExpr)
  | .stateBit b, sExpr, pExpr, _ => .testBit sExpr (b.subst01 pExpr sExpr)
  | .ansBit, _, _, ansExpr => ansExpr
  | .le a b, sExpr, pExpr, _ => .le (a.subst01 pExpr sExpr) (b.subst01 pExpr sExpr)
  | .eq a b, sExpr, pExpr, _ => .eq (a.subst01 pExpr sExpr) (b.subst01 pExpr sExpr)
  | .testBit a b, sExpr, pExpr, _ => .testBit (a.subst01 pExpr sExpr) (b.subst01 pExpr sExpr)
  | .not e, sExpr, pExpr, ansExpr => .not (e.substAll sExpr pExpr ansExpr)
  | .and a b, sExpr, pExpr, ansExpr =>
      .and (a.substAll sExpr pExpr ansExpr) (b.substAll sExpr pExpr ansExpr)
  | .or a b, sExpr, pExpr, ansExpr =>
      .or (a.substAll sExpr pExpr ansExpr) (b.substAll sExpr pExpr ansExpr)
  | .ite c t f, sExpr, pExpr, ansExpr =>
      .ite (c.substAll sExpr pExpr ansExpr)
        (t.substAll sExpr pExpr ansExpr)
        (f.substAll sExpr pExpr ansExpr)

/-- Semantic soundness of `LocalExpr.substAll`. -/
theorem LocalExpr.eval_substAll (e : LocalExpr) (sExpr pExpr : NatExpr) (ansExpr : LocalExpr)
    (x : Word) (state : Nat) (ans : Bool) (param : Nat) :
    (e.substAll sExpr pExpr ansExpr).eval x state ans param =
      e.eval x (sExpr.eval x [] [param, state]) (ansExpr.eval x state ans param)
        (pExpr.eval x [] [param, state]) := by
  induction e with
  | const _ => rfl
  | inBit idx =>
    simp only [LocalExpr.substAll, LocalExpr.eval]
    rw [idx.eval_subst01 pExpr sExpr x [] [param, state] (by simp)]
  | stateBit b =>
    simp only [LocalExpr.substAll, LocalExpr.eval]
    rw [b.eval_subst01 pExpr sExpr x [] [param, state] (by simp)]
  | ansBit => rfl
  | le a b =>
    simp only [LocalExpr.substAll, LocalExpr.eval]
    rw [a.eval_subst01 pExpr sExpr x [] [param, state] (by simp),
      b.eval_subst01 pExpr sExpr x [] [param, state] (by simp)]
  | eq a b =>
    simp only [LocalExpr.substAll, LocalExpr.eval]
    rw [a.eval_subst01 pExpr sExpr x [] [param, state] (by simp),
      b.eval_subst01 pExpr sExpr x [] [param, state] (by simp)]
  | testBit a b =>
    simp only [LocalExpr.substAll, LocalExpr.eval]
    rw [a.eval_subst01 pExpr sExpr x [] [param, state] (by simp),
      b.eval_subst01 pExpr sExpr x [] [param, state] (by simp)]
  | not _ ih => simp [LocalExpr.substAll, LocalExpr.eval, ih]
  | and _ _ iha ihb => simp [LocalExpr.substAll, LocalExpr.eval, iha, ihb]
  | or _ _ iha ihb => simp [LocalExpr.substAll, LocalExpr.eval, iha, ihb]
  | ite _ _ _ ihc iht ihf => simp [LocalExpr.substAll, LocalExpr.eval, ihc, iht, ihf]

/-- Substitute `(param, state) ↦ (Nat.pair aExpr bExpr, sExpr)` inside a `LocalExpr`, expanding
Cantor pairing via a top-level `.ite` branch. -/
def LocalExpr.substStatePair (e : LocalExpr) (sExpr aExpr bExpr : NatExpr)
    (ansExpr : LocalExpr) : LocalExpr :=
  .ite (.le (.add aExpr (.const 1)) bExpr)
    (e.substAll sExpr (.add (.mul bExpr bExpr) aExpr) ansExpr)
    (e.substAll sExpr (.add (.add (.mul aExpr aExpr) aExpr) bExpr) ansExpr)

/-- Semantic soundness of `LocalExpr.substStatePair`. -/
theorem LocalExpr.eval_substStatePair (e : LocalExpr) (sExpr aExpr bExpr : NatExpr)
    (ansExpr : LocalExpr) (x : Word) (state : Nat) (ans : Bool) (param : Nat) :
    (e.substStatePair sExpr aExpr bExpr ansExpr).eval x state ans param =
      e.eval x (sExpr.eval x [] [param, state]) (ansExpr.eval x state ans param)
        (Nat.pair (aExpr.eval x [] [param, state]) (bExpr.eval x [] [param, state])) := by
  unfold LocalExpr.substStatePair
  change (if decide (aExpr.eval x [] [param, state] + 1 ≤ bExpr.eval x [] [param, state]) then
      (e.substAll sExpr (.add (.mul bExpr bExpr) aExpr) ansExpr).eval x state ans param
    else
      (e.substAll sExpr (.add (.add (.mul aExpr aExpr) aExpr) bExpr) ansExpr).eval x state ans
        param) = _
  rw [Nat.pair]
  set a := aExpr.eval x [] [param, state]
  set b := bExpr.eval x [] [param, state]
  by_cases h : a < b
  · have hle : a + 1 ≤ b := h
    simp only [hle, decide_true, ↓reduceIte, h]
    rw [LocalExpr.eval_substAll]
    rfl
  · have hnle : ¬ (a + 1 ≤ b) := by omega
    simp only [hnle, decide_false, Bool.false_eq_true, ↓reduceIte, h]
    rw [LocalExpr.eval_substAll]
    rfl

/-- Concrete DNF minterm circuit matching a fixed wire vector `v`. -/
def dnfTerm (v : Word) : OracleCircuitW :=
  .and (List.ofFn fun i : Fin v.length =>
    if v[i.val] then .input i.val else .not (.input i.val))

/-- Every `dnfTerm` has `maxOracleWidth = 0`. -/
theorem dnfTerm_maxOracleWidth (v : Word) : (dnfTerm v).maxOracleWidth = 0 := by
  have hlist : ∀ (cs : List OracleCircuitW),
      (∀ c ∈ cs, c.maxOracleWidth = 0) → OracleCircuitW.maxOracleWidthList cs = 0 := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [OracleCircuitW.maxOracleWidthList, Nat.max_eq_zero_iff]
      exact ⟨hcs c (List.mem_cons_self ..), ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))⟩
  unfold dnfTerm
  simp only [OracleCircuitW.maxOracleWidth]
  apply hlist
  intro c hc
  rw [List.mem_ofFn] at hc
  rcases hc with ⟨i, rfl⟩
  split_ifs <;> rfl

/-- Every `dnfTerm` has circuit depth at most `2`. -/
theorem dnfTerm_circuitDepth_le (v : Word) : (dnfTerm v).circuitDepth ≤ 2 := by
  have hlist : ∀ (cs : List OracleCircuitW) (k : Nat),
      (∀ c ∈ cs, c.circuitDepth ≤ k) → OracleCircuitW.circuitDepthList cs ≤ k := by
    intro cs k hcs
    induction cs with
    | nil => simp [OracleCircuitW.circuitDepthList]
    | cons c cs ih =>
      simp only [OracleCircuitW.circuitDepthList, Nat.max_le]
      exact ⟨hcs c (List.mem_cons_self ..), ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))⟩
  unfold dnfTerm
  simp only [OracleCircuitW.circuitDepth]
  have h1 : OracleCircuitW.circuitDepthList
      (List.ofFn fun i : Fin v.length =>
        if v[i.val] then OracleCircuitW.input i.val else OracleCircuitW.not (.input i.val)) ≤ 1 := by
    apply hlist
    intro c hc
    rw [List.mem_ofFn] at hc
    rcases hc with ⟨i, rfl⟩
    split_ifs <;> simp [OracleCircuitW.circuitDepth]
  omega

/-- `dnfTerm v` accepts `w` (of the same length as `v`) iff `w = v`. -/
theorem dnfTerm_eval (A : Lang) {v w : Word} (hlen : w.length = v.length) :
    (dnfTerm v).eval A w = decide (w = v) := by
  unfold dnfTerm
  simp only [OracleCircuitW.eval]
  cases h : OracleCircuitW.evalAndList A w
      (List.ofFn fun i : Fin v.length =>
        if v[i.val] then .input i.val else .not (.input i.val)) with
  | true =>
    rw [OracleCircuitW.evalAndList_eq_true] at h
    have heq : w = v := by
      apply List.ext_getElem hlen
      intro i hi1 hi2
      have hmem := h (if v[i] then .input i else .not (.input i))
        (by rw [List.mem_ofFn]; exact ⟨⟨i, hi2⟩, rfl⟩)
      have hget : w.getD i false = w[i] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]; rfl
      cases hv : v[i]
      · simp only [hv, Bool.false_eq_true, ↓reduceIte, OracleCircuitW.eval, hget,
          Bool.not_eq_true'] at hmem
        exact hmem
      · simp only [hv, ↓reduceIte, OracleCircuitW.eval, hget] at hmem
        exact hmem
    simp [heq]
  | false =>
    symm
    rw [decide_eq_false_iff_not]
    intro heq
    subst heq
    have htrue : OracleCircuitW.evalAndList A w
        (List.ofFn fun i : Fin w.length =>
          if w[i.val] then .input i.val else .not (.input i.val)) = true := by
      rw [OracleCircuitW.evalAndList_eq_true]
      intro c hc
      rw [List.mem_ofFn] at hc
      rcases hc with ⟨i, rfl⟩
      have hget : w.getD i.val false = w[i.val] := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i.isLt]; rfl
      cases hw : w[i.val] <;> simp [hw, OracleCircuitW.eval]
    rw [htrue] at h
    cases h

/-- Constant-depth (`≤ 3`) oracle-free DNF circuit realizing any Boolean function `f` on length-`m`
wire vectors. -/
def dnfCircuit (m : Nat) (f : Word → Bool) : OracleCircuitW :=
  .or (((allWordsOfLen m).filter f).map dnfTerm)

/-- Every `dnfCircuit` is strictly oracle-free (`maxOracleWidth = 0`). -/
theorem dnfCircuit_maxOracleWidth (m : Nat) (f : Word → Bool) :
    (dnfCircuit m f).maxOracleWidth = 0 := by
  have hlist : ∀ (cs : List OracleCircuitW),
      (∀ c ∈ cs, c.maxOracleWidth = 0) → OracleCircuitW.maxOracleWidthList cs = 0 := by
    intro cs hcs
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      simp only [OracleCircuitW.maxOracleWidthList, Nat.max_eq_zero_iff]
      exact ⟨hcs c (List.mem_cons_self ..), ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))⟩
  unfold dnfCircuit
  simp only [OracleCircuitW.maxOracleWidth]
  apply hlist
  intro c hc
  rw [List.mem_map] at hc
  rcases hc with ⟨v, _, rfl⟩
  exact dnfTerm_maxOracleWidth v

/-- Every `dnfCircuit` has circuit depth at most `3`. -/
theorem dnfCircuit_circuitDepth_le (m : Nat) (f : Word → Bool) :
    (dnfCircuit m f).circuitDepth ≤ 3 := by
  have hlist : ∀ (cs : List OracleCircuitW) (k : Nat),
      (∀ c ∈ cs, c.circuitDepth ≤ k) → OracleCircuitW.circuitDepthList cs ≤ k := by
    intro cs k hcs
    induction cs with
    | nil => simp [OracleCircuitW.circuitDepthList]
    | cons c cs ih =>
      simp only [OracleCircuitW.circuitDepthList, Nat.max_le]
      exact ⟨hcs c (List.mem_cons_self ..), ih (fun d hd => hcs d (List.mem_cons_of_mem _ hd))⟩
  unfold dnfCircuit
  simp only [OracleCircuitW.circuitDepth]
  have h2 : OracleCircuitW.circuitDepthList (((allWordsOfLen m).filter f).map dnfTerm) ≤ 2 := by
    apply hlist
    intro c hc
    rw [List.mem_map] at hc
    rcases hc with ⟨v, _, rfl⟩
    exact dnfTerm_circuitDepth_le v
  omega

/-- Every word in `allWordsOfLen m` has length `m`. -/
theorem length_of_mem_allWordsOfLen {m : Nat} {v : Word} (hv : v ∈ allWordsOfLen m) :
    v.length = m := by
  induction m generalizing v with
  | zero =>
    simp only [allWordsOfLen, List.mem_singleton] at hv
    subst hv
    rfl
  | succ m ih =>
    simp only [allWordsOfLen, List.mem_append, List.mem_map] at hv
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

/-- Exact evaluation of `dnfCircuit m f` on any wire vector `w` of length `m`. -/
theorem dnfCircuit_eval (A : Lang) (m : Nat) (f : Word → Bool) {w : Word} (hw : w.length = m) :
    (dnfCircuit m f).eval A w = f w := by
  unfold dnfCircuit
  simp only [OracleCircuitW.eval]
  cases h : OracleCircuitW.evalOrList A w (((allWordsOfLen m).filter f).map dnfTerm) with
  | true =>
    rw [OracleCircuitW.evalOrList_eq_true] at h
    rcases h with ⟨c, hc, hce⟩
    rw [List.mem_map] at hc
    rcases hc with ⟨v, hv, rfl⟩
    rw [List.mem_filter] at hv
    have hvlen : v.length = m := length_of_mem_allWordsOfLen hv.1
    rw [dnfTerm_eval A (by omega), decide_eq_true_eq] at hce
    subst hce
    exact hv.2.symm
  | false =>
    cases hfw : f w with
    | false => rfl
    | true =>
      exfalso
      have hmem : w ∈ (allWordsOfLen m).filter f := by
        rw [List.mem_filter]
        refine ⟨?_, hfw⟩
        rw [← hw]
        exact mem_allWordsOfLen
      have htrue : OracleCircuitW.evalOrList A w (((allWordsOfLen m).filter f).map dnfTerm) =
          true := by
        rw [OracleCircuitW.evalOrList_eq_true]
        refine ⟨dnfTerm w, List.mem_map_of_mem hmem, ?_⟩
        rw [dnfTerm_eval A rfl]
        simp
      rw [htrue] at h
      cases h

/-- Decode `(bus, ans, x)` back from a packed `layerWireWord w bus ans x`. -/
theorem layerWireWord_decode {w bus : Nat} (hbus : bus < 2 ^ w) (ans : Bool) (x : Word) :
    let wire := layerWireWord w bus ans x
    wire.length = w + 1 + x.length ∧
    natOfBits (wire.take w) = bus ∧
    wire.getD w false = ans ∧
    wire.drop (w + 1) = x := by
  simp only [layerWireWord, List.length_append, bitsOfNat_length, List.length_cons]
  refine ⟨by omega, ?_, ?_, ?_⟩
  · rw [List.take_left' (bitsOfNat_length w bus)]
    exact natOfBits_bitsOfNat hbus
  · rw [List.getD_eq_getElem?_getD]
    have h1 : (bitsOfNat w bus ++ ans :: x)[w]? = some ans := by
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [h1]
    rfl
  · rw [List.drop_append, bitsOfNat_length]
    simp

/-- Helper: `circuitDepthList` of a list of circuits each of depth `≤ k` is `≤ k`. -/
theorem circuitDepthList_le_of_forall {cs : List OracleCircuitW} {k : Nat}
    (h : ∀ c ∈ cs, c.circuitDepth ≤ k) : OracleCircuitW.circuitDepthList cs ≤ k := by
  induction cs with
  | nil => simp [OracleCircuitW.circuitDepthList]
  | cons c cs ih =>
    simp only [OracleCircuitW.circuitDepthList, Nat.max_le]
    exact ⟨h c (List.mem_cons_self ..), ih (fun d hd => h d (List.mem_cons_of_mem _ hd))⟩

/-- Clip all environment variable accesses with index `≥ d` in a `NatExpr` to `0`. -/
def NatExpr.clipEnv (d : Nat) : NatExpr → NatExpr
  | .const c => .const c
  | .inLen => .inLen
  | .witLen => .witLen
  | .var k => if k < d then .var k else .const 0
  | .add a b => .add (a.clipEnv d) (b.clipEnv d)
  | .sub a b => .sub (a.clipEnv d) (b.clipEnv d)
  | .mul a b => .mul (a.clipEnv d) (b.clipEnv d)
  | .div a b => .div (a.clipEnv d) (b.clipEnv d)
  | .mod a b => .mod (a.clipEnv d) (b.clipEnv d)
  | .poly p a => .poly p (a.clipEnv d)
  | .logBound l a => .logBound l (a.clipEnv d)
  | .log2 a => .log2 (a.clipEnv d)
  | .pow2Log a => .pow2Log (a.clipEnv d)
  | .firstFalseIn a => .firstFalseIn (a.clipEnv d)
  | .firstFalseWit a => .firstFalseWit (a.clipEnv d)
  | .unpairL a => .unpairL (a.clipEnv d)
  | .unpairR a => .unpairR (a.clipEnv d)

/-- Semantic soundness of `NatExpr.clipEnv`: depends only on the first `d` entries of `env`. -/
theorem NatExpr.eval_clipEnv (e : NatExpr) (d : Nat) (x w : Word) (env₁ env₂ : List Nat)
    (hlen : env₁.length = d) (hagree : ∀ i < d, env₁.getD i 0 = env₂.getD i 0) :
    (e.clipEnv d).eval x w env₂ = e.eval x w env₁ := by
  induction e with
  | const _ => rfl
  | inLen => rfl
  | witLen => rfl
  | var k =>
    unfold NatExpr.clipEnv
    by_cases hk : k < d
    · simp only [hk, ↓reduceIte, NatExpr.eval]
      exact (hagree k hk).symm
    · simp only [hk, ↓reduceIte, NatExpr.eval]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
      rfl
  | add _ _ iha ihb => simp [NatExpr.clipEnv, NatExpr.eval, iha, ihb]
  | sub _ _ iha ihb => simp [NatExpr.clipEnv, NatExpr.eval, iha, ihb]
  | mul _ _ iha ihb => simp [NatExpr.clipEnv, NatExpr.eval, iha, ihb]
  | div _ _ iha ihb => simp [NatExpr.clipEnv, NatExpr.eval, iha, ihb]
  | mod _ _ iha ihb => simp [NatExpr.clipEnv, NatExpr.eval, iha, ihb]
  | poly _ _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | logBound _ _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | log2 _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | pow2Log _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | firstFalseIn _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | firstFalseWit _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | unpairL _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]
  | unpairR _ ih => simp [NatExpr.clipEnv, NatExpr.eval, ih]

/-- Clip all environment variable accesses beyond depth `d` in a `WordProg` to `0`. -/
def WordProg.clipEnv (d : Nat) : WordProg → WordProg
  | .const b => .const b
  | .inBit i => .inBit (i.clipEnv d)
  | .witBit i => .witBit (i.clipEnv d)
  | .le a b => .le (a.clipEnv d) (b.clipEnv d)
  | .eq a b => .eq (a.clipEnv d) (b.clipEnv d)
  | .neg p => .neg (p.clipEnv d)
  | .conj p q => .conj (p.clipEnv d) (q.clipEnv d)
  | .disj p q => .disj (p.clipEnv d) (q.clipEnv d)
  | .xor p q => .xor (p.clipEnv d) (q.clipEnv d)
  | .ite c t e => .ite (c.clipEnv d) (t.clipEnv d) (e.clipEnv d)
  | .letNat v body => .letNat (v.clipEnv d) (body.clipEnv (d + 1))
  | .withEnv0 body => .withEnv0 body
  | .withEnv1 v body => .withEnv1 (v.clipEnv d) body
  | .subSlice xOff xLen wOff wLen body =>
      .subSlice (xOff.clipEnv d) (xLen.clipEnv d) (wOff.clipEnv d) (wLen.clipEnv d) (body.clipEnv d)
  | .swapWords body => .swapWords (body.clipEnv d)
  | .buildWit len bitProg body =>
      .buildWit (len.clipEnv d) (bitProg.clipEnv (d + 1)) (body.clipEnv d)
  | .allRange bound body => .allRange (bound.clipEnv d) (body.clipEnv (d + 1))
  | .anyRange bound body => .anyRange (bound.clipEnv d) (body.clipEnv (d + 1))
  | .countGe bound thresh body =>
      .countGe (bound.clipEnv d) (thresh.clipEnv d) (body.clipEnv (d + 1))
  | .testBit n bit => .testBit (n.clipEnv d) (bit.clipEnv d)

/-- Semantic soundness of `WordProg.clipEnv`: ignores environment entries at indices `≥ d`. -/
theorem WordProg.eval_clipEnv (p : WordProg) :
    ∀ (d : Nat) (x w : Word) (env₁ env₂ : List Nat),
      env₁.length = d →
      (∀ i < d, env₁.getD i 0 = env₂.getD i 0) →
      (p.clipEnv d).eval x w env₂ = p.eval x w env₁ := by
  induction p with
  | const _ => intro _ _ _ _ _ _ _; rfl
  | inBit i =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, i.eval_clipEnv d x w env₁ env₂ hlen hagree]
  | witBit i =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, i.eval_clipEnv d x w env₁ env₂ hlen hagree]
  | le a b =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, a.eval_clipEnv d x w env₁ env₂ hlen hagree,
      b.eval_clipEnv d x w env₁ env₂ hlen hagree]
  | eq a b =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, a.eval_clipEnv d x w env₁ env₂ hlen hagree,
      b.eval_clipEnv d x w env₁ env₂ hlen hagree]
  | neg _ ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, ih d x w env₁ env₂ hlen hagree]
  | conj _ _ ihp ihq =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, ihp d x w env₁ env₂ hlen hagree,
      ihq d x w env₁ env₂ hlen hagree]
  | disj _ _ ihp ihq =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, ihp d x w env₁ env₂ hlen hagree,
      ihq d x w env₁ env₂ hlen hagree]
  | xor _ _ ihp ihq =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, ihp d x w env₁ env₂ hlen hagree,
      ihq d x w env₁ env₂ hlen hagree]
  | ite _ _ _ ihc iht ihe =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, ihc d x w env₁ env₂ hlen hagree,
      iht d x w env₁ env₂ hlen hagree, ihe d x w env₁ env₂ hlen hagree]
  | letNat v _ ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, v.eval_clipEnv d x w env₁ env₂ hlen hagree]
    apply ih (d + 1) x w _ _ (by simp [hlen])
    intro i hi
    cases i with
    | zero => rfl
    | succ i => exact hagree i (by omega)
  | withEnv0 _ _ =>
    intro _ _ _ _ _ _ _; rfl
  | withEnv1 v _ _ =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, v.eval_clipEnv d x w env₁ env₂ hlen hagree]
  | subSlice xOff xLen wOff wLen _ ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval,
      xOff.eval_clipEnv d x w env₁ env₂ hlen hagree,
      xLen.eval_clipEnv d x w env₁ env₂ hlen hagree,
      wOff.eval_clipEnv d x w env₁ env₂ hlen hagree,
      wLen.eval_clipEnv d x w env₁ env₂ hlen hagree]
    exact ih d _ _ env₁ env₂ hlen hagree
  | swapWords _ ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval]
    exact ih d w x env₁ env₂ hlen hagree
  | buildWit len bitProg body ihbit ihbody =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, len.eval_clipEnv d x w env₁ env₂ hlen hagree,
      Fin.val_cast]
    have hy : List.ofFn (fun i : Fin (len.eval x w env₁) =>
        (bitProg.clipEnv (d + 1)).eval x w (i.val :: env₂)) =
      List.ofFn (fun i : Fin (len.eval x w env₁) =>
        bitProg.eval x w (i.val :: env₁)) := by
      congr 1
      funext i
      apply ihbit (d + 1) x w (i.val :: env₁) (i.val :: env₂) (by simp [hlen])
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact hagree k (by omega)
    rw [hy]
    exact ihbody d x _ env₁ env₂ hlen hagree
  | allRange bound body ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, bound.eval_clipEnv d x w env₁ env₂ hlen hagree]
    congr 1
    funext i
    apply ih (d + 1) x w (i :: env₁) (i :: env₂) (by simp [hlen])
    intro k hk
    cases k with
    | zero => rfl
    | succ k => exact hagree k (by omega)
  | anyRange bound body ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval, bound.eval_clipEnv d x w env₁ env₂ hlen hagree]
    congr 1
    funext i
    apply ih (d + 1) x w (i :: env₁) (i :: env₂) (by simp [hlen])
    intro k hk
    cases k with
    | zero => rfl
    | succ k => exact hagree k (by omega)
  | countGe bound thresh body ih =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval,
      bound.eval_clipEnv d x w env₁ env₂ hlen hagree,
      thresh.eval_clipEnv d x w env₁ env₂ hlen hagree]
    have hfilt : (List.range (bound.eval x w env₁)).filter
        (fun i => (body.clipEnv (d + 1)).eval x w (i :: env₂)) =
      (List.range (bound.eval x w env₁)).filter
        (fun i => body.eval x w (i :: env₁)) := by
      congr 1
      funext i
      apply ih (d + 1) x w (i :: env₁) (i :: env₂) (by simp [hlen])
      intro k hk
      cases k with
      | zero => rfl
      | succ k => exact hagree k (by omega)
    rw [hfilt]
  | testBit n bit =>
    intro d x w env₁ env₂ hlen hagree
    simp only [WordProg.clipEnv, WordProg.eval,
      n.eval_clipEnv d x w env₁ env₂ hlen hagree,
      bit.eval_clipEnv d x w env₁ env₂ hlen hagree]

/-- Injectively encode `PolyBound` into `Nat`. -/
def encPoly (p : PolyBound) : Nat := Nat.pair p.coeff p.deg

/-- `encPoly` is injective. -/
theorem encPoly_inj : Function.Injective encPoly := by
  rintro ⟨c1, d1⟩ ⟨c2, d2⟩ h
  simp only [encPoly, Nat.pair_eq_pair] at h
  rcases h with ⟨rfl, rfl⟩; rfl

/-- Injectively encode `LogBound` into `Nat`. -/
def encLog (l : LogBound) : Nat := Nat.pair l.coeff l.offset

/-- `encLog` is injective. -/
theorem encLog_inj : Function.Injective encLog := by
  rintro ⟨c1, o1⟩ ⟨c2, o2⟩ h
  simp only [encLog, Nat.pair_eq_pair] at h
  rcases h with ⟨rfl, rfl⟩; rfl

/-- Injectively encode `NatExpr` into `Nat`. -/
def encNatExpr : NatExpr → Nat
  | .const c => Nat.pair 0 c
  | .inLen => Nat.pair 1 0
  | .witLen => Nat.pair 2 0
  | .var i => Nat.pair 3 i
  | .add a b => Nat.pair 4 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .sub a b => Nat.pair 5 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .mul a b => Nat.pair 6 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .div a b => Nat.pair 7 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .mod a b => Nat.pair 8 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .poly p e => Nat.pair 9 (Nat.pair (encPoly p) (encNatExpr e))
  | .logBound l e => Nat.pair 10 (Nat.pair (encLog l) (encNatExpr e))
  | .log2 e => Nat.pair 11 (encNatExpr e)
  | .pow2Log e => Nat.pair 12 (encNatExpr e)
  | .firstFalseIn e => Nat.pair 13 (encNatExpr e)
  | .firstFalseWit e => Nat.pair 14 (encNatExpr e)
  | .unpairL e => Nat.pair 15 (encNatExpr e)
  | .unpairR e => Nat.pair 16 (encNatExpr e)

/-- Injectively encode `LocalExpr` into `Nat`. -/
def encLocalExpr : LocalExpr → Nat
  | .const b => Nat.pair 0 (if b then 1 else 0)
  | .inBit e => Nat.pair 1 (encNatExpr e)
  | .stateBit e => Nat.pair 2 (encNatExpr e)
  | .ansBit => Nat.pair 3 0
  | .le a b => Nat.pair 4 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .eq a b => Nat.pair 5 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .testBit a b => Nat.pair 6 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .not e => Nat.pair 7 (encLocalExpr e)
  | .and a b => Nat.pair 8 (Nat.pair (encLocalExpr a) (encLocalExpr b))
  | .or a b => Nat.pair 9 (Nat.pair (encLocalExpr a) (encLocalExpr b))
  | .ite c t f =>
      Nat.pair 10 (Nat.pair (encLocalExpr c) (Nat.pair (encLocalExpr t) (encLocalExpr f)))

/-- Injectively encode `WordProg` into `Nat`. -/
def encWordProg : WordProg → Nat
  | .const b => Nat.pair 0 (if b then 1 else 0)
  | .inBit e => Nat.pair 1 (encNatExpr e)
  | .witBit e => Nat.pair 2 (encNatExpr e)
  | .le a b => Nat.pair 3 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .eq a b => Nat.pair 4 (Nat.pair (encNatExpr a) (encNatExpr b))
  | .neg p => Nat.pair 5 (encWordProg p)
  | .conj p q => Nat.pair 6 (Nat.pair (encWordProg p) (encWordProg q))
  | .disj p q => Nat.pair 7 (Nat.pair (encWordProg p) (encWordProg q))
  | .xor p q => Nat.pair 8 (Nat.pair (encWordProg p) (encWordProg q))
  | .ite c t e =>
      Nat.pair 9 (Nat.pair (encWordProg c) (Nat.pair (encWordProg t) (encWordProg e)))
  | .letNat v b => Nat.pair 10 (Nat.pair (encNatExpr v) (encWordProg b))
  | .withEnv0 b => Nat.pair 11 (encWordProg b)
  | .withEnv1 v b => Nat.pair 12 (Nat.pair (encNatExpr v) (encWordProg b))
  | .subSlice a b c d e =>
      Nat.pair 13 (Nat.pair (encNatExpr a) (Nat.pair (encNatExpr b)
        (Nat.pair (encNatExpr c) (Nat.pair (encNatExpr d) (encWordProg e)))))
  | .swapWords b => Nat.pair 14 (encWordProg b)
  | .buildWit l bp b =>
      Nat.pair 15 (Nat.pair (encNatExpr l) (Nat.pair (encWordProg bp) (encWordProg b)))
  | .allRange bd b => Nat.pair 16 (Nat.pair (encNatExpr bd) (encWordProg b))
  | .anyRange bd b => Nat.pair 17 (Nat.pair (encNatExpr bd) (encWordProg b))
  | .countGe bd th b =>
      Nat.pair 18 (Nat.pair (encNatExpr bd) (Nat.pair (encNatExpr th) (encWordProg b)))
  | .testBit a b => Nat.pair 19 (Nat.pair (encNatExpr a) (encNatExpr b))

/-- `encNatExpr` is injective. -/
theorem encNatExpr_inj : Function.Injective encNatExpr := by
  intro a
  induction a with
  | const c => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact h
  | inLen => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢
  | witLen => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢
  | var i => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact h
  | add _ _ iha ihb =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | sub _ _ iha ihb =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | mul _ _ iha ihb =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | div _ _ iha ihb =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | mod _ _ iha ihb =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | poly _ _ ih =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨encPoly_inj h.1, ih h.2⟩
  | logBound _ _ ih =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨encLog_inj h.1, ih h.2⟩
  | log2 _ ih => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | pow2Log _ ih => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | firstFalseIn _ ih =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | firstFalseWit _ ih =>
    intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | unpairL _ ih => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | unpairR _ ih => intro b h; cases b <;> simp [encNatExpr, Nat.pair_eq_pair] at h ⊢; exact ih h

/-- `encLocalExpr` is injective. -/
theorem encLocalExpr_inj : Function.Injective encLocalExpr := by
  intro a
  induction a with
  | const x =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
    rename_i y; cases x <;> cases y <;> simp at h ⊢
  | inBit _ =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢; exact encNatExpr_inj h
  | stateBit _ =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢; exact encNatExpr_inj h
  | ansBit => intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
  | le _ _ =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩
  | eq _ _ =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩
  | testBit _ _ =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩
  | not _ ih => intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢; exact ih h
  | and _ _ iha ihb =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | or _ _ iha ihb =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iht ihf =>
    intro b h; cases b <;> simp [encLocalExpr, Nat.pair_eq_pair] at h ⊢
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩

/-- `encWordProg` is injective. -/
theorem encWordProg_inj : Function.Injective encWordProg := by
  intro a
  induction a with
  | const x =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    rename_i y; cases x <;> cases y <;> simp at h ⊢
  | inBit _ =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact encNatExpr_inj h
  | witBit _ =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact encNatExpr_inj h
  | le _ _ =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩
  | eq _ _ =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩
  | neg _ ih => intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ih h
  | conj _ _ iha ihb =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | disj _ _ iha ihb =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | xor _ _ iha ihb =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ⟨iha h.1, ihb h.2⟩
  | ite _ _ _ ihc iht ihf =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨ihc h.1, iht h.2.1, ihf h.2.2⟩
  | letNat _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, ih h.2⟩
  | withEnv0 _ ih => intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ih h
  | withEnv1 _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, ih h.2⟩
  | subSlice _ _ _ _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2.1, encNatExpr_inj h.2.2.1,
      encNatExpr_inj h.2.2.2.1, ih h.2.2.2.2⟩
  | swapWords _ ih => intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢; exact ih h
  | buildWit _ _ _ ih1 ih2 =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, ih1 h.2.1, ih2 h.2.2⟩
  | allRange _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, ih h.2⟩
  | anyRange _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, ih h.2⟩
  | countGe _ _ _ ih =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2.1, ih h.2.2⟩
  | testBit _ _ =>
    intro b h; cases b <;> simp [encWordProg, Nat.pair_eq_pair] at h ⊢
    exact ⟨encNatExpr_inj h.1, encNatExpr_inj h.2⟩

end PNP.AW90
