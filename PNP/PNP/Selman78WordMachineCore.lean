/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selman (1978) Clocked Oracle Word-Machine & Polynomial-Time Combinator Core

This module builds the 100%-computable uniform polynomial-time oracle word-machine model
(`WordProg`), complexity classes (`InP`, `InNP`, `InCoNP`, `InE`, `InComputable`),
polynomial-time enumeration operators (`PolyEnumOp`), and polynomial-time reducibilities
formalizing Alan L. Selman, *"Polynomial Time Enumeration Reducibility"*,
*SIAM Journal on Computing* **7**(4):440–457 (Nov 1978), `doi:10.1137/0207035`:

1. **Binary Words, Pairing, Encoded Word Lists & Base-2 Arithmetic (`Section 1`):**
   - `Word`, `Lang`, `compLang`, `emptyOracle`, `OracleLe`, `pairWord`/`fstWord`/`sndWord`,
     `encodeWordList`/`decodeWordList`, `tableOracle`, bijective base-2
     `succWord`/`wordToNat`/`natToWord`, and fixed-width bitstrings `natToFixedBits`.
2. **Clocked Oracle Word-Machine (`WordProg`) & Syntactic Oracle Inlining (`Section 2`):**
   - `UnaryOp`, `BinOp`, `WordProg`, Gödel coding `encodeProg`/`decodeProg`, step-counted
     evaluator `evalProg`/`evalLoop`, operational step/length/query invariants, queried-set oracle
     extensionality, and parametric syntactic oracle inlining `inlineOracle`.
3. **Bounds, `PolyFn` Combinators, Complexity Classes & `universalNP` (`Section 3`):**
   - Monotone `polyBound`/`expBound`, `PolyFn` combinators (including `polyFn_bitFold`,
     `polyFn_padBudget`, encoded word-list folds, and `polyFn_simProg`), `InP`, `InNP`, `InCoNP`,
     `InE`, `InComputable`, `IsNPComplete`, and `universalNP`.
4. **Polynomial Enumeration Operators & Reducibility Definitions (`Section 4`):**
   - `PolyEnumOp` emitting polynomial-bounded finite positive query sets `W ⊆ Word`,
     `PolyManyOneRed` (`≤_m^p`), `PolyConjRed` (`≤_c^p`), `PolyDisjRed` (`≤_d^p`),
     `PolyPosRed` (`≤_{pos}^p`), `PolyEnumRed` (`≤_e^p`), and `PolyTuringRed` (`≤_T^p`).
5. **Preorder Laws, Structural Inclusion Chain, Closures & `NP` Characterization (`Section 5`):**
   - Reflexivity and transitivity for all reducibilities, inclusion chain
     `≤_m^p ⊆ ≤_c^p ⊆ ≤_{pos}^p ⊆ ≤_e^p` and `≤_{pos}^p ⊆ ≤_T^p`, `InP`/`InNP`/`InCoNP`
     closure laws, upward/downward `InNP` preservation, and `A ∈ InNP ↔ PolyEnumRed A K`.
-/

set_option autoImplicit false

namespace PNP.Selman78

/-! ## Section 1: Binary Words, Pairing, Encoded Word Lists & Base-2 Arithmetic -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary words. -/
abbrev Lang := Word → Bool

/-- Complement of a language. -/
def compLang (L : Lang) : Lang := fun w => !L w

/-- Double complement recovers the original language pointwise. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext w; simp [compLang]

/-- Empty oracle returning `false` on every query. -/
def emptyOracle : Lang := fun _ => false

/-- Pointwise oracle inclusion `O₁ ⊆ O₂`. -/
def OracleLe (O₁ O₂ : Lang) : Prop :=
  ∀ q : Word, O₁ q = true → O₂ q = true

/-- Reflexivity of `OracleLe`. -/
theorem oracleLe_refl (O : Lang) : OracleLe O O := fun _ h => h

/-- Transitivity of `OracleLe`. -/
theorem oracleLe_trans {O₁ O₂ O₃ : Lang} (h₁₂ : OracleLe O₁ O₂) (h₂₃ : OracleLe O₂ O₃) :
    OracleLe O₁ O₃ := fun q h => h₂₃ q (h₁₂ q h)

/-- Convert a word to a Boolean by reading its leading bit (`[] ↦ false`). -/
def wordToBool : Word → Bool
  | [] => false
  | b :: _ => b

/-- Convert a Boolean to a singleton word. -/
def boolToWord (b : Bool) : Word := [b]

/-- `wordToBool` on a singleton word recovers its bit. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := rfl

/-- `wordToBool` on `boolToWord b` equals `b`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := rfl

/-- Check whether every bit of a word is `true`. -/
def isAllTrue : Word → Bool
  | [] => true
  | b :: bs => b && isAllTrue bs

/-- `isAllTrue w = true` iff `w = List.replicate w.length true`. -/
theorem isAllTrue_eq_true_iff : ∀ w : Word, isAllTrue w = true ↔ w = List.replicate w.length true
  | [] => by simp [isAllTrue]
  | b :: bs => by
      cases b
      · simp [isAllTrue, List.replicate_succ]
      · simp only [isAllTrue, Bool.true_and, List.length_cons, List.replicate_succ, List.cons.injEq,
          true_and]
        exact isAllTrue_eq_true_iff bs

/-- `isAllTrue` on `List.replicate n true` is `true`. -/
@[simp] theorem isAllTrue_replicate_true (n : Nat) :
    isAllTrue (List.replicate n true) = true := by
  rw [isAllTrue_eq_true_iff, List.length_replicate]

/-- Self-delimiting unary prefix encoding `1^n 0` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by
  simp [unary]

/-- Parse a leading self-delimiting unary prefix `1^n 0`, returning `(n, rest)`. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest =>
      match parseUnary rest with
      | some (n, tail) => some (n + 1, tail)
      | none => none

/-- `parseUnary` inverts `unary n ++ rest`. -/
@[simp] theorem parseUnary_unary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ k ih =>
      have h : unary (k + 1) ++ rest = true :: (unary k ++ rest) := by
        simp [unary, List.replicate_succ]
      rw [h, parseUnary, ih]

/-- Tail length returned by `parseUnary` is strictly less than input length. -/
theorem parseUnary_tail_length_lt :
    ∀ {w tail : Word} {n : Nat}, parseUnary w = some (n, tail) → tail.length < w.length
  | [], _, _, h => by simp [parseUnary] at h
  | false :: rest, tail, n, h => by
      simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp
  | true :: rest, tail, n, h => by
      simp only [parseUnary] at h
      cases h' : parseUnary rest with
      | none => rw [h'] at h; cases h
      | some p =>
          rw [h'] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have ih := parseUnary_tail_length_lt h'
          simp only [List.length_cons]; omega

/-- Self-delimiting pairing of two words: `unary a.length ++ a ++ b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ a ++ b

/-- Length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp [pairWord]; omega

/-- First projection of a self-delimiting word pair. -/
def fstWord (w : Word) : Word :=
  match parseUnary w with
  | some (n, rest) => rest.take n
  | none => []

/-- Second projection of a self-delimiting word pair. -/
def sndWord (w : Word) : Word :=
  match parseUnary w with
  | some (n, rest) => rest.drop n
  | none => []

/-- `fstWord` inverts `pairWord`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [List.append_assoc, parseUnary_unary_append]; simp

/-- `sndWord` inverts `pairWord`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [List.append_assoc, parseUnary_unary_append]; simp

/-- `fstWord w` is never longer than `w`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases h : parseUnary w with
  | none => simp
  | some p =>
      have hlt := parseUnary_tail_length_lt h
      simp only [List.length_take]; omega

/-- `sndWord w` is never longer than `w`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases h : parseUnary w with
  | none => simp
  | some p =>
      have hlt := parseUnary_tail_length_lt h
      simp only [List.length_drop]; omega

/-- Prefix-delimited encoding of a list of words into a single binary word. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Total decoder inverting `encodeWordList`. -/
def decodeWordList (w : Word) : List Word :=
  match w with
  | [] => []
  | false :: _ => []
  | true :: rest =>
      have : (sndWord rest).length < (true :: rest).length := by
        have h := sndWord_length_le rest
        simp only [List.length_cons]; omega
      fstWord rest :: decodeWordList (sndWord rest)
termination_by w.length

/-- `decodeWordList` on `[]` is `[]`. -/
@[simp] theorem decodeWordList_nil : decodeWordList [] = [] := by
  rw [decodeWordList]

/-- `decodeWordList` on `false :: rest` is `[]`. -/
@[simp] theorem decodeWordList_cons_false (rest : Word) : decodeWordList (false :: rest) = [] := by
  rw [decodeWordList]

/-- `decodeWordList` on `true :: rest` peels `fstWord rest` and recurses on `sndWord rest`. -/
theorem decodeWordList_cons_true (rest : Word) :
    decodeWordList (true :: rest) = fstWord rest :: decodeWordList (sndWord rest) := by
  rw [decodeWordList]

/-- `decodeWordList` inverts `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList :
    ∀ ws : List Word, decodeWordList (encodeWordList ws) = ws
  | [] => by simp [encodeWordList]
  | w :: ws => by
      simp [encodeWordList, decodeWordList_cons_true, decodeWordList_encodeWordList ws]

/-- Length bound on `encodeWordList ws` in terms of `ws.length` and item length bound `M`. -/
theorem encodeWordList_length_le (M : Nat) :
    ∀ ws : List Word, (∀ w ∈ ws, w.length ≤ M) →
      (encodeWordList ws).length ≤ ws.length * (2 * M + 2)
  | [], _ => by simp [encodeWordList]
  | w :: ws, hM => by
      have hw : w.length ≤ M := hM w (List.mem_cons_self ..)
      have ih := encodeWordList_length_le M ws (fun u hu => hM u (List.mem_cons_of_mem _ hu))
      simp only [encodeWordList, List.length_cons, pairWord_length]
      nlinarith

/-- Every element decoded from `enc` has length at most `enc.length`. -/
theorem mem_decodeWordList_length_le (enc : Word) :
    ∀ w ∈ decodeWordList enc, w.length ≤ enc.length := by
  match enc with
  | [] => intro w hw; simp at hw
  | false :: _ => intro w hw; simp at hw
  | true :: rest =>
      have : (sndWord rest).length < (true :: rest).length := by
        have h := sndWord_length_le rest; simp only [List.length_cons]; omega
      intro w hw
      rw [decodeWordList_cons_true] at hw
      rcases List.mem_cons.mp hw with rfl | htl
      · have := fstWord_length_le rest; simp only [List.length_cons]; omega
      · have ih := mem_decodeWordList_length_le (sndWord rest) w htl
        have := sndWord_length_le rest; simp only [List.length_cons]; omega
termination_by enc.length

/-- Number of elements decoded from `enc` is at most `enc.length`. -/
theorem decodeWordList_length_le (enc : Word) : (decodeWordList enc).length ≤ enc.length := by
  match enc with
  | [] => simp
  | false :: _ => simp
  | true :: rest =>
      have : (sndWord rest).length < (true :: rest).length := by
        have h := sndWord_length_le rest; simp only [List.length_cons]; omega
      rw [decodeWordList_cons_true, List.length_cons]
      have ih := decodeWordList_length_le (sndWord rest)
      have hle := sndWord_length_le rest
      simp only [List.length_cons]; omega
termination_by enc.length

/-- Finite-table oracle decoded from an encoded word list `enc`. -/
def tableOracle (enc : Word) : Lang :=
  fun q => (decodeWordList enc).any (fun y => y == q)

/-- Empty encoded list yields `emptyOracle`. -/
@[simp] theorem tableOracle_nil : tableOracle [] = emptyOracle := by
  funext q; simp [tableOracle, emptyOracle]

/-- `tableOracle (encodeWordList ws) q = true` iff `q ∈ ws`. -/
theorem tableOracle_encodeWordList_iff (ws : List Word) (q : Word) :
    tableOracle (encodeWordList ws) q = true ↔ q ∈ ws := by
  simp only [tableOracle, decodeWordList_encodeWordList, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hq => ⟨q, hq, rfl⟩⟩

/-- `tableOracle enc q = true` iff `q ∈ decodeWordList enc`. -/
theorem tableOracle_iff_mem_decode (enc q : Word) :
    tableOracle enc q = true ↔ q ∈ decodeWordList enc := by
  simp only [tableOracle, List.any_eq_true, beq_iff_eq]
  exact ⟨fun ⟨y, hy, heq⟩ => heq ▸ hy, fun hq => ⟨q, hq, rfl⟩⟩

/-- Bijective base-2 successor on LSB-first words. -/
def succWord : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: succWord bs

/-- Bijective base-2 value of a word. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: bs => 2 * wordToNat bs + 1
  | true :: bs => 2 * wordToNat bs + 2

/-- Bijective base-2 encoding of a natural number into a word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => if n % 2 = 0 then false :: natToWord (n / 2) else true :: natToWord (n / 2)

/-- `wordToNat (succWord w) = wordToNat w + 1`. -/
theorem wordToNat_succWord : ∀ w : Word, wordToNat (succWord w) = wordToNat w + 1
  | [] => rfl
  | false :: bs => by simp [succWord, wordToNat]
  | true :: bs => by simp only [succWord, wordToNat, wordToNat_succWord bs]; omega

/-- `succWord` increases length by at most 1. -/
theorem succWord_length_le : ∀ w : Word, (succWord w).length ≤ w.length + 1
  | [] => by simp [succWord]
  | false :: bs => by simp [succWord]
  | true :: bs => by
      simp only [succWord, List.length_cons]
      have ih := succWord_length_le bs; omega

/-- `wordToNat (natToWord n) = n`. -/
theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToWord, wordToNat]
      | succ k =>
          rw [natToWord]
          split_ifs with hmod
          · simp only [wordToNat, ih (k / 2) (by omega)]; omega
          · simp only [wordToNat, ih (k / 2) (by omega)]; omega

/-- `natToWord (wordToNat w) = w`. -/
theorem natToWord_wordToNat : ∀ w : Word, natToWord (wordToNat w) = w
  | [] => by simp [wordToNat, natToWord]
  | false :: bs => by
      have hk : 2 * wordToNat bs + 1 = (2 * wordToNat bs) + 1 := rfl
      rw [wordToNat, hk, natToWord]
      have hdiv : (2 * wordToNat bs) / 2 = wordToNat bs := by omega
      simp [hdiv, natToWord_wordToNat bs]
  | true :: bs => by
      have hk : 2 * wordToNat bs + 2 = (2 * wordToNat bs + 1) + 1 := rfl
      rw [wordToNat, hk, natToWord]
      have hdiv : (2 * wordToNat bs + 1) / 2 = wordToNat bs := by omega
      simp [hdiv, natToWord_wordToNat bs]

/-- `natToWord` is injective. -/
theorem natToWord_injective {m n : Nat} (h : natToWord m = natToWord n) : m = n := by
  have := congrArg wordToNat h; simpa [wordToNat_natToWord] using this

/-- `(natToWord n).length ≤ n`. -/
theorem natToWord_length_le (n : Nat) : (natToWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => simp [natToWord]
      | succ k =>
          rw [natToWord]
          split_ifs <;> simp only [List.length_cons]
          · have := ih (k / 2) (by omega); omega
          · have := ih (k / 2) (by omega); omega

private theorem wordToNat_succ_lt_pow : ∀ w : Word, wordToNat w + 1 < 2 ^ (w.length + 1)
  | [] => by simp [wordToNat]
  | false :: bs => by
      have ih := wordToNat_succ_lt_pow bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]; omega
  | true :: bs => by
      have ih := wordToNat_succ_lt_pow bs
      simp only [wordToNat, List.length_cons, Nat.pow_succ]; omega

/-- `wordToNat w < 2 ^ (w.length + 1)`. -/
theorem wordToNat_lt_pow (w : Word) : wordToNat w < 2 ^ (w.length + 1) :=
  Nat.lt_of_succ_lt (wordToNat_succ_lt_pow w)

/-- Fixed-length `k`-bit binary representation of `n` (LSB-first). -/
def natToFixedBits : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (n % 2 == 1) :: natToFixedBits k (n / 2)

/-- Length of `natToFixedBits k n` is `k`. -/
@[simp] theorem natToFixedBits_length (k n : Nat) : (natToFixedBits k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToFixedBits, ih]

/-- Injectivity of `natToFixedBits k` on `{0, ..., 2^k - 1}`. -/
theorem natToFixedBits_injective :
    ∀ {k m n : Nat}, m < 2 ^ k → n < 2 ^ k →
      natToFixedBits k m = natToFixedBits k n → m = n
  | 0, m, n, hm, hn, _ => by simp at hm hn; omega
  | k + 1, m, n, hm, hn, heq => by
      simp only [natToFixedBits, List.cons.injEq] at heq
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := Nat.pow_succ _ _
      have hdiv : m / 2 = n / 2 :=
        natToFixedBits_injective (k := k) (by omega) (by omega) heq.2
      have hmod : m % 2 = n % 2 := by
        have hb := heq.1
        have hm2 : m % 2 = 0 ∨ m % 2 = 1 := by omega
        have hn2 : n % 2 = 0 ∨ n % 2 = 1 := by omega
        rcases hm2 with h1 | h1 <;> rcases hn2 with h2 | h2 <;> simp [h1, h2] at hb ⊢
      omega

/-! ## Section 2: Clocked Oracle Word-Machine (`WordProg`) & Syntactic Oracle Inlining -/

/-- Primitive unary word operations. -/
inductive UnaryOp where
  | consFalse | consTrue | tail | headBit | notBit | fst | snd
  | lenUnary | revWord | isAllTrue | succWord
  deriving DecidableEq, Repr

/-- Primitive binary word operations. -/
inductive BinOp where
  | append | pair | eqWord | andBit | orBit | tableMem | takeLen
  deriving DecidableEq, Repr

/-- Evaluate a unary word operation. -/
def evalUnary : UnaryOp → Word → Word
  | .consFalse, w => false :: w
  | .consTrue, w => true :: w
  | .tail, [] => []
  | .tail, _ :: ws => ws
  | .headBit, w => [wordToBool w]
  | .notBit, w => [!wordToBool w]
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .lenUnary, w => List.replicate w.length true
  | .revWord, w => w.reverse
  | .isAllTrue, w => [isAllTrue w]
  | .succWord, w => succWord w

/-- Evaluate a binary word operation. -/
def evalBin : BinOp → Word → Word → Word
  | .append, u, v => u ++ v
  | .pair, u, v => pairWord u v
  | .eqWord, u, v => [u == v]
  | .andBit, u, v => [wordToBool u && wordToBool v]
  | .orBit, u, v => [wordToBool u || wordToBool v]
  | .tableMem, enc, q => [tableOracle enc q]
  | .takeLen, u, v => v.take u.length

/-- Output length of `evalUnary op w` is at most `w.length + 1`. -/
theorem evalUnary_length_le (op : UnaryOp) (w : Word) :
    (evalUnary op w).length ≤ w.length + 1 := by
  cases op with
  | tail => cases w <;> (simp [evalUnary]; try omega)
  | fst => have := fstWord_length_le w; simp [evalUnary]; omega
  | snd => have := sndWord_length_le w; simp [evalUnary]; omega
  | succWord => exact succWord_length_le w
  | _ => simp [evalUnary]

/-- Output length of `evalBin op u v` is at most `2 * u.length + v.length + 1`. -/
theorem evalBin_length_le (op : BinOp) (u v : Word) :
    (evalBin op u v).length ≤ 2 * u.length + v.length + 1 := by
  cases op with
  | append | pair => simp [evalBin]; omega
  | takeLen => simp only [evalBin, List.length_take]; omega
  | _ => simp [evalBin]

/-- Step cost charged for a unary operation. -/
def unaryCost (w : Word) : Nat := w.length + 1

/-- Step cost charged for a binary operation. -/
def binaryCost (u v : Word) : Nat := 2 * u.length + v.length + 2

/-- Step cost charged for universal clocked simulation `simProg`. -/
def simCost (code arg tbl bud : Word) : Nat :=
  (bud.length + 1) * (2 * arg.length + 2 * bud.length + 6) + code.length + tbl.length + 4

/-- Concrete clocked oracle word-machine program syntax (`WordProg`). -/
inductive WordProg where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : WordProg)
  | binary (op : BinOp) (e₁ e₂ : WordProg)
  | ite (c t f : WordProg)
  | letE (v b : WordProg)
  | loopBits (xs init step : WordProg)
  | oracleQuery (e : WordProg)
  | simProg (code arg tbl bud : WordProg)
  deriving DecidableEq, Repr

/-- Encode a `UnaryOp` as a natural number tag. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consFalse => 0 | .consTrue => 1 | .tail => 2 | .headBit => 3 | .notBit => 4
  | .fst => 5 | .snd => 6 | .lenUnary => 7 | .revWord => 8 | .isAllTrue => 9 | .succWord => 10

/-- Decode a natural number tag to `UnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consFalse | 1 => .consTrue | 2 => .tail | 3 => .headBit | 4 => .notBit
  | 5 => .fst | 6 => .snd | 7 => .lenUnary | 8 => .revWord | 9 => .isAllTrue | _ => .succWord

/-- `decodeUnaryOp` inverts `encodeUnaryOp`. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = op := by cases op <;> rfl

/-- Encode a `BinOp` as a natural number tag. -/
def encodeBinOp : BinOp → Nat
  | .append => 0 | .pair => 1 | .eqWord => 2 | .andBit => 3
  | .orBit => 4 | .tableMem => 5 | .takeLen => 6

/-- Decode a natural number tag to `BinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .append | 1 => .pair | 2 => .eqWord | 3 => .andBit
  | 4 => .orBit | 5 => .tableMem | _ => .takeLen

/-- `decodeBinOp` inverts `encodeBinOp`. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = op := by cases op <;> rfl

/-- Self-delimiting Gödel encoding of a `WordProg` as a binary word. -/
def encodeProg : WordProg → Word
  | .var i => pairWord (natToWord 0) (natToWord i)
  | .const w => pairWord (natToWord 1) w
  | .unary op e => pairWord (natToWord 2) (pairWord (natToWord (encodeUnaryOp op)) (encodeProg e))
  | .binary op e₁ e₂ =>
      pairWord (natToWord 3)
        (pairWord (natToWord (encodeBinOp op)) (pairWord (encodeProg e₁) (encodeProg e₂)))
  | .ite c t f =>
      pairWord (natToWord 4) (pairWord (encodeProg c) (pairWord (encodeProg t) (encodeProg f)))
  | .letE v b => pairWord (natToWord 5) (pairWord (encodeProg v) (encodeProg b))
  | .loopBits xs init step =>
      pairWord (natToWord 6)
        (pairWord (encodeProg xs) (pairWord (encodeProg init) (encodeProg step)))
  | .oracleQuery e => pairWord (natToWord 7) (encodeProg e)
  | .simProg code arg tbl bud =>
      pairWord (natToWord 8)
        (pairWord (encodeProg code)
          (pairWord (encodeProg arg) (pairWord (encodeProg tbl) (encodeProg bud))))

/-- Total Gödel decoder inverting `encodeProg`. -/
def decodeProg (w : Word) : WordProg :=
  match hp : parseUnary w with
  | none => .const []
  | some (n, rest) =>
      let tag := wordToNat (rest.take n)
      let body := rest.drop n
      have hbody : body.length < w.length := by
        have hlt := parseUnary_tail_length_lt hp
        simp only [body, List.length_drop]; omega
      match tag with
      | 0 => .var (wordToNat body)
      | 1 => .const body
      | 2 =>
          have : (sndWord body).length < w.length :=
            Nat.lt_of_le_of_lt (sndWord_length_le body) hbody
          .unary (decodeUnaryOp (wordToNat (fstWord body))) (decodeProg (sndWord body))
      | 3 =>
          have : (fstWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((fstWord_length_le _).trans (sndWord_length_le body)) hbody
          have : (sndWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((sndWord_length_le _).trans (sndWord_length_le body)) hbody
          .binary (decodeBinOp (wordToNat (fstWord body)))
            (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 4 =>
          have : (fstWord body).length < w.length :=
            Nat.lt_of_le_of_lt (fstWord_length_le body) hbody
          have : (fstWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((fstWord_length_le _).trans (sndWord_length_le body)) hbody
          have : (sndWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((sndWord_length_le _).trans (sndWord_length_le body)) hbody
          .ite (decodeProg (fstWord body))
            (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 5 =>
          have : (fstWord body).length < w.length :=
            Nat.lt_of_le_of_lt (fstWord_length_le body) hbody
          have : (sndWord body).length < w.length :=
            Nat.lt_of_le_of_lt (sndWord_length_le body) hbody
          .letE (decodeProg (fstWord body)) (decodeProg (sndWord body))
      | 6 =>
          have : (fstWord body).length < w.length :=
            Nat.lt_of_le_of_lt (fstWord_length_le body) hbody
          have : (fstWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((fstWord_length_le _).trans (sndWord_length_le body)) hbody
          have : (sndWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((sndWord_length_le _).trans (sndWord_length_le body)) hbody
          .loopBits (decodeProg (fstWord body))
            (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 7 =>
          have : rest.length - n < w.length := by simpa [body, List.length_drop] using hbody
          .oracleQuery (decodeProg body)
      | 8 =>
          have : (fstWord body).length < w.length :=
            Nat.lt_of_le_of_lt (fstWord_length_le body) hbody
          have : (fstWord (sndWord body)).length < w.length :=
            Nat.lt_of_le_of_lt ((fstWord_length_le _).trans (sndWord_length_le body)) hbody
          have : (fstWord (sndWord (sndWord body))).length < w.length :=
            Nat.lt_of_le_of_lt
              (((fstWord_length_le _).trans (sndWord_length_le _)).trans (sndWord_length_le body))
              hbody
          have : (sndWord (sndWord (sndWord body))).length < w.length :=
            Nat.lt_of_le_of_lt
              (((sndWord_length_le _).trans (sndWord_length_le _)).trans (sndWord_length_le body))
              hbody
          .simProg (decodeProg (fstWord body)) (decodeProg (fstWord (sndWord body)))
            (decodeProg (fstWord (sndWord (sndWord body))))
            (decodeProg (sndWord (sndWord (sndWord body))))
      | _ => .const []
termination_by w.length

private theorem decodeProg_pair_eq (tag : Nat) (body : Word) :
    decodeProg (pairWord (natToWord tag) body) =
      match tag with
      | 0 => .var (wordToNat body)
      | 1 => .const body
      | 2 => .unary (decodeUnaryOp (wordToNat (fstWord body))) (decodeProg (sndWord body))
      | 3 => .binary (decodeBinOp (wordToNat (fstWord body)))
               (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 4 => .ite (decodeProg (fstWord body))
               (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 5 => .letE (decodeProg (fstWord body)) (decodeProg (sndWord body))
      | 6 => .loopBits (decodeProg (fstWord body))
               (decodeProg (fstWord (sndWord body))) (decodeProg (sndWord (sndWord body)))
      | 7 => .oracleQuery (decodeProg body)
      | 8 => .simProg (decodeProg (fstWord body)) (decodeProg (fstWord (sndWord body)))
               (decodeProg (fstWord (sndWord (sndWord body))))
               (decodeProg (sndWord (sndWord (sndWord body))))
      | _ => .const [] := by
  rw [pairWord, List.append_assoc]
  conv_lhs => unfold decodeProg
  split
  · rename_i h; rw [parseUnary_unary_append] at h; cases h
  · rename_i n rest h
    rw [parseUnary_unary_append] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp [wordToNat_natToWord]

/-- `decodeProg` inverts `encodeProg` on every `WordProg`. -/
@[simp] theorem decodeProg_encodeProg : ∀ p : WordProg, decodeProg (encodeProg p) = p
  | .var i => by rw [encodeProg, decodeProg_pair_eq]; simp [wordToNat_natToWord]
  | .const w => by rw [encodeProg, decodeProg_pair_eq]; rfl
  | .unary op e => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [wordToNat_natToWord, decodeProg_encodeProg e]
  | .binary op e₁ e₂ => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [wordToNat_natToWord, decodeProg_encodeProg e₁, decodeProg_encodeProg e₂]
  | .ite c t f => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [decodeProg_encodeProg c, decodeProg_encodeProg t, decodeProg_encodeProg f]
  | .letE v b => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [decodeProg_encodeProg v, decodeProg_encodeProg b]
  | .loopBits xs init step => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [decodeProg_encodeProg xs, decodeProg_encodeProg init, decodeProg_encodeProg step]
  | .oracleQuery e => by
      rw [encodeProg, decodeProg_pair_eq]; simp [decodeProg_encodeProg e]
  | .simProg code arg tbl bud => by
      rw [encodeProg, decodeProg_pair_eq]
      simp [decodeProg_encodeProg code, decodeProg_encodeProg arg,
        decodeProg_encodeProg tbl, decodeProg_encodeProg bud]

/-- Check that a program contains no `oracleQuery` nodes. -/
def oracleFree : WordProg → Bool
  | .var _ | .const _ => true
  | .unary _ e => oracleFree e
  | .binary _ e₁ e₂ => oracleFree e₁ && oracleFree e₂
  | .ite c t f => oracleFree c && oracleFree t && oracleFree f
  | .letE v b => oracleFree v && oracleFree b
  | .loopBits xs init step => oracleFree xs && oracleFree init && oracleFree step
  | .oracleQuery _ => false
  | .simProg c a t b => oracleFree c && oracleFree a && oracleFree t && oracleFree b

/-- Check that all de Bruijn variable indices in `p` are `< d`. -/
def closedAt (d : Nat) : WordProg → Bool
  | .var i => decide (i < d)
  | .const _ => true
  | .unary _ e => closedAt d e
  | .binary _ e₁ e₂ => closedAt d e₁ && closedAt d e₂
  | .ite c t f => closedAt d c && closedAt d t && closedAt d f
  | .letE v b => closedAt d v && closedAt (d + 1) b
  | .loopBits xs init step => closedAt d xs && closedAt d init && closedAt (d + 2) step
  | .oracleQuery e => closedAt d e
  | .simProg c a t b => closedAt d c && closedAt d a && closedAt d t && closedAt d b

/-- `closedAt` is monotone in the scope depth `d`. -/
theorem closedAt_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) :
    ∀ p : WordProg, closedAt d₁ p = true → closedAt d₂ p = true
  | .var i, hp => by simp only [closedAt, decide_eq_true_eq] at hp ⊢; omega
  | .const _, _ => rfl
  | .unary _ e, hp => closedAt_mono h e hp
  | .binary _ e₁ e₂, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨closedAt_mono h e₁ hp.1, closedAt_mono h e₂ hp.2⟩
  | .ite c t f, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨closedAt_mono h c hp.1.1, closedAt_mono h t hp.1.2⟩, closedAt_mono h f hp.2⟩
  | .letE v b, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨closedAt_mono h v hp.1, closedAt_mono (by omega) b hp.2⟩
  | .loopBits xs init step, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨closedAt_mono h xs hp.1.1, closedAt_mono h init hp.1.2⟩,
        closedAt_mono (by omega) step hp.2⟩
  | .oracleQuery e, hp => closedAt_mono h e hp
  | .simProg c a t b, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp ⊢
      exact ⟨⟨⟨closedAt_mono h c hp.1.1.1, closedAt_mono h a hp.1.1.2⟩,
        closedAt_mono h t hp.1.2⟩, closedAt_mono h b hp.2⟩

/-- Maximum word length in an evaluation environment. -/
def envMaxLen : List Word → Nat
  | [] => 0
  | w :: ws => max w.length (envMaxLen ws)

/-- Lookup in an environment is bounded by `envMaxLen`. -/
theorem env_getD_length_le :
    ∀ (env : List Word) (i : Nat), (env.getD i []).length ≤ envMaxLen env
  | [], _ => by simp [envMaxLen]
  | _ :: _, 0 => by simp [envMaxLen]
  | _ :: ws, i + 1 => by
      simp only [List.getD_cons_succ, envMaxLen]
      exact (env_getD_length_le ws i).trans (Nat.le_max_right _ _)

mutual
  /-- Step-counted, bit-charged clocked oracle evaluator for `WordProg`. -/
  def evalProg (O : Lang) (p : WordProg) (env : List Word) (fuel : Nat) :
      Option (Word × Nat × List Word) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match p with
        | .var i =>
            if 1 ≤ fuel + 1 then some (env.getD i [], 1, []) else none
        | .const w =>
            let s := w.length + 1
            if s ≤ fuel + 1 then some (w, s, []) else none
        | .unary op e =>
            match evalProg O e env fuel with
            | none => none
            | some (u, s₁, qs₁) =>
                let s := s₁ + unaryCost u + 1
                if s ≤ fuel + 1 then some (evalUnary op u, s, qs₁) else none
        | .binary op e₁ e₂ =>
            match evalProg O e₁ env fuel with
            | none => none
            | some (u, s₁, qs₁) =>
                match evalProg O e₂ env (fuel - s₁) with
                | none => none
                | some (v, s₂, qs₂) =>
                    let s := s₁ + s₂ + binaryCost u v + 1
                    if s ≤ fuel + 1 then some (evalBin op u v, s, qs₁ ++ qs₂) else none
        | .ite c t f =>
            match evalProg O c env fuel with
            | none => none
            | some (vc, sc, qsc) =>
                match evalProg O (if wordToBool vc then t else f) env (fuel - sc) with
                | none => none
                | some (vb, sb, qsb) =>
                    let s := sc + sb + 1
                    if s ≤ fuel + 1 then some (vb, s, qsc ++ qsb) else none
        | .letE v b =>
            match evalProg O v env fuel with
            | none => none
            | some (vv, sv, qsv) =>
                match evalProg O b (vv :: env) (fuel - sv) with
                | none => none
                | some (vb, sb, qsb) =>
                    let s := sv + sb + 1
                    if s ≤ fuel + 1 then some (vb, s, qsv ++ qsb) else none
        | .loopBits xs init step =>
            match evalProg O xs env fuel with
            | none => none
            | some (vxs, sxs, qsxs) =>
                match evalProg O init env (fuel - sxs) with
                | none => none
                | some (vacc, sacc, qsacc) =>
                    match evalLoop O step env vxs vacc (fuel - sxs - sacc) with
                    | none => none
                    | some (vres, sl, qsl) =>
                        let s := sxs + sacc + sl + 1
                        if s ≤ fuel + 1 then some (vres, s, qsxs ++ qsacc ++ qsl) else none
        | .oracleQuery e =>
            match evalProg O e env fuel with
            | none => none
            | some (q, s₁, qs₁) =>
                let s := s₁ + q.length + 2
                if s ≤ fuel + 1 then some ([O q], s, qs₁ ++ [q]) else none
        | .simProg code arg tbl bud =>
            match evalProg O code env fuel with
            | none => none
            | some (vc, sc, qsc) =>
                match evalProg O arg env (fuel - sc) with
                | none => none
                | some (va, sa, qsa) =>
                    match evalProg O tbl env (fuel - sc - sa) with
                    | none => none
                    | some (vt, st, qst) =>
                        match evalProg O bud env (fuel - sc - sa - st) with
                        | none => none
                        | some (vb, sb, qsb) =>
                            if hs : sc + sa + st + sb + simCost vc va vt vb + 1 ≤ fuel + 1 then
                              have : vb.length < fuel + 1 := by
                                unfold simCost at hs; nlinarith
                              let out :=
                                match evalProg (tableOracle vt) (decodeProg vc) [va] vb.length with
                                | some (r, _, qsr) =>
                                    pairWord [true] (pairWord r (encodeWordList qsr))
                                | none => [false]
                              some (out, sc + sa + st + sb + simCost vc va vt vb + 1,
                                qsc ++ qsa ++ qst ++ qsb)
                            else none
  termination_by fuel

  /-- Bit-fold loop evaluator binding `rem := b :: bs` (var 0) and `acc` (var 1) in `step`. -/
  def evalLoop (O : Lang) (step : WordProg) (env : List Word) (rem acc : Word) (fuel : Nat) :
      Option (Word × Nat × List Word) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
        match rem with
        | [] => some (acc, 1, [])
        | b :: bs =>
            match evalProg O step ((b :: bs) :: acc :: env) fuel with
            | none => none
            | some (acc', s₁, qs₁) =>
                match evalLoop O step env bs acc' (fuel - s₁) with
                | none => none
                | some (res, s₂, qs₂) =>
                    let s := s₁ + s₂ + 1
                    if s ≤ fuel + 1 then some (res, s, qs₁ ++ qs₂) else none
  termination_by fuel
end

/-- Step count returned by `evalProg` is positive and at most `fuel`. -/
theorem evalProg_steps_bounds {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word}
    (h : evalProg O p env fuel = some (out, s, qs)) : 1 ≤ s ∧ s ≤ fuel := by
  cases fuel with
  | zero => simp [evalProg] at h
  | succ f =>
      cases p <;> simp only [evalProg] at h <;>
        repeat (split at h <;> try contradiction)
      all_goals (simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨_, rfl, _⟩; omega)

/-- Step count returned by `evalProg` is at most `fuel`. -/
theorem evalProg_steps_le {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word}
    (h : evalProg O p env fuel = some (out, s, qs)) : s ≤ fuel :=
  (evalProg_steps_bounds h).2

local macro "step_some " h:ident " : " e:term " at " hev:ident : tactic =>
  `(tactic| (
    rcases $h:ident : $e with _ | ⟨_, _, _⟩
    · rw [$h:ident] at $hev:ident; cases $hev:ident
    rw [$h:ident] at $hev:ident; dsimp only at $hev:ident))

local macro "step_some3 " u:ident s:ident qs:ident h:ident " : " e:term " at " hev:ident : tactic =>
  `(tactic| (
    rcases $h:ident : $e with _ | ⟨$u:ident, $s:ident, $qs:ident⟩
    · rw [$h:ident] at $hev:ident; cases $hev:ident
    rw [$h:ident] at $hev:ident; dsimp only at $hev:ident))

local macro "step_ite " hs:ident " at " hev:ident : tactic =>
  `(tactic| (split_ifs at $hev:ident with $hs:ident))

private theorem fuel_mono_aux :
    ∀ fuel : Nat,
      (∀ (O : Lang) (p : WordProg) (env : List Word) (f₂ : Nat) (res : Word × Nat × List Word),
        fuel ≤ f₂ → evalProg O p env fuel = some res → evalProg O p env f₂ = some res) ∧
      (∀ (O : Lang) (step : WordProg) (env : List Word) (rem acc : Word) (f₂ : Nat)
          (res : Word × Nat × List Word),
        fuel ≤ f₂ → evalLoop O step env rem acc fuel = some res →
          evalLoop O step env rem acc f₂ = some res) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O p env f₂ res hle hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f₁ =>
            cases f₂ with
            | zero => omega
            | succ g =>
                have ihP := fun k (hk : k < f₁ + 1) => (ih k hk).1
                have ihL := fun k (hk : k < f₁ + 1) => (ih k hk).2
                cases p with
                | var i =>
                    simp only [evalProg] at hev ⊢; step_ite hs at hev
                    split_ifs; exact hev; omega
                | const w =>
                    simp only [evalProg] at hev ⊢; step_ite hs at hev
                    split_ifs; exact hev; omega
                | unary op e =>
                    simp only [evalProg] at hev ⊢
                    step_some3 u s1 qs1 h1 : evalProg O e env f₁ at hev; step_ite hs at hev
                    rw [ihP f₁ (by omega) O e env g _ (by omega) h1]; dsimp only
                    split_ifs; exact hev; omega
                | binary op e₁ e₂ =>
                    simp only [evalProg] at hev ⊢
                    step_some3 u s1 qs1 h1 : evalProg O e₁ env f₁ at hev
                    step_some3 v s2 qs2 h2 : evalProg O e₂ env (f₁ - s1) at hev; step_ite hs at hev
                    rw [ihP f₁ (by omega) O e₁ env g _ (by omega) h1]; dsimp only
                    rw [ihP (f₁ - s1) (by omega) O e₂ env (g - s1) _ (by omega) h2]; dsimp only
                    split_ifs; exact hev; omega
                | ite c t f' =>
                    simp only [evalProg] at hev ⊢
                    step_some3 vc sc qsc h1 : evalProg O c env f₁ at hev
                    step_some3 vb sb qsb h2 : evalProg O _ env (f₁ - sc) at hev; step_ite hs at hev
                    rw [ihP f₁ (by omega) O c env g _ (by omega) h1]; dsimp only
                    rw [ihP (f₁ - sc) (by omega) O _ env (g - sc) _ (by omega) h2]; dsimp only
                    split_ifs; exact hev; omega
                | letE v b =>
                    simp only [evalProg] at hev ⊢
                    step_some3 vv sv qsv h1 : evalProg O v env f₁ at hev
                    step_some3 vb sb qsb h2 : evalProg O b (vv :: env) (f₁ - sv) at hev
                    step_ite hs at hev
                    rw [ihP f₁ (by omega) O v env g _ (by omega) h1]; dsimp only
                    rw [ihP (f₁ - sv) (by omega) O b (vv :: env) (g - sv) _ (by omega) h2]
                    dsimp only; split_ifs; exact hev; omega
                | loopBits xs init step =>
                    simp only [evalProg] at hev ⊢
                    step_some3 vxs sxs qsxs h1 : evalProg O xs env f₁ at hev
                    step_some3 vacc sacc qsacc h2 : evalProg O init env (f₁ - sxs) at hev
                    step_some3 vres sl qsl h3 :
                      evalLoop O step env vxs vacc (f₁ - sxs - sacc) at hev
                    step_ite hs at hev
                    rw [ihP f₁ (by omega) O xs env g _ (by omega) h1]; dsimp only
                    rw [ihP (f₁ - sxs) (by omega) O init env (g - sxs) _ (by omega) h2]; dsimp only
                    rw [ihL (f₁ - sxs - sacc) (by omega) O step env vxs vacc (g - sxs - sacc) _
                      (by omega) h3]
                    dsimp only; split_ifs; exact hev; omega
                | oracleQuery e =>
                    simp only [evalProg] at hev ⊢
                    step_some3 q0 s1 qs1 h1 : evalProg O e env f₁ at hev; step_ite hs at hev
                    rw [ihP f₁ (by omega) O e env g _ (by omega) h1]; dsimp only
                    split_ifs; exact hev; omega
                | simProg code arg tbl bud =>
                    simp only [evalProg] at hev ⊢
                    step_some3 vc sc qsc h1 : evalProg O code env f₁ at hev
                    step_some3 va sa qsa h2 : evalProg O arg env (f₁ - sc) at hev
                    step_some3 vt st qst h3 : evalProg O tbl env (f₁ - sc - sa) at hev
                    step_some3 vb sb qsb h4 : evalProg O bud env (f₁ - sc - sa - st) at hev
                    step_ite hs at hev
                    rw [ihP f₁ (by omega) O code env g _ (by omega) h1]; dsimp only
                    rw [ihP (f₁ - sc) (by omega) O arg env (g - sc) _ (by omega) h2]; dsimp only
                    rw [ihP (f₁ - sc - sa) (by omega) O tbl env (g - sc - sa) _ (by omega) h3]
                    dsimp only
                    rw [ihP (f₁ - sc - sa - st) (by omega) O bud env (g - sc - sa - st) _
                      (by omega) h4]
                    dsimp only; split_ifs; exact hev; omega
      · intro O step env rem acc f₂ res hle hev
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f₁ =>
            cases f₂ with
            | zero => omega
            | succ g =>
                have ihP := fun k (hk : k < f₁ + 1) => (ih k hk).1
                have ihL := fun k (hk : k < f₁ + 1) => (ih k hk).2
                cases rem with
                | nil => simpa [evalLoop] using hev
                | cons b bs =>
                    simp only [evalLoop] at hev ⊢
                    step_some3 acc' s1 qs1 h1 : evalProg O step ((b :: bs) :: acc :: env) f₁ at hev
                    step_some3 res' s2 qs2 h2 : evalLoop O step env bs acc' (f₁ - s1) at hev
                    step_ite hs at hev
                    rw [ihP f₁ (by omega) O step _ g _ (by omega) h1]; dsimp only
                    rw [ihL (f₁ - s1) (by omega) O step env bs acc' (g - s1) _ (by omega) h2]
                    dsimp only; split_ifs; exact hev; omega

/-- Fuel monotonicity of `evalProg`: increasing fuel preserves any completed result. -/
theorem evalProg_fuel_mono {O : Lang} {p : WordProg} {env : List Word} {f₁ f₂ : Nat}
    {res : Word × Nat × List Word} (hle : f₁ ≤ f₂) (h : evalProg O p env f₁ = some res) :
    evalProg O p env f₂ = some res :=
  (fuel_mono_aux f₁).1 O p env f₂ res hle h

/-- Fuel monotonicity of `evalLoop`. -/
theorem evalLoop_fuel_mono {O : Lang} {step : WordProg} {env : List Word} {rem acc : Word}
    {f₁ f₂ : Nat} {res : Word × Nat × List Word} (hle : f₁ ≤ f₂)
    (h : evalLoop O step env rem acc f₁ = some res) :
    evalLoop O step env rem acc f₂ = some res :=
  (fuel_mono_aux f₁).2 O step env rem acc f₂ res hle h

/-- Determinism of `evalProg` across different fuel budgets. -/
theorem evalProg_det {O : Lang} {p : WordProg} {env : List Word} {f₁ f₂ : Nat}
    {r₁ r₂ : Word × Nat × List Word}
    (h₁ : evalProg O p env f₁ = some r₁) (h₂ : evalProg O p env f₂ = some r₂) : r₁ = r₂ := by
  rcases Nat.le_total f₁ f₂ with hle | hle
  · have h₁' := evalProg_fuel_mono hle h₁; rw [h₁'] at h₂; exact Option.some.inj h₂
  · have h₂' := evalProg_fuel_mono hle h₂; rw [h₂'] at h₁; exact (Option.some.inj h₁).symm

private theorem length_and_query_aux :
    ∀ fuel : Nat,
      (∀ (O : Lang) (p : WordProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        evalProg O p env fuel = some (out, s, qs) →
          out.length ≤ envMaxLen env + s ∧
          qs.length ≤ s ∧
          ∀ q ∈ qs, q.length ≤ envMaxLen env + s) ∧
      (∀ (O : Lang) (step : WordProg) (env : List Word) (rem acc out : Word)
          (s : Nat) (qs : List Word),
        evalLoop O step env rem acc fuel = some (out, s, qs) →
          out.length ≤ max (max rem.length acc.length) (envMaxLen env) + s ∧
          qs.length ≤ s ∧
          ∀ q ∈ qs, q.length ≤ max (max rem.length acc.length) (envMaxLen env) + s) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O p env out s qs hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases p with
            | var i =>
                simp only [evalProg] at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨by have := env_getD_length_le env i; omega, by simp, by simp⟩
            | const w =>
                simp only [evalProg] at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, by simp, by simp⟩
            | unary op e =>
                simp only [evalProg] at hev
                step_some3 u s1 qs1 h1 : evalProg O e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨_, hq1, hql1⟩ := ihP f (by omega) O e env u s1 qs1 h1
                have hu := evalUnary_length_le op u
                exact ⟨by unfold unaryCost; omega, by omega,
                  fun q hq => by have := hql1 q hq; omega⟩
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev
                step_some3 u s1 qs1 h1 : evalProg O e₁ env f at hev
                step_some3 v s2 qs2 h2 : evalProg O e₂ env (f - s1) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨_, hq1, hql1⟩ := ihP f (by omega) O e₁ env u s1 qs1 h1
                have ⟨_, hq2, hql2⟩ := ihP (f - s1) (by omega) O e₂ env v s2 qs2 h2
                have huv := evalBin_length_le op u v
                refine ⟨by unfold binaryCost; omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq | hq
                · have := hql1 q hq; omega
                · have := hql2 q hq; omega
            | ite c t f' =>
                simp only [evalProg] at hev
                step_some h1 : evalProg O c env f at hev
                step_some h2 : evalProg O _ env (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨_, hq1, hql1⟩ := ihP f (by omega) O c env _ _ _ h1
                have ⟨ho2, hq2, hql2⟩ := ihP _ (by omega) O _ env _ _ _ h2
                refine ⟨by omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq | hq
                · have := hql1 q hq; omega
                · have := hql2 q hq; omega
            | letE v b =>
                simp only [evalProg] at hev
                step_some3 vv sv qsv h1 : evalProg O v env f at hev
                step_some3 vb sb qsb h2 : evalProg O b (vv :: env) (f - sv) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨ho1, hq1, hql1⟩ := ihP f (by omega) O v env vv sv qsv h1
                have ⟨ho2, hq2, hql2⟩ := ihP (f - sv) (by omega) O b (vv :: env) vb sb qsb h2
                have hmax : envMaxLen (vv :: env) ≤ envMaxLen env + sv := by
                  simp only [envMaxLen]; omega
                refine ⟨by omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq | hq
                · have := hql1 q hq; omega
                · have := hql2 q hq; omega
            | loopBits xs init step =>
                simp only [evalProg] at hev
                step_some h1 : evalProg O xs env f at hev
                step_some h2 : evalProg O init env (f - _) at hev
                step_some h3 : evalLoop O step env _ _ (f - _ - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨ho1, hq1, hql1⟩ := ihP f (by omega) O xs env _ _ _ h1
                have ⟨ho2, hq2, hql2⟩ := ihP _ (by omega) O init env _ _ _ h2
                have ⟨ho3, hq3, hql3⟩ := ihL _ (by omega) O step env _ _ _ _ _ h3
                refine ⟨by omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq12 | hq3'
                · rcases List.mem_append.mp hq12 with hq1' | hq2'
                  · have := hql1 q hq1'; omega
                  · have := hql2 q hq2'; omega
                · have := hql3 q hq3'; omega
            | oracleQuery e =>
                simp only [evalProg] at hev
                step_some h1 : evalProg O e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨ho1, hq1, hql1⟩ := ihP f (by omega) O e env _ _ _ h1
                refine ⟨by simp; omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq | hq
                · have := hql1 q hq; omega
                · simp only [List.mem_singleton] at hq; subst hq; omega
            | simProg code arg tbl bud =>
                simp only [evalProg] at hev
                step_some3 vc sc qsc h1 : evalProg O code env f at hev
                step_some3 va sa qsa h2 : evalProg O arg env (f - sc) at hev
                step_some3 vt st qst h3 : evalProg O tbl env (f - sc - sa) at hev
                step_some3 vb sb qsb h4 : evalProg O bud env (f - sc - sa - st) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨_, hq1, hql1⟩ := ihP f (by omega) O code env vc sc qsc h1
                have ⟨_, hq2, hql2⟩ := ihP (f - sc) (by omega) O arg env va sa qsa h2
                have ⟨_, hq3, hql3⟩ := ihP (f - sc - sa) (by omega) O tbl env vt st qst h3
                have ⟨_, hq4, hql4⟩ := ihP (f - sc - sa - st) (by omega) O bud env vb sb qsb h4
                have hlenOut :
                    (match evalProg (tableOracle vt) (decodeProg vc) [va] vb.length with
                      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
                      | none => [false]).length ≤ simCost vc va vt vb := by
                  cases hsim : evalProg (tableOracle vt) (decodeProg vc) [va] vb.length with
                  | none => simp [simCost]
                  | some rsim =>
                      rcases rsim with ⟨r, sr, qsr⟩
                      have hsr := evalProg_steps_le hsim
                      have hvb_lt : vb.length < f + 1 := by unfold simCost at hs; nlinarith
                      have ⟨hrlen, hqsr_len, hqsr_elem⟩ :=
                        ihP vb.length hvb_lt (tableOracle vt) (decodeProg vc) [va] r sr qsr hsim
                      have henv1 : envMaxLen [va] = va.length := by simp [envMaxLen]
                      rw [henv1] at hrlen hqsr_elem
                      have henc := encodeWordList_length_le (va.length + vb.length) qsr
                        (fun q hq => (hqsr_elem q hq).trans (by omega))
                      have hmul : qsr.length * (2 * (va.length + vb.length) + 2) ≤
                          vb.length * (2 * (va.length + vb.length) + 2) :=
                        Nat.mul_le_mul_right _ (hqsr_len.trans hsr)
                      simp only [pairWord_length, List.length_singleton, simCost]; nlinarith
                refine ⟨by omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq123 | hq4'
                · rcases List.mem_append.mp hq123 with hq12 | hq3'
                  · rcases List.mem_append.mp hq12 with hq1' | hq2'
                    · have := hql1 q hq1'; omega
                    · have := hql2 q hq2'; omega
                  · have := hql3 q hq3'; omega
                · have := hql4 q hq4'; omega
      · intro O step env rem acc out s qs hev
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases rem with
            | nil =>
                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨by omega, by simp, by simp⟩
            | cons b bs =>
                simp only [evalLoop] at hev
                step_some3 acc' s1 qs1 h1 : evalProg O step ((b :: bs) :: acc :: env) f at hev
                step_some3 res s2 qs2 h2 : evalLoop O step env bs acc' (f - s1) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                have ⟨ho1, hq1, hql1⟩ := ihP f (by omega) O step ((b :: bs) :: acc :: env) acc' s1 qs1 h1
                have ⟨ho2, hq2, hql2⟩ := ihL (f - s1) (by omega) O step env bs acc' res s2 qs2 h2
                have hmax1 : envMaxLen ((b :: bs) :: acc :: env) =
                    max (max (b :: bs).length acc.length) (envMaxLen env) := by
                  simp [envMaxLen, Nat.max_assoc]
                rw [hmax1] at ho1 hql1
                have hmax2 : max (max bs.length acc'.length) (envMaxLen env) ≤
                    max (max (b :: bs).length acc.length) (envMaxLen env) + s1 := by
                  simp only [List.length_cons] at ho1 ⊢; omega
                refine ⟨by omega, by simp; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq | hq
                · have := hql1 q hq; omega
                · have := hql2 q hq; omega

/-- Output length bound of `evalProg`. -/
theorem evalProg_length_le {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word} (h : evalProg O p env fuel = some (out, s, qs)) :
    out.length ≤ envMaxLen env + s :=
  ((length_and_query_aux fuel).1 O p env out s qs h).1

/-- Number of oracle queries made by `evalProg` is at most its step count `s`. -/
theorem evalProg_queries_len_le {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word} (h : evalProg O p env fuel = some (out, s, qs)) :
    qs.length ≤ s :=
  ((length_and_query_aux fuel).1 O p env out s qs h).2.1

/-- Every query asked by `evalProg` has length at most `envMaxLen env + s`. -/
theorem evalProg_query_length_le {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word} (h : evalProg O p env fuel = some (out, s, qs)) :
    ∀ q ∈ qs, q.length ≤ envMaxLen env + s :=
  ((length_and_query_aux fuel).1 O p env out s qs h).2.2

private theorem oracle_ext_aux :
    ∀ fuel : Nat,
      (∀ (O₁ O₂ : Lang) (p : WordProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        evalProg O₁ p env fuel = some (out, s, qs) →
        (∀ q ∈ qs, O₁ q = O₂ q) →
        evalProg O₂ p env fuel = some (out, s, qs)) ∧
      (∀ (O₁ O₂ : Lang) (step : WordProg) (env : List Word) (rem acc out : Word)
          (s : Nat) (qs : List Word),
        evalLoop O₁ step env rem acc fuel = some (out, s, qs) →
        (∀ q ∈ qs, O₁ q = O₂ q) →
        evalLoop O₂ step env rem acc fuel = some (out, s, qs)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O₁ O₂ p env out s qs hev hEq
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases p with
            | var _ | const _ => simpa [evalProg] using hev
            | unary op e =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ e env _ _ _ h1 hEq]; simp only [hs, ↓reduceIte]
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ e₁ env f at hev
                step_some h2 : evalProg O₁ e₂ env (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ e₁ env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ hq)),
                  ihP _ (by omega) O₁ O₂ e₂ env _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceIte]
            | ite c t f' =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ c env f at hev
                step_some h2 : evalProg O₁ _ env (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ c env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ hq)),
                  ihP _ (by omega) O₁ O₂ _ env _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceIte]
            | letE v b =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ v env f at hev
                step_some h2 : evalProg O₁ b _ (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ v env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ hq)),
                  ihP _ (by omega) O₁ O₂ b _ _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceIte]
            | loopBits xs init step =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ xs env f at hev
                step_some h2 : evalProg O₁ init env (f - _) at hev
                step_some h3 : evalLoop O₁ step env _ _ (f - _ - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ xs env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ (List.mem_append_left _ hq))),
                  ihP _ (by omega) O₁ O₂ init env _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_left _ (List.mem_append_right _ hq))),
                  ihL _ (by omega) O₁ O₂ step env _ _ _ _ _ h3
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceIte]
            | oracleQuery e =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ e env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ hq)),
                  hEq _ (List.mem_append_right _ (List.mem_singleton_self _))]
                simp only [hs, ↓reduceIte]
            | simProg code arg tbl bud =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O₁ code env f at hev
                step_some h2 : evalProg O₁ arg env (f - _) at hev
                step_some h3 : evalProg O₁ tbl env (f - _ - _) at hev
                step_some h4 : evalProg O₁ bud env (f - _ - _ - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ code env _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_left _ hq)))),
                  ihP _ (by omega) O₁ O₂ arg env _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_left _
                      (List.mem_append_left _ (List.mem_append_right _ hq)))),
                  ihP _ (by omega) O₁ O₂ tbl env _ _ _ h3
                    (fun q hq => hEq q (List.mem_append_left _ (List.mem_append_right _ hq))),
                  ihP _ (by omega) O₁ O₂ bud env _ _ _ h4
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceDIte]
      · intro O₁ O₂ step env rem acc out s qs hev hEq
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases rem with
            | nil => simpa [evalLoop] using hev
            | cons b bs =>
                simp only [evalLoop] at hev ⊢
                step_some h1 : evalProg O₁ step ((b :: bs) :: acc :: env) f at hev
                step_some h2 : evalLoop O₁ step env bs _ (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                simp only [ihP f (by omega) O₁ O₂ step _ _ _ _ h1
                    (fun q hq => hEq q (List.mem_append_left _ hq)),
                  ihL _ (by omega) O₁ O₂ step env bs _ _ _ _ h2
                    (fun q hq => hEq q (List.mem_append_right _ hq))]
                simp only [hs, ↓reduceIte]

/-- Queried-set oracle extensionality for `evalProg`. -/
theorem evalProg_oracle_ext {O₁ O₂ : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word}
    (h : evalProg O₁ p env fuel = some (out, s, qs)) (hEq : ∀ q ∈ qs, O₁ q = O₂ q) :
    evalProg O₂ p env fuel = some (out, s, qs) :=
  (oracle_ext_aux fuel).1 O₁ O₂ p env out s qs h hEq

private theorem oracleFree_queries_aux :
    ∀ fuel : Nat,
      (∀ (O : Lang) (p : WordProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        oracleFree p = true → evalProg O p env fuel = some (out, s, qs) → qs = []) ∧
      (∀ (O : Lang) (step : WordProg) (env : List Word) (rem acc out : Word)
          (s : Nat) (qs : List Word),
        oracleFree step = true → evalLoop O step env rem acc fuel = some (out, s, qs) → qs = []) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O p env out s qs hof hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases p with
            | var _ | const _ =>
                simp only [evalProg] at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; exact hev.2.2.symm
            | unary op e =>
                simp only [evalProg] at hev
                step_some h1 : evalProg O e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                exact ihP f (by omega) O e env _ _ _ hof h1
            | binary op e₁ e₂ =>
                simp only [oracleFree, Bool.and_eq_true] at hof; simp only [evalProg] at hev
                step_some h1 : evalProg O e₁ env f at hev
                step_some h2 : evalProg O e₂ env (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                simp only [ihP f (by omega) O e₁ env _ _ _ hof.1 h1,
                  ihP _ (by omega) O e₂ env _ _ _ hof.2 h2]; rfl
            | ite c t f' =>
                simp only [oracleFree, Bool.and_eq_true] at hof; simp only [evalProg] at hev
                step_some3 vc sc qsc h1 : evalProg O c env f at hev
                step_some3 vb sb qsb h2 : evalProg O _ env (f - sc) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                have hof2 : oracleFree (if wordToBool vc then t else f') = true := by
                  split_ifs <;> [exact hof.1.2; exact hof.2]
                simp only [ihP f (by omega) O c env vc sc qsc hof.1.1 h1,
                  ihP (f - sc) (by omega) O _ env vb sb qsb hof2 h2]; rfl
            | letE v b =>
                simp only [oracleFree, Bool.and_eq_true] at hof; simp only [evalProg] at hev
                step_some h1 : evalProg O v env f at hev
                step_some h2 : evalProg O b _ (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                simp only [ihP f (by omega) O v env _ _ _ hof.1 h1,
                  ihP _ (by omega) O b _ _ _ _ hof.2 h2]; rfl
            | loopBits xs init step =>
                simp only [oracleFree, Bool.and_eq_true] at hof; simp only [evalProg] at hev
                step_some h1 : evalProg O xs env f at hev
                step_some h2 : evalProg O init env (f - _) at hev
                step_some h3 : evalLoop O step env _ _ (f - _ - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                simp only [ihP f (by omega) O xs env _ _ _ hof.1.1 h1,
                  ihP _ (by omega) O init env _ _ _ hof.1.2 h2,
                  ihL _ (by omega) O step env _ _ _ _ _ hof.2 h3]; rfl
            | oracleQuery _ => simp [oracleFree] at hof
            | simProg code arg tbl bud =>
                simp only [oracleFree, Bool.and_eq_true] at hof; simp only [evalProg] at hev
                step_some h1 : evalProg O code env f at hev
                step_some h2 : evalProg O arg env (f - _) at hev
                step_some h3 : evalProg O tbl env (f - _ - _) at hev
                step_some h4 : evalProg O bud env (f - _ - _ - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                simp only [ihP f (by omega) O code env _ _ _ hof.1.1.1 h1,
                  ihP _ (by omega) O arg env _ _ _ hof.1.1.2 h2,
                  ihP _ (by omega) O tbl env _ _ _ hof.1.2 h3,
                  ihP _ (by omega) O bud env _ _ _ hof.2 h4]; rfl
      · intro O step env rem acc out s qs hof hev
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases rem with
            | nil =>
                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev; exact hev.2.2.symm
            | cons b bs =>
                simp only [evalLoop] at hev
                step_some h1 : evalProg O step ((b :: bs) :: acc :: env) f at hev
                step_some h2 : evalLoop O step env bs _ (f - _) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨_, _, rfl⟩
                simp only [ihP f (by omega) O step _ _ _ _ hof h1,
                  ihL _ (by omega) O step env bs _ _ _ _ hof h2]; rfl

/-- An oracle-free program makes zero oracle queries. -/
theorem evalProg_oracleFree_queries {O : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word}
    (hof : oracleFree p = true) (h : evalProg O p env fuel = some (out, s, qs)) : qs = [] :=
  (oracleFree_queries_aux fuel).1 O p env out s qs hof h

/-- An oracle-free program evaluates identically under every oracle. -/
theorem evalProg_oracle_irrel {O₁ O₂ : Lang} {p : WordProg} {env : List Word} {fuel : Nat}
    {out : Word} {s : Nat} {qs : List Word}
    (hof : oracleFree p = true) (h : evalProg O₁ p env fuel = some (out, s, qs)) :
    evalProg O₂ p env fuel = some (out, s, qs) := by
  have hqs := evalProg_oracleFree_queries hof h; subst hqs
  exact evalProg_oracle_ext h (by simp)

private theorem env_prefix_aux :
    ∀ fuel : Nat,
      (∀ (O : Lang) (p : WordProg) (env₁ env₂ : List Word) (d : Nat) (res : Word × Nat × List Word),
        closedAt d p = true →
        (∀ i < d, env₁.getD i [] = env₂.getD i []) →
        evalProg O p env₁ fuel = some res → evalProg O p env₂ fuel = some res) ∧
      (∀ (O : Lang) (step : WordProg) (env₁ env₂ : List Word) (d : Nat) (rem acc : Word)
          (res : Word × Nat × List Word),
        closedAt (d + 2) step = true →
        (∀ i < d, env₁.getD i [] = env₂.getD i []) →
        evalLoop O step env₁ rem acc fuel = some res →
          evalLoop O step env₂ rem acc fuel = some res) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro O p env₁ env₂ d res hcl hEnv hev
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases p with
            | var i =>
                simp only [closedAt, decide_eq_true_eq] at hcl
                simp only [evalProg] at hev ⊢; rw [← hEnv i hcl]; exact hev
            | const _ => simpa [evalProg] using hev
            | unary op e =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O e env₁ f at hev; step_ite hs at hev
                simp only [ihP f (by omega) O e env₁ env₂ d _ hcl hEnv h1]
                simp only [hs, ↓reduceIte]; exact hev
            | binary op e₁ e₂ =>
                simp only [closedAt, Bool.and_eq_true] at hcl; simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O e₁ env₁ f at hev
                step_some h2 : evalProg O e₂ env₁ (f - _) at hev; step_ite hs at hev
                simp only [ihP f (by omega) O e₁ env₁ env₂ d _ hcl.1 hEnv h1,
                  ihP _ (by omega) O e₂ env₁ env₂ d _ hcl.2 hEnv h2]
                simp only [hs, ↓reduceIte]; exact hev
            | ite c t f' =>
                simp only [closedAt, Bool.and_eq_true] at hcl; simp only [evalProg] at hev ⊢
                step_some3 vc sc qsc h1 : evalProg O c env₁ f at hev
                step_some3 vb sb qsb h2 : evalProg O _ env₁ (f - sc) at hev; step_ite hs at hev
                have hcl2 : closedAt d (if wordToBool vc then t else f') = true := by
                  split_ifs <;> [exact hcl.1.2; exact hcl.2]
                simp only [ihP f (by omega) O c env₁ env₂ d _ hcl.1.1 hEnv h1,
                  ihP (f - sc) (by omega) O _ env₁ env₂ d _ hcl2 hEnv h2]
                simp only [hs, ↓reduceIte]; exact hev
            | letE v b =>
                simp only [closedAt, Bool.and_eq_true] at hcl; simp only [evalProg] at hev ⊢
                step_some3 vv sv qsv h1 : evalProg O v env₁ f at hev
                step_some3 vb sb qsb h2 : evalProg O b (vv :: env₁) (f - sv) at hev
                step_ite hs at hev
                have hEnv' : ∀ i < d + 1, (vv :: env₁).getD i [] = (vv :: env₂).getD i [] := by
                  intro i hi; cases i with | zero => rfl | succ j => exact hEnv j (by omega)
                simp only [ihP f (by omega) O v env₁ env₂ d _ hcl.1 hEnv h1,
                  ihP (f - sv) (by omega) O b (vv :: env₁) (vv :: env₂) (d + 1) _ hcl.2 hEnv' h2]
                simp only [hs, ↓reduceIte]; exact hev
            | loopBits xs init step =>
                simp only [closedAt, Bool.and_eq_true] at hcl; simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O xs env₁ f at hev
                step_some h2 : evalProg O init env₁ (f - _) at hev
                step_some h3 : evalLoop O step env₁ _ _ (f - _ - _) at hev; step_ite hs at hev
                simp only [ihP f (by omega) O xs env₁ env₂ d _ hcl.1.1 hEnv h1,
                  ihP _ (by omega) O init env₁ env₂ d _ hcl.1.2 hEnv h2,
                  ihL _ (by omega) O step env₁ env₂ d _ _ _ hcl.2 hEnv h3]
                simp only [hs, ↓reduceIte]; exact hev
            | oracleQuery e =>
                simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O e env₁ f at hev; step_ite hs at hev
                simp only [ihP f (by omega) O e env₁ env₂ d _ hcl hEnv h1]
                simp only [hs, ↓reduceIte]; exact hev
            | simProg code arg tbl bud =>
                simp only [closedAt, Bool.and_eq_true] at hcl; simp only [evalProg] at hev ⊢
                step_some h1 : evalProg O code env₁ f at hev
                step_some h2 : evalProg O arg env₁ (f - _) at hev
                step_some h3 : evalProg O tbl env₁ (f - _ - _) at hev
                step_some h4 : evalProg O bud env₁ (f - _ - _ - _) at hev; step_ite hs at hev
                simp only [ihP f (by omega) O code env₁ env₂ d _ hcl.1.1.1 hEnv h1,
                  ihP _ (by omega) O arg env₁ env₂ d _ hcl.1.1.2 hEnv h2,
                  ihP _ (by omega) O tbl env₁ env₂ d _ hcl.1.2 hEnv h3,
                  ihP _ (by omega) O bud env₁ env₂ d _ hcl.2 hEnv h4]
                simp only [hs, ↓reduceDIte]; exact hev
      · intro O step env₁ env₂ d rem acc res hcl hEnv hev
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases rem with
            | nil => simpa [evalLoop] using hev
            | cons b bs =>
                simp only [evalLoop] at hev ⊢
                step_some h1 : evalProg O step ((b :: bs) :: acc :: env₁) f at hev
                step_some h2 : evalLoop O step env₁ bs _ (f - _) at hev; step_ite hs at hev
                have hEnv' : ∀ i < d + 2,
                    ((b :: bs) :: acc :: env₁).getD i [] =
                      ((b :: bs) :: acc :: env₂).getD i [] := by
                  intro i hi; cases i with
                  | zero => rfl
                  | succ j => cases j with | zero => rfl | succ k => exact hEnv k (by omega)
                simp only [ihP f (by omega) O step _ _ (d + 2) _ hcl hEnv' h1,
                  ihL _ (by omega) O step env₁ env₂ d bs _ _ hcl hEnv h2]
                simp only [hs, ↓reduceIte]; exact hev

/-- Closedness at depth `d` implies evaluation depends only on the first `d` environment slots. -/
theorem evalProg_env_prefix {O : Lang} {p : WordProg} {env₁ env₂ : List Word} {d fuel : Nat}
    {res : Word × Nat × List Word} (hcl : closedAt d p = true)
    (hEnv : ∀ i < d, env₁.getD i [] = env₂.getD i [])
    (h : evalProg O p env₁ fuel = some res) : evalProg O p env₂ fuel = some res :=
  (env_prefix_aux fuel).1 O p env₁ env₂ d res hcl hEnv h

/-- Syntactically replace every `oracleQuery e` in `p` with `letE e qBody` (`qBody` closed at 1). -/
def inlineOracle (qBody : WordProg) : WordProg → WordProg
  | .var i => .var i
  | .const w => .const w
  | .unary op e => .unary op (inlineOracle qBody e)
  | .binary op e₁ e₂ => .binary op (inlineOracle qBody e₁) (inlineOracle qBody e₂)
  | .ite c t f => .ite (inlineOracle qBody c) (inlineOracle qBody t) (inlineOracle qBody f)
  | .letE v b => .letE (inlineOracle qBody v) (inlineOracle qBody b)
  | .loopBits xs init step =>
      .loopBits (inlineOracle qBody xs) (inlineOracle qBody init) (inlineOracle qBody step)
  | .oracleQuery e => .letE (inlineOracle qBody e) qBody
  | .simProg c a t b =>
      .simProg (inlineOracle qBody c) (inlineOracle qBody a)
        (inlineOracle qBody t) (inlineOracle qBody b)

/-- If `qBody` is oracle-free, then `inlineOracle qBody p` is oracle-free. -/
theorem oracleFree_inlineOracle {qBody : WordProg} (hofQ : oracleFree qBody = true) :
    ∀ p : WordProg, oracleFree (inlineOracle qBody p) = true
  | .var _ | .const _ => rfl
  | .unary _ e => oracleFree_inlineOracle hofQ e
  | .binary _ e₁ e₂ => by
      simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ e₁,
        oracleFree_inlineOracle hofQ e₂]
  | .ite c t f => by
      simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ c,
        oracleFree_inlineOracle hofQ t, oracleFree_inlineOracle hofQ f]
  | .letE v b => by
      simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ v,
        oracleFree_inlineOracle hofQ b]
  | .loopBits xs init step => by
      simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ xs,
        oracleFree_inlineOracle hofQ init, oracleFree_inlineOracle hofQ step]
  | .oracleQuery e => by simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ e, hofQ]
  | .simProg c a t b => by
      simp [inlineOracle, oracleFree, oracleFree_inlineOracle hofQ c,
        oracleFree_inlineOracle hofQ a, oracleFree_inlineOracle hofQ t,
        oracleFree_inlineOracle hofQ b]

/-- `inlineOracle qBody` preserves `closedAt d` whenever `qBody` is closed at depth 1. -/
theorem closedAt_inlineOracle {qBody : WordProg} (hclQ : closedAt 1 qBody = true) :
    ∀ (d : Nat) (p : WordProg), closedAt d p = true → closedAt d (inlineOracle qBody p) = true
  | _, .var _, hp | _, .const _, hp => hp
  | d, .unary _ e, hp => closedAt_inlineOracle hclQ d e hp
  | d, .binary _ e₁ e₂, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d e₁ hp.1,
        closedAt_inlineOracle hclQ d e₂ hp.2]
  | d, .ite c t f, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d c hp.1.1,
        closedAt_inlineOracle hclQ d t hp.1.2, closedAt_inlineOracle hclQ d f hp.2]
  | d, .letE v b, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d v hp.1,
        closedAt_inlineOracle hclQ (d + 1) b hp.2]
  | d, .loopBits xs init step, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d xs hp.1.1,
        closedAt_inlineOracle hclQ d init hp.1.2, closedAt_inlineOracle hclQ (d + 2) step hp.2]
  | d, .oracleQuery e, hp => by
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d e hp,
        closedAt_mono (by omega : 1 ≤ d + 1) qBody hclQ]
  | d, .simProg c a t b, hp => by
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracle, closedAt, closedAt_inlineOracle hclQ d c hp.1.1.1,
        closedAt_inlineOracle hclQ d a hp.1.1.2, closedAt_inlineOracle hclQ d t hp.1.2,
        closedAt_inlineOracle hclQ d b hp.2]

private theorem inlineOracle_aux {O₁ O₂ : Lang} {qBody : WordProg} {M Q : Nat}
    (hclQ : closedAt 1 qBody = true)
    (hQ : ∀ q : Word, q.length ≤ M →
      ∃ sq qsq, sq ≤ Q ∧ evalProg O₂ qBody [q] Q = some ([O₁ q], sq, qsq)) :
    ∀ fuel : Nat,
      (∀ (p : WordProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        evalProg O₁ p env fuel = some (out, s, qs) →
        (∀ q ∈ qs, q.length ≤ M) →
        ∃ s' qs', s' ≤ s * (Q + 2) ∧
          evalProg O₂ (inlineOracle qBody p) env (s * (Q + 2)) = some (out, s', qs')) ∧
      (∀ (step : WordProg) (env : List Word) (rem acc out : Word) (s : Nat) (qs : List Word),
        evalLoop O₁ step env rem acc fuel = some (out, s, qs) →
        (∀ q ∈ qs, q.length ≤ M) →
        ∃ s' qs', s' ≤ s * (Q + 2) ∧
          evalLoop O₂ (inlineOracle qBody step) env rem acc (s * (Q + 2)) =
            some (out, s', qs')) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | h fuel ih =>
      constructor
      · intro p env out s qs hev hqMax
        cases fuel with
        | zero => simp [evalProg] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases p with
            | var i =>
                simp only [evalProg] at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨1, [], by omega, ?_⟩
                have hT : 1 * (Q + 2) = (Q + 1) + 1 := by omega
                rw [hT, inlineOracle]; simp only [evalProg]; simp
            | const w =>
                simp only [evalProg] at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨w.length + 1, [], by nlinarith, ?_⟩
                have hT : (w.length + 1) * (Q + 2) = (w.length * (Q + 2) + Q + 1) + 1 := by ring
                rw [hT, inlineOracle]; simp only [evalProg]
                have hle : w.length + 1 ≤ (w.length * (Q + 2) + Q + 1) + 1 := by nlinarith
                simp only [hle, ↓reduceIte]
            | unary op e =>
                simp only [evalProg] at hev
                step_some3 u s1 qs1 h1 : evalProg O₁ e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) e env u s1 qs1 h1 hqMax
                set T1 := (s1 + unaryCost u) * (Q + 2) + Q + 1
                have hT : (s1 + unaryCost u + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : s1 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have htot : s1' + unaryCost u + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + unaryCost u + 1, qs1', by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, htot, ↓reduceIte]
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev
                step_some3 u s1 qs1 h1 : evalProg O₁ e₁ env f at hev
                step_some3 v s2 qs2 h2 : evalProg O₁ e₂ env (f - s1) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) e₁ env u s1 qs1 h1
                  (fun q hq => hqMax q (List.mem_append_left _ hq))
                obtain ⟨s2', qs2', hs2', hev2⟩ := ihP (f - s1) (by omega) e₂ env v s2 qs2 h2
                  (fun q hq => hqMax q (List.mem_append_right _ hq))
                set T1 := (s1 + s2 + binaryCost u v) * (Q + 2) + Q + 1
                have hT : (s1 + s2 + binaryCost u v + 1) * (Q + 2) = T1 + 1 := by
                  simp only [T1]; ring
                have h1le : s1 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + s2 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : s2 * (Q + 2) ≤ T1 - s1' := by omega
                have htot : s1' + s2' + binaryCost u v + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + binaryCost u v + 1, qs1' ++ qs2', by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono h2le hev2,
                  htot, ↓reduceIte]
            | ite c t f' =>
                simp only [evalProg] at hev
                step_some3 vc sc qsc h1 : evalProg O₁ c env f at hev
                step_some3 vb sb qsb h2 : evalProg O₁ _ env (f - sc) at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) c env vc sc qsc h1
                  (fun q hq => hqMax q (List.mem_append_left _ hq))
                obtain ⟨s2', qs2', hs2', hev2⟩ := ihP (f - sc) (by omega) _ env vb sb qsb h2
                  (fun q hq => hqMax q (List.mem_append_right _ hq))
                have hbr : inlineOracle qBody (if wordToBool vc then t else f') =
                    if wordToBool vc then inlineOracle qBody t else inlineOracle qBody f' := by
                  split_ifs <;> rfl
                rw [hbr] at hev2
                set T1 := (sc + sb) * (Q + 2) + Q + 1
                have hT : (sc + sb + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : sc * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + sb * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : sb * (Q + 2) ≤ T1 - s1' := by omega
                have htot : s1' + s2' + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + 1, qs1' ++ qs2', by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono h2le hev2,
                  htot, ↓reduceIte]
            | letE v b =>
                simp only [evalProg] at hev
                step_some3 vv sv qsv h1 : evalProg O₁ v env f at hev
                step_some3 vb sb qsb h2 : evalProg O₁ b (vv :: env) (f - sv) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) v env vv sv qsv h1
                  (fun q hq => hqMax q (List.mem_append_left _ hq))
                obtain ⟨s2', qs2', hs2', hev2⟩ :=
                  ihP (f - sv) (by omega) b (vv :: env) vb sb qsb h2
                    (fun q hq => hqMax q (List.mem_append_right _ hq))
                set T1 := (sv + sb) * (Q + 2) + Q + 1
                have hT : (sv + sb + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : sv * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + sb * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : sb * (Q + 2) ≤ T1 - s1' := by omega
                have htot : s1' + s2' + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + 1, qs1' ++ qs2', by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono h2le hev2,
                  htot, ↓reduceIte]
            | loopBits xs init step =>
                simp only [evalProg] at hev
                step_some3 vxs sxs qsxs h1 : evalProg O₁ xs env f at hev
                step_some3 vacc sacc qsacc h2 : evalProg O₁ init env (f - sxs) at hev
                step_some3 vres sl qsl h3 :
                  evalLoop O₁ step env vxs vacc (f - sxs - sacc) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) xs env vxs sxs qsxs h1
                  (fun q hq => hqMax q (List.mem_append_left _ (List.mem_append_left _ hq)))
                obtain ⟨s2', qs2', hs2', hev2⟩ := ihP (f - sxs) (by omega) init env vacc sacc qsacc h2
                  (fun q hq => hqMax q (List.mem_append_left _ (List.mem_append_right _ hq)))
                obtain ⟨s3', qs3', hs3', hev3⟩ :=
                  ihL (f - sxs - sacc) (by omega) step env vxs vacc vres sl qsl h3
                    (fun q hq => hqMax q (List.mem_append_right _ hq))
                set T1 := (sxs + sacc + sl) * (Q + 2) + Q + 1
                have hT : (sxs + sacc + sl + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : sxs * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + sacc * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : sacc * (Q + 2) ≤ T1 - s1' := by omega
                have h123 : s1' + s2' + sl * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h3le : sl * (Q + 2) ≤ T1 - s1' - s2' := by omega
                have htot : s1' + s2' + s3' + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + s3' + 1, qs1' ++ qs2' ++ qs3', by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono h2le hev2,
                  evalLoop_fuel_mono h3le hev3, htot, ↓reduceIte]
            | oracleQuery e =>
                simp only [evalProg] at hev
                step_some3 q0 s1 qs1 h1 : evalProg O₁ e env f at hev; step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) e env q0 s1 qs1 h1
                  (fun q hq => hqMax q (List.mem_append_left _ hq))
                obtain ⟨sq, qsq, hsq, hevQ⟩ :=
                  hQ q0 (hqMax q0 (List.mem_append_right _ (List.mem_singleton_self _)))
                have hevQenv : evalProg O₂ qBody (q0 :: env) Q = some ([O₁ q0], sq, qsq) :=
                  evalProg_env_prefix hclQ
                    (fun i hi => by rcases Nat.lt_one_iff.mp hi with rfl; rfl) hevQ
                set T1 := (s1 + q0.length + 1) * (Q + 2) + Q + 1
                have hT : (s1 + q0.length + 2) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : s1 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h1q : s1' + Q ≤ T1 := by simp only [T1]; nlinarith
                have hqle : Q ≤ T1 - s1' := by omega
                have htot : s1' + sq + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + sq + 1, qs1' ++ qsq, by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono hqle hevQenv,
                  htot, ↓reduceIte]
            | simProg code arg tbl bud =>
                simp only [evalProg] at hev
                step_some3 vc sc qsc h1 : evalProg O₁ code env f at hev
                step_some3 va sa qsa h2 : evalProg O₁ arg env (f - sc) at hev
                step_some3 vt st qst h3 : evalProg O₁ tbl env (f - sc - sa) at hev
                step_some3 vb sb qsb h4 : evalProg O₁ bud env (f - sc - sa - st) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ := ihP f (by omega) code env vc sc qsc h1
                  (fun q hq => hqMax q (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_left _ hq))))
                obtain ⟨s2', qs2', hs2', hev2⟩ := ihP (f - sc) (by omega) arg env va sa qsa h2
                  (fun q hq => hqMax q (List.mem_append_left _
                    (List.mem_append_left _ (List.mem_append_right _ hq))))
                obtain ⟨s3', qs3', hs3', hev3⟩ :=
                  ihP (f - sc - sa) (by omega) tbl env vt st qst h3
                    (fun q hq => hqMax q (List.mem_append_left _ (List.mem_append_right _ hq)))
                obtain ⟨s4', qs4', hs4', hev4⟩ :=
                  ihP (f - sc - sa - st) (by omega) bud env vb sb qsb h4
                    (fun q hq => hqMax q (List.mem_append_right _ hq))
                set C := simCost vc va vt vb
                set T1 := (sc + sa + st + sb + C) * (Q + 2) + Q + 1
                have hT : (sc + sa + st + sb + C + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : sc * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + sa * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : sa * (Q + 2) ≤ T1 - s1' := by omega
                have h123 : s1' + s2' + st * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h3le : st * (Q + 2) ≤ T1 - s1' - s2' := by omega
                have h1234 : s1' + s2' + s3' + sb * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h4le : sb * (Q + 2) ≤ T1 - s1' - s2' - s3' := by omega
                have htot : s1' + s2' + s3' + s4' + C + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + s3' + s4' + C + 1, qs1' ++ qs2' ++ qs3' ++ qs4',
                  by rw [hT]; exact htot, ?_⟩
                rw [hT, inlineOracle]
                simp only [evalProg, evalProg_fuel_mono h1le hev1, evalProg_fuel_mono h2le hev2,
                  evalProg_fuel_mono h3le hev3, evalProg_fuel_mono h4le hev4]
                split_ifs
                · rfl
                · omega
      · intro step env rem acc out s qs hev hqMax
        cases fuel with
        | zero => simp [evalLoop] at hev
        | succ f =>
            have ihP := fun k (hk : k < f + 1) => (ih k hk).1
            have ihL := fun k (hk : k < f + 1) => (ih k hk).2
            cases rem with
            | nil =>
                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨1, [], by omega, ?_⟩
                have hT : 1 * (Q + 2) = (Q + 1) + 1 := by omega
                rw [hT]; simp only [evalLoop]
            | cons b bs =>
                simp only [evalLoop] at hev
                step_some3 acc' s1 qs1 h1 : evalProg O₁ step ((b :: bs) :: acc :: env) f at hev
                step_some3 res s2 qs2 h2 : evalLoop O₁ step env bs acc' (f - s1) at hev
                step_ite hs at hev
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                obtain ⟨s1', qs1', hs1', hev1⟩ :=
                  ihP f (by omega) step ((b :: bs) :: acc :: env) acc' s1 qs1 h1
                    (fun q hq => hqMax q (List.mem_append_left _ hq))
                obtain ⟨s2', qs2', hs2', hev2⟩ :=
                  ihL (f - s1) (by omega) step env bs acc' res s2 qs2 h2
                    (fun q hq => hqMax q (List.mem_append_right _ hq))
                set T1 := (s1 + s2) * (Q + 2) + Q + 1
                have hT : (s1 + s2 + 1) * (Q + 2) = T1 + 1 := by simp only [T1]; ring
                have h1le : s1 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h12 : s1' + s2 * (Q + 2) ≤ T1 := by simp only [T1]; nlinarith
                have h2le : s2 * (Q + 2) ≤ T1 - s1' := by omega
                have htot : s1' + s2' + 1 ≤ T1 + 1 := by simp only [T1]; nlinarith
                refine ⟨s1' + s2' + 1, qs1' ++ qs2', by rw [hT]; exact htot, ?_⟩
                rw [hT]
                simp only [evalLoop, evalProg_fuel_mono h1le hev1, evalLoop_fuel_mono h2le hev2,
                  htot, ↓reduceIte]

/-- Soundness and step-bound theorem for syntactic oracle inlining `inlineOracle`. -/
theorem evalProg_inlineOracle {O₁ O₂ : Lang} {qBody p : WordProg} {env : List Word}
    {fuel M Q s : Nat} {out : Word} {qs : List Word}
    (hclQ : closedAt 1 qBody = true)
    (hQ : ∀ q : Word, q.length ≤ M →
      ∃ sq qsq, sq ≤ Q ∧ evalProg O₂ qBody [q] Q = some ([O₁ q], sq, qsq))
    (hev : evalProg O₁ p env fuel = some (out, s, qs))
    (hqMax : ∀ q ∈ qs, q.length ≤ M) :
    ∃ s' qs', s' ≤ s * (Q + 2) ∧
      evalProg O₂ (inlineOracle qBody p) env (s * (Q + 2)) = some (out, s', qs') :=
  (inlineOracle_aux hclQ hQ fuel).1 p env out s qs hev hqMax

/-! ## Section 3: Bounds, `PolyFn` Combinators, Complexity Classes & `universalNP` -/

/-- Monotone polynomial bound `(c + 1) * (n + 1) ^ (c + 1)`. -/
def polyBound (c n : Nat) : Nat := (c + 1) * (n + 1) ^ (c + 1)

/-- Monotone exponential bound `2 ^ ((c + 1) * (n + 1))`. -/
def expBound (c n : Nat) : Nat := 2 ^ ((c + 1) * (n + 1))

/-- `polyBound` is positive. -/
theorem polyBound_pos (c n : Nat) : 1 ≤ polyBound c n := by
  unfold polyBound; have := Nat.one_le_pow (c + 1) (n + 1) (by omega); nlinarith

/-- `n ≤ polyBound c n` for every `c` and `n`. -/
theorem le_polyBound (c n : Nat) : n ≤ polyBound c n := by
  unfold polyBound
  have h1 : n + 1 ≤ (n + 1) ^ (c + 1) := by
    calc n + 1 = (n + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (n + 1) ^ (c + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-- Any constant `K` is bounded by `polyBound K n`. -/
theorem const_le_polyBound (K n : Nat) : K ≤ polyBound K n := by
  unfold polyBound; have := Nat.one_le_pow (K + 1) (n + 1) (by omega); nlinarith

/-- `polyBound` is monotone in `n`. -/
theorem polyBound_mono_n (c : Nat) {m n : Nat} (h : m ≤ n) : polyBound c m ≤ polyBound c n :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

/-- `polyBound` is monotone in `c`. -/
theorem polyBound_mono_c {c₁ c₂ : Nat} (h : c₁ ≤ c₂) (n : Nat) :
    polyBound c₁ n ≤ polyBound c₂ n :=
  Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))

/-- Sum of two `polyBound`s is dominated by a single `polyBound`. -/
theorem polyBound_add_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ n + polyBound c₂ n ≤ polyBound c n := by
  refine ⟨c₁ + c₂ + 1, fun n => ?_⟩
  have h1 : (n + 1) ^ (c₁ + 1) ≤ (n + 1) ^ (c₁ + c₂ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 1) ^ (c₂ + 1) ≤ (n + 1) ^ (c₁ + c₂ + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  unfold polyBound; nlinarith

/-- Product of two `polyBound`s is dominated by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ n * polyBound c₂ n ≤ polyBound c n := by
  refine ⟨(c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 1, fun n => ?_⟩
  unfold polyBound
  have hpow : (n + 1) ^ (c₁ + 1) * (n + 1) ^ (c₂ + 1) = (n + 1) ^ (c₁ + c₂ + 2) := by
    rw [← Nat.pow_add]; ring_nf
  have hpow2 : (n + 1) ^ (c₁ + c₂ + 2) ≤ (n + 1) ^ ((c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 2) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  calc (c₁ + 1) * (n + 1) ^ (c₁ + 1) * ((c₂ + 1) * (n + 1) ^ (c₂ + 1))
      = ((c₁ + 1) * (c₂ + 1)) * ((n + 1) ^ (c₁ + 1) * (n + 1) ^ (c₂ + 1)) := by ring
    _ = ((c₁ + 1) * (c₂ + 1)) * (n + 1) ^ (c₁ + c₂ + 2) := by rw [hpow]
    _ ≤ ((c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 2) * (n + 1) ^ ((c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 2) :=
        Nat.mul_le_mul (by omega) hpow2

/-- Composition of two `polyBound`s is dominated by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ (polyBound c₂ n) ≤ polyBound c n := by
  set d := (c₁ + 1) * (c₂ + 1)
  set K := (c₁ + 1) * (c₂ + 2) ^ (c₁ + 1)
  refine ⟨K + d, fun n => ?_⟩
  unfold polyBound
  have hbase : (c₂ + 1) * (n + 1) ^ (c₂ + 1) + 1 ≤ (c₂ + 2) * (n + 1) ^ (c₂ + 1) := by
    have := Nat.one_le_pow (c₂ + 1) (n + 1) (by omega); nlinarith
  have hpow : ((c₂ + 1) * (n + 1) ^ (c₂ + 1) + 1) ^ (c₁ + 1) ≤
      ((c₂ + 2) * (n + 1) ^ (c₂ + 1)) ^ (c₁ + 1) := Nat.pow_le_pow_left hbase _
  have hmul_pow : ((c₂ + 2) * (n + 1) ^ (c₂ + 1)) ^ (c₁ + 1) =
      (c₂ + 2) ^ (c₁ + 1) * (n + 1) ^ d := by
    rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm (c₂ + 1) (c₁ + 1)]
  have hpow2 : (n + 1) ^ d ≤ (n + 1) ^ (K + d + 1) := Nat.pow_le_pow_right (by omega) (by omega)
  calc (c₁ + 1) * ((c₂ + 1) * (n + 1) ^ (c₂ + 1) + 1) ^ (c₁ + 1)
      ≤ (c₁ + 1) * ((c₂ + 2) * (n + 1) ^ (c₂ + 1)) ^ (c₁ + 1) := Nat.mul_le_mul_left _ hpow
    _ = K * (n + 1) ^ d := by rw [hmul_pow, ← Nat.mul_assoc]
    _ ≤ (K + d + 1) * (n + 1) ^ (K + d + 1) := Nat.mul_le_mul (by omega) hpow2

/-- Every `polyBound c n` is bounded by an `expBound c' n`. -/
theorem polyBound_le_expBound (c : Nat) : ∃ c', ∀ n, polyBound c n ≤ expBound c' n := by
  refine ⟨2 * c + 2, fun n => ?_⟩
  unfold polyBound expBound
  have hlin : ∀ m : Nat, m ≤ 2 ^ m := fun m => by
    induction m with
    | zero => simp
    | succ k ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := k); omega
  have h1 : c + 1 ≤ 2 ^ (c + 1) := hlin (c + 1)
  have h2 : n + 1 ≤ 2 ^ (n + 1) := hlin (n + 1)
  have h3 : (n + 1) ^ (c + 1) ≤ (2 ^ (n + 1)) ^ (c + 1) := Nat.pow_le_pow_left h2 _
  rw [← Nat.pow_mul] at h3
  calc (c + 1) * (n + 1) ^ (c + 1)
      ≤ 2 ^ (c + 1) * 2 ^ ((n + 1) * (c + 1)) := Nat.mul_le_mul h1 h3
    _ = 2 ^ ((c + 1) + (n + 1) * (c + 1)) := (Nat.pow_add _ _ _).symm
    _ ≤ 2 ^ ((2 * c + 2 + 1) * (n + 1)) := Nat.pow_le_pow_right (by omega) (by nlinarith)

/-- A function `f : Word → Word` is polynomial-time computable (`PolyFn f`) if realized by an
oracle-free, 1-closed `WordProg` within `polyBound c x.length` steps. -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (c : Nat),
    oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ s, evalProg emptyOracle p [x] (polyBound c x.length) = some (f x, s, [])

/-- Output length of any `PolyFn` is bounded by a `polyBound`. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c, ∀ x : Word, (f x).length ≤ polyBound c x.length := by
  rcases hf with ⟨p, c, _, _, hev⟩
  obtain ⟨c', hc'⟩ := polyBound_add_le 0 c
  refine ⟨c', fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x
  have hlen := evalProg_length_le hs
  have hsteps := evalProg_steps_le hs
  simp only [envMaxLen, Nat.max_zero] at hlen
  have := le_polyBound 0 x.length; have := hc' x.length; omega

/-- Extensionality for `PolyFn`. -/
theorem polyFn_of_eq {f g : Word → Word} (hf : PolyFn f) (h : ∀ x, f x = g x) : PolyFn g := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  exact ⟨p, c, hof, hcl, fun x => by rw [← h x]; exact hev x⟩

/-- Identity function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) := by
  refine ⟨.var 0, 0, rfl, rfl, fun x => ⟨1, ?_⟩⟩
  have h1 : polyBound 0 x.length = (polyBound 0 x.length - 1) + 1 := by
    have := polyBound_pos 0 x.length; omega
  rw [h1]; simp only [evalProg]; simp

/-- Every constant word function is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) := by
  refine ⟨.const w, w.length + 1, rfl, rfl, fun x => ⟨w.length + 1, ?_⟩⟩
  have hle : w.length + 1 ≤ polyBound (w.length + 1) x.length := const_le_polyBound _ _
  have h1 : polyBound (w.length + 1) x.length = (polyBound (w.length + 1) x.length - 1) + 1 := by
    omega
  rw [h1]; simp only [evalProg]; simp [show w.length + 1 ≤ polyBound (w.length + 1) x.length - 1 + 1 by omega]

/-- Unary operation combinator on `PolyFn`. -/
theorem polyFn_unary (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnary op (f x)) := by
  rcases hf with ⟨p, c, hof, hcl, hev⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le c c
  obtain ⟨c1', hc1'⟩ := polyBound_add_le c1 c
  obtain ⟨c2, hc2⟩ := polyBound_add_le c1' 4
  refine ⟨.unary op p, c2, hof, hcl, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x
  have hst := evalProg_steps_le hs; have hlen := evalProg_length_le hs
  simp only [envMaxLen, Nat.max_zero] at hlen
  have hbound : polyBound c x.length + unaryCost (f x) + 2 ≤ polyBound c2 x.length := by
    unfold unaryCost; have := le_polyBound c x.length; have := const_le_polyBound 4 x.length
    have := hc1 x.length; have := hc1' x.length; have := hc2 x.length; omega
  have hsplit : polyBound c2 x.length = (polyBound c2 x.length - 1) + 1 := by
    have := polyBound_pos c2 x.length; omega
  refine ⟨s + unaryCost (f x) + 1, ?_⟩
  rw [hsplit]; simp only [evalProg, evalProg_fuel_mono (f₂ := polyBound c2 x.length - 1) (by omega) hs]
  simp [show s + unaryCost (f x) + 1 ≤ polyBound c2 x.length - 1 + 1 by omega]

/-- Binary operation combinator on `PolyFn`. -/
theorem polyFn_binary (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBin op (f x) (g x)) := by
  rcases hf with ⟨p₁, c₁, hof₁, hcl₁, hev₁⟩
  rcases hg with ⟨p₂, c₂, hof₂, hcl₂, hev₂⟩
  obtain ⟨cm, hcm⟩ := polyBound_add_le c₁ c₂
  obtain ⟨c2m, hc2m⟩ := polyBound_add_le cm cm
  obtain ⟨c4m, hc4m⟩ := polyBound_add_le c2m c2m
  obtain ⟨c8m, hc8m⟩ := polyBound_add_le c4m c4m
  obtain ⟨ctot, hctot⟩ := polyBound_add_le c8m 8
  refine ⟨.binary op p₁ p₂, ctot, by simp [oracleFree, hof₁, hof₂],
    by simp [closedAt, hcl₁, hcl₂], fun x => ?_⟩
  obtain ⟨s₁, hs₁⟩ := hev₁ x; obtain ⟨s₂, hs₂⟩ := hev₂ x
  have hst₁ := evalProg_steps_le hs₁; have hst₂ := evalProg_steps_le hs₂
  have hl₁ := evalProg_length_le hs₁; have hl₂ := evalProg_length_le hs₂
  simp only [envMaxLen, Nat.max_zero] at hl₁ hl₂
  have hx := le_polyBound cm x.length; have h8 := const_le_polyBound 8 x.length
  have := hcm x.length; have := hc2m x.length; have := hc4m x.length
  have := hc8m x.length; have := hctot x.length
  have hbc : binaryCost (f x) (g x) ≤ 3 * polyBound cm x.length + 3 * x.length + 2 := by
    unfold binaryCost; omega
  have hsplit : polyBound ctot x.length = (polyBound ctot x.length - 1) + 1 := by
    have := polyBound_pos ctot x.length; omega
  refine ⟨s₁ + s₂ + binaryCost (f x) (g x) + 1, ?_⟩
  rw [hsplit]; simp only [evalProg, evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1) (by omega) hs₁,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - s₁) (by omega) hs₂]
  simp [show s₁ + s₂ + binaryCost (f x) (g x) + 1 ≤ polyBound ctot x.length - 1 + 1 by omega]

/-- Composition of two `PolyFn`s is a `PolyFn`. -/
theorem polyFn_comp {g f : Word → Word} (hg : PolyFn g) (hf : PolyFn f) :
    PolyFn (fun x => g (f x)) := by
  rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨cfx, hcfx⟩ := polyBound_add_le 0 cf
  obtain ⟨cgf, hcgf⟩ := polyBound_comp_le cg cfx
  obtain ⟨csum, hcsum⟩ := polyBound_add_le cf cgf
  obtain ⟨ctot, hctot⟩ := polyBound_add_le csum 2
  refine ⟨.letE pf pg, ctot, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclf, closedAt_mono (by omega : 1 ≤ 2) pg hclg], fun x => ?_⟩
  obtain ⟨sf, hsf⟩ := hevf x; obtain ⟨sg, hsg⟩ := hevg (f x)
  have hstf := evalProg_steps_le hsf; have hstg := evalProg_steps_le hsg
  have hlf := evalProg_length_le hsf; simp only [envMaxLen, Nat.max_zero] at hlf
  have hfx_le : (f x).length ≤ polyBound cfx x.length := by
    have := le_polyBound 0 x.length; have := hcfx x.length; omega
  have hcg_le : polyBound cg (f x).length ≤ polyBound cgf x.length :=
    (polyBound_mono_n cg hfx_le).trans (hcgf x.length)
  have := const_le_polyBound 2 x.length; have := hcsum x.length; have := hctot x.length
  have hsplit : polyBound ctot x.length = (polyBound ctot x.length - 1) + 1 := by
    have := polyBound_pos ctot x.length; omega
  have hsg_env : evalProg emptyOracle pg [f x, x] (polyBound cg (f x).length) =
      some (g (f x), sg, []) :=
    evalProg_env_prefix hclg (fun i hi => by rcases Nat.lt_one_iff.mp hi with rfl; rfl) hsg
  refine ⟨sf + sg + 1, ?_⟩
  rw [hsplit]; simp only [evalProg, evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1) (by omega) hsf,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sf) (by omega) hsg_env]
  simp [show sf + sg + 1 ≤ polyBound ctot x.length - 1 + 1 by omega]

/-- Conditional combinator on `PolyFn`. -/
theorem polyFn_ite {c t f : Word → Word} (hc : PolyFn c) (ht : PolyFn t) (hf : PolyFn f) :
    PolyFn (fun x => if wordToBool (c x) then t x else f x) := by
  rcases hc with ⟨pc, cc, hofc, hclc, hevc⟩
  rcases ht with ⟨pt, ct, hoft, hclt, hevt⟩
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le ct cf
  obtain ⟨c2, hc2⟩ := polyBound_add_le cc c1
  obtain ⟨ctot, hctot⟩ := polyBound_add_le c2 2
  refine ⟨.ite pc pt pf, ctot, by simp [oracleFree, hofc, hoft, hoff],
    by simp [closedAt, hclc, hclt, hclf], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hevc x; have hstc := evalProg_steps_le hsc
  have := const_le_polyBound 2 x.length; have := hc1 x.length
  have := hc2 x.length; have := hctot x.length
  have hsplit : polyBound ctot x.length = (polyBound ctot x.length - 1) + 1 := by
    have := polyBound_pos ctot x.length; omega
  have hsc' := evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1) (by omega) hsc
  cases hb : wordToBool (c x) with
  | true =>
      obtain ⟨st, hst⟩ := hevt x; have hstt := evalProg_steps_le hst
      refine ⟨sc + st + 1, ?_⟩
      rw [hsplit]; simp only [evalProg, hsc']
      simp [hb, evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sc) (by omega) hst,
        show sc + st + 1 ≤ polyBound ctot x.length - 1 + 1 by omega]
  | false =>
      obtain ⟨sf, hsf⟩ := hevf x; have hstf := evalProg_steps_le hsf
      refine ⟨sc + sf + 1, ?_⟩
      rw [hsplit]; simp only [evalProg, hsc']
      simp [hb, evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sc) (by omega) hsf,
        show sc + sf + 1 ≤ polyBound ctot x.length - 1 + 1 by omega]

/-- Pairing combinator on `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := polyFn_binary .pair hf hg

/-- First projection combinator on `PolyFn`. -/
theorem polyFn_fst {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => fstWord (f x)) := polyFn_unary .fst hf

/-- Second projection combinator on `PolyFn`. -/
theorem polyFn_snd {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => sndWord (f x)) := polyFn_unary .snd hf

/-- Append combinator on `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := polyFn_binary .append hf hg

/-- Cons `true` combinator on `PolyFn`. -/
theorem polyFn_consTrue {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => true :: f x) := polyFn_unary .consTrue hf

/-- Cons `false` combinator on `PolyFn`. -/
theorem polyFn_consFalse {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => false :: f x) := polyFn_unary .consFalse hf

/-- Tail combinator on `PolyFn`. -/
theorem polyFn_tail {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnary .tail (f x)) := polyFn_unary .tail hf

/-- Length-unary combinator on `PolyFn`. -/
theorem polyFn_lenUnary {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => List.replicate (f x).length true) := polyFn_unary .lenUnary hf

/-- `isAllTrue` combinator on `PolyFn`. -/
theorem polyFn_isAllTrue {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [isAllTrue (f x)]) := polyFn_unary .isAllTrue hf

/-- `takeLen` combinator on `PolyFn`. -/
theorem polyFn_takeLen {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => (v x).take (u x).length) := polyFn_binary .takeLen hu hv

/-- Equality predicate combinator on `PolyFn`. -/
theorem polyFn_eqWord {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) := polyFn_binary .eqWord hf hg

/-- Boolean negation combinator on `PolyFn`. -/
theorem polyFn_notBit {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [!wordToBool (f x)]) := polyFn_unary .notBit hf

/-- Boolean conjunction combinator on `PolyFn`. -/
theorem polyFn_andBit {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [wordToBool (f x) && wordToBool (g x)]) := polyFn_binary .andBit hf hg

/-- Boolean disjunction combinator on `PolyFn`. -/
theorem polyFn_orBit {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [wordToBool (f x) || wordToBool (g x)]) := polyFn_binary .orBit hf hg

/-- Finite-table membership combinator on `PolyFn`. -/
theorem polyFn_tableMem {enc q : Word → Word} (he : PolyFn enc) (hq : PolyFn q) :
    PolyFn (fun x => [tableOracle (enc x) (q x)]) := polyFn_binary .tableMem he hq

/-- Clocked universal simulator combinator on `PolyFn`. -/
theorem polyFn_simProg {code arg tbl bud : Word → Word}
    (hc : PolyFn code) (ha : PolyFn arg) (ht : PolyFn tbl) (hb : PolyFn bud) :
    PolyFn (fun x =>
      match evalProg (tableOracle (tbl x)) (decodeProg (code x)) [arg x] (bud x).length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]) := by
  rcases hc with ⟨pc, cc, hofc, hclc, hevc⟩
  rcases ha with ⟨pa, ca, hofa, hcla, heva⟩
  rcases ht with ⟨pt, ct, hoft, hclt, hevt⟩
  rcases hb with ⟨pb, cb, hofb, hclb, hevb⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cc ca
  obtain ⟨c2, hc2⟩ := polyBound_add_le ct cb
  obtain ⟨cm, hcm⟩ := polyBound_add_le c1 c2
  obtain ⟨cm1, hcm1⟩ := polyBound_add_le cm 6
  obtain ⟨cbase, hcbase⟩ := polyBound_add_le cm1 0
  obtain ⟨csq, hcsq⟩ := polyBound_mul_le cbase cbase
  obtain ⟨csq5, hcsq5⟩ := polyBound_mul_le 5 csq
  obtain ⟨ctot, hctot⟩ := polyBound_add_le csq5 cm1
  refine ⟨.simProg pc pa pt pb, ctot, by simp [oracleFree, hofc, hofa, hoft, hofb],
    by simp [closedAt, hclc, hcla, hclt, hclb], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hevc x; obtain ⟨sa, hsa⟩ := heva x
  obtain ⟨st, hst⟩ := hevt x; obtain ⟨sb, hsb⟩ := hevb x
  have hstc := evalProg_steps_le hsc; have hsta := evalProg_steps_le hsa
  have hstt := evalProg_steps_le hst; have hstb := evalProg_steps_le hsb
  have hlc := evalProg_length_le hsc; have hla := evalProg_length_le hsa
  have hlt := evalProg_length_le hst; have hlb := evalProg_length_le hsb
  simp only [envMaxLen, Nat.max_zero] at hlc hla hlt hlb
  have hcost : sc + sa + st + sb + simCost (code x) (arg x) (tbl x) (bud x) + 2 ≤
      polyBound ctot x.length := by
    unfold simCost
    have := le_polyBound 0 x.length; have := const_le_polyBound 6 x.length
    have := hc1 x.length; have := hc2 x.length; have := hcm x.length
    have := hcm1 x.length; have := hcbase x.length
    have hsq := hcsq x.length; have hsq5 := hcsq5 x.length; have htot := hctot x.length
    have h5 : 5 ≤ polyBound 5 x.length := const_le_polyBound 5 x.length
    have hpos := polyBound_pos cbase x.length
    have ha1 : (bud x).length + 1 ≤ polyBound cbase x.length := by omega
    have ha2 : 2 * (arg x).length + 2 * (bud x).length + 6 ≤ 4 * polyBound cbase x.length := by
      omega
    have hprod : ((bud x).length + 1) * (2 * (arg x).length + 2 * (bud x).length + 6) ≤
        4 * (polyBound cbase x.length * polyBound cbase x.length) := by
      calc ((bud x).length + 1) * (2 * (arg x).length + 2 * (bud x).length + 6)
          ≤ polyBound cbase x.length * (4 * polyBound cbase x.length) := Nat.mul_le_mul ha1 ha2
        _ = 4 * (polyBound cbase x.length * polyBound cbase x.length) := by ring
    have h5sq : 5 * (polyBound cbase x.length * polyBound cbase x.length) ≤
        polyBound csq5 x.length := by
      calc 5 * (polyBound cbase x.length * polyBound cbase x.length)
          ≤ polyBound 5 x.length * polyBound csq x.length := Nat.mul_le_mul h5 hsq
        _ ≤ polyBound csq5 x.length := hsq5
    have hct : (code x).length + (tbl x).length ≤ 2 * polyBound cbase x.length := by omega
    have h2le : 2 * polyBound cbase x.length ≤
        2 * (polyBound cbase x.length * polyBound cbase x.length) := by nlinarith
    have hcbase2 : 2 ≤ polyBound cbase x.length := by
      have := const_le_polyBound 6 x.length; omega
    have h2sq : 2 * polyBound cbase x.length ≤ polyBound cbase x.length * polyBound cbase x.length := by
      nlinarith
    linarith
  have h1 := hc1 x.length; have h2 := hc2 x.length; have hm := hcm x.length
  have hm1 := hcm1 x.length; have htot := hctot x.length
  have h6 := const_le_polyBound 6 x.length
  have hsplit : polyBound ctot x.length = (polyBound ctot x.length - 1) + 1 := by
    have := polyBound_pos ctot x.length; omega
  refine ⟨sc + sa + st + sb + simCost (code x) (arg x) (tbl x) (bud x) + 1, ?_⟩
  rw [hsplit]; simp only [evalProg,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1) (by omega) hsc,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sc) (by omega) hsa,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sc - sa) (by omega) hst,
    evalProg_fuel_mono (f₂ := polyBound ctot x.length - 1 - sc - sa - st) (by omega) hsb,
    List.append_nil]
  split_ifs
  · rfl
  · omega

/-- Suffix-folding helper matching `evalLoop`. -/
def bitFold (stepFn : Word → Word → Word → Word) (x : Word) : Word → Word → Word
  | [], acc => acc
  | b :: bs, acc => bitFold stepFn x bs (stepFn x (b :: bs) acc)

/-- Every intermediate accumulator during `bitFold stepFn x rem acc` has length `≤ B`. -/
def bitFoldBound (stepFn : Word → Word → Word → Word) (x : Word) (B : Nat) :
    Word → Word → Prop
  | [], acc => acc.length ≤ B
  | b :: bs, acc => acc.length ≤ B ∧ bitFoldBound stepFn x B bs (stepFn x (b :: bs) acc)

private theorem evalLoop_bitFold {stepProg : WordProg} {stepFn : Word → Word → Word → Word}
    {x : Word} {cS cRem cAcc : Nat}
    (hStep : ∀ rem acc : Word, rem.length ≤ polyBound cRem x.length →
      acc.length ≤ polyBound cAcc x.length →
      ∃ s, evalProg emptyOracle stepProg [rem, acc, x] (polyBound cS x.length) =
        some (stepFn x rem acc, s, [])) :
    ∀ (rem acc : Word), rem.length ≤ polyBound cRem x.length →
      bitFoldBound stepFn x (polyBound cAcc x.length) rem acc →
      ∃ s, s ≤ (rem.length + 1) * (polyBound cS x.length + 2) ∧
        evalLoop emptyOracle stepProg [x] rem acc
          ((rem.length + 1) * (polyBound cS x.length + 2)) =
          some (bitFold stepFn x rem acc, s, []) := by
  intro rem
  induction rem with
  | nil =>
      intro acc _ _
      simp only [List.length_nil]
      refine ⟨1, by omega, ?_⟩
      have h1 : (0 + 1) * (polyBound cS x.length + 2) = (polyBound cS x.length + 1) + 1 := by omega
      rw [h1]; simp only [evalLoop]; rfl
  | cons b bs ih =>
      intro acc hrem hacc
      obtain ⟨s1, hs1⟩ := hStep (b :: bs) acc hrem hacc.1
      have hst1 := evalProg_steps_le hs1
      obtain ⟨s2, hs2le, hs2⟩ := ih (stepFn x (b :: bs) acc) (by simp at hrem; omega) hacc.2
      set T := ((b :: bs).length + 1) * (polyBound cS x.length + 2)
      have hmul : T = (bs.length + 1) * (polyBound cS x.length + 2) +
          (polyBound cS x.length + 2) := by simp only [T, List.length_cons]; ring
      have hT : T = (T - 1) + 1 := by omega
      refine ⟨s1 + s2 + 1, by omega, ?_⟩
      have h1' := evalProg_fuel_mono (f₂ := T - 1) (by omega) hs1
      have h2' := evalLoop_fuel_mono (f₂ := T - 1 - s1) (by omega) hs2
      rw [hT]; simp only [evalLoop, h1', h2', bitFold, List.append_nil,
        show s1 + s2 + 1 ≤ T - 1 + 1 by omega, ↓reduceIte]

/-- Loop combinator on `PolyFn` given a polynomial accumulator-length invariant. -/
theorem polyFn_bitFold {xs init : Word → Word} {stepFn : Word → Word → Word → Word} {cAcc : Nat}
    (hxs : PolyFn xs) (hinit : PolyFn init)
    (hstep : PolyFn (fun w => stepFn (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))))
    (hinv : ∀ x, bitFoldBound stepFn x (polyBound cAcc x.length) (xs x) (init x)) :
    PolyFn (fun x => bitFold stepFn x (xs x) (init x)) := by
  rcases hxs with ⟨pxs, cxs, hofxs, hclxs, hevxs⟩
  rcases hinit with ⟨pinit, cinit, hofinit, hclinit, hevinit⟩
  rcases hstep with ⟨pstep, cstep, hofstep, hclstep, hevstep⟩
  let wrapStep : WordProg :=
    .letE (.binary .pair (.var 2) (.binary .pair (.var 0) (.var 1))) pstep
  have hofW : oracleFree wrapStep = true := by simp [wrapStep, oracleFree, hofstep]
  have hclW : closedAt 3 wrapStep = true := by
    simp [wrapStep, closedAt, closedAt_mono (by omega : 1 ≤ 4) pstep hclstep]
  obtain ⟨cRem, hcRem⟩ := polyBound_add_le 0 cxs
  obtain ⟨cRA, hcRA⟩ := polyBound_add_le cRem cAcc
  obtain ⟨cArg1, hcArg1⟩ := polyBound_add_le cRA 20
  obtain ⟨cArg2, hcArg2⟩ := polyBound_mul_le 8 cArg1
  obtain ⟨cS1, hcS1⟩ := polyBound_comp_le cstep cArg2
  obtain ⟨cS, hcS⟩ := polyBound_add_le cS1 cArg2
  obtain ⟨cS2, hcS2⟩ := polyBound_add_le cS 4
  obtain ⟨cRem1, hcRem1⟩ := polyBound_add_le cRem 1
  obtain ⟨cLoop, hcLoop⟩ := polyBound_mul_le cRem1 cS2
  obtain ⟨cSum, hcSum⟩ := polyBound_add_le cxs cinit
  obtain ⟨cTot1, hcTot1⟩ := polyBound_add_le cSum cLoop
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cTot1 4
  have hWStep : ∀ x rem acc : Word,
      rem.length ≤ polyBound cRem x.length → acc.length ≤ polyBound cAcc x.length →
      ∃ s, evalProg emptyOracle wrapStep [rem, acc, x] (polyBound cS x.length) =
        some (stepFn x rem acc, s, []) := by
    intro x rem acc hrem hacc
    let arg := pairWord x (pairWord rem acc)
    have h0 := le_polyBound 0 x.length
    have hRA := hcRA x.length; have hA1 := hcArg1 x.length; have hA2 := hcArg2 x.length
    have h20 := const_le_polyBound 20 x.length; have h8 := const_le_polyBound 8 x.length
    have hx_le : x.length ≤ polyBound cRem x.length := by
      have := hcRem x.length; omega
    have harg_le : arg.length ≤ polyBound cArg2 x.length := by
      have hlen : arg.length = 2 * x.length + 1 + (2 * rem.length + 1 + acc.length) := by simp [arg]
      have h7 : arg.length ≤ 8 * polyBound cArg1 x.length := by omega
      exact h7.trans ((Nat.mul_le_mul_right _ h8).trans hA2)
    obtain ⟨sP, hsP⟩ := hevstep arg
    have hstP := evalProg_steps_le hsP
    have hsp_le : polyBound cstep arg.length ≤ polyBound cS1 x.length :=
      (polyBound_mono_n cstep harg_le).trans (hcS1 x.length)
    have hsP_env : evalProg emptyOracle pstep [arg, rem, acc, x] (polyBound cstep arg.length) =
        some (stepFn x rem acc, sP, []) := by
      have h := evalProg_env_prefix (env₂ := [arg, rem, acc, x]) hclstep
        (fun i hi => by
          have hi0 : i = 0 := by omega
          subst hi0; rfl) hsP
      simp only [arg, fstWord_pairWord, sndWord_pairWord] at h
      exact h
    set B := polyBound cS x.length
    have hB_ge : 1 + (1 + 1 + binaryCost rem acc + 1) + binaryCost x (pairWord rem acc) + 1 +
        polyBound cstep arg.length + 4 ≤ B := by
      unfold binaryCost; have hS' := hcS x.length; simp only [pairWord_length]
      have h8le : 8 * polyBound cArg1 x.length ≤ polyBound cArg2 x.length :=
        (Nat.mul_le_mul_right _ h8).trans hA2
      omega
    have hB1 : B = (B - 1) + 1 := by omega
    have hB2 : B - 1 = (B - 2) + 1 := by omega
    have hB3 : B - 2 - 1 = (B - 4) + 1 := by omega
    have hB4 : B - 4 = (B - 5) + 1 := by omega
    have hB5 : B - 4 - 1 = (B - 6) + 1 := by omega
    have hvar2 : evalProg emptyOracle (.var 2) [rem, acc, x] (B - 2) = some (x, 1, []) := by
      have h : B - 2 = (B - 3) + 1 := by omega
      rw [h]; simp only [evalProg]; simp
    have hvar0 : evalProg emptyOracle (.var 0) [rem, acc, x] (B - 4) = some (rem, 1, []) := by
      rw [hB4]; simp only [evalProg]; simp
    have hvar1 : evalProg emptyOracle (.var 1) [rem, acc, x] (B - 4 - 1) = some (acc, 1, []) := by
      rw [hB5]; simp only [evalProg]; simp
    have hpair1 : evalProg emptyOracle (.binary .pair (.var 0) (.var 1)) [rem, acc, x] (B - 2 - 1) =
        some (pairWord rem acc, 1 + 1 + binaryCost rem acc + 1, []) := by
      rw [hB3]; simp only [evalProg, hvar0, hvar1]
      simp [evalBin, show 1 + 1 + binaryCost rem acc + 1 ≤ B - 4 + 1 by omega]
    have hpair2 : evalProg emptyOracle (.binary .pair (.var 2) (.binary .pair (.var 0) (.var 1)))
        [rem, acc, x] (B - 1) =
        some (arg, 1 + (1 + 1 + binaryCost rem acc + 1) + binaryCost x (pairWord rem acc) + 1, []) := by
      rw [hB2]; simp only [evalProg, hvar2, hpair1]
      simp [evalBin, arg, show 1 + (1 + 1 + binaryCost rem acc + 1) +
        binaryCost x (pairWord rem acc) + 1 ≤ B - 2 + 1 by omega]
    refine ⟨1 + (1 + 1 + binaryCost rem acc + 1) + binaryCost x (pairWord rem acc) + 1 + sP + 1, ?_⟩
    dsimp only [wrapStep]
    rw [hB1]; simp only [evalProg, hpair2,
      evalProg_fuel_mono (f₂ := B - 1 - (1 + (1 + 1 + binaryCost rem acc + 1) +
        binaryCost x (pairWord rem acc) + 1)) (by omega) hsP_env]
    simp [show 1 + (1 + 1 + binaryCost rem acc + 1) + binaryCost x (pairWord rem acc) + 1 + sP + 1 ≤
      B - 1 + 1 by omega]
  refine ⟨.loopBits pxs pinit wrapStep, cTot, by simp [oracleFree, hofxs, hofinit, hofW],
    by simp [closedAt, hclxs, hclinit, hclW], fun x => ?_⟩
  obtain ⟨sxs, hsxs⟩ := hevxs x; obtain ⟨sinit, hsinit⟩ := hevinit x
  have hstxs := evalProg_steps_le hsxs; have hstinit := evalProg_steps_le hsinit
  have hlxs := evalProg_length_le hsxs; simp only [envMaxLen, Nat.max_zero] at hlxs
  have hxs_le : (xs x).length ≤ polyBound cRem x.length := by
    have := le_polyBound 0 x.length; have := hcRem x.length; omega
  obtain ⟨sl, hsl_le, hsl⟩ := evalLoop_bitFold (hWStep x) (xs x) (init x) hxs_le (hinv x)
  have hloop_le : ((xs x).length + 1) * (polyBound cS x.length + 2) ≤ polyBound cLoop x.length := by
    have h1 : (xs x).length + 1 ≤ polyBound cRem1 x.length := by
      have := const_le_polyBound 1 x.length; have := hcRem1 x.length; omega
    have h2 : polyBound cS x.length + 2 ≤ polyBound cS2 x.length := by
      have := const_le_polyBound 4 x.length; have := hcS2 x.length; omega
    exact (Nat.mul_le_mul h1 h2).trans (hcLoop x.length)
  have hsum := hcSum x.length; have ht1 := hcTot1 x.length; have ht := hcTot x.length
  have h4 := const_le_polyBound 4 x.length
  have hsplit : polyBound cTot x.length = (polyBound cTot x.length - 1) + 1 := by
    have := polyBound_pos cTot x.length; omega
  refine ⟨sxs + sinit + sl + 1, ?_⟩
  have hsxs' := evalProg_fuel_mono (f₂ := polyBound cTot x.length - 1) (by omega) hsxs
  have hsinit' := evalProg_fuel_mono (f₂ := polyBound cTot x.length - 1 - sxs) (by omega) hsinit
  have hsl' := evalLoop_fuel_mono (f₂ := polyBound cTot x.length - 1 - sxs - sinit) (by omega) hsl
  rw [hsplit]
  simp only [evalProg, hsxs', hsinit', hsl', List.append_nil,
    show sxs + sinit + sl + 1 ≤ polyBound cTot x.length - 1 + 1 by omega, ↓reduceIte]

/-- Unary multiplication of `List.replicate` lengths via `polyFn_bitFold`. -/
theorem polyFn_mulOnes {u v : Word → Word} (hu : PolyFn u) (hv : PolyFn v) :
    PolyFn (fun x => List.replicate ((u x).length * (v x).length) true) := by
  obtain ⟨cu, hcu⟩ := polyFn_length_bound hu
  obtain ⟨cv, hcv⟩ := polyFn_length_bound hv
  obtain ⟨cmul, hcmul⟩ := polyBound_mul_le cu cv
  have hstep : PolyFn (fun w =>
      List.replicate (v (fstWord w)).length true ++ sndWord (sndWord w)) :=
    polyFn_append (polyFn_lenUnary (polyFn_comp hv (polyFn_fst polyFn_id)))
      (polyFn_snd (polyFn_snd polyFn_id))
  have hfold : ∀ (x rem acc : Word),
      bitFold (fun x _ acc => List.replicate (v x).length true ++ acc) x rem acc =
        List.replicate (rem.length * (v x).length) true ++ acc := by
    intro x rem
    induction rem with
    | nil => intro acc; simp [bitFold]
    | cons _ bs ih =>
        intro acc
        rw [bitFold, ih, ← List.append_assoc, ← List.replicate_add]
        simp only [List.length_cons, Nat.succ_mul]
  have hbd : ∀ (x rem acc : Word),
      rem.length * (v x).length + acc.length ≤ polyBound cmul x.length →
      bitFoldBound (fun x _ acc => List.replicate (v x).length true ++ acc) x
        (polyBound cmul x.length) rem acc := by
    intro x rem
    induction rem with
    | nil => intro acc hle; simp only [List.length_nil, Nat.zero_mul, Nat.zero_add] at hle; exact hle
    | cons _ bs ih =>
        intro acc hle
        refine ⟨by omega, ih _ ?_⟩
        simp only [List.length_append, List.length_replicate]
        simp only [List.length_cons, Nat.succ_mul] at hle; omega
  have hbf := polyFn_bitFold (cAcc := cmul) hu (polyFn_const []) hstep fun x =>
    hbd x (u x) [] (by
      simp only [List.length_nil, Nat.add_zero]
      exact (Nat.mul_le_mul (hcu x) (hcv x)).trans (hcmul x.length))
  exact polyFn_of_eq hbf fun x => by rw [hfold, List.append_nil]

/-- Polynomial-time budget word builder: `x ↦ List.replicate (polyBound c x.length) true`. -/
theorem polyFn_padBudget (c : Nat) :
    PolyFn (fun x => List.replicate (polyBound c x.length) true) := by
  have hpow : ∀ k : Nat, PolyFn (fun x => List.replicate ((x.length + 1) ^ k) true) := by
    intro k
    induction k with
    | zero => exact polyFn_const [true]
    | succ k ih =>
        have h1 : PolyFn (fun x => true :: List.replicate x.length true) :=
          polyFn_consTrue (polyFn_lenUnary polyFn_id)
        exact polyFn_of_eq (polyFn_mulOnes ih h1) fun x => by
          simp [Nat.pow_succ]
  exact polyFn_of_eq (polyFn_mulOnes (polyFn_const (List.replicate (c + 1) true)) (hpow (c + 1)))
    fun x => by simp [polyBound]

/-- Fold a state update over every element of an encoded word list (`decodeWordList`). -/
def wordListFold (f : Word → Word → Word → Word) (x : Word) : List Word → Word → Word
  | [], acc => acc
  | q :: qs, acc => wordListFold f x qs (f x q acc)

private theorem bitFold_wordList_step (f : Word → Word → Word → Word) (x : Word) :
    ∀ (fuel remEnc acc : Word), (decodeWordList remEnc).length ≤ fuel.length →
      sndWord (bitFold (fun x _ st =>
        let cur := fstWord st
        let a := sndWord st
        if wordToBool cur then
          let body := evalUnary .tail cur
          pairWord (sndWord body) (f x (fstWord body) a)
        else st) x fuel (pairWord remEnc acc)) =
      wordListFold f x (decodeWordList remEnc) acc := by
  intro fuel
  induction fuel with
  | nil =>
      intro remEnc acc hlen
      simp only [List.length_nil, Nat.le_zero] at hlen
      have hnil : decodeWordList remEnc = [] := List.eq_nil_of_length_eq_zero hlen
      simp [bitFold, hnil, wordListFold]
  | cons b bs ih =>
      intro remEnc acc hlen
      cases remEnc with
      | nil =>
          have hstep : (if wordToBool ([] : Word) then
              pairWord (sndWord (evalUnary .tail [])) (f x (fstWord (evalUnary .tail [])) acc)
            else pairWord [] acc) = pairWord [] acc := rfl
          simpa [bitFold, hstep] using ih [] acc (by simp)
      | cons c cs =>
          cases c with
          | false =>
              have hstep : (if wordToBool (false :: cs) then
                  pairWord (sndWord (evalUnary .tail (false :: cs)))
                    (f x (fstWord (evalUnary .tail (false :: cs))) acc)
                else pairWord (false :: cs) acc) = pairWord (false :: cs) acc := rfl
              simpa [bitFold, hstep] using ih (false :: cs) acc (by simp)
          | true =>
              rw [decodeWordList_cons_true] at hlen ⊢
              simp only [List.length_cons] at hlen
              simp only [bitFold, fstWord_pairWord, sndWord_pairWord, wordToBool, ↓reduceIte,
                evalUnary, wordListFold]
              exact ih (sndWord cs) (f x (fstWord cs) acc) (by omega)

/-- Polynomial-time fold over every word in `decodeWordList (enc x)`, given an accumulator bound. -/
theorem polyFn_wordListFold {enc : Word → Word} {init : Word → Word}
    {f : Word → Word → Word → Word} {cAcc : Nat}
    (henc : PolyFn enc) (hinit : PolyFn init)
    (hf : PolyFn (fun w => f (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))))
    (hinv : ∀ x (pref : List Word), pref <+: decodeWordList (enc x) →
      (wordListFold f x pref (init x)).length ≤ polyBound cAcc x.length) :
    PolyFn (fun x => wordListFold f x (decodeWordList (enc x)) (init x)) := by
  obtain ⟨cE, hcE⟩ := polyFn_length_bound henc
  obtain ⟨c2E, hc2E⟩ := polyBound_add_le cE cE
  obtain ⟨cSt1, hcSt1⟩ := polyBound_add_le c2E cAcc
  obtain ⟨cSt, hcSt⟩ := polyBound_add_le cSt1 2
  let stepFn : Word → Word → Word → Word := fun x _ st =>
    let cur := fstWord st
    let a := sndWord st
    if wordToBool cur then
      let body := evalUnary .tail cur
      pairWord (sndWord body) (f x (fstWord body) a)
    else st
  have hstep : PolyFn (fun w => stepFn (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))) := by
    let getX : Word → Word := fun w => fstWord w
    let getSt : Word → Word := fun w => sndWord (sndWord w)
    let getCur : Word → Word := fun w => fstWord (getSt w)
    let getA : Word → Word := fun w => sndWord (getSt w)
    let getBody : Word → Word := fun w => evalUnary .tail (getCur w)
    have hX : PolyFn getX := polyFn_fst polyFn_id
    have hSt : PolyFn getSt := polyFn_snd (polyFn_snd polyFn_id)
    have hCur : PolyFn getCur := polyFn_fst hSt
    have hA : PolyFn getA := polyFn_snd hSt
    have hBody : PolyFn getBody := polyFn_tail hCur
    have hF : PolyFn (fun w => f (getX w) (fstWord (getBody w)) (getA w)) :=
      polyFn_of_eq (polyFn_comp hf (polyFn_pair hX (polyFn_pair (polyFn_fst hBody) hA)))
        (fun w => by simp)
    exact polyFn_of_eq (polyFn_ite hCur (polyFn_pair (polyFn_snd hBody) hF) hSt) (fun _ => rfl)
  have hstep_inv : ∀ (x : Word) (fuel : Word) (remEnc acc : Word),
      (∀ p, p <+: decodeWordList remEnc →
        (wordListFold f x p acc).length ≤ polyBound cAcc x.length) →
      remEnc.length ≤ (enc x).length →
      bitFoldBound stepFn x (polyBound cSt x.length) fuel (pairWord remEnc acc) := by
    intro x fuel
    induction fuel with
    | nil =>
        intro remEnc acc hp hle
        simp only [bitFoldBound, pairWord_length]
        have h0 := hp [] List.nil_prefix
        simp only [wordListFold] at h0
        have := hcE x; have := hc2E x.length; have := hcSt1 x.length
        have := hcSt x.length; have := const_le_polyBound 2 x.length; omega
    | cons _ bs ih =>
        intro remEnc acc hp hle
        have hcur : (pairWord remEnc acc).length ≤ polyBound cSt x.length := by
          simp only [pairWord_length]
          have h0 := hp [] List.nil_prefix; simp only [wordListFold] at h0
          have := hcE x; have := hc2E x.length; have := hcSt1 x.length
          have := hcSt x.length; have := const_le_polyBound 2 x.length; omega
        refine ⟨hcur, ?_⟩
        cases remEnc with
        | nil =>
            simp only [stepFn, fstWord_pairWord, sndWord_pairWord, wordToBool]
            exact ih [] acc hp hle
        | cons c cs =>
            cases c with
            | false =>
                simp only [stepFn, fstWord_pairWord, sndWord_pairWord, wordToBool]
                exact ih (false :: cs) acc hp hle
            | true =>
                simp only [stepFn, fstWord_pairWord, sndWord_pairWord, wordToBool,
                  ↓reduceIte, evalUnary]
                have hrem' : (sndWord cs).length ≤ (enc x).length := by
                  have := sndWord_length_le cs; simp only [List.length_cons] at hle; omega
                refine ih (sndWord cs) (f x (fstWord cs) acc) ?_ hrem'
                intro p hp'
                have hcons : fstWord cs :: p <+: decodeWordList (true :: cs) := by
                  rw [decodeWordList_cons_true]; exact List.cons_prefix_cons.mpr ⟨rfl, hp'⟩
                simpa [wordListFold] using hp (fstWord cs :: p) hcons
  have hbf := polyFn_bitFold (cAcc := cSt) henc (polyFn_pair henc hinit) hstep fun x =>
    hstep_inv x (enc x) (enc x) (init x) (hinv x) (Nat.le_refl _)
  exact polyFn_of_eq (polyFn_snd hbf) fun x =>
    bitFold_wordList_step f x (enc x) (enc x) (init x) (decodeWordList_length_le (enc x))

/-- Language class `P`: languages decided by a `PolyFn`. -/
def InP (L : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, wordToBool (f x) = L x

/-- Language class `NP`: polynomial-length witness verification by a `PolyFn`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Word → Word) (c : Nat), PolyFn V ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c x.length ∧ wordToBool (V (pairWord x w)) = true

/-- Language class `co-NP`: languages whose complement is in `NP`. -/
def InCoNP (L : Lang) : Prop := InNP (compLang L)

/-- Language class `E = DTIME(2^{O(n)})`: languages decided by an oracle-free 1-closed `WordProg`
within `expBound c x.length` steps. -/
def InE (L : Lang) : Prop :=
  ∃ (p : WordProg) (c : Nat),
    oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ out s,
      evalProg emptyOracle p [x] (expBound c x.length) = some (out, s, []) ∧
      wordToBool out = L x

/-- Computable (total recursive) languages decided by an oracle-free 1-closed `WordProg`. -/
def InComputable (L : Lang) : Prop :=
  ∃ p : WordProg, oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ fuel out s,
      evalProg emptyOracle p [x] fuel = some (out, s, []) ∧ wordToBool out = L x

/-- `P` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (compLang L) := by
  rcases hL with ⟨f, hf, hDec⟩
  exact ⟨fun x => [!wordToBool (f x)], polyFn_notBit hf, fun x => by simp [compLang, hDec]⟩

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf, hDec⟩
  refine ⟨fun w => f (fstWord w), 0, polyFn_comp hf (polyFn_fst polyFn_id), fun x => ?_⟩
  simp only [fstWord_pairWord, hDec]
  exact ⟨fun hx => ⟨[], Nat.zero_le _, hx⟩, fun ⟨_, _, hx⟩ => hx⟩

/-- `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- `P ⊆ E`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨f, ⟨p, c, hof, hcl, hev⟩, hDec⟩
  obtain ⟨ce, hce⟩ := polyBound_le_expBound c
  refine ⟨p, ce, hof, hcl, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x
  exact ⟨f x, s, evalProg_fuel_mono (hce x.length) hs, hDec x⟩

/-- `E ⊆ InComputable`. -/
theorem inE_subset_inComputable {L : Lang} (hL : InE L) : InComputable L := by
  rcases hL with ⟨p, c, hof, hcl, hev⟩
  exact ⟨p, hof, hcl, fun x => let ⟨out, s, h1, h2⟩ := hev x; ⟨expBound c x.length, out, s, h1, h2⟩⟩

/-- `E` is closed under complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (compLang L) := by
  rcases hL with ⟨p, c, hof, hcl, hev⟩
  refine ⟨.unary .notBit p, c + 3, hof, hcl, fun x => ?_⟩
  obtain ⟨out, s, hs, hDec⟩ := hev x
  have hst := evalProg_steps_le hs; have hlen := evalProg_length_le hs
  simp only [envMaxLen, Nat.max_zero] at hlen
  have hbd : expBound c x.length + (x.length + expBound c x.length) + 4 ≤
      expBound (c + 3) x.length := by
    unfold expBound
    have hlin : x.length + 1 ≤ 2 ^ (x.length + 1) := by
      clear * -; induction x.length with
      | zero => simp
      | succ n ih => rw [Nat.pow_succ]; have := Nat.one_le_two_pow (n := n + 1); omega
    have hle1 : 2 ^ (x.length + 1) ≤ 2 ^ ((c + 1) * (x.length + 1)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have hmul : (c + 4) * (x.length + 1) = (c + 1) * (x.length + 1) + 3 * (x.length + 1) := by ring
    have hge8 : 8 ≤ 2 ^ (3 * (x.length + 1)) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (3 * (x.length + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
    rw [hmul, Nat.pow_add]
    have hpos : 1 ≤ 2 ^ ((c + 1) * (x.length + 1)) := Nat.one_le_two_pow
    nlinarith
  have hsplit : expBound (c + 3) x.length = (expBound (c + 3) x.length - 1) + 1 := by omega
  refine ⟨[!wordToBool out], s + unaryCost out + 1, ?_, by simp [compLang, hDec]⟩
  rw [hsplit]; simp only [evalProg,
    evalProg_fuel_mono (f₂ := expBound (c + 3) x.length - 1) (by omega) hs]
  simp [evalUnary, unaryCost, show s + (out.length + 1) + 1 ≤
    expBound (c + 3) x.length - 1 + 1 by omega]

/-- `InComputable` is closed under complement. -/
theorem inComputable_compl {L : Lang} (hL : InComputable L) : InComputable (compLang L) := by
  rcases hL with ⟨p, hof, hcl, hev⟩
  refine ⟨.unary .notBit p, hof, hcl, fun x => ?_⟩
  obtain ⟨fuel, out, s, hs, hDec⟩ := hev x
  have hst := evalProg_steps_le hs
  refine ⟨fuel + unaryCost out + 2, [!wordToBool out], s + unaryCost out + 1, ?_,
    by simp [compLang, hDec]⟩
  have hsplit : fuel + unaryCost out + 2 = (fuel + unaryCost out + 1) + 1 := by omega
  rw [hsplit]; simp only [evalProg, evalProg_fuel_mono (f₂ := fuel + unaryCost out + 1) (by omega) hs]
  simp [evalUnary, show s + unaryCost out + 1 ≤ fuel + unaryCost out + 1 + 1 by omega]

/-- Empty language is in `P`. -/
theorem inP_emptyOracle : InP emptyOracle :=
  ⟨fun _ => [false], polyFn_const [false], fun _ => rfl⟩

/-- Computable bounded existential quantifier over all binary words of length `≤ k`. -/
def existsWordUpTo : Nat → (Word → Bool) → Bool
  | 0, P => P []
  | k + 1, P =>
      P [] || existsWordUpTo k (fun w => P (false :: w)) ||
        existsWordUpTo k (fun w => P (true :: w))

/-- Soundness and completeness of `existsWordUpTo`. -/
theorem existsWordUpTo_eq_true_iff :
    ∀ (k : Nat) (P : Word → Bool),
      existsWordUpTo k P = true ↔ ∃ w : Word, w.length ≤ k ∧ P w = true
  | 0, P => by
      simp only [existsWordUpTo]
      constructor
      · intro h; exact ⟨[], Nat.le_refl 0, h⟩
      · rintro ⟨w, hw, hp⟩
        cases w with
        | nil => exact hp
        | cons _ _ => simp at hw
  | k + 1, P => by
      simp only [existsWordUpTo, Bool.or_eq_true, existsWordUpTo_eq_true_iff k]
      constructor
      · rintro ((h0 | ⟨w, hw, hp⟩) | ⟨w, hw, hp⟩)
        · exact ⟨[], Nat.zero_le _, h0⟩
        · exact ⟨false :: w, by simp; omega, hp⟩
        · exact ⟨true :: w, by simp; omega, hp⟩
      · rintro ⟨w, hw, hp⟩
        cases w with
        | nil => exact Or.inl (Or.inl hp)
        | cons b bs =>
            cases b with
            | false => exact Or.inl (Or.inr ⟨bs, by simp at hw; omega, hp⟩)
            | true => exact Or.inr ⟨bs, by simp at hw; omega, hp⟩

/-- Computable universal `NP` language: `x` encodes `(code, (arg, bud))` and there exists a witness
`w` of length `≤ bud.length` such that `decodeProg code` accepts `pairWord arg w` within
`bud.length` steps under `emptyOracle`. -/
def universalNP (x : Word) : Bool :=
  let code := fstWord x
  let arg := fstWord (sndWord x)
  let bud := sndWord (sndWord x)
  existsWordUpTo bud.length fun w =>
    match evalProg emptyOracle (decodeProg code) [pairWord arg w] bud.length with
    | some (out, _, _) => wordToBool out
    | none => false

/-- Specification of `universalNP`. -/
theorem universalNP_iff (x : Word) :
    universalNP x = true ↔
      ∃ w : Word, w.length ≤ (sndWord (sndWord x)).length ∧
        ∃ out s qs,
          evalProg emptyOracle (decodeProg (fstWord x))
            [pairWord (fstWord (sndWord x)) w] (sndWord (sndWord x)).length = some (out, s, qs) ∧
          wordToBool out = true := by
  unfold universalNP
  rw [existsWordUpTo_eq_true_iff]
  constructor
  · rintro ⟨w, hw, h⟩
    cases hev : evalProg emptyOracle (decodeProg (fstWord x))
        [pairWord (fstWord (sndWord x)) w] (sndWord (sndWord x)).length with
    | none => simp [hev] at h
    | some r =>
        rcases r with ⟨out, s, qs⟩
        simp only [hev] at h
        exact ⟨w, hw, out, s, qs, hev, h⟩
  · rintro ⟨w, hw, out, s, qs, hev, hout⟩
    exact ⟨w, hw, by simp [hev, hout]⟩

/-- `universalNP ∈ InNP`. -/
theorem universalNP_inNP : InNP universalNP := by
  let V : Word → Word := fun p =>
    let x := fstWord p
    let w := sndWord p
    let code := fstWord x
    let arg := fstWord (sndWord x)
    let bud := sndWord (sndWord x)
    let w' := w.take bud.length
    let res :=
      match evalProg (tableOracle []) (decodeProg code) [pairWord arg w'] bud.length with
      | some (r, _, qsr) => pairWord [true] (pairWord r (encodeWordList qsr))
      | none => [false]
    [wordToBool (fstWord res) && wordToBool (fstWord (sndWord res))]
  have hV : PolyFn V := by
    let getX := fun p => fstWord p
    let getW := fun p => sndWord p
    let getCode := fun p => fstWord (getX p)
    let getArg := fun p => fstWord (sndWord (getX p))
    let getBud := fun p => sndWord (sndWord (getX p))
    have hX : PolyFn getX := polyFn_fst polyFn_id
    have hW : PolyFn getW := polyFn_snd polyFn_id
    have hCode : PolyFn getCode := polyFn_fst hX
    have hArg : PolyFn getArg := polyFn_fst (polyFn_snd hX)
    have hBud : PolyFn getBud := polyFn_snd (polyFn_snd hX)
    have hSim := polyFn_simProg hCode (polyFn_pair hArg (polyFn_takeLen hBud hW))
      (polyFn_const []) hBud
    exact polyFn_andBit (polyFn_fst hSim) (polyFn_fst (polyFn_snd hSim))
  refine ⟨V, 0, hV, fun x => ?_⟩
  rw [universalNP_iff]
  constructor
  · rintro ⟨w, hwlen, out, s, qs, hev, hout⟩
    refine ⟨w, hwlen.trans ((sndWord_length_le _).trans
      ((sndWord_length_le x).trans (le_polyBound 0 x.length))), ?_⟩
    have htk : w.take (sndWord (sndWord x)).length = w := List.take_of_length_le hwlen
    simp [V, tableOracle_nil, htk, hev, hout]
  · rintro ⟨w, _, hacc⟩
    refine ⟨w.take (sndWord (sndWord x)).length, by simp, ?_⟩
    simp only [V, fstWord_pairWord, sndWord_pairWord, tableOracle_nil, wordToBool_singleton,
      Bool.and_eq_true] at hacc
    cases hsim : evalProg emptyOracle (decodeProg (fstWord x))
        [pairWord (fstWord (sndWord x)) (w.take (sndWord (sndWord x)).length)]
        (sndWord (sndWord x)).length with
    | none =>
        rw [hsim] at hacc
        simp [fstWord, parseUnary, wordToBool] at hacc
    | some r =>
        rcases r with ⟨out, s, qs⟩
        rw [hsim] at hacc
        simp only [fstWord_pairWord, sndWord_pairWord] at hacc
        exact ⟨out, s, qs, rfl, hacc.2⟩

end PNP.Selman78
