/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Fortnow–Laplante (2001): Deterministic Isolation and Clocked `C^t`/`CD^t`/`CND^t` Core

This module establishes the combinatorial and computational foundations for Harry Buhrman,
Lance Fortnow, and Sophie Laplante, *"Resource-Bounded Kolmogorov Complexity Revisited"*,
*SIAM Journal on Computing* **31**(3):887–905 (2001), `doi:10.1137/s009753979834388x`.

## Main Components

1. **Binary words, natural-number encodings, and pairing (Section 1).** Binary words `Word`,
   fixed-length vectors `BinVec n`, self-delimiting pairing `pairWord` with projections
   `fstWord`/`sndWord`, equal-width half-splitting `halfFst`/`halfSnd`, and LSB-first natural
   number encodings `natOfBits`, `natToBits`, and `natToBitsPad`.
2. **Deterministic Reed–Solomon polynomial isolation over `ZMod p` (Section 2).** Views every
   `n`-bit vector as a degree-`< n` polynomial over `ZMod p`, links concrete Horner evaluation
   `hornerMod p a w` to `Polynomial.eval`, and proves `bfl01_deterministic_rs_isolation`: via
   Bertrand's postulate and root counting (`Polynomial.card_roots'`), there is a prime
   `n * |S| < p ≤ 2 * n * |S|` such that every `x ∈ S` has an isolating point `a ∈ ZMod p` with
   zero randomness and zero advice.
3. **Deterministic prime-modulus isolation (Section 3).** Uses a pure-`ℕ` Chebyshev
   prime-counting lower bound (`2 ^ B ≤ (B + 1) * B ^ π(B)`) and prime-factor counting on
   differences `< 2 ^ n` to prove `bfl01_deterministic_prime_isolation`: for every `x ∈ S`, there
   is a prime `p < 2 ^ bflPrimeBits n |S|` whose single residue `natOfBits x % p` uniquely
   identifies `x` inside `S`, yielding an explicit equal-width encoding `(p, x mod p)` of length at
   most `2 * Nat.log 2 |S| + 4 * Nat.log 2 n + 20`.
4. **Clocked word programs and complexity classes (Section 4).** A Cobham-style polynomial-time
   word-program algebra `WordProg` with explicit `PolyBound` clocks (`WordProg.exists_clock`),
   polynomial-time arithmetic primitives (`modW`, `hornerModW`), and syntactic classes `InP` and
   `InNP`.
5. **Universal clocked evaluator and `C^t`, `CD^t`, `CND^t` (Section 5).** Prefix-free program
   encoding `encodeProg`/`decodeProg`, universal evaluator `runUniv`, and resource-bounded
   generation (`CLe`), deterministic distinguishing (`CDLe`), and nondeterministic distinguishing
   (`CNDLe`) complexities with uniqueness and monotonicity.

## Scope Notes

- All isolation bounds are unconditional, purely finite, and require no randomness or advice.
- `WordProg` is a concrete syntactic polynomial-time function algebra whose step cost `WordProg.cost`
  charges explicit polynomial costs for word operations and binary modular arithmetic. Equivalence
  with multitape Turing machines (Cobham's theorem) is not mechanized; complexity classes and
  resource-bounded Kolmogorov complexities are stated for this universal clocked system.
-/

set_option autoImplicit false

namespace PNP.BFL01

/-! ## Section 1: Binary Words, Natural-Number Encoding, and Pairing -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Fixed-length binary vectors of length `n`. -/
abbrev BinVec (n : Nat) : Type := Fin n → Bool

/-- Pointwise Boolean complement of a language. -/
def compLang (L : Lang) : Lang := fun x => !L x

/-- Complementing twice returns the original language. -/
@[simp] theorem compLang_compLang (L : Lang) : compLang (compLang L) = L := by
  funext x
  simp [compLang]

/-- Decodes the truth value of a word by reading its leading bit (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of any singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- The unary word `1^{n+1}` is `true` followed by `1^n`. -/
theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- A unary word is accepted exactly when it is nonempty. -/
@[simp] theorem wordToBool_unary (n : Nat) : wordToBool (unary n) = decide (0 < n) := by
  cases n with
  | zero => rfl
  | succ n => simp [unary, List.replicate_succ, wordToBool]

/-- Self-delimiting pairing: `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- The number of leading `true` bits of a word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile (fun b => b)).length

/-- First projection of `pairWord` (total on all words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- The length of a pair is `2 * |a| + 1 + |b|`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- The empty word has no leading `true` bits. -/
@[simp] theorem leadOnes_nil : leadOnes [] = 0 := rfl

/-- A leading `true` bit adds one to the count of leading `true` bits. -/
@[simp] theorem leadOnes_cons_true (w : Word) : leadOnes (true :: w) = leadOnes w + 1 := by
  simp [leadOnes]

/-- A leading `false` bit means there are no leading `true` bits. -/
@[simp] theorem leadOnes_cons_false (w : Word) : leadOnes (false :: w) = 0 := by
  simp [leadOnes]

/-- The unary length header of a pair is read back exactly. -/
theorem leadOnes_header (n : Nat) (r : Word) : leadOnes (unary n ++ false :: r) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ n ih =>
    simp only [leadOnes, unary, List.replicate_succ, List.cons_append, List.takeWhile_cons,
      ite_true, List.length_cons] at ih ⊢
    omega

/-- Dropping the unary header and its delimiter exposes the payload. -/
theorem drop_header (n : Nat) (r : Word) : (unary n ++ false :: r).drop (n + 1) = r := by
  induction n with
  | zero => simp [unary]
  | succ n ih => simpa [unary, List.replicate_succ] using ih

/-- `fstWord (pairWord a b) = a`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_header, drop_header]
  simp

/-- `sndWord (pairWord a b) = b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_header]
  have h : 2 * a.length + 1 = (a.length + 1) + a.length := by omega
  rw [h, ← List.drop_drop, drop_header]
  simp

/-- The first projection never exceeds the length of its argument. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  simp only [fstWord, List.length_take, List.length_drop]
  omega

/-- The second projection never exceeds the length of its argument. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp only [sndWord, List.length_drop]
  omega

/-- First half of a word: `w.take (w.length / 2)`. -/
def halfFst (w : Word) : Word := w.take (w.length / 2)

/-- Second half of a word: `w.drop (w.length / 2)`. -/
def halfSnd (w : Word) : Word := w.drop (w.length / 2)

/-- For equal-length words `a` and `b`, `halfFst (a ++ b) = a`. -/
theorem halfFst_append_of_length_eq {a b : Word} (h : a.length = b.length) :
    halfFst (a ++ b) = a := by
  unfold halfFst
  have hlen : (a ++ b).length / 2 = a.length := by
    rw [List.length_append, h]
    omega
  rw [hlen]
  simp

/-- For equal-length words `a` and `b`, `halfSnd (a ++ b) = b`. -/
theorem halfSnd_append_of_length_eq {a b : Word} (h : a.length = b.length) :
    halfSnd (a ++ b) = b := by
  unfold halfSnd
  have hlen : (a ++ b).length / 2 = a.length := by
    rw [List.length_append, h]
    omega
  rw [hlen]
  simp

/-- `halfFst` never exceeds the length of its argument. -/
theorem halfFst_length_le (w : Word) : (halfFst w).length ≤ w.length := by
  simp only [halfFst, List.length_take]
  omega

/-- `halfSnd` never exceeds the length of its argument. -/
theorem halfSnd_length_le (w : Word) : (halfSnd w).length ≤ w.length := by
  simp only [halfSnd, List.length_drop]
  omega

/-- Every word of length `n` is `List.ofFn x` for a unique vector `x : BinVec n`. -/
theorem exists_ofFn_of_length {n : Nat} {w : Word} (h : w.length = n) :
    ∃ x : BinVec n, w = List.ofFn x := by
  refine ⟨fun i => w.get (i.cast h.symm), ?_⟩
  apply List.ext_getElem
  · simp [h]
  · intro i hi1 hi2
    simp

/-- Least-significant-bit-first natural-number decoding of a binary word. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Every `n`-bit word decodes to a natural number strictly smaller than `2 ^ n`. -/
theorem natOfBits_lt_two_pow : ∀ w : Word, natOfBits w < 2 ^ w.length
  | [] => by simp [natOfBits]
  | b :: bs => by
    have ih := natOfBits_lt_two_pow bs
    cases b
    · simp only [natOfBits, Bool.false_eq_true, ite_false, List.length_cons, pow_succ]
      omega
    · simp only [natOfBits, ite_true, List.length_cons, pow_succ]
      omega

/-- Appending trailing `false` bits preserves the LSB-first natural-number value. -/
theorem natOfBits_append_false (w : Word) (k : Nat) :
    natOfBits (w ++ List.replicate k false) = natOfBits w := by
  induction w with
  | nil =>
    simp only [List.nil_append]
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, natOfBits, ih]
  | cons b bs ih =>
    simp [natOfBits, ih]

/-- Two words of the same length with equal LSB-first natural-number values are equal. -/
theorem natOfBits_injective_of_length_eq :
    ∀ {x y : Word}, x.length = y.length → natOfBits x = natOfBits y → x = y
  | [], [], _, _ => rfl
  | _ :: _, [], hlen, _ => by simp at hlen
  | [], _ :: _, hlen, _ => by simp at hlen
  | a :: xs, b :: ys, hlen, hval => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    simp only [natOfBits] at hval
    have hab : a = b := by
      cases a <;> cases b <;> simp at hval <;> first | rfl | omega
    subst hab
    have htl : natOfBits xs = natOfBits ys := by
      cases a
      · simp only [Bool.false_eq_true, ite_false] at hval; omega
      · simp only [ite_true] at hval; omega
    exact congrArg (List.cons a) (natOfBits_injective_of_length_eq hlen htl)

/-- Minimal LSB-first binary encoding of a natural number (`natToBits 0 = []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: natToBits ((n + 1) / 2)

/-- `natOfBits` is a left inverse to `natToBits`. -/
theorem natOfBits_natToBits (m : Nat) : natOfBits (natToBits m) = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    cases m with
    | zero => simp [natToBits, natOfBits]
    | succ k =>
      have hdiv : (k + 1) / 2 < k + 1 := Nat.div_lt_self (Nat.succ_pos k) (by decide)
      have hrec := ih ((k + 1) / 2) hdiv
      simp only [natToBits, natOfBits, hrec]
      by_cases hodd : (k + 1) % 2 = 1
      · simp only [hodd, decide_true, ite_true]
        omega
      · simp only [hodd, decide_false, Bool.false_eq_true, ite_false]
        omega

/-- Every positive integer `m < 2 ^ k` has `natToBits m` of length at most `k`. -/
theorem natToBits_length_le_of_lt_two_pow :
    ∀ {k m : Nat}, m < 2 ^ k → (natToBits m).length ≤ k
  | 0, m, hm => by
    have hm0 : m = 0 := by simpa using hm
    subst hm0
    simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hm => by
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      rw [pow_succ'] at hm
      omega
    have ih := natToBits_length_le_of_lt_two_pow hdiv
    simp only [natToBits, List.length_cons]
    omega

/-- The minimal binary encoding of `m` has length at most `Nat.log 2 m + 1`. -/
theorem natToBits_length_le (m : Nat) : (natToBits m).length ≤ Nat.log 2 m + 1 := by
  apply natToBits_length_le_of_lt_two_pow
  exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) m

/-- Fixed-width `k`-bit LSB-first binary encoding of `m`, padded on the right with `false`. -/
def natToBitsPad (k m : Nat) : Word :=
  (natToBits m).take k ++ List.replicate (k - (natToBits m).length) false

/-- `natToBitsPad k m` always has length exactly `k`. -/
@[simp] theorem natToBitsPad_length (k m : Nat) : (natToBitsPad k m).length = k := by
  simp only [natToBitsPad, List.length_append, List.length_take, List.length_replicate]
  omega

/-- Whenever `m < 2 ^ k`, `natToBitsPad k m` decodes back to `m`. -/
theorem natOfBits_natToBitsPad {k m : Nat} (hm : m < 2 ^ k) :
    natOfBits (natToBitsPad k m) = m := by
  have hle : (natToBits m).length ≤ k := natToBits_length_le_of_lt_two_pow hm
  unfold natToBitsPad
  rw [List.take_of_length_le hle, natOfBits_append_false, natOfBits_natToBits]

/-- Symmetric difference `|a - b|` of two natural numbers. -/
def natDist (a b : Nat) : Nat := if a ≤ b then b - a else a - b

/-- `natDist a b = 0` iff `a = b`. -/
theorem natDist_eq_zero_iff (a b : Nat) : natDist a b = 0 ↔ a = b := by
  unfold natDist
  split <;> omega

/-- If both `a` and `b` are strictly smaller than `M`, then so is `natDist a b`. -/
theorem natDist_lt_of_lt {a b M : Nat} (ha : a < M) (hb : b < M) : natDist a b < M := by
  unfold natDist
  split <;> omega

/-- Two natural numbers have the same remainder modulo `p` iff `p` divides their distance. -/
theorem mod_eq_iff_dvd_natDist (a b p : Nat) : a % p = b % p ↔ p ∣ natDist a b := by
  unfold natDist
  by_cases h : a ≤ b
  · simp only [h, ite_true]
    exact Nat.modEq_iff_dvd' h
  · simp only [h, ite_false]
    have h' : b ≤ a := by omega
    rw [eq_comm]
    exact Nat.modEq_iff_dvd' h'

/-- Length-prefixed pairing using the binary length of the first component:
`lenPrefixPair a b = pairWord (natToBits a.length) (a ++ b)`. -/
def lenPrefixPair (a b : Word) : Word :=
  pairWord (natToBits a.length) (a ++ b)

/-- The length of `lenPrefixPair a b` exceeds `|a| + |b|` by at most `2 * Nat.log 2 |a| + 3`. -/
theorem lenPrefixPair_length_le (a b : Word) :
    (lenPrefixPair a b).length ≤ a.length + b.length + 2 * Nat.log 2 a.length + 3 := by
  have hlog := natToBits_length_le a.length
  simp only [lenPrefixPair, pairWord_length, List.length_append]
  omega

/-- Taking `natOfBits (fstWord (lenPrefixPair a b))` bits of the payload recovers `a`. -/
theorem lenPrefixPair_fst (a b : Word) :
    (sndWord (lenPrefixPair a b)).take (natOfBits (fstWord (lenPrefixPair a b))) = a := by
  simp [lenPrefixPair, natOfBits_natToBits]

/-- Dropping `natOfBits (fstWord (lenPrefixPair a b))` bits of the payload recovers `b`. -/
theorem lenPrefixPair_snd (a b : Word) :
    (sndWord (lenPrefixPair a b)).drop (natOfBits (fstWord (lenPrefixPair a b))) = b := by
  simp [lenPrefixPair, natOfBits_natToBits]

/-! ## Section 2: Concrete Horner Evaluation and Reed–Solomon Polynomial Isolation over `ZMod p` -/

/-- Concrete Horner evaluation of the binary word `w` viewed as a polynomial over `ℤ / pℤ`
at the integer point `a`: computes `∑ i, w[i] * a^i (mod p)` in `O(|w|)` modular operations
(returning `0` when the modulus `p` is `0`). -/
def hornerMod (p a : Nat) : Word → Nat
  | [] => 0
  | b :: bs => if p = 0 then 0 else ((if b then 1 else 0) + a * hornerMod p a bs) % p

/-- Whenever `0 < p`, `hornerMod p a w < p`. -/
theorem hornerMod_lt {p : Nat} (hp : 0 < p) (a : Nat) : ∀ w : Word, hornerMod p a w < p
  | [] => hp
  | _ :: _ => by
    have hne : p ≠ 0 := by omega
    simp only [hornerMod, hne, ite_false]
    exact Nat.mod_lt _ hp

/-- The polynomial over `ZMod p` whose `i`-th coefficient is the `i`-th bit of `w`. -/
noncomputable def polyOfWord (p : Nat) : Word → Polynomial (ZMod p)
  | [] => 0
  | b :: bs => Polynomial.C (if b then 1 else 0) + Polynomial.X * polyOfWord p bs

/-- The polynomial over `ZMod p` associated to a fixed-length Boolean vector `x : BinVec n`. -/
noncomputable def polyOfBits (p : Nat) {n : Nat} (x : BinVec n) : Polynomial (ZMod p) :=
  polyOfWord p (List.ofFn x)

/-- Exact formula for the `i`-th coefficient of `polyOfWord p w`. -/
theorem coeff_polyOfWord (p : Nat) :
    ∀ (w : Word) (i : Nat),
      (polyOfWord p w).coeff i = if h : i < w.length then (if w[i] then 1 else 0) else 0
  | [], i => by simp [polyOfWord]
  | b :: bs, 0 => by
    cases b <;> simp [polyOfWord]
  | b :: bs, i + 1 => by
    simp only [polyOfWord, Polynomial.coeff_add, Polynomial.coeff_C_succ, zero_add,
      Polynomial.coeff_X_mul, coeff_polyOfWord p bs i, List.length_cons, Nat.add_lt_add_iff_right]
    by_cases h : i < bs.length
    · simp [h]
    · simp [h]

/-- Every `polyOfWord p w` has degree strictly less than `w.length` (hence `natDegree ≤ w.length - 1`). -/
theorem natDegree_polyOfWord_le (p : Nat) (w : Word) :
    (polyOfWord p w).natDegree ≤ w.length - 1 := by
  rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
  intro m hm
  rw [coeff_polyOfWord]
  have hnot : ¬ m < w.length := by omega
  simp [hnot]

/-- For `2 ≤ p`, distinct same-length binary words map to distinct polynomials over `ZMod p`. -/
theorem polyOfWord_injective_of_length_eq {p : Nat} (hp : 2 ≤ p) {x y : Word}
    (hlen : x.length = y.length) (hpoly : polyOfWord p x = polyOfWord p y) : x = y := by
  have : NeZero p := ⟨by omega⟩
  have h10 : (1 : ZMod p) ≠ 0 := by
    intro h
    have hval := congrArg ZMod.val h
    rw [ZMod.val_one_eq_one_mod, ZMod.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
    exact one_ne_zero hval
  apply List.ext_getElem hlen
  intro i hi1 hi2
  have hc := congrArg (fun f => f.coeff i) hpoly
  rw [coeff_polyOfWord, coeff_polyOfWord] at hc
  simp only [hi1, hi2, dite_true] at hc
  cases hx : x[i] <;> cases hy : y[i]
  · rfl
  · simp [hx, hy] at hc
    exact absurd hc.symm h10
  · simp [hx, hy] at hc
    exact absurd hc h10
  · rfl

/-- Concrete Horner evaluation `hornerMod p a w` matches `Polynomial.eval` of `polyOfWord p w`
over `ZMod p` whenever `0 < p`. -/
theorem cast_hornerMod_eq_eval_polyOfWord {p : Nat} (hp : 0 < p) (a : Nat) :
    ∀ w : Word, ((hornerMod p a w : Nat) : ZMod p) = (polyOfWord p w).eval (a : ZMod p)
  | [] => by simp [hornerMod, polyOfWord]
  | b :: bs => by
    have hne : p ≠ 0 := by omega
    have ih := cast_hornerMod_eq_eval_polyOfWord hp a bs
    simp only [hornerMod, hne, ite_false, polyOfWord, Polynomial.eval_add, Polynomial.eval_C,
      Polynomial.eval_mul, Polynomial.eval_X, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, ih]
    cases b <;> simp

/-- For `0 < p`, two words have equal Horner evaluations mod `p` iff their polynomials over `ZMod p`
take the same value at `(a : ZMod p)`. -/
theorem hornerMod_eq_iff_eval_eq {p : Nat} (hp : 0 < p) (a : Nat) (x y : Word) :
    hornerMod p a x = hornerMod p a y ↔
      (polyOfWord p x).eval (a : ZMod p) = (polyOfWord p y).eval (a : ZMod p) := by
  have : NeZero p := ⟨by omega⟩
  rw [← cast_hornerMod_eq_eval_polyOfWord hp, ← cast_hornerMod_eq_eval_polyOfWord hp]
  constructor
  · intro h
    rw [h]
  · intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast, ZMod.val_natCast,
      Nat.mod_eq_of_lt (hornerMod_lt hp a x), Nat.mod_eq_of_lt (hornerMod_lt hp a y)] at hv
    exact hv

/-- The set of evaluation points `a : ZMod p` at which two `n`-bit vectors `x` and `y` collide
under Horner evaluation modulo `p`. -/
def rsCollideSet (p : Nat) [NeZero p] {n : Nat} (x y : BinVec n) : Finset (ZMod p) :=
  Finset.univ.filter fun a : ZMod p =>
    hornerMod p a.val (List.ofFn x) = hornerMod p a.val (List.ofFn y)

/-- **Root-counting collision bound.** For any prime `p` and any two distinct `n`-bit vectors
`x ≠ y`, at most `n - 1` points `a ∈ ZMod p` satisfy `hornerMod p a x = hornerMod p a y`. -/
theorem card_rsCollideSet_le {p : Nat} (hp : p.Prime) {n : Nat} {x y : BinVec n} (hxy : x ≠ y) :
    have : NeZero p := ⟨hp.ne_zero⟩
    (rsCollideSet p x y).card ≤ n - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  let f : Polynomial (ZMod p) := polyOfBits p x - polyOfBits p y
  have hf_ne : f ≠ 0 := by
    intro h0
    have heq : polyOfWord p (List.ofFn x) = polyOfWord p (List.ofFn y) := sub_eq_zero.mp h0
    have hlist : List.ofFn x = List.ofFn y :=
      polyOfWord_injective_of_length_eq hp.two_le (by simp) heq
    exact hxy (List.ofFn_injective hlist)
  have hsub : rsCollideSet p x y ⊆ f.roots.toFinset := by
    intro a ha
    simp only [rsCollideSet, Finset.mem_filter, Finset.mem_univ, true_and] at ha
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf_ne, Polynomial.IsRoot.def]
    have heval := (hornerMod_eq_iff_eval_eq hp.pos a.val (List.ofFn x) (List.ofFn y)).mp ha
    simp only [ZMod.natCast_zmod_val] at heval
    simp [f, polyOfBits, heval]
  have hdeg : f.natDegree ≤ n - 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ ?_)
    · simpa [polyOfBits] using natDegree_polyOfWord_le p (List.ofFn x)
    · simpa [polyOfBits] using natDegree_polyOfWord_le p (List.ofFn y)
  calc
    (rsCollideSet p x y).card ≤ f.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ f.roots.card := Multiset.toFinset_card_le f.roots
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ n - 1 := hdeg

/-- Point `a` Reed–Solomon isolates `x` inside `S` modulo `p` when no other element of `S` has
the same Horner evaluation at `a` modulo `p`. -/
def RSIsolates (p a : Nat) {n : Nat} (S : Finset (BinVec n)) (x : BinVec n) : Prop :=
  ∀ y ∈ S, hornerMod p a (List.ofFn y) = hornerMod p a (List.ofFn x) → y = x

/-- Whenever a prime `p` exceeds `(n - 1) * (S.card - 1)`, every `x ∈ S` has an isolating point
`a : ZMod p` under Horner evaluation modulo `p`. -/
theorem exists_rsIsolates_of_prime_gt {p n : Nat} (hp : p.Prime) (S : Finset (BinVec n))
    (hcard : (n - 1) * (S.card - 1) < p) {x : BinVec n} (hx : x ∈ S) :
    have : NeZero p := ⟨hp.ne_zero⟩
    ∃ a : ZMod p, RSIsolates p a.val S x := by
  have : NeZero p := ⟨hp.ne_zero⟩
  let bad : Finset (ZMod p) := (S.erase x).biUnion (fun y => rsCollideSet p y x)
  have hbad_le : bad.card ≤ (n - 1) * (S.card - 1) := by
    calc
      bad.card ≤ ∑ y ∈ S.erase x, (rsCollideSet p y x).card := Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S.erase x, (n - 1) := by
        apply Finset.sum_le_sum
        intro y hy
        exact card_rsCollideSet_le hp (Finset.ne_of_mem_erase hy)
      _ = (S.erase x).card * (n - 1) := by simp
      _ = (n - 1) * (S.card - 1) := by
        rw [Finset.card_erase_of_mem hx, Nat.mul_comm]
  have hlt : bad.card < (Finset.univ : Finset (ZMod p)).card := by
    rw [Finset.card_univ, ZMod.card]
    omega
  obtain ⟨a, _, ha_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  refine ⟨a, fun y hy heq => ?_⟩
  by_contra hne
  apply ha_not
  simp only [bad, Finset.mem_biUnion, Finset.mem_erase, rsCollideSet, Finset.mem_filter,
    Finset.mem_univ, true_and]
  exact ⟨y, ⟨hne, hy⟩, heq⟩

/-- **Flagship Combinatorial Engine 1A: Deterministic Advice-Free Reed–Solomon Isolation.**
For every `n ≥ 1` and every nonempty set `S ⊆ {0, 1}^n`, Bertrand's postulate supplies a prime `p`
with `n * |S| < p ≤ 2 * (n * |S|)` such that every `x ∈ S` has an evaluation point `a : ZMod p`
whose Horner value `hornerMod p a.val x` uniquely identifies `x` among all elements of `S`. -/
theorem bfl01_deterministic_rs_isolation {n : Nat} (hn : 1 ≤ n) (S : Finset (BinVec n))
    (hS : 1 ≤ S.card) :
    ∃ p : Nat, p.Prime ∧ n * S.card < p ∧ p ≤ 2 * (n * S.card) ∧
      ∀ x ∈ S, ∃ a : Nat, a < p ∧ RSIsolates p a S x := by
  have hns_ne : n * S.card ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  obtain ⟨p, hp_prime, hp_gt, hp_le⟩ := Nat.exists_prime_lt_and_le_two_mul (n * S.card) hns_ne
  have hgt_prod : (n - 1) * (S.card - 1) < p := by
    have hle : (n - 1) * (S.card - 1) ≤ n * S.card :=
      Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le S.card 1)
    omega
  refine ⟨p, hp_prime, hp_gt, hp_le, fun x hx => ?_⟩
  have : NeZero p := ⟨hp_prime.ne_zero⟩
  obtain ⟨a, ha⟩ := exists_rsIsolates_of_prime_gt hp_prime S hgt_prod hx
  exact ⟨a.val, ZMod.val_lt a, ha⟩

/-- Elementary binary logarithm bound for products: `Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1`. -/
theorem nat_log2_mul_le (a b : Nat) : Nat.log 2 (a * b) ≤ Nat.log 2 a + Nat.log 2 b + 1 := by
  by_cases ha : a = 0
  · subst ha; simp
  by_cases hb : b = 0
  · subst hb; simp
  have hlt_a : a < 2 ^ (Nat.log 2 a + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
  have hlt_b : b < 2 ^ (Nat.log 2 b + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) b
  have hmul : a * b < 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by
    calc
      a * b < 2 ^ (Nat.log 2 a + 1) * 2 ^ (Nat.log 2 b + 1) :=
        Nat.mul_lt_mul_of_lt_of_lt hlt_a hlt_b
      _ = 2 ^ ((Nat.log 2 a + 1) + (Nat.log 2 b + 1)) := (pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log 2 a + Nat.log 2 b + 2) := by ring_nf
  have hle : Nat.log 2 (a * b) < Nat.log 2 a + Nat.log 2 b + 2 :=
    (Nat.log_lt_iff_lt_pow (by decide : 1 < 2) (Nat.mul_ne_zero ha hb)).mpr hmul
  omega

/-- **Reed–Solomon bit-length bounds.** For a prime `p ≤ 2 * (n * s)`, the bit width
`k = (natToBits p).length` satisfies `k ≤ Nat.log 2 s + Nat.log 2 n + 3`; thus specifying
`(p, a, v)` uses at most `3 * Nat.log 2 s + 3 * Nat.log 2 n + 9` bits, and for a fixed prime `p`,
specifying `(a, v)` uses at most `2 * Nat.log 2 s + 2 * Nat.log 2 n + 6` bits. -/
theorem bfl01_rs_bit_length_bounds {n s p : Nat} (hp_le : p ≤ 2 * (n * s)) :
    let k := (natToBits p).length
    k ≤ Nat.log 2 s + Nat.log 2 n + 3 ∧
      3 * k ≤ 3 * Nat.log 2 s + 3 * Nat.log 2 n + 9 ∧
      2 * k ≤ 2 * Nat.log 2 s + 2 * Nat.log 2 n + 6 := by
  intro k
  have hk_log : k ≤ Nat.log 2 p + 1 := natToBits_length_le p
  have hp_log : Nat.log 2 p ≤ Nat.log 2 (2 * (n * s)) := Nat.log_mono_right hp_le
  have h2_log : Nat.log 2 (2 * (n * s)) ≤ Nat.log 2 (n * s) + 1 := by
    by_cases h0 : n * s = 0
    · rw [h0]; simp
    · rw [Nat.mul_comm 2, Nat.log_mul_base (by decide : 1 < 2) h0]
  have hns_log : Nat.log 2 (n * s) ≤ Nat.log 2 n + Nat.log 2 s + 1 := nat_log2_mul_le n s
  have hk : k ≤ Nat.log 2 s + Nat.log 2 n + 3 := by omega
  exact ⟨hk, by omega, by omega⟩

/-! ## Section 3: Deterministic Prime-Modulus Isolation (`2 log₂ |S| + O(log n)` Bits, Zero Advice) -/

/-- Any positive integer `d < 2 ^ n` has strictly fewer than `n` distinct prime factors. -/
theorem card_primeFactors_lt_of_lt_two_pow {d n : Nat} (hd_pos : 0 < d) (hd_lt : d < 2 ^ n) :
    d.primeFactors.card < n := by
  have hpow : 2 ^ d.primeFactors.card ≤ d := by
    calc
      2 ^ d.primeFactors.card = ∏ _p ∈ d.primeFactors, 2 := by simp
      _ ≤ ∏ p ∈ d.primeFactors, p := by
        apply Finset.prod_le_prod
        intro p hp
        exact (Nat.prime_of_mem_primeFactors hp).two_le
      _ ≤ d := Nat.le_of_dvd hd_pos (Nat.prod_primeFactors_dvd d)
  have hpow_lt : 2 ^ d.primeFactors.card < 2 ^ n := lt_of_le_of_lt hpow hd_lt
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow_lt

/-- Pure-`ℕ` Chebyshev prime-counting inequality: for every `B ≥ 1`,
`2 ^ B ≤ (B + 1) * B ^ π(B)`. Derived directly from `Chebyshev.two_pow_le_mul_lcmUpto` and
`Nat.lcmUpto_eq_prod_pow_log`, without real logarithms. -/
theorem two_pow_le_mul_pow_primeCounting {B : Nat} (hB : 1 ≤ B) :
    2 ^ B ≤ (B + 1) * B ^ Nat.primeCounting B := by
  have hlcm_le : Nat.lcmUpto B ≤ B ^ Nat.primeCounting B := by
    rw [Nat.lcmUpto_eq_prod_pow_log]
    have hcard : (Nat.primesLE B).card = Nat.primeCounting B := by
      rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
        Nat.count_eq_card_filter_range]
    calc
      ∏ p ∈ Nat.primesLE B, p ^ Nat.log p B ≤ ∏ _p ∈ Nat.primesLE B, B := by
        apply Finset.prod_le_prod
        intro p _
        exact Nat.pow_log_le_self p (by omega)
      _ = B ^ (Nat.primesLE B).card := by simp
      _ = B ^ Nat.primeCounting B := by rw [hcard]
  exact le_trans (Chebyshev.two_pow_le_mul_lcmUpto B) (Nat.mul_le_mul_left (B + 1) hlcm_le)

/-- Power-of-two specialization of the pure-`ℕ` Chebyshev bound: whenever
`b * (m + 1) + 1 < 2 ^ b`, there are strictly more than `m` primes at most `2 ^ b`. -/
theorem lt_primeCounting_two_pow_of_lt {b m : Nat} (h : b * (m + 1) + 1 < 2 ^ b) :
    m < Nat.primeCounting (2 ^ b) := by
  by_contra hle
  push Not at hle
  have hB : 1 ≤ 2 ^ b := Nat.one_le_pow b 2 (by decide)
  have hcheb := two_pow_le_mul_pow_primeCounting hB
  have hB1 : 2 ^ b + 1 ≤ 2 ^ (b + 1) := by
    rw [pow_succ']
    have h2 : 1 ≤ 2 ^ b := hB
    omega
  have hpow_le : (2 ^ b) ^ Nat.primeCounting (2 ^ b) ≤ (2 ^ b) ^ m :=
    Nat.pow_le_pow_right hB hle
  have hchain : 2 ^ (2 ^ b) ≤ 2 ^ (b * (m + 1) + 1) := by
    calc
      2 ^ (2 ^ b) ≤ (2 ^ b + 1) * (2 ^ b) ^ Nat.primeCounting (2 ^ b) := hcheb
      _ ≤ 2 ^ (b + 1) * (2 ^ b) ^ m := Nat.mul_le_mul hB1 hpow_le
      _ = 2 ^ (b + 1) * 2 ^ (b * m) := by rw [← pow_mul]
      _ = 2 ^ ((b + 1) + b * m) := (pow_add 2 _ _).symm
      _ = 2 ^ (b * (m + 1) + 1) := by ring_nf
  have hexp : 2 ^ b ≤ b * (m + 1) + 1 :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hchain
  omega

/-- Explicit prime bit-width `bflPrimeBits n s` sufficient to guarantee more than `n * s` primes
strictly below `2 ^ (bflPrimeBits n s)`. -/
def bflPrimeBits (n s : Nat) : Nat :=
  let L := Nat.log 2 (n * s + 1) + 1
  L + Nat.log 2 L + 4

/-- `bflPrimeBits n s` is always at least `5`. -/
theorem five_le_bflPrimeBits (n s : Nat) : 5 ≤ bflPrimeBits n s := by
  dsimp only [bflPrimeBits]
  omega

/-- Every prime at most `2 ^ (bflPrimeBits n s)` is strictly less than `2 ^ (bflPrimeBits n s)`. -/
theorem prime_lt_two_pow_of_le {b p : Nat} (hb : 2 ≤ b) (hp : p.Prime) (hle : p ≤ 2 ^ b) :
    p < 2 ^ b := by
  rcases Nat.lt_or_eq_of_le hle with hlt | rfl
  · exact hlt
  · exfalso
    have h2 : 2 ∣ 2 ^ b := dvd_pow_self 2 (by omega)
    have h4 : 4 ≤ 2 ^ b := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ b := Nat.pow_le_pow_right (by decide) hb
    rcases hp.eq_one_or_self_of_dvd 2 h2 with h1 | h2eq <;> omega

/-- There are strictly more than `n * s` primes at most `2 ^ (bflPrimeBits n s)`. -/
theorem mul_lt_primeCounting_bflPrimeBits (n s : Nat) :
    n * s < Nat.primeCounting (2 ^ bflPrimeBits n s) := by
  set L : Nat := Nat.log 2 (n * s + 1) + 1
  set b : Nat := L + Nat.log 2 L + 4
  change n * s < Nat.primeCounting (2 ^ b)
  apply lt_primeCounting_two_pow_of_lt
  have hns_lt : n * s + 1 < 2 ^ L := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n * s + 1)
  have hL_lt : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
  have hlogL_le : Nat.log 2 L ≤ L := Nat.log_le_self 2 L
  have hb_le : b ≤ 2 * L + 4 := by omega
  have hpow_hi : 8 * (L + 1) ≤ 2 ^ (Nat.log 2 L + 4) := by
    have h1 : 2 ^ (Nat.log 2 L + 4) = 8 * 2 ^ (Nat.log 2 L + 1) := by
      rw [show Nat.log 2 L + 4 = (Nat.log 2 L + 1) + 3 by omega, pow_add]
      ring
    rw [h1]
    exact Nat.mul_le_mul_left 8 (Nat.succ_le_of_lt hL_lt)
  have hpow_b : 2 ^ b = 2 ^ L * 2 ^ (Nat.log 2 L + 4) := by
    change 2 ^ (L + Nat.log 2 L + 4) = 2 ^ L * 2 ^ (Nat.log 2 L + 4)
    rw [Nat.add_assoc, pow_add]
  have hmul_le : (n * s + 2) * (8 * (L + 1)) ≤ 2 ^ b := by
    rw [hpow_b]
    exact Nat.mul_le_mul (Nat.succ_le_of_lt hns_lt) hpow_hi
  have hquad : b * (n * s + 1) + 1 < (n * s + 2) * (8 * (L + 1)) := by
    have h1 : b * (n * s + 1) ≤ (2 * L + 4) * (n * s + 1) := Nat.mul_le_mul_right _ hb_le
    have h3 : (2 * L + 4) * (n * s + 1) ≤ (8 * (L + 1)) * (n * s + 1) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (n * s + 2) * (8 * (L + 1)) = (8 * (L + 1)) * (n * s + 1) + 8 * (L + 1) := by ring
    omega
  exact lt_of_lt_of_le hquad hmul_le

/-- Logarithmic upper bound on `bflPrimeBits n s`: whenever `1 ≤ n`, `1 ≤ s`, and `s ≤ 2 ^ n`,
`bflPrimeBits n s ≤ Nat.log 2 s + 2 * Nat.log 2 n + 10`. -/
theorem bflPrimeBits_le {n s : Nat} (hn : 1 ≤ n) (hs : 1 ≤ s) (hs_le : s ≤ 2 ^ n) :
    bflPrimeBits n s ≤ Nat.log 2 s + 2 * Nat.log 2 n + 10 := by
  dsimp only [bflPrimeBits]
  set L : Nat := Nat.log 2 (n * s + 1) + 1
  have hns_pos : 1 ≤ n * s := Nat.mul_pos hn hs
  have hns1_le : n * s + 1 ≤ n * s * 2 := by omega
  have hlog_ns1 : Nat.log 2 (n * s + 1) ≤ Nat.log 2 n + Nat.log 2 s + 2 := by
    have h1 : Nat.log 2 (n * s + 1) ≤ Nat.log 2 (n * s * 2) := Nat.log_mono_right hns1_le
    have h2 : Nat.log 2 (n * s * 2) = Nat.log 2 (n * s) + 1 :=
      Nat.log_mul_base (by decide : 1 < 2) (by omega)
    have h3 : Nat.log 2 (n * s) ≤ Nat.log 2 n + Nat.log 2 s + 1 := nat_log2_mul_le n s
    omega
  have hlog_s_le : Nat.log 2 s ≤ n := by
    calc
      Nat.log 2 s ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hs_le
      _ = n := Nat.log_pow (by decide : 1 < 2) n
  have hlog_n_le : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  have hL_le_8n : L ≤ n * 2 * 2 * 2 := by omega
  have hlogL_le : Nat.log 2 L ≤ Nat.log 2 n + 3 := by
    have h1 : Nat.log 2 L ≤ Nat.log 2 (n * 2 * 2 * 2) := Nat.log_mono_right hL_le_8n
    have h2 : Nat.log 2 (n * 2 * 2 * 2) = Nat.log 2 n + 3 := by
      rw [Nat.log_mul_base (by decide : 1 < 2) (by omega),
        Nat.log_mul_base (by decide : 1 < 2) (by omega),
        Nat.log_mul_base (by decide : 1 < 2) (by omega)]
    omega
  omega

/-- Prime `p` isolates `x` inside `S` when no other `y ∈ S` has the same residue modulo `p`. -/
def PrimeIsolates (p : Nat) {n : Nat} (S : Finset (BinVec n)) (x : BinVec n) : Prop :=
  ∀ y ∈ S, natOfBits (List.ofFn y) % p = natOfBits (List.ofFn x) % p → y = x

/-- **Flagship Combinatorial Engine 1B: Deterministic Advice-Free Prime-Modulus Isolation.**
For every `n ≥ 1`, every set `S ⊆ {0, 1}^n`, and every `x ∈ S`, there exists a prime
`p < 2 ^ bflPrimeBits n S.card` whose single residue `natOfBits (List.ofFn x) % p` uniquely
identifies `x` among all elements of `S`. -/
theorem bfl01_deterministic_prime_isolation {n : Nat} (hn : 1 ≤ n) (S : Finset (BinVec n))
    {x : BinVec n} (hx : x ∈ S) :
    ∃ p : Nat, p.Prime ∧ p < 2 ^ bflPrimeBits n S.card ∧ PrimeIsolates p S x := by
  let bad : Finset Nat :=
    (S.erase x).biUnion fun y =>
      (natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x))).primeFactors
  have hbad_le : bad.card ≤ (n - 1) * (S.card - 1) := by
    calc
      bad.card ≤ ∑ y ∈ S.erase x,
          (natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x))).primeFactors.card :=
        Finset.card_biUnion_le
      _ ≤ ∑ _y ∈ S.erase x, (n - 1) := by
        apply Finset.sum_le_sum
        intro y hy
        have hne : y ≠ x := Finset.ne_of_mem_erase hy
        have hval_ne : natOfBits (List.ofFn y) ≠ natOfBits (List.ofFn x) := by
          intro heq
          exact hne (List.ofFn_injective (natOfBits_injective_of_length_eq (by simp) heq))
        have hpos : 0 < natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x)) :=
          Nat.pos_of_ne_zero (mt (natDist_eq_zero_iff _ _).mp hval_ne)
        have hlt : natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x)) < 2 ^ n :=
          natDist_lt_of_lt
            (by simpa using natOfBits_lt_two_pow (List.ofFn y))
            (by simpa using natOfBits_lt_two_pow (List.ofFn x))
        have hcard := card_primeFactors_lt_of_lt_two_pow hpos hlt
        omega
      _ = (S.erase x).card * (n - 1) := by simp
      _ = (n - 1) * (S.card - 1) := by
        rw [Finset.card_erase_of_mem hx, Nat.mul_comm]
  have hprimes_card : (Nat.primesLE (2 ^ bflPrimeBits n S.card)).card =
      Nat.primeCounting (2 ^ bflPrimeBits n S.card) := by
    rw [Nat.primesLE_eq_filter_range, Nat.primeCounting, Nat.primeCounting',
      Nat.count_eq_card_filter_range]
  have hlt : bad.card < (Nat.primesLE (2 ^ bflPrimeBits n S.card)).card := by
    rw [hprimes_card]
    have hgt := mul_lt_primeCounting_bflPrimeBits n S.card
    have hle : (n - 1) * (S.card - 1) ≤ n * S.card :=
      Nat.mul_le_mul (Nat.sub_le n 1) (Nat.sub_le S.card 1)
    omega
  obtain ⟨p, hp_mem, hp_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hp_prime : p.Prime := Nat.prime_of_mem_primesLE hp_mem
  have hp_le : p ≤ 2 ^ bflPrimeBits n S.card := Nat.le_of_mem_primesLE hp_mem
  have hp_lt : p < 2 ^ bflPrimeBits n S.card :=
    prime_lt_two_pow_of_le (le_trans (by decide : 2 ≤ 5) (five_le_bflPrimeBits n S.card))
      hp_prime hp_le
  refine ⟨p, hp_prime, hp_lt, fun y hy hmod => ?_⟩
  by_contra hne
  apply hp_not
  simp only [bad, Finset.mem_biUnion, Finset.mem_erase]
  have hval_ne : natOfBits (List.ofFn y) ≠ natOfBits (List.ofFn x) := by
    intro heq
    exact hne (List.ofFn_injective (natOfBits_injective_of_length_eq (by simp) heq))
  have hd_ne : natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x)) ≠ 0 :=
    mt (natDist_eq_zero_iff _ _).mp hval_ne
  have hdvd : p ∣ natDist (natOfBits (List.ofFn y)) (natOfBits (List.ofFn x)) :=
    (mod_eq_iff_dvd_natDist _ _ p).mp hmod
  exact ⟨y, ⟨hne, hy⟩, Nat.mem_primeFactors.mpr ⟨hp_prime, hdvd, hd_ne⟩⟩

/-- Equal-width binary payload `(p, r)` of exact length `2 * k`, where `k = (natToBits p).length`.
`halfFst` recovers `p` and `halfSnd` recovers `r` with zero delimiter overhead. -/
def primePairPayload (p r : Nat) : Word :=
  let k := (natToBits p).length
  natToBitsPad k p ++ natToBitsPad k r

/-- `halfFst` of `primePairPayload p r` decodes back to `p`. -/
theorem natOfBits_halfFst_primePairPayload (p r : Nat) :
    natOfBits (halfFst (primePairPayload p r)) = p := by
  unfold primePairPayload
  rw [halfFst_append_of_length_eq (by simp)]
  have hlt : p < 2 ^ (natToBits p).length := by
    have h := natOfBits_lt_two_pow (natToBits p)
    rwa [natOfBits_natToBits] at h
  exact natOfBits_natToBitsPad hlt

/-- Whenever `r < p`, `halfSnd` of `primePairPayload p r` decodes back to `r`. -/
theorem natOfBits_halfSnd_primePairPayload {p r : Nat} (hr : r < p) :
    natOfBits (halfSnd (primePairPayload p r)) = r := by
  unfold primePairPayload
  rw [halfSnd_append_of_length_eq (by simp)]
  have hp_lt : p < 2 ^ (natToBits p).length := by
    have h := natOfBits_lt_two_pow (natToBits p)
    rwa [natOfBits_natToBits] at h
  exact natOfBits_natToBitsPad (lt_trans hr hp_lt)

/-- **Exact `2 log₂ |S| + O(log n)` prime-pair payload length.** For every `n ≥ 1`, every
`S ⊆ {0, 1}^n`, and every `x ∈ S`, there is a prime `p` isolating `x` in `S` whose zero-overhead
payload `primePairPayload p (natOfBits (List.ofFn x) % p)` has length at most
`2 * Nat.log 2 S.card + 4 * Nat.log 2 n + 20` (and at most `6 * n + 20`). -/
theorem bfl01_prime_pair_encoding_length {n : Nat} (hn : 1 ≤ n) (S : Finset (BinVec n))
    {x : BinVec n} (hx : x ∈ S) :
    ∃ p : Nat, p.Prime ∧ PrimeIsolates p S x ∧
      (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤
        2 * Nat.log 2 S.card + 4 * Nat.log 2 n + 20 ∧
      (primePairPayload p (natOfBits (List.ofFn x) % p)).length ≤ 6 * n + 20 := by
  obtain ⟨p, hp_prime, hp_lt, hiso⟩ := bfl01_deterministic_prime_isolation hn S hx
  have hs_pos : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hs_le : S.card ≤ 2 ^ n := by
    calc
      S.card ≤ (Finset.univ : Finset (BinVec n)).card := Finset.card_le_univ S
      _ = 2 ^ n := by simp [Fintype.card_pi]
  have hk_le : (natToBits p).length ≤ bflPrimeBits n S.card :=
    natToBits_length_le_of_lt_two_pow hp_lt
  have hb_le : bflPrimeBits n S.card ≤ Nat.log 2 S.card + 2 * Nat.log 2 n + 10 :=
    bflPrimeBits_le hn hs_pos hs_le
  have hlen : (primePairPayload p (natOfBits (List.ofFn x) % p)).length = 2 * (natToBits p).length := by
    simp [primePairPayload, two_mul]
  have hlog_s : Nat.log 2 S.card ≤ n := by
    calc
      Nat.log 2 S.card ≤ Nat.log 2 (2 ^ n) := Nat.log_mono_right hs_le
      _ = n := Nat.log_pow (by decide : 1 < 2) n
  have hlog_n : Nat.log 2 n ≤ n := Nat.log_le_self 2 n
  refine ⟨p, hp_prime, hiso, ?_, ?_⟩ <;> omega

/-! ## Section 4: Clocked Word Programs (`PolyBound`, `WordProg`, `InP`, `InNP`) -/

/-- Explicit monotone polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`, parameterized by its
leading multiplicative coefficient `coeff` and polynomial degree `deg`. -/
structure PolyBound where
  -- Leading multiplicative coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n ↦ n + 1`. -/
def PolyBound.lin : PolyBound := ⟨1, 1⟩

/-- Pointwise upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound :=
  ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- Exact product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Upper-bounding composition of two `PolyBound`s. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, q.deg * p.deg⟩

/-- Monotonicity of `PolyBound.eval` in the input length. -/
theorem PolyBound.mono (p : PolyBound) {a b : Nat} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  unfold PolyBound.eval
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.deg)

/-- Evaluation of a constant bound. -/
@[simp] theorem PolyBound.eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.eval, PolyBound.const]

/-- Evaluation of the linear bound. -/
@[simp] theorem PolyBound.eval_lin (n : Nat) : PolyBound.lin.eval n = n + 1 := by
  simp [PolyBound.eval, PolyBound.lin]

/-- The sum bound dominates the sum of evaluations. -/
theorem PolyBound.eval_add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have h1 : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_left _ _)
  have h2 : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ h1) (Nat.mul_le_mul_left _ h2)

/-- The product bound equals the product of evaluations. -/
theorem PolyBound.eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold PolyBound.eval PolyBound.mul
  rw [pow_add]
  ring

/-- The composition bound dominates the composed evaluation. -/
theorem PolyBound.eval_comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have h1 : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    have hpow : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
    nlinarith
  have h2 : (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg ≤
      ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
    Nat.pow_le_pow_left h1 p.deg
  calc
    p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
        ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg := Nat.mul_le_mul_left _ h2
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (q.deg * p.deg) := by
      rw [mul_pow, ← pow_mul, mul_assoc]

/-- Concrete Cobham-style polynomial-time word-program algebra with identity, constants,
composition, self-delimiting pairing/projections, conditionals, concatenation, prefix
taking/dropping, half-splitting, equality/length predicates, binary modular remainder (`modW`),
Horner evaluation (`hornerModW`), length-clamped bounded iteration (`iter`), and unary product
length (`mulLen`). -/
inductive WordProg : Type where
  -- Identity word map `w ↦ w`.
  | id : WordProg
  -- Constant word map `_ ↦ w`.
  | const : Word → WordProg
  -- Sequential composition `w ↦ p (q w)`.
  | comp : WordProg → WordProg → WordProg
  -- Self-delimiting pair `w ↦ pairWord (p w) (q w)`.
  | pair : WordProg → WordProg → WordProg
  -- First projection of `pairWord`.
  | fst : WordProg
  -- Second projection of `pairWord`.
  | snd : WordProg
  -- Conditional branch on `wordToBool (c w)`.
  | ite : WordProg → WordProg → WordProg → WordProg
  -- Concatenation `w ↦ p w ++ q w`.
  | app : WordProg → WordProg → WordProg
  -- Prefix taking `w ↦ (q w).take (natOfBits (p w))`.
  | takeBin : WordProg → WordProg → WordProg
  -- Prefix dropping `w ↦ (q w).drop (natOfBits (p w))`.
  | dropBin : WordProg → WordProg → WordProg
  -- First half `w ↦ halfFst w`.
  | halfFst : WordProg
  -- Second half `w ↦ halfSnd w`.
  | halfSnd : WordProg
  -- Equality test `w ↦ [decide (p w = q w)]`.
  | eqW : WordProg → WordProg → WordProg
  -- Length-equality test `w ↦ [decide ((p w).length = (q w).length)]`.
  | lenEq : WordProg → WordProg → WordProg
  -- Length-inequality test `w ↦ [decide ((p w).length < (q w).length)]`.
  | lenLt : WordProg → WordProg → WordProg
  -- Binary remainder `w ↦ natToBits (natOfBits (p w) % natOfBits (q w))`.
  | modW : WordProg → WordProg → WordProg
  -- Horner evaluation `w ↦ natToBits (hornerMod (natOfBits (p w)) (natOfBits (a w)) (x w))`.
  | hornerModW : WordProg → WordProg → WordProg → WordProg
  -- Length-clamped bounded iteration `iter bound clamp init step`: runs `|bound w|` steps,
  -- starting from `init w` and clamping the state to length `|clamp w|` after each step.
  | iter : WordProg → WordProg → WordProg → WordProg → WordProg
  -- Unary product length `w ↦ unary ((p w).length * (q w).length)`.
  | mulLen : WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Helper executing `k` length-clamped loop iterations of `stepFn`. -/
def iterEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, acc => acc.take clampLen
  | k + 1, acc =>
    let next := (stepFn (pairWord orig (pairWord (unary k) acc))).take clampLen
    iterEval stepFn orig clampLen k next

/-- Output length of `iterEval` is always bounded by `clampLen`. -/
theorem iterEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (acc : Word), (iterEval stepFn orig clampLen k acc).length ≤ clampLen
  | 0, acc => by simp [iterEval]
  | k + 1, acc => iterEval_length_le stepFn orig clampLen k _

/-- Functional semantics of a `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .comp p q, w => p.eval (q.eval w)
  | .pair p q, w => pairWord (p.eval w) (q.eval w)
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .ite c t e, w => if wordToBool (c.eval w) then t.eval w else e.eval w
  | .app p q, w => p.eval w ++ q.eval w
  | .takeBin p q, w => (q.eval w).take (natOfBits (p.eval w))
  | .dropBin p q, w => (q.eval w).drop (natOfBits (p.eval w))
  | .halfFst, w => BFL01.halfFst w
  | .halfSnd, w => BFL01.halfSnd w
  | .eqW p q, w => [decide (p.eval w = q.eval w)]
  | .lenEq p q, w => [decide ((p.eval w).length = (q.eval w).length)]
  | .lenLt p q, w => [decide ((p.eval w).length < (q.eval w).length)]
  | .modW p q, w => natToBits (natOfBits (p.eval w) % natOfBits (q.eval w))
  | .hornerModW p a x, w =>
      natToBits (hornerMod (natOfBits (p.eval w)) (natOfBits (a.eval w)) (x.eval w))
  | .iter b c i s, w => iterEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)
  | .mulLen p q, w => unary ((p.eval w).length * (q.eval w).length)

/-- Step-cost loop accumulator for `WordProg.iter`. -/
def iterStepCost (sEval : Word → Word) (sCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, acc => acc.length + 1
  | k + 1, acc =>
    let inp := pairWord orig (pairWord (unary k) acc)
    let next := (sEval inp).take clampLen
    sCost inp + clampLen + 1 + iterStepCost sEval sCost orig clampLen k next

/-- Explicit polynomial step-cost semantics of a `WordProg`. -/
def WordProg.cost : WordProg → Word → Nat
  | .id, w => w.length + 1
  | .const c, _ => c.length + 1
  | .comp p q, w => q.cost w + p.cost (q.eval w) + 1
  | .pair p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + (q.eval w).length + 2
  | .fst, w => w.length + 1
  | .snd, w => w.length + 1
  | .ite c t e, w =>
      c.cost w + (if wordToBool (c.eval w) then t.cost w else e.cost w) + 1
  | .app p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .takeBin p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .dropBin p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .halfFst, w => w.length + 1
  | .halfSnd, w => w.length + 1
  | .eqW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenEq p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenLt p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .modW p q, w =>
      p.cost w + q.cost w + ((p.eval w).length + 1) * ((q.eval w).length + 1) + 1
  | .hornerModW p a x, w =>
      p.cost w + a.cost w + x.cost w +
        ((x.eval w).length + 1) * ((p.eval w).length + 1) * ((p.eval w).length + 1) +
        (a.eval w).length + 1
  | .iter b c i s, w =>
      b.cost w + c.cost w + i.cost w +
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) + 1
  | .mulLen p q, w =>
      p.cost w + q.cost w + ((p.eval w).length + 1) * ((q.eval w).length + 1) + 1

/-- Boolean acceptance predicate of a `WordProg`. -/
def WordProg.accepts (p : WordProg) (w : Word) : Bool :=
  wordToBool (p.eval w)

/-- A program `p` is clocked by `T : PolyBound` when both its output length and step cost on every
word `w` are bounded by `T.eval w.length`. -/
def Clocked (p : WordProg) (T : PolyBound) : Prop :=
  ∀ w : Word, (p.eval w).length ≤ T.eval w.length ∧ p.cost w ≤ T.eval w.length

/-- Output length bound for `modW`: `|(natToBits (a % b))| ≤ |a| + |b|`. -/
theorem natToBits_mod_length_le (a b : Word) :
    (natToBits (natOfBits a % natOfBits b)).length ≤ a.length + b.length := by
  by_cases hb : natOfBits b = 0
  · rw [hb, Nat.mod_zero]
    have hlt := natOfBits_lt_two_pow a
    exact le_trans (natToBits_length_le_of_lt_two_pow hlt) (Nat.le_add_right _ _)
  · have hmod_lt : natOfBits a % natOfBits b < natOfBits b :=
      Nat.mod_lt _ (Nat.pos_of_ne_zero hb)
    have hlt : natOfBits a % natOfBits b < 2 ^ b.length :=
      lt_trans hmod_lt (natOfBits_lt_two_pow b)
    exact le_trans (natToBits_length_le_of_lt_two_pow hlt) (Nat.le_add_left _ _)

/-- Output length bound for `hornerModW`: `|(natToBits (hornerMod (natOfBits p) a x))| ≤ |p|`. -/
theorem natToBits_hornerMod_length_le (p : Word) (a : Nat) (x : Word) :
    (natToBits (hornerMod (natOfBits p) a x)).length ≤ p.length := by
  by_cases hp : natOfBits p = 0
  · cases x with
    | nil => simp [hornerMod, natToBits]
    | cons _ _ => simp [hornerMod, hp, natToBits]
  · exact natToBits_length_le_of_lt_two_pow
      (lt_trans (hornerMod_lt (Nat.pos_of_ne_zero hp) a x) (natOfBits_lt_two_pow p))

/-- Polynomial upper bound on `iterStepCost` when the step body is clocked by `Ts`. -/
theorem iterStepCost_le {s : WordProg} {Ts : PolyBound} (hs : Clocked s Ts) (orig : Word)
    (clampLen B : Nat) :
    ∀ (k : Nat) (acc : Word), k ≤ B → acc.length ≤ max clampLen B →
      iterStepCost s.eval s.cost orig clampLen k acc ≤
        (k + 1) * (Ts.eval (2 * orig.length + 2 * B + max clampLen B + 2) +
          max clampLen B + clampLen + 1) := by
  intro k
  induction k with
  | zero =>
    intro acc _ hacc
    simp only [iterStepCost, zero_add, one_mul]
    omega
  | succ k ih =>
    intro acc hk hacc
    simp only [iterStepCost]
    let inp := pairWord orig (pairWord (unary k) acc)
    have hinp_len : inp.length ≤ 2 * orig.length + 2 * B + max clampLen B + 2 := by
      simp only [inp, pairWord_length, unary_length]
      omega
    have hcost : s.cost inp ≤ Ts.eval (2 * orig.length + 2 * B + max clampLen B + 2) :=
      le_trans (hs inp).2 (Ts.mono hinp_len)
    have hnext_len : ((s.eval inp).take clampLen).length ≤ max clampLen B := by
      simp only [List.length_take]
      omega
    have hrec := ih ((s.eval inp).take clampLen) (by omega) hnext_len
    have hadd :
        (k + 2) * (Ts.eval (2 * orig.length + 2 * B + max clampLen B + 2) +
          max clampLen B + clampLen + 1) =
        (Ts.eval (2 * orig.length + 2 * B + max clampLen B + 2) +
          max clampLen B + clampLen + 1) +
        (k + 1) * (Ts.eval (2 * orig.length + 2 * B + max clampLen B + 2) +
          max clampLen B + clampLen + 1) := by ring
    change s.cost inp + clampLen + 1 +
        iterStepCost s.eval s.cost orig clampLen k ((s.eval inp).take clampLen) ≤ _
    linarith [hcost, hrec, hadd]

/-- **Universal polynomial clock for `WordProg`.** Every word program runs in polynomial time and
produces polynomially bounded output. -/
theorem WordProg.exists_clock (P : WordProg) : ∃ T : PolyBound, Clocked P T := by
  induction P with
  | id =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    simp [WordProg.eval, WordProg.cost]
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp [WordProg.eval, WordProg.cost]
  | fst =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    exact ⟨le_trans (fstWord_length_le w) (by simp), by simp [WordProg.cost]⟩
  | snd =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    exact ⟨le_trans (sndWord_length_le w) (by simp), by simp [WordProg.cost]⟩
  | halfFst =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    exact ⟨le_trans (halfFst_length_le w) (by simp), by simp [WordProg.cost]⟩
  | halfSnd =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    exact ⟨le_trans (halfSnd_length_le w) (by simp), by simp [WordProg.cost]⟩
  | comp p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tp.comp Tq).add (Tq.add (PolyBound.const 1)), fun w => ?_⟩
    have hq := hTq w
    have hp := hTp (q.eval w)
    have hcomp_eval : Tp.eval (q.eval w).length ≤ (Tp.comp Tq).eval w.length :=
      le_trans (Tp.mono hq.1) (Tp.eval_comp_le Tq w.length)
    have hsum1 := (Tp.comp Tq).eval_add_le (Tq.add (PolyBound.const 1)) w.length
    have hsum2 := Tq.eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at hsum2
    exact ⟨by simp only [WordProg.eval]; omega, by simp only [WordProg.cost]; omega⟩
  | pair p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 4 * (Tp.eval w.length + Tq.eval w.length) + 4 ≤
        (((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4)).eval w.length := by
      have h1 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, pairWord_length]; omega,
      by simp only [WordProg.cost]; omega⟩
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Tt, hTt⟩ := iht
    obtain ⟨Te, hTe⟩ := ihe
    refine ⟨Tc.add (Tt.add (Te.add (PolyBound.const 1))), fun w => ?_⟩
    have hc := hTc w
    have ht := hTt w
    have he := hTe w
    have h1 := Tc.eval_add_le (Tt.add (Te.add (PolyBound.const 1))) w.length
    have h2 := Tt.eval_add_le (Te.add (PolyBound.const 1)) w.length
    have h3 := Te.eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h3
    cases hcond : wordToBool (c.eval w)
    · simp only [WordProg.eval, WordProg.cost, hcond, Bool.false_eq_true, ite_false]
      exact ⟨by omega, by omega⟩
    · simp only [WordProg.eval, WordProg.cost, hcond, ite_true]
      exact ⟨by omega, by omega⟩
  | app p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_append]; omega,
      by simp only [WordProg.cost]; omega⟩
  | takeBin p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_take]; omega,
      by simp only [WordProg.cost]; omega⟩
  | dropBin p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_drop]; omega,
      by simp only [WordProg.cost]; omega⟩
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_singleton]; omega,
      by simp only [WordProg.cost]; omega⟩
  | lenEq p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_singleton]; omega,
      by simp only [WordProg.cost]; omega⟩
  | lenLt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hadd := Tp.eval_add_le Tq w.length
    have hU : 3 * (Tp.eval w.length + Tq.eval w.length) + 2 ≤
        (((PolyBound.const 3).mul (Tp.add Tq)).add (PolyBound.const 2)).eval w.length := by
      have h1 := ((PolyBound.const 3).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
      rw [PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_const] at h1
      omega
    exact ⟨by simp only [WordProg.eval, List.length_singleton]; omega,
      by simp only [WordProg.cost]; omega⟩
  | modW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    set S := Tp.add (Tq.add (PolyBound.const 1))
    refine ⟨(S.mul S).add ((PolyBound.const 2).mul S), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hS : Tp.eval w.length + Tq.eval w.length + 1 ≤ S.eval w.length := by
      dsimp only [S]
      have h1 := Tp.eval_add_le (Tq.add (PolyBound.const 1)) w.length
      have h2 := Tq.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at h2
      omega
    have hU : S.eval w.length * S.eval w.length + 2 * S.eval w.length ≤
        ((S.mul S).add ((PolyBound.const 2).mul S)).eval w.length := by
      have h1 := (S.mul S).eval_add_le ((PolyBound.const 2).mul S) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      omega
    have hlen : (natToBits (natOfBits (p.eval w) % natOfBits (q.eval w))).length ≤
        (p.eval w).length + (q.eval w).length := natToBits_mod_length_le _ _
    have hprod : ((p.eval w).length + 1) * ((q.eval w).length + 1) ≤
        S.eval w.length * S.eval w.length :=
      Nat.mul_le_mul (by omega) (by omega)
    exact ⟨by simp only [WordProg.eval]; omega, by simp only [WordProg.cost]; omega⟩
  | hornerModW p a x ihp iha ihx =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Ta, hTa⟩ := iha
    obtain ⟨Tx, hTx⟩ := ihx
    set S := Tp.add (Ta.add (Tx.add (PolyBound.const 1)))
    refine ⟨(S.mul (S.mul S)).add ((PolyBound.const 4).mul S), fun w => ?_⟩
    have hp := hTp w
    have ha := hTa w
    have hx := hTx w
    have hS : Tp.eval w.length + Ta.eval w.length + Tx.eval w.length + 1 ≤ S.eval w.length := by
      dsimp only [S]
      have h1 := Tp.eval_add_le (Ta.add (Tx.add (PolyBound.const 1))) w.length
      have h2 := Ta.eval_add_le (Tx.add (PolyBound.const 1)) w.length
      have h3 := Tx.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at h3
      omega
    have hU : S.eval w.length * (S.eval w.length * S.eval w.length) + 4 * S.eval w.length ≤
        ((S.mul (S.mul S)).add ((PolyBound.const 4).mul S)).eval w.length := by
      have h1 := (S.mul (S.mul S)).eval_add_le ((PolyBound.const 4).mul S) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      omega
    have hlen : (natToBits (hornerMod (natOfBits (p.eval w)) (natOfBits (a.eval w))
        (x.eval w))).length ≤ (p.eval w).length :=
      natToBits_hornerMod_length_le _ _ _
    have hcube :
        ((x.eval w).length + 1) * ((p.eval w).length + 1) * ((p.eval w).length + 1) ≤
          S.eval w.length * (S.eval w.length * S.eval w.length) := by
      have h1 : ((x.eval w).length + 1) * ((p.eval w).length + 1) ≤
          S.eval w.length * S.eval w.length := Nat.mul_le_mul (by omega) (by omega)
      have h2 := Nat.mul_le_mul h1 (show (p.eval w).length + 1 ≤ S.eval w.length by omega)
      linarith [mul_assoc (S.eval w.length) (S.eval w.length) (S.eval w.length)]
    exact ⟨by simp only [WordProg.eval]; omega, by simp only [WordProg.cost]; omega⟩
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Ti, hTi⟩ := ihi
    obtain ⟨Ts, hTs⟩ := ihs
    set M := Tb.add (Tc.add (Ti.add (PolyBound.lin.add (PolyBound.const 1))))
    set argB := (PolyBound.const 6).mul M
    set stepB := (Ts.comp argB).add ((PolyBound.const 3).mul M)
    refine ⟨(M.mul stepB).add ((PolyBound.const 4).mul M), fun w => ?_⟩
    have hb := hTb w
    have hc := hTc w
    have hi := hTi w
    have hM : Tb.eval w.length + Tc.eval w.length + Ti.eval w.length + w.length + 2 ≤
        M.eval w.length := by
      dsimp only [M]
      have h1 := Tb.eval_add_le (Tc.add (Ti.add (PolyBound.lin.add (PolyBound.const 1)))) w.length
      have h2 := Tc.eval_add_le (Ti.add (PolyBound.lin.add (PolyBound.const 1))) w.length
      have h3 := Ti.eval_add_le (PolyBound.lin.add (PolyBound.const 1)) w.length
      have h4 := PolyBound.lin.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_lin, PolyBound.eval_const] at h4
      omega
    have harg : 2 * w.length + 2 * M.eval w.length +
        max (c.eval w).length (M.eval w.length) + 2 ≤ argB.eval w.length := by
      have hmax : max (c.eval w).length (M.eval w.length) ≤ M.eval w.length := by omega
      simp only [argB, PolyBound.eval_mul, PolyBound.eval_const]
      omega
    have hstep :
        Ts.eval (2 * w.length + 2 * M.eval w.length +
          max (c.eval w).length (M.eval w.length) + 2) +
        max (c.eval w).length (M.eval w.length) + (c.eval w).length + 1 ≤
          stepB.eval w.length := by
      dsimp only [stepB]
      have hts : Ts.eval (2 * w.length + 2 * M.eval w.length +
          max (c.eval w).length (M.eval w.length) + 2) ≤ (Ts.comp argB).eval w.length :=
        le_trans (Ts.mono harg) (Ts.eval_comp_le argB w.length)
      have h1 := (Ts.comp argB).eval_add_le ((PolyBound.const 3).mul M) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      have hmax : max (c.eval w).length (M.eval w.length) ≤ M.eval w.length := by omega
      omega
    have hloop := iterStepCost_le hTs w (c.eval w).length (M.eval w.length)
      (b.eval w).length (i.eval w) (by omega) (by omega)
    have hloop_le :
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
          M.eval w.length * stepB.eval w.length :=
      le_trans hloop (Nat.mul_le_mul (by omega) hstep)
    have hU : M.eval w.length * stepB.eval w.length + 4 * M.eval w.length ≤
        ((M.mul stepB).add ((PolyBound.const 4).mul M)).eval w.length := by
      have h1 := (M.mul stepB).eval_add_le ((PolyBound.const 4).mul M) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      omega
    refine ⟨?_, ?_⟩
    · simp only [WordProg.eval]
      exact le_trans (iterEval_length_le s.eval w (c.eval w).length _ _) (by omega)
    · simp only [WordProg.cost]
      omega
  | mulLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    set S := Tp.add (Tq.add (PolyBound.const 1))
    refine ⟨(S.mul S).add ((PolyBound.const 2).mul S), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hS : Tp.eval w.length + Tq.eval w.length + 1 ≤ S.eval w.length := by
      dsimp only [S]
      have h1 := Tp.eval_add_le (Tq.add (PolyBound.const 1)) w.length
      have h2 := Tq.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at h2
      omega
    have hU : S.eval w.length * S.eval w.length + 2 * S.eval w.length ≤
        ((S.mul S).add ((PolyBound.const 2).mul S)).eval w.length := by
      have h1 := (S.mul S).eval_add_le ((PolyBound.const 2).mul S) w.length
      simp only [PolyBound.eval_mul, PolyBound.eval_const] at h1
      omega
    have hprod : ((p.eval w).length + 1) * ((q.eval w).length + 1) ≤
        S.eval w.length * S.eval w.length :=
      Nat.mul_le_mul (by omega) (by omega)
    have hlen : (p.eval w).length * (q.eval w).length ≤
        ((p.eval w).length + 1) * ((q.eval w).length + 1) :=
      Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _)
    exact ⟨by simp only [WordProg.eval, unary_length]; omega, by simp only [WordProg.cost]; omega⟩

/-- Boolean negation derived in `WordProg`. -/
def WordProg.notB (p : WordProg) : WordProg := .ite p (.const []) (.const [true])

/-- Boolean conjunction derived in `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg := .ite p q (.const [])

/-- Boolean disjunction derived in `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg := .ite p (.const [true]) q

/-- Evaluation of `WordProg.notB`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    (p.notB).accepts w = !p.accepts w := by
  simp only [WordProg.accepts, WordProg.notB, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- Evaluation of `WordProg.andB`. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  simp only [WordProg.accepts, WordProg.andB, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- Evaluation of `WordProg.orB`. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  simp only [WordProg.accepts, WordProg.orB, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- **Polynomial time (`P`)** on clocked word programs. -/
def InP (L : Lang) : Prop :=
  ∃ (R : WordProg) (T : PolyBound), Clocked R T ∧ ∀ w : Word, R.accepts w = L w

/-- **Nondeterministic polynomial time (`NP`)** on clocked word programs. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (T W : PolyBound), Clocked V T ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ W.eval x.length ∧ V.accepts (pairWord x w) = true

/-- Every language in `P` belongs to `NP` (ignoring the empty witness). -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨R, _, _, hR⟩ := hL
  let V : WordProg := .comp R .fst
  obtain ⟨TV, hTV⟩ := V.exists_clock
  refine ⟨V, TV, PolyBound.const 0, hTV, fun x => ?_⟩
  constructor
  · intro hx
    refine ⟨[], by simp, ?_⟩
    change R.accepts (fstWord (pairWord x [])) = true
    rw [fstWord_pairWord, hR x]
    exact hx
  · rintro ⟨w, _, hw⟩
    change R.accepts (fstWord (pairWord x w)) = true at hw
    rw [fstWord_pairWord, hR x] at hw
    exact hw

/-- The length-`n` slice of a language `L` as a finite set of `BinVec n`. -/
def sliceSetLang (L : Lang) (n : Nat) : Finset (BinVec n) :=
  Finset.univ.filter fun x : BinVec n => L (List.ofFn x) = true

/-- The length-`n` slice of a `WordProg` recognizer `R` as a finite set of `BinVec n`. -/
def sliceSet (R : WordProg) (n : Nat) : Finset (BinVec n) :=
  sliceSetLang R.accepts n

/-- Membership in `sliceSetLang L n` holds iff `L (List.ofFn x) = true`. -/
@[simp] theorem mem_sliceSetLang (L : Lang) (n : Nat) (x : BinVec n) :
    x ∈ sliceSetLang L n ↔ L (List.ofFn x) = true := by
  simp [sliceSetLang]

/-! ## Section 5: Prefix-Free Program Encoding, Universal Evaluator, and `C^t`, `CD^t`, `CND^t` -/

/-- Prefix-free Polish-notation binary encoding of `WordProg`: constructor tag `i` is encoded as
`1^i 0`, followed by encodings of its arguments; constant word `w` is encoded as `1^{|w|} 0 w`. -/
def encodeProg : WordProg → Word
  | .id => unary 0 ++ false :: []
  | .const w => unary 1 ++ false :: (unary w.length ++ false :: w)
  | .comp p q => unary 2 ++ false :: (encodeProg p ++ encodeProg q)
  | .pair p q => unary 3 ++ false :: (encodeProg p ++ encodeProg q)
  | .fst => unary 4 ++ false :: []
  | .snd => unary 5 ++ false :: []
  | .ite c t e => unary 6 ++ false :: (encodeProg c ++ (encodeProg t ++ encodeProg e))
  | .app p q => unary 7 ++ false :: (encodeProg p ++ encodeProg q)
  | .takeBin p q => unary 8 ++ false :: (encodeProg p ++ encodeProg q)
  | .dropBin p q => unary 9 ++ false :: (encodeProg p ++ encodeProg q)
  | .halfFst => unary 10 ++ false :: []
  | .halfSnd => unary 11 ++ false :: []
  | .eqW p q => unary 12 ++ false :: (encodeProg p ++ encodeProg q)
  | .lenEq p q => unary 13 ++ false :: (encodeProg p ++ encodeProg q)
  | .lenLt p q => unary 14 ++ false :: (encodeProg p ++ encodeProg q)
  | .modW p q => unary 15 ++ false :: (encodeProg p ++ encodeProg q)
  | .hornerModW p a x => unary 16 ++ false :: (encodeProg p ++ (encodeProg a ++ encodeProg x))
  | .iter b c i s =>
      unary 17 ++ false :: (encodeProg b ++ (encodeProg c ++ (encodeProg i ++ encodeProg s)))
  | .mulLen p q => unary 18 ++ false :: (encodeProg p ++ encodeProg q)

/-- Number of AST constructors of a `WordProg`. -/
def progSize : WordProg → Nat
  | .id => 1
  | .const _ => 1
  | .comp p q => progSize p + progSize q + 1
  | .pair p q => progSize p + progSize q + 1
  | .fst => 1
  | .snd => 1
  | .ite c t e => progSize c + progSize t + progSize e + 1
  | .app p q => progSize p + progSize q + 1
  | .takeBin p q => progSize p + progSize q + 1
  | .dropBin p q => progSize p + progSize q + 1
  | .halfFst => 1
  | .halfSnd => 1
  | .eqW p q => progSize p + progSize q + 1
  | .lenEq p q => progSize p + progSize q + 1
  | .lenLt p q => progSize p + progSize q + 1
  | .modW p q => progSize p + progSize q + 1
  | .hornerModW p a x => progSize p + progSize a + progSize x + 1
  | .iter b c i s => progSize b + progSize c + progSize i + progSize s + 1
  | .mulLen p q => progSize p + progSize q + 1

/-- Every `WordProg` has code length at least its AST size. -/
theorem progSize_le_encodeProg_length (P : WordProg) : progSize P ≤ (encodeProg P).length := by
  induction P with
  | id | const _ | fst | snd | halfFst | halfSnd =>
    simp [progSize, encodeProg]
  | ite c t e ihc iht ihe =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega
  | hornerModW p a x ihp iha ihx =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega
  | iter b c i s ihb ihc ihi ihs =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega
  | _ p q ihp ihq =>
    simp only [progSize, encodeProg, List.length_append, List.length_cons, unary_length]
    omega

/-- Decodes two subprograms using decoder `d` and combines them with `mk`. -/
def dec2 (mk : WordProg → WordProg → WordProg) (d : Word → Option (WordProg × Word))
    (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) =>
    match d r1 with
    | none => none
    | some (b, r2) => some (mk a b, r2)

/-- Decodes three subprograms using decoder `d` and combines them with `mk`. -/
def dec3 (mk : WordProg → WordProg → WordProg → WordProg) (d : Word → Option (WordProg × Word))
    (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) => dec2 (mk a) d r1

/-- Decodes four subprograms using decoder `d` and combines them with `mk`. -/
def dec4 (mk : WordProg → WordProg → WordProg → WordProg → WordProg)
    (d : Word → Option (WordProg × Word)) (r : Word) : Option (WordProg × Word) :=
  match d r with
  | none => none
  | some (a, r1) => dec3 (mk a) d r1

/-- Decodes a constant payload `1^{|w|} 0 w rest`. -/
def decConst (r : Word) : Option (WordProg × Word) :=
  let k := leadOnes r
  if k < r.length ∧ k ≤ (r.drop (k + 1)).length then
    let payload := r.drop (k + 1)
    some (.const (payload.take k), payload.drop k)
  else
    none

/-- Dispatches decoding on constructor tag `i`. -/
def decodeTag (d : Word → Option (WordProg × Word)) : Nat → Word → Option (WordProg × Word)
  | 0, r => some (.id, r)
  | 1, r => decConst r
  | 2, r => dec2 .comp d r
  | 3, r => dec2 .pair d r
  | 4, r => some (.fst, r)
  | 5, r => some (.snd, r)
  | 6, r => dec3 .ite d r
  | 7, r => dec2 .app d r
  | 8, r => dec2 .takeBin d r
  | 9, r => dec2 .dropBin d r
  | 10, r => some (.halfFst, r)
  | 11, r => some (.halfSnd, r)
  | 12, r => dec2 .eqW d r
  | 13, r => dec2 .lenEq d r
  | 14, r => dec2 .lenLt d r
  | 15, r => dec2 .modW d r
  | 16, r => dec3 .hornerModW d r
  | 17, r => dec4 .iter d r
  | 18, r => dec2 .mulLen d r
  | _, _ => none

/-- Fuel-bounded prefix-free decoder for `encodeProg`. -/
def decodeFuel : Nat → Word → Option (WordProg × Word)
  | 0, _ => none
  | f + 1, w =>
    let k := leadOnes w
    if k < w.length then
      decodeTag (decodeFuel f) k (w.drop (k + 1))
    else
      none

/-- Total prefix-free decoder using the input length as fuel. -/
def decodeProg (w : Word) : Option (WordProg × Word) :=
  decodeFuel w.length w

/-- Completeness of `dec2`. -/
theorem dec2_complete {mk : WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {a b : WordProg} {r r1 r2 : Word}
    (h1 : d r = some (a, r1)) (h2 : d r1 = some (b, r2)) :
    dec2 mk d r = some (mk a b, r2) := by
  simp [dec2, h1, h2]

/-- Soundness of `dec2`. -/
theorem dec2_sound {mk : WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec2 mk d r = some (P, rest)) :
    ∃ a b r1, d r = some (a, r1) ∧ d r1 = some (b, rest) ∧ P = mk a b := by
  unfold dec2 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    simp only [h1] at h
    cases h2 : d r1 with
    | none => simp [h2] at h
    | some br =>
      obtain ⟨b, r2⟩ := br
      simp only [h2, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨a, b, r1, rfl, by rw [h2, h.2], h.1.symm⟩

/-- Soundness of `dec3`. -/
theorem dec3_sound {mk : WordProg → WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec3 mk d r = some (P, rest)) :
    ∃ a b c r1 r2, d r = some (a, r1) ∧ d r1 = some (b, r2) ∧ d r2 = some (c, rest) ∧
      P = mk a b c := by
  unfold dec3 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    simp only [h1] at h
    obtain ⟨b, c, r2, h2, h3, hP⟩ := dec2_sound h
    exact ⟨a, b, c, r1, r2, rfl, h2, h3, hP⟩

/-- Soundness of `dec4`. -/
theorem dec4_sound {mk : WordProg → WordProg → WordProg → WordProg → WordProg}
    {d : Word → Option (WordProg × Word)} {r rest : Word} {P : WordProg}
    (h : dec4 mk d r = some (P, rest)) :
    ∃ a b c e r1 r2 r3, d r = some (a, r1) ∧ d r1 = some (b, r2) ∧ d r2 = some (c, r3) ∧
      d r3 = some (e, rest) ∧ P = mk a b c e := by
  unfold dec4 at h
  cases h1 : d r with
  | none => simp [h1] at h
  | some ar =>
    obtain ⟨a, r1⟩ := ar
    simp only [h1] at h
    obtain ⟨b, c, e, r2, r3, h2, h3, h4, hP⟩ := dec3_sound h
    exact ⟨a, b, c, e, r1, r2, r3, rfl, h2, h3, h4, hP⟩

/-- A word not consisting solely of `true` splits at its first `false`. -/
theorem eq_header_of_leadOnes_lt :
    ∀ w : Word, leadOnes w < w.length → w = unary (leadOnes w) ++ false :: w.drop (leadOnes w + 1)
  | [], h => by simp at h
  | false :: _, _ => by simp [unary]
  | true :: w, h => by
    have h' : leadOnes w < w.length := by simpa using h
    have ih := eq_header_of_leadOnes_lt w h'
    rw [leadOnes_cons_true, unary_succ, List.cons_append, List.drop_succ_cons]
    exact congrArg (List.cons true) ih

/-- Fuel-step dispatch on a unary-tagged word. -/
theorem decodeFuel_header (f i : Nat) (r : Word) :
    decodeFuel (f + 1) (unary i ++ false :: r) = decodeTag (decodeFuel f) i r := by
  have hlt : leadOnes (unary i ++ false :: r) < (unary i ++ false :: r).length := by
    rw [leadOnes_header]
    simp
  unfold decodeFuel
  dsimp only
  rw [ite_eq_left hlt, leadOnes_header, drop_header]

/-- Constant-word decoder completeness. -/
theorem decConst_encode (w rest : Word) :
    decConst (unary w.length ++ false :: (w ++ rest)) = some (.const w, rest) := by
  have hcond : leadOnes (unary w.length ++ false :: (w ++ rest)) <
      (unary w.length ++ false :: (w ++ rest)).length ∧
      leadOnes (unary w.length ++ false :: (w ++ rest)) ≤
        ((unary w.length ++ false :: (w ++ rest)).drop
          (leadOnes (unary w.length ++ false :: (w ++ rest)) + 1)).length := by
    rw [leadOnes_header, drop_header]
    simp
  unfold decConst
  dsimp only
  rw [ite_eq_left hcond, leadOnes_header, drop_header]
  simp

/-- Constant-word decoder soundness. -/
theorem decConst_sound {r rest : Word} {P : WordProg} (h : decConst r = some (P, rest)) :
    ∃ w : Word, P = .const w ∧ r = unary w.length ++ false :: (w ++ rest) := by
  unfold decConst at h
  dsimp only at h
  split at h
  · rename_i hcond
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    refine ⟨(r.drop (leadOnes r + 1)).take (leadOnes r), h.1.symm, ?_⟩
    have hlen : ((r.drop (leadOnes r + 1)).take (leadOnes r)).length = leadOnes r := by
      rw [List.length_take]
      exact Nat.min_eq_left hcond.2
    rw [hlen, ← h.2, List.take_append_drop]
    exact eq_header_of_leadOnes_lt r hcond.1
  · simp at h

/-- Decoder completeness with fuel at least `progSize P`. -/
theorem decodeFuel_encodeProg (P : WordProg) :
    ∀ (rest : Word) (f : Nat), progSize P ≤ f →
      decodeFuel f (encodeProg P ++ rest) = some (P, rest) := by
  induction P with
  | id | fst | snd | halfFst | halfSnd =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append, List.nil_append]
    rw [decodeFuel_header]
    rfl
  | const w =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    exact decConst_encode w rest
  | ite c t e ihc iht ihe =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    simp only [decodeTag, dec3, ihc _ f (by omega)]
    exact dec2_complete (iht _ f (by omega)) (ihe _ f (by omega))
  | hornerModW p a x ihp iha ihx =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    simp only [decodeTag, dec3, ihp _ f (by omega)]
    exact dec2_complete (iha _ f (by omega)) (ihx _ f (by omega))
  | iter b c i s ihb ihc ihi ihs =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    simp only [decodeTag, dec4, dec3, ihb _ f (by omega), ihc _ f (by omega)]
    exact dec2_complete (ihi _ f (by omega)) (ihs _ f (by omega))
  | _ p q ihp ihq =>
    intro rest f hf
    simp only [progSize] at hf
    obtain ⟨f, rfl⟩ : ∃ f' : Nat, f = f' + 1 := ⟨f - 1, by omega⟩
    simp only [encodeProg, List.append_assoc, List.cons_append]
    rw [decodeFuel_header]
    exact dec2_complete (ihp _ f (by omega)) (ihq _ f (by omega))

/-- Prefix-free completeness of `decodeProg`. -/
theorem decodeProg_encodeProg (P : WordProg) (data : Word) :
    decodeProg (encodeProg P ++ data) = some (P, data) := by
  apply decodeFuel_encodeProg
  have h1 := progSize_le_encodeProg_length P
  rw [List.length_append]
  omega

/-- Soundness of `decodeFuel`: any successful decode reproduces the input as `encodeProg P ++ rest`. -/
theorem decodeFuel_sound :
    ∀ (f : Nat) {w rest : Word} {P : WordProg},
      decodeFuel f w = some (P, rest) → w = encodeProg P ++ rest
  | 0, _, _, _, h => by simp [decodeFuel] at h
  | f + 1, w, rest, P, h => by
    unfold decodeFuel at h
    dsimp only at h
    split at h
    · rename_i hlt
      have hw := eq_header_of_leadOnes_lt w hlt
      generalize htag : leadOnes w = tag at hw h
      generalize hr : w.drop (tag + 1) = r at hw h
      cases tag with
      | zero =>
        simp only [decodeTag, Option.some.injEq, Prod.mk.injEq] at h
        rw [hw, ← h.1, h.2]; rfl
      | succ tag =>
        cases tag with
        | zero =>
          obtain ⟨cw, rfl, hr_eq⟩ := decConst_sound h
          rw [hw, hr_eq]; simp [encodeProg]
        | succ tag =>
          cases tag with
          | zero =>
            obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
            rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]; simp [encodeProg]
          | succ tag =>
            cases tag with
            | zero =>
              obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
              rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]; simp [encodeProg]
            | succ tag =>
              cases tag with
              | zero =>
                simp only [decodeTag, Option.some.injEq, Prod.mk.injEq] at h
                rw [hw, ← h.1, h.2]; rfl
              | succ tag =>
                cases tag with
                | zero =>
                  simp only [decodeTag, Option.some.injEq, Prod.mk.injEq] at h
                  rw [hw, ← h.1, h.2]; rfl
                | succ tag =>
                  cases tag with
                  | zero =>
                    obtain ⟨a, b, c, r1, r2, h1, h2, h3, rfl⟩ := dec3_sound h
                    rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2, decodeFuel_sound f h3]
                    simp [encodeProg]
                  | succ tag =>
                    cases tag with
                    | zero =>
                      obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                      rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]; simp [encodeProg]
                    | succ tag =>
                      cases tag with
                      | zero =>
                        obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                        rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]; simp [encodeProg]
                      | succ tag =>
                        cases tag with
                        | zero =>
                          obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                          rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]; simp [encodeProg]
                        | succ tag =>
                          cases tag with
                          | zero =>
                            simp only [decodeTag, Option.some.injEq, Prod.mk.injEq] at h
                            rw [hw, ← h.1, h.2]; rfl
                          | succ tag =>
                            cases tag with
                            | zero =>
                              simp only [decodeTag, Option.some.injEq, Prod.mk.injEq] at h
                              rw [hw, ← h.1, h.2]; rfl
                            | succ tag =>
                              cases tag with
                              | zero =>
                                obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                                rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]
                                simp [encodeProg]
                              | succ tag =>
                                cases tag with
                                | zero =>
                                  obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                                  rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]
                                  simp [encodeProg]
                                | succ tag =>
                                  cases tag with
                                  | zero =>
                                    obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                                    rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]
                                    simp [encodeProg]
                                  | succ tag =>
                                    cases tag with
                                    | zero =>
                                      obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                                      rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]
                                      simp [encodeProg]
                                    | succ tag =>
                                      cases tag with
                                      | zero =>
                                        obtain ⟨a, b, c, r1, r2, h1, h2, h3, rfl⟩ := dec3_sound h
                                        rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2,
                                          decodeFuel_sound f h3]
                                        simp [encodeProg]
                                      | succ tag =>
                                        cases tag with
                                        | zero =>
                                          obtain ⟨a, b, c, e, r1, r2, r3, h1, h2, h3, h4, rfl⟩ :=
                                            dec4_sound h
                                          rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2,
                                            decodeFuel_sound f h3, decodeFuel_sound f h4]
                                          simp [encodeProg]
                                        | succ tag =>
                                          cases tag with
                                          | zero =>
                                            obtain ⟨a, b, r1, h1, h2, rfl⟩ := dec2_sound h
                                            rw [hw, decodeFuel_sound f h1, decodeFuel_sound f h2]
                                            simp [encodeProg]
                                          | succ _ => simp [decodeTag] at h
    · simp at h

/-- Soundness of `decodeProg`. -/
theorem decodeProg_sound {w rest : Word} {P : WordProg} (h : decodeProg w = some (P, rest)) :
    w = encodeProg P ++ rest :=
  decodeFuel_sound w.length h

/-- **Universal clocked evaluator.** Decodes `desc` into `(P, data)` and evaluates `P` on
`pairWord data inp` if `P.cost (pairWord data inp) ≤ t`. -/
def runUniv (desc inp : Word) (t : Nat) : Option Word :=
  match decodeProg desc with
  | none => none
  | some (P, data) =>
    if P.cost (pairWord data inp) ≤ t then
      some (P.eval (pairWord data inp))
    else
      none

/-- Evaluating a validly encoded program within its cost returns its output. -/
theorem runUniv_encode (P : WordProg) (data inp : Word) (t : Nat)
    (ht : P.cost (pairWord data inp) ≤ t) :
    runUniv (encodeProg P ++ data) inp t = some (P.eval (pairWord data inp)) := by
  simp [runUniv, decodeProg_encodeProg, ht]

/-- Exact characterization of successful universal evaluation. -/
theorem runUniv_eq_some_iff (desc inp : Word) (t : Nat) (out : Word) :
    runUniv desc inp t = some out ↔
      ∃ (P : WordProg) (data : Word), desc = encodeProg P ++ data ∧
        P.cost (pairWord data inp) ≤ t ∧ P.eval (pairWord data inp) = out := by
  constructor
  · intro h
    unfold runUniv at h
    cases hd : decodeProg desc with
    | none => simp [hd] at h
    | some Pd =>
      obtain ⟨P, data⟩ := Pd
      simp only [hd] at h
      split at h
      · rename_i hc
        exact ⟨P, data, decodeProg_sound hd, hc, by simpa using h⟩
      · simp at h
  · rintro ⟨P, data, rfl, hc, rfl⟩
    exact runUniv_encode P data inp t hc

/-- Increasing the time budget preserves any defined universal evaluation result. -/
theorem runUniv_mono {desc inp : Word} {t t' : Nat} {out : Word} (htt : t ≤ t')
    (h : runUniv desc inp t = some out) : runUniv desc inp t' = some out := by
  obtain ⟨P, data, hp, hc, ho⟩ := (runUniv_eq_some_iff desc inp t out).mp h
  exact (runUniv_eq_some_iff desc inp t' out).mpr ⟨P, data, hp, hc.trans htt, ho⟩

/-- A description generates at most one word under fixed input and time budget. -/
theorem runUniv_generates_unique {desc y x x' : Word} {t : Nat} (h : runUniv desc y t = some x)
    (h' : runUniv desc y t = some x') : x = x' := by
  rw [h] at h'
  exact Option.some.inj h'

/-- **Time-bounded generation complexity `C^t(x | y) ≤ s`.** Some description of length at most `s`
causes `runUniv` to output `x` from conditional input `y` within `t` steps. -/
def CLe (t : Nat) (x y : Word) (s : Nat) : Prop :=
  ∃ p : Word, p.length ≤ s ∧ runUniv p y t = some x

/-- Predicate asserting that description `p` deterministically distinguishes `x` given `y` within
time bound `t`: on every candidate `z`, `runUniv` halts on `(z, y)` within `t |(z, y)|` steps and
accepts iff `z = x`. -/
def Distinguishes (t : Nat → Nat) (p x y : Word) : Prop :=
  ∀ z : Word, ∃ out : Word,
    runUniv p (pairWord z y) (t (pairWord z y).length) = some out ∧ wordToBool out = decide (z = x)

/-- **Time-bounded deterministic distinguishing complexity `CD^t(x | y) ≤ s`.** -/
def CDLe (t : Nat → Nat) (x y : Word) (s : Nat) : Prop :=
  ∃ p : Word, p.length ≤ s ∧ Distinguishes t p x y

/-- Predicate asserting that description `p` nondeterministically distinguishes `x` given `y`
within time bound `t`: some witness `w` of length `≤ t |(x, y)|` causes acceptance on `((x, w), y)`,
while for every `z ≠ x` and every witness `w` of length `≤ t |(z, y)|`, `runUniv` halts and rejects
on `((z, w), y)`. -/
def NDistinguishes (t : Nat → Nat) (p x y : Word) : Prop :=
  (∃ w : Word, w.length ≤ t (pairWord x y).length ∧
    ∃ out : Word,
      runUniv p (pairWord (pairWord x w) y) (t (pairWord (pairWord x w) y).length) = some out ∧
      wordToBool out = true) ∧
  (∀ z w : Word, z ≠ x → w.length ≤ t (pairWord z y).length →
    ∃ out : Word,
      runUniv p (pairWord (pairWord z w) y) (t (pairWord (pairWord z w) y).length) = some out ∧
      wordToBool out = false)

/-- **Time-bounded nondeterministic distinguishing complexity `CND^t(x | y) ≤ s` (BFL 2001).** -/
def CNDLe (t : Nat → Nat) (x y : Word) (s : Nat) : Prop :=
  ∃ p : Word, p.length ≤ s ∧ NDistinguishes t p x y

/-- Monotonicity of `CLe` in both length and time bounds. -/
theorem CLe.mono {t t' : Nat} {x y : Word} {s s' : Nat} (h : CLe t x y s) (hs : s ≤ s')
    (ht : t ≤ t') : CLe t' x y s' := by
  obtain ⟨p, hp, hrun⟩ := h
  exact ⟨p, hp.trans hs, runUniv_mono ht hrun⟩

/-- Monotonicity of `CDLe` in both length and time bounds. -/
theorem CDLe.mono {t t' : Nat → Nat} {x y : Word} {s s' : Nat} (h : CDLe t x y s) (hs : s ≤ s')
    (ht : ∀ l, t l ≤ t' l) : CDLe t' x y s' := by
  obtain ⟨p, hp, hd⟩ := h
  refine ⟨p, hp.trans hs, fun z => ?_⟩
  obtain ⟨out, hrun, hout⟩ := hd z
  exact ⟨out, runUniv_mono (ht _) hrun, hout⟩

/-- Monotonicity of `CNDLe` in the description length bound. -/
theorem CNDLe.mono_size {t : Nat → Nat} {x y : Word} {s s' : Nat} (h : CNDLe t x y s)
    (hs : s ≤ s') : CNDLe t x y s' := by
  obtain ⟨p, hp, hnd⟩ := h
  exact ⟨p, hp.trans hs, hnd⟩

/-- A description deterministically distinguishes at most one word. -/
theorem Distinguishes.unique {t : Nat → Nat} {p x x' y : Word} (h : Distinguishes t p x y)
    (h' : Distinguishes t p x' y) : x = x' := by
  obtain ⟨out, hrun, hout⟩ := h x
  obtain ⟨out', hrun', hout'⟩ := h' x
  rw [hrun] at hrun'
  have heq : out = out' := Option.some.inj hrun'
  rw [← heq, hout] at hout'
  simpa using hout'

/-- A description nondeterministically distinguishes at most one word. -/
theorem NDistinguishes.unique {t : Nat → Nat} {p x x' y : Word} (h : NDistinguishes t p x y)
    (h' : NDistinguishes t p x' y) : x = x' := by
  by_contra hne
  obtain ⟨w, hw, out, hrun, hout⟩ := h.1
  obtain ⟨out', hrun', hout'⟩ := h'.2 x w hne hw
  rw [hrun] at hrun'
  have heq : out = out' := Option.some.inj hrun'
  rw [← heq, hout] at hout'
  exact Bool.noConfusion hout'

end PNP.BFL01
