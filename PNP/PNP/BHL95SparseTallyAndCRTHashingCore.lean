/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Logic.Encodable.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Buhrman–Hemaspaandra–Longpré (1995): Concrete Word Machine, Reducibilities & CRT Prime Isolator

This module builds the self-contained computational and number-theoretic foundations for
Harry Buhrman, Edith Hemaspaandra, and Luc Longpré (1995), *"SPARSE Reduces Conjunctively to
TALLY"*, *SIAM Journal on Computing* **24**(3):673–681 (`doi:10.1137/0224044`; preliminary version
by H. Buhrman, L. Longpré, and E. Spaan in *8th IEEE SCT '93*, pp. 208–214,
`doi:10.1109/sct.1993.336525`).

## Contents

1. **Section 1 (Words, Polynomial Bounds, and Self-Delimiting Encodings):**
   Binary words `Word := List Bool`, languages `Lang := Word → Bool`, MSB-first integer decoding
   `wordToNat`, polynomial bounds `PolyBound`, division-free injective pairing `pairNat` / `pair3`,
   and self-delimiting pair and word-list codecs (`encodePair`, `encodeWordList`).
2. **Section 2 (Concrete Clocked `WordProg` Machine and Arithmetic Library):**
   A compact 9-constructor syntactic, step-charged, fuel-bounded word program AST `WordProg`
   (factoring unary/binary primitives into `UnOp`/`BinOp` and providing closed 1-argument `call`)
   with exact fuel additivity (`evalFuel_add`), output-length invariant (`evalFuel_len_le`),
   countability (`Countable WordProg`), complexity classes (`InP`, `InNP`, `InPWithAdvice`,
   `IsSparse`, `IsTally`), and verified polynomial-time programs for unary arithmetic, Horner's
   rule (`valModProg`), trial-division primality (`isPrimeProg`), prime counting
   (`primeCountProg`), `i`-th prime search (`nthPrimeProg`), and list `flatMap`
   (`flatMapWordListProg`).
3. **Section 3 (All Six Concrete Polynomial-Time Reducibilities):**
   Many-one (`PolyManyOneRed`, `≤_m^p`), conjunctive (`PolyConjRed`, `≤_c^p`), disjunctive
   (`PolyDisjRed`, `≤_d^p`), bounded truth-table (`PolyBoundedTTRed k`, `≤_{k-tt}^p`), general
   truth-table (`PolyTTRed`, `≤_{tt}^p`), and adaptive Turing (`PolyTuringRed`, `≤_T^p`), together
   with transitivity, De Morgan duality, and composition with conjunctive reductions.
4. **Section 4 (Pure-`ℕ` Prime Counting and CRT Prime-Modulus Isolator):**
   An elementary Chebyshev lower bound `π(8(k+2)²) ≥ k` (`primesUpTo_card_ge`), giving
   `Nat.nth Nat.Prime i ≤ 8 * (i + 3) ^ 2` (`nthPrime_le`), and the collision-free prime-modulus
   isolator theorem `bhl95_crt_prime_isolator`.
-/

namespace PNP.BHL95

/-! ## Section 1: Words, Languages, Polynomial Bounds, and Self-Delimiting Encodings -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Binary decision language `Word → Bool`. -/
abbrev Lang := Word → Bool

/-- Pointwise Boolean complement of a decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

/-- Double complement cancels pointwise. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- Canonical unary word `1^k` of length `k`. -/
def unary (k : Nat) : Word := List.replicate k true

/-- Length of `unary k` is `k`. -/
@[simp] theorem unary_length (k : Nat) : (unary k).length = k :=
  List.length_replicate

/-- `unary` is injective. -/
theorem unary_injective : Function.Injective unary := by
  intro a b h
  have := congrArg List.length h
  simpa [unary] using this

/-- `unary (a + b) = unary a ++ unary b`. -/
theorem unary_add (a b : Nat) : unary (a + b) = unary a ++ unary b := by
  unfold unary; exact List.replicate_add ..

/-- Appending `[true]` to `unary a` yields `unary (a + 1)`. -/
theorem unary_append_true (a : Nat) : unary a ++ [true] = unary (a + 1) :=
  (unary_add a 1).symm

/-- Boolean predicate checking whether every bit of `w` is `true` (i.e. `w = unary w.length`). -/
def isUnary (w : Word) : Bool := decide (w = unary w.length)

/-- `isUnary w = true` iff `w = unary w.length`. -/
@[simp] theorem isUnary_eq_true (w : Word) : isUnary w = true ↔ w = unary w.length := by
  simp [isUnary]

/-- `isUnary w = true` iff every bit in `w` is `true`. -/
theorem isUnary_iff_all_true (w : Word) : isUnary w = true ↔ ∀ b ∈ w, b = true := by
  rw [isUnary_eq_true]
  constructor
  · intro h b hb
    rw [h] at hb
    exact List.eq_of_mem_replicate hb
  · intro h
    apply List.ext_getElem (by simp [unary])
    intro i hi _
    simp only [unary, List.getElem_replicate]
    exact h _ (List.getElem_mem hi)

/-- `unary k` is always unary. -/
@[simp] theorem isUnary_unary (k : Nat) : isUnary (unary k) = true := by
  simp [isUnary]

/-- MSB-first natural-number decoding of a binary word (`wordToNat [b₀, ..., b_{n-1}]`). -/
def wordToNat (w : Word) : Nat :=
  w.foldl (fun acc b => 2 * acc + if b then 1 else 0) 0

/-- General accumulator shift lemma for `wordToNat`. -/
private theorem wordToNat_foldl_shift (w : Word) (a : Nat) :
    w.foldl (fun acc b => 2 * acc + if b then 1 else 0) a =
      a * 2 ^ w.length + wordToNat w := by
  induction w generalizing a with
  | nil => simp [wordToNat]
  | cons b bs ih =>
    simp only [wordToNat, List.foldl_cons, List.length_cons, Nat.mul_zero, Nat.zero_add]
    rw [ih (2 * a + if b then 1 else 0), ih (if b then 1 else 0)]
    ring

/-- Recursive unfolding of `wordToNat` on `b :: bs`. -/
theorem wordToNat_cons (b : Bool) (bs : Word) :
    wordToNat (b :: bs) = (if b then 1 else 0) * 2 ^ bs.length + wordToNat bs := by
  unfold wordToNat
  simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  exact wordToNat_foldl_shift bs (if b then 1 else 0)

/-- Appending one bit to the right of `w` doubles `wordToNat w` and adds the bit. -/
theorem wordToNat_append_singleton (w : Word) (b : Bool) :
    wordToNat (w ++ [b]) = 2 * wordToNat w + if b then 1 else 0 := by
  simp [wordToNat, List.foldl_append]

/-- Every `n`-bit word decodes to an integer strictly smaller than `2 ^ n`. -/
theorem wordToNat_lt_two_pow (w : Word) : wordToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [wordToNat]
  | cons b bs ih =>
    rw [wordToNat_cons, List.length_cons, Nat.pow_succ']
    cases b <;> simp <;> omega

/-- Equal-length binary words with equal `wordToNat` values are identical. -/
theorem wordToNat_injective_of_length_eq {x y : Word}
    (hlen : x.length = y.length) (hval : wordToNat x = wordToNat y) : x = y := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons bx xs ih =>
    cases y with
    | nil => simp at hlen
    | cons by_ ys =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [wordToNat_cons, wordToNat_cons, hlen] at hval
      have hx := wordToNat_lt_two_pow xs
      have hy := wordToNat_lt_two_pow ys
      rw [hlen] at hx
      have hb : bx = by_ := by
        cases bx <;> cases by_
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_mul, Nat.zero_add,
            Nat.one_mul] at hval
          omega
        · simp only [↓reduceIte, Nat.one_mul, Bool.false_eq_true, Nat.zero_mul,
            Nat.zero_add] at hval
          omega
        · rfl
      subst hb
      have hxs : wordToNat xs = wordToNat ys := by omega
      rw [ih hlen hxs]

/-- Explicit monotone polynomial upper bound `coeff * (n + 1) ^ deg`. -/
structure PolyBound where
  -- Leading polynomial coefficient.
  coeff : Nat
  -- Polynomial degree.
  deg : Nat
  deriving DecidableEq

namespace PolyBound

/-- Evaluates a `PolyBound` at input length `n`. -/
def eval (p : PolyBound) (n : Nat) : Nat := p.coeff * (n + 1) ^ p.deg

/-- Constant polynomial bound `c`. -/
def const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `n + 1`. -/
def linear : PolyBound := ⟨1, 1⟩

/-- Monotonicity of `PolyBound.eval` in `n`. -/
theorem eval_mono (p : PolyBound) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) : p.eval n₁ ≤ p.eval n₂ :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_right h 1) _)

/-- Constant polynomial evaluates to `c`. -/
@[simp] theorem eval_const (c n : Nat) : (PolyBound.const c).eval n = c := by
  simp [PolyBound.const, PolyBound.eval]

/-- Linear polynomial evaluates to `n + 1`. -/
@[simp] theorem eval_linear (n : Nat) : PolyBound.linear.eval n = n + 1 := by
  simp [PolyBound.linear, PolyBound.eval]

/-- Pointwise sum dominating `p.eval n + q.eval n`. -/
def add (p q : PolyBound) : PolyBound := ⟨p.coeff + q.coeff, max p.deg q.deg⟩

/-- `add p q` dominates `p.eval n + q.eval n`. -/
theorem eval_add_ge (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold add eval
  have h1 : 1 ≤ n + 1 := Nat.succ_pos n
  have hp : (n + 1) ^ p.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_left _ _)
  have hq : (n + 1) ^ q.deg ≤ (n + 1) ^ max p.deg q.deg :=
    Nat.pow_le_pow_right h1 (le_max_right _ _)
  rw [Nat.add_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ hp) (Nat.mul_le_mul_left _ hq)

/-- Pointwise product `(p.mul q).eval n = p.eval n * q.eval n`. -/
def mul (p q : PolyBound) : PolyBound := ⟨p.coeff * q.coeff, p.deg + q.deg⟩

/-- Exact evaluation of `PolyBound.mul`. -/
theorem eval_mul (p q : PolyBound) (n : Nat) :
    (p.mul q).eval n = p.eval n * q.eval n := by
  unfold mul eval; rw [Nat.pow_add]; ring

/-- Composition upper bound dominating `p.eval (q.eval n)`. -/
def comp (p q : PolyBound) : PolyBound :=
  ⟨p.coeff * (q.coeff + 1) ^ p.deg, p.deg * q.deg⟩

/-- `comp p q` dominates `p.eval (q.eval n)`. -/
theorem eval_comp_ge (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold comp eval
  have h1 : 1 ≤ (n + 1) ^ q.deg := Nat.one_le_pow _ _ (Nat.succ_pos n)
  have hbase : q.coeff * (n + 1) ^ q.deg + 1 ≤ (q.coeff + 1) * (n + 1) ^ q.deg := by
    rw [Nat.add_mul, Nat.one_mul]
    exact Nat.add_le_add_left h1 _
  calc p.coeff * (q.coeff * (n + 1) ^ q.deg + 1) ^ p.deg
      ≤ p.coeff * ((q.coeff + 1) * (n + 1) ^ q.deg) ^ p.deg :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hbase _)
    _ = p.coeff * ((q.coeff + 1) ^ p.deg * ((n + 1) ^ q.deg) ^ p.deg) := by rw [Nat.mul_pow]
    _ = p.coeff * (q.coeff + 1) ^ p.deg * (n + 1) ^ (p.deg * q.deg) := by
        rw [← Nat.pow_mul, Nat.mul_comm q.deg p.deg, Nat.mul_assoc]

/-- Elementary exponential dominance `m^2 + m ≤ 2^m` for `m ≥ 5`. -/
private theorem sq_add_le_two_pow : ∀ m : Nat, 5 ≤ m → m * m + m ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, h => by omega
  | 5, _ => by decide
  | m + 1, hm => by
    by_cases h5 : 5 ≤ m
    · have ih := sq_add_le_two_pow m h5
      rw [Nat.pow_succ']; nlinarith
    · have hm5 : m = 4 := by omega
      subst hm5; decide

/-- Every polynomial `PolyBound` is eventually strictly smaller than `2 ^ n`. -/
theorem exists_eval_lt_two_pow (p : PolyBound) (minN : Nat) :
    ∃ n : Nat, minN ≤ n ∧ p.eval n < 2 ^ n := by
  let k := p.coeff + p.deg + minN + 6
  have hk_def : k = p.coeff + p.deg + minN + 6 := rfl
  refine ⟨2 ^ k, ?_, ?_⟩
  · have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  · unfold eval
    have hc : p.coeff < 2 ^ (p.coeff + 1) :=
      lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
    have hbase : 2 ^ k + 1 ≤ 2 ^ (k + 1) := by
      have h1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by omega)
      have h2 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
      omega
    have hpow : (2 ^ k + 1) ^ p.deg ≤ 2 ^ ((k + 1) * p.deg) := by
      calc (2 ^ k + 1) ^ p.deg
          ≤ (2 ^ (k + 1)) ^ p.deg := Nat.pow_le_pow_left hbase _
        _ = 2 ^ ((k + 1) * p.deg) := (Nat.pow_mul 2 (k + 1) p.deg).symm
    have hmul : p.coeff * (2 ^ k + 1) ^ p.deg <
        2 ^ (p.coeff + 1) * 2 ^ ((k + 1) * p.deg) := by
      have hpos : 0 < (2 ^ k + 1) ^ p.deg := Nat.pow_pos (by omega)
      calc p.coeff * (2 ^ k + 1) ^ p.deg
          < 2 ^ (p.coeff + 1) * (2 ^ k + 1) ^ p.deg := Nat.mul_lt_mul_of_pos_right hc hpos
        _ ≤ 2 ^ (p.coeff + 1) * 2 ^ ((k + 1) * p.deg) := Nat.mul_le_mul_left _ hpow
    have hexp : p.coeff + 1 + (k + 1) * p.deg ≤ 2 ^ k := by
      have hsq := sq_add_le_two_pow k (by omega)
      have hd_le : p.deg + 1 ≤ k := by omega
      have hprod : (k + 1) * p.deg ≤ (k + 1) * (k - 1) :=
        Nat.mul_le_mul_left (k + 1) (by omega)
      have hkk : (k + 1) * (k - 1) + k ≤ k * k + k := by
        cases hk' : k with
        | zero => omega
        | succ m => simp only [Nat.add_sub_cancel]; nlinarith
      omega
    calc p.coeff * (2 ^ k + 1) ^ p.deg
        < 2 ^ (p.coeff + 1) * 2 ^ ((k + 1) * p.deg) := hmul
      _ = 2 ^ (p.coeff + 1 + (k + 1) * p.deg) := (Nat.pow_add 2 _ _).symm
      _ ≤ 2 ^ (2 ^ k) := Nat.pow_le_pow_right (by omega) hexp

/-- `PolyBound` is countable (injects into `Nat × Nat`). -/
instance : Countable PolyBound :=
  Function.Injective.countable (f := fun p : PolyBound => (p.coeff, p.deg)) fun a b h => by
    cases a; cases b; cases h; rfl

end PolyBound

/-- Division-free injective quadratic pairing `pairNat a b = (a + b) * (a + b + 1) + 2 * b`. -/
def pairNat (a b : Nat) : Nat := (a + b) * (a + b + 1) + 2 * b

/-- `pairNat` is injective on `Nat × Nat`. -/
theorem pairNat_injective {a₁ b₁ a₂ b₂ : Nat}
    (h : pairNat a₁ b₁ = pairNat a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pairNat at h
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt <;> nlinarith
  exact ⟨by nlinarith, by nlinarith⟩

/-- Left coordinate lower bound `a ≤ pairNat a b`. -/
theorem le_pairNat_left (a b : Nat) : a ≤ pairNat a b := by unfold pairNat; nlinarith

/-- Right coordinate lower bound `b ≤ pairNat a b`. -/
theorem le_pairNat_right (a b : Nat) : b ≤ pairNat a b := by unfold pairNat; nlinarith

/-- Division-free injective triple pairing `pair3 n i r := pairNat n (pairNat i r)`. -/
def pair3 (n i r : Nat) : Nat := pairNat n (pairNat i r)

/-- `pair3` is injective on `Nat × Nat × Nat`. -/
theorem pair3_injective {n₁ i₁ r₁ n₂ i₂ r₂ : Nat}
    (h : pair3 n₁ i₁ r₁ = pair3 n₂ i₂ r₂) : n₁ = n₂ ∧ i₁ = i₂ ∧ r₁ = r₂ := by
  obtain ⟨hn, hir⟩ := pairNat_injective h
  obtain ⟨hi, hr⟩ := pairNat_injective hir
  exact ⟨hn, hi, hr⟩

/-- Coordinate bounds for `pair3`: every coordinate is at most `pair3 n i r`. -/
theorem coords_le_pair3 (n i r : Nat) :
    n ≤ pair3 n i r ∧ i ≤ pair3 n i r ∧ r ≤ pair3 n i r :=
  ⟨le_pairNat_left _ _,
   le_trans (le_pairNat_left i r) (le_pairNat_right n (pairNat i r)),
   le_trans (le_pairNat_right i r) (le_pairNat_right n (pairNat i r))⟩

/-- Counts leading `true` bits before the first `false` bit (or end of word). -/
def leadingTrues : Word → Nat
  | [] => 0
  | false :: _ => 0
  | true :: ws => leadingTrues ws + 1

/-- Leading `true` count of `unary k ++ false :: rest` is exactly `k`. -/
@[simp] theorem leadingTrues_unary_false (k : Nat) (rest : Word) :
    leadingTrues (unary k ++ false :: rest) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, leadingTrues]
    exact congrArg (· + 1) ih

/-- Self-delimiting binary word pairing `encodePair x y = 1^{|x|} 0 x y`. -/
def encodePair (x y : Word) : Word := unary x.length ++ [false] ++ x ++ y

/-- Length of `encodePair x y`. -/
@[simp] theorem encodePair_length (x y : Word) :
    (encodePair x y).length = 2 * x.length + 1 + y.length := by
  simp [encodePair, unary]; omega

/-- Extracts the first component from a self-delimiting pair. -/
def decodePairFst (z : Word) : Word :=
  (z.drop (leadingTrues z + 1)).take (leadingTrues z)

/-- Extracts the second component from a self-delimiting pair. -/
def decodePairSnd (z : Word) : Word :=
  z.drop (2 * leadingTrues z + 1)

/-- Round-trip recovery of the first component of `encodePair`. -/
@[simp] theorem decodePairFst_encodePair (x y : Word) :
    decodePairFst (encodePair x y) = x := by
  unfold decodePairFst encodePair
  have hpre : unary x.length ++ [false] ++ x ++ y =
      unary x.length ++ false :: (x ++ y) := by simp [List.append_assoc]
  rw [hpre, leadingTrues_unary_false]
  have hre : unary x.length ++ false :: (x ++ y) = (unary x.length ++ [false]) ++ (x ++ y) := by
    simp [List.append_assoc]
  have hlen : (unary x.length ++ [false]).length = x.length + 1 := by simp [unary]
  rw [hre, ← hlen, List.drop_left, List.take_left]

/-- Round-trip recovery of the second component of `encodePair`. -/
@[simp] theorem decodePairSnd_encodePair (x y : Word) :
    decodePairSnd (encodePair x y) = y := by
  unfold decodePairSnd encodePair
  have hpre : unary x.length ++ [false] ++ x ++ y =
      unary x.length ++ false :: (x ++ y) := by simp [List.append_assoc]
  rw [hpre, leadingTrues_unary_false]
  have hre : unary x.length ++ false :: (x ++ y) = (unary x.length ++ [false] ++ x) ++ y := by
    simp [List.append_assoc]
  have hlen : (unary x.length ++ [false] ++ x).length = 2 * x.length + 1 := by
    simp [unary]; omega
  rw [hre, ← hlen, List.drop_left]

/-- Self-delimiting monoid-homomorphic encoding of a list of words. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => unary w.length ++ [false] ++ w ++ encodeWordList ws

/-- `encodeWordList` is a monoid homomorphism with respect to list append. -/
theorem encodeWordList_append (l₁ l₂ : List Word) :
    encodeWordList (l₁ ++ l₂) = encodeWordList l₁ ++ encodeWordList l₂ := by
  induction l₁ with
  | nil => rfl
  | cons w ws ih => simp [encodeWordList, ih, List.append_assoc]

/-- Decoding the head of `encodeWordList (w :: ws)` yields `w`. -/
@[simp] theorem decodePairFst_encodeWordList_cons (w : Word) (ws : List Word) :
    decodePairFst (encodeWordList (w :: ws)) = w :=
  decodePairFst_encodePair w (encodeWordList ws)

/-- Decoding the tail of `encodeWordList (w :: ws)` yields `encodeWordList ws`. -/
@[simp] theorem decodePairSnd_encodeWordList_cons (w : Word) (ws : List Word) :
    decodePairSnd (encodeWordList (w :: ws)) = encodeWordList ws :=
  decodePairSnd_encodePair w (encodeWordList ws)

/-- Decodes a self-delimiting encoded word list back into `List Word`. -/
def decodeWordList : Word → List Word
  | [] => []
  | b :: bs =>
    let z := b :: bs
    decodePairFst z :: decodeWordList (decodePairSnd z)
termination_by z => z.length
decreasing_by
  simp only [decodePairSnd, List.length_drop, List.length_cons]
  omega

/-- Round-trip decoding of `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => simp [encodeWordList, decodeWordList]
  | cons w ws ih =>
    have hne : encodeWordList (w :: ws) ≠ [] := by
      cases hw : w.length <;> simp [encodeWordList, unary, hw]
    cases hz : encodeWordList (w :: ws) with
    | nil => exact absurd hz hne
    | cons b bs =>
      rw [decodeWordList]
      have h1 : decodePairFst (b :: bs) = w := by
        rw [← hz]; exact decodePairFst_encodeWordList_cons w ws
      have h2 : decodePairSnd (b :: bs) = encodeWordList ws := by
        rw [← hz]; exact decodePairSnd_encodeWordList_cons w ws
      rw [h1, h2, ih]

/-- Every member of `ws` has length at most `(encodeWordList ws).length`. -/
theorem mem_length_le_encodeWordList_length {ws : List Word} {w : Word} (hw : w ∈ ws) :
    w.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => cases hw
  | cons u us ih =>
    simp only [encodeWordList, List.length_append, unary_length, List.length_cons, List.length_nil]
    rcases List.mem_cons.mp hw with rfl | hmem
    · omega
    · have := ih hmem; omega

/-- Number of words in `ws` is at most `(encodeWordList ws).length`. -/
theorem length_le_encodeWordList_length (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons u us ih =>
    simp only [encodeWordList, List.length_cons, List.length_append, unary_length, List.length_nil]
    omega

/-- Upper bound on `(encodeWordList ws).length` given a per-word length bound `L`. -/
theorem encodeWordList_length_le (ws : List Word) (L : Nat)
    (hL : ∀ w ∈ ws, w.length ≤ L) :
    (encodeWordList ws).length ≤ ws.length * (2 * L + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons u us ih =>
    have hu : u.length ≤ L := hL u (List.mem_cons_self ..)
    have hus := ih (fun w hw => hL w (List.mem_cons_of_mem _ hw))
    simp only [encodeWordList, List.length_cons, List.length_append, unary_length, List.length_nil]
    nlinarith

/-! ## Section 2: Concrete Clocked `WordProg` Machine and Arithmetic Library -/

/-- Unary primitive word operations for `WordProg`. -/
inductive UnOp where
  -- Head bit `[w.headD false]`.
  | headBit
  -- Emptiness test `[w.isEmpty]`.
  | isNil
  -- Length in unary `1^{|w|}`.
  | lenUnary
  -- Head-bit negation `[!(w.headD false)]`.
  | notBit
  deriving DecidableEq

/-- Semantic evaluation of a `UnOp`. -/
def evalUnOp : UnOp → Word → Word
  | .headBit, w => [w.headD false]
  | .isNil, w => [w.isEmpty]
  | .lenUnary, w => unary w.length
  | .notBit, w => [!(w.headD false)]

/-- Output length bound for `evalUnOp`: always `≤ w.length + 1`. -/
theorem evalUnOp_length_le (op : UnOp) (w : Word) :
    (evalUnOp op w).length ≤ w.length + 1 := by
  cases op <;> simp [evalUnOp, unary_length]

/-- Binary primitive word operations for `WordProg`. -/
inductive BinOp where
  -- Word concatenation `w₁ ++ w₂`.
  | concat
  -- Boolean conjunction of head bits.
  | andBit
  -- Word equality test `[decide (w₁ = w₂)]`.
  | eqWord
  -- Truncated unary subtraction `unary (|w₁| - |w₂|)`.
  | unarySub
  -- Unary length comparison `[decide (|w₁| ≤ |w₂|)]`.
  | unaryLe
  deriving DecidableEq

/-- Semantic evaluation of a `BinOp`. -/
def evalBinOp : BinOp → Word → Word → Word
  | .concat, w₁, w₂ => w₁ ++ w₂
  | .andBit, w₁, w₂ => [w₁.headD false && w₂.headD false]
  | .eqWord, w₁, w₂ => [decide (w₁ = w₂)]
  | .unarySub, w₁, w₂ => unary (w₁.length - w₂.length)
  | .unaryLe, w₁, w₂ => [decide (w₁.length ≤ w₂.length)]

/-- Output length bound for `evalBinOp`: always `≤ w₁.length + w₂.length + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (w₁ w₂ : Word) :
    (evalBinOp op w₁ w₂).length ≤ w₁.length + w₂.length + 1 := by
  cases op <;> (simp [evalBinOp, unary_length]; try omega)

/-- Compact 9-constructor syntactic clocked word program AST with explicit bit-length charges. -/
inductive WordProg where
  -- Read de Bruijn environment variable `idx`.
  | var (idx : Nat)
  -- Emit literal constant binary word `w`.
  | const (w : Word)
  -- Apply unary primitive `op` to `e`.
  | unOp (op : UnOp) (e : WordProg)
  -- Apply binary primitive `op` to `e₁` and `e₂`.
  | binOp (op : BinOp) (e₁ e₂ : WordProg)
  -- Conditional branch on head bit of `c`.
  | ifBit (c t f : WordProg)
  -- Local binding pushing `e₁` onto environment for `e₂`.
  | letIn (e₁ e₂ : WordProg)
  -- Bit-slice `(w.drop |s|).take |l|`.
  | slice (e s l : WordProg)
  -- Bounded iteration running `step` for `|cnt|` steps with `(acc :: unary idx :: env)`.
  | iter (cnt init step : WordProg)
  -- Invoke closed 1-input program `callee` on the value of `arg` in fresh env `[v]`.
  | call (callee arg : WordProg)
  deriving DecidableEq

/-- Generic bounded-iteration loop over a fuel-consuming step function. -/
def evalIter (runStep : Word → Nat → Nat → Option (Word × Nat)) :
    Nat → Nat → Word → Nat → Option (Word × Nat)
  | _, 0, acc, f => some (acc, f)
  | _, _ + 1, _, 0 => none
  | idx, rem + 1, acc, f + 1 =>
    match runStep acc idx f with
    | none => none
    | some (acc', f') => evalIter runStep (idx + 1) rem acc' f'

/-- Explicit step-charged fuel evaluator for `WordProg`, returning `(output, remainingFuel)`. -/
def evalFuel : WordProg → Nat → List Word → Option (Word × Nat)
  | _, 0, _ => none
  | .var i, fuel + 1, env =>
      let w := env.getD i []
      if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .const w, fuel + 1, _ =>
      if w.length ≤ fuel then some (w, fuel - w.length) else none
  | .unOp op e, fuel + 1, env =>
      match evalFuel e fuel env with
      | none => none
      | some (w, f₁) =>
        if w.length ≤ f₁ then some (evalUnOp op w, f₁ - w.length) else none
  | .binOp op e₁ e₂, fuel + 1, env =>
      match evalFuel e₁ fuel env with
      | none => none
      | some (w₁, f₁) =>
        match evalFuel e₂ f₁ env with
        | none => none
        | some (w₂, f₂) =>
          let c := w₁.length + w₂.length
          if c ≤ f₂ then some (evalBinOp op w₁ w₂, f₂ - c) else none
  | .ifBit c t f, fuel + 1, env =>
      match evalFuel c fuel env with
      | none => none
      | some (wc, f₁) =>
        if wc.headD false then evalFuel t f₁ env else evalFuel f f₁ env
  | .letIn e₁ e₂, fuel + 1, env =>
      match evalFuel e₁ fuel env with
      | none => none
      | some (v, f₁) => evalFuel e₂ f₁ (v :: env)
  | .slice e s l, fuel + 1, env =>
      match evalFuel e fuel env with
      | none => none
      | some (w, f₁) =>
        match evalFuel s f₁ env with
        | none => none
        | some (ws, f₂) =>
          match evalFuel l f₂ env with
          | none => none
          | some (wl, f₃) =>
            let c := w.length + ws.length + wl.length
            if c ≤ f₃ then some ((w.drop ws.length).take wl.length, f₃ - c) else none
  | .iter cnt init step, fuel + 1, env =>
      match evalFuel cnt fuel env with
      | none => none
      | some (wc, f₁) =>
        match evalFuel init f₁ env with
        | none => none
        | some (acc₀, f₂) =>
          evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: env)) 0 wc.length acc₀ f₂
  | .call callee arg, fuel + 1, env =>
      match evalFuel arg fuel env with
      | none => none
      | some (v, f₁) => evalFuel callee f₁ [v]

/-- Single-input top-level execution of a `WordProg` with step budget `fuel`. -/
def evalWordProg (p : WordProg) (fuel : Nat) (x : Word) : Option Word :=
  (evalFuel p fuel [x]).map Prod.fst

/-- Exact fuel-additivity invariant: adding `Δ` fuel preserves output and adds `Δ` to remaining
fuel. -/
theorem evalFuel_add (p : WordProg) :
    ∀ {fuel : Nat} {env : List Word} {out : Word} {rem : Nat} (Δ : Nat),
      evalFuel p fuel env = some (out, rem) →
      evalFuel p (fuel + Δ) env = some (out, rem + Δ) := by
  induction p with
  | var i =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h; split at h
      · cases h; have hle : (env.getD i []).length ≤ f + Δ := by omega
        simp only [Nat.succ_add, evalFuel, hle, ↓reduceIte]; congr 1; congr 1; omega
      · simp at h
  | const w =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h; split at h
      · cases h; have hle : w.length ≤ f + Δ := by omega
        simp only [Nat.succ_add, evalFuel, hle, ↓reduceIte]; congr 1; congr 1; omega
      · simp at h
  | unOp op e ih =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w, f₁⟩; simp only [h₁] at h; split at h
        · cases h; have hle : w.length ≤ f₁ + Δ := by omega
          simp only [Nat.succ_add, evalFuel, ih Δ h₁, hle, ↓reduceIte]; congr 1; congr 1; omega
        · simp at h
  | binOp op e₁ e₂ ih₁ ih₂ =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e₁ f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w₁, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel e₂ f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨w₂, f₂⟩; simp only [h₂] at h; split at h
          · cases h; have hle : w₁.length + w₂.length ≤ f₂ + Δ := by omega
            simp only [Nat.succ_add, evalFuel, ih₁ Δ h₁, ih₂ Δ h₂, hle, ↓reduceIte]
            congr 1; congr 1; omega
          · simp at h
  | ifBit c t f ihc iht ihf =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel c fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨wc, f₁⟩; simp only [h₁] at h
        simp only [Nat.succ_add, evalFuel, ihc Δ h₁]
        split at h <;> simp_all only [↓reduceIte, Bool.false_eq_true]
        · exact iht Δ h
        · exact ihf Δ h
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e₁ fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨v, f₁⟩; simp only [h₁] at h
        simp only [Nat.succ_add, evalFuel, ih₁ Δ h₁]; exact ih₂ Δ h
  | slice e s l ihe ihs ihl =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel s f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨ws, f₂⟩; simp only [h₂] at h
          cases h₃ : evalFuel l f₂ env with
          | none => simp [h₃] at h
          | some r₃ =>
            rcases r₃ with ⟨wl, f₃⟩; simp only [h₃] at h; split at h
            · cases h; have hle : w.length + ws.length + wl.length ≤ f₃ + Δ := by omega
              simp only [Nat.succ_add, evalFuel, ihe Δ h₁, ihs Δ h₂, ihl Δ h₃, hle, ↓reduceIte]
              congr 1; congr 1; omega
            · simp at h
  | iter cnt init step ihc ihi ihs =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel cnt f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨wc, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel init f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨acc₀, f₂⟩
          simp only [h₂] at h
          simp only [Nat.succ_add, evalFuel, ihc Δ h₁, ihi Δ h₂]
          have hloop : ∀ (steps idx : Nat) (acc : Word) (fl : Nat),
              evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: env))
                idx steps acc fl = some (out, rem) →
              evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: env))
                idx steps acc (fl + Δ) = some (out, rem + Δ) := by
            intro steps; induction steps with
            | zero =>
              intro idx acc fl hl
              simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hl ⊢
              exact ⟨hl.1, by omega⟩
            | succ steps ihst =>
              intro idx acc fl hl; cases fl with
              | zero => simp [evalIter] at hl
              | succ fl' =>
                simp only [evalIter] at hl
                cases hs : evalFuel step fl' (acc :: unary idx :: env) with
                | none => simp [hs] at hl
                | some rs =>
                  rcases rs with ⟨acc', f'⟩; simp only [hs] at hl
                  simp only [Nat.succ_add, evalIter, ihs Δ hs]
                  exact ihst (idx + 1) acc' f' hl
          exact hloop wc.length 0 acc₀ f₂ h
  | call callee arg ihc iha =>
    intro fuel env out rem Δ h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel arg fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨v, f₁⟩; simp only [h₁] at h
        simp only [Nat.succ_add, evalFuel, iha Δ h₁]; exact ihc Δ h

/-- Fuel monotonicity for `evalWordProg`. -/
theorem evalWordProg_mono {p : WordProg} {f₁ f₂ : Nat} {x out : Word}
    (hle : f₁ ≤ f₂) (h : evalWordProg p f₁ x = some out) :
    evalWordProg p f₂ x = some out := by
  unfold evalWordProg at h ⊢
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, rem⟩, hev, rfl⟩
  have hadd := evalFuel_add p (f₂ - f₁) hev
  rw [Nat.add_sub_cancel' hle] at hadd; simp [hadd]

/-- Exact fuel-consumption and output-length invariant: `rem ≤ fuel ∧ out.length ≤ fuel - rem`. -/
theorem evalFuel_len_le (p : WordProg) :
    ∀ {fuel : Nat} {env : List Word} {out : Word} {rem : Nat},
      evalFuel p fuel env = some (out, rem) →
      rem ≤ fuel ∧ out.length ≤ fuel - rem := by
  induction p with
  | var i =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f => simp only [evalFuel] at h; split at h <;> [cases h; simp at h]; omega
  | const w =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f => simp only [evalFuel] at h; split at h <;> [cases h; simp at h]; omega
  | unOp op e ih =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w, f₁⟩; simp only [h₁] at h; split at h
        · cases h; have := ih h₁; have := evalUnOp_length_le op w; omega
        · simp at h
  | binOp op e₁ e₂ ih₁ ih₂ =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e₁ f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w₁, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel e₂ f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨w₂, f₂⟩; simp only [h₂] at h; split at h
          · cases h; have := ih₁ h₁; have := ih₂ h₂; have := evalBinOp_length_le op w₁ w₂; omega
          · simp at h
  | ifBit c t f ihc iht ihf =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel c fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨wc, f₁⟩; simp only [h₁] at h; have := ihc h₁
        split at h <;> [have := iht h; have := ihf h] <;> omega
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e₁ fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨v, f₁⟩; simp only [h₁] at h
        have := ih₁ h₁; have := ih₂ h; omega
  | slice e s l ihe ihs ihl =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel e f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨w, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel s f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨ws, f₂⟩; simp only [h₂] at h
          cases h₃ : evalFuel l f₂ env with
          | none => simp [h₃] at h
          | some r₃ =>
            rcases r₃ with ⟨wl, f₃⟩; simp only [h₃] at h; split at h
            · cases h; have := ihe h₁; have := ihs h₂; have := ihl h₃
              have hlen : ((w.drop ws.length).take wl.length).length ≤ wl.length :=
                List.length_take_le _ _
              omega
            · simp at h
  | iter cnt init step ihc ihi ihs =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ f =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel cnt f env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨wc, f₁⟩; simp only [h₁] at h
        cases h₂ : evalFuel init f₁ env with
        | none => simp [h₂] at h
        | some r₂ =>
          rcases r₂ with ⟨acc₀, f₂⟩; simp only [h₂] at h
          have hc := ihc h₁; have hi := ihi h₂
          have hloop : ∀ (steps idx : Nat) (acc : Word) (fl : Nat),
              fl ≤ f + 1 → acc.length ≤ f + 1 - fl →
              evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: env))
                idx steps acc fl = some (out, rem) →
              rem ≤ f + 1 ∧ out.length ≤ f + 1 - rem := by
            intro steps; induction steps with
            | zero =>
              intro idx acc fl hfl hacc hl
              simp only [evalIter, Option.some.injEq, Prod.mk.injEq] at hl
              rcases hl with ⟨rfl, rfl⟩; exact ⟨hfl, hacc⟩
            | succ steps ihst =>
              intro idx acc fl hfl hacc hl; cases fl with
              | zero => simp [evalIter] at hl
              | succ fl' =>
                simp only [evalIter] at hl
                cases hs : evalFuel step fl' (acc :: unary idx :: env) with
                | none => simp [hs] at hl
                | some rs =>
                  rcases rs with ⟨acc', f'⟩; simp only [hs] at hl; have hst := ihs hs
                  exact ihst (idx + 1) acc' f' (by omega) (by omega) hl
          exact hloop wc.length 0 acc₀ f₂ (by omega) (by omega) h
  | call callee arg ihc iha =>
    intro fuel env out rem h; cases fuel with
    | zero => simp [evalFuel] at h
    | succ fl =>
      simp only [evalFuel] at h
      cases h₁ : evalFuel arg fl env with
      | none => simp [h₁] at h
      | some r₁ =>
        rcases r₁ with ⟨v, f₁⟩; simp only [h₁] at h
        have := iha h₁; have := ihc h; omega

/-- Every halted `evalWordProg` output has length at most its step budget `fuel`. -/
theorem evalWordProg_length_le {p : WordProg} {fuel : Nat} {x out : Word}
    (h : evalWordProg p fuel x = some out) : out.length ≤ fuel := by
  unfold evalWordProg at h
  rcases Option.map_eq_some_iff.mp h with ⟨⟨v, rem⟩, hev, rfl⟩
  have hlen := evalFuel_len_le p hev
  dsimp only at hlen ⊢
  omega

/-- Injective encoding of `UnOp` into `Nat`. -/
def encodeUnOp : UnOp → Nat
  | .headBit => 0 | .isNil => 1 | .lenUnary => 2 | .notBit => 3

/-- Injective encoding of `BinOp` into `Nat`. -/
def encodeBinOp : BinOp → Nat
  | .concat => 0 | .andBit => 1 | .eqWord => 2 | .unarySub => 3 | .unaryLe => 4

/-- Explicit injective Gödel encoding of `WordProg` into `Nat`. -/
def encodeWordProg : WordProg → Nat
  | .var i => pairNat 0 i
  | .const w => pairNat 1 (pairNat w.length (wordToNat w))
  | .unOp op e => pairNat 2 (pairNat (encodeUnOp op) (encodeWordProg e))
  | .binOp op e₁ e₂ =>
      pairNat 3 (pair3 (encodeBinOp op) (encodeWordProg e₁) (encodeWordProg e₂))
  | .ifBit c t f => pairNat 4 (pair3 (encodeWordProg c) (encodeWordProg t) (encodeWordProg f))
  | .letIn e₁ e₂ => pairNat 5 (pairNat (encodeWordProg e₁) (encodeWordProg e₂))
  | .slice e s l => pairNat 6 (pair3 (encodeWordProg e) (encodeWordProg s) (encodeWordProg l))
  | .iter c i s => pairNat 7 (pair3 (encodeWordProg c) (encodeWordProg i) (encodeWordProg s))
  | .call f a => pairNat 8 (pairNat (encodeWordProg f) (encodeWordProg a))

/-- `encodeWordProg` is injective. -/
theorem encodeWordProg_injective : Function.Injective encodeWordProg := by
  intro p₁
  induction p₁ with
  | var i₁ =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    · exact congrArg WordProg.var (pairNat_injective h).2
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | const w₁ =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case const w₂ =>
      obtain ⟨hl, hv⟩ := pairNat_injective (pairNat_injective h).2
      exact congrArg WordProg.const (wordToNat_injective_of_length_eq hl hv)
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | unOp op₁ e₁ ih =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case unOp op₂ e₂ =>
      obtain ⟨ho, he⟩ := pairNat_injective (pairNat_injective h).2
      have : op₁ = op₂ := by cases op₁ <;> cases op₂ <;> first | rfl | (simp [encodeUnOp] at ho)
      rw [this, ih he]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | binOp op₁ a₁ b₁ iha ihb =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case binOp op₂ a₂ b₂ =>
      obtain ⟨ho, ha, hb⟩ := pair3_injective (pairNat_injective h).2
      have : op₁ = op₂ := by cases op₁ <;> cases op₂ <;> first | rfl | (simp [encodeBinOp] at ho)
      rw [this, iha ha, ihb hb]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | ifBit a₁ b₁ c₁ iha ihb ihc =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case ifBit a₂ b₂ c₂ =>
      obtain ⟨ha, hb, hc⟩ := pair3_injective (pairNat_injective h).2; rw [iha ha, ihb hb, ihc hc]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | letIn a₁ b₁ iha ihb =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case letIn a₂ b₂ =>
      obtain ⟨ha, hb⟩ := pairNat_injective (pairNat_injective h).2; rw [iha ha, ihb hb]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | slice a₁ b₁ c₁ iha ihb ihc =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case slice a₂ b₂ c₂ =>
      obtain ⟨ha, hb, hc⟩ := pair3_injective (pairNat_injective h).2; rw [iha ha, ihb hb, ihc hc]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | iter a₁ b₁ c₁ iha ihb ihc =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case iter a₂ b₂ c₂ =>
      obtain ⟨ha, hb, hc⟩ := pair3_injective (pairNat_injective h).2; rw [iha ha, ihb hb, ihc hc]
    all_goals exact absurd (pairNat_injective h).1 (by decide)
  | call a₁ b₁ iha ihb =>
    intro p₂ h; cases p₂ <;> simp only [encodeWordProg] at h
    case call a₂ b₂ =>
      obtain ⟨ha, hb⟩ := pairNat_injective (pairNat_injective h).2; rw [iha ha, ihb hb]
    all_goals exact absurd (pairNat_injective h).1 (by decide)

/-- `WordProg` is countable. -/
instance : Countable WordProg :=
  Function.Injective.countable encodeWordProg_injective

/-- Step-bounded evaluation predicate: `p` halts on `env` within `cost` steps returning `val`. -/
def RunsIn (p : WordProg) (env : List Word) (val : Word) (cost : Nat) : Prop :=
  ∃ rem, evalFuel p cost env = some (val, rem)

/-- Monotonicity of `RunsIn` in the step bound. -/
theorem RunsIn.mono {p : WordProg} {env : List Word} {val : Word} {c₁ c₂ : Nat}
    (h : RunsIn p env val c₁) (hle : c₁ ≤ c₂) : RunsIn p env val c₂ := by
  rcases h with ⟨rem, h⟩
  refine ⟨rem + (c₂ - c₁), ?_⟩
  have := evalFuel_add p (c₂ - c₁) h; rwa [Nat.add_sub_cancel' hle] at this

/-- `RunsIn` for `.var i`. -/
theorem RunsIn.var (i : Nat) (env : List Word) :
    RunsIn (.var i) env (env.getD i []) ((env.getD i []).length + 1) :=
  ⟨0, by simp [evalFuel]⟩

/-- `RunsIn` for `.const w`. -/
theorem RunsIn.const (w : Word) (env : List Word) :
    RunsIn (.const w) env w (w.length + 1) :=
  ⟨0, by simp [evalFuel]⟩

/-- `RunsIn` for `.unOp`. -/
theorem RunsIn.unOp (op : UnOp) {e : WordProg} {env : List Word} {w : Word} {c : Nat}
    (h : RunsIn e env w c) :
    RunsIn (.unOp op e) env (evalUnOp op w) (c + w.length + 1) := by
  rcases h with ⟨r, h⟩
  have h' := evalFuel_add e w.length h
  exact ⟨r + w.length - w.length, by simp [evalFuel, h']⟩

/-- `RunsIn` for `.binOp`. -/
theorem RunsIn.binOp (op : BinOp) {e₁ e₂ : WordProg} {env : List Word} {w₁ w₂ : Word}
    {c₁ c₂ : Nat} (h₁ : RunsIn e₁ env w₁ c₁) (h₂ : RunsIn e₂ env w₂ c₂) :
    RunsIn (.binOp op e₁ e₂) env (evalBinOp op w₁ w₂)
      (c₁ + c₂ + w₁.length + w₂.length + 1) := by
  rcases h₁ with ⟨r₁, h₁⟩; rcases h₂ with ⟨r₂, h₂⟩
  have h1' := evalFuel_add e₁ (c₂ + w₁.length + w₂.length) h₁
  have h2' := evalFuel_add e₂ (r₁ + w₁.length + w₂.length) h₂
  have hre1 : c₁ + (c₂ + w₁.length + w₂.length) = c₁ + c₂ + w₁.length + w₂.length := by omega
  have hre2 : r₁ + (c₂ + w₁.length + w₂.length) = c₂ + (r₁ + w₁.length + w₂.length) := by omega
  rw [hre1] at h1'; rw [← hre2] at h2'
  refine ⟨r₂ + (r₁ + w₁.length + w₂.length) - (w₁.length + w₂.length), ?_⟩
  simp only [evalFuel, h1', h2']
  have hle : w₁.length + w₂.length ≤ r₂ + (r₁ + w₁.length + w₂.length) := by omega
  simp [hle]

/-- `RunsIn` for `.ifBit`. -/
theorem RunsIn.ifBit {c t f : WordProg} {env : List Word} {wc w : Word} {cc cb : Nat}
    (hc : RunsIn c env wc cc)
    (hb : if wc.headD false then RunsIn t env w cb else RunsIn f env w cb) :
    RunsIn (.ifBit c t f) env w (cc + cb + 1) := by
  rcases hc with ⟨rc, hc⟩
  have hc' := evalFuel_add c cb hc
  cases hhd : wc.headD false
  · simp only [hhd, Bool.false_eq_true, ↓reduceIte] at hb
    rcases hb with ⟨rb, hb⟩; have hb' := evalFuel_add f rc hb; rw [Nat.add_comm cb rc] at hb'
    exact ⟨rb + rc, by simp only [evalFuel, hc', hhd, Bool.false_eq_true, ↓reduceIte]; exact hb'⟩
  · simp only [hhd, ↓reduceIte] at hb
    rcases hb with ⟨rb, hb⟩; have hb' := evalFuel_add t rc hb; rw [Nat.add_comm cb rc] at hb'
    exact ⟨rb + rc, by simp only [evalFuel, hc', hhd, ↓reduceIte]; exact hb'⟩

/-- `RunsIn` for `.letIn`. -/
theorem RunsIn.letIn {e₁ e₂ : WordProg} {env : List Word} {v w : Word} {c₁ c₂ : Nat}
    (h₁ : RunsIn e₁ env v c₁) (h₂ : RunsIn e₂ (v :: env) w c₂) :
    RunsIn (.letIn e₁ e₂) env w (c₁ + c₂ + 1) := by
  rcases h₁ with ⟨r₁, h₁⟩; rcases h₂ with ⟨r₂, h₂⟩
  have h1' := evalFuel_add e₁ c₂ h₁; have h2' := evalFuel_add e₂ r₁ h₂
  rw [Nat.add_comm c₂ r₁] at h2'
  exact ⟨r₂ + r₁, by simp [evalFuel, h1', h2']⟩

/-- `RunsIn` for `.slice`. -/
theorem RunsIn.slice {e s l : WordProg} {env : List Word} {w ws wl : Word} {ce cs cl : Nat}
    (he : RunsIn e env w ce) (hs : RunsIn s env ws cs) (hl : RunsIn l env wl cl) :
    RunsIn (.slice e s l) env ((w.drop ws.length).take wl.length)
      (ce + cs + cl + w.length + ws.length + wl.length + 1) := by
  rcases he with ⟨re, he⟩; rcases hs with ⟨rs, hs⟩; rcases hl with ⟨rl, hl⟩
  let tail := w.length + ws.length + wl.length
  have he' := evalFuel_add e (cs + cl + tail) he
  have hs' := evalFuel_add s (re + cl + tail) hs
  have hl' := evalFuel_add l (rs + re + tail) hl
  have h1 : ce + (cs + cl + tail) = ce + cs + cl + w.length + ws.length + wl.length := by omega
  have h2 : re + (cs + cl + tail) = cs + (re + cl + tail) := by omega
  have h3 : rs + (re + cl + tail) = cl + (rs + re + tail) := by omega
  rw [h1] at he'; rw [← h2] at hs'; rw [← h3] at hl'
  refine ⟨rl + (rs + re + tail) - tail, ?_⟩
  simp only [evalFuel, he', hs', hl']
  have hle : w.length + ws.length + wl.length ≤ rl + (rs + re + tail) := by omega
  simp [tail, hle]

/-- `RunsIn` for `.iter` with uniform per-step fuel bound `cs` and invariant `inv : Nat → Word`. -/
theorem RunsIn.iter {cnt init step : WordProg} {env : List Word} {wc : Word}
    {cc ci cs : Nat} (inv : Nat → Word)
    (hc : RunsIn cnt env wc cc)
    (hi : RunsIn init env (inv 0) ci)
    (hs : ∀ idx < wc.length, RunsIn step (inv idx :: unary idx :: env) (inv (idx + 1)) cs) :
    RunsIn (.iter cnt init step) env (inv wc.length) (cc + ci + wc.length * (cs + 1) + 1) := by
  rcases hc with ⟨rc, hc⟩; rcases hi with ⟨ri, hi⟩
  have hloop : ∀ (k idx extra : Nat), idx + k = wc.length →
      ∃ rem, evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: env))
        idx k (inv idx) (k * (cs + 1) + extra) =
        some (inv (idx + k), rem) := by
    intro k; induction k with
    | zero => intro idx extra _; exact ⟨extra, by simp [evalIter]⟩
    | succ k ih =>
      intro idx extra hsum
      rcases hs idx (by omega) with ⟨rs, hst⟩
      have hst' := evalFuel_add step (k * (cs + 1) + extra) hst
      have hfuel : (k + 1) * (cs + 1) + extra = (cs + (k * (cs + 1) + extra)) + 1 := by ring
      rw [hfuel]; simp only [evalIter, hst']
      have hre : rs + (k * (cs + 1) + extra) = k * (cs + 1) + (rs + extra) := by omega
      rw [hre]
      obtain ⟨rem, hrem⟩ := ih (idx + 1) (rs + extra) (by omega)
      exact ⟨rem, by simpa [Nat.add_assoc, Nat.add_comm 1 k] using hrem⟩
  have hc' := evalFuel_add cnt (ci + wc.length * (cs + 1)) hc
  have hi' := evalFuel_add init (rc + wc.length * (cs + 1)) hi
  have h1 : cc + (ci + wc.length * (cs + 1)) = cc + ci + wc.length * (cs + 1) := by omega
  have h2 : rc + (ci + wc.length * (cs + 1)) = ci + (rc + wc.length * (cs + 1)) := by omega
  rw [h1] at hc'; rw [← h2] at hi'
  obtain ⟨rem, hrem⟩ := hloop wc.length 0 (ri + rc) (Nat.zero_add _)
  refine ⟨rem, ?_⟩
  simp only [evalFuel, hc', hi']
  have h3 : ri + (rc + wc.length * (cs + 1)) = wc.length * (cs + 1) + (ri + rc) := by omega
  rw [h3]; simpa using hrem

/-- `RunsIn` for `.call callee arg`. -/
theorem RunsIn.call {callee arg : WordProg} {env : List Word} {v out : Word} {ca cc : Nat}
    (ha : RunsIn arg env v ca) (hc : RunsIn callee [v] out cc) :
    RunsIn (.call callee arg) env out (ca + cc + 1) := by
  rcases ha with ⟨ra, ha⟩; rcases hc with ⟨rc, hc⟩
  have ha' := evalFuel_add arg cc ha; have hc' := evalFuel_add callee ra hc
  rw [Nat.add_comm cc ra] at hc'
  exact ⟨rc + ra, by simp [evalFuel, ha', hc']⟩

/-- Shift all free de Bruijn variable indices in a `WordProg` by `d` above cutoff `c`. -/
def shiftProg (d c : Nat) : WordProg → WordProg
  | .var i => .var (if c ≤ i then i + d else i)
  | .const w => .const w
  | .unOp op e => .unOp op (shiftProg d c e)
  | .binOp op e₁ e₂ => .binOp op (shiftProg d c e₁) (shiftProg d c e₂)
  | .ifBit cond t f => .ifBit (shiftProg d c cond) (shiftProg d c t) (shiftProg d c f)
  | .letIn e₁ e₂ => .letIn (shiftProg d c e₁) (shiftProg d (c + 1) e₂)
  | .slice e s l => .slice (shiftProg d c e) (shiftProg d c s) (shiftProg d c l)
  | .iter cnt init step =>
      .iter (shiftProg d c cnt) (shiftProg d c init) (shiftProg d (c + 2) step)
  | .call callee arg => .call callee (shiftProg d c arg)

/-- Environment weakening lemma for `shiftProg`. -/
theorem evalFuel_shiftProg (p : WordProg) :
    ∀ (pre mid suf : List Word) (fuel : Nat),
      evalFuel (shiftProg mid.length pre.length p) fuel (pre ++ mid ++ suf) =
        evalFuel p fuel (pre ++ suf) := by
  induction p with
  | var i =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f =>
      simp only [shiftProg, evalFuel]
      have hget : (pre ++ mid ++ suf).getD (if pre.length ≤ i then i + mid.length else i) [] =
          (pre ++ suf).getD i [] := by
        split_ifs with hi
        · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
          have hsub : i + mid.length - pre.length = mid.length + (i - pre.length) := by omega
          rw [hsub, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
        · simp only [List.getD_eq_getElem?_getD, List.append_assoc]
          rw [List.getElem?_append_left (by omega), List.getElem?_append_left (by omega)]
      rw [hget]
  | const w => intro _ _ _ fuel; cases fuel <;> rfl
  | unOp op e ih =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f => simp only [shiftProg, evalFuel, ih]
  | binOp op e₁ e₂ ih₁ ih₂ =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f => simp only [shiftProg, evalFuel, ih₁, ih₂]
  | ifBit c t f ihc iht ihf =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ fl => simp only [shiftProg, evalFuel, ihc, iht, ihf]
  | letIn e₁ e₂ ih₁ ih₂ =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ fl =>
      simp only [shiftProg, evalFuel, ih₁]
      cases evalFuel e₁ fl (pre ++ suf) with
      | none => rfl
      | some res =>
        simpa only [List.length_cons, List.cons_append] using ih₂ (res.1 :: pre) mid suf res.2
  | slice e s l ihe ihs ihl =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f => simp only [shiftProg, evalFuel, ihe, ihs, ihl]
  | iter cnt init step ihc ihi ihs =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f =>
      simp only [shiftProg, evalFuel, ihc, ihi]
      cases h₁ : evalFuel cnt f (pre ++ suf) with
      | none => rfl
      | some rc =>
        rcases rc with ⟨wc, f₁⟩
        dsimp only
        cases h₂ : evalFuel init f₁ (pre ++ suf) with
        | none => rfl
        | some ri =>
          rcases ri with ⟨acc₀, f₂⟩
          dsimp only
          have hloop : ∀ (rem idx : Nat) (acc : Word) (fl : Nat),
              evalIter (fun acc idx f => evalFuel (shiftProg mid.length (pre.length + 2) step) f
                (acc :: unary idx :: (pre ++ mid ++ suf))) idx rem acc fl =
              evalIter (fun acc idx f => evalFuel step f (acc :: unary idx :: (pre ++ suf)))
                idx rem acc fl := by
            intro rem; induction rem with
            | zero => intro _ _ _; rfl
            | succ rem ih =>
              intro idx acc fl; cases fl with
              | zero => rfl
              | succ fl' =>
                simp only [evalIter]
                have hs := ihs (acc :: unary idx :: pre) mid suf fl'
                simp only [List.length_cons, List.cons_append] at hs; rw [hs]
                cases evalFuel step fl' (acc :: unary idx :: (pre ++ suf)) with
                | none => rfl
                | some rs => exact ih (idx + 1) rs.1 rs.2
          exact hloop wc.length 0 acc₀ f₂
  | call callee arg _ iha =>
    intro pre mid suf fuel; cases fuel with
    | zero => rfl
    | succ f => simp only [shiftProg, evalFuel, iha]

/-- Weakening a `RunsIn` derivation by prepending `mid` to the environment. -/
theorem RunsIn.weaken {p : WordProg} {mid env : List Word} {val : Word} {c : Nat}
    (h : RunsIn p env val c) :
    RunsIn (shiftProg mid.length 0 p) (mid ++ env) val c := by
  rcases h with ⟨rem, h⟩
  exact ⟨rem, by simpa using (evalFuel_shiftProg p [] mid env c).trans h⟩

/-- Concrete deterministic polynomial-time word function computed by a clocked `WordProg`. -/
def PolyWordFn (f : Word → Word) : Prop :=
  ∃ (p : WordProg) (B : PolyBound), ∀ x : Word, RunsIn p [x] (f x) (B.eval x.length)

/-- Extract `evalWordProg` equality from `PolyWordFn`. -/
theorem PolyWordFn.exists_eval {f : Word → Word} (hf : PolyWordFn f) :
    ∃ (p : WordProg) (B : PolyBound),
      ∀ x : Word, evalWordProg p (B.eval x.length) x = some (f x) := by
  rcases hf with ⟨p, B, hB⟩
  refine ⟨p, B, fun x => ?_⟩
  rcases hB x with ⟨rem, hrem⟩; simp [evalWordProg, hrem]

/-- Every `PolyWordFn` has a polynomial output-length bound. -/
theorem PolyWordFn.len_bound {f : Word → Word} (hf : PolyWordFn f) :
    ∃ B : PolyBound, ∀ x : Word, (f x).length ≤ B.eval x.length := by
  rcases hf.exists_eval with ⟨_, B, hB⟩
  exact ⟨B, fun x => evalWordProg_length_le (hB x)⟩

/-- Extensionality for `PolyWordFn`. -/
theorem PolyWordFn.of_eq {f g : Word → Word} (hf : PolyWordFn f) (heq : ∀ x, f x = g x) :
    PolyWordFn g := by
  rcases hf with ⟨p, B, hB⟩
  exact ⟨p, B, fun x => by rw [← heq x]; exact hB x⟩

/-- Composition of two `PolyWordFn` functions is a `PolyWordFn`. -/
theorem PolyWordFn.comp {g f : Word → Word} (hg : PolyWordFn g) (hf : PolyWordFn f) :
    PolyWordFn (fun x => g (f x)) := by
  rcases hf with ⟨pf, Bf, hBf⟩; rcases hg with ⟨pg, Bg, hBg⟩
  refine ⟨.call pg pf, (Bf.add (Bg.comp Bf)).add (PolyBound.const 1), fun x => ?_⟩
  have h1 := hBf x
  have hlen : (f x).length ≤ Bf.eval x.length := by
    rcases h1 with ⟨r, hr⟩; have := evalFuel_len_le pf hr; omega
  have h2 := (hBg (f x)).mono (le_trans (Bg.eval_mono hlen) (Bg.eval_comp_ge Bf x.length))
  refine (RunsIn.call h1 h2).mono ?_
  have ha := Bf.eval_add_ge (Bg.comp Bf) x.length
  have hb := (Bf.add (Bg.comp Bf)).eval_add_ge (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hb; omega

/-- Concrete deterministic polynomial time `P` over `WordProg`. -/
def InP (L : Lang) : Prop := PolyWordFn (fun x => [L x])

/-- Concrete nondeterministic polynomial time `NP` over `WordProg`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Lang) (W : PolyBound), InP V ∧
    ∀ x : Word, L x = true ↔ ∃ w : Word, w.length ≤ W.eval x.length ∧ V (encodePair x w) = true

/-- Concrete non-uniform polynomial time with polynomial-length advice (`P/poly`). -/
def InPWithAdvice (L : Lang) : Prop :=
  ∃ (V : Lang) (a : Nat → Word) (A : PolyBound), InP V ∧
    (∀ n : Nat, (a n).length ≤ A.eval n) ∧
    (∀ x : Word, L x = V (encodePair x (a x.length)))

/-- A language `S` is sparse (`SPARSE`) if the number of `n`-bit positive instances is bounded
by a polynomial `p(n)`. -/
def IsSparse (S : Lang) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat,
    (Finset.univ.filter fun w : Fin n → Bool => S (List.ofFn w) = true).card ≤ p.eval n

/-- A language `T` is tally (`TALLY`) if every positive instance lies in `{1}^*`. -/
def IsTally (T : Lang) : Prop :=
  ∀ x : Word, T x = true → isUnary x = true

/-- Co-sparse language (`Sᶜ ∈ SPARSE`). -/
def IsCoSparse (S : Lang) : Prop := IsSparse (complLang S)

/-- Co-tally language (`Tᶜ ∈ TALLY`). -/
def IsCoTally (T : Lang) : Prop := IsTally (complLang T)

/-- Every tally language is sparse (at most `1` positive string per length `n`). -/
theorem IsTally.isSparse {T : Lang} (hT : IsTally T) : IsSparse T := by
  refine ⟨PolyBound.const 1, fun n => ?_⟩
  have hsub : (Finset.univ.filter fun w : Fin n → Bool => T (List.ofFn w) = true) ⊆
      ({fun _ : Fin n => true} : Finset (Fin n → Bool)) := by
    intro w hw; rw [Finset.mem_singleton]
    have hun := (isUnary_iff_all_true _).mp (hT _ (Finset.mem_filter.mp hw).2)
    funext i; exact hun (w i) (by simp)
  simpa [PolyBound.eval_const] using Finset.card_le_card hsub

/-! ### Section 2b: Concrete `WordProg` Arithmetic, Codec, Prime, and List Library -/

/-- Shorthand constructors for readable `WordProg` assembly. -/
abbrev wpConcat (e₁ e₂ : WordProg) : WordProg := .binOp .concat e₁ e₂
/-- Shorthand for head-bit extraction. -/
abbrev wpHead (e : WordProg) : WordProg := .unOp .headBit e
/-- Shorthand for emptiness test. -/
abbrev wpIsNil (e : WordProg) : WordProg := .unOp .isNil e
/-- Shorthand for unary length. -/
abbrev wpLen (e : WordProg) : WordProg := .unOp .lenUnary e
/-- Shorthand for head-bit negation. -/
abbrev wpNot (e : WordProg) : WordProg := .unOp .notBit e
/-- Shorthand for head-bit conjunction. -/
abbrev wpAnd (e₁ e₂ : WordProg) : WordProg := .binOp .andBit e₁ e₂
/-- Shorthand for word equality test. -/
abbrev wpEq (e₁ e₂ : WordProg) : WordProg := .binOp .eqWord e₁ e₂
/-- Shorthand for unary subtraction. -/
abbrev wpSub (e₁ e₂ : WordProg) : WordProg := .binOp .unarySub e₁ e₂
/-- Shorthand for unary `≤`. -/
abbrev wpLe (e₁ e₂ : WordProg) : WordProg := .binOp .unaryLe e₁ e₂

/-- Extract bit `|idx|` of `e` as `[w.getD |idx| false]`. -/
def bitAtProg (e idx : WordProg) : WordProg :=
  wpHead (.slice e idx (.const [true]))

/-- `RunsIn` specification for `bitAtProg`. -/
theorem RunsIn.bitAt {e idx : WordProg} {env : List Word} {w wi : Word} {ce ci : Nat}
    (he : RunsIn e env w ce) (hi : RunsIn idx env wi ci) :
    RunsIn (bitAtProg e idx) env [w.getD wi.length false]
      (ce + ci + w.length + wi.length + 7) := by
  have hsl := RunsIn.slice he hi (RunsIn.const [true] env)
  have hhd := RunsIn.unOp .headBit hsl
  have heq : ((w.drop wi.length).take 1).headD false = w.getD wi.length false := by
    by_cases hlt : wi.length < w.length
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      cases hdrop : w.drop wi.length with
      | nil => have := congrArg List.length hdrop; simp at this; omega
      | cons b bs =>
        have h0 : (w.drop wi.length)[0]'(by rw [hdrop]; simp) = w[wi.length + 0]'(by omega) :=
          List.getElem_drop
        simp only [Nat.add_zero, hdrop, List.getElem_cons_zero] at h0
        simp [h0]
    · have hge : w.length ≤ wi.length := by omega
      rw [List.drop_eq_nil_of_le hge, List.take_nil, List.headD_nil,
        List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none]
  simp only [evalUnOp] at hhd
  have h1 : ([true] : Word).length = 1 := rfl
  rw [h1] at hhd
  rw [heq] at hhd
  have htk : ((w.drop wi.length).take 1).length ≤ 1 := List.length_take_le _ _
  exact hhd.mono (by omega)

/-- Helper: `leadingTrues` on `w.take (k + 1)`. -/
private theorem leadingTrues_take_succ (w : Word) (k : Nat) (hk : k < w.length) :
    leadingTrues (w.take (k + 1)) =
      if leadingTrues (w.take k) = k ∧ w.getD k false = true then k + 1
      else leadingTrues (w.take k) := by
  induction w generalizing k with
  | nil => simp at hk
  | cons b bs ih =>
    cases k with
    | zero => cases b <;> simp [leadingTrues]
    | succ k' =>
      simp only [List.length_cons, Nat.add_lt_add_iff_right] at hk
      cases b with
      | false => simp [leadingTrues]
      | true =>
        simp only [List.take_succ_cons, leadingTrues, List.getD_cons_succ]
        rw [ih k' hk]
        cases hb : bs.getD k' false <;> by_cases ha : leadingTrues (bs.take k') = k' <;>
          simp [ha]

/-- `leadingTrues (w.take k) ≤ k` for every `k`. -/
private theorem leadingTrues_take_le (w : Word) (k : Nat) : leadingTrues (w.take k) ≤ k := by
  induction w generalizing k with
  | nil => simp [leadingTrues]
  | cons b bs ih =>
    cases k with
    | zero => simp [leadingTrues]
    | succ k' =>
      cases b with
      | false => simp [leadingTrues]
      | true => simp only [List.take_succ_cons, leadingTrues]; have := ih k'; omega

/-- Concrete `WordProg` computing `unary (leadingTrues w)`. -/
def leadingTruesProg (e : WordProg) : WordProg :=
  .letIn e
    (.iter (wpLen (.var 0)) (.const [])
      (.ifBit
        (wpAnd (wpEq (.var 0) (.var 1)) (bitAtProg (.var 2) (.var 1)))
        (wpConcat (.var 0) (.const [true]))
        (.var 0)))

/-- `RunsIn` specification for `leadingTruesProg`. -/
theorem RunsIn.leadingTrues {e : WordProg} {env : List Word} {w : Word} {ce : Nat}
    (he : RunsIn e env w ce) :
    RunsIn (leadingTruesProg e) env (unary (BHL95.leadingTrues w))
      (ce + (w.length + 1) * (12 * w.length + 40) + 10) := by
  let env' := w :: env
  have hcnt := RunsIn.unOp .lenUnary (RunsIn.var 0 env')
  simp only [evalUnOp, env', List.getD_cons_zero] at hcnt
  have hinit : RunsIn (.const []) env' (unary (BHL95.leadingTrues (w.take 0))) 1 := by
    simpa [BHL95.leadingTrues, unary] using RunsIn.const [] env'
  have hiter := RunsIn.iter
    (step := .ifBit (wpAnd (wpEq (.var 0) (.var 1)) (bitAtProg (.var 2) (.var 1)))
      (wpConcat (.var 0) (.const [true])) (.var 0))
    (inv := fun k => unary (BHL95.leadingTrues (w.take k))) hcnt hinit
    (cs := 11 * w.length + 32) (fun idx hidx => by
      simp only [unary_length] at hidx
      let senv := unary (BHL95.leadingTrues (w.take idx)) :: unary idx :: env'
      have hle := leadingTrues_take_le w idx
      have hv0 : RunsIn (.var 0) senv (unary (BHL95.leadingTrues (w.take idx)))
          (BHL95.leadingTrues (w.take idx) + 1) := by
        simpa [senv, unary_length] using RunsIn.var 0 senv
      have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
        simpa [senv, unary_length] using RunsIn.var 1 senv
      have hv2 : RunsIn (.var 2) senv w (w.length + 1) := by
        simpa [senv, env'] using RunsIn.var 2 senv
      have hcond := RunsIn.binOp .andBit (RunsIn.binOp .eqWord hv0 hv1) (RunsIn.bitAt hv2 hv1)
      simp only [evalBinOp, List.headD_cons, unary_length] at hcond
      have hcond_val :
          (decide (unary (BHL95.leadingTrues (w.take idx)) = unary idx) && w.getD idx false) =
          decide (BHL95.leadingTrues (w.take idx) = idx ∧ w.getD idx false = true) := by
        by_cases h1 : BHL95.leadingTrues (w.take idx) = idx <;> cases h2 : w.getD idx false
        · simp [h1]
        · simp [h1]
        · have hne : unary (BHL95.leadingTrues (w.take idx)) ≠ unary idx :=
            fun h => h1 (unary_injective h)
          simp [h1, hne]
        · have hne : unary (BHL95.leadingTrues (w.take idx)) ≠ unary idx :=
            fun h => h1 (unary_injective h)
          simp [h1, hne]
      rw [hcond_val] at hcond
      have hbr :
          if ([decide (BHL95.leadingTrues (w.take idx) = idx ∧ w.getD idx false = true)]).headD false
          then RunsIn (wpConcat (.var 0) (.const [true])) senv
              (unary (BHL95.leadingTrues (w.take (idx + 1)))) (2 * w.length + 6)
          else RunsIn (.var 0) senv (unary (BHL95.leadingTrues (w.take (idx + 1)))) (2 * w.length + 6) := by
        simp only [List.headD_cons, decide_eq_true_eq]
        rw [leadingTrues_take_succ w idx hidx]
        split_ifs with h
        · have hc := RunsIn.binOp .concat hv0 (RunsIn.const [true] senv)
          simp only [evalBinOp] at hc; rw [h.1, unary_append_true] at hc
          exact hc.mono (by simp only [unary_length, List.length_cons, List.length_nil]; omega)
        · exact hv0.mono (by omega)
      exact (RunsIn.ifBit hcond hbr).mono (by
        simp only [List.length_cons, List.length_nil]; omega))
  rw [unary_length, List.take_length] at hiter
  exact (RunsIn.letIn he hiter).mono (by nlinarith)

/-- Concrete `WordProg` computing `decodePairFst z`. -/
def decodePairFstProg (e : WordProg) : WordProg :=
  .letIn e
    (.letIn (leadingTruesProg (.var 0))
      (.slice (.var 1) (wpConcat (.var 0) (.const [true])) (.var 0)))

/-- `RunsIn` specification for `decodePairFstProg`. -/
theorem RunsIn.decodePairFst {e : WordProg} {env : List Word} {z : Word} {ce : Nat}
    (he : RunsIn e env z ce) :
    RunsIn (decodePairFstProg e) env (BHL95.decodePairFst z)
      (ce + (z.length + 1) * (12 * z.length + 60) + 40) := by
  let env1 := z :: env
  have hlt := RunsIn.leadingTrues (RunsIn.var 0 env1)
  simp only [env1, List.getD_cons_zero] at hlt
  let k := BHL95.leadingTrues z; let env2 := unary k :: env1
  have hv1 : RunsIn (.var 1) env2 z (z.length + 1) := by simpa [env2, env1] using RunsIn.var 1 env2
  have hv0 : RunsIn (.var 0) env2 (unary k) (k + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  have hs := RunsIn.binOp .concat hv0 (RunsIn.const [true] env2)
  simp only [evalBinOp] at hs
  have hsl := RunsIn.slice hv1 hs hv0
  have hbody := RunsIn.letIn hlt hsl
  have htot := RunsIn.letIn he hbody
  have hval : ((z.drop (unary k ++ [true]).length).take (unary k).length) = BHL95.decodePairFst z := by
    simp [BHL95.decodePairFst, k, unary_length]
  rw [hval] at htot
  refine htot.mono ?_
  have hk : k ≤ z.length := by simpa [k] using leadingTrues_take_le z z.length
  simp only [unary_length, List.length_append, List.length_cons, List.length_nil]; nlinarith

/-- Concrete `WordProg` computing `decodePairSnd z`. -/
def decodePairSndProg (e : WordProg) : WordProg :=
  .letIn e
    (.letIn (leadingTruesProg (.var 0))
      (.slice (.var 1)
        (wpConcat (wpConcat (.var 0) (.var 0)) (.const [true]))
        (wpLen (.var 1))))

/-- `RunsIn` specification for `decodePairSndProg`. -/
theorem RunsIn.decodePairSnd {e : WordProg} {env : List Word} {z : Word} {ce : Nat}
    (he : RunsIn e env z ce) :
    RunsIn (decodePairSndProg e) env (BHL95.decodePairSnd z)
      (ce + (z.length + 1) * (12 * z.length + 70) + 50) := by
  let env1 := z :: env
  have hlt := RunsIn.leadingTrues (RunsIn.var 0 env1)
  simp only [env1, List.getD_cons_zero] at hlt
  let k := BHL95.leadingTrues z; let env2 := unary k :: env1
  have hv1 : RunsIn (.var 1) env2 z (z.length + 1) := by simpa [env2, env1] using RunsIn.var 1 env2
  have hv0 : RunsIn (.var 0) env2 (unary k) (k + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  have h2k := RunsIn.binOp .concat hv0 hv0
  have hs := RunsIn.binOp .concat h2k (RunsIn.const [true] env2)
  have hlen := RunsIn.unOp .lenUnary hv1
  simp only [evalBinOp, evalUnOp] at h2k hs hlen
  have hsl := RunsIn.slice hv1 hs hlen
  have htake : (z.drop (2 * k + 1)).take z.length = z.drop (2 * k + 1) :=
    List.take_of_length_le (by simp)
  have hlen2 : (unary k ++ unary k ++ [true]).length = 2 * k + 1 := by simp [unary_length]; omega
  rw [hlen2, unary_length, htake] at hsl
  have htot := RunsIn.letIn he (RunsIn.letIn hlt hsl)
  refine htot.mono ?_
  have hk : k ≤ z.length := by simpa [k] using leadingTrues_take_le z z.length
  simp only [unary_length, List.length_append, List.length_cons, List.length_nil]; nlinarith

/-- Concrete `WordProg` computing `encodePair x y`. -/
def encodePairProg (e₁ e₂ : WordProg) : WordProg :=
  .letIn e₁
    (wpConcat (wpConcat (wpConcat (wpLen (.var 0)) (.const [false])) (.var 0))
      (shiftProg 1 0 e₂))

/-- `RunsIn` specification for `encodePairProg`. -/
theorem RunsIn.encodePair {e₁ e₂ : WordProg} {env : List Word} {x y : Word} {c₁ c₂ : Nat}
    (h₁ : RunsIn e₁ env x c₁) (h₂ : RunsIn e₂ env y c₂) :
    RunsIn (encodePairProg e₁ e₂) env (BHL95.encodePair x y)
      (c₁ + c₂ + 8 * x.length + 2 * y.length + 15) := by
  let env1 := x :: env
  have hv0 : RunsIn (.var 0) env1 x (x.length + 1) := by simpa [env1] using RunsIn.var 0 env1
  have hlen := RunsIn.unOp .lenUnary hv0; simp only [evalUnOp] at hlen
  have hc1 := RunsIn.binOp .concat hlen (RunsIn.const [false] env1)
  have hc2 := RunsIn.binOp .concat hc1 hv0
  have h2w : RunsIn (shiftProg 1 0 e₂) env1 y c₂ := by
    simpa [env1] using RunsIn.weaken (mid := [x]) h₂
  have hc3 := RunsIn.binOp .concat hc2 h2w
  simp only [evalBinOp] at hc1 hc2 hc3
  have htot := RunsIn.letIn h₁ hc3
  refine htot.mono ?_
  simp only [unary_length, List.length_append, List.length_cons, List.length_nil]; omega

/-- `decodePairFst` is a `PolyWordFn`. -/
theorem polyWordFn_decodePairFst : PolyWordFn decodePairFst := by
  refine ⟨decodePairFstProg (.var 0), ⟨120, 2⟩, fun z => ?_⟩
  refine (RunsIn.decodePairFst (RunsIn.var 0 [z])).mono ?_
  simp only [PolyBound.eval, List.getD_cons_zero]; nlinarith

/-- `decodePairSnd` is a `PolyWordFn`. -/
theorem polyWordFn_decodePairSnd : PolyWordFn decodePairSnd := by
  refine ⟨decodePairSndProg (.var 0), ⟨140, 2⟩, fun z => ?_⟩
  refine (RunsIn.decodePairSnd (RunsIn.var 0 [z])).mono ?_
  simp only [PolyBound.eval, List.getD_cons_zero]; nlinarith

/-- Every language in `InP` lies in `InNP` (with empty witnesses). -/
theorem InP.toInNP {L : Lang} (hL : InP L) : InNP L :=
  ⟨fun z => L (decodePairFst z), PolyBound.const 0, hL.comp polyWordFn_decodePairFst, fun x =>
    ⟨fun hx => ⟨[], by simp, by simpa using hx⟩, fun ⟨_, _, hw⟩ => by simpa using hw⟩⟩

/-- Every language in `InP` lies in `InPWithAdvice` (with empty advice). -/
theorem InP.toInPWithAdvice {L : Lang} (hL : InP L) : InPWithAdvice L :=
  ⟨fun z => L (decodePairFst z), fun _ => [], PolyBound.const 0,
    hL.comp polyWordFn_decodePairFst, fun _ => by simp, fun x => by simp⟩

/-- Concrete `WordProg` computing `[isUnary w]`. -/
def isUnaryProg (e : WordProg) : WordProg :=
  .letIn e (wpEq (.var 0) (wpLen (.var 0)))

/-- `RunsIn` specification for `isUnaryProg`. -/
theorem RunsIn.isUnary {e : WordProg} {env : List Word} {w : Word} {ce : Nat}
    (he : RunsIn e env w ce) :
    RunsIn (isUnaryProg e) env [isUnary w] (ce + 5 * w.length + 6) := by
  let env1 := w :: env
  have hv0 : RunsIn (.var 0) env1 w (w.length + 1) := by simpa [env1] using RunsIn.var 0 env1
  have hlen := RunsIn.unOp .lenUnary hv0; simp only [evalUnOp] at hlen
  have heq := RunsIn.binOp .eqWord hv0 hlen; simp only [evalBinOp] at heq
  exact (RunsIn.letIn he heq).mono (by simp [unary_length]; omega)

/-- Concrete `WordProg` computing unary multiplication `unary (|w₁| * |w₂|)`. -/
def unaryMulProg (e₁ e₂ : WordProg) : WordProg :=
  .letIn e₁ (.letIn (shiftProg 1 0 e₂) (.iter (.var 1) (.const []) (wpConcat (.var 0) (.var 2))))

/-- `RunsIn` specification for `unaryMulProg` on unary inputs. -/
theorem RunsIn.unaryMul {e₁ e₂ : WordProg} {env : List Word} {a b : Nat} {c₁ c₂ : Nat}
    (h₁ : RunsIn e₁ env (unary a) c₁) (h₂ : RunsIn e₂ env (unary b) c₂) :
    RunsIn (unaryMulProg e₁ e₂) env (unary (a * b))
      (c₁ + c₂ + 2 * a * a * b + 3 * a * b + 5 * a + 6) := by
  let env1 := unary a :: env
  have h₂' : RunsIn (shiftProg 1 0 e₂) env1 (unary b) c₂ := by
    simpa [env1] using RunsIn.weaken (mid := [unary a]) h₂
  let env2 := unary b :: env1
  have hcnt : RunsIn (.var 1) env2 (unary a) (a + 1) := by
    simpa [env2, env1, unary_length] using RunsIn.var 1 env2
  have hinit : RunsIn (.const []) env2 (unary (0 * b)) 1 := by
    simpa [unary] using RunsIn.const [] env2
  have hiter := RunsIn.iter (step := wpConcat (.var 0) (.var 2))
    (inv := fun k => unary (k * b)) hcnt hinit
    (cs := 2 * a * b + 2 * b + 3) (fun idx hidx => by
      simp only [unary_length] at hidx
      let senv := unary (idx * b) :: unary idx :: env2
      have hv0 : RunsIn (.var 0) senv (unary (idx * b)) (idx * b + 1) := by
        simpa [senv, unary_length] using RunsIn.var 0 senv
      have hv2 : RunsIn (.var 2) senv (unary b) (b + 1) := by
        simpa [senv, env2, unary_length] using RunsIn.var 2 senv
      have hc := RunsIn.binOp .concat hv0 hv2
      simp only [evalBinOp] at hc; rw [← unary_add, ← Nat.succ_mul] at hc
      refine hc.mono ?_
      have : idx * b ≤ a * b := Nat.mul_le_mul_right b (Nat.le_of_lt hidx)
      simp only [unary_length]; nlinarith)
  rw [unary_length] at hiter
  exact (RunsIn.letIn h₁ (RunsIn.letIn h₂' hiter)).mono (by nlinarith)

/-- Concrete `WordProg` computing `unary (|w| ^ d)` for static exponent `d : Nat`. -/
def unaryPowProg (e : WordProg) : Nat → WordProg
  | 0 => .const [true]
  | d + 1 => unaryMulProg e (unaryPowProg e d)

/-- `RunsIn` specification for `unaryPowProg`. -/
theorem RunsIn.unaryPow {e : WordProg} {env : List Word} {a : Nat} {ce : Nat}
    (he : RunsIn e env (unary a) ce) :
    ∀ d : Nat, ∃ C : Nat,
      RunsIn (unaryPowProg e d) env (unary (a ^ d)) (C * (ce + 1) * (a + 1) ^ (2 * d + 2)) := by
  intro d; induction d with
  | zero =>
    refine ⟨2, ?_⟩
    have hc : RunsIn (.const [true]) env (unary 1) 2 := by
      simpa [unary] using RunsIn.const [true] env
    have h1 : 1 ≤ (a + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    exact hc.mono (by simp only [Nat.mul_zero, Nat.zero_add]; nlinarith)
  | succ d ih =>
    obtain ⟨C, hC⟩ := ih; refine ⟨C + 18, ?_⟩
    have hm := RunsIn.unaryMul he hC; rw [← Nat.pow_succ'] at hm
    refine hm.mono ?_
    let P := (a + 1) ^ (2 * (d + 1) + 2)
    have hp1 : (a + 1) ^ (2 * d + 2) ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
    have hpa : a ^ d ≤ (a + 1) ^ (2 * d) := le_trans (Nat.pow_le_pow_left (by omega) d)
      (Nat.pow_le_pow_right (by omega) (by omega))
    have hpow2 : a * a * a ^ d ≤ P := by
      have h1 : a * a * a ^ d ≤ (a + 1) * (a + 1) * (a + 1) ^ (2 * d) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)) hpa
      have h2 : (a + 1) * (a + 1) * (a + 1) ^ (2 * d) = (a + 1) ^ (2 * d + 2) := by
        rw [Nat.pow_add, Nat.pow_two]; ring
      omega
    have hpow1 : a * a ^ d ≤ P := by
      have h1 : a * a ^ d ≤ (a + 1) * (a + 1) ^ (2 * d) := Nat.mul_le_mul (Nat.le_succ a) hpa
      have h2 : (a + 1) * (a + 1) ^ (2 * d) = (a + 1) ^ (2 * d + 1) := by rw [Nat.pow_succ']
      have h3 : (a + 1) ^ (2 * d + 1) ≤ P := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hlin : a ≤ P :=
      le_trans (Nat.le_succ a)
        (by simpa [P] using Nat.pow_le_pow_right (by omega : 1 ≤ a + 1) (by omega : 1 ≤ 2 * (d + 1) + 2))
    have hone : 1 ≤ P := Nat.one_le_pow _ _ (by omega)
    have hC1 : C * (ce + 1) * (a + 1) ^ (2 * d + 2) ≤ C * (ce + 1) * P :=
      Nat.mul_le_mul_left _ hp1
    have hmulP : 18 * P ≤ 18 * (ce + 1) * P := by
      have : 18 ≤ 18 * (ce + 1) := by omega
      exact Nat.mul_le_mul_right P this
    have hceP : ce ≤ (ce + 1) * P := by nlinarith
    have hsplit : (C + 18) * (ce + 1) * P = C * (ce + 1) * P + 18 * (ce + 1) * P := by ring
    have h2aa : 2 * a * a * a ^ d = 2 * (a * a * a ^ d) := by ring
    have h3a : 3 * a * a ^ d = 3 * (a * a ^ d) := by ring
    have h17 : ce + (2 * a * a * a ^ d + 3 * a * a ^ d + 5 * a + 6) ≤ (ce + 1) * P + 16 * P := by
      omega
    have h16 : (ce + 1) * P + 16 * P ≤ 18 * (ce + 1) * P := by
      have : 16 * P ≤ 16 * (ce + 1) * P := Nat.mul_le_mul_right P (by omega)
      have : 18 * (ce + 1) * P = (ce + 1) * P + 16 * (ce + 1) * P + (ce + 1) * P := by ring
      omega
    dsimp only [P] at hsplit hC1 h17 h16 ⊢
    omega

/-- Concrete `WordProg` computing `unary (B.eval |w|)` for static `B : PolyBound`. -/
def polyEvalProg (B : PolyBound) (e : WordProg) : WordProg :=
  unaryMulProg (.const (unary B.coeff)) (unaryPowProg (wpConcat e (.const [true])) B.deg)

/-- `RunsIn` specification for `polyEvalProg`: evaluates `B.eval a` in time polynomial in `a`. -/
theorem RunsIn.polyEval (B : PolyBound) {e : WordProg} {env : List Word} {a : Nat} {ce : Nat}
    (he : RunsIn e env (unary a) ce) :
    ∃ K : Nat,
      RunsIn (polyEvalProg B e) env (unary (B.eval a))
        (K * (ce + 1) * (a + 2) ^ (2 * B.deg + 3)) := by
  have hplus : RunsIn (wpConcat e (.const [true])) env (unary (a + 1)) (ce + a + 4) := by
    have hc := RunsIn.binOp .concat he (RunsIn.const [true] env)
    simp only [evalBinOp] at hc; rw [unary_append_true] at hc
    exact hc.mono (by simp [unary_length]; omega)
  obtain ⟨C, hpow⟩ := RunsIn.unaryPow hplus B.deg
  have hcoeff : RunsIn (.const (unary B.coeff)) env (unary B.coeff) (B.coeff + 1) := by
    simpa [unary_length] using RunsIn.const (unary B.coeff) env
  have hm := RunsIn.unaryMul hcoeff hpow
  let M := 2 * B.coeff * B.coeff + 9 * B.coeff + 15
  refine ⟨C * 6 + M, ?_⟩
  refine hm.mono ?_
  let Q := (a + 2) ^ (2 * B.deg + 3)
  have hle1 : ce + a + 4 + 1 ≤ 6 * (ce + 1) * (a + 2) := by nlinarith
  have hpow_step : (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2) ≤ 6 * (ce + 1) * Q := by
    calc (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2)
        ≤ (6 * (ce + 1) * (a + 2)) * (a + 2) ^ (2 * B.deg + 2) := Nat.mul_le_mul_right _ hle1
      _ = 6 * (ce + 1) * Q := by dsimp [Q]; rw [Nat.pow_succ']; ring
  have hbd : (a + 1) ^ B.deg ≤ Q :=
    le_trans (Nat.pow_le_pow_left (by omega) _) (Nat.pow_le_pow_right (by omega) (by omega))
  have hone : 1 ≤ Q := Nat.one_le_pow _ _ (by omega)
  have hCmul : C * (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2) ≤ C * 6 * (ce + 1) * Q := by
    have hpow_step' : (ce + a + 4 + 1) * (a + 1 + 1) ^ (2 * B.deg + 2) ≤ 6 * ((ce + 1) * Q) := by
      linarith
    rw [Nat.mul_assoc C, Nat.mul_assoc (C * 6), Nat.mul_assoc C 6]
    exact Nat.mul_le_mul_left C hpow_step'
  have hB2 : (2 * B.coeff * B.coeff + 3 * B.coeff) * (a + 1) ^ B.deg ≤
      (2 * B.coeff * B.coeff + 3 * B.coeff) * Q := Nat.mul_le_mul_left _ hbd
  have hrest : (B.coeff + 1) + 2 * B.coeff * B.coeff * (a + 1) ^ B.deg +
      3 * B.coeff * (a + 1) ^ B.deg + 5 * B.coeff + 6 ≤ M * Q := by
    have hassoc : 2 * B.coeff * B.coeff * (a + 1) ^ B.deg + 3 * B.coeff * (a + 1) ^ B.deg =
        (2 * B.coeff * B.coeff + 3 * B.coeff) * (a + 1) ^ B.deg := by ring
    have hlin : (6 * B.coeff + 7) ≤ (6 * B.coeff + 15) * Q := by nlinarith
    have hMsplit : M * Q = (2 * B.coeff * B.coeff + 3 * B.coeff) * Q + (6 * B.coeff + 15) * Q := by
      dsimp [M]; ring
    omega
  have hMQ : M * Q ≤ M * (ce + 1) * Q := Nat.mul_le_mul_right Q (Nat.le_mul_of_pos_right M (by omega))
  have hsplit : (C * 6 + M) * (ce + 1) * Q = C * 6 * (ce + 1) * Q + M * (ce + 1) * Q := by ring
  dsimp only [Q] at hsplit hCmul hrest hMQ ⊢
  omega

/-- Concrete `WordProg` computing unary remainder `unary (|a| % |m|)` for `|m| > 0`. -/
def unaryModProg (ea em : WordProg) : WordProg :=
  .letIn ea
    (.letIn (shiftProg 1 0 em)
      (.iter (.var 1) (.const [])
        (.letIn (wpConcat (.var 0) (.const [true]))
          (.ifBit (wpLe (.var 3) (.var 0))
            (wpSub (.var 0) (.var 3))
            (.var 0)))))

/-- `RunsIn` specification for `unaryModProg` whenever `m > 0`. -/
theorem RunsIn.unaryMod {ea em : WordProg} {env : List Word} {a m : Nat} {ca cm : Nat}
    (ha : RunsIn ea env (unary a) ca) (hm : RunsIn em env (unary m) cm) (hmpos : 0 < m) :
    RunsIn (unaryModProg ea em) env (unary (a % m))
      (ca + cm + a * (12 * m + 28) + a + 12) := by
  let env1 := unary a :: env
  have hm' : RunsIn (shiftProg 1 0 em) env1 (unary m) cm := by
    simpa [env1] using RunsIn.weaken (mid := [unary a]) hm
  let env2 := unary m :: env1
  have hcnt : RunsIn (.var 1) env2 (unary a) (a + 1) := by
    simpa [env2, env1, unary_length] using RunsIn.var 1 env2
  have hinit : RunsIn (.const []) env2 (unary (0 % m)) 1 := by
    simpa [unary] using RunsIn.const [] env2
  have hiter := RunsIn.iter
    (step := .letIn (wpConcat (.var 0) (.const [true]))
      (.ifBit (wpLe (.var 3) (.var 0)) (wpSub (.var 0) (.var 3)) (.var 0)))
    (inv := fun k => unary (k % m)) hcnt hinit (cs := 12 * m + 26) (fun idx _ => by
      let r := idx % m; have hr : r < m := Nat.mod_lt idx hmpos
      let senv := unary r :: unary idx :: env2
      have hv0 : RunsIn (.var 0) senv (unary r) (r + 1) := by
        simpa [senv, unary_length] using RunsIn.var 0 senv
      have hinc := RunsIn.binOp .concat hv0 (RunsIn.const [true] senv)
      simp only [evalBinOp] at hinc; rw [unary_append_true] at hinc
      let senv2 := unary (r + 1) :: senv
      have hv0' : RunsIn (.var 0) senv2 (unary (r + 1)) (r + 2) := by
        simpa [senv2, unary_length] using RunsIn.var 0 senv2
      have hv3' : RunsIn (.var 3) senv2 (unary m) (m + 1) := by
        simpa [senv2, senv, env2, unary_length] using RunsIn.var 3 senv2
      have hle := RunsIn.binOp .unaryLe hv3' hv0'
      simp only [evalBinOp] at hle
      have hstep : (idx + 1) % m = if m ≤ r + 1 then (r + 1) - m else r + 1 := by
        have hmod : (idx + 1) % m = (r + 1) % m := by simp [r, Nat.add_mod]
        rw [hmod]; split_ifs with hge
        · have heq : r + 1 = m := by omega
          rw [heq, Nat.mod_self, Nat.sub_self]
        · exact Nat.mod_eq_of_lt (by omega)
      have hbr :
          if ([decide ((unary m).length ≤ (unary (r + 1)).length)]).headD false then
            RunsIn (wpSub (.var 0) (.var 3)) senv2 (unary ((idx + 1) % m)) (4 * m + 8)
          else RunsIn (.var 0) senv2 (unary ((idx + 1) % m)) (4 * m + 8) := by
        simp only [List.headD_cons, unary_length, hstep]
        by_cases hge : m ≤ r + 1
        · simp only [hge, decide_true, ↓reduceIte]
          have hsub := RunsIn.binOp .unarySub hv0' hv3'
          simp only [evalBinOp, unary_length] at hsub; exact hsub.mono (by omega)
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hv0'.mono (by omega)
      refine (RunsIn.letIn hinc (RunsIn.ifBit hle hbr)).mono ?_
      simp only [unary_length, List.length_cons, List.length_nil]
      dsimp only [r] at hr ⊢; omega)
  rw [unary_length] at hiter
  exact (RunsIn.letIn ha (RunsIn.letIn hm' hiter)).mono (by nlinarith)

/-- Concrete `WordProg` computing `unary (wordToNat x % |m|)` via Horner's rule for `|m| > 0`. -/
def valModProg (ex em : WordProg) : WordProg :=
  .letIn ex
    (.letIn (shiftProg 1 0 em)
      (.iter (wpLen (.var 1)) (.const [])
        (.letIn
          (.ifBit (bitAtProg (.var 3) (.var 1))
            (wpConcat (wpConcat (.var 0) (.var 0)) (.const [true]))
            (wpConcat (.var 0) (.var 0)))
          (.ifBit (wpLe (.var 3) (.var 0))
            (wpSub (.var 0) (.var 3))
            (.var 0)))))

/-- `RunsIn` specification for `valModProg`: Horner's rule takes `O(|x| * (|x| + m))` steps. -/
theorem RunsIn.valMod {ex em : WordProg} {env : List Word} {x : Word} {m : Nat} {cx cm : Nat}
    (hx : RunsIn ex env x cx) (hm : RunsIn em env (unary m) cm) (hmpos : 0 < m) :
    RunsIn (valModProg ex em) env (unary (wordToNat x % m))
      (cx + cm + x.length * (24 * m + 6 * x.length + 55) + 2 * x.length + 14) := by
  let env1 := x :: env
  have hm' : RunsIn (shiftProg 1 0 em) env1 (unary m) cm := by
    simpa [env1] using RunsIn.weaken (mid := [x]) hm
  let env2 := unary m :: env1
  have hcnt := RunsIn.unOp .lenUnary (RunsIn.var 1 env2)
  simp only [evalUnOp, env2, env1, List.getD_cons_succ, List.getD_cons_zero] at hcnt
  have hinit : RunsIn (.const []) env2 (unary (wordToNat (x.take 0) % m)) 1 := by
    simpa [wordToNat, unary] using RunsIn.const [] env2
  have hiter := RunsIn.iter
    (step := .letIn
      (.ifBit (bitAtProg (.var 3) (.var 1))
        (wpConcat (wpConcat (.var 0) (.var 0)) (.const [true]))
        (wpConcat (.var 0) (.var 0)))
      (.ifBit (wpLe (.var 3) (.var 0)) (wpSub (.var 0) (.var 3)) (.var 0)))
    (inv := fun k => unary (wordToNat (x.take k) % m)) hcnt hinit
    (cs := 24 * m + 6 * x.length + 52) (fun idx hidx => by
      simp only [unary_length] at hidx
      let r := wordToNat (x.take idx) % m; have hr : r < m := Nat.mod_lt _ hmpos
      let b := x.getD idx false; let nxt := 2 * r + if b then 1 else 0
      have hb1 : (if b then 1 else 0) ≤ 1 := by cases b <;> decide
      have hnxt_lt : nxt < 2 * m := by dsimp [nxt]; omega
      let senv := unary r :: unary idx :: env2
      have hv0 : RunsIn (.var 0) senv (unary r) (r + 1) := by
        simpa [senv, unary_length] using RunsIn.var 0 senv
      have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
        simpa [senv, unary_length] using RunsIn.var 1 senv
      have hv3 : RunsIn (.var 3) senv x (x.length + 1) := by
        simpa [senv, env2, env1] using RunsIn.var 3 senv
      have hbit := RunsIn.bitAt hv3 hv1
      have hnxt_run : RunsIn
          (.ifBit (bitAtProg (.var 3) (.var 1))
            (wpConcat (wpConcat (.var 0) (.var 0)) (.const [true]))
            (wpConcat (.var 0) (.var 0)))
          senv (unary nxt) (4 * x.length + 8 * m + 25) := by
        have hb :
            if ([x.getD (unary idx).length false]).headD false then
              RunsIn (wpConcat (wpConcat (.var 0) (.var 0)) (.const [true])) senv (unary nxt)
                (8 * m + 12)
            else RunsIn (wpConcat (.var 0) (.var 0)) senv (unary nxt) (8 * m + 12) := by
          simp only [List.headD_cons, unary_length]
          change if b = true then _ else _
          cases hbv : b
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hd := RunsIn.binOp .concat hv0 hv0
            simp only [evalBinOp] at hd
            have hnxt_eq : r + r = nxt := by dsimp [nxt]; rw [hbv]; simp; omega
            rw [← unary_add, hnxt_eq] at hd
            exact hd.mono (by simp only [unary_length]; omega)
          · simp only [↓reduceIte]
            have hd := RunsIn.binOp .concat hv0 hv0
            have hd1 := RunsIn.binOp .concat hd (RunsIn.const [true] senv)
            simp only [evalBinOp] at hd1
            have hnxt_eq : r + r + 1 = nxt := by dsimp [nxt]; rw [hbv]; simp; omega
            rw [← unary_add, unary_append_true, hnxt_eq] at hd1
            exact hd1.mono (by simp only [unary_length, List.length_cons, List.length_nil]; omega)
        exact (RunsIn.ifBit hbit hb).mono (by simp only [unary_length]; omega)
      let senv2 := unary nxt :: senv
      have hv0' : RunsIn (.var 0) senv2 (unary nxt) (nxt + 1) := by
        simpa [senv2, unary_length] using RunsIn.var 0 senv2
      have hv3' : RunsIn (.var 3) senv2 (unary m) (m + 1) := by
        simpa [senv2, senv, env2, unary_length] using RunsIn.var 3 senv2
      have hle := RunsIn.binOp .unaryLe hv3' hv0'
      simp only [evalBinOp] at hle
      have htake : x.take (idx + 1) = x.take idx ++ [b] := by
        rw [List.take_succ_eq_append_getElem hidx]
        congr 1; congr 1; simp [b, List.getD_eq_getElem?_getD, hidx]
      have hmod_step :
          wordToNat (x.take (idx + 1)) % m = if m ≤ nxt then nxt - m else nxt := by
        rw [htake, wordToNat_append_singleton]
        have h1 : (2 * wordToNat (x.take idx) + if b then 1 else 0) % m = nxt % m := by
          simp only [nxt, r]
          rw [Nat.add_mod, Nat.mul_mod, Nat.add_mod (2 * (wordToNat (x.take idx) % m)),
            Nat.mul_mod 2, Nat.mod_mod]
        rw [h1]; split_ifs with hge
        · have hsub : nxt = (nxt - m) + m := by omega
          conv_lhs => rw [hsub]; rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        · exact Nat.mod_eq_of_lt (by omega)
      have hbr :
          if ([decide ((unary m).length ≤ (unary nxt).length)]).headD false then
            RunsIn (wpSub (.var 0) (.var 3)) senv2
              (unary (wordToNat (x.take (idx + 1)) % m)) (6 * m + 6)
          else RunsIn (.var 0) senv2
            (unary (wordToNat (x.take (idx + 1)) % m)) (6 * m + 6) := by
        simp only [List.headD_cons, unary_length, hmod_step]
        by_cases hge : m ≤ nxt
        · simp only [hge, decide_true, ↓reduceIte]
          have hsub := RunsIn.binOp .unarySub hv0' hv3'
          simp only [evalBinOp, unary_length] at hsub; exact hsub.mono (by omega)
        · simp only [hge, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact hv0'.mono (by omega)
      refine (RunsIn.letIn hnxt_run (RunsIn.ifBit hle hbr)).mono ?_
      simp only [unary_length]; omega)
  rw [unary_length, List.take_length] at hiter
  exact (RunsIn.letIn hx (RunsIn.letIn hm' hiter)).mono (by nlinarith)

/-- Concrete `WordProg` computing `unary (pairNat |a| |b|)`. -/
def pairNatProg (ea eb : WordProg) : WordProg :=
  .letIn ea
    (.letIn (shiftProg 1 0 eb)
      (.letIn (wpConcat (.var 1) (.var 0))
        (wpConcat
          (unaryMulProg (.var 0) (wpConcat (.var 0) (.const [true])))
          (wpConcat (.var 1) (.var 1)))))

/-- `RunsIn` specification for `pairNatProg`. -/
theorem RunsIn.pairNat {ea eb : WordProg} {env : List Word} {a b : Nat} {ca cb : Nat}
    (ha : RunsIn ea env (unary a) ca) (hb : RunsIn eb env (unary b) cb) :
    RunsIn (pairNatProg ea eb) env (unary (BHL95.pairNat a b))
      (ca + cb + 2 * (a + b) ^ 3 + 12 * (a + b) ^ 2 + 25 * (a + b) + 35) := by
  let env1 := unary a :: env
  have hb' : RunsIn (shiftProg 1 0 eb) env1 (unary b) cb := by
    simpa [env1] using RunsIn.weaken (mid := [unary a]) hb
  let env2 := unary b :: env1
  have hv1 : RunsIn (.var 1) env2 (unary a) (a + 1) := by
    simpa [env2, env1, unary_length] using RunsIn.var 1 env2
  have hv0 : RunsIn (.var 0) env2 (unary b) (b + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  have hsum := RunsIn.binOp .concat hv1 hv0
  simp only [evalBinOp] at hsum; rw [← unary_add] at hsum
  let s := a + b; let env3 := unary s :: env2
  have hvs : RunsIn (.var 0) env3 (unary s) (s + 1) := by
    simpa [env3, unary_length] using RunsIn.var 0 env3
  have hvb : RunsIn (.var 1) env3 (unary b) (b + 1) := by
    simpa [env3, env2, unary_length] using RunsIn.var 1 env3
  have hs1 := RunsIn.binOp .concat hvs (RunsIn.const [true] env3)
  simp only [evalBinOp] at hs1; rw [unary_append_true] at hs1
  have hmul := RunsIn.unaryMul hvs hs1
  have h2b := RunsIn.binOp .concat hvb hvb
  simp only [evalBinOp] at h2b; rw [← unary_add, show b + b = 2 * b by omega] at h2b
  have htot := RunsIn.binOp .concat hmul h2b
  simp only [evalBinOp] at htot; rw [← unary_add] at htot
  have hrun := RunsIn.letIn ha (RunsIn.letIn hb' (RunsIn.letIn hsum htot))
  refine hrun.mono ?_
  simp only [unary_length, List.length_cons, List.length_nil]
  have hs3 : (a + b) ^ 3 = s * s * s := by dsimp [s]; ring
  have hs2 : (a + b) ^ 2 = s * s := by dsimp [s]; ring
  have hsb : b ≤ s := Nat.le_add_left b a
  dsimp only [s] at hs3 hs2 hsb ⊢
  nlinarith

/-- Concrete `WordProg` computing `unary (pair3 |n| |i| |r|)`. -/
def pair3Prog (en ei er : WordProg) : WordProg :=
  pairNatProg en (pairNatProg ei er)

/-- `RunsIn` specification for `pair3Prog` in terms of `n + i + r + 1`. -/
theorem RunsIn.pair3 {en ei er : WordProg} {env : List Word} {n i r : Nat} {cn ci cr : Nat}
    (hn : RunsIn en env (unary n) cn) (hi : RunsIn ei env (unary i) ci)
    (hr : RunsIn er env (unary r) cr) :
    RunsIn (pair3Prog en ei er) env (unary (BHL95.pair3 n i r))
      (cn + ci + cr + 400 * (n + i + r + 1) ^ 6) := by
  have htot := RunsIn.pairNat hn (RunsIn.pairNat hi hr)
  refine htot.mono ?_
  let M := n + i + r + 1
  have hM_sq : M ^ 2 = M * M := Nat.pow_two M
  have h1 : BHL95.pairNat i r ≤ 2 * M ^ 2 := by
    unfold BHL95.pairNat; rw [hM_sq]; dsimp [M]; nlinarith
  have h2 : n + BHL95.pairNat i r ≤ 3 * M ^ 2 := by
    rw [hM_sq] at h1 ⊢; dsimp [M] at h1 ⊢; nlinarith
  have h3 : (n + BHL95.pairNat i r) ^ 3 ≤ 27 * M ^ 6 :=
    le_trans (Nat.pow_le_pow_left h2 3) (by ring_nf; exact le_refl _)
  have h4 : (n + BHL95.pairNat i r) ^ 2 ≤ 9 * M ^ 4 :=
    le_trans (Nat.pow_le_pow_left h2 2) (by ring_nf; exact le_refl _)
  have hM1 : 1 ≤ M := by omega
  have hM2 : M ^ 2 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
  have hM3 : M ^ 3 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
  have hM4 : M ^ 4 ≤ M ^ 6 := Nat.pow_le_pow_right hM1 (by omega)
  have h1M : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM1
  have hir3 : (i + r) ^ 3 ≤ M ^ 3 := Nat.pow_le_pow_left (by omega) 3
  have hir2 : (i + r) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
  have hir1 : i + r ≤ M ^ 6 := le_trans (by omega : i + r ≤ M) (le_trans (by
    simpa using Nat.pow_le_pow_right hM1 (by omega : 1 ≤ 2)) hM2)
  dsimp only [M] at h1 h2 h3 h4 hM2 hM3 hM4 h1M hir3 hir2 hir1 ⊢
  nlinarith

/-- Concrete `WordProg` computing `[decide (Nat.Prime |m|)]` by trial division. -/
def isPrimeProg (em : WordProg) : WordProg :=
  .letIn em
    (.ifBit (wpLe (.const (unary 2)) (.var 0))
      (.iter (.var 0) (.const [true])
        (.ifBit (wpLe (.const (unary 2)) (.var 1))
          (.ifBit (wpIsNil (unaryModProg (.var 2) (.var 1)))
            (.const [false])
            (.var 0))
          (.var 0)))
      (.const [false]))

/-- Helper: `Nat.Prime m` iff `2 ≤ m` and no `d` with `2 ≤ d < m` divides `m`. -/
private theorem nat_prime_iff_no_proper_divisor (m : Nat) :
    Nat.Prime m ↔ 2 ≤ m ∧ ∀ d : Nat, 2 ≤ d → d < m → m % d ≠ 0 := by
  constructor
  · intro hp; refine ⟨hp.two_le, fun d hd hlt hmod => ?_⟩
    rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega
  · rintro ⟨h2, hno⟩; rw [Nat.prime_def_lt']
    exact ⟨h2, fun d hd hlt hdvd => hno d hd hlt (Nat.mod_eq_zero_of_dvd hdvd)⟩

/-- `RunsIn` specification for `isPrimeProg`: trial division in `O(m^3)` steps. -/
theorem RunsIn.isPrime {em : WordProg} {env : List Word} {m : Nat} {cm : Nat}
    (hm : RunsIn em env (unary m) cm) :
    RunsIn (isPrimeProg em) env [decide (Nat.Prime m)]
      (cm + 22 * (m + 1) ^ 3 + 45) := by
  let env1 := unary m :: env
  have hv0 : RunsIn (.var 0) env1 (unary m) (m + 1) := by
    simpa [env1, unary_length] using RunsIn.var 0 env1
  have hge2 := RunsIn.binOp .unaryLe (RunsIn.const (unary 2) env1) hv0
  simp only [evalBinOp] at hge2
  have hbr :
      if ([decide ((unary 2).length ≤ (unary m).length)]).headD false then
        RunsIn
          (.iter (.var 0) (.const [true])
            (.ifBit (wpLe (.const (unary 2)) (.var 1))
              (.ifBit (wpIsNil (unaryModProg (.var 2) (.var 1))) (.const [false]) (.var 0))
              (.var 0)))
          env1 [decide (Nat.Prime m)] (19 * (m + 1) ^ 3 + 30)
      else RunsIn (.const [false]) env1 [decide (Nat.Prime m)] (19 * (m + 1) ^ 3 + 30) := by
    simp only [List.headD_cons, unary_length]
    by_cases h2 : 2 ≤ m
    · simp only [h2, decide_true, ↓reduceIte]
      let inv : Nat → Word := fun k => [decide (∀ d : Nat, 2 ≤ d → d < k → m % d ≠ 0)]
      have hinit : RunsIn (.const [true]) env1 (inv 0) 2 := by
        have h0 : inv 0 = [true] := by simp [inv]
        rw [h0]; exact RunsIn.const [true] env1
      have hiter := RunsIn.iter
        (step := .ifBit (wpLe (.const (unary 2)) (.var 1))
          (.ifBit (wpIsNil (unaryModProg (.var 2) (.var 1))) (.const [false]) (.var 0)) (.var 0))
        (inv := inv) hv0 hinit (cs := 17 * m * m + 42 * m + 45)
        (fun idx hidx => by
          simp only [unary_length] at hidx
          let senv := inv idx :: unary idx :: env1
          have hv0s : RunsIn (.var 0) senv (inv idx) 2 := by
            simpa [senv, inv] using RunsIn.var 0 senv
          have hv1s : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
            simpa [senv, unary_length] using RunsIn.var 1 senv
          have hv2s : RunsIn (.var 2) senv (unary m) (m + 1) := by
            simpa [senv, env1, unary_length] using RunsIn.var 2 senv
          have hidx2 := RunsIn.binOp .unaryLe (RunsIn.const (unary 2) senv) hv1s
          simp only [evalBinOp] at hidx2
          have hstep :
              if ([decide ((unary 2).length ≤ (unary idx).length)]).headD false then
                RunsIn (WordProg.ifBit (wpIsNil (unaryModProg (.var 2) (.var 1)))
                  (.const [false]) (.var 0))
                  senv (inv (idx + 1)) (15 * m * m + 36 * m + 32)
              else RunsIn (.var 0) senv (inv (idx + 1)) (15 * m * m + 36 * m + 32) := by
            simp only [List.headD_cons, unary_length]
            by_cases hi2 : 2 ≤ idx
            · simp only [hi2, decide_true, ↓reduceIte]
              have hmod := RunsIn.unaryMod hv2s hv1s (by omega)
              have hnil := RunsIn.unOp .isNil hmod
              simp only [evalUnOp] at hnil
              have hinner :
                  if ([(unary (m % idx)).isEmpty]).headD false then
                    RunsIn (.const [false]) senv (inv (idx + 1)) 2
                  else RunsIn (.var 0) senv (inv (idx + 1)) 2 := by
                simp only [List.headD_cons]
                by_cases hz : m % idx = 0
                · have hemp : (unary (m % idx)).isEmpty = true := by simp [hz, unary]
                  simp only [hemp, ↓reduceIte]
                  have hf : inv (idx + 1) = [false] := by
                    simp only [inv, List.cons.injEq, and_true, decide_eq_false_iff_not, not_forall]
                    exact ⟨idx, hi2, Nat.lt_succ_self idx, fun h => h hz⟩
                  rw [hf]; exact RunsIn.const [false] senv
                · have hemp : (unary (m % idx)).isEmpty = false := by
                    cases hm0 : m % idx with
                    | zero => exact absurd hm0 hz
                    | succ _ => simp [unary]
                  simp only [hemp, Bool.false_eq_true, ↓reduceIte]
                  have heq : inv (idx + 1) = inv idx := by
                    simp only [inv, List.cons.injEq, and_true, decide_eq_decide]
                    exact ⟨fun h d hd hlt => h d hd (by omega), fun h d hd hlt =>
                      if he : d = idx then by subst he; exact hz else h d hd (by omega)⟩
                  rw [heq]; exact hv0s
              refine (RunsIn.ifBit hnil hinner).mono ?_
              have hmi : m * idx ≤ m * m := Nat.mul_le_mul_left m (Nat.le_of_lt hidx)
              have hmod_le : m % idx ≤ m := Nat.mod_le m idx
              simp only [unary_length]; nlinarith [hmi, hmod_le]
            · simp only [hi2, decide_false, Bool.false_eq_true, ↓reduceIte]
              have heq : inv (idx + 1) = inv idx := by
                simp only [inv, List.cons.injEq, and_true, decide_eq_decide]
                exact ⟨fun h d hd hlt => h d hd (by omega), fun h d hd hlt => h d hd (by omega)⟩
              rw [heq]; exact hv0s.mono (by omega)
          exact (RunsIn.ifBit hidx2 hstep).mono (by simp [unary_length]; nlinarith))
      have hfin : inv (unary m).length = [decide (Nat.Prime m)] := by
        simp only [inv, unary_length, List.cons.injEq, and_true, decide_eq_decide]
        rw [nat_prime_iff_no_proper_divisor]
        exact ⟨fun h => ⟨h2, h⟩, fun h => h.2⟩
      rw [hfin] at hiter
      refine hiter.mono ?_
      have hm3 : (m + 1) ^ 3 = m * m * m + 3 * m * m + 3 * m + 1 := by ring
      simp only [unary_length]; nlinarith
    · simp only [h2, decide_false, Bool.false_eq_true, ↓reduceIte]
      have hnp : ¬ Nat.Prime m := fun hp => h2 hp.two_le
      simp only [hnp, decide_false]
      exact (RunsIn.const [false] env1).mono (by simp only [List.length_cons, List.length_nil]; omega)
  refine (RunsIn.letIn hm (RunsIn.ifBit hge2 hbr)).mono ?_
  have hm3 : m + 1 ≤ (m + 1) ^ 3 := by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) (by omega : 1 ≤ 3)
  simp only [unary_length]; nlinarith

/-- Concrete `WordProg` computing `unary ((Finset.range |m|).filter Nat.Prime).card`. -/
def primeCountProg (em : WordProg) : WordProg :=
  .iter em (.const [])
    (.ifBit (isPrimeProg (.var 1)) (wpConcat (.var 0) (.const [true])) (.var 0))

/-- `RunsIn` specification for `primeCountProg`: runs in `O(m^4)` steps. -/
theorem RunsIn.primeCount {em : WordProg} {env : List Word} {m : Nat} {cm : Nat}
    (hm : RunsIn em env (unary m) cm) :
    RunsIn (primeCountProg em) env (unary ((Finset.range m).filter Nat.Prime).card)
      (cm + 100 * (m + 1) ^ 4 + 60) := by
  let inv : Nat → Word := fun k => unary ((Finset.range k).filter Nat.Prime).card
  have hinit : RunsIn (.const []) env (inv 0) 1 := by
    simpa [inv, unary] using RunsIn.const [] env
  have hiter := RunsIn.iter
    (step := .ifBit (isPrimeProg (.var 1)) (wpConcat (.var 0) (.const [true])) (.var 0))
    (inv := inv) hm hinit (cs := 28 * (m + 1) ^ 3 + 60)
    (fun idx hidx => by
      simp only [unary_length] at hidx
      let c := ((Finset.range idx).filter Nat.Prime).card
      have hc_le : c ≤ idx := le_trans (Finset.card_filter_le _ _) (by simp)
      let senv := unary c :: unary idx :: env
      have hv0 : RunsIn (.var 0) senv (unary c) (c + 1) := by
        simpa [senv, unary_length] using RunsIn.var 0 senv
      have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
        simpa [senv, unary_length] using RunsIn.var 1 senv
      have hp := RunsIn.isPrime hv1
      have hbr :
          if ([decide (Nat.Prime idx)]).headD false then
            RunsIn (wpConcat (.var 0) (.const [true])) senv (inv (idx + 1)) (2 * m + 6)
          else RunsIn (.var 0) senv (inv (idx + 1)) (2 * m + 6) := by
        simp only [List.headD_cons]
        have hstep : ((Finset.range (idx + 1)).filter Nat.Prime).card =
            if Nat.Prime idx then c + 1 else c := by
          rw [Finset.range_add_one, Finset.filter_insert]
          split_ifs with hpr
          · rw [Finset.card_insert_of_notMem (by simp)]
          · rfl
        by_cases hpr : Nat.Prime idx
        · simp only [hpr, decide_true, ↓reduceIte]
          have hcat := RunsIn.binOp .concat hv0 (RunsIn.const [true] senv)
          simp only [evalBinOp] at hcat; rw [unary_append_true] at hcat
          have hinv : inv (idx + 1) = unary (c + 1) := by simp [inv, hstep, hpr]
          rw [hinv]; exact hcat.mono (by simp only [unary_length, List.length_cons, List.length_nil]; omega)
        · simp only [hpr, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hinv : inv (idx + 1) = unary c := by simp [inv, hstep, hpr]
          rw [hinv]; exact hv0.mono (by omega)
      refine (RunsIn.ifBit hp hbr).mono ?_
      have hcub : (idx + 1) ^ 3 ≤ (m + 1) ^ 3 := Nat.pow_le_pow_left (by omega) 3
      have hm3 : m + 1 ≤ (m + 1) ^ 3 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) (by omega : 1 ≤ 3)
      nlinarith)
  rw [unary_length] at hiter
  refine hiter.mono ?_
  have h1 : m * (m + 1) ^ 3 ≤ (m + 1) ^ 4 := by
    have h4 : (m + 1) ^ 4 = (m + 1) * (m + 1) ^ 3 := Nat.pow_succ'
    rw [h4]; exact Nat.mul_le_mul_right _ (Nat.le_succ m)
  have h2 : m ≤ (m + 1) ^ 4 :=
    le_trans (Nat.le_succ m) (by simpa using Nat.pow_le_pow_right (by omega : 1 ≤ m + 1) (by omega : 1 ≤ 4))
  have h3 : 1 ≤ (m + 1) ^ 4 := Nat.one_le_pow 4 (m + 1) (by omega)
  nlinarith

/-- Concrete `WordProg` computing `unary (Nat.nth Nat.Prime |i|)` by scanning `0 .. |bound|`. -/
def nthPrimeProg (ei ebound : WordProg) : WordProg :=
  .letIn ei
    (.letIn (shiftProg 1 0 ebound)
      (.iter (wpConcat (.var 0) (.const [true])) (.const [])
        (.ifBit
          (wpAnd (isPrimeProg (.var 1)) (wpEq (primeCountProg (.var 1)) (.var 3)))
          (.var 1)
          (.var 0))))

/-- `RunsIn` specification for `nthPrimeProg` whenever `Nat.nth Nat.Prime i ≤ bound`. -/
theorem RunsIn.nthPrime {ei ebound : WordProg} {env : List Word} {i bound : Nat} {ci cb : Nat}
    (hi : RunsIn ei env (unary i) ci) (hb : RunsIn ebound env (unary bound) cb)
    (hle : Nat.nth Nat.Prime i ≤ bound) :
    RunsIn (nthPrimeProg ei ebound) env (unary (Nat.nth Nat.Prime i))
      (ci + cb + 360 * (bound + 2) ^ 5 + 2 * i + 120) := by
  have hinf : Set.Infinite {p : Nat | Nat.Prime p} := Nat.infinite_setOfPred_prime
  have hp_i : Nat.Prime (Nat.nth Nat.Prime i) := Nat.nth_mem_of_infinite hinf i
  have hcnt_i : Nat.count Nat.Prime (Nat.nth Nat.Prime i) = i :=
    Nat.count_nth_of_infinite hinf i
  have hi_le : i ≤ bound := by
    have hcount_le : Nat.count Nat.Prime (Nat.nth Nat.Prime i) ≤ Nat.nth Nat.Prime i := by
      rw [Nat.count_eq_card_filter_range]
      exact le_trans (Finset.card_filter_le _ _) (by simp)
    omega
  let env1 := unary i :: env
  have hb' : RunsIn (shiftProg 1 0 ebound) env1 (unary bound) cb := by
    simpa [env1] using RunsIn.weaken (mid := [unary i]) hb
  let env2 := unary bound :: env1
  have hvb : RunsIn (.var 0) env2 (unary bound) (bound + 1) := by
    simpa [env2, unary_length] using RunsIn.var 0 env2
  have hcnt := RunsIn.binOp .concat hvb (RunsIn.const [true] env2)
  simp only [evalBinOp] at hcnt; rw [unary_append_true] at hcnt
  let p := Nat.nth Nat.Prime i
  have hp_p : Nat.Prime p := hp_i
  let inv : Nat → Word := fun k => if p < k then unary p else []
  have hinit : RunsIn (.const []) env2 (inv 0) 1 := by simpa [inv] using RunsIn.const [] env2
  have hiter := RunsIn.iter
    (step := .ifBit (wpAnd (isPrimeProg (.var 1)) (wpEq (primeCountProg (.var 1)) (.var 3)))
      (.var 1) (.var 0))
    (inv := inv) hcnt hinit
    (cs := 140 * (bound + 2) ^ 4 + 2 * i + 140) (fun idx hidx => by
      simp only [unary_length] at hidx
      let senv := inv idx :: unary idx :: env2
      have hinv_len : (inv idx).length ≤ bound := by
        dsimp only [inv]; split_ifs <;> simp [unary_length, p, hle]
      have hv0 : RunsIn (.var 0) senv (inv idx) ((inv idx).length + 1) := by
        simpa [senv] using RunsIn.var 0 senv
      have hv1 : RunsIn (.var 1) senv (unary idx) (idx + 1) := by
        simpa [senv, unary_length] using RunsIn.var 1 senv
      have hv3 : RunsIn (.var 3) senv (unary i) (i + 1) := by
        simpa [senv, env2, env1, unary_length] using RunsIn.var 3 senv
      have hcond := RunsIn.binOp .andBit (RunsIn.isPrime hv1)
        (RunsIn.binOp .eqWord (RunsIn.primeCount hv1) hv3)
      simp only [evalBinOp, List.headD_cons] at hcond
      have hmatch :
          (decide (Nat.Prime idx) &&
            decide (unary ((Finset.range idx).filter Nat.Prime).card = unary i)) =
          decide (idx = p) := by
        by_cases he : idx = p
        · subst he
          have hc1 : ((Finset.range p).filter Nat.Prime).card = i := by
            rw [← Nat.count_eq_card_filter_range]; exact hcnt_i
          simp [hp_p, hc1]
        · simp only [he, decide_false]
          by_cases hpi : Nat.Prime idx
          · simp only [hpi, decide_true, Bool.true_and, decide_eq_false_iff_not]
            intro hu
            have hci : Nat.count Nat.Prime idx = i := by
              rw [Nat.count_eq_card_filter_range]; exact unary_injective hu
            have := Nat.nth_count hpi; rw [hci] at this; exact he this.symm
          · simp [hpi]
      rw [hmatch] at hcond
      have hbr :
          if ([decide (idx = p)]).headD false then RunsIn (.var 1) senv (inv (idx + 1)) (bound + 3)
          else RunsIn (.var 0) senv (inv (idx + 1)) (bound + 3) := by
        simp only [List.headD_cons]
        by_cases he : idx = p
        · simp only [he, decide_true, ↓reduceIte]
          subst he; have hinv' : inv (p + 1) = unary p := by simp [inv]
          rw [hinv']; exact hv1.mono (by omega)
        · simp only [he, decide_false, Bool.false_eq_true, ↓reduceIte]
          have hinv' : inv (idx + 1) = inv idx := by
            dsimp only [inv]
            by_cases hp : p < idx
            · have hp1 : p < idx + 1 := by omega
              simp [hp, hp1]
            · have hp1 : ¬ p < idx + 1 := by omega
              simp [hp, hp1]
          rw [hinv']; exact hv0.mono (by omega)
      refine (RunsIn.ifBit hcond hbr).mono ?_
      have hpc_le : ((Finset.range idx).filter Nat.Prime).card ≤ idx :=
        le_trans (Finset.card_filter_le _ _) (by simp)
      have h3 : (idx + 1) ^ 3 ≤ (bound + 2) ^ 4 :=
        le_trans (Nat.pow_le_pow_left (by omega) 3) (Nat.pow_le_pow_right (by omega) (by omega))
      have h4 : (idx + 1) ^ 4 ≤ (bound + 2) ^ 4 := Nat.pow_le_pow_left (by omega) 4
      have hb4 : bound + 2 ≤ (bound + 2) ^ 4 := by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ bound + 2) (by omega : 1 ≤ 4)
      simp only [unary_length, List.length_cons, List.length_nil]; nlinarith)
  have hfin : inv (unary (bound + 1)).length = unary p := by
    have hlt : p < bound + 1 := by omega
    simp [inv, unary_length, hlt]
  rw [hfin] at hiter
  refine (RunsIn.letIn hi (RunsIn.letIn hb' hiter)).mono ?_
  simp only [unary_length, List.length_cons, List.length_nil]
  have hp5 : (bound + 2) ^ 5 = (bound + 2) * (bound + 2) ^ 4 := Nat.pow_succ'
  have h14 : 1 ≤ (bound + 2) ^ 4 := Nat.one_le_pow 4 (bound + 2) (by omega)
  have h25 : (bound + 2) ^ 2 ≤ (bound + 2) ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
  have hbi : (bound + 1) * (2 * i + 141) ≤ 150 * (bound + 2) ^ 2 := by
    have h3 : 2 * i + 141 ≤ 150 * (bound + 2) := by omega
    have h4 : (bound + 1) * (2 * i + 141) ≤ (bound + 2) * (150 * (bound + 2)) :=
      Nat.mul_le_mul (by omega) h3
    nlinarith
  nlinarith

/-- Concrete `WordProg` computing `encodeWordList (ws.flatMap Q₂)` from `encodeWordList ws`
given a 1-input `WordProg` `fProg` computing `encodeWordList (Q₂ w)`. -/
def flatMapWordListProg (fProg : WordProg) : WordProg :=
  decodePairSndProg
    (.iter (wpLen (.var 0)) (encodePairProg (.var 0) (.const []))
      (.letIn (decodePairFstProg (.var 0))
        (.letIn (decodePairSndProg (.var 1))
          (.ifBit (wpIsNil (.var 1))
            (.var 2)
            (encodePairProg
              (decodePairSndProg (.var 1))
              (wpConcat (.var 0) (.call fProg (decodePairFstProg (.var 1)))))))))

/-- `flatMap` over a `PolyWordFn` list generator preserves `PolyWordFn`. -/
theorem polyWordFn_flatMapWordList {Q₁ Q₂ : Word → List Word}
    (hQ₁ : PolyWordFn (fun x => encodeWordList (Q₁ x)))
    (hQ₂ : PolyWordFn (fun y => encodeWordList (Q₂ y))) :
    PolyWordFn (fun x => encodeWordList ((Q₁ x).flatMap Q₂)) := by
  rcases hQ₁ with ⟨p₁, B₁, hB₁⟩
  rcases hQ₂ with ⟨fProg, Bf, hBf⟩
  let stepB : PolyBound :=
    (PolyBound.const 2000).mul
      ((PolyBound.linear.mul (Bf.add PolyBound.linear)).mul
        (PolyBound.linear.mul (Bf.add PolyBound.linear)))
  let fmB : PolyBound := PolyBound.linear.mul stepB
  have hFM : ∀ ws : List Word,
      RunsIn (flatMapWordListProg fProg) [encodeWordList ws]
        (encodeWordList (ws.flatMap Q₂)) (fmB.eval (encodeWordList ws).length) := by
    intro ws
    let z := encodeWordList ws
    let m := z.length
    let M := Bf.eval m
    have hws_len : ws.length ≤ m := length_le_encodeWordList_length ws
    have hmem_len : ∀ w ∈ ws, w.length ≤ m := fun w hw => mem_length_le_encodeWordList_length hw
    have hdrop_len : ∀ k : Nat, (encodeWordList (ws.drop k)).length ≤ m := by
      intro k
      have hsp := encodeWordList_append (ws.take k) (ws.drop k)
      rw [List.take_append_drop] at hsp
      have hlen := congrArg List.length hsp
      simp only [List.length_append] at hlen
      dsimp only [m, z]
      omega
    have hout_len : ∀ k : Nat, (encodeWordList ((ws.take k).flatMap Q₂)).length ≤ m * M := by
      intro k
      have hsub : ∀ u ∈ ws.take k, (encodeWordList (Q₂ u)).length ≤ M := by
        intro u hu
        have hmem : u ∈ ws := List.mem_of_mem_take hu
        rcases hBf u with ⟨r, hr⟩
        have h1 := evalFuel_len_le fProg hr
        dsimp only at h1
        have h2 := Bf.eval_mono (hmem_len u hmem)
        omega
      have haux : ∀ l : List Word, (∀ u ∈ l, (encodeWordList (Q₂ u)).length ≤ M) →
          (encodeWordList (l.flatMap Q₂)).length ≤ l.length * M := by
        intro l; induction l with
        | nil => intro _; simp [encodeWordList]
        | cons u us ih =>
          intro h; rw [List.flatMap_cons, encodeWordList_append, List.length_append, List.length_cons]
          have h1 := h u (List.mem_cons_self ..)
          have h2 := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
          nlinarith
      have hk := haux (ws.take k) hsub
      have htl : (ws.take k).length ≤ m := by simp; omega
      exact le_trans hk (Nat.mul_le_mul_right M htl)
    let inv : Nat → Word := fun k =>
      encodePair (encodeWordList (ws.drop k)) (encodeWordList ((ws.take k).flatMap Q₂))
    have hinv_len : ∀ k : Nat, (inv k).length ≤ 2 * m + 1 + m * M := by
      intro k; simp only [inv, encodePair_length]
      have := hdrop_len k; have := hout_len k; omega
    let E := m * M + m + 1
    have hcnt := RunsIn.unOp .lenUnary (RunsIn.var 0 [z])
    simp only [evalUnOp, List.getD_cons_zero] at hcnt
    have hinit : RunsIn (encodePairProg (.var 0) (.const [])) [z] (inv 0) (9 * m + 20) := by
      have h := RunsIn.encodePair (RunsIn.var 0 [z]) (RunsIn.const [] [z])
      simp only [List.getD_cons_zero, List.length_nil] at h
      exact h.mono (by omega)
    have hiter := RunsIn.iter
      (step := .letIn (decodePairFstProg (.var 0))
        (.letIn (decodePairSndProg (.var 1))
          (.ifBit (wpIsNil (.var 1))
            (.var 2)
            (encodePairProg
              (decodePairSndProg (.var 1))
              (wpConcat (.var 0) (.call fProg (decodePairFstProg (.var 1))))))))
      (inv := inv) hcnt hinit (cs := 500 * E * E + 600) (fun idx hidx => by
      simp only [unary_length] at hidx
      let senv := inv idx :: unary idx :: [z]
      let remW := encodeWordList (ws.drop idx)
      let outW := encodeWordList ((ws.take idx).flatMap Q₂)
      have hv0 : RunsIn (.var 0) senv (inv idx) ((inv idx).length + 1) := by
        simpa [senv] using RunsIn.var 0 senv
      have hfst := RunsIn.decodePairFst hv0
      simp only [inv, decodePairFst_encodePair] at hfst
      let senv1 := remW :: senv
      have hv1 : RunsIn (.var 1) senv1 (inv idx) ((inv idx).length + 1) := by
        simpa [senv1, senv] using RunsIn.var 1 senv1
      have hsnd := RunsIn.decodePairSnd hv1
      simp only [inv, decodePairSnd_encodePair] at hsnd
      let senv2 := outW :: senv1
      have hv0_2 : RunsIn (.var 0) senv2 outW (outW.length + 1) := by
        simpa [senv2] using RunsIn.var 0 senv2
      have hv1_2 : RunsIn (.var 1) senv2 remW (remW.length + 1) := by
        simpa [senv2, senv1] using RunsIn.var 1 senv2
      have hv2_2 : RunsIn (.var 2) senv2 (inv idx) ((inv idx).length + 1) := by
        simpa [senv2, senv1, senv] using RunsIn.var 2 senv2
      have hnil := RunsIn.unOp .isNil hv1_2; simp only [evalUnOp] at hnil
      have hbr :
          if ([remW.isEmpty]).headD false then
            RunsIn (.var 2) senv2 (inv (idx + 1)) (180 * E * E + 250)
          else
            RunsIn
              (encodePairProg (decodePairSndProg (.var 1))
                (wpConcat (.var 0) (.call fProg (decodePairFstProg (.var 1)))))
              senv2 (inv (idx + 1)) (180 * E * E + 250) := by
        simp only [List.headD_cons]
        cases hdrop : ws.drop idx with
        | nil =>
          have hemp : remW.isEmpty = true := by simp [remW, hdrop, encodeWordList]
          simp only [hemp, ↓reduceIte]
          have hge : ws.length ≤ idx := by
            have := congrArg List.length hdrop; simp at this; omega
          have hinv_eq : inv (idx + 1) = inv idx := by
            simp [inv, List.drop_eq_nil_of_le hge,
              List.drop_eq_nil_of_le (by omega : ws.length ≤ idx + 1),
              List.take_of_length_le hge, List.take_of_length_le (by omega : ws.length ≤ idx + 1)]
          rw [hinv_eq]
          have h1 := hinv_len idx
          have h1E : 1 ≤ E := by dsimp [E]; omega
          exact hv2_2.mono (by dsimp [E] at h1E ⊢; nlinarith)
        | cons w rest =>
          have hlt : idx < ws.length := by
            by_contra hge
            have := List.drop_eq_nil_of_le (by omega : ws.length ≤ idx)
            rw [this] at hdrop; cases hdrop
          have hne : remW ≠ [] := by
            simp only [remW, hdrop]; cases hw : w.length <;> simp [encodeWordList, unary, hw]
          have hemp : remW.isEmpty = false := List.isEmpty_eq_false_iff.mpr hne
          simp only [hemp, Bool.false_eq_true, ↓reduceIte]
          have htail_eq : decodePairSnd remW = encodeWordList (ws.drop (idx + 1)) := by
            have hds : ws.drop (idx + 1) = rest := by
              have := List.drop_eq_getElem_cons hlt
              rw [hdrop] at this; exact (List.cons.inj this).2.symm
            simp only [remW, hdrop, hds, decodePairSnd_encodeWordList_cons]
          have hhead_eq : decodePairFst remW = w := by
            simp only [remW, hdrop, decodePairFst_encodeWordList_cons]
          have hw_eq : w = ws[idx]'hlt := by
            have := List.drop_eq_getElem_cons hlt
            rw [hdrop] at this; exact (List.cons.inj this).1
          have htk_eq : (ws.take (idx + 1)).flatMap Q₂ = (ws.take idx).flatMap Q₂ ++ Q₂ w := by
            rw [List.take_succ_eq_append_getElem hlt, List.flatMap_append, List.flatMap_singleton,
              hw_eq]
          have ht_run := RunsIn.decodePairSnd hv1_2
          rw [htail_eq] at ht_run
          have hh_run := RunsIn.decodePairFst hv1_2
          rw [hhead_eq] at hh_run
          have hw_mem : w ∈ ws := by rw [hw_eq]; exact List.getElem_mem hlt
          have hf_run : RunsIn fProg [w] (encodeWordList (Q₂ w)) M :=
            (hBf w).mono (Bf.eval_mono (hmem_len w hw_mem))
          have hcall := RunsIn.call hh_run hf_run
          have hcat := RunsIn.binOp .concat hv0_2 hcall
          simp only [evalBinOp] at hcat
          rw [← encodeWordList_append, ← htk_eq] at hcat
          have hpair := RunsIn.encodePair ht_run hcat
          refine hpair.mono ?_
          have h1 := hdrop_len idx; have h2 := hdrop_len (idx + 1)
          have h3 := hout_len idx; have h4 := hout_len (idx + 1)
          have h5 : (encodeWordList (Q₂ w)).length ≤ M := by
            rcases hf_run with ⟨r, hr⟩; have h5' := evalFuel_len_le fProg hr; omega
          have h6 : remW.length ≤ m := h1
          have h1E : 1 ≤ E := by dsimp [E]; omega
          have hM_le : M ≤ E := by
            by_cases hm0 : m = 0
            · have : ws.length = 0 := by omega
              omega
            · dsimp [E]; nlinarith
          dsimp [E] at h1E ⊢; nlinarith
      have hstep := RunsIn.letIn hfst (RunsIn.letIn hsnd (RunsIn.ifBit hnil hbr))
      refine hstep.mono ?_
      have h1 := hinv_len idx; have h2 := hdrop_len idx; have h3 := hout_len idx
      have h1E : 1 ≤ E := by dsimp [E]; omega
      dsimp [E] at h1E ⊢; nlinarith)
    have hfin := RunsIn.decodePairSnd hiter
    have hinv_end : decodePairSnd (inv (unary m).length) = encodeWordList (ws.flatMap Q₂) := by
      simp only [inv, unary_length, decodePairSnd_encodePair, List.take_of_length_le hws_len]
    rw [hinv_end] at hfin
    refine hfin.mono ?_
    have h1 := hinv_len m
    have hE_le : E ≤ (m + 1) * (M + m + 1) := by dsimp [E]; nlinarith
    simp only [unary_length]
    have hinv_e : (inv m).length ≤ 2 * E := by dsimp [E]; omega
    have hsq_e : ((inv m).length + 1) * (12 * (inv m).length + 70) + 50 ≤ 220 * E * E + 150 := by
      have h1E : 1 ≤ E := by dsimp [E]; omega
      nlinarith
    have hm_le : m + 1 + m + 1 + (9 * m + 20) + m * (500 * E * E + 600 + 1) + 1 +
        (((inv m).length + 1) * (12 * (inv m).length + 70) + 50) ≤
        (m + 1) * (800 * E * E + 850) := by
      have h1E : 1 ≤ E := by dsimp [E]; omega
      have hmE : m ≤ E := by dsimp [E]; omega
      have hEsq : E ≤ E * E := Nat.le_mul_self E
      nlinarith [hsq_e, h1E, hmE, hEsq]
    have hstep_ge2 : 800 * E * E + 850 ≤ stepB.eval m := by
      have hadd := Bf.eval_add_ge PolyBound.linear m
      simp only [PolyBound.eval_linear] at hadd
      simp only [stepB, PolyBound.eval_mul, PolyBound.eval_const, PolyBound.eval_linear]
      have hprod : E ≤ (m + 1) * (Bf.add PolyBound.linear).eval m :=
        le_trans hE_le (Nat.mul_le_mul_left _ hadd)
      have hsq : E * E ≤ ((m + 1) * (Bf.add PolyBound.linear).eval m) *
          ((m + 1) * (Bf.add PolyBound.linear).eval m) := Nat.mul_le_mul hprod hprod
      have hpos : 1 ≤ ((m + 1) * (Bf.add PolyBound.linear).eval m) *
          ((m + 1) * (Bf.add PolyBound.linear).eval m) :=
        Nat.mul_pos (Nat.mul_pos (Nat.succ_pos m) (by omega))
          (Nat.mul_pos (Nat.succ_pos m) (by omega))
      nlinarith
    have hfm_ge2 : (m + 1) * (800 * E * E + 850) ≤ fmB.eval m := by
      simp only [fmB, PolyBound.eval_mul, PolyBound.eval_linear]
      exact Nat.mul_le_mul_left (m + 1) hstep_ge2
    dsimp only [m, z] at hm_le hfm_ge2 ⊢
    exact le_trans hm_le hfm_ge2
  refine ⟨.call (flatMapWordListProg fProg) p₁,
    (B₁.add (fmB.comp B₁)).add (PolyBound.const 1), fun x => ?_⟩
  have h1 := hB₁ x
  have hlen : (encodeWordList (Q₁ x)).length ≤ B₁.eval x.length := by
    rcases h1 with ⟨r, hr⟩; have hlen' := evalFuel_len_le p₁ hr; dsimp only at hlen'; omega
  have h2 := (hFM (Q₁ x)).mono (le_trans (fmB.eval_mono hlen) (fmB.eval_comp_ge B₁ x.length))
  refine (RunsIn.call h1 h2).mono ?_
  have ha := B₁.eval_add_ge (fmB.comp B₁) x.length
  have hb := (B₁.add (fmB.comp B₁)).eval_add_ge (PolyBound.const 1) x.length
  simp only [PolyBound.eval_const] at hb; omega

/-! ## Section 3: All Six Concrete Polynomial-Time Reducibilities -/

/-- Polynomial-time many-one reducibility `A ≤_m^p B` via a concrete `PolyWordFn`. -/
def PolyManyOneRed (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyWordFn f ∧ ∀ x : Word, A x = B (f x)

/-- Polynomial-time conjunctive truth-table reducibility `A ≤_c^p B`: `A x = true` iff every
query emitted by the polynomial-time query generator `Q x` belongs to `B`. -/
def PolyConjRed (A B : Lang) : Prop :=
  ∃ Q : Word → List Word, PolyWordFn (fun x => encodeWordList (Q x)) ∧
    ∀ x : Word, A x = true ↔ ∀ q ∈ Q x, B q = true

/-- Polynomial-time disjunctive truth-table reducibility `A ≤_d^p B`: `A x = true` iff some
query emitted by the polynomial-time query generator `Q x` belongs to `B`. -/
def PolyDisjRed (A B : Lang) : Prop :=
  ∃ Q : Word → List Word, PolyWordFn (fun x => encodeWordList (Q x)) ∧
    ∀ x : Word, A x = true ↔ ∃ q ∈ Q x, B q = true

/-- Polynomial-time `k`-bounded truth-table reducibility `A ≤_{k-tt}^p B`. -/
def PolyBoundedTTRed (k : Nat) (A B : Lang) : Prop :=
  ∃ (Q : Word → List Word) (eval : Word → Word → Bool),
    PolyWordFn (fun x => encodeWordList (Q x)) ∧
    PolyWordFn (fun z => [eval (decodePairFst z) (decodePairSnd z)]) ∧
    (∀ x : Word, (Q x).length ≤ k) ∧
    (∀ x : Word, A x = eval x ((Q x).map B))

/-- Polynomial-time (unbounded) truth-table reducibility `A ≤_{tt}^p B`. -/
def PolyTTRed (A B : Lang) : Prop :=
  ∃ (Q : Word → List Word) (eval : Word → Word → Bool),
    PolyWordFn (fun x => encodeWordList (Q x)) ∧
    PolyWordFn (fun z => [eval (decodePairFst z) (decodePairSnd z)]) ∧
    (∀ x : Word, A x = eval x ((Q x).map B))

/-- Concrete adaptive polynomial-time oracle machine running over `WordProg` with explicit
polynomial query count, query length, and state-length invariants. -/
structure OracleWordProg where
  -- Polynomial bound on the number of adaptive oracle queries on input length `n`.
  queryCount : PolyBound
  -- Polynomial bound on the intermediate machine-state length on input length `n`.
  stateBound : PolyBound
  -- Polynomial bound on each oracle query's length on input length `n`.
  queryLenBound : PolyBound
  -- Clocked initial state function `x ↦ st₀`.
  initFn : Word → Word
  -- Polynomial-time computability of `initFn`.
  initPoly : PolyWordFn initFn
  -- State-length invariant for `initFn`.
  initLen : ∀ x : Word, (initFn x).length ≤ stateBound.eval x.length
  -- Clocked query function `encodePair x st ↦ q`.
  queryFn : Word → Word → Word
  -- Polynomial-time computability of `queryFn`.
  queryPoly : PolyWordFn (fun z => queryFn (decodePairFst z) (decodePairSnd z))
  -- Query-length invariant whenever `|st| ≤ stateBound.eval |x|`.
  queryLen : ∀ x st : Word, st.length ≤ stateBound.eval x.length →
    (queryFn x st).length ≤ queryLenBound.eval x.length
  -- Clocked state-transition function `(x, st, ansBit) ↦ st'`.
  stepFn : Word → Word → Bool → Word
  -- Polynomial-time computability of `stepFn`.
  stepPoly : PolyWordFn (fun z =>
    stepFn (decodePairFst z) (decodePairFst (decodePairSnd z))
      ((decodePairSnd (decodePairSnd z)).headD false))
  -- State-length preservation invariant.
  stepLen : ∀ (x st : Word) (b : Bool), st.length ≤ stateBound.eval x.length →
    (stepFn x st b).length ≤ stateBound.eval x.length
  -- Clocked final decision function `(x, st) ↦ Bool`.
  finishFn : Word → Word → Bool
  -- Polynomial-time computability of `finishFn`.
  finishPoly : PolyWordFn (fun z => [finishFn (decodePairFst z) (decodePairSnd z)])

/-- Executes `steps` adaptive oracle rounds of an `OracleWordProg` against oracle `B`. -/
def OracleWordProg.runRounds (M : OracleWordProg) (B : Lang) (x : Word) : Nat → Word → Word
  | 0, st => st
  | k + 1, st =>
    let q := M.queryFn x st
    let st' := M.stepFn x st (B q)
    M.runRounds B x k st'

/-- State-length invariant preserved across any number of adaptive oracle rounds. -/
theorem OracleWordProg.runRounds_len_le (M : OracleWordProg) (B : Lang) (x : Word) :
    ∀ (k : Nat) (st : Word), st.length ≤ M.stateBound.eval x.length →
      (M.runRounds B x k st).length ≤ M.stateBound.eval x.length
  | 0, _, hst => hst
  | k + 1, st, hst => M.runRounds_len_le B x k _ (M.stepLen x st (B (M.queryFn x st)) hst)

/-- Final Boolean output of `M` with oracle `B` on input `x`. -/
def OracleWordProg.eval (M : OracleWordProg) (B : Lang) (x : Word) : Bool :=
  M.finishFn x (M.runRounds B x (M.queryCount.eval x.length) (M.initFn x))

/-- Polynomial-time adaptive Turing reducibility `A ≤_T^p B`. -/
def PolyTuringRed (A B : Lang) : Prop :=
  ∃ M : OracleWordProg, ∀ x : Word, A x = M.eval B x

/-- Helper: singleton word list encoding `x ↦ encodeWordList [x]` is a `PolyWordFn`. -/
theorem polyWordFn_encodeSingleton : PolyWordFn (fun x => encodeWordList [x]) := by
  refine ⟨encodePairProg (.var 0) (.const []), ⟨20, 1⟩, fun x => ?_⟩
  have h := RunsIn.encodePair (RunsIn.var 0 [x]) (RunsIn.const [] [x])
  have heq : BHL95.encodePair x [] = encodeWordList [x] := by simp [BHL95.encodePair, encodeWordList]
  simp only [List.getD_cons_zero, List.length_nil] at h
  rw [heq] at h
  exact h.mono (by simp [PolyBound.eval]; omega)

/-- Reflexivity of `≤_c^p`. -/
theorem PolyConjRed.refl (A : Lang) : PolyConjRed A A :=
  ⟨fun x => [x], polyWordFn_encodeSingleton, fun x => by simp⟩

/-- Transitivity of `≤_c^p` (`A ≤_c^p B → B ≤_c^p C → A ≤_c^p C`). -/
theorem PolyConjRed.trans {A B C : Lang} (h₁ : PolyConjRed A B) (h₂ : PolyConjRed B C) :
    PolyConjRed A C := by
  rcases h₁ with ⟨Q₁, hQ₁, hspec₁⟩
  rcases h₂ with ⟨Q₂, hQ₂, hspec₂⟩
  refine ⟨fun x => (Q₁ x).flatMap Q₂, polyWordFn_flatMapWordList hQ₁ hQ₂, fun x => ?_⟩
  rw [hspec₁ x]
  constructor
  · intro h q hq
    rcases List.mem_flatMap.mp hq with ⟨y, hy, hqy⟩
    exact (hspec₂ y).mp (h y hy) q hqy
  · intro h y hy
    exact (hspec₂ y).mpr fun q hqy => h q (List.mem_flatMap.mpr ⟨y, hy, hqy⟩)

/-- Reflexivity of `≤_d^p`. -/
theorem PolyDisjRed.refl (A : Lang) : PolyDisjRed A A :=
  ⟨fun x => [x], polyWordFn_encodeSingleton, fun x => by simp⟩

/-- Transitivity of `≤_d^p` (`A ≤_d^p B → B ≤_d^p C → A ≤_d^p C`). -/
theorem PolyDisjRed.trans {A B C : Lang} (h₁ : PolyDisjRed A B) (h₂ : PolyDisjRed B C) :
    PolyDisjRed A C := by
  rcases h₁ with ⟨Q₁, hQ₁, hspec₁⟩
  rcases h₂ with ⟨Q₂, hQ₂, hspec₂⟩
  refine ⟨fun x => (Q₁ x).flatMap Q₂, polyWordFn_flatMapWordList hQ₁ hQ₂, fun x => ?_⟩
  rw [hspec₁ x]
  constructor
  · rintro ⟨y, hy, hBy⟩
    rcases (hspec₂ y).mp hBy with ⟨q, hqy, hCq⟩
    exact ⟨q, List.mem_flatMap.mpr ⟨y, hy, hqy⟩, hCq⟩
  · rintro ⟨q, hq, hCq⟩
    rcases List.mem_flatMap.mp hq with ⟨y, hy, hqy⟩
    exact ⟨y, hy, (hspec₂ y).mpr ⟨q, hqy, hCq⟩⟩

/-- Exact De Morgan duality between `≤_c^p` and `≤_d^p`: `A ≤_c^p B ↔ Aᶜ ≤_d^p Bᶜ`. -/
theorem polyConjRed_iff_polyDisjRed_compl (A B : Lang) :
    PolyConjRed A B ↔ PolyDisjRed (complLang A) (complLang B) := by
  constructor
  · rintro ⟨Q, hQ, hspec⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    simp only [complLang, Bool.not_eq_true']
    constructor
    · intro hAf
      by_contra hno; push Not at hno
      have hAt : A x = true := (hspec x).mpr fun q hq => by
        cases hBq : B q
        · exact absurd hBq (hno q hq)
        · rfl
      rw [hAf] at hAt; cases hAt
    · rintro ⟨q, hq, hBq⟩
      cases hAx : A x
      · rfl
      · have := (hspec x).mp hAx q hq; rw [hBq] at this; cases this
  · rintro ⟨Q, hQ, hspec⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    constructor
    · intro hAx q hq
      by_contra hBf
      have hBq : B q = false := by cases hB : B q <;> simp_all
      have hnot : complLang A x = true := (hspec x).mpr ⟨q, hq, by simp [complLang, hBq]⟩
      simp [complLang, hAx] at hnot
    · intro hall
      cases hAx : A x
      · have hnot : complLang A x = true := by simp [complLang, hAx]
        rcases (hspec x).mp hnot with ⟨q, hq, hBq⟩
        have := hall q hq; simp [complLang, this] at hBq
      · rfl

/-- Every `≤_m^p` reduction is a `≤_c^p` reduction (singleton query). -/
theorem PolyManyOneRed.toConj {A B : Lang} (h : PolyManyOneRed A B) : PolyConjRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  exact ⟨fun x => [f x], polyWordFn_encodeSingleton.comp hf, fun x => by simp [hspec x]⟩

/-- Every `≤_m^p` reduction is a `≤_d^p` reduction (singleton query). -/
theorem PolyManyOneRed.toDisj {A B : Lang} (h : PolyManyOneRed A B) : PolyDisjRed A B := by
  rcases h with ⟨f, hf, hspec⟩
  exact ⟨fun x => [f x], polyWordFn_encodeSingleton.comp hf, fun x => by simp [hspec x]⟩

/-- Every `≤_m^p` reduction is a `≤_{1-tt}^p` reduction. -/
theorem PolyManyOneRed.toBoundedTT {A B : Lang} (h : PolyManyOneRed A B) :
    PolyBoundedTTRed 1 A B := by
  rcases h with ⟨f, hf, hspec⟩
  refine ⟨fun x => [f x], fun _ ans => ans.headD false,
    polyWordFn_encodeSingleton.comp hf, ?_, fun _ => by simp, fun x => by simp [hspec x]⟩
  refine ⟨wpHead (decodePairSndProg (.var 0)), ⟨160, 2⟩, fun z => ?_⟩
  have h1 := RunsIn.unOp .headBit (RunsIn.decodePairSnd (RunsIn.var 0 [z]))
  simp only [evalUnOp, List.getD_cons_zero] at h1
  have hlen : (decodePairSnd z).length ≤ z.length := by
    simp [decodePairSnd]
  exact h1.mono (by simp only [PolyBound.eval]; nlinarith)

/-- Every `≤_{k-tt}^p` reduction is a `≤_{tt}^p` reduction. -/
theorem PolyBoundedTTRed.toTT {k : Nat} {A B : Lang} (h : PolyBoundedTTRed k A B) :
    PolyTTRed A B := by
  rcases h with ⟨Q, ev, hQ, hev, _, hspec⟩
  exact ⟨Q, ev, hQ, hev, hspec⟩

/-- Every `≤_c^p` reduction is a `≤_{tt}^p` reduction (evaluating `isUnary ans`). -/
theorem PolyConjRed.toTT {A B : Lang} (h : PolyConjRed A B) : PolyTTRed A B := by
  rcases h with ⟨Q, hQ, hspec⟩
  refine ⟨Q, fun _ ans => isUnary ans, hQ, ?_, fun x => ?_⟩
  · refine ⟨isUnaryProg (decodePairSndProg (.var 0)), ⟨200, 2⟩, fun z => ?_⟩
    have h1 := RunsIn.isUnary (RunsIn.decodePairSnd (RunsIn.var 0 [z]))
    simp only [List.getD_cons_zero] at h1
    have hlen : (decodePairSnd z).length ≤ z.length := by simp [decodePairSnd]
    exact h1.mono (by simp only [PolyBound.eval]; nlinarith)
  · apply Bool.eq_iff_iff.mpr
    rw [hspec x, isUnary_iff_all_true]
    simp

/-- Every `≤_d^p` reduction is a `≤_{tt}^p` reduction (evaluating `!isUnary (map (!·) ans)` via
comparing against all-`false` unary-length word). -/
theorem PolyDisjRed.toTT {A B : Lang} (h : PolyDisjRed A B) : PolyTTRed A B := by
  rcases h with ⟨Q, hQ, hspec⟩
  let allFalse : Word → Bool := fun ans => decide (ans = List.replicate ans.length false)
  refine ⟨Q, fun _ ans => !allFalse ans, hQ, ?_, fun x => ?_⟩
  · -- Compute `[!decide (ans = List.replicate ans.length false)]` using `iter`.
    let mkZero : WordProg := .iter (wpLen (.var 0)) (.const []) (wpConcat (.var 0) (.const [false]))
    let prog : WordProg :=
      .letIn (decodePairSndProg (.var 0)) (wpNot (wpEq (.var 0) mkZero))
    refine ⟨prog, ⟨260, 2⟩, fun z => ?_⟩
    have hsnd := RunsIn.decodePairSnd (RunsIn.var 0 [z])
    simp only [List.getD_cons_zero] at hsnd
    let ans := decodePairSnd z
    have hans_le : ans.length ≤ z.length := by simp [ans, decodePairSnd]
    let env1 := ans :: [z]
    have hv0 : RunsIn (.var 0) env1 ans (ans.length + 1) := by simpa [env1] using RunsIn.var 0 env1
    have hlen := RunsIn.unOp .lenUnary hv0; simp only [evalUnOp] at hlen
    have hinit : RunsIn (.const []) env1 (List.replicate 0 false) 1 := RunsIn.const [] env1
    have hiter := RunsIn.iter (step := wpConcat (.var 0) (.const [false]))
      (inv := fun k => List.replicate k false) hlen hinit (cs := 2 * ans.length + 6)
      (fun idx hidx => by
        simp only [unary_length] at hidx
        let senv := List.replicate idx false :: unary idx :: env1
        have hv0s : RunsIn (.var 0) senv (List.replicate idx false) (idx + 1) := by
          simpa [senv, List.length_replicate] using RunsIn.var 0 senv
        have hc := RunsIn.binOp .concat hv0s (RunsIn.const [false] senv)
        simp only [evalBinOp] at hc
        have hrep : List.replicate idx false ++ [false] = List.replicate (idx + 1) false := by
          exact (List.replicate_add (m := idx) (n := 1) (a := false)).symm
        rw [hrep] at hc
        exact hc.mono (by simp only [List.length_replicate, List.length_cons, List.length_nil]; omega))
    rw [unary_length] at hiter
    have heq := RunsIn.binOp .eqWord hv0 hiter
    have hnot := RunsIn.unOp .notBit heq
    simp only [evalBinOp, evalUnOp, List.headD_cons] at hnot
    exact (RunsIn.letIn hsnd hnot).mono (by
      simp only [PolyBound.eval, List.length_replicate, List.length_cons, List.length_nil]
      nlinarith)
  · apply Bool.eq_iff_iff.mpr
    rw [hspec x]
    simp only [allFalse, Bool.not_eq_true', decide_eq_false_iff_not, List.length_map]
    constructor
    · rintro ⟨q, hq, hBq⟩ hrep
      have hmem : true ∈ (Q x).map B := List.mem_map.mpr ⟨q, hq, hBq⟩
      rw [hrep] at hmem
      exact Bool.noConfusion (List.eq_of_mem_replicate hmem)
    · intro hne
      by_contra hno; push Not at hno
      apply hne
      apply List.ext_getElem (by simp)
      intro i hi _
      simp only [List.getElem_map, List.getElem_replicate]
      cases hB : B ((Q x)[i]'(by simpa using hi))
      · rfl
      · exact absurd hB (hno _ (List.getElem_mem _))

/-! ## Section 4: Pure-`ℕ` Prime Counting (`π(8(k+2)²) ≥ k`) and CRT Prime Isolator -/

/-- Elementary growth bound `8 * L^2 + 1 ≤ 2 ^ (8 * L)` for every `L ≥ 1`. -/
private theorem eight_sq_add_one_le_pow : ∀ L : Nat, 1 ≤ L → 8 * L ^ 2 + 1 ≤ 2 ^ (8 * L)
  | 0, h => by omega
  | 1, _ => by decide
  | L + 1, _ => by
    by_cases h1 : 1 ≤ L
    · have ih := eight_sq_add_one_le_pow L h1
      have hpow : 2 ^ (8 * (L + 1)) = 256 * 2 ^ (8 * L) := by
        rw [Nat.mul_add, Nat.pow_add]; ring
      rw [hpow]
      nlinarith
    · have hL0 : L = 0 := by omega
      subst hL0; decide

/-- Abstract Chebyshev upper bound: `centralBinom m ≤ (2 * m) ^ π(2 * m)` for every `m > 0`. -/
private theorem centralBinom_le_pow_primeCount (m : Nat) (hm : 0 < m) :
    m.centralBinom ≤ (2 * m) ^ ((Finset.range (2 * m + 1)).filter Nat.Prime).card := by
  have h2m_pos : 0 < 2 * m := by omega
  let P := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hcb_eq : m.centralBinom = ∏ p ∈ P, p ^ m.centralBinom.factorization p := by
    conv_lhs => rw [← m.prod_pow_factorization_centralBinom]
    symm
    refine Finset.prod_subset (f := fun p : Nat => p ^ m.centralBinom.factorization p)
      (Finset.filter_subset Nat.Prime (Finset.range (2 * m + 1))) fun p hpR hp => ?_
    have hnp : ¬ Nat.Prime p := fun hpr => hp (Finset.mem_filter.mpr ⟨hpR, hpr⟩)
    simp only [Nat.factorization_eq_zero_of_not_prime _ hnp, pow_zero]
  rw [hcb_eq]
  calc ∏ p ∈ P, p ^ m.centralBinom.factorization p
      ≤ ∏ _p ∈ P, (2 * m) := Finset.prod_le_prod fun p _ => by
        rw [Nat.centralBinom_eq_two_mul_choose]
        exact Nat.pow_factorization_choose_le h2m_pos
    _ = (2 * m) ^ P.card := Finset.prod_const (2 * m)

/-- Elementary Chebyshev lower bound in pure `ℕ`: for every `k : Nat`, there are at least `k`
primes in `{0, ..., 8 * (k + 2)^2}`. -/
theorem primesUpTo_card_ge (k : Nat) :
    k ≤ ((Finset.range (8 * (k + 2) ^ 2 + 1)).filter Nat.Prime).card := by
  let L := k + 2
  let m := 4 * L ^ 2
  have hm_pos : 0 < m := by
    have hL : 0 < L := by dsimp [L]; omega
    have hsq : 0 < L ^ 2 := Nat.pow_pos hL
    dsimp [m]; omega
  let P := (Finset.range (2 * m + 1)).filter Nat.Prime
  have hcb_le : m.centralBinom ≤ (2 * m) ^ P.card := centralBinom_le_pow_primeCount m hm_pos
  have h4_le : 4 ^ m ≤ (2 * m + 1) ^ (P.card + 1) := by
    calc 4 ^ m
        ≤ (2 * m + 1) * m.centralBinom := Nat.four_pow_le_two_mul_add_one_mul_centralBinom m
      _ ≤ (2 * m + 1) * (2 * m) ^ P.card := Nat.mul_le_mul_left _ hcb_le
      _ ≤ (2 * m + 1) * (2 * m + 1) ^ P.card :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = (2 * m + 1) ^ (P.card + 1) := Nat.pow_succ'.symm
  by_contra hlt
  have hcard : P.card + 1 ≤ k := by
    have h2m_eq : 2 * m = 8 * (k + 2) ^ 2 := by dsimp [m, L]; ring
    have : P.card < k := by
      dsimp only [P]; rw [h2m_eq]; omega
    omega
  have hbound : (2 * m + 1) ^ (P.card + 1) ≤ (2 * m + 1) ^ k :=
    Nat.pow_le_pow_right (by omega) hcard
  have hbase : 2 * m + 1 ≤ 2 ^ (8 * L) := by
    have h2m : 2 * m + 1 = 8 * L ^ 2 + 1 := by dsimp [m]; ring
    rw [h2m]
    exact eight_sq_add_one_le_pow L (by dsimp [L]; omega)
  have hpow_lt : (2 * m + 1) ^ k < 4 ^ m := by
    have hexp : 8 * L * k < 2 * m := by
      have : 2 * m = 8 * L * L := by dsimp [m]; ring
      rw [this]
      have hLk : k < L := by dsimp [L]; omega
      have h8L : 0 < 8 * L := by dsimp [L]; omega
      exact Nat.mul_lt_mul_of_pos_left hLk h8L
    calc (2 * m + 1) ^ k
        ≤ (2 ^ (8 * L)) ^ k := Nat.pow_le_pow_left hbase k
      _ = 2 ^ (8 * L * k) := (Nat.pow_mul 2 (8 * L) k).symm
      _ < 2 ^ (2 * m) := Nat.pow_lt_pow_right (by decide) hexp
      _ = (2 ^ 2) ^ m := Nat.pow_mul 2 2 m
      _ = 4 ^ m := by rfl
  omega

/-- Explicit quadratic upper bound on the `i`-th prime: `Nat.nth Nat.Prime i ≤ 8 * (i + 3) ^ 2`. -/
theorem nthPrime_le (i : Nat) : Nat.nth Nat.Prime i ≤ 8 * (i + 3) ^ 2 := by
  have hge : i + 1 ≤ ((Finset.range (8 * (i + 3) ^ 2 + 1)).filter Nat.Prime).card := by
    simpa [show i + 1 + 2 = i + 3 by omega] using primesUpTo_card_ge (i + 1)
  have hcnt : i < Nat.count Nat.Prime (8 * (i + 3) ^ 2 + 1) := by
    rw [Nat.count_eq_card_filter_range]
    have hEq : ((Finset.range (8 * (i + 3) ^ 2 + 1)).filter Nat.Prime).card =
        ({x ∈ Finset.range (8 * (i + 3) ^ 2 + 1) | Nat.Prime x}).card := by
      congr 1
    omega
  have hlt : Nat.nth Nat.Prime i < 8 * (i + 3) ^ 2 + 1 := Nat.nth_lt_of_lt_count hcnt
  omega

/-- Product of distinct primes dividing `d` divides `d`. -/
private theorem prod_primes_dvd_of_forall_dvd (d : Nat) (D : Finset Nat)
    (hP : ∀ p ∈ D, Nat.Prime p) (hdvd : ∀ p ∈ D, p ∣ d) :
    (∏ p ∈ D, p) ∣ d := by
  classical
  induction D using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hpa : Nat.Prime a := hP a (Finset.mem_insert_self a s)
    have had : a ∣ d := hdvd a (Finset.mem_insert_self a s)
    have hsd : (∏ p ∈ s, p) ∣ d :=
      ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
        (fun p hp => hdvd p (Finset.mem_insert_of_mem hp))
    have hcop : Nat.Coprime a (∏ p ∈ s, p) := by
      have haux : ∀ (t : Finset Nat), (∀ p ∈ t, Nat.Prime p ∧ a ≠ p) →
          Nat.Coprime a (∏ p ∈ t, p) := by
        intro t
        induction t using Finset.induction_on with
        | empty => intro _; simp
        | @insert b u hb ihu =>
          intro ht
          rw [Finset.prod_insert hb]
          have h1 := ht b (Finset.mem_insert_self b u)
          exact ((Nat.coprime_primes hpa h1.1).mpr h1.2).mul_right
            (ihu fun p hp => ht p (Finset.mem_insert_of_mem hp))
      exact haux s fun p hp => ⟨hP p (Finset.mem_insert_of_mem hp), fun h => ha (h ▸ hp)⟩
    exact hcop.mul_dvd_of_dvd_of_dvd had hsd

/-- Every nonzero integer `d < 2 ^ n` has strictly fewer than `n` distinct prime divisors
(hence at most `n` prime divisors). -/
theorem primeDivisors_card_lt_of_lt_two_pow {d n : Nat} (hd0 : 0 < d) (hd : d < 2 ^ n)
    (P : Finset Nat) (hP : ∀ p ∈ P, Nat.Prime p) :
    (P.filter (fun p => p ∣ d)).card < n := by
  let D := P.filter (fun p => p ∣ d)
  have hprod_dvd : (∏ p ∈ D, p) ∣ d :=
    prod_primes_dvd_of_forall_dvd d D
      (fun p hp => hP p (Finset.mem_filter.mp hp).1)
      (fun p hp => (Finset.mem_filter.mp hp).2)
  have hprod_le : ∏ p ∈ D, p ≤ d := Nat.le_of_dvd hd0 hprod_dvd
  have htwo_le : 2 ^ D.card ≤ ∏ p ∈ D, p := by
    calc 2 ^ D.card = ∏ _p ∈ D, 2 := (Finset.prod_const 2).symm
      _ ≤ ∏ p ∈ D, p := Finset.prod_le_prod fun p hp =>
          (hP p (Finset.mem_filter.mp hp).1).two_le
  have hlt : 2 ^ D.card < 2 ^ n := lt_of_le_of_lt (le_trans htwo_le hprod_le) hd
  exact (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hlt

/-- **Pure-`ℕ` CRT Prime-Modulus Collision-Free Isolator (`bhl95_crt_prime_isolator_finset`):**
For any finite set `S_n ⊆ {0, 1}^n` of cardinality `≤ s` and any set `P` of at least `s * n + 1`
distinct primes, a string `x ∈ {0, 1}^n` belongs to `S_n` iff its residue modulo EVERY prime
`p ∈ P` collides with some `y ∈ S_n`. -/
theorem bhl95_crt_prime_isolator_finset {n s : Nat} (S_n : Finset (Fin n → Bool))
    (hcard : S_n.card ≤ s) (P : Finset Nat) (hP : ∀ p ∈ P, Nat.Prime p)
    (hPcard : s * n + 1 ≤ P.card) (x : Fin n → Bool) :
    x ∈ S_n ↔
      ∀ p ∈ P, ∃ y ∈ S_n, wordToNat (List.ofFn x) % p = wordToNat (List.ofFn y) % p := by
  constructor
  · intro hx p _
    exact ⟨x, hx, rfl⟩
  · intro hall
    by_contra hx_not
    let badOf : (Fin n → Bool) → Finset Nat := fun y =>
      P.filter fun p => wordToNat (List.ofFn x) % p = wordToNat (List.ofFn y) % p
    have hbad_card : ∀ y ∈ S_n, (badOf y).card ≤ n := by
      intro y hy
      have hne : x ≠ y := fun h => hx_not (h ▸ hy)
      have hval_ne : wordToNat (List.ofFn x) ≠ wordToNat (List.ofFn y) := by
        intro hval
        apply hne
        exact List.ofFn_injective (wordToNat_injective_of_length_eq (by simp) hval)
      let vx := wordToNat (List.ofFn x)
      let vy := wordToNat (List.ofFn y)
      have hvx : vx < 2 ^ n := by simpa using wordToNat_lt_two_pow (List.ofFn x)
      have hvy : vy < 2 ^ n := by simpa using wordToNat_lt_two_pow (List.ofFn y)
      let d := if vy ≤ vx then vx - vy else vy - vx
      have hd0 : 0 < d := by dsimp [d]; split_ifs <;> omega
      have hd_lt : d < 2 ^ n := by dsimp [d]; split_ifs <;> omega
      have hsub : badOf y ⊆ P.filter (fun p => p ∣ d) := by
        intro p hp
        rcases Finset.mem_filter.mp hp with ⟨hpP, hmod⟩
        refine Finset.mem_filter.mpr ⟨hpP, ?_⟩
        dsimp only [d]
        split_ifs with hle
        · exact (Nat.modEq_iff_dvd' hle).mp hmod.symm
        · exact (Nat.modEq_iff_dvd' (by omega : vx ≤ vy)).mp hmod
      have hlt := primeDivisors_card_lt_of_lt_two_pow hd0 hd_lt P hP
      exact Nat.le_of_lt (lt_of_le_of_lt (Finset.card_le_card hsub) hlt)
    have hcov : P ⊆ S_n.biUnion badOf := by
      intro p hp
      rcases hall p hp with ⟨y, hy, hmod⟩
      exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hp, hmod⟩⟩
    have hunion_le : (S_n.biUnion badOf).card ≤ s * n := by
      calc (S_n.biUnion badOf).card
          ≤ ∑ y ∈ S_n, (badOf y).card := Finset.card_biUnion_le
        _ ≤ ∑ _y ∈ S_n, n := Finset.sum_le_sum fun y hy => hbad_card y hy
        _ = S_n.card * n := by simp
        _ ≤ s * n := Nat.mul_le_mul_right n hcard
    have hle : P.card ≤ s * n := le_trans (Finset.card_le_card hcov) hunion_le
    omega

/-- **Concrete First-`(s·n + 1)`-Primes CRT Isolator (`bhl95_crt_prime_isolator`):**
Instantiates `bhl95_crt_prime_isolator_finset` on the explicit first `s * n + 1` primes
`Nat.nth Nat.Prime 0, ..., Nat.nth Nat.Prime (s * n)`. -/
theorem bhl95_crt_prime_isolator {n s : Nat} (S_n : Finset (Fin n → Bool))
    (hcard : S_n.card ≤ s) (x : Fin n → Bool) :
    x ∈ S_n ↔
      ∀ i < s * n + 1, ∃ y ∈ S_n,
        wordToNat (List.ofFn x) % Nat.nth Nat.Prime i =
          wordToNat (List.ofFn y) % Nat.nth Nat.Prime i := by
  have hinf : Set.Infinite {p : Nat | Nat.Prime p} := Nat.infinite_setOfPred_prime
  let P := (Finset.range (s * n + 1)).image (Nat.nth Nat.Prime)
  have hP : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨i, _, rfl⟩
    exact Nat.nth_mem_of_infinite hinf i
  have hPcard : P.card = s * n + 1 := by
    rw [Finset.card_image_of_injective _ (Nat.nth_injective hinf), Finset.card_range]
  have hiso := bhl95_crt_prime_isolator_finset S_n hcard P hP (by omega) x
  rw [hiso]
  constructor
  · intro h i hi
    exact h (Nat.nth Nat.Prime i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)
  · intro h p hp
    rcases Finset.mem_image.mp hp with ⟨i, hi, rfl⟩
    exact h i (Finset.mem_range.mp hi)

end PNP.BHL95
