/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Dell–van Melkebeek (2014) Core: Clocked Word Programs, Protocols, Covering, and Yap Collapse

This module establishes the complexity-theoretic and combinatorial foundation for Holger Dell and
Dieter van Melkebeek (2014), *"Satisfiability Allows No Nontrivial Sparsification Unless the
Polynomial-Time Hierarchy Collapses"*, *Journal of the ACM* **61**(4):Art. 24
(`doi:10.1145/2629620`; conference version in *42nd ACM STOC '10*, pp. 251–260,
`doi:10.1145/1806689.1806725`).

## Main Components

1. **Binary Words, Self-Delimiting Pairing, List Codecs, and Polynomial Bounds (Section 1):**
   `Word := List Bool`, `Lang := Word → Prop`, `compLang`, `unary`, `pairWord`/`fstWord`/`sndWord`,
   `encodeWordList`/`decodeWordList`, fixed-length padding `padTo`, injective variable-length word
   coding `bitsToNat`/`wordCode`, and monotone `PolyBound`.
2. **Concrete Clocked Syntactic Word Programs (Section 2):**
   A Cobham-style polynomial-time word-and-list program algebra `WordProg` with step-cost measure
   `WordProg.cost`, universal polynomial clocking theorem `WordProg.exists_clock`, Boolean
   combinators, and exact polynomial-length constructors `polyProg`.
3. **Uniform Complexity Classes and Yap (1983) Collapse (Section 3):**
   Definitions of `InP`, `InNP`, `InCoNP`, `InNPPoly`, `InSigmaP`, `InPiP`, `InPH`, `PolyReduces`,
   `NPHard`, and `NPComplete`, together with complement duality, downward closure (including
   cumulative-advice pullback of `InNPPoly`), quantifier merging, upward collapse propagation, and
   the self-contained Yap (1983) theorem `dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3`
   (`co-NP ⊆ NP/poly → PH = Σ_3^P`).
4. **Oracle Communication Protocols and Sparsification (Section 4):**
   Interactive `OracleCommProtocol L cost` between a polynomial-time `WordProg` Player 1 and an
   unbounded oblivious deterministic oracle Player 2, pullback along polynomial-time reductions
   (`OracleCommProtocol.pullback`), Player-1 transcript-consistency determinism
   (`p1Consistent_determines_run`), and 1-round sparsification/kernelization (`Sparsifies`) as an
   exact special case (`sparsifies_to_protocol`).
5. **Product-Set Transcript Covering Lemma and Flagship Compression Engines (Section 5):**
   Pure finite combinatorics (`product_set_transcript_halves_uncovered` and
   `product_set_covering_number`), the `OR_t` compression theorem
   (`dvm14_or_protocol_implies_coNP_in_NPPoly`), and the full collapse corollary
   (`dvm14_or_protocol_collapses_ph`).

## Scope Notes

- `WordProg` is a concrete syntactic polynomial-time word-and-list function algebra whose step cost
  charges explicit polynomial costs for all word, list, bit-access, and length-clamped iteration
  primitives. Equivalence with multitape Turing machines is not mechanized; complexity classes
  (`InP`, `InNP`, `InCoNP`, `InNPPoly`, `InSigmaP`, `InPiP`, `InPH`) are defined natively over
  `WordProg`.
-/

set_option autoImplicit false

namespace PNP.DvM14OracleCommProtocolCore

open scoped BigOperators

/-! ## Section 1: Binary Words, Self-Delimiting Codecs, and `PolyBound` -/

/-- A binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- A decision language over binary words. -/
abbrev Lang := Word → Prop

/-- Complement of a language `L`. -/
def compLang (L : Lang) : Lang := fun w => ¬ L w

/-- Double complement recovers `L` pointwise. -/
theorem compLang_compLang (L : Lang) (w : Word) : compLang (compLang L) w ↔ L w :=
  Classical.not_not

/-- Unary encoding of a natural number `n` as `n` copies of `true`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- Length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- Boolean interpretation of a word: `true` iff the word starts with `true`. -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of a singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Self-delimiting doubled-bit encoding (`false ↦ 00`, `true ↦ 01`, end `↦ 10`). -/
def encWord : Word → Word
  | [] => [true, false]
  | false :: ws => false :: false :: encWord ws
  | true :: ws => false :: true :: encWord ws

/-- Exact bit-length of `encWord w`. -/
@[simp] theorem encWord_length (w : Word) : (encWord w).length = 2 * w.length + 2 := by
  induction w with
  | nil => rfl
  | cons b ws ih => cases b <;> simp [encWord, ih] <;> omega

/-- Self-delimiting pair encoding `encWord u ++ v`. -/
def pairWord (u v : Word) : Word := encWord u ++ v

/-- Exact bit-length of `pairWord u v`. -/
@[simp] theorem pairWord_length (u v : Word) :
    (pairWord u v).length = 2 * u.length + v.length + 2 := by
  simp [pairWord]
  omega

/-- Auxiliary tail-recursive decoder for `encWord u ++ rest`. -/
def decPairAux (acc : Word) : Word → Option (Word × Word)
  | false :: false :: tl => decPairAux (false :: acc) tl
  | false :: true :: tl => decPairAux (true :: acc) tl
  | true :: false :: tl => some (acc.reverse, tl)
  | _ => none

/-- Decodes a self-delimiting pair `pairWord u v` back to `some (u, v)`. -/
def decPair (w : Word) : Option (Word × Word) := decPairAux [] w

/-- `decPairAux` recovers `(acc.reverse ++ u, v)` from `encWord u ++ v`. -/
theorem decPairAux_encWord (acc u v : Word) :
    decPairAux acc (encWord u ++ v) = some (acc.reverse ++ u, v) := by
  induction u generalizing acc with
  | nil => simp [encWord, decPairAux]
  | cons b tl ih =>
    cases b <;> simp [encWord, decPairAux, ih, List.reverse_cons, List.append_assoc]

/-- `decPair` is a left inverse to `pairWord`. -/
@[simp] theorem decPair_pairWord (u v : Word) : decPair (pairWord u v) = some (u, v) := by
  simpa [decPair, pairWord] using decPairAux_encWord [] u v

/-- First projection from a self-delimiting pair (default `[]` if malformed). -/
def fstWord (w : Word) : Word :=
  match decPair w with
  | some (u, _) => u
  | none => []

/-- Second projection from a self-delimiting pair (default `[]` if malformed). -/
def sndWord (w : Word) : Word :=
  match decPair w with
  | some (_, v) => v
  | none => []

/-- `fstWord (pairWord u v) = u`. -/
@[simp] theorem fstWord_pairWord (u v : Word) : fstWord (pairWord u v) = u := by
  simp [fstWord]

/-- `sndWord (pairWord u v) = v`. -/
@[simp] theorem sndWord_pairWord (u v : Word) : sndWord (pairWord u v) = v := by
  simp [sndWord]

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {u₁ v₁ u₂ v₂ : Word}
    (h : pairWord u₁ v₁ = pairWord u₂ v₂) : u₁ = u₂ ∧ v₁ = v₂ := by
  have h1 : fstWord (pairWord u₁ v₁) = fstWord (pairWord u₂ v₂) := congrArg fstWord h
  have h2 : sndWord (pairWord u₁ v₁) = sndWord (pairWord u₂ v₂) := congrArg sndWord h
  simp only [fstWord_pairWord, sndWord_pairWord] at h1 h2
  exact ⟨h1, h2⟩

/-- Length bound for `decPairAux`: both decoded halves are bounded by `acc ++ w`. -/
theorem decPairAux_length_le (acc w : Word) {u v : Word}
    (h : decPairAux acc w = some (u, v)) :
    u.length ≤ acc.length + w.length ∧ v.length ≤ w.length := by
  match w with
  | [] => simp [decPairAux] at h
  | [_] => simp [decPairAux] at h
  | false :: false :: tl =>
    simp only [decPairAux] at h
    have ih := decPairAux_length_le (false :: acc) tl h
    simp only [List.length_cons] at ih ⊢
    omega
  | false :: true :: tl =>
    simp only [decPairAux] at h
    have ih := decPairAux_length_le (true :: acc) tl h
    simp only [List.length_cons] at ih ⊢
    omega
  | true :: false :: tl =>
    simp only [decPairAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.length_reverse, List.length_cons]
    omega
  | true :: true :: _ => simp [decPairAux] at h

/-- Strict length decrease on the remainder in `decPairAux`. -/
theorem decPairAux_snd_length_lt (acc w : Word) {u v : Word}
    (h : decPairAux acc w = some (u, v)) : v.length < w.length := by
  match w with
  | [] => simp [decPairAux] at h
  | [_] => simp [decPairAux] at h
  | false :: false :: tl =>
    simp only [decPairAux] at h
    have ih := decPairAux_snd_length_lt (false :: acc) tl h
    simp only [List.length_cons]; omega
  | false :: true :: tl =>
    simp only [decPairAux] at h
    have ih := decPairAux_snd_length_lt (true :: acc) tl h
    simp only [List.length_cons]; omega
  | true :: false :: tl =>
    simp only [decPairAux, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    simp only [List.length_cons]; omega
  | true :: true :: _ => simp [decPairAux] at h

/-- `fstWord w` never exceeds the length of `w`. -/
theorem fstWord_length_le (w : Word) : (fstWord w).length ≤ w.length := by
  unfold fstWord
  cases h : decPair w with
  | none => simp
  | some p =>
    have hle := decPairAux_length_le [] w h
    simpa using hle.1

/-- `sndWord w` never exceeds the length of `w`. -/
theorem sndWord_length_le (w : Word) : (sndWord w).length ≤ w.length := by
  unfold sndWord
  cases h : decPair w with
  | none => simp
  | some p =>
    have hle := decPairAux_length_le [] w h
    exact hle.2

/-- Fixed-length padding of `u` (when `u.length ≤ L`) to exact length `2 * L + 2`. -/
def padTo (u : Word) (L : Nat) : Word :=
  pairWord u (unary (2 * L - 2 * u.length))

/-- `fstWord (padTo u L) = u`. -/
@[simp] theorem fstWord_padTo (u : Word) (L : Nat) : fstWord (padTo u L) = u := by
  simp [padTo]

/-- Whenever `u.length ≤ L`, `padTo u L` has exact length `2 * L + 2`. -/
theorem padTo_length_eq {u : Word} {L : Nat} (h : u.length ≤ L) :
    (padTo u L).length = 2 * L + 2 := by
  simp only [padTo, pairWord_length, unary_length]
  omega

/-- Self-delimiting encoding of a list of words. -/
def encodeWordList : List Word → Word
  | [] => []
  | x :: xs => pairWord x (encodeWordList xs)

/-- Total structural decoder inverting `encodeWordList`. -/
def decodeWordList (w : Word) : List Word :=
  match h : decPair w with
  | none => []
  | some (x, rest) =>
    have _ : rest.length < w.length := decPairAux_snd_length_lt [] w h
    x :: decodeWordList rest
termination_by w.length

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (xs : List Word) :
    decodeWordList (encodeWordList xs) = xs := by
  induction xs with
  | nil =>
    unfold decodeWordList
    rfl
  | cons x xs ih =>
    unfold decodeWordList
    simp only [encodeWordList]
    split
    · next h => simp [decPair_pairWord] at h
    · next x' rest h =>
      simp only [decPair_pairWord, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact congrArg (x :: ·) ih

/-- `encodeWordList` is injective. -/
theorem encodeWordList_injective {xs ys : List Word}
    (h : encodeWordList xs = encodeWordList ys) : xs = ys := by
  have := congrArg decodeWordList h
  simpa using this

/-- Sum of framed lengths equals `(encodeWordList xs).length`. -/
theorem encodeWordList_length (xs : List Word) :
    (encodeWordList xs).length = (xs.map (fun x => 2 * x.length + 2)).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [encodeWordList, pairWord_length, List.map_cons, List.sum_cons, ih]
    omega

/-- Upper bound on the number of elements decoded by `decodeWordList w`. -/
theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  unfold decodeWordList
  split
  · simp
  · next x rest h =>
    have hlt : rest.length < w.length := decPairAux_snd_length_lt [] w h
    have ih := decodeWordList_length_le rest
    simp only [List.length_cons]
    omega
termination_by w.length

/-- Every element in `decodeWordList w` has length at most `w.length`. -/
theorem decodeWordList_mem_length_le (w : Word) :
    ∀ x ∈ decodeWordList w, x.length ≤ w.length := by
  unfold decodeWordList
  split
  · intro x hx; cases hx
  · next y rest h =>
    have hlt : rest.length < w.length := decPairAux_snd_length_lt [] w h
    have hle := decPairAux_length_le [] w h
    have ih := decodeWordList_mem_length_le rest
    intro x hx
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · simpa using hle.1
    · exact le_trans (ih x hx) (Nat.le_of_lt hlt)
termination_by w.length

/-- LSB-first natural-number decoding of a binary word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `bitsToNat w` is strictly below `2 ^ w.length`. -/
theorem bitsToNat_lt (w : Word) : bitsToNat w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNat]
  | cons b bs ih =>
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- `bitsToNat` is injective on words of the same length. -/
theorem bitsToNat_injective_of_length_eq {u v : Word}
    (hlen : u.length = v.length) (heq : bitsToNat u = bitsToNat v) : u = v := by
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [bitsToNat] at heq
      have hab : a = b := by cases a <;> cases b <;> simp at heq ⊢ <;> omega
      subst hab
      have htl : bitsToNat us = bitsToNat vs := by cases a <;> simp at heq <;> omega
      exact congrArg (a :: ·) (ih hlen htl)

/-- Injective variable-length natural-number code `2 ^ |w| + bitsToNat w` for any word `w`. -/
def wordCode (w : Word) : Nat := 2 ^ w.length + bitsToNat w

/-- `wordCode w < 2 ^ (w.length + 1)`. -/
theorem wordCode_lt (w : Word) : wordCode w < 2 ^ (w.length + 1) := by
  unfold wordCode
  have h := bitsToNat_lt w
  rw [pow_succ]
  omega

/-- `wordCode` is injective across all words regardless of length. -/
theorem wordCode_injective {u v : Word} (h : wordCode u = wordCode v) : u = v := by
  unfold wordCode at h
  have hu := bitsToNat_lt u
  have hv := bitsToNat_lt v
  have hlen : u.length = v.length := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 2 ^ (u.length + 1) ≤ 2 ^ v.length := Nat.pow_le_pow_right (by omega) hlt
      rw [pow_succ] at hpow
      omega
    · have hpow : 2 ^ (v.length + 1) ≤ 2 ^ u.length := Nat.pow_le_pow_right (by omega) hgt
      rw [pow_succ] at hpow
      omega
  have hbits : bitsToNat u = bitsToNat v := by rw [hlen] at h; omega
  exact bitsToNat_injective_of_length_eq hlen hbits

/-- Finite set of all binary words of exact length `m`. -/
def wordsOfLen : Nat → Finset Word
  | 0 => {[]}
  | m + 1 => (wordsOfLen m).image (false :: ·) ∪ (wordsOfLen m).image (true :: ·)

/-- Membership in `wordsOfLen m` holds iff `w.length = m`. -/
theorem mem_wordsOfLen_iff (m : Nat) (w : Word) : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    simp only [wordsOfLen, Finset.mem_union, Finset.mem_image]
    cases w with
    | nil => simp
    | cons b tl =>
      cases b
      · simp [ih]
      · simp [ih]

/-- Exact cardinality `(wordsOfLen m).card = 2 ^ m`. -/
theorem card_wordsOfLen (m : Nat) : (wordsOfLen m).card = 2 ^ m := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    unfold wordsOfLen
    have hdisj : Disjoint ((wordsOfLen m).image (false :: ·))
        ((wordsOfLen m).image (true :: ·)) := by
      rw [Finset.disjoint_left]
      intro w hw1 hw2
      rcases Finset.mem_image.mp hw1 with ⟨u, _, rfl⟩
      rcases Finset.mem_image.mp hw2 with ⟨v, _, h⟩
      cases h
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2),
      Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.2), ih, pow_succ]
    omega

/-- Explicit polynomial bound `c * (n + 1)^d + c`. -/
structure PolyBound where
  -- Multiplicative and additive constant `c`.
  c : Nat
  -- Polynomial degree `d`.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input size `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.c * (n + 1) ^ p.d + p.c

/-- `PolyBound.eval` is monotone in `n`. -/
theorem PolyBound.eval_mono (p : PolyBound) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    p.eval n₁ ≤ p.eval n₂ := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right
    (Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (Nat.succ_le_succ h) p.d)) p.c

/-- Constant polynomial bound `c`. -/
def PolyBound.const (c : Nat) : PolyBound := ⟨c, 0⟩

/-- Linear polynomial bound `c * (n + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Upper-bounding sum of two `PolyBound`s. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.d q.d⟩

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.le_add (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have hp : (n + 1) ^ p.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_left p.d q.d)
  have hq : (n + 1) ^ q.d ≤ (n + 1) ^ max p.d q.d :=
    Nat.pow_le_pow_right (by omega) (le_max_right p.d q.d)
  have h1 : p.c * (n + 1) ^ p.d ≤ p.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ hp
  have h2 : q.c * (n + 1) ^ q.d ≤ q.c * (n + 1) ^ max p.d q.d := Nat.mul_le_mul_left _ hq
  dsimp only
  rw [Nat.add_mul]
  omega

/-- Constant scaling of a `PolyBound`. -/
def PolyBound.scale (k : Nat) (p : PolyBound) : PolyBound := ⟨k * p.c, p.d⟩

/-- `(p.scale k).eval n = k * p.eval n`. -/
theorem PolyBound.eval_scale (k : Nat) (p : PolyBound) (n : Nat) :
    (p.scale k).eval n = k * p.eval n := by
  unfold PolyBound.scale PolyBound.eval
  ring

/-- Upper-bounding product of two `PolyBound`s. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨(p.c + 1) * (q.c + 1) * 4, p.d + q.d⟩

/-- `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
theorem PolyBound.le_mul (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  have h1 : 1 ≤ (n + 1) ^ p.d := Nat.one_le_pow _ _ (by omega)
  have h2 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  have hp : p.c * (n + 1) ^ p.d + p.c ≤ 2 * (p.c + 1) * (n + 1) ^ p.d := by nlinarith
  have hq : q.c * (n + 1) ^ q.d + q.c ≤ 2 * (q.c + 1) * (n + 1) ^ q.d := by nlinarith
  have hprod := Nat.mul_le_mul hp hq
  rw [pow_add]
  nlinarith

/-- Composition upper bound `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (2 * q.c + 1) ^ p.d + p.c, p.d * q.d⟩

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.le_comp (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  dsimp only
  have hq1 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow _ _ (by omega)
  have hq_le : q.eval n + 1 ≤ (2 * q.c + 1) * (n + 1) ^ q.d := by
    unfold PolyBound.eval
    nlinarith
  have hpow : (q.eval n + 1) ^ p.d ≤ ((2 * q.c + 1) * (n + 1) ^ q.d) ^ p.d :=
    Nat.pow_le_pow_left hq_le p.d
  rw [Nat.mul_pow, ← Nat.pow_mul, mul_comm q.d p.d] at hpow
  have h1 : p.c * (q.eval n + 1) ^ p.d ≤
      p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) :=
    Nat.mul_le_mul_left p.c hpow
  have h2 : 1 ≤ (n + 1) ^ (p.d * q.d) := Nat.one_le_pow _ _ (by omega)
  have h3 : p.c * (2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) =
      p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := by ring
  have h4 : p.c ≤ p.c * (n + 1) ^ (p.d * q.d) := Nat.le_mul_of_pos_right p.c (by omega)
  change p.c * (q.eval n + 1) ^ p.d + p.c ≤
      (p.c * (2 * q.c + 1) ^ p.d + p.c) * (n + 1) ^ (p.d * q.d) +
        (p.c * (2 * q.c + 1) ^ p.d + p.c)
  rw [Nat.add_mul, h3]
  omega

/-- Power of a `PolyBound`: `(p.eval n) ^ k ≤ (p.pow k).eval n`. -/
def PolyBound.pow (p : PolyBound) : Nat → PolyBound
  | 0 => PolyBound.const 1
  | k + 1 => p.mul (p.pow k)

/-- `(p.eval n) ^ k ≤ (p.pow k).eval n`. -/
theorem PolyBound.le_pow (p : PolyBound) (k n : Nat) :
    (p.eval n) ^ k ≤ (p.pow k).eval n := by
  induction k with
  | zero => simp [PolyBound.pow, PolyBound.const, PolyBound.eval]
  | succ k ih =>
    rw [pow_succ', PolyBound.pow]
    exact le_trans (Nat.mul_le_mul_left _ ih) (p.le_mul (p.pow k) n)

/-! ## Section 2: Concrete Clocked Syntactic Word Programs (`WordProg`) -/

/-- Concrete Cobham-style syntactic polynomial-time word-and-list program algebra.
Every program `p : WordProg` is automatically clocked by a `PolyBound` via `WordProg.exists_clock`. -/
inductive WordProg : Type where
  -- Identity map `w ↦ w`.
  | id : WordProg
  -- Constant word map `_ ↦ c`.
  | const : Word → WordProg
  -- Composition `w ↦ p (q w)`.
  | comp : WordProg → WordProg → WordProg
  -- Self-delimiting pair `w ↦ pairWord (p w) (q w)`.
  | pair : WordProg → WordProg → WordProg
  -- First projection `w ↦ fstWord w`.
  | fst : WordProg
  -- Second projection `w ↦ sndWord w`.
  | snd : WordProg
  -- Conditional branch on `wordToBool (c w)`.
  | ite : WordProg → WordProg → WordProg → WordProg
  -- Concatenation `w ↦ p w ++ q w`.
  | app : WordProg → WordProg → WordProg
  -- Bit lookup `w ↦ [(q w).getD (p w).length false]`.
  | bitAt : WordProg → WordProg → WordProg
  -- Equality test `w ↦ [decide (p w = q w)]`.
  | eqW : WordProg → WordProg → WordProg
  -- Strict length comparison `w ↦ [decide ((p w).length < (q w).length)]`.
  | lenLt : WordProg → WordProg → WordProg
  -- Unary length `w ↦ unary (p w).length`.
  | unaryLen : WordProg → WordProg
  -- Unary sum of lengths `w ↦ unary ((p w).length + (q w).length)`.
  | addLen : WordProg → WordProg → WordProg
  -- Unary truncated difference of lengths `w ↦ unary ((p w).length - (q w).length)`.
  | subLen : WordProg → WordProg → WordProg
  -- Unary product of lengths `w ↦ unary ((p w).length * (q w).length)`.
  | mulLen : WordProg → WordProg → WordProg
  -- Conses a word onto an encoded word list.
  | consList : WordProg → WordProg → WordProg
  -- Appends two encoded word lists.
  | appendList : WordProg → WordProg → WordProg
  -- Unary length of an encoded word list.
  | lenList : WordProg → WordProg
  -- Element at index `(p w).length` of an encoded word list `q w` (default `[]`).
  | nthList : WordProg → WordProg → WordProg
  -- Encoded unary range `[unary 0, ..., unary ((p w).length - 1)]`.
  | rangeList : WordProg → WordProg
  -- Context-passing map over `pairWord ctx listW`: maps `x ↦ body (pairWord ctx x)`.
  | mapList : WordProg → WordProg
  -- Context-passing flatMap over `pairWord ctx listW`.
  | flatMapList : WordProg → WordProg
  -- Length-clamped bounded iteration `iter bound clamp init step`.
  | iter : WordProg → WordProg → WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Executes `k` length-clamped iterations of `stepFn` with read-only context `orig`. -/
def iterEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, acc => acc.take clampLen
  | k + 1, acc =>
    let next := (stepFn (pairWord orig (pairWord (unary k) acc))).take clampLen
    iterEval stepFn orig clampLen k next

/-- The output length of `iterEval` is bounded by `clampLen`. -/
theorem iterEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (acc : Word), (iterEval stepFn orig clampLen k acc).length ≤ clampLen
  | 0, acc => by simp [iterEval]
  | k + 1, acc => iterEval_length_le stepFn orig clampLen k _

/-- Step cost of `iterEval` using step cost function `stepCost`. -/
def iterCost (stepFn : Word → Word) (stepCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, _ => 1
  | k + 1, acc =>
    let arg := pairWord orig (pairWord (unary k) acc)
    let next := (stepFn arg).take clampLen
    1 + stepCost arg + clampLen + iterCost stepFn stepCost orig clampLen k next

/-- Functional evaluation semantics of `WordProg`. -/
def WordProg.eval : WordProg → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .comp p q, w => p.eval (q.eval w)
  | .pair p q, w => pairWord (p.eval w) (q.eval w)
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .ite c t e, w => if wordToBool (c.eval w) then t.eval w else e.eval w
  | .app p q, w => p.eval w ++ q.eval w
  | .bitAt p q, w => [(q.eval w).getD (p.eval w).length false]
  | .eqW p q, w => [decide (p.eval w = q.eval w)]
  | .lenLt p q, w => [decide ((p.eval w).length < (q.eval w).length)]
  | .unaryLen p, w => unary (p.eval w).length
  | .addLen p q, w => unary ((p.eval w).length + (q.eval w).length)
  | .subLen p q, w => unary ((p.eval w).length - (q.eval w).length)
  | .mulLen p q, w => unary ((p.eval w).length * (q.eval w).length)
  | .consList p q, w => encodeWordList (p.eval w :: decodeWordList (q.eval w))
  | .appendList p q, w => encodeWordList (decodeWordList (p.eval w) ++ decodeWordList (q.eval w))
  | .lenList p, w => unary (decodeWordList (p.eval w)).length
  | .nthList p q, w => (decodeWordList (q.eval w)).getD (p.eval w).length []
  | .rangeList p, w => encodeWordList ((List.range (p.eval w).length).map unary)
  | .mapList body, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    encodeWordList (xs.map (fun x => body.eval (pairWord ctx x)))
  | .flatMapList body, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    encodeWordList (xs.flatMap (fun x => decodeWordList (body.eval (pairWord ctx x))))
  | .iter bound clamp init step, w =>
    iterEval step.eval w (clamp.eval w).length (bound.eval w).length (init.eval w)

/-- Boolean acceptance semantics of `WordProg`. -/
def WordProg.accepts (p : WordProg) (w : Word) : Bool :=
  wordToBool (p.eval w)

/-- Composition law for `WordProg.accepts`. -/
theorem WordProg.accepts_comp (p q : WordProg) (w : Word) :
    (WordProg.comp p q).accepts w = p.accepts (q.eval w) := rfl

/-- Concrete step-cost accounting for `WordProg`. -/
def WordProg.cost : WordProg → Word → Nat
  | .id, w => w.length + 1
  | .const c, _ => c.length + 1
  | .comp p q, w => 1 + q.cost w + p.cost (q.eval w)
  | .pair p q, w => 1 + p.cost w + q.cost w + 2 * (p.eval w).length + (q.eval w).length + 2
  | .fst, w => w.length + 1
  | .snd, w => w.length + 1
  | .ite c t e, w => 1 + c.cost w + if wordToBool (c.eval w) then t.cost w else e.cost w
  | .app p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .bitAt p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .eqW p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .lenLt p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .unaryLen p, w => 1 + p.cost w + (p.eval w).length
  | .addLen p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .subLen p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .mulLen p q, w => 1 + p.cost w + q.cost w + (p.eval w).length * (q.eval w).length
  | .consList p q, w => 1 + p.cost w + q.cost w + 2 * (p.eval w).length + (q.eval w).length + 2
  | .appendList p q, w => 1 + p.cost w + q.cost w + 4 * ((p.eval w).length + (q.eval w).length)
  | .lenList p, w => 1 + p.cost w + (p.eval w).length
  | .nthList p q, w => 1 + p.cost w + q.cost w + (p.eval w).length + (q.eval w).length
  | .rangeList p, w => 1 + p.cost w + ((p.eval w).length + 1) * ((p.eval w).length + 1) * 4
  | .mapList body, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    1 + w.length +
      (xs.map (fun x =>
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2)).sum
  | .flatMapList body, w =>
    let ctx := fstWord w
    let xs := decodeWordList (sndWord w)
    1 + w.length +
      (xs.map (fun x =>
        body.cost (pairWord ctx x) + 4 * (body.eval (pairWord ctx x)).length + 2)).sum
  | .iter bound clamp init step, w =>
    1 + bound.cost w + clamp.cost w + init.cost w +
      iterCost step.eval step.cost w (clamp.eval w).length (bound.eval w).length (init.eval w)

/-- Clocking witness predicate: both step cost and output length obey `T`. -/
def Clocked (p : WordProg) (T : PolyBound) : Prop :=
  ∀ w : Word, p.cost w ≤ T.eval w.length ∧ (p.eval w).length ≤ T.eval w.length

private theorem list_sum_le_mul {α : Type} (xs : List α) (f : α → Nat) (M : Nat)
    (h : ∀ x ∈ xs, f x ≤ M) : (xs.map f).sum ≤ xs.length * M := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    have ha : f a ≤ M := h a (by simp)
    have htl : (tl.map f).sum ≤ tl.length * M := ih (fun x hx => h x (by simp [hx]))
    rw [Nat.succ_mul]
    omega

private theorem encodeWordList_decode_length_le (w : Word) :
    (encodeWordList (decodeWordList w)).length ≤ 2 * (w.length * w.length) + 2 * w.length := by
  rw [encodeWordList_length]
  have hmem := decodeWordList_mem_length_le w
  have hlen := decodeWordList_length_le w
  have hsum : ((decodeWordList w).map (fun x => 2 * x.length + 2)).sum ≤
      (decodeWordList w).length * (2 * w.length + 2) :=
    list_sum_le_mul _ _ _ (fun x hx => by have := hmem x hx; omega)
  have hmul : (decodeWordList w).length * (2 * w.length + 2) ≤ w.length * (2 * w.length + 2) :=
    Nat.mul_le_mul_right _ hlen
  nlinarith

private theorem iterCost_le (stepFn : Word → Word) (stepCost : Word → Nat)
    (orig : Word) (clampLen : Nat) (T : PolyBound)
    (hT : ∀ z, stepCost z ≤ T.eval z.length) :
    ∀ (k : Nat) (acc : Word),
      iterCost stepFn stepCost orig clampLen k acc ≤
        1 + k * (1 + T.eval (2 * orig.length + (2 * k + max acc.length clampLen + 2) + 2) +
          clampLen) := by
  intro k
  induction k with
  | zero => intro acc; simp [iterCost]
  | succ k ih =>
    intro acc
    simp only [iterCost]
    let M := max acc.length clampLen
    let arg := pairWord orig (pairWord (unary k) acc)
    have harg_len : arg.length ≤ 2 * orig.length + (2 * (k + 1) + M + 2) + 2 := by
      simp only [arg, pairWord_length, unary_length]
      have : acc.length ≤ M := le_max_left _ _
      omega
    have hstep : stepCost arg ≤ T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) :=
      le_trans (hT arg) (T.eval_mono harg_len)
    let next := (stepFn arg).take clampLen
    have hnext_len : next.length ≤ clampLen := by simp [next]
    have hmax_next : max next.length clampLen = clampLen := max_eq_right hnext_len
    have ih' := ih next
    rw [hmax_next] at ih'
    have hmono : T.eval (2 * orig.length + (2 * k + clampLen + 2) + 2) ≤
        T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) := by
      apply T.eval_mono
      have : clampLen ≤ M := le_max_right _ _
      omega
    have hmul : k * (1 + T.eval (2 * orig.length + (2 * k + clampLen + 2) + 2) + clampLen) ≤
        k * (1 + T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) + clampLen) :=
      Nat.mul_le_mul_left k (by omega)
    have hsucc : (k + 1) * (1 + T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) + clampLen) =
        k * (1 + T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) + clampLen) +
          (1 + T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) + clampLen) :=
      Nat.succ_mul _ _
    have hgoal : 1 + stepCost arg + clampLen +
        iterCost stepFn stepCost orig clampLen k next ≤
        1 + (k + 1) * (1 + T.eval (2 * orig.length + (2 * (k + 1) + M + 2) + 2) + clampLen) := by
      rw [hsucc]
      omega
    exact hgoal

/-- Fundamental structural clocking theorem: every `WordProg` has an explicit `PolyBound`
upper-bounding both its step cost and its output length on all inputs. -/
theorem WordProg.exists_clock (p : WordProg) : ∃ T : PolyBound, Clocked p T := by
  induction p with
  | id =>
    refine ⟨PolyBound.linear 1, fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval, PolyBound.linear, PolyBound.eval, pow_one, one_mul]
    omega
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval, PolyBound.const, PolyBound.eval, pow_zero, mul_one]
    omega
  | comp p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tq.add (Tp.comp Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTq w
    have h2 := hTp (q.eval w)
    have hcomp : Tp.eval (q.eval w).length ≤ (Tp.comp Tq).eval w.length :=
      le_trans (Tp.eval_mono h1.2) (Tp.le_comp Tq w.length)
    have hadd1 := Tq.le_add (Tp.comp Tq) w.length
    have hadd2 := (Tq.add (Tp.comp Tq)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval]
    omega
  | pair p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 4).add (Tq.scale 4)).add (PolyBound.const 4), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 4 w.length
    have hs2 := Tq.eval_scale 4 w.length
    have hadd1 := (Tp.scale 4).le_add (Tq.scale 4) w.length
    have hadd2 := ((Tp.scale 4).add (Tq.scale 4)).le_add (PolyBound.const 4) w.length
    have hc4 : 4 ≤ (PolyBound.const 4).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, pairWord_length]
    omega
  | fst =>
    refine ⟨PolyBound.linear 1, fun w => ?_⟩
    have hle := fstWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.linear, PolyBound.eval, pow_one, one_mul]
    omega
  | snd =>
    refine ⟨PolyBound.linear 1, fun w => ?_⟩
    have hle := sndWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.linear, PolyBound.eval, pow_one, one_mul]
    omega
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Tt, hTt⟩ := iht
    obtain ⟨Te, hTe⟩ := ihe
    refine ⟨(Tc.add (Tt.add Te)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTc w
    have h2 := hTt w
    have h3 := hTe w
    have ha1 := Tt.le_add Te w.length
    have ha2 := Tc.le_add (Tt.add Te) w.length
    have ha3 := (Tc.add (Tt.add Te)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval]
    split_ifs <;> omega
  | app p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, List.length_append]
    omega
  | bitAt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | lenLt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | unaryLen p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨(Tp.scale 2).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have hs := Tp.eval_scale 2 w.length
    have ha := (Tp.scale 2).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | addLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | subLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | mulLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.add Tq).add (Tp.mul Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hm : (p.eval w).length * (q.eval w).length ≤ (Tp.mul Tq).eval w.length :=
      le_trans (Nat.mul_le_mul h1.2 h2.2) (Tp.le_mul Tq w.length)
    have ha1 := Tp.le_add Tq w.length
    have ha2 := (Tp.add Tq).le_add (Tp.mul Tq) w.length
    have ha3 := ((Tp.add Tq).add (Tp.mul Tq)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | consList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(((Tp.scale 4).add (Tq.scale 4)).add ((Tq.mul Tq).scale 2)).add (PolyBound.const 4),
      fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hdec := encodeWordList_decode_length_le (q.eval w)
    have hq2 : (q.eval w).length * (q.eval w).length ≤ (Tq.mul Tq).eval w.length :=
      le_trans (Nat.mul_le_mul h2.2 h2.2) (Tq.le_mul Tq w.length)
    have hs1 := Tp.eval_scale 4 w.length
    have hs2 := Tq.eval_scale 4 w.length
    have hs3 := (Tq.mul Tq).eval_scale 2 w.length
    have ha1 := (Tp.scale 4).le_add (Tq.scale 4) w.length
    have ha2 := ((Tp.scale 4).add (Tq.scale 4)).le_add ((Tq.mul Tq).scale 2) w.length
    have ha3 := (((Tp.scale 4).add (Tq.scale 4)).add ((Tq.mul Tq).scale 2)).le_add
      (PolyBound.const 4) w.length
    have hc4 : 4 ≤ (PolyBound.const 4).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, encodeWordList, pairWord_length]
    omega
  | appendList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    set S := (Tp.scale 6).add (Tq.scale 6)
    set Q := ((Tp.mul Tp).scale 2).add ((Tq.mul Tq).scale 2)
    refine ⟨(S.add Q).add (PolyBound.const 2), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hdp := encodeWordList_decode_length_le (p.eval w)
    have hdq := encodeWordList_decode_length_le (q.eval w)
    have happ_len :
        (encodeWordList (decodeWordList (p.eval w) ++ decodeWordList (q.eval w))).length =
          (encodeWordList (decodeWordList (p.eval w))).length +
            (encodeWordList (decodeWordList (q.eval w))).length := by
      simp [encodeWordList_length, List.map_append, List.sum_append]
    have hp2 : (p.eval w).length * (p.eval w).length ≤ (Tp.mul Tp).eval w.length :=
      le_trans (Nat.mul_le_mul h1.2 h1.2) (Tp.le_mul Tp w.length)
    have hq2 : (q.eval w).length * (q.eval w).length ≤ (Tq.mul Tq).eval w.length :=
      le_trans (Nat.mul_le_mul h2.2 h2.2) (Tq.le_mul Tq w.length)
    have hS1 := Tp.eval_scale 6 w.length
    have hS2 := Tq.eval_scale 6 w.length
    have hS : (Tp.scale 6).eval w.length + (Tq.scale 6).eval w.length ≤ S.eval w.length :=
      (Tp.scale 6).le_add (Tq.scale 6) w.length
    have hQ1 := (Tp.mul Tp).eval_scale 2 w.length
    have hQ2 := (Tq.mul Tq).eval_scale 2 w.length
    have hQ : ((Tp.mul Tp).scale 2).eval w.length + ((Tq.mul Tq).scale 2).eval w.length ≤
        Q.eval w.length :=
      ((Tp.mul Tp).scale 2).le_add ((Tq.mul Tq).scale 2) w.length
    have ha1 := S.le_add Q w.length
    have ha2 := (S.add Q).le_add (PolyBound.const 2) w.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, happ_len]
    omega
  | lenList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨(Tp.scale 2).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have hdl := decodeWordList_length_le (p.eval w)
    have hs := Tp.eval_scale 2 w.length
    have ha := (Tp.scale 2).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | nthList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.scale 2).add (Tq.scale 2)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have h2 := hTq w
    have hnth :
        ((decodeWordList (q.eval w)).getD (p.eval w).length []).length ≤ (q.eval w).length := by
      cases hg : (decodeWordList (q.eval w))[(p.eval w).length]? with
      | none => simp [List.getD_eq_getElem?_getD, hg]
      | some x =>
        rw [List.getD_eq_getElem?_getD, hg]
        exact decodeWordList_mem_length_le (q.eval w) x (List.mem_of_getElem? hg)
    have hs1 := Tp.eval_scale 2 w.length
    have hs2 := Tq.eval_scale 2 w.length
    have ha1 := (Tp.scale 2).le_add (Tq.scale 2) w.length
    have ha2 := ((Tp.scale 2).add (Tq.scale 2)).le_add (PolyBound.const 1) w.length
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval]
    omega
  | rangeList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    set P1 := Tp.add (PolyBound.const 1)
    refine ⟨(Tp.add ((P1.mul P1).scale 4)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTp w
    have hlen_range :
        (encodeWordList ((List.range (p.eval w).length).map unary)).length ≤
          ((p.eval w).length + 1) * ((p.eval w).length + 1) * 4 := by
      rw [encodeWordList_length, List.map_map]
      have hsum : ((List.range (p.eval w).length).map
            ((fun x : Word => 2 * x.length + 2) ∘ unary)).sum ≤
          (List.range (p.eval w).length).length * (2 * (p.eval w).length + 2) := by
        apply list_sum_le_mul
        intro k hk
        have hlt : k < (p.eval w).length := List.mem_range.mp hk
        simp only [Function.comp_apply, unary_length]
        omega
      rw [List.length_range] at hsum
      nlinarith
    have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    have hp1 : (p.eval w).length + 1 ≤ P1.eval w.length := by
      have hadd : Tp.eval w.length + (PolyBound.const 1).eval w.length ≤ P1.eval w.length :=
        Tp.le_add (PolyBound.const 1) w.length
      omega
    have hsq : ((p.eval w).length + 1) * ((p.eval w).length + 1) ≤ (P1.mul P1).eval w.length :=
      le_trans (Nat.mul_le_mul hp1 hp1) (P1.le_mul P1 w.length)
    have hs4 := (P1.mul P1).eval_scale 4 w.length
    have ha1 := Tp.le_add ((P1.mul P1).scale 4) w.length
    have ha2 := (Tp.add ((P1.mul P1).scale 4)).le_add (PolyBound.const 1) w.length
    simp only [WordProg.cost, WordProg.eval]
    omega
  | mapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    set ArgB : PolyBound := PolyBound.linear 4
    set PerElem := ((Tb.comp ArgB).scale 3).add (PolyBound.const 2)
    refine ⟨((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2), fun w => ?_⟩
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxslen : xs.length ≤ w.length := le_trans (decodeWordList_length_le _) hsnd
    have harg : ∀ x ∈ xs, (pairWord ctx x).length ≤ ArgB.eval w.length := by
      intro x hx
      have hxlen : x.length ≤ w.length := le_trans (decodeWordList_mem_length_le _ x hx) hsnd
      simp only [pairWord_length, ArgB, PolyBound.linear, PolyBound.eval, pow_one]
      omega
    have hper : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2 ≤
          PerElem.eval w.length := by
      intro x hx
      have hb := hTb (pairWord ctx x)
      have htb : Tb.eval (pairWord ctx x).length ≤ (Tb.comp ArgB).eval w.length :=
        le_trans (Tb.eval_mono (harg x hx)) (Tb.le_comp ArgB w.length)
      have hs3 := (Tb.comp ArgB).eval_scale 3 w.length
      have ha : ((Tb.comp ArgB).scale 3).eval w.length + (PolyBound.const 2).eval w.length ≤
          PerElem.eval w.length :=
        ((Tb.comp ArgB).scale 3).le_add (PolyBound.const 2) w.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval w.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hsum_cost : (xs.map (fun x =>
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2)).sum ≤
        xs.length * PerElem.eval w.length :=
      list_sum_le_mul _ _ _ hper
    have hsum_len : (encodeWordList (xs.map (fun x => body.eval (pairWord ctx x)))).length ≤
        xs.length * PerElem.eval w.length := by
      rw [encodeWordList_length, List.map_map]
      apply list_sum_le_mul
      intro x hx
      have := hper x hx
      simp only [Function.comp_apply]
      omega
    have hmul : xs.length * PerElem.eval w.length ≤
        ((PolyBound.linear 1).mul PerElem).eval w.length := by
      have h1 : xs.length ≤ (PolyBound.linear 1).eval w.length := by
        simp only [PolyBound.linear, PolyBound.eval, pow_one, one_mul]; omega
      exact le_trans (Nat.mul_le_mul_right _ h1) ((PolyBound.linear 1).le_mul PerElem w.length)
    have hlin2 : 1 + w.length ≤ (PolyBound.linear 2).eval w.length := by
      simp only [PolyBound.linear, PolyBound.eval, pow_one]; omega
    have haT := ((PolyBound.linear 1).mul PerElem).le_add (PolyBound.linear 2) w.length
    simp only [WordProg.cost, WordProg.eval]
    change 1 + w.length +
        (xs.map (fun x =>
          body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2)).sum ≤
        (((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2)).eval w.length ∧
      (encodeWordList (xs.map (fun x => body.eval (pairWord ctx x)))).length ≤
        (((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2)).eval w.length
    omega
  | flatMapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    set ArgB : PolyBound := PolyBound.linear 4
    set TbA := Tb.comp ArgB
    set PerElem := ((TbA.scale 6).add ((TbA.mul TbA).scale 2)).add (PolyBound.const 2)
    refine ⟨((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2), fun w => ?_⟩
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxslen : xs.length ≤ w.length := le_trans (decodeWordList_length_le _) hsnd
    have harg : ∀ x ∈ xs, (pairWord ctx x).length ≤ ArgB.eval w.length := by
      intro x hx
      have hxlen : x.length ≤ w.length := le_trans (decodeWordList_mem_length_le _ x hx) hsnd
      simp only [pairWord_length, ArgB, PolyBound.linear, PolyBound.eval, pow_one]
      omega
    have hper_cost : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 4 * (body.eval (pairWord ctx x)).length + 2 ≤
          PerElem.eval w.length := by
      intro x hx
      have hb := hTb (pairWord ctx x)
      have htb : Tb.eval (pairWord ctx x).length ≤ TbA.eval w.length :=
        le_trans (Tb.eval_mono (harg x hx)) (Tb.le_comp ArgB w.length)
      have hs6 := TbA.eval_scale 6 w.length
      have ha1 := (TbA.scale 6).le_add ((TbA.mul TbA).scale 2) w.length
      have ha2 : ((TbA.scale 6).add ((TbA.mul TbA).scale 2)).eval w.length +
          (PolyBound.const 2).eval w.length ≤ PerElem.eval w.length :=
        ((TbA.scale 6).add ((TbA.mul TbA).scale 2)).le_add (PolyBound.const 2) w.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval w.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hper_len : ∀ x ∈ xs,
        (encodeWordList (decodeWordList (body.eval (pairWord ctx x)))).length ≤
          PerElem.eval w.length := by
      intro x hx
      have hb := hTb (pairWord ctx x)
      have htb : Tb.eval (pairWord ctx x).length ≤ TbA.eval w.length :=
        le_trans (Tb.eval_mono (harg x hx)) (Tb.le_comp ArgB w.length)
      have hdec := encodeWordList_decode_length_le (body.eval (pairWord ctx x))
      have hsq : (body.eval (pairWord ctx x)).length * (body.eval (pairWord ctx x)).length ≤
          (TbA.mul TbA).eval w.length :=
        le_trans (Nat.mul_le_mul (le_trans hb.2 htb) (le_trans hb.2 htb)) (TbA.le_mul TbA w.length)
      have hs6 := TbA.eval_scale 6 w.length
      have hs2 := (TbA.mul TbA).eval_scale 2 w.length
      have ha1 := (TbA.scale 6).le_add ((TbA.mul TbA).scale 2) w.length
      have ha2 : ((TbA.scale 6).add ((TbA.mul TbA).scale 2)).eval w.length +
          (PolyBound.const 2).eval w.length ≤ PerElem.eval w.length :=
        ((TbA.scale 6).add ((TbA.mul TbA).scale 2)).le_add (PolyBound.const 2) w.length
      omega
    have hsum_cost : (xs.map (fun x =>
        body.cost (pairWord ctx x) + 4 * (body.eval (pairWord ctx x)).length + 2)).sum ≤
        xs.length * PerElem.eval w.length :=
      list_sum_le_mul _ _ _ hper_cost
    have hflat_len : (encodeWordList (xs.flatMap (fun x =>
        decodeWordList (body.eval (pairWord ctx x))))).length =
        (xs.map (fun x =>
          (encodeWordList (decodeWordList (body.eval (pairWord ctx x)))).length)).sum := by
      clear hper_cost hper_len hsum_cost harg hxslen
      induction xs with
      | nil => simp [encodeWordList]
      | cons a tl ih =>
        simp only [List.flatMap_cons, encodeWordList_length, List.map_append, List.sum_append,
          List.map_cons, List.sum_cons] at ih ⊢
        omega
    have hsum_len : (encodeWordList (xs.flatMap (fun x =>
        decodeWordList (body.eval (pairWord ctx x))))).length ≤
        xs.length * PerElem.eval w.length := by
      rw [hflat_len]
      exact list_sum_le_mul _ _ _ hper_len
    have hmul : xs.length * PerElem.eval w.length ≤
        ((PolyBound.linear 1).mul PerElem).eval w.length := by
      have h1 : xs.length ≤ (PolyBound.linear 1).eval w.length := by
        simp only [PolyBound.linear, PolyBound.eval, pow_one, one_mul]; omega
      exact le_trans (Nat.mul_le_mul_right _ h1) ((PolyBound.linear 1).le_mul PerElem w.length)
    have hlin2 : 1 + w.length ≤ (PolyBound.linear 2).eval w.length := by
      simp only [PolyBound.linear, PolyBound.eval, pow_one]; omega
    have haT := ((PolyBound.linear 1).mul PerElem).le_add (PolyBound.linear 2) w.length
    simp only [WordProg.cost, WordProg.eval]
    change 1 + w.length +
        (xs.map (fun x =>
          body.cost (pairWord ctx x) + 4 * (body.eval (pairWord ctx x)).length + 2)).sum ≤
        (((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2)).eval w.length ∧
      (encodeWordList (xs.flatMap (fun x => decodeWordList (body.eval (pairWord ctx x))))).length ≤
        (((PolyBound.linear 1).mul PerElem).add (PolyBound.linear 2)).eval w.length
    omega
  | iter bound clamp init step ihb ihc ihi ihs =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Ti, hTi⟩ := ihi
    obtain ⟨Ts, hTs⟩ := ihs
    set ArgB := (((PolyBound.linear 2).add (Tb.scale 2)).add (Ti.add Tc)).add (PolyBound.const 4)
    set StepB := ((Ts.comp ArgB).add Tc).add (PolyBound.const 1)
    refine ⟨(((Tb.add Tc).add Ti).add (Tb.mul StepB)).add (PolyBound.const 2), fun w => ?_⟩
    have hb := hTb w
    have hc := hTc w
    have hi := hTi w
    have hiter_len : (iterEval step.eval w (clamp.eval w).length (bound.eval w).length
        (init.eval w)).length ≤ (clamp.eval w).length :=
      iterEval_length_le _ _ _ _ _
    have harg_le : 2 * w.length +
        (2 * (bound.eval w).length + max (init.eval w).length (clamp.eval w).length + 2) + 2 ≤
        ArgB.eval w.length := by
      have hlin : 2 * w.length ≤ (PolyBound.linear 2).eval w.length := by
        simp only [PolyBound.linear, PolyBound.eval, pow_one]; omega
      have hs2 := Tb.eval_scale 2 w.length
      have hmax : max (init.eval w).length (clamp.eval w).length ≤
          Ti.eval w.length + Tc.eval w.length := by
        omega
      have ha1 := (PolyBound.linear 2).le_add (Tb.scale 2) w.length
      have ha2 := Ti.le_add Tc w.length
      have ha3 := ((PolyBound.linear 2).add (Tb.scale 2)).le_add (Ti.add Tc) w.length
      have ha4 : (((PolyBound.linear 2).add (Tb.scale 2)).add (Ti.add Tc)).eval w.length +
          (PolyBound.const 4).eval w.length ≤ ArgB.eval w.length :=
        (((PolyBound.linear 2).add (Tb.scale 2)).add (Ti.add Tc)).le_add (PolyBound.const 4) w.length
      have hc4 : 4 ≤ (PolyBound.const 4).eval w.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hiter_cost := iterCost_le step.eval step.cost w (clamp.eval w).length Ts
      (fun z => (hTs z).1) (bound.eval w).length (init.eval w)
    have hts_arg : Ts.eval (2 * w.length +
        (2 * (bound.eval w).length + max (init.eval w).length (clamp.eval w).length + 2) + 2) ≤
        (Ts.comp ArgB).eval w.length :=
      le_trans (Ts.eval_mono harg_le) (Ts.le_comp ArgB w.length)
    have hstep_le : 1 + Ts.eval (2 * w.length +
        (2 * (bound.eval w).length + max (init.eval w).length (clamp.eval w).length + 2) + 2) +
        (clamp.eval w).length ≤ StepB.eval w.length := by
      have ha1 := (Ts.comp ArgB).le_add Tc w.length
      have ha2 : ((Ts.comp ArgB).add Tc).eval w.length + (PolyBound.const 1).eval w.length ≤
          StepB.eval w.length :=
        ((Ts.comp ArgB).add Tc).le_add (PolyBound.const 1) w.length
      have hc1 : 1 ≤ (PolyBound.const 1).eval w.length := by simp [PolyBound.const, PolyBound.eval]
      omega
    have hmul : (bound.eval w).length * (1 + Ts.eval (2 * w.length +
        (2 * (bound.eval w).length + max (init.eval w).length (clamp.eval w).length + 2) + 2) +
        (clamp.eval w).length) ≤ (Tb.mul StepB).eval w.length :=
      le_trans (Nat.mul_le_mul hb.2 hstep_le) (Tb.le_mul StepB w.length)
    have ha1 := Tb.le_add Tc w.length
    have ha2 := (Tb.add Tc).le_add Ti w.length
    have ha3 := ((Tb.add Tc).add Ti).le_add (Tb.mul StepB) w.length
    have ha4 := (((Tb.add Tc).add Ti).add (Tb.mul StepB)).le_add (PolyBound.const 2) w.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval w.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [WordProg.cost, WordProg.eval]
    omega

/-- Boolean negation combinator on `WordProg`. -/
def WordProg.notB (p : WordProg) : WordProg :=
  .ite p (.const [false]) (.const [true])

/-- `WordProg.notB` negates `accepts`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    p.notB.accepts w = !p.accepts w := by
  simp only [WordProg.notB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- Boolean conjunction combinator on `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg :=
  .ite p (.ite q (.const [true]) (.const [false])) (.const [false])

/-- Exact list output of `WordProg.andB`. -/
theorem WordProg.eval_andB (p q : WordProg) (w : Word) :
    (p.andB q).eval w = [p.accepts w && q.accepts w] := by
  simp only [WordProg.andB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- `WordProg.andB` computes pointwise Boolean conjunction. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  rw [WordProg.accepts, WordProg.eval_andB, wordToBool_singleton]

/-- Boolean disjunction combinator on `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg :=
  .ite p (.const [true]) (.ite q (.const [true]) (.const [false]))

/-- `WordProg.orB` computes pointwise Boolean disjunction. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  simp only [WordProg.orB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- Boolean implication combinator `p → q` on `WordProg`. -/
def WordProg.impB (p q : WordProg) : WordProg :=
  p.notB.orB q

/-- `WordProg.impB` computes Boolean implication. -/
@[simp] theorem WordProg.accepts_impB (p q : WordProg) (w : Word) :
    (p.impB q).accepts w = (!p.accepts w || q.accepts w) := by
  simp [WordProg.impB]

/-- Boolean equivalence `p ↔ q` on `WordProg`. -/
def WordProg.iffB (p q : WordProg) : WordProg :=
  (p.impB q).andB (q.impB p)

/-- `WordProg.iffB` tests equality of Boolean acceptance values. -/
@[simp] theorem WordProg.accepts_iffB (p q : WordProg) (w : Word) :
    (p.iffB q).accepts w = decide (p.accepts w = q.accepts w) := by
  simp only [WordProg.iffB, WordProg.accepts_andB, WordProg.accepts_impB]
  cases p.accepts w <;> cases q.accepts w <;> rfl

/-- Length comparison `(p w).length ≤ (q w).length` as a `WordProg`. -/
def WordProg.leLen (p q : WordProg) : WordProg :=
  (WordProg.lenLt q p).notB

/-- `WordProg.leLen` tests `(p.eval w).length ≤ (q.eval w).length`. -/
@[simp] theorem WordProg.accepts_leLen (p q : WordProg) (w : Word) :
    (p.leLen q).accepts w = decide ((p.eval w).length ≤ (q.eval w).length) := by
  rw [WordProg.leLen, WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
  by_cases h : (p.eval w).length ≤ (q.eval w).length
  · have hlt : ¬ (q.eval w).length < (p.eval w).length := by omega
    simp [h, hlt]
  · have hlt : (q.eval w).length < (p.eval w).length := by omega
    simp [h, hlt]

/-- Builds a `WordProg` computing `unary ((w.length + 1) ^ d)`. -/
def WordProg.powSuccLen : Nat → WordProg
  | 0 => .const [true]
  | d + 1 => .mulLen (.addLen .id (.const [true])) (powSuccLen d)

/-- `powSuccLen d` outputs `unary ((w.length + 1) ^ d)`. -/
theorem WordProg.eval_powSuccLen (d : Nat) (w : Word) :
    (powSuccLen d).eval w = unary ((w.length + 1) ^ d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [powSuccLen, WordProg.eval, ih, unary_length, List.length_singleton, pow_succ']

/-- Builds a `WordProg` computing `unary (B.eval w.length)` for any `B : PolyBound`. -/
def WordProg.polyProg (B : PolyBound) : WordProg :=
  .addLen (.mulLen (.const (unary B.c)) (powSuccLen B.d)) (.const (unary B.c))

/-- `polyProg B` outputs `unary (B.eval w.length)`. -/
@[simp] theorem WordProg.eval_polyProg (B : PolyBound) (w : Word) :
    (polyProg B).eval w = unary (B.eval w.length) := by
  simp only [polyProg, WordProg.eval, eval_powSuccLen, unary_length, PolyBound.eval]

/-- `WordProg` realizing `padTo (uProg w) (lenProg w).length`. -/
def WordProg.padToProg (uProg lenProg : WordProg) : WordProg :=
  .pair uProg (.subLen (.addLen lenProg lenProg) (.addLen uProg uProg))

/-- Exact semantics of `padToProg`. -/
@[simp] theorem WordProg.eval_padToProg (uProg lenProg : WordProg) (w : Word) :
    (padToProg uProg lenProg).eval w = padTo (uProg.eval w) (lenProg.eval w).length := by
  simp only [padToProg, WordProg.eval, padTo, unary_length]
  congr 2
  omega

/-- Auxiliary `WordProg` checking that every word in `decodeWordList (sndWord w)` has exact
length `(fstWord w).length`. -/
def WordProg.allLenEqProg : WordProg :=
  let step : WordProg :=
    let orig := WordProg.fst
    let kW := WordProg.comp .fst .snd
    let acc := WordProg.comp .snd .snd
    let elem := WordProg.nthList kW (.comp .snd orig)
    acc.andB (.eqW (.unaryLen elem) (.unaryLen (.comp .fst orig)))
  .iter (.lenList .snd) (.const [true]) (.const [true]) step

/-- Helper invariant for `WordProg.allLenEqProg`. -/
private theorem iterEval_allLenEq (mWord listW : Word) :
    ∀ (k : Nat) (acc : Bool),
      wordToBool (iterEval
        ((WordProg.comp .snd .snd).andB
          (.eqW (.unaryLen (.nthList (.comp .fst .snd) (.comp .snd .fst)))
            (.unaryLen (.comp .fst .fst)))).eval
        (pairWord mWord listW) 1 k [acc]) = true ↔
      (acc = true ∧ ∀ i < k, ((decodeWordList listW).getD i []).length = mWord.length) := by
  intro k
  induction k with
  | zero =>
    intro acc
    simp [iterEval]
  | succ k ih =>
    intro acc
    simp only [iterEval]
    set stepP := (WordProg.comp .snd .snd).andB
      (.eqW (.unaryLen (.nthList (.comp .fst .snd) (.comp .snd .fst)))
        (.unaryLen (.comp .fst .fst)))
    have hstep_val :
        stepP.eval (pairWord (pairWord mWord listW) (pairWord (unary k) [acc])) =
          [acc && decide (((decodeWordList listW).getD k []).length = mWord.length)] := by
      rw [WordProg.eval_andB]
      congr 2
      · simp [WordProg.accepts, WordProg.eval]
      · simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
          unary_length, wordToBool_singleton]
        by_cases h : ((decodeWordList listW).getD k []).length = mWord.length
        · rw [h]; simp
        · have hne : unary ((decodeWordList listW).getD k []).length ≠ unary mWord.length := by
            intro heq; exact h (by simpa using congrArg List.length heq)
          rw [decide_eq_false h, decide_eq_false hne]
    rw [hstep_val]
    simp only [List.take_succ_cons, List.take_zero]
    rw [ih]
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨ha, hk⟩, hall⟩
      refine ⟨ha, fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact hall i hlt
      · exact hk
    · rintro ⟨ha, hall⟩
      exact ⟨⟨ha, hall k (Nat.lt_succ_self k)⟩, fun i hi => hall i (Nat.lt_succ_of_lt hi)⟩

/-- Exact semantics of `WordProg.allLenEqProg`. -/
theorem WordProg.accepts_allLenEqProg (mWord listW : Word) :
    WordProg.allLenEqProg.accepts (pairWord mWord listW) = true ↔
      ∀ y ∈ decodeWordList listW, y.length = mWord.length := by
  have h0 : WordProg.allLenEqProg.accepts (pairWord mWord listW) =
      wordToBool (iterEval
        ((WordProg.comp .snd .snd).andB
          (.eqW (.unaryLen (.nthList (.comp .fst .snd) (.comp .snd .fst)))
            (.unaryLen (.comp .fst .fst)))).eval
        (pairWord mWord listW) 1 (decodeWordList listW).length [true]) := by
    simp [WordProg.allLenEqProg, WordProg.accepts, WordProg.eval]
  rw [h0, iterEval_allLenEq]
  simp only [true_and]
  constructor
  · intro h y hy
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
    have hi' := h i hi
    simpa [List.getD_eq_getElem?_getD, hi] using hi'
  · intro h i hi
    have hmem : (decodeWordList listW)[i]'hi ∈ decodeWordList listW := List.getElem_mem hi
    simpa [List.getD_eq_getElem?_getD, hi] using h _ hmem

/-! ## Section 3: Uniform Complexity Classes and Yap (1983) Collapse -/

/-- Deterministic polynomial time (`P`) via concrete clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ (M : WordProg) (T : PolyBound), Clocked M T ∧ ∀ x : Word, L x ↔ M.accepts x = true

/-- Nondeterministic polynomial time (`NP`) via concrete clocked `WordProg`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : WordProg) (tV pW : PolyBound), Clocked V tV ∧
    ∀ x : Word, L x ↔ ∃ w : Word, w.length ≤ pW.eval x.length ∧ V.accepts (pairWord x w) = true

/-- Complement nondeterministic polynomial time (`co-NP`). -/
def InCoNP (L : Lang) : Prop :=
  InNP (compLang L)

/-- Nondeterministic polynomial time with polynomial advice (`NP/poly`). -/
def InNPPoly (L : Lang) : Prop :=
  ∃ (V : WordProg) (tV pA pW : PolyBound) (adv : Nat → Word),
    Clocked V tV ∧
    (∀ n : Nat, (adv n).length ≤ pA.eval n) ∧
    ∀ x : Word, L x ↔
      ∃ w : Word, w.length ≤ pW.eval x.length ∧
        V.accepts (pairWord x (pairWord (adv x.length) w)) = true

mutual
  /-- Level `k` existential class `Σ_k^P` of the Polynomial Hierarchy. -/
  def InSigmaP : Nat → Lang → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (B : Lang) (p : PolyBound), InPiP k B ∧
          ∀ x : Word, L x ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ B (pairWord x y)

  /-- Level `k` universal class `Π_k^P` of the Polynomial Hierarchy. -/
  def InPiP : Nat → Lang → Prop
    | 0, L => InP L
    | k + 1, L =>
        ∃ (B : Lang) (p : PolyBound), InSigmaP k B ∧
          ∀ x : Word, L x ↔ ∀ y : Word, y.length ≤ p.eval x.length → B (pairWord x y)
end

/-- The Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Lang) : Prop :=
  ∃ k : Nat, InSigmaP k L

/-- Polynomial-time many-one (Karp) reduction `L₁ ≤_p L₂`. -/
def PolyReduces (L₁ L₂ : Lang) : Prop :=
  ∃ (f : WordProg) (T : PolyBound), Clocked f T ∧ ∀ x : Word, L₁ x ↔ L₂ (f.eval x)

/-- A language `L` is `NP`-hard if every `NP` language many-one reduces to `L`. -/
def NPHard (L : Lang) : Prop :=
  ∀ A : Lang, InNP A → PolyReduces A L

/-- A language `L` is `NP`-complete if it is in `NP` and `NP`-hard. -/
def NPComplete (L : Lang) : Prop :=
  InNP L ∧ NPHard L

/-- `PolyReduces` is reflexive. -/
theorem polyReduces_refl (L : Lang) : PolyReduces L L := by
  obtain ⟨T, hT⟩ := WordProg.id.exists_clock
  exact ⟨.id, T, hT, fun _ => Iff.rfl⟩

/-- `PolyReduces` is transitive. -/
theorem polyReduces_trans {L₁ L₂ L₃ : Lang}
    (h12 : PolyReduces L₁ L₂) (h23 : PolyReduces L₂ L₃) : PolyReduces L₁ L₃ := by
  obtain ⟨f, _, _, hf⟩ := h12
  obtain ⟨g, _, _, hg⟩ := h23
  obtain ⟨T, hT⟩ := (WordProg.comp g f).exists_clock
  exact ⟨.comp g f, T, hT, fun x => (hf x).trans (hg (f.eval x))⟩

/-- `PolyReduces` passes to complements. -/
theorem polyReduces_compLang {L₁ L₂ : Lang} (h : PolyReduces L₁ L₂) :
    PolyReduces (compLang L₁) (compLang L₂) := by
  obtain ⟨f, T, hT, hf⟩ := h
  exact ⟨f, T, hT, fun x => not_congr (hf x)⟩

/-- `InP` is closed under complement. -/
theorem inP_compLang {L : Lang} (hL : InP L) : InP (compLang L) := by
  obtain ⟨M, _, _, hM⟩ := hL
  obtain ⟨T, hT⟩ := M.notB.exists_clock
  refine ⟨M.notB, T, hT, fun x => ?_⟩
  simp only [compLang, WordProg.accepts_notB, hM x, Bool.not_eq_true', Bool.eq_false_iff]

/-- `InP` is closed under `WordProg` preimage. -/
theorem inP_preimage {L : Lang} (f : WordProg) (hL : InP L) :
    InP (fun x => L (f.eval x)) := by
  obtain ⟨M, _, _, hM⟩ := hL
  obtain ⟨T, hT⟩ := (WordProg.comp M f).exists_clock
  refine ⟨.comp M f, T, hT, fun x => ?_⟩
  simpa [WordProg.accepts, WordProg.eval] using hM (f.eval x)

/-- `InP` is closed under pointwise conjunction. -/
theorem inP_and {A B : Lang} (hA : InP A) (hB : InP B) :
    InP (fun x => A x ∧ B x) := by
  obtain ⟨Ma, _, _, hMa⟩ := hA
  obtain ⟨Mb, _, _, hMb⟩ := hB
  obtain ⟨T, hT⟩ := (Ma.andB Mb).exists_clock
  refine ⟨Ma.andB Mb, T, hT, fun x => ?_⟩
  simp [hMa x, hMb x]

/-- `InP` is closed under pointwise disjunction. -/
theorem inP_or {A B : Lang} (hA : InP A) (hB : InP B) :
    InP (fun x => A x ∨ B x) := by
  obtain ⟨Ma, _, _, hMa⟩ := hA
  obtain ⟨Mb, _, _, hMb⟩ := hB
  obtain ⟨T, hT⟩ := (Ma.orB Mb).exists_clock
  refine ⟨Ma.orB Mb, T, hT, fun x => ?_⟩
  simp [hMa x, hMb x]

/-- `InP` is closed under pointwise implication. -/
theorem inP_imp {A B : Lang} (hA : InP A) (hB : InP B) :
    InP (fun x => A x → B x) := by
  obtain ⟨Ma, _, _, hMa⟩ := hA
  obtain ⟨Mb, _, _, hMb⟩ := hB
  obtain ⟨T, hT⟩ := (Ma.impB Mb).exists_clock
  refine ⟨Ma.impB Mb, T, hT, fun x => ?_⟩
  simp only [WordProg.accepts_impB, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
    hMa x, hMb x]
  tauto

/-- Extensional invariance of `InP`. -/
theorem inP_congr {A B : Lang} (h : ∀ x, A x ↔ B x) (hA : InP A) : InP B := by
  obtain ⟨M, T, hT, hM⟩ := hA
  exact ⟨M, T, hT, fun x => (h x).symm.trans (hM x)⟩

/-- `Σ_0^P` coincides with `P`. -/
theorem inSigmaP_zero_iff_inP (L : Lang) : InSigmaP 0 L ↔ InP L := Iff.rfl

/-- `Π_0^P` coincides with `P`. -/
theorem inPiP_zero_iff_inP (L : Lang) : InPiP 0 L ↔ InP L := Iff.rfl

/-- `Σ_1^P` coincides with `NP`. -/
theorem inSigmaP_one_iff_inNP (L : Lang) : InSigmaP 1 L ↔ InNP L := by
  constructor
  · rintro ⟨B, p, hB, hiff⟩
    obtain ⟨V, tV, hTV, hV⟩ := hB
    refine ⟨V, tV, p, hTV, fun x => (hiff x).trans ?_⟩
    constructor
    · rintro ⟨w, hw, hBw⟩; exact ⟨w, hw, (hV _).mp hBw⟩
    · rintro ⟨w, hw, hVw⟩; exact ⟨w, hw, (hV _).mpr hVw⟩
  · rintro ⟨V, tV, p, hTV, hiff⟩
    exact ⟨fun z => V.accepts z = true, p, ⟨V, tV, hTV, fun _ => Iff.rfl⟩, hiff⟩

/-- Universal quantifier characterization of `co-NP`. -/
theorem inCoNP_iff_forall (L : Lang) :
    InCoNP L ↔ ∃ (V : WordProg) (tV pW : PolyBound), Clocked V tV ∧
      ∀ x : Word, L x ↔ ∀ w : Word, w.length ≤ pW.eval x.length → V.accepts (pairWord x w) = true := by
  constructor
  · rintro ⟨V, _, pW, _, hV⟩
    obtain ⟨t', ht'⟩ := V.notB.exists_clock
    refine ⟨V.notB, t', pW, ht', fun x => ?_⟩
    have hx := hV x
    simp only [compLang] at hx
    constructor
    · intro hLx w hw
      simp only [WordProg.accepts_notB, Bool.not_eq_true', Bool.eq_false_iff]
      intro hacc
      exact hx.mpr ⟨w, hw, hacc⟩ hLx
    · intro hall
      by_contra hnL
      obtain ⟨w, hw, hacc⟩ := hx.mp hnL
      have hnot := hall w hw
      simp only [WordProg.accepts_notB, hacc] at hnot
      cases hnot
  · rintro ⟨V, _, pW, _, hV⟩
    obtain ⟨t', ht'⟩ := V.notB.exists_clock
    refine ⟨V.notB, t', pW, ht', fun x => ?_⟩
    have hx := hV x
    simp only [compLang]
    constructor
    · intro hnL
      by_contra hno
      push Not at hno
      apply hnL
      apply hx.mpr
      intro w hw
      have := hno w hw
      simp only [WordProg.accepts_notB] at this
      cases h : V.accepts (pairWord x w)
      · exact False.elim (by simp [h] at this)
      · rfl
    · rintro ⟨w, hw, hacc⟩ hLx
      have ht := hx.mp hLx w hw
      simp only [WordProg.accepts_notB, ht] at hacc
      cases hacc

/-- `Π_1^P` coincides with `co-NP`. -/
theorem inPiP_one_iff_inCoNP (L : Lang) : InPiP 1 L ↔ InCoNP L := by
  rw [inCoNP_iff_forall]
  constructor
  · rintro ⟨B, p, hB, hiff⟩
    obtain ⟨V, tV, hTV, hV⟩ := hB
    exact ⟨V, tV, p, hTV, fun x => (hiff x).trans
      ⟨fun h w hw => (hV _).mp (h w hw), fun h w hw => (hV _).mpr (h w hw)⟩⟩
  · rintro ⟨V, tV, p, hTV, hiff⟩
    exact ⟨fun z => V.accepts z = true, p, ⟨V, tV, hTV, fun _ => Iff.rfl⟩, hiff⟩

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨M, _, _, hM⟩ := hL
  obtain ⟨T, hT⟩ := (WordProg.comp M .fst).exists_clock
  refine ⟨.comp M .fst, T, PolyBound.const 0, hT, fun x => ?_⟩
  constructor
  · intro hLx
    exact ⟨[], by simp [PolyBound.const, PolyBound.eval], by
      simpa [WordProg.accepts, WordProg.eval] using (hM x).mp hLx⟩
  · rintro ⟨_, _, hacc⟩
    exact (hM x).mpr (by simpa [WordProg.accepts, WordProg.eval] using hacc)

/-- `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compLang hL)

/-- `NP/poly` is closed downward under polynomial-time many-one reductions via cumulative advice. -/
theorem inNPPoly_of_polyReduces {L₁ L₂ : Lang}
    (hred : PolyReduces L₁ L₂) (hL₂ : InNPPoly L₂) : InNPPoly L₁ := by
  obtain ⟨f, Tf, hTf, hf⟩ := hred
  obtain ⟨V, _, pA, pW, adv, _, hadv, hV⟩ := hL₂
  let cumAdv : Nat → Word := fun n =>
    encodeWordList ((List.range (Tf.eval n + 1)).map adv)
  let pA' : PolyBound := ((Tf.add (PolyBound.const 1)).mul
    (((pA.comp Tf).scale 2).add (PolyBound.const 2)))
  let pW' : PolyBound := pW.comp Tf
  let fx : WordProg := .comp f .fst
  let advSel : WordProg := .nthList (.unaryLen fx) (.comp .fst .snd)
  let wSel : WordProg := .comp .snd .snd
  let V' : WordProg :=
    (wSel.leLen (.comp (WordProg.polyProg pW) fx)).andB
      (.comp V (.pair fx (.pair advSel wSel)))
  obtain ⟨tV', htV'⟩ := V'.exists_clock
  refine ⟨V', tV', pA', pW', cumAdv, htV', ?_, ?_⟩
  · intro n
    dsimp only [cumAdv]
    rw [encodeWordList_length, List.map_map]
    have hsum : ((List.range (Tf.eval n + 1)).map
          ((fun x : Word => 2 * x.length + 2) ∘ adv)).sum ≤
        (List.range (Tf.eval n + 1)).length * (2 * (pA.comp Tf).eval n + 2) := by
      apply list_sum_le_mul
      intro k hk
      have hlt : k < Tf.eval n + 1 := List.mem_range.mp hk
      have hle : k ≤ Tf.eval n := Nat.le_of_lt_succ hlt
      have ha : (adv k).length ≤ (pA.comp Tf).eval n :=
        le_trans (hadv k) (le_trans (pA.eval_mono hle) (pA.le_comp Tf n))
      simp only [Function.comp_apply]
      omega
    rw [List.length_range] at hsum
    have h1 : Tf.eval n + 1 ≤ (Tf.add (PolyBound.const 1)).eval n := by
      have := Tf.le_add (PolyBound.const 1) n
      have hc : 1 ≤ (PolyBound.const 1).eval n := by simp [PolyBound.const, PolyBound.eval]
      omega
    have h2 : 2 * (pA.comp Tf).eval n + 2 ≤
        (((pA.comp Tf).scale 2).add (PolyBound.const 2)).eval n := by
      have hs := (pA.comp Tf).eval_scale 2 n
      have ha := ((pA.comp Tf).scale 2).le_add (PolyBound.const 2) n
      have hc : 2 ≤ (PolyBound.const 2).eval n := by simp [PolyBound.const, PolyBound.eval]
      omega
    exact le_trans hsum (le_trans (Nat.mul_le_mul h1 h2) (PolyBound.le_mul _ _ n))
  · intro x
    rw [hf x, hV (f.eval x)]
    have hflen : (f.eval x).length ≤ Tf.eval x.length := (hTf x).2
    have hnth : (decodeWordList (cumAdv x.length)).getD (f.eval x).length [] =
        adv (f.eval x).length := by
      dsimp only [cumAdv]
      rw [decodeWordList_encodeWordList]
      have hlt : (f.eval x).length < Tf.eval x.length + 1 := Nat.lt_succ_of_le hflen
      simp [List.getD_eq_getElem?_getD, hlt]
    constructor
    · rintro ⟨w, hw, hacc⟩
      have hw' : w.length ≤ pW'.eval x.length :=
        le_trans hw (le_trans (pW.eval_mono hflen) (pW.le_comp Tf x.length))
      refine ⟨w, hw', ?_⟩
      dsimp only [V']
      rw [WordProg.accepts_andB, WordProg.accepts_leLen]
      simp only [fx, advSel, wSel, WordProg.accepts, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, unary_length, WordProg.eval_polyProg, hnth]
      simp only [WordProg.accepts] at hacc
      simp [hw, hacc]
    · rintro ⟨w, _, hacc⟩
      dsimp only [V'] at hacc
      rw [WordProg.accepts_andB, WordProg.accepts_leLen] at hacc
      simp only [fx, advSel, wSel, WordProg.accepts, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, unary_length, WordProg.eval_polyProg, hnth, Bool.and_eq_true,
        decide_eq_true_eq] at hacc
      exact ⟨w, hacc.1, hacc.2⟩

/-- Extensional invariance of `InSigmaP` and `InPiP`. -/
theorem ph_congr : ∀ (k : Nat) (A B : Lang), (∀ x, A x ↔ B x) →
    (InSigmaP k A → InSigmaP k B) ∧ (InPiP k A → InPiP k B)
  | 0, A, B, h => ⟨inP_congr h, inP_congr h⟩
  | k + 1, A, B, h => by
    constructor
    · rintro ⟨C, p, hC, hiff⟩
      exact ⟨C, p, hC, fun x => (h x).symm.trans (hiff x)⟩
    · rintro ⟨C, p, hC, hiff⟩
      exact ⟨C, p, hC, fun x => (h x).symm.trans (hiff x)⟩

/-- Mutual complement duality between `Σ_k^P` and `Π_k^P`. -/
theorem ph_compLang_duality : ∀ (k : Nat) (L : Lang),
    (InSigmaP k (compLang L) ↔ InPiP k L) ∧ (InPiP k (compLang L) ↔ InSigmaP k L) := by
  intro k
  induction k with
  | zero =>
    intro L
    have h1 : InP (compLang L) ↔ InP L :=
      ⟨fun h => inP_congr (compLang_compLang L) (inP_compLang h), inP_compLang⟩
    exact ⟨h1, h1⟩
  | succ k ih =>
    intro L
    constructor
    · constructor
      · rintro ⟨B, p, hB, hiff⟩
        refine ⟨compLang B, p, (ih B).1.mpr hB, fun x => ?_⟩
        have hx := hiff x
        simp only [compLang] at hx ⊢
        constructor
        · intro hLx y hy hBy
          exact hx.mpr ⟨y, hy, hBy⟩ hLx
        · intro hall
          by_contra hnL
          obtain ⟨y, hy, hBy⟩ := hx.mp hnL
          exact hall y hy hBy
      · rintro ⟨B, p, hB, hiff⟩
        refine ⟨compLang B, p, (ih B).2.mpr hB, fun x => ?_⟩
        have hx := hiff x
        simp only [compLang] at hx ⊢
        constructor
        · intro hnL
          by_contra hno
          push Not at hno
          exact hnL (hx.mpr (fun y hy => hno y hy))
        · rintro ⟨y, hy, hnBy⟩ hLx
          exact hnBy (hx.mp hLx y hy)
    · constructor
      · rintro ⟨B, p, hB, hiff⟩
        refine ⟨compLang B, p, (ih B).2.mpr hB, fun x => ?_⟩
        have hx := hiff x
        simp only [compLang] at hx ⊢
        constructor
        · intro hLx
          by_contra hno
          push Not at hno
          exact hx.mpr (fun y hy => hno y hy) hLx
        · rintro ⟨y, hy, hnBy⟩
          by_contra hnL
          exact hnBy (hx.mp hnL y hy)
      · rintro ⟨B, p, hB, hiff⟩
        refine ⟨compLang B, p, (ih B).1.mpr hB, fun x => ?_⟩
        have hx := hiff x
        simp only [compLang] at hx ⊢
        constructor
        · intro hnL y hy hBy
          exact hnL (hx.mpr ⟨y, hy, hBy⟩)
        · intro hall hLx
          obtain ⟨y, hy, hBy⟩ := hx.mp hLx
          exact hall y hy hBy

/-- `Σ_k^P` of the complement equals `Π_k^P`. -/
theorem inSigmaP_compLang_iff_inPiP (k : Nat) (L : Lang) :
    InSigmaP k (compLang L) ↔ InPiP k L :=
  (ph_compLang_duality k L).1

/-- `Π_k^P` of the complement equals `Σ_k^P`. -/
theorem inPiP_compLang_iff_inSigmaP (k : Nat) (L : Lang) :
    InPiP k (compLang L) ↔ InSigmaP k L :=
  (ph_compLang_duality k L).2

/-- Combining any `Σ_k^P` or `Π_k^P` language with an `InP` guard via conjunction or implication. -/
theorem ph_combine_inP : ∀ (k : Nat) (A B : Lang), InP A →
    (InSigmaP k B → InSigmaP k (fun x => A x ∧ B x)) ∧
    (InPiP k B → InPiP k (fun x => A x ∧ B x)) ∧
    (InSigmaP k B → InSigmaP k (fun x => A x → B x)) ∧
    (InPiP k B → InPiP k (fun x => A x → B x)) := by
  intro k
  induction k with
  | zero =>
    intro A B hA
    exact ⟨inP_and hA, inP_and hA, inP_imp hA, inP_imp hA⟩
  | succ k ih =>
    intro A B hA
    have hAfst : InP (fun z => A (fstWord z)) := inP_preimage .fst hA
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro ⟨C, p, hC, hiff⟩
      refine ⟨fun z => A (fstWord z) ∧ C z, p, (ih _ C hAfst).2.1 hC, fun x => ?_⟩
      dsimp only
      rw [hiff x]
      constructor
      · rintro ⟨hAx, y, hy, hCy⟩; exact ⟨y, hy, by simpa using hAx, hCy⟩
      · rintro ⟨y, hy, hAx, hCy⟩; exact ⟨by simpa using hAx, y, hy, hCy⟩
    · rintro ⟨C, p, hC, hiff⟩
      refine ⟨fun z => A (fstWord z) ∧ C z, p, (ih _ C hAfst).1 hC, fun x => ?_⟩
      dsimp only
      rw [hiff x]
      constructor
      · rintro ⟨hAx, hall⟩ y hy; exact ⟨by simpa using hAx, hall y hy⟩
      · intro hall
        have h0 := hall [] (Nat.zero_le _)
        exact ⟨by simpa using h0.1, fun y hy => (hall y hy).2⟩
    · rintro ⟨C, p, hC, hiff⟩
      refine ⟨fun z => A (fstWord z) → C z, p, (ih _ C hAfst).2.2.2 hC, fun x => ?_⟩
      dsimp only
      rw [hiff x]
      constructor
      · intro himp
        by_cases hAx : A x
        · obtain ⟨y, hy, hCy⟩ := himp hAx
          exact ⟨y, hy, fun _ => hCy⟩
        · exact ⟨[], Nat.zero_le _, fun h => False.elim (hAx (by simpa using h))⟩
      · rintro ⟨y, hy, himp⟩ hAx
        exact ⟨y, hy, himp (by simpa using hAx)⟩
    · rintro ⟨C, p, hC, hiff⟩
      refine ⟨fun z => A (fstWord z) → C z, p, (ih _ C hAfst).2.2.1 hC, fun x => ?_⟩
      dsimp only
      rw [hiff x]
      constructor
      · intro himp y hy hAx; exact himp (by simpa using hAx) y hy
      · intro hall hAx y hy; exact hall y hy (by simpa using hAx)

/-- Both `Σ_k^P` and `Π_k^P` are closed under `WordProg` preimages. -/
theorem ph_preimage : ∀ (k : Nat) (L : Lang) (f : WordProg),
    (InSigmaP k L → InSigmaP k (fun x => L (f.eval x))) ∧
    (InPiP k L → InPiP k (fun x => L (f.eval x))) := by
  intro k
  induction k with
  | zero =>
    intro L f
    exact ⟨inP_preimage f, inP_preimage f⟩
  | succ k ih =>
    intro L f
    obtain ⟨Tf, hTf⟩ := f.exists_clock
    let liftF : WordProg := .pair (.comp f .fst) .snd
    constructor
    · rintro ⟨B, p, hB, hiff⟩
      let guardP : WordProg := WordProg.snd.leLen (.comp (WordProg.polyProg p) (.comp f .fst))
      obtain ⟨Tg, hTg⟩ := guardP.exists_clock
      have hG : InP (fun z => (sndWord z).length ≤ p.eval (f.eval (fstWord z)).length) := by
        refine ⟨guardP, Tg, hTg, fun z => ?_⟩
        simp [guardP, WordProg.eval]
      have hB' : InPiP k (fun z => B (liftF.eval z)) := (ih B liftF).2 hB
      have hComb := (ph_combine_inP k _ _ hG).2.1 hB'
      refine ⟨_, p.comp Tf, hComb, fun x => ?_⟩
      dsimp only
      rw [hiff (f.eval x)]
      constructor
      · rintro ⟨y, hy, hBy⟩
        have hy' : y.length ≤ (p.comp Tf).eval x.length :=
          le_trans hy (le_trans (p.eval_mono (hTf x).2) (p.le_comp Tf x.length))
        exact ⟨y, hy', by simpa [liftF, WordProg.eval] using And.intro hy hBy⟩
      · rintro ⟨y, _, hy, hBy⟩
        simp only [fstWord_pairWord, sndWord_pairWord, liftF, WordProg.eval] at hy hBy
        exact ⟨y, hy, hBy⟩
    · rintro ⟨B, p, hB, hiff⟩
      let guardP : WordProg := WordProg.snd.leLen (.comp (WordProg.polyProg p) (.comp f .fst))
      obtain ⟨Tg, hTg⟩ := guardP.exists_clock
      have hG : InP (fun z => (sndWord z).length ≤ p.eval (f.eval (fstWord z)).length) := by
        refine ⟨guardP, Tg, hTg, fun z => ?_⟩
        simp [guardP, WordProg.eval]
      have hB' : InSigmaP k (fun z => B (liftF.eval z)) := (ih B liftF).1 hB
      have hComb := (ph_combine_inP k _ _ hG).2.2.1 hB'
      refine ⟨_, p.comp Tf, hComb, fun x => ?_⟩
      dsimp only
      rw [hiff (f.eval x)]
      constructor
      · intro hall y _ hy
        simp only [fstWord_pairWord, sndWord_pairWord, liftF, WordProg.eval] at hy ⊢
        exact hall y hy
      · intro hall y hy
        have hy' : y.length ≤ (p.comp Tf).eval x.length :=
          le_trans hy (le_trans (p.eval_mono (hTf x).2) (p.le_comp Tf x.length))
        have := hall y hy' (by simpa using hy)
        simpa [liftF, WordProg.eval] using this

/-- `Π_k^P ⊆ Σ_{k+1}^P`. -/
theorem inPiP_subset_inSigmaP_succ (k : Nat) {L : Lang} (hL : InPiP k L) :
    InSigmaP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 0, (ph_preimage k L .fst).2 hL, fun x => ?_⟩
  constructor
  · intro hLx; exact ⟨[], Nat.zero_le _, by simpa using hLx⟩
  · rintro ⟨_, _, h⟩; simpa using h

/-- `Σ_k^P ⊆ Π_{k+1}^P`. -/
theorem inSigmaP_subset_inPiP_succ (k : Nat) {L : Lang} (hL : InSigmaP k L) :
    InPiP (k + 1) L := by
  refine ⟨fun z => L (fstWord z), PolyBound.const 0, (ph_preimage k L .fst).1 hL, fun x => ?_⟩
  constructor
  · intro hLx _ _; simpa using hLx
  · intro hall; simpa using hall [] (Nat.zero_le _)

/-- Level monotonicity of `Σ_k^P` and `Π_k^P`. -/
theorem ph_step_mono : ∀ (k : Nat) (L : Lang),
    (InSigmaP k L → InSigmaP (k + 1) L) ∧ (InPiP k L → InPiP (k + 1) L) := by
  intro k
  induction k with
  | zero =>
    intro L
    exact ⟨fun h => (inSigmaP_one_iff_inNP L).mpr (inP_subset_inNP h),
      fun h => (inPiP_one_iff_inCoNP L).mpr (inP_subset_inCoNP h)⟩
  | succ k ih =>
    intro L
    constructor
    · rintro ⟨B, p, hB, hiff⟩
      exact ⟨B, p, (ih B).2 hB, hiff⟩
    · rintro ⟨B, p, hB, hiff⟩
      exact ⟨B, p, (ih B).1 hB, hiff⟩

/-- `InSigmaP` is monotone in level `k`. -/
theorem inSigmaP_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {L : Lang} (hL : InSigmaP k₁ L) :
    InSigmaP k₂ L := by
  induction hk with
  | refl => exact hL
  | step _ ih => exact (ph_step_mono _ L).1 ih

/-- `InPiP` is monotone in level `k`. -/
theorem inPiP_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) {L : Lang} (hL : InPiP k₁ L) :
    InPiP k₂ L := by
  induction hk with
  | refl => exact hL
  | step _ ih => exact (ph_step_mono _ L).2 ih

/-- Merging two adjacent polynomial-bounded existential quantifiers at level `k ≥ 1`. -/
theorem inSigmaP_exists_merge {k : Nat} (hk : 1 ≤ k) {L L' : Lang} {p : PolyBound}
    (hL' : InSigmaP k L')
    (hL : ∀ x : Word, L x ↔ ∃ y : Word, y.length ≤ p.eval x.length ∧ L' (pairWord x y)) :
    InSigmaP k L := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  obtain ⟨B, q, hB, hiff⟩ := hL'
  let pXY : PolyBound := ((PolyBound.linear 2).add p).add (PolyBound.const 2)
  let qY : PolyBound := q.comp pXY
  let pW : PolyBound := ((p.scale 2).add qY).add (PolyBound.const 2)
  let unpack : WordProg :=
    .pair (.pair .fst (.comp .fst .snd)) (.comp .snd .snd)
  let g1 : WordProg := (WordProg.comp .fst .snd).leLen (.comp (WordProg.polyProg p) .fst)
  let g2 : WordProg :=
    (WordProg.comp .snd .snd).leLen (.comp (WordProg.polyProg q) (.pair .fst (.comp .fst .snd)))
  obtain ⟨Tg, hTg⟩ := (g1.andB g2).exists_clock
  have hGuard : InP (fun z =>
      (fstWord (sndWord z)).length ≤ p.eval (fstWord z).length ∧
      (sndWord (sndWord z)).length ≤ q.eval (pairWord (fstWord z) (fstWord (sndWord z))).length) := by
    refine ⟨g1.andB g2, Tg, hTg, fun z => ?_⟩
    simp [g1, g2, WordProg.eval]
  have hB' : InPiP k' (fun z => B (unpack.eval z)) := (ph_preimage k' B unpack).2 hB
  have hComb := (ph_combine_inP k' _ _ hGuard).2.1 hB'
  refine ⟨_, pW, hComb, fun x => ?_⟩
  rw [hL x]
  constructor
  · rintro ⟨y, hy, hL'xy⟩
    obtain ⟨z, hz, hBz⟩ := (hiff (pairWord x y)).mp hL'xy
    have hxy : (pairWord x y).length ≤ pXY.eval x.length := by
      have hlin : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have ha1 := (PolyBound.linear 2).le_add p x.length
      have ha2 := ((PolyBound.linear 2).add p).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      simp only [pairWord_length, pXY]
      omega
    have hz' : z.length ≤ qY.eval x.length :=
      le_trans hz (le_trans (q.eval_mono hxy) (q.le_comp pXY x.length))
    have hw : (pairWord y z).length ≤ pW.eval x.length := by
      have hs2 := p.eval_scale 2 x.length
      have ha1 := (p.scale 2).le_add qY x.length
      have ha2 := ((p.scale 2).add qY).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      simp only [pairWord_length, pW]
      omega
    exact ⟨pairWord y z, hw, ⟨by simpa using hy, by simpa using hz⟩,
      by simpa [unpack, WordProg.eval] using hBz⟩
  · rintro ⟨w, _, ⟨hy, hz⟩, hBw⟩
    simp only [fstWord_pairWord, sndWord_pairWord, unpack, WordProg.eval] at hy hz hBw
    exact ⟨fstWord w, hy, (hiff _).mpr ⟨sndWord w, hz, hBw⟩⟩

/-- Upward PH collapse propagation: if `Π_k^P ⊆ Σ_k^P` for some `k ≥ 1`, then `PH = Σ_k^P = Π_k^P`. -/
theorem ph_collapse_from_level {k : Nat} (hk : 1 ≤ k)
    (hEq : ∀ L : Lang, InPiP k L → InSigmaP k L) :
    (∀ L : Lang, InPH L ↔ InSigmaP k L) ∧ (∀ L : Lang, InSigmaP k L ↔ InPiP k L) := by
  have hSym : ∀ L : Lang, InSigmaP k L ↔ InPiP k L := by
    intro L
    refine ⟨fun hS => ?_, hEq L⟩
    have hP : InPiP k (compLang L) := (inPiP_compLang_iff_inSigmaP k L).mpr hS
    exact (inSigmaP_compLang_iff_inPiP k L).mp (hEq (compLang L) hP)
  have hStep : ∀ L : Lang, InSigmaP (k + 1) L → InSigmaP k L := by
    rintro L ⟨B, p, hB, hiff⟩
    exact inSigmaP_exists_merge hk (hEq B hB) hiff
  have hAll : ∀ j : Nat, ∀ L : Lang, InSigmaP j L → InSigmaP k L := by
    intro j
    induction j with
    | zero => intro L hL; exact inSigmaP_mono (Nat.zero_le k) hL
    | succ j ih =>
      intro L hL
      by_cases hjk : j + 1 ≤ k
      · exact inSigmaP_mono hjk hL
      · obtain ⟨B, p, hB, hiff⟩ := hL
        have hBc : InSigmaP j (compLang B) := (inSigmaP_compLang_iff_inPiP j B).mpr hB
        have hBk : InSigmaP k (compLang B) := ih (compLang B) hBc
        have hBpi : InPiP k B := (inSigmaP_compLang_iff_inPiP k B).mp hBk
        exact hStep L ⟨B, p, hBpi, hiff⟩
  refine ⟨fun L => ⟨fun ⟨j, hj⟩ => hAll j L hj, fun h => ⟨k, h⟩⟩, hSym⟩

/-- Self-contained Yap (1983) collapse theorem: if `co-NP ⊆ NP/poly`, then the Polynomial Hierarchy
collapses to its third level (`PH = Σ_3^P = Π_3^P`). -/
theorem dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3
    (hCollapse : ∀ L : Lang, InCoNP L → InNPPoly L) :
    (∀ L : Lang, InPH L ↔ InSigmaP 3 L) ∧ (∀ L : Lang, InSigmaP 3 L ↔ InPiP 3 L) := by
  apply ph_collapse_from_level (k := 3) (by omega)
  intro L hPi3
  obtain ⟨B₂, p₁, hB₂, hL⟩ := hPi3
  obtain ⟨B₁, p₂, hB₁, hB₂_iff⟩ := hB₂
  obtain ⟨R, p₃, hR, hB₁_iff⟩ := hB₁
  -- Build uniform polynomial upper bounds in `n = |x|`.
  let qX1 : PolyBound := ((PolyBound.linear 2).add p₁).add (PolyBound.const 2)
  let p₂X : PolyBound := p₂.comp qX1
  let q12 : PolyBound := ((p₁.scale 2).add p₂X).add (PolyBound.const 2)
  let nPad : PolyBound := ((PolyBound.linear 2).add (q12.scale 2)).add (PolyBound.const 4)
  let qX12 : PolyBound := ((qX1.scale 2).add p₂X).add (PolyBound.const 2)
  let p₃X : PolyBound := p₃.comp qX12
  -- Define padded co-NP subproblem `A_pad` depending only on `(x, y₁, y₂)` inside a fixed-length slot.
  let unpackA : WordProg :=
    .pair (.pair .fst (.comp .fst (.comp .fst .snd))) (.comp .snd (.comp .fst .snd))
  let A_pad : Lang := fun u => B₁ (unpackA.eval u)
  have hA_coNP : InCoNP A_pad :=
    (inPiP_one_iff_inCoNP A_pad).mp ((ph_preimage 1 B₁ unpackA).2 ⟨R, p₃, hR, hB₁_iff⟩)
  obtain ⟨V, _, pAdv, pWit, adv, _, hadv, hV⟩ := hCollapse A_pad hA_coNP
  let pAdvX : PolyBound := pAdv.comp nPad
  let pWitX : PolyBound := pWit.comp nPad
  -- Uniform length bounds for the middle `∀ z` block and inner `∃ v` block.
  let b3 : PolyBound := ((pWitX.scale 2).add p₃X).add (PolyBound.const 2)
  let b2 : PolyBound := ((p₂X.scale 2).add b3).add (PolyBound.const 2)
  let b1 : PolyBound := ((p₁.scale 2).add b2).add (PolyBound.const 2)
  let pZ : PolyBound := ((p₁.scale 2).add b1).add (PolyBound.const 2)
  let pV : PolyBound := ((p₂X.scale 2).add pWitX).add (PolyBound.const 2)
  -- Helper projections from `u = pairWord (pairWord (pairWord x a) z) v`.
  let xP : WordProg := .comp .fst (.comp .fst .fst)
  let aP : WordProg := .comp .snd (.comp .fst .fst)
  let zP : WordProg := .comp .snd .fst
  let vP : WordProg := .snd
  let y1P : WordProg := .comp .fst zP
  let y1'P : WordProg := .comp .fst (.comp .snd zP)
  let y2'P : WordProg := .comp .fst (.comp .snd (.comp .snd zP))
  let w'P : WordProg := .comp .fst (.comp .snd (.comp .snd (.comp .snd zP)))
  let y3'P : WordProg := .comp .snd (.comp .snd (.comp .snd (.comp .snd zP)))
  let y2P : WordProg := .comp .fst vP
  let wP : WordProg := .comp .snd vP
  let q12P : WordProg := .comp (WordProg.polyProg q12) xP
  let pad'P : WordProg := .pair xP (WordProg.padToProg (.pair y1'P y2'P) q12P)
  let padP : WordProg := .pair xP (WordProg.padToProg (.pair y1P y2P) q12P)
  -- Soundness condition (in P).
  let sPremP : WordProg :=
    (((y1'P.leLen (.comp (WordProg.polyProg p₁) xP)).andB
      (y2'P.leLen (.comp (WordProg.polyProg p₂X) xP))).andB
      ((w'P.leLen (.comp (WordProg.polyProg pWit) pad'P)).andB
        (y3'P.leLen (.comp (WordProg.polyProg p₃) (.pair (.pair xP y1'P) y2'P))))).andB
      (.comp V (.pair pad'P (.pair aP w'P)))
  let sConclProg : WordProg := .pair (.pair (.pair xP y1'P) y2'P) y3'P
  have hSoundP : InP (fun u => sPremP.accepts u = true → R (sConclProg.eval u)) := by
    obtain ⟨Ts, hTs⟩ := sPremP.exists_clock
    exact inP_imp ⟨sPremP, Ts, hTs, fun _ => Iff.rfl⟩ (inP_preimage sConclProg hR)
  -- Completeness condition (in P).
  let cPremP : WordProg := y1P.leLen (.comp (WordProg.polyProg p₁) xP)
  let cConclP : WordProg :=
    ((y2P.leLen (.comp (WordProg.polyProg p₂) (.pair xP y1P))).andB
      (wP.leLen (.comp (WordProg.polyProg pWit) padP))).andB
      (.comp V (.pair padP (.pair aP wP)))
  have hComplP : InP (fun u => cPremP.accepts u = true → cConclP.accepts u = true) := by
    obtain ⟨Tc1, hTc1⟩ := cPremP.exists_clock
    obtain ⟨Tc2, hTc2⟩ := cConclP.exists_clock
    exact inP_imp ⟨cPremP, Tc1, hTc1, fun _ => Iff.rfl⟩ ⟨cConclP, Tc2, hTc2, fun _ => Iff.rfl⟩
  let Check : Lang := fun u =>
    (sPremP.accepts u = true → R (sConclProg.eval u)) ∧
    (cPremP.accepts u = true → cConclP.accepts u = true)
  have hCheckP : InP Check := inP_and hSoundP hComplP
  -- Construct `Σ_1^P`, `Π_2^P`, `Σ_3^P` directly.
  let L1 : Lang := fun zU =>
    ∃ v : Word, v.length ≤ pV.eval zU.length ∧ Check (pairWord zU v)
  have hL1 : InSigmaP 1 L1 := ⟨Check, pV, hCheckP, fun _ => Iff.rfl⟩
  let L2 : Lang := fun aU =>
    ∀ z : Word, z.length ≤ pZ.eval aU.length → L1 (pairWord aU z)
  have hL2 : InPiP 2 L2 := ⟨L1, pZ, hL1, fun _ => Iff.rfl⟩
  refine ⟨L2, pAdvX, hL2, fun x => ?_⟩
  -- Arithmetic helper inequalities for fixed `x`.
  have hqX1 : ∀ y₁ : Word, y₁.length ≤ p₁.eval x.length →
      (pairWord x y₁).length ≤ qX1.eval x.length := by
    intro y₁ hy₁
    have hlin : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have ha1 := (PolyBound.linear 2).le_add p₁ x.length
    have ha2 := ((PolyBound.linear 2).add p₁).le_add (PolyBound.const 2) x.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length, qX1]; omega
  have hp2_le : ∀ y₁ : Word, y₁.length ≤ p₁.eval x.length →
      p₂.eval (pairWord x y₁).length ≤ p₂X.eval x.length := fun y₁ hy₁ =>
    le_trans (p₂.eval_mono (hqX1 y₁ hy₁)) (p₂.le_comp qX1 x.length)
  have hq12_le : ∀ y₁ y₂ : Word, y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂X.eval x.length →
      (pairWord y₁ y₂).length ≤ q12.eval x.length := by
    intro y₁ y₂ hy₁ hy₂
    have hs2 := p₁.eval_scale 2 x.length
    have ha1 := (p₁.scale 2).le_add p₂X x.length
    have ha2 := ((p₁.scale 2).add p₂X).le_add (PolyBound.const 2) x.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length, q12]; omega
  let N := 2 * x.length + (2 * q12.eval x.length + 2) + 2
  have hN_le : N ≤ nPad.eval x.length := by
    have hlin : 2 * x.length ≤ (PolyBound.linear 2).eval x.length := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hs2 := q12.eval_scale 2 x.length
    have ha1 := (PolyBound.linear 2).le_add (q12.scale 2) x.length
    have ha2 := ((PolyBound.linear 2).add (q12.scale 2)).le_add (PolyBound.const 4) x.length
    have hc4 : 4 ≤ (PolyBound.const 4).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    dsimp only [N, nPad]; omega
  have hpad_len : ∀ y₁ y₂ : Word, y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂X.eval x.length →
      (pairWord x (padTo (pairWord y₁ y₂) (q12.eval x.length))).length = N := by
    intro y₁ y₂ hy₁ hy₂
    simp only [pairWord_length, padTo_length_eq (hq12_le y₁ y₂ hy₁ hy₂), N]
  have hpWit_le : pWit.eval N ≤ pWitX.eval x.length :=
    le_trans (pWit.eval_mono hN_le) (pWit.le_comp nPad x.length)
  have hp3_le : ∀ y₁ y₂ : Word, y₁.length ≤ p₁.eval x.length → y₂.length ≤ p₂X.eval x.length →
      p₃.eval (pairWord (pairWord x y₁) y₂).length ≤ p₃X.eval x.length := by
    intro y₁ y₂ hy₁ hy₂
    have h1 : (pairWord (pairWord x y₁) y₂).length ≤ qX12.eval x.length := by
      have hxy := hqX1 y₁ hy₁
      have hs2 := qX1.eval_scale 2 x.length
      have ha1 := (qX1.scale 2).le_add p₂X x.length
      have ha2 := ((qX1.scale 2).add p₂X).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      rw [pairWord_length]
      dsimp only [qX12]; omega
    exact le_trans (p₃.eval_mono h1) (p₃.le_comp qX12 x.length)
  have hZ_pack : ∀ y₁ y₁' y₂' w' y₃' : Word,
      y₁.length ≤ p₁.eval x.length → y₁'.length ≤ p₁.eval x.length →
      y₂'.length ≤ p₂X.eval x.length → w'.length ≤ pWitX.eval x.length →
      y₃'.length ≤ p₃X.eval x.length →
      (pairWord y₁ (pairWord y₁' (pairWord y₂' (pairWord w' y₃')))).length ≤ pZ.eval x.length := by
    intro y₁ y₁' y₂' w' y₃' h1 h1' h2' hw' h3'
    have h_b3 : (pairWord w' y₃').length ≤ b3.eval x.length := by
      have hs := pWitX.eval_scale 2 x.length
      have ha1 := (pWitX.scale 2).le_add p₃X x.length
      have ha2 := ((pWitX.scale 2).add p₃X).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      rw [pairWord_length]; dsimp only [b3]; omega
    have h_b2 : (pairWord y₂' (pairWord w' y₃')).length ≤ b2.eval x.length := by
      have hs := p₂X.eval_scale 2 x.length
      have ha1 := (p₂X.scale 2).le_add b3 x.length
      have ha2 := ((p₂X.scale 2).add b3).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      rw [pairWord_length]; dsimp only [b2]; omega
    have h_b1 : (pairWord y₁' (pairWord y₂' (pairWord w' y₃'))).length ≤ b1.eval x.length := by
      have hs := p₁.eval_scale 2 x.length
      have ha1 := (p₁.scale 2).le_add b2 x.length
      have ha2 := ((p₁.scale 2).add b2).le_add (PolyBound.const 2) x.length
      have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
      rw [pairWord_length]; dsimp only [b1]; omega
    have hs := p₁.eval_scale 2 x.length
    have ha1 := (p₁.scale 2).le_add b1 x.length
    have ha2 := ((p₁.scale 2).add b1).le_add (PolyBound.const 2) x.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    rw [pairWord_length]; dsimp only [pZ]; omega
  have hV_pack : ∀ y₂ w : Word, y₂.length ≤ p₂X.eval x.length → w.length ≤ pWitX.eval x.length →
      (pairWord y₂ w).length ≤ pV.eval x.length := by
    intro y₂ w h2 hw
    have hs := p₂X.eval_scale 2 x.length
    have ha1 := (p₂X.scale 2).le_add pWitX x.length
    have ha2 := ((p₂X.scale 2).add pWitX).le_add (PolyBound.const 2) x.length
    have hc2 : 2 ≤ (PolyBound.const 2).eval x.length := by simp [PolyBound.const, PolyBound.eval]
    rw [pairWord_length]; dsimp only [pV]; omega
  have hV_eval_sPrem : ∀ a z v : Word,
      sPremP.accepts (pairWord (pairWord (pairWord x a) z) v) = true ↔
        let y1' := fstWord (sndWord z)
        let y2' := fstWord (sndWord (sndWord z))
        let w' := fstWord (sndWord (sndWord (sndWord z)))
        let y3' := sndWord (sndWord (sndWord (sndWord z)))
        let u' := pairWord x (padTo (pairWord y1' y2') (q12.eval x.length))
        y1'.length ≤ p₁.eval x.length ∧ y2'.length ≤ p₂X.eval x.length ∧
        w'.length ≤ pWit.eval u'.length ∧ y3'.length ≤ p₃.eval (pairWord (pairWord x y1') y2').length ∧
        V.accepts (pairWord u' (pairWord a w')) = true := by
    intro a z v
    dsimp only [sPremP]
    rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
      WordProg.accepts_leLen, WordProg.accepts_leLen, WordProg.accepts_leLen, WordProg.accepts_leLen,
      WordProg.accepts_comp]
    simp only [xP, aP, zP, y1'P, y2'P, w'P, y3'P, q12P, pad'P, WordProg.eval, fstWord_pairWord,
      sndWord_pairWord, WordProg.eval_polyProg, WordProg.eval_padToProg, unary_length,
      Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have hV_eval_cPrem : ∀ a z v : Word,
      cPremP.accepts (pairWord (pairWord (pairWord x a) z) v) = true ↔
        (fstWord z).length ≤ p₁.eval x.length := by
    intro a z v
    dsimp only [cPremP]
    rw [WordProg.accepts_leLen]
    simp only [xP, zP, y1P, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      WordProg.eval_polyProg, unary_length, decide_eq_true_eq]
  have hV_eval_cConcl : ∀ a z v : Word,
      cConclP.accepts (pairWord (pairWord (pairWord x a) z) v) = true ↔
        let y1 := fstWord z
        let y2 := fstWord v
        let w := sndWord v
        let u := pairWord x (padTo (pairWord y1 y2) (q12.eval x.length))
        y2.length ≤ p₂.eval (pairWord x y1).length ∧
        w.length ≤ pWit.eval u.length ∧
        V.accepts (pairWord u (pairWord a w)) = true := by
    intro a z v
    dsimp only [cConclP]
    rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_leLen, WordProg.accepts_leLen,
      WordProg.accepts_comp]
    simp only [xP, aP, zP, vP, y1P, y2P, wP, q12P, padP, WordProg.eval, fstWord_pairWord,
      sndWord_pairWord, WordProg.eval_polyProg, WordProg.eval_padToProg, unary_length,
      Bool.and_eq_true, decide_eq_true_eq]
    tauto
  have hSConcl_eval : ∀ a z v : Word,
      sConclProg.eval (pairWord (pairWord (pairWord x a) z) v) =
        pairWord (pairWord (pairWord x (fstWord (sndWord z)))
          (fstWord (sndWord (sndWord z)))) (sndWord (sndWord (sndWord (sndWord z)))) := by
    intro a z v
    simp [sConclProg, xP, y1'P, y2'P, y3'P, zP, WordProg.eval]
  constructor
  · intro hLx
    have ha_len : (adv N).length ≤ pAdvX.eval x.length :=
      le_trans (hadv N) (le_trans (pAdv.eval_mono hN_le) (pAdv.le_comp nPad x.length))
    refine ⟨adv N, ha_len, fun z _ => ?_⟩
    have hx_le_zU : x.length ≤ (pairWord (pairWord x (adv N)) z).length := by
      simp only [pairWord_length]; omega
    have hSound_any : ∀ v : Word,
        sPremP.accepts (pairWord (pairWord (pairWord x (adv N)) z) v) = true →
        R (sConclProg.eval (pairWord (pairWord (pairWord x (adv N)) z) v)) := by
      intro v hprem
      rw [hV_eval_sPrem] at hprem
      rcases hprem with ⟨hy1', hy2', hw', hy3', hVacc⟩
      set y1' := fstWord (sndWord z)
      set y2' := fstWord (sndWord (sndWord z))
      set w' := fstWord (sndWord (sndWord (sndWord z)))
      set y3' := sndWord (sndWord (sndWord (sndWord z)))
      set u' := pairWord x (padTo (pairWord y1' y2') (q12.eval x.length))
      have hu'_len : u'.length = N := hpad_len y1' y2' hy1' hy2'
      have hA : A_pad u' := (hV u').mpr ⟨w', hw', by rwa [hu'_len]⟩
      have hB1' : B₁ (pairWord (pairWord x y1') y2') := by
        simpa [A_pad, unpackA, WordProg.eval, u'] using hA
      have hR' := (hB₁_iff (pairWord (pairWord x y1') y2')).mp hB1' y3' hy3'
      rw [hSConcl_eval]
      exact hR'
    by_cases hy1 : (fstWord z).length ≤ p₁.eval x.length
    · have hB2' := (hL x).mp hLx (fstWord z) hy1
      obtain ⟨y₂, hy2_le, hB1'⟩ := (hB₂_iff (pairWord x (fstWord z))).mp hB2'
      have hy2X : y₂.length ≤ p₂X.eval x.length := le_trans hy2_le (hp2_le (fstWord z) hy1)
      set u := pairWord x (padTo (pairWord (fstWord z) y₂) (q12.eval x.length))
      have hu_len : u.length = N := hpad_len (fstWord z) y₂ hy1 hy2X
      have hA : A_pad u := by simpa [A_pad, unpackA, WordProg.eval, u] using hB1'
      obtain ⟨w, hw_le, hVacc⟩ := (hV u).mp hA
      have hwX : w.length ≤ pWitX.eval x.length := le_trans hw_le (by rw [hu_len]; exact hpWit_le)
      have hv_len : (pairWord y₂ w).length ≤ pV.eval (pairWord (pairWord x (adv N)) z).length :=
        le_trans (hV_pack y₂ w hy2X hwX) (pV.eval_mono hx_le_zU)
      refine ⟨pairWord y₂ w, hv_len, hSound_any _, fun _ => ?_⟩
      rw [hV_eval_cConcl]
      simp only [fstWord_pairWord, sndWord_pairWord]
      exact ⟨hy2_le, hw_le, by rwa [← hu_len]⟩
    · have hv_len : ([] : Word).length ≤ pV.eval (pairWord (pairWord x (adv N)) z).length :=
        Nat.zero_le _
      refine ⟨[], hv_len, hSound_any _, fun hc => ?_⟩
      rw [hV_eval_cPrem] at hc
      exact False.elim (hy1 hc)
  · rintro ⟨a, _, hL2a⟩
    have hx_le_aU : x.length ≤ (pairWord x a).length := by simp only [pairWord_length]; omega
    have hSound : ∀ y₁' y₂' w' y₃' : Word,
        y₁'.length ≤ p₁.eval x.length → y₂'.length ≤ p₂X.eval x.length →
        let u' := pairWord x (padTo (pairWord y₁' y₂') (q12.eval x.length))
        w'.length ≤ pWit.eval u'.length →
        y₃'.length ≤ p₃.eval (pairWord (pairWord x y₁') y₂').length →
        V.accepts (pairWord u' (pairWord a w')) = true →
        R (pairWord (pairWord (pairWord x y₁') y₂') y₃') := by
      intro y₁' y₂' w' y₃' h1' h2' u' hw' h3' hVacc
      have hw'X : w'.length ≤ pWitX.eval x.length :=
        le_trans hw' (by rw [hpad_len y₁' y₂' h1' h2']; exact hpWit_le)
      have h3'X : y₃'.length ≤ p₃X.eval x.length := le_trans h3' (hp3_le y₁' y₂' h1' h2')
      let z := pairWord [] (pairWord y₁' (pairWord y₂' (pairWord w' y₃')))
      have hz_len : z.length ≤ pZ.eval (pairWord x a).length :=
        le_trans (hZ_pack [] y₁' y₂' w' y₃' (Nat.zero_le _) h1' h2' hw'X h3'X)
          (pZ.eval_mono hx_le_aU)
      obtain ⟨v, _, hS, _⟩ := hL2a z hz_len
      have hprem : sPremP.accepts (pairWord (pairWord (pairWord x a) z) v) = true := by
        rw [hV_eval_sPrem]
        simp only [z, fstWord_pairWord, sndWord_pairWord]
        exact ⟨h1', h2', hw', h3', hVacc⟩
      have hR' := hS hprem
      rw [hSConcl_eval] at hR'
      simpa [z] using hR'
    apply (hL x).mpr
    intro y₁ hy₁
    let z := pairWord y₁ (pairWord [] (pairWord [] (pairWord [] [])))
    have hz_len : z.length ≤ pZ.eval (pairWord x a).length :=
      le_trans (hZ_pack y₁ [] [] [] [] hy₁ (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _)
        (Nat.zero_le _)) (pZ.eval_mono hx_le_aU)
    obtain ⟨v, _, _, hC⟩ := hL2a z hz_len
    have hcPrem : cPremP.accepts (pairWord (pairWord (pairWord x a) z) v) = true := by
      rw [hV_eval_cPrem]
      simpa [z] using hy₁
    have hcConcl := hC hcPrem
    rw [hV_eval_cConcl] at hcConcl
    simp only [z, fstWord_pairWord] at hcConcl
    rcases hcConcl with ⟨hy2_le, hw_le, hVacc⟩
    apply (hB₂_iff (pairWord x y₁)).mpr
    refine ⟨fstWord v, hy2_le, (hB₁_iff _).mpr fun y₃ hy₃ => ?_⟩
    exact hSound y₁ (fstWord v) (sndWord v) y₃ hy₁ (le_trans hy2_le (hp2_le y₁ hy₁)) hw_le hy₃ hVacc

/-! ## Section 4: Oracle Communication Protocols and Sparsification -/

/-- Executes `r` rounds of an interactive oracle communication protocol on input `x`, returning
`(queryBitsReversed, encodedHistory)` where `queryBitsReversed` has length `r` and `encodedHistory`
encodes the reversed list of round `(bit, reply)` pairs. -/
def runProtocolState (queryProg : WordProg) (oracle : Word → Word) (x : Word) :
    Nat → Word × Word
  | 0 => ([], [])
  | r + 1 =>
    let (qRev, hist) := runProtocolState queryProg oracle x r
    let b := queryProg.accepts (pairWord x hist)
    let qRev' := b :: qRev
    let a := oracle qRev'
    (qRev', pairWord (pairWord [b] a) hist)

/-- Length of the query-bit vector after `r` rounds is `r`. -/
@[simp] theorem runProtocolState_fst_length (queryProg : WordProg) (oracle : Word → Word)
    (x : Word) (r : Nat) :
    (runProtocolState queryProg oracle x r).1.length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [runProtocolState, ih]

/-- Forward list of `(bit, reply)` entries produced by `r` rounds of the protocol. -/
def runProtocolEntries (queryProg : WordProg) (oracle : Word → Word) (x : Word) :
    Nat → List Word
  | 0 => []
  | r + 1 =>
    let (qRev, hist) := runProtocolState queryProg oracle x r
    let b := queryProg.accepts (pairWord x hist)
    let a := oracle (b :: qRev)
    runProtocolEntries queryProg oracle x r ++ [pairWord [b] a]

/-- Length of `runProtocolEntries` after `r` rounds is `r`. -/
@[simp] theorem runProtocolEntries_length (queryProg : WordProg) (oracle : Word → Word)
    (x : Word) (r : Nat) :
    (runProtocolEntries queryProg oracle x r).length = r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [runProtocolEntries, ih]

/-- History word after `r` rounds equals `encodeWordList` of the reversed entry list. -/
theorem runProtocolState_snd_eq (queryProg : WordProg) (oracle : Word → Word)
    (x : Word) (r : Nat) :
    (runProtocolState queryProg oracle x r).2 =
      encodeWordList (runProtocolEntries queryProg oracle x r).reverse := by
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [runProtocolState, runProtocolEntries, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append, encodeWordList, ih]

/-- Reversed query-bit list after `r` rounds determines the entire forward entry list. -/
theorem runProtocolEntries_eq_of_fst_eq (queryProg : WordProg) (oracle : Word → Word)
    (x₁ x₂ : Word) (r₁ r₂ : Nat)
    (h : (runProtocolState queryProg oracle x₁ r₁).1 =
         (runProtocolState queryProg oracle x₂ r₂).1) :
    runProtocolEntries queryProg oracle x₁ r₁ = runProtocolEntries queryProg oracle x₂ r₂ := by
  have hr : r₁ = r₂ := by
    have := congrArg List.length h
    simpa using this
  subst hr
  induction r₁ with
  | zero => rfl
  | succ r ih =>
    simp only [runProtocolState, List.cons.injEq] at h
    rcases h with ⟨hb, hq⟩
    simp only [runProtocolEntries, ih hq, hb, hq]

/-- Interactive oracle communication protocol between a clocked `WordProg` Player 1 (holding input
`x`) and an unbounded oblivious deterministic oracle Player 2 (seeing only the bits sent by
Player 1), exchanging `cost x` bits from Player 1 to Player 2. -/
structure OracleCommProtocol (L : Lang) (cost : Word → Nat) where
  -- Polynomial upper bound on the bit-length of each oracle reply as a function of query length.
  ansBound : PolyBound
  -- Player 1 next-bit program taking `pairWord x hist`.
  queryProg : WordProg
  -- Player 1 final decision program taking `pairWord x hist`.
  decideProg : WordProg
  -- Clocking bound for `queryProg`.
  tQuery : PolyBound
  -- Clocking bound for `decideProg`.
  tDecide : PolyBound
  -- Clocked witness for `queryProg`.
  clocked_query : Clocked queryProg tQuery
  -- Clocked witness for `decideProg`.
  clocked_decide : Clocked decideProg tDecide
  -- Unbounded oblivious oracle Player 2 mapping reversed Player-1 query prefix to a reply word.
  oracle : Word → Word
  -- Polynomial bound on oracle reply lengths.
  oracle_len : ∀ q : Word, (oracle q).length ≤ ansBound.eval q.length
  -- Protocol correctness on all inputs.
  correct : ∀ x : Word,
    decideProg.accepts (pairWord x (runProtocolState queryProg oracle x (cost x)).2) = true ↔ L x

/-- Pullback of an `OracleCommProtocol` along any polynomial-time `WordProg` many-one reduction. -/
noncomputable def OracleCommProtocol.pullback {L₁ L₂ : Lang} {cost₂ : Word → Nat}
    (P : OracleCommProtocol L₂ cost₂) (f : WordProg)
    (hred : ∀ x : Word, L₁ x ↔ L₂ (f.eval x)) :
    OracleCommProtocol L₁ (fun x => cost₂ (f.eval x)) :=
  let liftF : WordProg := .pair (.comp f .fst) .snd
  let qP := WordProg.comp P.queryProg liftF
  let dP := WordProg.comp P.decideProg liftF
  { ansBound := P.ansBound
    queryProg := qP
    decideProg := dP
    tQuery := Classical.choose qP.exists_clock
    tDecide := Classical.choose dP.exists_clock
    clocked_query := Classical.choose_spec qP.exists_clock
    clocked_decide := Classical.choose_spec dP.exists_clock
    oracle := P.oracle
    oracle_len := P.oracle_len
    correct := by
      intro x
      have hstate : ∀ r : Nat,
          runProtocolState qP P.oracle x r = runProtocolState P.queryProg P.oracle (f.eval x) r := by
        intro r
        induction r with
        | zero => rfl
        | succ r ih =>
          simp only [runProtocolState, ih]
          have hq : qP.accepts (pairWord x (runProtocolState P.queryProg P.oracle (f.eval x) r).2) =
              P.queryProg.accepts
                (pairWord (f.eval x) (runProtocolState P.queryProg P.oracle (f.eval x) r).2) := by
            simp [qP, liftF, WordProg.accepts, WordProg.eval]
          rw [hq]
      rw [hstate (cost₂ (f.eval x))]
      have hd : dP.accepts (pairWord x (runProtocolState P.queryProg P.oracle (f.eval x)
            (cost₂ (f.eval x))).2) =
          P.decideProg.accepts (pairWord (f.eval x) (runProtocolState P.queryProg P.oracle (f.eval x)
            (cost₂ (f.eval x))).2) := by
        simp [dP, liftF, WordProg.accepts, WordProg.eval]
      rw [hd, P.correct (f.eval x), hred x] }

/-- Player-1 consistency of input `x` with a candidate forward transcript entry list `entries`
and rejection at the end of the transcript. -/
def P1ConsistentReject (queryProg decideProg : WordProg) (x : Word) (entries : List Word) : Prop :=
  (∀ (r : Nat) (hr : r < entries.length),
    queryProg.accepts (pairWord x (encodeWordList (entries.take r).reverse)) =
      wordToBool (fstWord (entries[r]'hr))) ∧
  decideProg.accepts (pairWord x (encodeWordList entries.reverse)) = false

/-- Every actual rejecting run of a protocol is `P1ConsistentReject` with its own entry list. -/
theorem p1ConsistentReject_self {L : Lang} {cost : Word → Nat}
    (P : OracleCommProtocol L cost) (x : Word) (hno : ¬ L x) :
    P1ConsistentReject P.queryProg P.decideProg x
      (runProtocolEntries P.queryProg P.oracle x (cost x)) := by
  constructor
  · intro r hr
    rw [runProtocolEntries_length] at hr
    have htake : ∀ n : Nat, r < n →
        (runProtocolEntries P.queryProg P.oracle x n).take r =
          runProtocolEntries P.queryProg P.oracle x r ∧
        (runProtocolEntries P.queryProg P.oracle x n).getD r [] =
          pairWord [P.queryProg.accepts
            (pairWord x (runProtocolState P.queryProg P.oracle x r).2)]
            (P.oracle (P.queryProg.accepts
              (pairWord x (runProtocolState P.queryProg P.oracle x r).2) ::
              (runProtocolState P.queryProg P.oracle x r).1)) := by
      intro n
      induction n with
      | zero => intro h; omega
      | succ n ih =>
        intro hlt
        simp only [runProtocolEntries]
        rcases Nat.lt_succ_iff_lt_or_eq.mp hlt with hlt' | rfl
        · have ⟨ht, hg⟩ := ih hlt'
          constructor
          · rw [List.take_append_of_le_length (by simp; omega), ht]
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_left (by simp; omega), ← List.getD_eq_getElem?_getD, hg]
        · constructor
          · rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
          · rw [List.getD_eq_getElem?_getD,
              List.getElem?_append_right (by simp), runProtocolEntries_length, Nat.sub_self]
            rfl
    have ⟨ht, hg⟩ := htake (cost x) hr
    rw [ht, ← runProtocolState_snd_eq]
    have hget : (runProtocolEntries P.queryProg P.oracle x (cost x))[r]'(by simp; exact hr) =
        (runProtocolEntries P.queryProg P.oracle x (cost x)).getD r [] := by
      simp [List.getD_eq_getElem?_getD, hr]
    rw [hget, hg, fstWord_pairWord, wordToBool_singleton]
  · rw [← runProtocolState_snd_eq]
    cases hd : P.decideProg.accepts
        (pairWord x (runProtocolState P.queryProg P.oracle x (cost x)).2) with
    | false => rfl
    | true => exact False.elim (hno ((P.correct x).mp hd))

/-- Player-1 transcript-consistency determinism: if `entries` is the real transcript produced by
some input `x₀` in `c` rounds, and another input `x` with `cost x = c` is `P1ConsistentReject`
with `entries`, then `x` follows the exact same run and hence `¬ L x`. -/
theorem p1Consistent_determines_run {L : Lang} {cost : Word → Nat}
    (P : OracleCommProtocol L cost) (x₀ x : Word)
    (hcost : cost x = cost x₀)
    (hcons : P1ConsistentReject P.queryProg P.decideProg x
      (runProtocolEntries P.queryProg P.oracle x₀ (cost x₀))) :
    ¬ L x := by
  have htake : ∀ (n r : Nat), r ≤ n →
      (runProtocolEntries P.queryProg P.oracle x₀ n).take r =
        runProtocolEntries P.queryProg P.oracle x₀ r := by
    intro n
    induction n with
    | zero => intro r hr; obtain rfl : r = 0 := Nat.le_zero.mp hr; rfl
    | succ n ih =>
      intro r hr
      rcases Nat.eq_or_lt_of_le hr with rfl | hlt
      · rw [List.take_of_length_le (by simp)]
      · simp only [runProtocolEntries]
        rw [List.take_append_of_le_length (by simp; omega)]
        exact ih r (Nat.le_of_lt_succ hlt)
  have hget : ∀ (n r : Nat) (hr : r < n),
      (runProtocolEntries P.queryProg P.oracle x₀ n)[r]'(by simp; exact hr) =
        pairWord [P.queryProg.accepts
          (pairWord x₀ (runProtocolState P.queryProg P.oracle x₀ r).2)]
          (P.oracle (P.queryProg.accepts
            (pairWord x₀ (runProtocolState P.queryProg P.oracle x₀ r).2) ::
            (runProtocolState P.queryProg P.oracle x₀ r).1)) := by
    intro n
    induction n with
    | zero => intro r hr; omega
    | succ n ih =>
      intro r hr
      simp only [runProtocolEntries]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
      · rw [List.getElem_append_left (by simp; exact hlt)]
        exact ih r hlt
      · rw [List.getElem_append_right (by simp)]
        simp [runProtocolEntries_length]
  have hstate : ∀ r ≤ cost x₀,
      runProtocolState P.queryProg P.oracle x r =
        runProtocolState P.queryProg P.oracle x₀ r := by
    intro r
    induction r with
    | zero => intro _; rfl
    | succ r ih =>
      intro hle
      have hr : r < cost x₀ := by omega
      have ih' := ih (Nat.le_of_lt hr)
      simp only [runProtocolState, ih']
      have hc := hcons.1 r (by simp; exact hr)
      rw [htake (cost x₀) r (Nat.le_of_lt hr), ← runProtocolState_snd_eq] at hc
      rw [hget (cost x₀) r hr, fstWord_pairWord, wordToBool_singleton] at hc
      rw [hc]
  have hfinal := hstate (cost x₀) (le_refl _)
  intro hLx
  have hacc := (P.correct x).mpr hLx
  rw [hcost, hfinal, runProtocolState_snd_eq] at hacc
  rw [hcons.2] at hacc
  cases hacc

/-- A 1-round sparsification / kernelization of `L` into any target language `L'` with output
bit-length bounded by `sizeBound x`. -/
structure Sparsifies (L L' : Lang) (sizeBound : Word → Nat) where
  -- Polynomial-time sparsification / kernelization algorithm.
  f : WordProg
  -- Polynomial clock bound for `f`.
  tF : PolyBound
  -- Clocking witness for `f`.
  clocked : Clocked f tF
  -- Output bit-length bound.
  len_le : ∀ x : Word, (f.eval x).length ≤ sizeBound x
  -- Membership equivalence `L x ↔ L' (f.eval x)`.
  iff : ∀ x : Word, L x ↔ L' (f.eval x)

/-- Prefix-free decoder recovering `y` from the reversed bit stream
`List.replicate k false ++ true :: y.reverse`. -/
def decodeSparsifyStream : Word → Word
  | [] => []
  | false :: tl => decodeSparsifyStream tl
  | true :: tl => tl.reverse

/-- `decodeSparsifyStream` inverts leading-false padding followed by `true :: y.reverse`. -/
theorem decodeSparsifyStream_spec (k : Nat) (y : Word) :
    decodeSparsifyStream (List.replicate k false ++ true :: y.reverse) = y := by
  induction k with
  | zero => simp [decodeSparsifyStream]
  | succ k ih =>
    simp only [List.replicate_succ, List.cons_append, decodeSparsifyStream, ih]

/-- Every 1-round sparsification / kernelization `Sparsifies L L' sizeBound` compiles directly into
an `OracleCommProtocol L (fun x => sizeBound x + 1)` with 1-bit oracle replies. -/
noncomputable def sparsifies_to_protocol {L L' : Lang} {sizeBound : Word → Nat}
    (S : Sparsifies L L' sizeBound) :
    OracleCommProtocol L (fun x => sizeBound x + 1) :=
  let yP : WordProg := .comp S.f .fst
  let rP : WordProg := .lenList .snd
  let qP : WordProg :=
    .ite (.lenLt rP yP) (.bitAt rP yP)
      (.ite (.eqW rP (.unaryLen yP)) (.const [true]) (.const [false]))
  let dP : WordProg := .comp .snd (.comp .fst .snd)
  let ora : Word → Word := fun qRev =>
    [by classical exact decide (L' (decodeSparsifyStream qRev))]
  { ansBound := PolyBound.const 1
    queryProg := qP
    decideProg := dP
    tQuery := Classical.choose qP.exists_clock
    tDecide := Classical.choose dP.exists_clock
    clocked_query := Classical.choose_spec qP.exists_clock
    clocked_decide := Classical.choose_spec dP.exists_clock
    oracle := ora
    oracle_len := fun _ => by simp [ora, PolyBound.const, PolyBound.eval]
    correct := by
      intro x
      set y := S.f.eval x
      have hylen : y.length ≤ sizeBound x := S.len_le x
      have hstream : ∀ r : Nat,
          (runProtocolState qP ora x r).1 =
            if r ≤ y.length then (y.take r).reverse
            else List.replicate (r - y.length - 1) false ++ true :: y.reverse := by
        intro r
        induction r with
        | zero => simp [runProtocolState]
        | succ r ih =>
          simp only [runProtocolState]
          have hlenHist : (decodeWordList (runProtocolState qP ora x r).2).length = r := by
            rw [runProtocolState_snd_eq, decodeWordList_encodeWordList, List.length_reverse,
              runProtocolEntries_length]
          have hbit : qP.accepts (pairWord x (runProtocolState qP ora x r).2) =
              if r < y.length then y.getD r false
              else if r = y.length then true
              else false := by
            simp only [qP, rP, yP, WordProg.accepts, WordProg.eval, fstWord_pairWord,
              sndWord_pairWord, hlenHist, unary_length, wordToBool_singleton]
            by_cases hlt : r < y.length
            · simp [hlt, y]
            · have hlt' : ¬ (r < (S.f.eval x).length) := hlt
              simp only [hlt', decide_false, Bool.false_eq_true, ↓reduceIte]
              by_cases heq : r = y.length
              · rw [heq]; simp [y]
              · have hne : unary r ≠ unary (S.f.eval x).length := by
                  intro h; exact heq (by simpa [y] using congrArg List.length h)
                simp [heq, hne, hlt', y]
          rw [hbit, ih]
          by_cases hlt : r < y.length
          · have h1 : r ≤ y.length := Nat.le_of_lt hlt
            have h2 : r + 1 ≤ y.length := hlt
            simp only [hlt, h1, h2, ↓reduceIte]
            have htake : y.take (r + 1) = y.take r ++ [y.getD r false] := by
              rw [List.take_add_one, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
              simp
            rw [htake, List.reverse_append, List.reverse_singleton, List.singleton_append]
          · by_cases heq : r = y.length
            · subst heq
              simp only [lt_irrefl, ↓reduceIte, le_refl, Nat.not_succ_le_self,
                Nat.add_sub_cancel_left, Nat.sub_self, List.replicate_zero, List.nil_append,
                List.take_length]
            · have hgt : y.length < r := by omega
              have h1 : ¬ (r ≤ y.length) := by omega
              have h2 : ¬ (r + 1 ≤ y.length) := by omega
              simp only [hlt, heq, h1, h2, ↓reduceIte]
              have hsub : r + 1 - y.length - 1 = (r - y.length - 1) + 1 := by omega
              rw [hsub, List.replicate_succ, List.cons_append]
      have hfinal := hstream (sizeBound x + 1)
      have hnotle : ¬ (sizeBound x + 1 ≤ y.length) := by omega
      simp only [hnotle, ↓reduceIte] at hfinal
      have hdec : decodeSparsifyStream (runProtocolState qP ora x (sizeBound x + 1)).1 = y := by
        rw [hfinal, decodeSparsifyStream_spec]
      have hlast : dP.accepts (pairWord x (runProtocolState qP ora x (sizeBound x + 1)).2) =
          wordToBool (ora (runProtocolState qP ora x (sizeBound x + 1)).1) := by
        simp [dP, runProtocolState, WordProg.accepts, WordProg.eval]
      rw [hlast]
      simp only [ora, hdec, wordToBool_singleton, decide_eq_true_eq]
      exact (S.iff x).symm }

/-! ## Section 5: Product-Set Transcript Covering Lemma and Flagship Compression Engines -/

/-- Pure-`ℕ` monotonicity of `t`-th powers (`t ≥ 1`). -/
theorem le_of_pow_le_pow_left_nat {a b t : Nat} (ht : 1 ≤ t) (h : a ^ t ≤ b ^ t) : a ≤ b := by
  by_contra hlt
  have hgt : b < a := Nat.lt_of_not_ge hlt
  have hpow : b ^ t < a ^ t := Nat.pow_lt_pow_left hgt (by omega)
  omega

/-- Product-Set Transcript Halving Lemma: for any nonempty finite set `S`, any `t ≥ 1`, any
alphabet size `1 ≤ M ≤ 2 ^ t`, and any transcript map `tr : (Fin t → α) → Fin M`, there exists a
single transcript `τ : Fin M` covering at least half of `S` (i.e., the uncovered subset `U ⊆ S`
satisfies `2 * U.card ≤ S.card`). -/
theorem product_set_transcript_halves_uncovered {α : Type*} [DecidableEq α]
    (S : Finset α) (hS : S.Nonempty) (t M : Nat) (ht : 1 ≤ t) (hMpos : 1 ≤ M) (hM : M ≤ 2 ^ t)
    (tr : (Fin t → α) → Fin M) :
    ∃ τ : Fin M,
      let Dom : Finset (Fin t → α) := Fintype.piFinset (fun _ : Fin t => S)
      let A : Finset (Fin t → α) := Dom.filter (fun v => tr v = τ)
      let U : Finset α := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin t, v j ≠ x)
      A.Nonempty ∧ 2 * U.card ≤ S.card := by
  let Dom : Finset (Fin t → α) := Fintype.piFinset (fun _ : Fin t => S)
  have hDom_card : Dom.card = S.card ^ t := by
    simp [Dom, Fintype.card_piFinset]
  have hsum : ∑ τ : Fin M, (Dom.filter (fun v => tr v = τ)).card = Dom.card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext v
      simp
    · intro τ₁ _ τ₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro v hv1 hv2
      simp only [Finset.mem_filter] at hv1 hv2
      exact hne (hv1.2.symm.trans hv2.2)
  have hex : ∃ τ : Fin M, Dom.card ≤ M * (Dom.filter (fun v => tr v = τ)).card := by
    by_contra hno
    push Not at hno
    have hlt_sum : ∑ τ : Fin M, M * (Dom.filter (fun v => tr v = τ)).card <
        ∑ _τ : Fin M, Dom.card := by
      apply Finset.sum_lt_sum_of_nonempty
      · exact ⟨⟨0, hMpos⟩, Finset.mem_univ _⟩
      · intro τ _; exact hno τ
    rw [← Finset.mul_sum, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin] at hlt_sum
    have hsmul : M • Dom.card = M * Dom.card := Nat.nsmul_eq_mul M Dom.card
    rw [hsmul] at hlt_sum
    exact Nat.lt_irrefl _ hlt_sum
  obtain ⟨τ, hτ⟩ := hex
  refine ⟨τ, ?_, ?_⟩
  · have hpos : 0 < Dom.card := by
      rw [hDom_card]
      exact Nat.pow_pos (Finset.card_pos.mpr hS)
    have hApos : 0 < (Dom.filter (fun v => tr v = τ)).card := by
      by_contra h0
      have hzero : (Dom.filter (fun v => tr v = τ)).card = 0 := by omega
      rw [hzero, Nat.mul_zero] at hτ
      omega
    exact Finset.card_pos.mp hApos
  · let A : Finset (Fin t → α) := Dom.filter (fun v => tr v = τ)
    let U : Finset α := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin t, v j ≠ x)
    have hU_sub : U ⊆ S := Finset.filter_subset _ _
    have hA_sub : A ⊆ Fintype.piFinset (fun _ : Fin t => S \ U) := by
      intro v hv
      rw [Fintype.mem_piFinset]
      intro j
      rw [Finset.mem_sdiff]
      have hvDom : v ∈ Dom := (Finset.mem_filter.mp hv).1
      refine ⟨(Fintype.mem_piFinset.mp hvDom) j, ?_⟩
      intro hvU
      exact (Finset.mem_filter.mp hvU).2 v hv j rfl
    have hA_card : A.card ≤ (S.card - U.card) ^ t := by
      have h1 := Finset.card_le_card hA_sub
      rw [Fintype.card_piFinset] at h1
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h1
      rw [Finset.card_sdiff_of_subset hU_sub] at h1
      exact h1
    have hpow : S.card ^ t ≤ (2 * (S.card - U.card)) ^ t := by
      calc
        S.card ^ t = Dom.card := hDom_card.symm
        _ ≤ M * A.card := hτ
        _ ≤ 2 ^ t * (S.card - U.card) ^ t := Nat.mul_le_mul hM hA_card
        _ = (2 * (S.card - U.card)) ^ t := (Nat.mul_pow 2 (S.card - U.card) t).symm
    have hlin := le_of_pow_le_pow_left_nat ht hpow
    have hU_le : U.card ≤ S.card := Finset.card_le_card hU_sub
    have hfinal : 2 * U.card ≤ S.card := by omega
    exact hfinal

/-- Iterated Product-Set Transcript Covering Theorem: at most `Nat.log 2 S.card + 1` attained
transcripts cover every element of `S` across `S^t`. -/
theorem product_set_covering_number {α : Type*} [DecidableEq α]
    (S : Finset α) (t M : Nat) (ht : 1 ≤ t) (hMpos : 1 ≤ M) (hM : M ≤ 2 ^ t)
    (tr : (Fin t → α) → Fin M) :
    ∃ τs : List (Fin M),
      τs.length ≤ (if S.card = 0 then 0 else Nat.log 2 S.card + 1) ∧
      (∀ τ ∈ τs, ∃ v : Fin t → α, (∀ j : Fin t, v j ∈ S) ∧ tr v = τ) ∧
      (∀ x ∈ S, ∃ τ ∈ τs, ∃ v : Fin t → α, (∀ j : Fin t, v j ∈ S) ∧ tr v = τ ∧ ∃ j : Fin t, v j = x) := by
  suffices hgen : ∀ n : Nat, ∀ S : Finset α, S.card ≤ n →
      ∃ τs : List (Fin M),
        τs.length ≤ (if S.card = 0 then 0 else Nat.log 2 S.card + 1) ∧
        (∀ τ ∈ τs, ∃ v : Fin t → α, (∀ j : Fin t, v j ∈ S) ∧ tr v = τ) ∧
        (∀ x ∈ S, ∃ τ ∈ τs, ∃ v : Fin t → α,
          (∀ j : Fin t, v j ∈ S) ∧ tr v = τ ∧ ∃ j : Fin t, v j = x) from
    hgen S.card S (le_refl _)
  intro n
  induction n with
  | zero =>
    intro S hcard
    have h0 : S.card = 0 := by omega
    have hemp : S = ∅ := Finset.card_eq_zero.mp h0
    refine ⟨[], by simp [h0], (fun _ h => by cases h), (fun x hx => by rw [hemp] at hx; cases hx)⟩
  | succ n ih =>
    intro S hcard
    by_cases h0 : S.card = 0
    · have hemp : S = ∅ := Finset.card_eq_zero.mp h0
      refine ⟨[], by simp [h0], (fun _ h => by cases h), (fun x hx => by rw [hemp] at hx; cases hx)⟩
    · have hS : S.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨τ, hAne, hUcard⟩ :=
        product_set_transcript_halves_uncovered S hS t M ht hMpos hM tr
      let Dom : Finset (Fin t → α) := Fintype.piFinset (fun _ : Fin t => S)
      let A : Finset (Fin t → α) := Dom.filter (fun v => tr v = τ)
      let U : Finset α := S.filter (fun x => ∀ v ∈ A, ∀ j : Fin t, v j ≠ x)
      have hUcard' : 2 * U.card ≤ S.card := hUcard
      have hU_sub : U ⊆ S := Finset.filter_subset _ _
      have hU_le_n : U.card ≤ n := by omega
      obtain ⟨τs', hlen', hatt', hcov'⟩ := ih U hU_le_n
      refine ⟨τ :: τs', ?_, ?_, ?_⟩
      · simp only [h0, ↓reduceIte, List.length_cons]
        by_cases hU0 : U.card = 0
        · simp only [hU0, ↓reduceIte] at hlen'
          omega
        · simp only [hU0, ↓reduceIte] at hlen'
          have hlog : Nat.log 2 U.card + 1 ≤ Nat.log 2 S.card := by
            have h1 : 2 ^ (Nat.log 2 U.card) ≤ U.card := Nat.pow_log_le_self 2 hU0
            have h2 : 2 ^ (Nat.log 2 U.card + 1) ≤ S.card := by
              rw [pow_succ']
              omega
            exact Nat.le_log_of_pow_le (by omega) h2
          omega
      · intro τ' hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | hmem'
        · obtain ⟨v, hv⟩ := hAne
          have hv' := Finset.mem_filter.mp hv
          exact ⟨v, fun j => (Fintype.mem_piFinset.mp hv'.1) j, hv'.2⟩
        · obtain ⟨v, hvU, htr⟩ := hatt' τ' hmem'
          exact ⟨v, fun j => hU_sub (hvU j), htr⟩
      · intro x hx
        by_cases hxU : x ∈ U
        · obtain ⟨τ', hmem', v, hvU, htr, j, hvj⟩ := hcov' x hxU
          exact ⟨τ', List.mem_cons_of_mem _ hmem', v, fun i => hU_sub (hvU i), htr, j, hvj⟩
        · have hex_cov : ∃ v ∈ A, ∃ j : Fin t, v j = x := by
            by_contra hno
            push Not at hno
            exact hxU (Finset.mem_filter.mpr ⟨hx, hno⟩)
          obtain ⟨v, hvA, j, hvj⟩ := hex_cov
          have hv' := Finset.mem_filter.mp hvA
          exact ⟨τ, List.mem_cons_self .., v, fun i => (Fintype.mem_piFinset.mp hv'.1) i,
            hv'.2, j, hvj⟩

/-- The `OR_t(L)` language on fixed-length `m`-bit slices: a word `w = pairWord (unary m) (encodeWordList xs)`
belongs to `orLang L tFn` iff `xs` has length `tFn m`, every `y ∈ xs` has length `m`, and at least
one `y ∈ xs` satisfies `L y`. -/
def orLang (L : Lang) (tFn : Nat → Nat) : Lang :=
  fun w =>
    ∃ (m : Nat) (xs : List Word),
      w = pairWord (unary m) (encodeWordList xs) ∧
      xs.length = tFn m ∧
      (∀ y ∈ xs, y.length = m) ∧
      (∃ y ∈ xs, L y)

/-- Single-round consistency step used inside `checkTranscriptProg`. -/
def checkTranscriptStep (queryProg : WordProg) : WordProg :=
  let uP : WordProg := .comp .fst .fst
  let trP : WordProg := .comp .snd .fst
  let kP : WordProg := .comp .fst .snd
  let accP : WordProg := .comp .snd .snd
  let okP : WordProg := .comp .fst accP
  let histP : WordProg := .comp .snd accP
  let rP : WordProg := .subLen (.subLen (.lenList trP) (.const [true])) kP
  let entryP : WordProg := .nthList rP trP
  let qOkP : WordProg :=
    okP.andB ((WordProg.comp queryProg (.pair uP histP)).iffB (.comp .fst entryP))
  .pair qOkP (.pair entryP histP)

/-- Concrete `WordProg` verifying `P1ConsistentReject queryProg decideProg u entries` on input
`pairWord u (encodeWordList entries)`. -/
def checkTranscriptProg (queryProg decideProg : WordProg) : WordProg :=
  let loopP : WordProg :=
    .iter (.lenList .snd) (.addLen .snd (.const (unary 4)))
      (.const (pairWord [true] [])) (checkTranscriptStep queryProg)
  (WordProg.comp .fst loopP).andB ((WordProg.comp decideProg (.pair .fst (.comp .snd loopP))).notB)

private theorem encodeWordList_take_reverse_length_le (entries : List Word) (r : Nat) :
    (encodeWordList (entries.take r).reverse).length ≤ (encodeWordList entries).length := by
  have hrev : ∀ xs : List Word, (encodeWordList xs.reverse).length = (encodeWordList xs).length := by
    intro xs
    induction xs with
    | nil => rfl
    | cons a tl ih =>
      simp only [List.reverse_cons, encodeWordList_length, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, List.map_nil, List.sum_nil] at ih ⊢
      omega
  rw [hrev]
  have hsplit : entries = entries.take r ++ entries.drop r := (List.take_append_drop r entries).symm
  conv_rhs => rw [hsplit]
  simp only [encodeWordList_length, List.map_append, List.sum_append]
  omega

/-- Exact loop invariant for `checkTranscriptProg`. -/
private theorem checkTranscriptProg_loop_inv (queryProg : WordProg) (u : Word)
    (entries : List Word) :
    let trWord := encodeWordList entries
    ∀ (rem : Nat), rem ≤ entries.length → ∀ (ok : Bool),
      let r := entries.length - rem
      let res := iterEval (checkTranscriptStep queryProg).eval
        (pairWord u trWord) (trWord.length + 4) rem
        (pairWord [ok] (encodeWordList (entries.take r).reverse))
      (wordToBool (fstWord res) = true ↔
        ok = true ∧ ∀ (i : Nat) (hi : i < entries.length), r ≤ i →
          queryProg.accepts (pairWord u (encodeWordList (entries.take i).reverse)) =
            wordToBool (fstWord (entries[i]'hi))) ∧
      sndWord res = encodeWordList entries.reverse := by
  intro trWord rem
  induction rem with
  | zero =>
    intro _ ok
    have hlen_le : (pairWord [ok] (encodeWordList entries.reverse)).length ≤ trWord.length + 4 := by
      have h1 := encodeWordList_take_reverse_length_le entries entries.length
      simp only [List.take_length] at h1
      simp only [pairWord_length, List.length_singleton, trWord]
      omega
    simp only [Nat.sub_zero, List.take_length, iterEval, List.take_of_length_le hlen_le,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton]
    refine ⟨⟨fun h => ⟨h, fun i hi hge => by omega⟩, fun h => h.1⟩, trivial⟩
  | succ rem ih =>
    intro hle ok
    set r := entries.length - (rem + 1)
    have hr_lt : r < entries.length := by omega
    have hr_eq : entries.length - 1 - rem = r := by omega
    have hr_succ : entries.length - rem = r + 1 := by omega
    simp only [iterEval]
    have hstep_val :
        (checkTranscriptStep queryProg).eval (pairWord (pairWord u trWord)
          (pairWord (unary rem) (pairWord [ok] (encodeWordList (entries.take r).reverse)))) =
        pairWord
          [ok && decide (queryProg.accepts (pairWord u (encodeWordList (entries.take r).reverse)) =
            wordToBool (fstWord (entries[r]'hr_lt)))]
          (encodeWordList (entries.take (r + 1)).reverse) := by
      have htake_succ : entries.take (r + 1) = entries.take r ++ [entries[r]'hr_lt] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hr_lt]
        simp
      have hrev_succ : (entries.take (r + 1)).reverse =
          (entries[r]'hr_lt) :: (entries.take r).reverse := by
        rw [htake_succ, List.reverse_append, List.reverse_singleton, List.singleton_append]
      dsimp only [checkTranscriptStep]
      simp only [WordProg.eval]
      rw [WordProg.eval_andB]
      have hfst_part :
          ((WordProg.comp .fst (.comp .snd .snd)).accepts
              (pairWord (pairWord u trWord)
                (pairWord (unary rem) (pairWord [ok] (encodeWordList (entries.take r).reverse)))) &&
            ((WordProg.comp queryProg (.pair (.comp .fst .fst) (.comp .snd (.comp .snd .snd)))).iffB
              (.comp .fst (.nthList (.subLen (.subLen (.lenList (.comp .snd .fst)) (.const [true]))
                (.comp .fst .snd)) (.comp .snd .fst)))).accepts
              (pairWord (pairWord u trWord)
                (pairWord (unary rem) (pairWord [ok] (encodeWordList (entries.take r).reverse))))) =
          (ok && decide (queryProg.accepts (pairWord u (encodeWordList (entries.take r).reverse)) =
            wordToBool (fstWord (entries[r]'hr_lt)))) := by
        congr 1
        · simp [WordProg.accepts, WordProg.eval]
        · rw [WordProg.accepts_iffB]
          simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord, trWord,
            decodeWordList_encodeWordList, unary_length, List.length_singleton, hr_eq,
            List.getD_eq_getElem?_getD, hr_lt, getElem?_pos, Option.getD_some]
          rfl
      rw [hfst_part, hrev_succ]
      simp only [fstWord_pairWord, sndWord_pairWord, trWord, decodeWordList_encodeWordList,
        unary_length, List.length_singleton, hr_eq, List.getD_eq_getElem?_getD, hr_lt,
        getElem?_pos, Option.getD_some, encodeWordList]
    rw [hstep_val]
    have hlen_le :
        (pairWord
          [ok && decide (queryProg.accepts (pairWord u (encodeWordList (entries.take r).reverse)) =
            wordToBool (fstWord (entries[r]'hr_lt)))]
          (encodeWordList (entries.take (r + 1)).reverse)).length ≤ trWord.length + 4 := by
      have h1 := encodeWordList_take_reverse_length_le entries (r + 1)
      simp only [pairWord_length, List.length_singleton, trWord]
      omega
    rw [List.take_of_length_le hlen_le, ← hr_succ]
    have ih' := ih (Nat.le_of_succ_le hle)
      (ok && decide (queryProg.accepts (pairWord u (encodeWordList (entries.take r).reverse)) =
        wordToBool (fstWord (entries[r]'hr_lt))))
    refine ⟨?_, ih'.2⟩
    rw [ih'.1]
    simp only [Bool.and_eq_true, decide_eq_true_eq, hr_succ]
    constructor
    · rintro ⟨⟨hok, hr_ok⟩, hall⟩
      refine ⟨hok, fun i hi hge => ?_⟩
      rcases Nat.eq_or_lt_of_le hge with rfl | hgt
      · exact hr_ok
      · exact hall i hi hgt
    · rintro ⟨hok, hall⟩
      exact ⟨⟨hok, hall r hr_lt (le_refl _)⟩, fun i hi hge => hall i hi (Nat.le_of_succ_le hge)⟩

/-- Exact semantics of `checkTranscriptProg` on any encoded entry list. -/
theorem accepts_checkTranscriptProg (queryProg decideProg : WordProg) (u : Word)
    (entries : List Word) :
    (checkTranscriptProg queryProg decideProg).accepts (pairWord u (encodeWordList entries)) = true ↔
      P1ConsistentReject queryProg decideProg u entries := by
  dsimp only [checkTranscriptProg]
  rw [WordProg.accepts_andB, WordProg.accepts_notB, WordProg.accepts_comp, WordProg.accepts_comp,
    Bool.and_eq_true, Bool.not_eq_true']
  have hloop := checkTranscriptProg_loop_inv queryProg u entries entries.length (le_refl _) true
  have hsub : entries.length - entries.length = 0 := Nat.sub_self _
  simp only [hsub, List.take_zero, List.reverse_nil, encodeWordList] at hloop
  let loopP : WordProg :=
    .iter (.lenList .snd) (.addLen .snd (.const (unary 4)))
      (.const (pairWord [true] [])) (checkTranscriptStep queryProg)
  have heval_loop : loopP.eval (pairWord u (encodeWordList entries)) =
      iterEval (checkTranscriptStep queryProg).eval (pairWord u (encodeWordList entries))
        ((encodeWordList entries).length + 4) entries.length (pairWord [true] []) := by
    simp [loopP, WordProg.eval]
  have h1 : WordProg.fst.accepts (loopP.eval (pairWord u (encodeWordList entries))) = true ↔
      ∀ (i : Nat) (hi : i < entries.length),
        queryProg.accepts (pairWord u (encodeWordList (entries.take i).reverse)) =
          wordToBool (fstWord (entries[i]'hi)) := by
    rw [heval_loop]
    change wordToBool (fstWord _) = true ↔ _
    rw [hloop.1]
    simp
  have h2 : decideProg.accepts
      ((WordProg.pair .fst (.comp .snd loopP)).eval (pairWord u (encodeWordList entries))) = false ↔
      decideProg.accepts (pairWord u (encodeWordList entries.reverse)) = false := by
    simp only [WordProg.eval, fstWord_pairWord, heval_loop, hloop.2]
  rw [h1, h2]
  rfl

/-- Flagship Engine 1 (Dell–van Melkebeek 2014): if `OR_t(L)` admits an oracle communication
protocol whose bit-cost on each `m`-slice is slice-uniform and at most `t(m) - 1` (with
`1 ≤ t(m) ≤ poly(m)`), then `compLang L ∈ InNPPoly`. -/
theorem dvm14_or_protocol_implies_coNP_in_NPPoly {L : Lang} {tFn : Nat → Nat}
    {cost : Word → Nat} (P : OracleCommProtocol (orLang L tFn) cost)
    (tBound : PolyBound) (ht_pos : ∀ m : Nat, 1 ≤ tFn m) (ht_le : ∀ m : Nat, tFn m ≤ tBound.eval m)
    (hcost : ∀ (m : Nat) (xs : List Word),
      xs.length = tFn m → (∀ y ∈ xs, y.length = m) →
      cost (pairWord (unary m) (encodeWordList xs)) + 1 ≤ tFn m)
    (hcost_unif : ∀ (m : Nat) (xs₁ xs₂ : List Word),
      xs₁.length = tFn m → xs₂.length = tFn m →
      (∀ y ∈ xs₁, y.length = m) → (∀ y ∈ xs₂, y.length = m) →
      cost (pairWord (unary m) (encodeWordList xs₁)) =
        cost (pairWord (unary m) (encodeWordList xs₂))) :
    InNPPoly (compLang L) := by
  classical
  -- Helper: given `m`, construct the covering advice list of at most `m + 1` real NO-transcripts.
  have hcover : ∀ m : Nat, ∃ (trWords : List Word),
      trWords.length ≤ m + 1 ∧
      (∀ tw ∈ trWords,
        ∃ (x₀ : Word),
          (∃ xs : List Word, x₀ = pairWord (unary m) (encodeWordList xs) ∧
            xs.length = tFn m ∧ (∀ y ∈ xs, y.length = m) ∧ (∀ y ∈ xs, ¬ L y)) ∧
          tw = encodeWordList (runProtocolEntries P.queryProg P.oracle x₀ (cost x₀))) ∧
      (∀ x : Word, x.length = m → ¬ L x →
        ∃ (idx : Nat) (hi : idx < trWords.length) (j : Nat) (xs : List Word),
          j < tFn m ∧ xs.length = tFn m ∧ (∀ y ∈ xs, y.length = m) ∧ xs.getD j [] = x ∧
          P1ConsistentReject P.queryProg P.decideProg
            (pairWord (unary m) (encodeWordList xs)) (decodeWordList (trWords[idx]'hi))) := by
    intro m
    let S : Finset Word := (wordsOfLen m).filter (fun x => ¬ L x)
    let toOr (v : Fin (tFn m) → Word) : Word :=
      pairWord (unary m) (encodeWordList (List.ofFn v))
    have htr_lt : ∀ v : Fin (tFn m) → Word, (∀ j, v j ∈ S) →
        wordCode (runProtocolState P.queryProg P.oracle (toOr v) (cost (toOr v))).1 < 2 ^ (tFn m) := by
      intro v hv
      have hlen_ofFn : (List.ofFn v).length = tFn m := List.length_ofFn
      have hmem_len : ∀ y ∈ List.ofFn v, y.length = m := by
        intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact (mem_wordsOfLen_iff m (v j)).mp (Finset.mem_filter.mp (hv j)).1
      have hc : cost (toOr v) + 1 ≤ tFn m := hcost m (List.ofFn v) hlen_ofFn hmem_len
      have h1 := wordCode_lt (runProtocolState P.queryProg P.oracle (toOr v) (cost (toOr v))).1
      rw [runProtocolState_fst_length] at h1
      exact Nat.lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hc)
    let tr : (Fin (tFn m) → Word) → Fin (2 ^ tFn m) := fun v =>
      if h : ∀ j, v j ∈ S then
        ⟨wordCode (runProtocolState P.queryProg P.oracle (toOr v) (cost (toOr v))).1, htr_lt v h⟩
      else ⟨0, Nat.pow_pos (by omega)⟩
    obtain ⟨τs, hlen_τs, hatt, hcov⟩ :=
      product_set_covering_number S (tFn m) (2 ^ tFn m) (ht_pos m)
        (Nat.one_le_pow _ _ (by omega)) (le_refl _) tr
    let pickTw : Fin (2 ^ tFn m) → Word := fun τ =>
      if h : ∃ v : Fin (tFn m) → Word, (∀ j, v j ∈ S) ∧ tr v = τ then
        let v₀ := Classical.choose h
        encodeWordList (runProtocolEntries P.queryProg P.oracle (toOr v₀) (cost (toOr v₀)))
      else []
    let trWords := τs.map pickTw
    refine ⟨trWords, ?_, ?_, ?_⟩
    · rw [List.length_map]
      have hScard : S.card ≤ 2 ^ m := by
        calc
          S.card ≤ (wordsOfLen m).card := Finset.card_le_card (Finset.filter_subset _ _)
          _ = 2 ^ m := card_wordsOfLen m
      by_cases h0 : S.card = 0
      · simp only [h0, ↓reduceIte] at hlen_τs; omega
      · simp only [h0, ↓reduceIte] at hlen_τs
        have hlog : Nat.log 2 S.card ≤ m := by
          have h1 : Nat.log 2 S.card ≤ Nat.log 2 (2 ^ m) := Nat.log_mono_right hScard
          rw [Nat.log_pow (by omega)] at h1
          exact h1
        omega
    · intro tw htw
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp htw
      have hex := hatt τ hτ
      simp only [pickTw, hex, ↓reduceDIte]
      set v₀ := Classical.choose hex
      have hv₀ := Classical.choose_spec hex
      refine ⟨toOr v₀, ⟨List.ofFn v₀, rfl, List.length_ofFn, ?_, ?_⟩, rfl⟩
      · intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact (mem_wordsOfLen_iff m (v₀ j)).mp (Finset.mem_filter.mp (hv₀.1 j)).1
      · intro y hy
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
        exact (Finset.mem_filter.mp (hv₀.1 j)).2
    · intro x hxm hnLx
      have hxS : x ∈ S := Finset.mem_filter.mpr ⟨(mem_wordsOfLen_iff m x).mpr hxm, hnLx⟩
      obtain ⟨τ, hτ, v, hvS, htr_eq, j, hvj⟩ := hcov x hxS
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hτ
      have hidx' : idx < trWords.length := by simpa [trWords] using hidx
      refine ⟨idx, hidx', j.val, List.ofFn v, j.isLt, List.length_ofFn, ?_, ?_, ?_⟩
      · intro y hy
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
        exact (mem_wordsOfLen_iff m (v i)).mp (Finset.mem_filter.mp (hvS i)).1
      · simp [List.getD_eq_getElem?_getD, j.isLt, hvj]
      · have hex : ∃ v' : Fin (tFn m) → Word, (∀ i, v' i ∈ S) ∧ tr v' = τ := ⟨v, hvS, htr_eq⟩
        have htw_eq : trWords[idx]'hidx' = pickTw τ := by
          simp [trWords, hget]
        rw [htw_eq]
        simp only [pickTw, hex, ↓reduceDIte, decodeWordList_encodeWordList]
        set v₀ := Classical.choose hex
        have hv₀ := Classical.choose_spec hex
        have htr_same : tr v = tr v₀ := htr_eq.trans hv₀.2.symm
        have hcode_eq :
            wordCode (runProtocolState P.queryProg P.oracle (toOr v) (cost (toOr v))).1 =
            wordCode (runProtocolState P.queryProg P.oracle (toOr v₀) (cost (toOr v₀))).1 := by
          have hv1 : tr v = ⟨wordCode (runProtocolState P.queryProg P.oracle (toOr v)
              (cost (toOr v))).1, htr_lt v hvS⟩ := by
            simp [tr, hvS]
          have hv₀_mem : ∀ j, v₀ j ∈ S := hv₀.1
          have hv2 : tr v₀ = ⟨wordCode (runProtocolState P.queryProg P.oracle (toOr v₀)
              (cost (toOr v₀))).1, htr_lt v₀ hv₀_mem⟩ := by
            simp [tr, hv₀_mem]
          rw [hv1, hv2, Fin.mk.injEq] at htr_same
          exact htr_same
        have hfst_eq := wordCode_injective hcode_eq
        have hentries_eq :=
          runProtocolEntries_eq_of_fst_eq P.queryProg P.oracle (toOr v) (toOr v₀)
            (cost (toOr v)) (cost (toOr v₀)) hfst_eq
        rw [← hentries_eq]
        have hno_or : ¬ orLang L tFn (toOr v) := by
          rintro ⟨m', xs', heq, _, _, y, hy, hLy⟩
          have ⟨_, hxs'⟩ := pairWord_injective heq
          have hxs_eq := encodeWordList_injective hxs'
          subst hxs_eq
          obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
          exact (Finset.mem_filter.mp (hvS i)).2 hLy
        exact p1ConsistentReject_self P (toOr v) hno_or
  let trWordsFn : Nat → List Word := fun m => Classical.choose (hcover m)
  have htrSpec : ∀ m : Nat,
      (trWordsFn m).length ≤ m + 1 ∧
      (∀ tw ∈ trWordsFn m,
        ∃ (x₀ : Word),
          (∃ xs : List Word, x₀ = pairWord (unary m) (encodeWordList xs) ∧
            xs.length = tFn m ∧ (∀ y ∈ xs, y.length = m) ∧ (∀ y ∈ xs, ¬ L y)) ∧
          tw = encodeWordList (runProtocolEntries P.queryProg P.oracle x₀ (cost x₀))) ∧
      (∀ x : Word, x.length = m → ¬ L x →
        ∃ (idx : Nat) (hi : idx < (trWordsFn m).length) (j : Nat) (xs : List Word),
          j < tFn m ∧ xs.length = tFn m ∧ (∀ y ∈ xs, y.length = m) ∧ xs.getD j [] = x ∧
          P1ConsistentReject P.queryProg P.decideProg
            (pairWord (unary m) (encodeWordList xs)) (decodeWordList ((trWordsFn m)[idx]'hi))) :=
    fun m => Classical.choose_spec (hcover m)
  let adv : Nat → Word := fun m =>
    pairWord (unary (tFn m)) (encodeWordList (trWordsFn m))
  let perEntryB : PolyBound := ((P.ansBound.comp tBound).scale 2).add (PolyBound.const 12)
  let perTrB : PolyBound := tBound.mul perEntryB
  let pA : PolyBound :=
    ((tBound.scale 2).add ((PolyBound.linear 1).mul ((perTrB.scale 2).add (PolyBound.const 2)))).add
      (PolyBound.const 2)
  let xsLenB : PolyBound := tBound.mul (PolyBound.linear 2)
  let pW : PolyBound :=
    (((PolyBound.linear 2).add (tBound.scale 2)).add xsLenB).add (PolyBound.const 4)
  -- Verifier `V` canonicalizes `xsW` via `appendList xsP (const []) = encodeWordList (decodeWordList xsW)`.
  let xP : WordProg := .fst
  let advP : WordProg := .comp .fst .snd
  let wP : WordProg := .comp .snd .snd
  let tP : WordProg := .comp .fst advP
  let trListP : WordProg := .comp .snd advP
  let idxP : WordProg := .comp .fst wP
  let jP : WordProg := .comp .fst (.comp .snd wP)
  let xsP : WordProg := .comp .snd (.comp .snd wP)
  let xsCanonP : WordProg := .appendList xsP (.const [])
  let twP : WordProg := .nthList idxP trListP
  let orP : WordProg := .pair (.unaryLen xP) xsCanonP
  let V : WordProg :=
    ((((WordProg.lenLt idxP (.lenList trListP)).andB (WordProg.lenLt jP tP)).andB
      ((WordProg.eqW (.lenList xsP) tP).andB
        (.comp WordProg.allLenEqProg (.pair xP xsP)))).andB
      (WordProg.eqW (.nthList jP xsP) xP)).andB
      (.comp (checkTranscriptProg P.queryProg P.decideProg) (.pair orP twP))
  obtain ⟨tV, htV⟩ := V.exists_clock
  refine ⟨V, tV, pA, pW, adv, htV, ?_, ?_⟩
  · intro m
    dsimp only [adv]
    have htr_mem_len : ∀ tw ∈ trWordsFn m, tw.length ≤ perTrB.eval m := by
      intro tw htw
      obtain ⟨x₀, ⟨xs, hx₀, hxs_len, hxs_m, _⟩, rfl⟩ := (htrSpec m).2.1 tw htw
      have hcost_le : cost x₀ ≤ tFn m := by
        have := hcost m xs hxs_len hxs_m
        rw [← hx₀] at this
        omega
      rw [encodeWordList_length]
      have hsum :
          ((runProtocolEntries P.queryProg P.oracle x₀ (cost x₀)).map
            (fun e => 2 * e.length + 2)).sum ≤
          (runProtocolEntries P.queryProg P.oracle x₀ (cost x₀)).length * perEntryB.eval m := by
        apply list_sum_le_mul
        intro e he
        have hentry_len : ∀ n : Nat, n ≤ cost x₀ →
            ∀ e' ∈ runProtocolEntries P.queryProg P.oracle x₀ n,
              2 * e'.length + 2 ≤ perEntryB.eval m := by
          intro n
          induction n with
          | zero => intro _ _ h; cases h
          | succ n ih =>
            intro hle e' he'
            simp only [runProtocolEntries, List.mem_append, List.mem_singleton] at he'
            rcases he' with hpre | rfl
            · exact ih (Nat.le_of_succ_le hle) e' hpre
            · have hqlen : (P.queryProg.accepts
                  (pairWord x₀ (runProtocolState P.queryProg P.oracle x₀ n).2) ::
                  (runProtocolState P.queryProg P.oracle x₀ n).1).length = n + 1 := by
                simp
              have hora := P.oracle_len
                (P.queryProg.accepts (pairWord x₀ (runProtocolState P.queryProg P.oracle x₀ n).2) ::
                  (runProtocolState P.queryProg P.oracle x₀ n).1)
              rw [hqlen] at hora
              have hq_le_t : n + 1 ≤ tBound.eval m := le_trans hle (le_trans hcost_le (ht_le m))
              have ha_le : (P.oracle _).length ≤ (P.ansBound.comp tBound).eval m :=
                le_trans hora (le_trans (P.ansBound.eval_mono hq_le_t) (P.ansBound.le_comp tBound m))
              have hs2 := (P.ansBound.comp tBound).eval_scale 2 m
              have hadd := ((P.ansBound.comp tBound).scale 2).le_add (PolyBound.const 12) m
              have hc12 : 12 ≤ (PolyBound.const 12).eval m := by
                simp [PolyBound.const, PolyBound.eval]
              simp only [pairWord_length, List.length_singleton, perEntryB]
              omega
        exact hentry_len (cost x₀) (le_refl _) e he
      rw [runProtocolEntries_length] at hsum
      have hmul := Nat.mul_le_mul_right (perEntryB.eval m) (le_trans hcost_le (ht_le m))
      exact le_trans hsum (le_trans hmul (tBound.le_mul perEntryB m))
    have hlist_len : (encodeWordList (trWordsFn m)).length ≤
        ((PolyBound.linear 1).mul ((perTrB.scale 2).add (PolyBound.const 2))).eval m := by
      rw [encodeWordList_length]
      have hsum : ((trWordsFn m).map (fun tw => 2 * tw.length + 2)).sum ≤
          (trWordsFn m).length * ((perTrB.scale 2).add (PolyBound.const 2)).eval m := by
        apply list_sum_le_mul
        intro tw htw
        have hle := htr_mem_len tw htw
        have hs2 := perTrB.eval_scale 2 m
        have ha := (perTrB.scale 2).le_add (PolyBound.const 2) m
        have hc2 : 2 ≤ (PolyBound.const 2).eval m := by simp [PolyBound.const, PolyBound.eval]
        omega
      have hlen1 : (trWordsFn m).length ≤ (PolyBound.linear 1).eval m := by
        have := (htrSpec m).1
        simp only [PolyBound.linear, PolyBound.eval, pow_one, one_mul]; omega
      exact le_trans hsum (le_trans (Nat.mul_le_mul_right _ hlen1)
        ((PolyBound.linear 1).le_mul _ m))
    have ht2 : 2 * tFn m ≤ (tBound.scale 2).eval m := by
      have := ht_le m
      have := tBound.eval_scale 2 m
      omega
    have ha1 := (tBound.scale 2).le_add
      ((PolyBound.linear 1).mul ((perTrB.scale 2).add (PolyBound.const 2))) m
    have ha2 := ((tBound.scale 2).add
      ((PolyBound.linear 1).mul ((perTrB.scale 2).add (PolyBound.const 2)))).le_add
      (PolyBound.const 2) m
    have hc2 : 2 ≤ (PolyBound.const 2).eval m := by simp [PolyBound.const, PolyBound.eval]
    simp only [pairWord_length, unary_length, pA]
    omega
  · intro x
    set m := x.length
    have hV_iff : ∀ w : Word,
        V.accepts (pairWord x (pairWord (adv m) w)) = true ↔
          let idx := (fstWord w).length
          let j := (fstWord (sndWord w)).length
          let xs := decodeWordList (sndWord (sndWord w))
          idx < (trWordsFn m).length ∧ j < tFn m ∧
          xs.length = tFn m ∧
          (∀ y ∈ xs, y.length = m) ∧
          xs.getD j [] = x ∧
          (checkTranscriptProg P.queryProg P.decideProg).accepts
            (pairWord (pairWord (unary m) (encodeWordList xs)) ((trWordsFn m).getD idx [])) = true := by
      intro w
      dsimp only [V]
      rw [WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
        WordProg.accepts_andB, WordProg.accepts_andB]
      simp only [Bool.and_eq_true]
      have h1 : (WordProg.lenLt idxP (.lenList trListP)).accepts
          (pairWord x (pairWord (adv m) w)) = true ↔
          (fstWord w).length < (trWordsFn m).length := by
        simp [idxP, trListP, advP, wP, adv, WordProg.accepts, WordProg.eval]
      have h2 : (WordProg.lenLt jP tP).accepts (pairWord x (pairWord (adv m) w)) = true ↔
          (fstWord (sndWord w)).length < tFn m := by
        simp [jP, tP, advP, wP, adv, WordProg.accepts, WordProg.eval]
      have h3 : (WordProg.eqW (.lenList xsP) tP).accepts
          (pairWord x (pairWord (adv m) w)) = true ↔
          (decodeWordList (sndWord (sndWord w))).length = tFn m := by
        simp only [xsP, tP, advP, wP, adv, WordProg.accepts, WordProg.eval, fstWord_pairWord,
          sndWord_pairWord, wordToBool_singleton, decide_eq_true_eq]
        constructor
        · intro h; simpa using congrArg List.length h
        · intro h; rw [h]
      have h4 : (WordProg.comp WordProg.allLenEqProg (.pair xP xsP)).accepts
          (pairWord x (pairWord (adv m) w)) = true ↔
          ∀ y ∈ decodeWordList (sndWord (sndWord w)), y.length = m := by
        rw [WordProg.accepts_comp]
        have hev : (WordProg.pair xP xsP).eval (pairWord x (pairWord (adv m) w)) =
            pairWord x (sndWord (sndWord w)) := by
          simp [xP, xsP, wP, WordProg.eval]
        rw [hev, WordProg.accepts_allLenEqProg]
      have h5 : (WordProg.eqW (.nthList jP xsP) xP).accepts
          (pairWord x (pairWord (adv m) w)) = true ↔
          (decodeWordList (sndWord (sndWord w))).getD (fstWord (sndWord w)).length [] = x := by
        simp [jP, xsP, xP, wP, WordProg.accepts, WordProg.eval]
      have h6 : (WordProg.comp (checkTranscriptProg P.queryProg P.decideProg) (.pair orP twP)).accepts
          (pairWord x (pairWord (adv m) w)) = true ↔
          (checkTranscriptProg P.queryProg P.decideProg).accepts
            (pairWord (pairWord (unary m) (encodeWordList (decodeWordList (sndWord (sndWord w)))))
              ((trWordsFn m).getD (fstWord w).length [])) = true := by
        rw [WordProg.accepts_comp]
        have hdec_nil : decodeWordList [] = [] := by unfold decodeWordList; rfl
        have hev : (WordProg.pair orP twP).eval (pairWord x (pairWord (adv m) w)) =
            pairWord (pairWord (unary m) (encodeWordList (decodeWordList (sndWord (sndWord w)))))
              ((trWordsFn m).getD (fstWord w).length []) := by
          simp [orP, xsCanonP, twP, xP, xsP, idxP, trListP, advP, wP, adv, WordProg.eval, m, hdec_nil]
        rw [hev]
      rw [h1, h2, h3, h4, h5, h6]
      simp only [and_assoc]
    constructor
    · intro hnLx
      obtain ⟨idx, hidx, j, xs, hj, hxs_len, hxs_m, hget_x, hcons⟩ := (htrSpec m).2.2 x rfl hnLx
      let w := pairWord (unary idx) (pairWord (unary j) (encodeWordList xs))
      have hw_len : w.length ≤ pW.eval m := by
        have hxs_enc : (encodeWordList xs).length ≤ xsLenB.eval m := by
          rw [encodeWordList_length]
          have hsum : (xs.map (fun y => 2 * y.length + 2)).sum ≤ xs.length * (2 * m + 2) :=
            list_sum_le_mul _ _ _ (fun y hy => by rw [hxs_m y hy])
          have h1 : xs.length ≤ tBound.eval m := by rw [hxs_len]; exact ht_le m
          have h2 : 2 * m + 2 ≤ (PolyBound.linear 2).eval m := by
            simp only [PolyBound.linear, PolyBound.eval, pow_one]; omega
          exact le_trans hsum (le_trans (Nat.mul_le_mul h1 h2) (tBound.le_mul _ m))
        have hidx_le : idx ≤ m := by have := (htrSpec m).1; omega
        have hj_le : j ≤ tBound.eval m := le_trans (Nat.le_of_lt hj) (ht_le m)
        have hlin2 : 2 * idx ≤ (PolyBound.linear 2).eval m := by
          simp only [PolyBound.linear, PolyBound.eval, pow_one]; omega
        have ht2 : 2 * j ≤ (tBound.scale 2).eval m := by
          have := tBound.eval_scale 2 m; omega
        have ha1 := (PolyBound.linear 2).le_add (tBound.scale 2) m
        have ha2 := ((PolyBound.linear 2).add (tBound.scale 2)).le_add xsLenB m
        have ha3 := (((PolyBound.linear 2).add (tBound.scale 2)).add xsLenB).le_add
          (PolyBound.const 4) m
        have hc4 : 4 ≤ (PolyBound.const 4).eval m := by simp [PolyBound.const, PolyBound.eval]
        simp only [w, pairWord_length, unary_length, pW]
        omega
      refine ⟨w, hw_len, ?_⟩
      rw [hV_iff w]
      simp only [w, fstWord_pairWord, sndWord_pairWord, unary_length, decodeWordList_encodeWordList]
      refine ⟨hidx, hj, hxs_len, hxs_m, hget_x, ?_⟩
      have htw_get : (trWordsFn m).getD idx [] = (trWordsFn m)[idx]'hidx := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [htw_get]
      obtain ⟨x₀, _, htw_eq⟩ := (htrSpec m).2.1 ((trWordsFn m)[idx]'hidx) (List.getElem_mem hidx)
      rw [htw_eq] at hcons ⊢
      rw [decodeWordList_encodeWordList] at hcons
      exact (accepts_checkTranscriptProg P.queryProg P.decideProg _ _).mpr hcons
    · rintro ⟨w, _, hacc⟩
      rw [hV_iff w] at hacc
      rcases hacc with ⟨hidx, hj, hxs_len, hxs_m, hget_x, hchk⟩
      set idx := (fstWord w).length
      set j := (fstWord (sndWord w)).length
      set xs := decodeWordList (sndWord (sndWord w))
      have htw_get : (trWordsFn m).getD idx [] = (trWordsFn m)[idx]'hidx := by
        simp [List.getD_eq_getElem?_getD, hidx]
      rw [htw_get] at hchk
      obtain ⟨x₀, ⟨xs₀, hx₀, hxs₀_len, hxs₀_m, _⟩, htw_eq⟩ :=
        (htrSpec m).2.1 ((trWordsFn m)[idx]'hidx) (List.getElem_mem hidx)
      rw [htw_eq] at hchk
      have hcons := (accepts_checkTranscriptProg P.queryProg P.decideProg _ _).mp hchk
      have hcost_eq : cost (pairWord (unary m) (encodeWordList xs)) = cost x₀ := by
        rw [hx₀]
        exact hcost_unif m xs xs₀ hxs_len hxs₀_len hxs_m hxs₀_m
      have hno_or : ¬ orLang L tFn (pairWord (unary m) (encodeWordList xs)) :=
        p1Consistent_determines_run P x₀ (pairWord (unary m) (encodeWordList xs)) hcost_eq hcons
      intro hLx
      apply hno_or
      refine ⟨m, xs, rfl, hxs_len, hxs_m, x, ?_, hLx⟩
      have hj' : j < xs.length := by omega
      have hmem : xs[j]'hj' ∈ xs := List.getElem_mem hj'
      have hget' : xs.getD j [] = xs[j]'hj' := by simp [List.getD_eq_getElem?_getD, hj']
      rwa [← hget', hget_x] at hmem

/-- If an `NP`-hard language `L` has `compLang L ∈ InNPPoly`, then `co-NP ⊆ NP/poly`. -/
theorem coNP_subset_inNPPoly_of_npHard_compl {L : Lang}
    (hHard : NPHard L) (hCompl : InNPPoly (compLang L)) :
    ∀ Q : Lang, InCoNP Q → InNPPoly Q := by
  intro Q hQ
  have hred : PolyReduces (compLang Q) L := hHard (compLang Q) hQ
  have hredC : PolyReduces (compLang (compLang Q)) (compLang L) := polyReduces_compLang hred
  have hQcc : InNPPoly (compLang (compLang Q)) := inNPPoly_of_polyReduces hredC hCompl
  obtain ⟨V, tV, pA, pW, adv, hTV, hadv, hV⟩ := hQcc
  exact ⟨V, tV, pA, pW, adv, hTV, hadv, fun x => (compLang_compLang Q x).symm.trans (hV x)⟩

/-- Combined Dell–van Melkebeek (2014) + Yap (1983) collapse theorem: if `L` is `NP`-hard and
`OR_t(L)` admits a slice-uniform oracle communication protocol of cost `< t(m)`, then
`co-NP ⊆ NP/poly` and `PH = Σ_3^P = Π_3^P`. -/
theorem dvm14_or_protocol_collapses_ph {L : Lang} {tFn : Nat → Nat} {cost : Word → Nat}
    (hHard : NPHard L) (P : OracleCommProtocol (orLang L tFn) cost)
    (tBound : PolyBound) (ht_pos : ∀ m : Nat, 1 ≤ tFn m) (ht_le : ∀ m : Nat, tFn m ≤ tBound.eval m)
    (hcost : ∀ (m : Nat) (xs : List Word),
      xs.length = tFn m → (∀ y ∈ xs, y.length = m) →
      cost (pairWord (unary m) (encodeWordList xs)) + 1 ≤ tFn m)
    (hcost_unif : ∀ (m : Nat) (xs₁ xs₂ : List Word),
      xs₁.length = tFn m → xs₂.length = tFn m →
      (∀ y ∈ xs₁, y.length = m) → (∀ y ∈ xs₂, y.length = m) →
      cost (pairWord (unary m) (encodeWordList xs₁)) =
        cost (pairWord (unary m) (encodeWordList xs₂))) :
    (∀ Q : Lang, InCoNP Q → InNPPoly Q) ∧
    (∀ Q : Lang, InPH Q ↔ InSigmaP 3 Q) ∧
    (∀ Q : Lang, InSigmaP 3 Q ↔ InPiP 3 Q) := by
  have hNPPoly : InNPPoly (compLang L) :=
    dvm14_or_protocol_implies_coNP_in_NPPoly P tBound ht_pos ht_le hcost hcost_unif
  have hCoNP : ∀ Q : Lang, InCoNP Q → InNPPoly Q :=
    coNP_subset_inNPPoly_of_npHard_compl hHard hNPPoly
  have hPH := dvm14_coNP_in_NPPoly_implies_ph_eq_sigma3 hCoNP
  exact ⟨hCoNP, hPH.1, hPH.2⟩

/-- Every language in `InP` admits a `0`-bit oracle communication protocol. -/
noncomputable def inP_admits_zero_cost_protocol {L : Lang} (hP : InP L) :
    OracleCommProtocol L (fun _ => 0) :=
  let M : WordProg := Classical.choose hP
  let hM := Classical.choose_spec (Classical.choose_spec hP)
  let dP : WordProg := .comp M .fst
  { ansBound := PolyBound.const 0
    queryProg := .const [false]
    decideProg := dP
    tQuery := Classical.choose (WordProg.const [false]).exists_clock
    tDecide := Classical.choose dP.exists_clock
    clocked_query := Classical.choose_spec (WordProg.const [false]).exists_clock
    clocked_decide := Classical.choose_spec dP.exists_clock
    oracle := fun _ => []
    oracle_len := fun _ => Nat.zero_le _
    correct := by
      intro x
      simp only [dP, runProtocolState, WordProg.accepts, WordProg.eval, fstWord_pairWord]
      exact (hM.2 x).symm }

end PNP.DvM14OracleCommProtocolCore

