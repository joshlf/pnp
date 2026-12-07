/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gavaldà–Watanabe (1993): Small Circuit Descriptions and `Σ₂^{P, A}` Upper Bounds

This module develops the concrete clocked oracle-program framework, fan-in-2 Boolean circuit
encoding, and upper-bound half of Ricard Gavaldà and Osamu Watanabe, *"On the Computational
Complexity of Small Descriptions"*, *SIAM Journal on Computing* **22**(6):1257–1275 (1993),
`doi:10.1137/0222075` (preliminary version in *6th IEEE Structure in Complexity Theory
Conference*, 1991, pp. 89–101, `doi:10.1109/sct.1991.160247`).

## Main Components

1. **Binary words, self-delimiting pairing, word lists, and MSB lexicographic order.**
   Defines `Word := List Bool`, `Oracle := Word → Bool`, unary encoding `unary`, linear-overhead
   self-delimiting pairing `pairWord`/`fstWord`/`sndWord`, self-delimiting word lists
   `encodeWordList`/`decodeWordList`, fixed-width binary encodings `natToBitsFixed`/`bitsToNat`,
   and MSB-first integer valuation `bitsToNatMSB` realizing exact lexicographic order on
   fixed-length words.
2. **Polynomial bounds and exponential domination.** Defines `PolyBound` closed under constants,
   addition, multiplication, and composition, together with `PolyBound.eventually_lt_two_pow` and
   `PolyBound.eventually_le_quasipoly`.
3. **Concrete fan-in-2 Boolean circuits and fixed-width binary encodings.** Defines acyclic
   straight-line circuits (`BoolGate`, `Circuit`), exact size padding (`Circuit.padTo`), fixed-width
   round-trip binary encoding (`encodeCircuit`, `decodeCircuit`), explicit equality and sparse
   lookup circuits (`eqCircuit`, `listCircuit`), non-uniform `InPPoly`, and `isSparse_inPPoly`.
4. **Clocked relativized oracle programs and complexity classes.** Defines 6-constructor syntactic
   clocked `OracleProg` (over pure polynomial-time primitives `PrimOp`) with explicit `eval`,
   `cost`, and `queries`, query-congruence lemmas, oracle-independent polynomial cost bounds, and
   relativized classes `InFPRel`, `InPRel`, `InNPRel`, `InSigma2Rel`, `InSigma3Rel`,
   `InFPSigma1Rel` (`FP^{NP^A}`), and `InFPSigma2Rel` (`FP^{Σ₂^{P, A}}`).
5. **Small-description search upper bounds and `EL₃` containment.** Proves:
   - `gw93_sigma2_oracle_finds_circuits_for_ppoly`: every `A ∈ InPPoly` admits lexicographically
     minimal polynomial-size circuits computable in `FP^{Σ₂^{P, A}}` via adaptive prefix search;
   - `gw93_sparse_np_oracle_finds_circuits`: every polynomially sparse set `A` admits circuits
     computable in `FP^{NP^A}`;
   - `gw93_self_reducible_unrelativized_sigma2_finds_circuits`: every downward self-reducible
     `A ∈ InPPoly` admits circuits computable in unrelativized `FP^{Σ₂^P}` (zero `A` queries);
   - `gw93_ppoly_in_el3`: every `A ∈ InPPoly` lies in the third level of the Extended Low
     Hierarchy (`Σ₃^{P, A} ⊆ Σ₂^{P, A ⊕ S}` for an unrelativized `NP` oracle `S`).
-/

namespace PNP.GW93

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Word Lists, and MSB Order -/

/-- A binary string over `{0, 1}`. -/
abbrev Word : Type := List Bool

/-- A decision language or oracle `Word → Bool`. -/
abbrev Oracle : Type := Word → Bool

/-- The everywhere-false oracle. -/
def emptyOracle : Oracle := fun _ => false

/-- Tagged disjoint union `A ⊕ B` of two oracles (`false :: x ↦ A x`, `true :: x ↦ B x`). -/
def joinOracle (A B : Oracle) : Oracle
  | [] => false
  | false :: x => A x
  | true :: x => B x

/-- Evaluates `joinOracle A B` on a left-tagged word `false :: x`. -/
@[simp] theorem joinOracle_left (A B : Oracle) (x : Word) :
    joinOracle A B (false :: x) = A x := rfl

/-- Evaluates `joinOracle A B` on a right-tagged word `true :: x`. -/
@[simp] theorem joinOracle_right (A B : Oracle) (x : Word) :
    joinOracle A B (true :: x) = B x := rfl

/-- Unary encoding `1^n` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The length of `unary n` is `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- Converts a binary word to a Boolean by inspecting its leading bit (`[] ↦ false`). -/
def wordToBool : Word → Bool
  | [] => false
  | b :: _ => b

/-- `wordToBool` on a singleton `[b]` returns `b`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := rfl

/-- Counts leading `true` bits of a binary word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile fun b => b).length

/-- Self-delimiting pairing `1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- First projection inverse to `pairWord`. -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection inverse to `pairWord`. -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- `leadOnes (unary n ++ false :: rest) = n`. -/
@[simp] theorem leadOnes_unary_false (n : Nat) (rest : Word) :
    leadOnes (unary n ++ false :: rest) = n := by
  induction n with
  | zero => simp [leadOnes, unary]
  | succ k ih =>
    simp only [unary, List.replicate_succ, List.cons_append, leadOnes, List.takeWhile_cons,
      ↓reduceIte, List.length_cons] at ih ⊢
    omega

/-- `leadOnes (pairWord a b) = a.length`. -/
@[simp] theorem leadOnes_pairWord (a b : Word) : leadOnes (pairWord a b) = a.length :=
  leadOnes_unary_false a.length (a ++ b)

/-- `fstWord (pairWord a b) = a`. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_unary_false]
  have h1 : (unary a.length ++ false :: (a ++ b)).drop (a.length + 1) = a ++ b := by
    have hlen : (unary a.length ++ [false]).length = a.length + 1 := by simp [unary]
    have hEq : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false]) ++ (a ++ b) := by
      simp
    rw [hEq, ← hlen, List.drop_left]
  rw [h1, List.take_left]

/-- `sndWord (pairWord a b) = b`. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_unary_false]
  have hlen : (unary a.length ++ false :: a).length = 2 * a.length + 1 := by
    simp [unary]; omega
  have hEq : unary a.length ++ false :: (a ++ b) = (unary a.length ++ false :: a) ++ b := by
    simp [List.append_assoc]
  rw [hEq, ← hlen, List.drop_left]

/-- Exact length of `pairWord a b`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + b.length + 1 := by
  simp [pairWord, unary]; omega

/-- `pairWord a b` is always nonempty. -/
theorem pairWord_ne_nil (a b : Word) : pairWord a b ≠ [] := by
  intro h
  have := congrArg List.length h
  simp at this

/-- `fstWord z` has length at most `z.length`. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  unfold fstWord
  calc ((z.drop (leadOnes z + 1)).take (leadOnes z)).length
      ≤ (z.drop (leadOnes z + 1)).length := List.length_take_le' _ _
    _ ≤ z.length := by simp

/-- `sndWord z` has length at most `z.length`. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp [sndWord]

/-- Self-delimiting encoding of a list of words (`[] ↦ []`, `w :: ws ↦ pairWord w (enc ws)`). -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- Fuel-bounded decoder for `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | _ + 1, [] => []
  | fuel + 1, z => fstWord z :: decodeWordListAux fuel (sndWord z)

/-- Decodes a self-delimiting encoded word list. -/
def decodeWordList (z : Word) : List Word := decodeWordListAux z.length z

/-- `decodeWordListAux` recovers `ws` whenever `fuel ≥ (encodeWordList ws).length`. -/
theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat),
      (encodeWordList ws).length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | w :: ws, fuel, hle => by
    cases fuel with
    | zero => simp only [encodeWordList, pairWord_length] at hle; omega
    | succ f =>
      have hne : encodeWordList (w :: ws) ≠ [] := pairWord_ne_nil w (encodeWordList ws)
      cases hEq : encodeWordList (w :: ws) with
      | nil => exact absurd hEq hne
      | cons b bs =>
        have hstep : decodeWordListAux (f + 1) (b :: bs) =
            fstWord (b :: bs) :: decodeWordListAux f (sndWord (b :: bs)) := rfl
        rw [hstep, ← hEq, encodeWordList, fstWord_pairWord, sndWord_pairWord]
        congr 1
        apply decodeWordListAux_encodeWordList
        simp only [encodeWordList, pairWord_length] at hle
        omega

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws (encodeWordList ws).length le_rfl

/-- Length bound for `encodeWordList` when every entry has length at most `B`. -/
theorem encodeWordList_length_le (ws : List Word) (B : Nat)
    (hB : ∀ w ∈ ws, w.length ≤ B) :
    (encodeWordList ws).length ≤ ws.length * (2 * B + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    simp only [encodeWordList, pairWord_length, List.length_cons]
    have hw : w.length ≤ B := hB w (List.mem_cons_self ..)
    have hws := ih (fun u hu => hB u (List.mem_cons_of_mem w hu))
    calc 2 * w.length + (encodeWordList ws).length + 1
        ≤ 2 * B + ws.length * (2 * B + 1) + 1 := by omega
      _ = (ws.length + 1) * (2 * B + 1) := by ring

/-- `decodeWordListAux f z` has length at most `f`. -/
theorem decodeWordListAux_length_le :
    ∀ (f : Nat) (z : Word), (decodeWordListAux f z).length ≤ f
  | 0, _ => by simp [decodeWordListAux]
  | f + 1, [] => by simp [decodeWordListAux]
  | f + 1, b :: bs => by
    simp only [decodeWordListAux, List.length_cons]
    have := decodeWordListAux_length_le f (sndWord (b :: bs))
    omega

/-- Fixed-width `k`-bit LSB-first binary encoding of `n`. -/
def natToBitsFixed : Nat → Nat → Word
  | 0, _ => []
  | k + 1, n => (decide (n % 2 = 1)) :: natToBitsFixed k (n / 2)

/-- LSB-first binary decoding of a word to a natural number. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- `natToBitsFixed k n` always has length `k`. -/
@[simp] theorem natToBitsFixed_length (k n : Nat) : (natToBitsFixed k n).length = k := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => simp [natToBitsFixed, ih]

/-- `bitsToNat` recovers `n` from `natToBitsFixed k n` whenever `n < 2 ^ k`. -/
theorem bitsToNat_natToBitsFixed (k n : Nat) (hn : n < 2 ^ k) :
    bitsToNat (natToBitsFixed k n) = n := by
  induction k generalizing n with
  | zero => simp at hn; subst hn; rfl
  | succ k ih =>
    rw [natToBitsFixed, bitsToNat]
    have hdiv : n / 2 < 2 ^ k := by rw [pow_succ'] at hn; omega
    rw [ih (n / 2) hdiv]
    rcases Nat.mod_two_eq_zero_or_one n with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- MSB-first binary valuation of a word, aligning `<` with lexicographic order on equal lengths. -/
def bitsToNatMSB : Word → Nat
  | [] => 0
  | b :: bs => (if b then 2 ^ bs.length else 0) + bitsToNatMSB bs

/-- `bitsToNatMSB w` is strictly below `2 ^ w.length`. -/
theorem bitsToNatMSB_lt_two_pow (w : Word) : bitsToNatMSB w < 2 ^ w.length := by
  induction w with
  | nil => simp [bitsToNatMSB]
  | cons b bs ih =>
    simp only [bitsToNatMSB, List.length_cons, pow_succ']
    cases b <;> simp <;> omega

/-- Concatenation formula for `bitsToNatMSB`. -/
theorem bitsToNatMSB_append (a b : Word) :
    bitsToNatMSB (a ++ b) = bitsToNatMSB a * 2 ^ b.length + bitsToNatMSB b := by
  induction a with
  | nil => simp [bitsToNatMSB]
  | cons x xs ih =>
    simp only [List.cons_append, bitsToNatMSB, List.length_append, pow_add, ih]
    cases x
    · simp
    · simp; ring

/-- On equal-length words, starting with `false` is strictly smaller in `bitsToNatMSB` than `true`. -/
theorem bitsToNatMSB_false_lt_true (a b : Word) (hlen : a.length = b.length) :
    bitsToNatMSB (false :: a) < bitsToNatMSB (true :: b) := by
  simp only [bitsToNatMSB, Bool.false_eq_true, ↓reduceIte, zero_add]
  have ha := bitsToNatMSB_lt_two_pow a
  rw [hlen] at ha
  omega

/-- `bitsToNatMSB` is injective on words of the same length. -/
theorem bitsToNatMSB_inj_of_length_eq {a b : Word}
    (hlen : a.length = b.length) (hval : bitsToNatMSB a = bitsToNatMSB b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases b with
    | nil => simp at hlen
    | cons y ys =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      cases x <;> cases y
      · simp only [bitsToNatMSB, Bool.false_eq_true, ↓reduceIte, zero_add] at hval
        exact congrArg (false :: ·) (ih hlen hval)
      · exact absurd hval (Nat.ne_of_lt (bitsToNatMSB_false_lt_true xs ys hlen))
      · exact absurd hval.symm (Nat.ne_of_lt (bitsToNatMSB_false_lt_true ys xs hlen.symm))
      · simp only [bitsToNatMSB, ↓reduceIte, hlen] at hval
        exact congrArg (true :: ·) (ih hlen (by omega))

/-- Every natural number `m < 2 ^ k` has a unique MSB-first `k`-bit encoding. -/
def natToBitsMSB (k m : Nat) : Word := (natToBitsFixed k m).reverse

/-- `natToBitsMSB k m` always has length `k`. -/
@[simp] theorem natToBitsMSB_length (k m : Nat) : (natToBitsMSB k m).length = k := by
  simp [natToBitsMSB]

/-- `bitsToNatMSB` on a reversed word equals `bitsToNat`. -/
theorem bitsToNatMSB_reverse (w : Word) : bitsToNatMSB w.reverse = bitsToNat w := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
    rw [List.reverse_cons, bitsToNatMSB_append, ih, bitsToNat]
    simp only [bitsToNatMSB, List.length_singleton, List.length_nil, pow_zero, pow_one, add_zero]
    cases b <;> (simp; ring)

/-- `bitsToNatMSB (natToBitsMSB k m) = m` for `m < 2 ^ k`. -/
theorem bitsToNatMSB_natToBitsMSB (k m : Nat) (hm : m < 2 ^ k) :
    bitsToNatMSB (natToBitsMSB k m) = m := by
  rw [natToBitsMSB, bitsToNatMSB_reverse]
  exact bitsToNat_natToBitsFixed k m hm

/-- `natToBitsMSB w.length (bitsToNatMSB w) = w`. -/
theorem natToBitsMSB_bitsToNatMSB (w : Word) :
    natToBitsMSB w.length (bitsToNatMSB w) = w :=
  bitsToNatMSB_inj_of_length_eq (by simp)
    (bitsToNatMSB_natToBitsMSB w.length (bitsToNatMSB w) (bitsToNatMSB_lt_two_pow w))

/-- `bitsToNatMSB (List.replicate m false) = 0`. -/
theorem bitsToNatMSB_replicate_false (m : Nat) : bitsToNatMSB (List.replicate m false) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, bitsToNatMSB, ih]

/-! ## Section 2: Polynomial Bounds and Exponential Domination -/

/-- A syntactic monotone polynomial bound `n ↦ c * (n + 1) ^ d + c`. -/
structure PolyBound where
  -- Leading and additive constant coefficient.
  c : Nat
  -- Polynomial degree.
  d : Nat
  deriving DecidableEq, Repr

/-- Evaluates a `PolyBound` at input length `n`. -/
def PolyBound.eval (p : PolyBound) (n : Nat) : Nat :=
  p.c * (n + 1) ^ p.d + p.c

/-- Constant polynomial bound `≥ k`. -/
def PolyBound.const (k : Nat) : PolyBound := ⟨k, 0⟩

/-- Linear polynomial bound `c * (n + 1) + c`. -/
def PolyBound.linear (c : Nat) : PolyBound := ⟨c, 1⟩

/-- Sum bound dominating `p.eval n + q.eval n`. -/
def PolyBound.add (p q : PolyBound) : PolyBound := ⟨p.c + q.c, max p.d q.d⟩

/-- Product bound dominating `p.eval n * q.eval n`. -/
def PolyBound.mul (p q : PolyBound) : PolyBound := ⟨4 * p.c * q.c + p.c + q.c + 1, p.d + q.d⟩

/-- Composition bound dominating `p.eval (q.eval n)`. -/
def PolyBound.comp (p q : PolyBound) : PolyBound :=
  ⟨p.c * (2 * q.c + 1) ^ p.d + p.c, p.d * q.d⟩

/-- Every `PolyBound` is monotone in `n`. -/
theorem PolyBound.mono (p : PolyBound) {m n : Nat} (h : m ≤ n) : p.eval m ≤ p.eval n := by
  unfold PolyBound.eval
  exact Nat.add_le_add_right (Nat.mul_le_mul_left p.c (Nat.pow_le_pow_left (by omega) p.d)) p.c

/-- `k ≤ (PolyBound.const k).eval n`. -/
theorem PolyBound.le_const (k n : Nat) : k ≤ (PolyBound.const k).eval n := by
  simp [PolyBound.const, PolyBound.eval]

/-- `n ≤ (PolyBound.linear 1).eval n`. -/
theorem PolyBound.le_linear (n : Nat) : n ≤ (PolyBound.linear 1).eval n := by
  simp only [PolyBound.linear, PolyBound.eval, pow_one, one_mul]; omega

/-- `p.eval n + q.eval n ≤ (p.add q).eval n`. -/
theorem PolyBound.add_le (p q : PolyBound) (n : Nat) :
    p.eval n + q.eval n ≤ (p.add q).eval n := by
  unfold PolyBound.eval PolyBound.add
  have hm1 := Nat.mul_le_mul_left p.c (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_left p.d q.d))
  have hm2 := Nat.mul_le_mul_left q.c (Nat.pow_le_pow_right (Nat.succ_pos n) (le_max_right p.d q.d))
  calc p.c * (n + 1) ^ p.d + p.c + (q.c * (n + 1) ^ q.d + q.c)
      = (p.c * (n + 1) ^ p.d + q.c * (n + 1) ^ q.d) + (p.c + q.c) := by ring
    _ ≤ (p.c * (n + 1) ^ max p.d q.d + q.c * (n + 1) ^ max p.d q.d) + (p.c + q.c) :=
        Nat.add_le_add_right (Nat.add_le_add hm1 hm2) _
    _ = (p.c + q.c) * (n + 1) ^ max p.d q.d + (p.c + q.c) := by ring

/-- `p.eval n * q.eval n ≤ (p.mul q).eval n`. -/
theorem PolyBound.mul_le (p q : PolyBound) (n : Nat) :
    p.eval n * q.eval n ≤ (p.mul q).eval n := by
  unfold PolyBound.eval PolyBound.mul
  have h1 : p.c * (n + 1) ^ p.d + p.c ≤ 2 * p.c * (n + 1) ^ p.d := by
    have hpc := Nat.le_mul_of_pos_right p.c (Nat.one_le_pow p.d (n + 1) (Nat.succ_pos n))
    have h2 : 2 * p.c * (n + 1) ^ p.d = p.c * (n + 1) ^ p.d + p.c * (n + 1) ^ p.d := by ring
    omega
  have h2 : q.c * (n + 1) ^ q.d + q.c ≤ 2 * q.c * (n + 1) ^ q.d := by
    have hqc := Nat.le_mul_of_pos_right q.c (Nat.one_le_pow q.d (n + 1) (Nat.succ_pos n))
    have h2' : 2 * q.c * (n + 1) ^ q.d = q.c * (n + 1) ^ q.d + q.c * (n + 1) ^ q.d := by ring
    omega
  calc (p.c * (n + 1) ^ p.d + p.c) * (q.c * (n + 1) ^ q.d + q.c)
      ≤ (2 * p.c * (n + 1) ^ p.d) * (2 * q.c * (n + 1) ^ q.d) := Nat.mul_le_mul h1 h2
    _ = (4 * p.c * q.c) * (n + 1) ^ (p.d + q.d) := by rw [pow_add]; ring
    _ ≤ (4 * p.c * q.c + p.c + q.c + 1) * (n + 1) ^ (p.d + q.d) +
        (4 * p.c * q.c + p.c + q.c + 1) :=
          Nat.le_add_right_of_le (Nat.mul_le_mul_right _ (by omega))

/-- `p.eval (q.eval n) ≤ (p.comp q).eval n`. -/
theorem PolyBound.comp_le (p q : PolyBound) (n : Nat) :
    p.eval (q.eval n) ≤ (p.comp q).eval n := by
  unfold PolyBound.eval PolyBound.comp
  have hq1 : 1 ≤ (n + 1) ^ q.d := Nat.one_le_pow q.d (n + 1) (Nat.succ_pos n)
  have hbase : q.c * (n + 1) ^ q.d + q.c + 1 ≤ (2 * q.c + 1) * (n + 1) ^ q.d := by
    have hqc : q.c ≤ q.c * (n + 1) ^ q.d := Nat.le_mul_of_pos_right q.c hq1
    calc q.c * (n + 1) ^ q.d + q.c + 1
        ≤ q.c * (n + 1) ^ q.d + q.c * (n + 1) ^ q.d + (n + 1) ^ q.d := by omega
      _ = (2 * q.c + 1) * (n + 1) ^ q.d := by ring
  have hpow := Nat.pow_le_pow_left hbase p.d
  rw [Nat.mul_pow, ← pow_mul, Nat.mul_comm q.d p.d] at hpow
  have hmul : p.c * (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d ≤
      (p.c * (2 * q.c + 1) ^ p.d + p.c) * (n + 1) ^ (p.d * q.d) := by
    calc p.c * (q.c * (n + 1) ^ q.d + q.c + 1) ^ p.d
        ≤ p.c * ((2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d)) := Nat.mul_le_mul_left p.c hpow
      _ = p.c * (2 * q.c + 1) ^ p.d * (n + 1) ^ (p.d * q.d) := by ring
      _ ≤ (p.c * (2 * q.c + 1) ^ p.d + p.c) * (n + 1) ^ (p.d * q.d) :=
          Nat.mul_le_mul_right _ (by omega)
  exact Nat.add_le_add hmul (Nat.le_add_left p.c _)

/-- Every `PolyBound` is dominated by a cube-scaled `PolyBound` `k * (p.eval n + 1) ^ 3 + k`. -/
theorem PolyBound.exists_cube_dom (k : Nat) (p : PolyBound) :
    ∃ q : PolyBound, ∀ n, k * (p.eval n + 1) ^ 3 + k ≤ q.eval n := by
  let p1 := p.add (PolyBound.const 1)
  let q := (((p1.mul p1).mul p1).mul (PolyBound.const (k + 1))).add (PolyBound.const k)
  refine ⟨q, fun n => ?_⟩
  have hp1 : p.eval n + 1 ≤ p1.eval n := by
    dsimp only [p1]
    have := PolyBound.add_le p (PolyBound.const 1) n
    have hc := PolyBound.le_const 1 n
    omega
  have hp2 : (p.eval n + 1) * (p.eval n + 1) ≤ (p1.mul p1).eval n :=
    le_trans (Nat.mul_le_mul hp1 hp1) (PolyBound.mul_le p1 p1 n)
  have hp3 : (p.eval n + 1) ^ 3 ≤ ((p1.mul p1).mul p1).eval n := by
    have hcube : (p.eval n + 1) ^ 3 = ((p.eval n + 1) * (p.eval n + 1)) * (p.eval n + 1) := by ring
    rw [hcube]
    exact le_trans (Nat.mul_le_mul hp2 hp1) (PolyBound.mul_le (p1.mul p1) p1 n)
  have hck : k ≤ (PolyBound.const (k + 1)).eval n := by
    have := PolyBound.le_const (k + 1) n; omega
  have hm : k * (p.eval n + 1) ^ 3 ≤
      (((p1.mul p1).mul p1).mul (PolyBound.const (k + 1))).eval n := by
    calc k * (p.eval n + 1) ^ 3 = (p.eval n + 1) ^ 3 * k := Nat.mul_comm _ _
      _ ≤ ((p1.mul p1).mul p1).eval n * (PolyBound.const (k + 1)).eval n := Nat.mul_le_mul hp3 hck
      _ ≤ _ := PolyBound.mul_le _ _ n
  have ha := PolyBound.add_le (((p1.mul p1).mul p1).mul (PolyBound.const (k + 1)))
    (PolyBound.const k) n
  have hck2 := PolyBound.le_const k n
  dsimp only [q]; omega

/-- Elementary quadratic-vs-exponential domination: `m ^ 2 < 2 ^ m` for all `m ≥ 5`. -/
theorem sq_lt_two_pow (m : Nat) (hm : 5 ≤ m) : m ^ 2 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    by_cases hk : 5 ≤ k
    · have hk_lt := ih hk
      have h2k : 2 * k + 1 ≤ k * k := by nlinarith
      calc (k + 1) ^ 2 = k ^ 2 + (2 * k + 1) := by ring
        _ ≤ k ^ 2 + k ^ 2 := by nlinarith
        _ = 2 * k ^ 2 := by ring
        _ < 2 * 2 ^ k := by omega
        _ = 2 ^ (k + 1) := by rw [pow_succ']
    · have hk4 : k = 4 := by omega
      subst hk4; decide

/-- Linear-vs-exponential domination: for any `A`, there exists `Q` with `A * (q + 1) < 2 ^ q`. -/
theorem exists_linear_lt_two_pow (A : Nat) : ∃ Q, ∀ q, Q ≤ q → A * (q + 1) < 2 ^ q := by
  refine ⟨max 5 (2 * A + 1), fun q hq => ?_⟩
  have h5 : 5 ≤ q := le_trans (le_max_left _ _) hq
  have hA : 2 * A + 1 ≤ q := le_trans (le_max_right _ _) hq
  have hsq : q ^ 2 < 2 ^ q := sq_lt_two_pow q h5
  have h1 : A * (q + 1) ≤ A * (2 * q) := Nat.mul_le_mul_left A (by omega)
  have h2 : A * (2 * q) < q * q := by nlinarith
  have h3 : q * q = q ^ 2 := by ring
  omega

/-- Every polynomial bound is eventually strictly dominated by `2 ^ n`. -/
theorem PolyBound.eventually_lt_two_pow (p : PolyBound) :
    ∃ N, ∀ n, N ≤ n → p.eval n < 2 ^ n := by
  set D := p.d + 1
  set A := (2 * p.c + 1) * D
  obtain ⟨Q, hQ⟩ := exists_linear_lt_two_pow A
  refine ⟨D * Q, fun n hn => ?_⟩
  set q := n / D
  have hDpos : 0 < D := Nat.succ_pos p.d
  have hqQ : Q ≤ q := (Nat.le_div_iff_mul_le hDpos).2 (by simpa [Nat.mul_comm] using hn)
  have hlin : A * (q + 1) < 2 ^ q := hQ q hqQ
  have hn_le : n + 1 ≤ D * (q + 1) := by
    have hdiv : n < D * (n / D + 1) := Nat.lt_mul_div_succ n hDpos
    exact hdiv
  have hbase : (2 * p.c + 1) * (n + 1) < 2 ^ q := by
    calc (2 * p.c + 1) * (n + 1) ≤ (2 * p.c + 1) * (D * (q + 1)) := Nat.mul_le_mul_left _ hn_le
      _ = A * (q + 1) := by ring
      _ < 2 ^ q := hlin
  have hpow : ((2 * p.c + 1) * (n + 1)) ^ D < (2 ^ q) ^ D :=
    Nat.pow_lt_pow_left hbase (Nat.ne_of_gt hDpos)
  have h2pow : (2 ^ q) ^ D ≤ 2 ^ n := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self n D)
  have heval_le : p.eval n ≤ ((2 * p.c + 1) * (n + 1)) ^ D := by
    unfold PolyBound.eval
    rw [Nat.mul_pow]
    have h1 : (n + 1) ^ p.d ≤ (n + 1) ^ D :=
      Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_succ p.d)
    have h2 : 2 * p.c + 1 ≤ (2 * p.c + 1) ^ D := Nat.le_self_pow (Nat.ne_of_gt hDpos) (2 * p.c + 1)
    have h3 : 1 ≤ (n + 1) ^ D := Nat.one_le_pow D (n + 1) (Nat.succ_pos n)
    have h4 : p.c ≤ p.c * (n + 1) ^ D := Nat.le_mul_of_pos_right p.c h3
    have h5 : p.c * (n + 1) ^ p.d ≤ p.c * (n + 1) ^ D := Nat.mul_le_mul_left p.c h1
    calc p.c * (n + 1) ^ p.d + p.c
        ≤ p.c * (n + 1) ^ D + p.c * (n + 1) ^ D := Nat.add_le_add h5 h4
      _ = 2 * p.c * (n + 1) ^ D := by ring
      _ ≤ (2 * p.c + 1) * (n + 1) ^ D := Nat.mul_le_mul_right _ (by omega)
      _ ≤ (2 * p.c + 1) ^ D * (n + 1) ^ D := Nat.mul_le_mul_right _ h2
  exact lt_of_le_of_lt heval_le (lt_of_lt_of_le hpow h2pow)

/-- Every polynomial bound is eventually bounded by the quasi-polynomial `n ^ (Nat.log 2 n + 1)`. -/
theorem PolyBound.eventually_le_quasipoly (p : PolyBound) :
    ∃ N, ∀ n, N ≤ n → p.eval n + 1 ≤ n ^ (Nat.log 2 n + 1) := by
  set M := max 4 (2 ^ (p.d + 2) + 2 * p.c + 4)
  refine ⟨M, fun n hn => ?_⟩
  have h4 : 4 ≤ n := le_trans (le_max_left _ _) hn
  have hbig : 2 ^ (p.d + 2) + 2 * p.c + 4 ≤ n := le_trans (le_max_right _ _) hn
  have hlog_ge : p.d + 2 ≤ Nat.log 2 n := by
    have hpow2 : 2 ^ (p.d + 2) ≤ n := by omega
    exact (Nat.le_log_iff_pow_le (by decide) (by omega)).2 hpow2
  have hpow1 : (n + 1) ^ p.d ≤ (2 * n) ^ p.d := Nat.pow_le_pow_left (by omega) p.d
  have h2d : 2 ^ p.d ≤ n := by
    have : 2 ^ p.d ≤ 2 ^ (p.d + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have h2c : 2 * p.c + 2 ≤ n := by
    have : 0 ≤ 2 ^ (p.d + 2) := Nat.zero_le _
    omega
  have h1 : 1 ≤ n ^ p.d := Nat.one_le_pow p.d n (by omega)
  have h2 : p.c * (n + 1) ^ p.d + p.c + 1 ≤ (2 * p.c + 1) * (2 * n) ^ p.d + 1 := by
    have ha : p.c * (n + 1) ^ p.d ≤ p.c * (2 * n) ^ p.d := Nat.mul_le_mul_left p.c hpow1
    have hb : p.c ≤ p.c * (2 * n) ^ p.d :=
      Nat.le_mul_of_pos_right p.c (Nat.one_le_pow p.d (2 * n) (by omega))
    have hc : 2 * p.c * (2 * n) ^ p.d ≤ (2 * p.c + 1) * (2 * n) ^ p.d :=
      Nat.mul_le_mul_right _ (by omega)
    have hsum : p.c * (2 * n) ^ p.d + p.c * (2 * n) ^ p.d = 2 * p.c * (2 * n) ^ p.d := by ring
    omega
  have h3 : (2 * p.c + 1) * (2 * n) ^ p.d + 1 ≤ (2 * p.c + 2) * (2 ^ p.d * n ^ p.d) := by
    rw [Nat.mul_pow]
    have hpos : 1 ≤ 2 ^ p.d * n ^ p.d := Nat.mul_pos (Nat.pow_pos (by decide)) h1
    nlinarith
  have h4' : (2 * p.c + 2) * (2 ^ p.d * n ^ p.d) ≤ n * (n * n ^ p.d) :=
    Nat.mul_le_mul h2c (Nat.mul_le_mul_right _ h2d)
  have h5 : n * (n * n ^ p.d) = n ^ (p.d + 2) := by
    rw [show p.d + 2 = (p.d + 1) + 1 by rfl, pow_succ', pow_succ']
  have h6 : n ^ (p.d + 2) ≤ n ^ (Nat.log 2 n + 1) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  unfold PolyBound.eval
  calc p.c * (n + 1) ^ p.d + p.c + 1
      ≤ (2 * p.c + 1) * (2 * n) ^ p.d + 1 := h2
    _ ≤ (2 * p.c + 2) * (2 ^ p.d * n ^ p.d) := h3
    _ ≤ n * (n * n ^ p.d) := h4'
    _ = n ^ (p.d + 2) := h5
    _ ≤ n ^ (Nat.log 2 n + 1) := h6

/-! ## Section 3: Concrete Fan-in-2 Boolean Circuits, Encoding, and `InPPoly` -/

/-- Standard fan-in-2 straight-line gate operation. -/
inductive BoolGate : Type where
  -- Constant `false` gate.
  | constFalse : BoolGate
  -- Constant `true` gate.
  | constTrue : BoolGate
  -- Reads input bit `j`.
  | input : Nat → BoolGate
  -- Logical negation of prior wire `a`.
  | notGate : Nat → BoolGate
  -- Logical conjunction of prior wires `a` and `b`.
  | andGate : Nat → Nat → BoolGate
  -- Logical disjunction of prior wires `a` and `b`.
  | orGate : Nat → Nat → BoolGate
  deriving DecidableEq, Repr

/-- Evaluates a single `BoolGate` on input `x` and prior gate values `vals`. -/
def BoolGate.eval (x : Word) (vals : List Bool) : BoolGate → Bool
  | .constFalse => false
  | .constTrue => true
  | .input j => x.getD j false
  | .notGate a => !(vals.getD a false)
  | .andGate a b => vals.getD a false && vals.getD b false
  | .orGate a b => vals.getD a false || vals.getD b false

/-- A concrete fan-in-2 straight-line Boolean circuit. -/
structure Circuit where
  -- Ordered list of gates; the last gate produces the circuit output.
  gates : List BoolGate
  deriving DecidableEq, Repr

/-- Number of gates in a circuit. -/
def Circuit.size (C : Circuit) : Nat := C.gates.length

/-- Evaluates all gate wires sequentially on input `x`, accumulating outputs left-to-right. -/
def evalGatesAcc (x : Word) : List Bool → List BoolGate → List Bool
  | vals, [] => vals
  | vals, g :: gs => evalGatesAcc x (vals ++ [g.eval x vals]) gs

/-- Returns the full wire-value vector produced by `C` on input `x`. -/
def Circuit.evalWires (C : Circuit) (x : Word) : List Bool :=
  evalGatesAcc x [] C.gates

/-- Evaluates circuit `C` on input word `x` (empty circuit evaluates to `false`). -/
def Circuit.eval (C : Circuit) (x : Word) : Bool :=
  (C.evalWires x).getLastD false

/-- Helper: `getLastD` on `xs ++ [a]` always returns `a`. -/
theorem getLastD_append_singleton {α : Type} (xs : List α) (a d : α) :
    (xs ++ [a]).getLastD d = a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp [List.getLastD]

/-- Helper: `getLastD` on a nonempty list `b :: bs` equals `getD bs.length false`. -/
theorem getLastD_cons_eq_getD (b : Bool) (bs : List Bool) :
    (b :: bs).getLastD false = (b :: bs).getD bs.length false := by
  induction bs generalizing b with
  | nil => rfl
  | cons b' bs' ih =>
    have h1 : (b :: b' :: bs').getLastD false = (b' :: bs').getLastD false := rfl
    have h2 : (b :: b' :: bs').getD (b' :: bs').length false = (b' :: bs').getD bs'.length false := by
      simp [List.getD]
    rw [h1, h2, ih b']

/-- Exact length of `evalGatesAcc x vals gs`. -/
theorem evalGatesAcc_length (x : Word) (vals : List Bool) (gs : List BoolGate) :
    (evalGatesAcc x vals gs).length = vals.length + gs.length := by
  induction gs generalizing vals with
  | nil => simp [evalGatesAcc]
  | cons g gs ih =>
    rw [evalGatesAcc, ih, List.length_append, List.length_singleton, List.length_cons]
    omega

/-- Composition law for `evalGatesAcc` over concatenated gate lists. -/
theorem evalGatesAcc_append (x : Word) (vals : List Bool) (gs₁ gs₂ : List BoolGate) :
    evalGatesAcc x vals (gs₁ ++ gs₂) = evalGatesAcc x (evalGatesAcc x vals gs₁) gs₂ := by
  induction gs₁ generalizing vals with
  | nil => rfl
  | cons g gs ih => simp [evalGatesAcc, ih]

/-- `C.evalWires x` has length `C.size`. -/
@[simp] theorem Circuit.evalWires_length (C : Circuit) (x : Word) :
    (C.evalWires x).length = C.size := by
  simp [Circuit.evalWires, Circuit.size, evalGatesAcc_length]

/-- Reading the last gate output of a nonempty circuit equals `getD (C.size - 1) false`. -/
theorem Circuit.eval_eq_getD_last (C : Circuit) (x : Word) (hne : 0 < C.size) :
    C.eval x = (C.evalWires x).getD (C.size - 1) false := by
  unfold Circuit.eval
  have hlen : (C.evalWires x).length = C.size := C.evalWires_length x
  cases h : C.evalWires x with
  | nil => rw [h] at hlen; simp at hlen; omega
  | cons b bs =>
    rw [h] at hlen
    simp only [List.length_cons] at hlen
    have hidx : C.size - 1 = bs.length := by omega
    rw [hidx]
    exact getLastD_cons_eq_getD b bs

/-- Well-formedness of a single gate at wire index `idx` for `n`-bit inputs. -/
def BoolGate.WellFormed (n idx : Nat) : BoolGate → Prop
  | .constFalse => True
  | .constTrue => True
  | .input j => j < n
  | .notGate a => a < idx
  | .andGate a b => a < idx ∧ b < idx
  | .orGate a b => a < idx ∧ b < idx

/-- Decidable check for `BoolGate.WellFormed`. -/
def BoolGate.wellFormedBool (n idx : Nat) : BoolGate → Bool
  | .constFalse => true
  | .constTrue => true
  | .input j => decide (j < n)
  | .notGate a => decide (a < idx)
  | .andGate a b => decide (a < idx) && decide (b < idx)
  | .orGate a b => decide (a < idx) && decide (b < idx)

/-- `BoolGate.wellFormedBool` reflects `BoolGate.WellFormed`. -/
theorem BoolGate.wellFormedBool_iff (n idx : Nat) (g : BoolGate) :
    g.wellFormedBool n idx = true ↔ g.WellFormed n idx := by
  cases g <;> simp [BoolGate.wellFormedBool, BoolGate.WellFormed]

/-- A circuit is well-formed on `n` inputs if it is nonempty and every gate obeys DAG bounds. -/
def Circuit.WellFormed (n : Nat) (C : Circuit) : Prop :=
  0 < C.gates.length ∧
    ∀ i (hi : i < C.gates.length), (C.gates[i]'hi).WellFormed n i

/-- Shifts all internal wire indices of a gate by `off`, leaving input indices unchanged. -/
def BoolGate.shift (off : Nat) : BoolGate → BoolGate
  | .constFalse => .constFalse
  | .constTrue => .constTrue
  | .input j => .input j
  | .notGate a => .notGate (a + off)
  | .andGate a b => .andGate (a + off) (b + off)
  | .orGate a b => .orGate (a + off) (b + off)

/-- Shifting a well-formed gate by `off` preserves well-formedness at `idx + off`. -/
theorem BoolGate.WellFormed.shift {n idx : Nat} {g : BoolGate}
    (hg : g.WellFormed n idx) (off : Nat) :
    (g.shift off).WellFormed n (idx + off) := by
  cases g with
  | constFalse | constTrue => trivial
  | input _ => exact hg
  | notGate a => simp [BoolGate.shift, BoolGate.WellFormed] at hg ⊢; omega
  | andGate a b => simp [BoolGate.shift, BoolGate.WellFormed] at hg ⊢; omega
  | orGate a b => simp [BoolGate.shift, BoolGate.WellFormed] at hg ⊢; omega

/-- Evaluating shifted gates starting after a prefix `pre` appends the exact unshifted wire values. -/
theorem evalGatesAcc_shift (x : Word) (pre vals : List Bool) (gs : List BoolGate) :
    evalGatesAcc x (pre ++ vals) (gs.map (BoolGate.shift pre.length)) =
      pre ++ evalGatesAcc x vals gs := by
  induction gs generalizing vals with
  | nil => simp [evalGatesAcc]
  | cons g gs ih =>
    simp only [List.map_cons, evalGatesAcc]
    have hstep : (g.shift pre.length).eval x (pre ++ vals) = g.eval x vals := by
      cases g with
      | constFalse | constTrue | input _ => rfl
      | notGate a =>
        simp [BoolGate.shift, BoolGate.eval, List.getD,
          Nat.add_comm a pre.length, List.getElem?_append_right (Nat.le_add_right pre.length a)]
      | andGate a b =>
        simp [BoolGate.shift, BoolGate.eval, List.getD,
          Nat.add_comm a pre.length, Nat.add_comm b pre.length,
          List.getElem?_append_right (Nat.le_add_right pre.length a),
          List.getElem?_append_right (Nat.le_add_right pre.length b)]
      | orGate a b =>
        simp [BoolGate.shift, BoolGate.eval, List.getD,
          Nat.add_comm a pre.length, Nat.add_comm b pre.length,
          List.getElem?_append_right (Nat.le_add_right pre.length a),
          List.getElem?_append_right (Nat.le_add_right pre.length b)]
    rw [hstep, List.append_assoc]
    exact ih (vals ++ [g.eval x vals])

/-- Appends a single identity copy of the current last gate, increasing size by `1`. -/
def Circuit.padStep (C : Circuit) : Circuit :=
  ⟨C.gates ++ [.andGate (C.gates.length - 1) (C.gates.length - 1)]⟩

/-- `padStep` preserves evaluation on every nonempty circuit. -/
theorem Circuit.eval_padStep (C : Circuit) (x : Word) (hne : 0 < C.size) :
    C.padStep.eval x = C.eval x := by
  unfold Circuit.padStep
  have h1 : (Circuit.mk (C.gates ++ [.andGate (C.gates.length - 1) (C.gates.length - 1)])).evalWires x =
      C.evalWires x ++ [(C.evalWires x).getD (C.gates.length - 1) false &&
        (C.evalWires x).getD (C.gates.length - 1) false] := by
    simp [Circuit.evalWires, evalGatesAcc_append, evalGatesAcc, BoolGate.eval]
  unfold Circuit.eval
  rw [h1, getLastD_append_singleton, Bool.and_self]
  exact (C.eval_eq_getD_last x hne).symm

/-- `padStep` preserves `Circuit.WellFormed n`. -/
theorem Circuit.WellFormed.padStep {n : Nat} {C : Circuit} (hC : C.WellFormed n) :
    C.padStep.WellFormed n := by
  rcases hC with ⟨hpos, hgates⟩
  refine ⟨by simp [Circuit.padStep], fun i hi => ?_⟩
  simp only [Circuit.padStep, List.length_append, List.length_singleton] at hi
  by_cases hlt : i < C.gates.length
  · simpa [Circuit.padStep, List.getElem_append_left hlt] using hgates i hlt
  · have hiEq : i = C.gates.length := by omega
    subst hiEq
    simp only [Circuit.padStep, List.getElem_append_right le_rfl, Nat.sub_self,
      List.getElem_singleton, BoolGate.WellFormed]
    omega

/-- Applies `Circuit.padStep` `k` times. -/
def Circuit.padSteps (C : Circuit) : Nat → Circuit
  | 0 => C
  | k + 1 => (C.padSteps k).padStep

/-- Pads a circuit with identity copies of its last gate up to target size `s`. -/
def Circuit.padTo (C : Circuit) (s : Nat) : Circuit :=
  C.padSteps (s - C.gates.length)

/-- `C.padTo s` has exact size `s` whenever `C.size ≤ s`. -/
theorem Circuit.size_padTo (C : Circuit) (s : Nat) (hle : C.size ≤ s) :
    (C.padTo s).size = s := by
  unfold Circuit.padTo
  have hrec : ∀ k, (C.padSteps k).size = C.size + k := by
    intro k
    induction k with
    | zero => rfl
    | succ m ih => simp [Circuit.padSteps, Circuit.padStep, Circuit.size] at ih ⊢; omega
  rw [hrec]
  simp only [Circuit.size] at hle ⊢
  omega

/-- `C.padTo s` preserves evaluation whenever `0 < C.size`. -/
theorem Circuit.eval_padTo (C : Circuit) (s : Nat) (x : Word) (hne : 0 < C.size) :
    (C.padTo s).eval x = C.eval x := by
  unfold Circuit.padTo
  have hrec : ∀ k, (C.padSteps k).eval x = C.eval x ∧ 0 < (C.padSteps k).size := by
    intro k
    induction k with
    | zero => exact ⟨rfl, hne⟩
    | succ m ih =>
      exact ⟨(Circuit.eval_padStep _ x ih.2).trans ih.1,
        by simp [Circuit.padSteps, Circuit.padStep, Circuit.size]⟩
  exact (hrec (s - C.gates.length)).1

/-- `C.padTo s` preserves `Circuit.WellFormed n`. -/
theorem Circuit.WellFormed.padTo {n : Nat} {C : Circuit} (hC : C.WellFormed n) (s : Nat) :
    (C.padTo s).WellFormed n := by
  unfold Circuit.padTo
  have hrec : ∀ k, (C.padSteps k).WellFormed n := by
    intro k
    induction k with
    | zero => exact hC
    | succ m ih => exact ih.padStep
  exact hrec (s - C.gates.length)

/-- Bit-width for encoding wire and input indices in a size-`s` circuit on `n` inputs. -/
def wireBits (n s : Nat) : Nat := Nat.log 2 (n + s + 1) + 1

/-- Bit-width of a single encoded gate for `(n, s)`. -/
def gateBits (n s : Nat) : Nat := 3 + 2 * wireBits n s

/-- Fixed bit-length of a canonical size-`s` circuit encoding on `n` inputs. -/
def circuitEncLen (n s : Nat) : Nat := s * gateBits n s

/-- Every index `k ≤ n + s` satisfies `k < 2 ^ wireBits n s`. -/
theorem lt_two_pow_wireBits {n s k : Nat} (hk : k ≤ n + s) : k < 2 ^ wireBits n s := by
  unfold wireBits
  have hlt := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + s + 1)
  omega

/-- Encodes a single `BoolGate` into `gateBits n s` bits. -/
def encodeGate (n s : Nat) : BoolGate → Word
  | .constFalse => natToBitsFixed 3 0 ++ natToBitsFixed (wireBits n s) 0 ++
      natToBitsFixed (wireBits n s) 0
  | .constTrue => natToBitsFixed 3 1 ++ natToBitsFixed (wireBits n s) 0 ++
      natToBitsFixed (wireBits n s) 0
  | .input j => natToBitsFixed 3 2 ++ natToBitsFixed (wireBits n s) j ++
      natToBitsFixed (wireBits n s) 0
  | .notGate a => natToBitsFixed 3 3 ++ natToBitsFixed (wireBits n s) a ++
      natToBitsFixed (wireBits n s) 0
  | .andGate a b => natToBitsFixed 3 4 ++ natToBitsFixed (wireBits n s) a ++
      natToBitsFixed (wireBits n s) b
  | .orGate a b => natToBitsFixed 3 5 ++ natToBitsFixed (wireBits n s) a ++
      natToBitsFixed (wireBits n s) b

/-- `encodeGate n s g` always has length `gateBits n s`. -/
@[simp] theorem encodeGate_length (n s : Nat) (g : BoolGate) :
    (encodeGate n s g).length = gateBits n s := by
  cases g <;> (simp [encodeGate, gateBits]; omega)

/-- Decodes a single `gateBits n s`-bit word at gate index `idx`, checking well-formedness. -/
def decodeGate (n s idx : Nat) (w : Word) : Option BoolGate :=
  if w.length = gateBits n s then
    let wb := wireBits n s
    let op := bitsToNat (w.take 3)
    let a := bitsToNat ((w.drop 3).take wb)
    let b := bitsToNat (w.drop (3 + wb))
    let cand : Option BoolGate :=
      match op with
      | 0 => if a = 0 ∧ b = 0 then some .constFalse else none
      | 1 => if a = 0 ∧ b = 0 then some .constTrue else none
      | 2 => if b = 0 then some (.input a) else none
      | 3 => if b = 0 then some (.notGate a) else none
      | 4 => some (.andGate a b)
      | 5 => some (.orGate a b)
      | _ => none
    match cand with
    | some g => if g.wellFormedBool n idx then some g else none
    | none => none
  else none

/-- `decodeGate` is a left inverse to `encodeGate` on well-formed gates with `idx < s`. -/
theorem decodeGate_encodeGate (n s idx : Nat) (g : BoolGate)
    (hidx : idx < s) (hwf : g.WellFormed n idx) :
    decodeGate n s idx (encodeGate n s g) = some g := by
  unfold decodeGate
  simp only [encodeGate_length, ↓reduceIte]
  have hwfB : g.wellFormedBool n idx = true := (BoolGate.wellFormedBool_iff n idx g).2 hwf
  have htake3 : ∀ op a b,
      ((natToBitsFixed 3 op ++ natToBitsFixed (wireBits n s) a ++
        natToBitsFixed (wireBits n s) b).take 3) = natToBitsFixed 3 op := fun op a b => by
    rw [List.append_assoc, List.take_left' (natToBitsFixed_length 3 op)]
  have hmid : ∀ op a b,
      (((natToBitsFixed 3 op ++ natToBitsFixed (wireBits n s) a ++
        natToBitsFixed (wireBits n s) b).drop 3).take (wireBits n s)) =
      natToBitsFixed (wireBits n s) a := fun op a b => by
    rw [List.append_assoc, List.drop_left' (natToBitsFixed_length 3 op),
      List.take_left' (natToBitsFixed_length (wireBits n s) a)]
  have htail : ∀ op a b,
      ((natToBitsFixed 3 op ++ natToBitsFixed (wireBits n s) a ++
        natToBitsFixed (wireBits n s) b).drop (3 + wireBits n s)) =
      natToBitsFixed (wireBits n s) b := fun op a b => by
    have hlen12 : (natToBitsFixed 3 op ++ natToBitsFixed (wireBits n s) a).length =
        3 + wireBits n s := by simp
    rw [List.drop_left' hlen12]
  have h0 : 0 < 2 ^ wireBits n s := Nat.pow_pos (by decide)
  cases g with
  | constFalse =>
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 0 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) 0 h0, and_self, ↓reduceIte, hwfB]
  | constTrue =>
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 1 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) 0 h0, and_self, ↓reduceIte, hwfB]
  | input j =>
    have hj : j < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 2 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) j hj,
      bitsToNat_natToBitsFixed (wireBits n s) 0 h0, ↓reduceIte, hwfB]
  | notGate a =>
    have ha : a < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 3 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) a ha,
      bitsToNat_natToBitsFixed (wireBits n s) 0 h0, ↓reduceIte, hwfB]
  | andGate a b =>
    have ha : a < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    have hb : b < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 4 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) a ha,
      bitsToNat_natToBitsFixed (wireBits n s) b hb, hwfB, ↓reduceIte]
  | orGate a b =>
    have ha : a < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    have hb : b < 2 ^ wireBits n s := lt_two_pow_wireBits (by simp [BoolGate.WellFormed] at hwf; omega)
    simp only [encodeGate, htake3, hmid, htail, bitsToNat_natToBitsFixed 3 5 (by decide),
      bitsToNat_natToBitsFixed (wireBits n s) a ha,
      bitsToNat_natToBitsFixed (wireBits n s) b hb, hwfB, ↓reduceIte]

/-- Any gate successfully returned by `decodeGate n s idx w` is well-formed at `(n, idx)`. -/
theorem decodeGate_wellFormed {n s idx : Nat} {w : Word} {g : BoolGate}
    (h : decodeGate n s idx w = some g) : g.WellFormed n idx := by
  unfold decodeGate at h
  split_ifs at h with hlen
  dsimp only at h
  split at h
  · rename_i g' _
    split_ifs at h with hwfB
    injection h with hg; subst hg
    exact (BoolGate.wellFormedBool_iff n idx g').1 hwfB
  · cases h

/-- Encodes a gate list into a fixed-width bitstring. -/
def encodeGates (n s : Nat) : List BoolGate → Word
  | [] => []
  | g :: gs => encodeGate n s g ++ encodeGates n s gs

/-- `encodeGates n s gs` has length `gs.length * gateBits n s`. -/
@[simp] theorem encodeGates_length (n s : Nat) (gs : List BoolGate) :
    (encodeGates n s gs).length = gs.length * gateBits n s := by
  induction gs with
  | nil => simp [encodeGates]
  | cons g gs ih =>
    simp only [encodeGates, List.length_append, encodeGate_length, ih, List.length_cons]
    ring

/-- Decodes `k` consecutive gates starting from wire index `idx`. -/
def decodeGatesAux (n s : Nat) : Nat → Nat → Word → Option (List BoolGate)
  | 0, _, w => if w = [] then some [] else none
  | k + 1, idx, w =>
    let gb := gateBits n s
    match decodeGate n s idx (w.take gb) with
    | none => none
    | some g =>
      match decodeGatesAux n s k (idx + 1) (w.drop gb) with
      | none => none
      | some gs => some (g :: gs)

/-- Round-trip soundness of `decodeGatesAux` on `encodeGates`. -/
theorem decodeGatesAux_encodeGates (n s idx : Nat) (gs : List BoolGate)
    (hlen : idx + gs.length ≤ s)
    (hwf : ∀ i (hi : i < gs.length), (gs[i]'hi).WellFormed n (idx + i)) :
    decodeGatesAux n s gs.length idx (encodeGates n s gs) = some gs := by
  induction gs generalizing idx with
  | nil => simp [encodeGates, decodeGatesAux]
  | cons g gs ih =>
    simp only [List.length_cons, encodeGates, decodeGatesAux,
      List.take_left' (encodeGate_length n s g), List.drop_left' (encodeGate_length n s g)]
    have hg0 : g.WellFormed n idx := by simpa using hwf 0 (Nat.succ_pos _)
    have hidx_lt : idx < s := by simp only [List.length_cons] at hlen; omega
    rw [decodeGate_encodeGate n s idx g hidx_lt hg0]
    rw [ih (idx + 1) (by simp only [List.length_cons] at hlen; omega) (fun i hi => by
      have h' := hwf (i + 1) (Nat.succ_lt_succ hi)
      simpa [Nat.add_assoc, Nat.add_comm 1 i] using h')]

/-- Any gate list decoded by `decodeGatesAux` has exact length `k` and well-formed gates. -/
theorem decodeGatesAux_sound (n s : Nat) :
    ∀ (k idx : Nat) (w : Word) (gs : List BoolGate),
      decodeGatesAux n s k idx w = some gs →
      gs.length = k ∧
        w.length = k * gateBits n s ∧
        ∀ i (hi : i < gs.length), (gs[i]'hi).WellFormed n (idx + i)
  | 0, _, w, gs, h => by
    unfold decodeGatesAux at h
    split_ifs at h with hw
    injection h with hgs; subst hw hgs
    exact ⟨rfl, by simp, fun i hi => by simp at hi⟩
  | k + 1, idx, w, gs, h => by
    unfold decodeGatesAux at h
    dsimp only at h
    cases hg : decodeGate n s idx (w.take (gateBits n s)) with
    | none => rw [hg] at h; cases h
    | some g =>
      rw [hg] at h
      cases hrest : decodeGatesAux n s k (idx + 1) (w.drop (gateBits n s)) with
      | none => rw [hrest] at h; cases h
      | some gs' =>
        rw [hrest] at h
        injection h with hgs; subst hgs
        have ⟨hlen', hwlen', hwf'⟩ := decodeGatesAux_sound n s k (idx + 1) _ gs' hrest
        have hgwf : g.WellFormed n idx := decodeGate_wellFormed hg
        have htake_len : (w.take (gateBits n s)).length = gateBits n s := by
          unfold decodeGate at hg; split_ifs at hg with hl; exact hl
        have hw_ge : gateBits n s ≤ w.length := by rw [List.length_take] at htake_len; omega
        refine ⟨by simp [hlen'], ?_, ?_⟩
        · have hdrop_len : (w.drop (gateBits n s)).length = w.length - gateBits n s := by simp
          rw [hwlen'] at hdrop_len
          have : (k + 1) * gateBits n s = k * gateBits n s + gateBits n s := by ring
          omega
        · intro i hi
          cases i with
          | zero => simpa using hgwf
          | succ j =>
            have hj : j < gs'.length := by simp at hi; omega
            simpa [Nat.add_assoc, Nat.add_comm 1 j] using hwf' j hj

/-- Encodes a circuit `C` into a canonical `circuitEncLen n s`-bit word (padding to size `s`). -/
def encodeCircuit (n s : Nat) (C : Circuit) : Word :=
  encodeGates n s (C.padTo s).gates

/-- Decodes a canonical size-`s` circuit encoding on `n` inputs, rejecting malformed encodings. -/
def decodeCircuit (n s : Nat) (e : Word) : Option Circuit :=
  if s = 0 then none
  else if e.length = circuitEncLen n s then
    (decodeGatesAux n s s 0 e).map Circuit.mk
  else none

/-- `encodeCircuit n s C` has exact length `circuitEncLen n s` when `C.size ≤ s`. -/
theorem encodeCircuit_length (n s : Nat) (C : Circuit) (hle : C.size ≤ s) :
    (encodeCircuit n s C).length = circuitEncLen n s := by
  unfold encodeCircuit circuitEncLen
  rw [encodeGates_length]
  have hsz := C.size_padTo s hle
  unfold Circuit.size at hsz; rw [hsz]

/-- Round-trip decoding of `encodeCircuit` returns the padded circuit `C.padTo s`. -/
theorem decodeCircuit_encodeCircuit (n s : Nat) (C : Circuit)
    (hwf : C.WellFormed n) (hle : C.size ≤ s) :
    decodeCircuit n s (encodeCircuit n s C) = some (C.padTo s) := by
  have hspos : s ≠ 0 := by rcases hwf with ⟨hpos, _⟩; simp only [Circuit.size] at hle; omega
  unfold decodeCircuit
  simp only [hspos, ↓reduceIte, encodeCircuit_length n s C hle]
  have hpad_wf : (C.padTo s).WellFormed n := hwf.padTo s
  have hpad_sz : (C.padTo s).gates.length = s := C.size_padTo s hle
  unfold encodeCircuit
  have hdec := decodeGatesAux_encodeGates n s 0 (C.padTo s).gates
    (by omega) (fun i hi => by simpa using hpad_wf.2 i hi)
  rw [hpad_sz] at hdec
  simp [hdec]

/-- Every circuit decoded by `decodeCircuit n s e` is well-formed of exact size `s`. -/
theorem decodeCircuit_sound {n s : Nat} {e : Word} {C : Circuit}
    (h : decodeCircuit n s e = some C) :
    C.WellFormed n ∧ C.size = s ∧ e.length = circuitEncLen n s := by
  unfold decodeCircuit at h
  split_ifs at h with hs0 hlen
  cases hgs : decodeGatesAux n s s 0 e with
  | none => rw [hgs] at h; cases h
  | some gs =>
    rw [hgs] at h
    simp only [Option.map_some, Option.some.injEq] at h; subst h
    have ⟨hsz, _, hwf⟩ := decodeGatesAux_sound n s s 0 e gs hgs
    have hpos : 0 < gs.length := by rw [hsz]; omega
    exact ⟨⟨hpos, fun i hi => by simpa using hwf i hi⟩, hsz, hlen⟩

/-- Boolean check whether `e` is a valid canonical size-`s` circuit encoding on `n` inputs. -/
def isValidCircuitEnc (n s : Nat) (e : Word) : Bool := (decodeCircuit n s e).isSome

/-- Evaluates an encoded circuit `e` for `(n, s)` on input `x` (returns `false` if invalid). -/
def evalEncodedCircuit (n s : Nat) (e x : Word) : Bool :=
  match decodeCircuit n s e with
  | none => false
  | some C => C.eval x

/-- Polynomial upper bound on `circuitEncLen n s`. -/
theorem circuitEncLen_le (n s : Nat) : circuitEncLen n s ≤ s * (2 * n + 2 * s + 7) := by
  unfold circuitEncLen gateBits wireBits
  have hlog := Nat.log_le_self 2 (n + s + 1)
  exact Nat.mul_le_mul_left s (by omega)

/-- Polynomial bound dominating `circuitEncLen k (p.eval n)` for all `k ≤ n`. -/
theorem circuitEncLen_poly_bound (p : PolyBound) :
    ∃ B : PolyBound, ∀ n k, k ≤ n → circuitEncLen k (p.eval n) ≤ B.eval n := by
  let B : PolyBound :=
    p.mul (((PolyBound.linear 2).add (p.mul (PolyBound.const 2))).add (PolyBound.const 7))
  refine ⟨B, fun n k hk => ?_⟩
  have h1 := circuitEncLen_le k (p.eval n)
  have hlin2 : 2 * n ≤ (PolyBound.linear 2).eval n := by
    simp [PolyBound.linear, PolyBound.eval]; omega
  have h2p : 2 * p.eval n ≤ (p.mul (PolyBound.const 2)).eval n := by
    have hm := PolyBound.mul_le p (PolyBound.const 2) n
    have hc2 := PolyBound.le_const 2 n
    have : p.eval n * 2 ≤ p.eval n * (PolyBound.const 2).eval n := Nat.mul_le_mul_left _ hc2
    omega
  have ha1 := PolyBound.add_le (PolyBound.linear 2) (p.mul (PolyBound.const 2)) n
  have ha2 := PolyBound.add_le
    ((PolyBound.linear 2).add (p.mul (PolyBound.const 2))) (PolyBound.const 7) n
  have hc7 := PolyBound.le_const 7 n
  have hmul := PolyBound.mul_le p
    (((PolyBound.linear 2).add (p.mul (PolyBound.const 2))).add (PolyBound.const 7)) n
  exact le_trans h1 (le_trans (Nat.mul_le_mul_left _ (by omega)) hmul)

/-- Constant-`false` 1-gate circuit. -/
def constFalseCircuit : Circuit := ⟨[.constFalse]⟩

/-- Constant-`true` 1-gate circuit. -/
def constTrueCircuit : Circuit := ⟨[.constTrue]⟩

/-- `constFalseCircuit` is well-formed and evaluates to `false`. -/
theorem constFalseCircuit_spec (n : Nat) (x : Word) :
    constFalseCircuit.WellFormed n ∧ constFalseCircuit.size = 1 ∧
      constFalseCircuit.eval x = false := by
  refine ⟨⟨by decide, fun i hi => ?_⟩, rfl, rfl⟩
  have : i = 0 := by simp [constFalseCircuit] at hi; omega
  subst this; trivial

/-- `constTrueCircuit` is well-formed and evaluates to `true`. -/
theorem constTrueCircuit_spec (n : Nat) (x : Word) :
    constTrueCircuit.WellFormed n ∧ constTrueCircuit.size = 1 ∧
      constTrueCircuit.eval x = true := by
  refine ⟨⟨by decide, fun i hi => ?_⟩, rfl, rfl⟩
  have : i = 0 := by simp [constTrueCircuit] at hi; omega
  subst this; trivial

/-- Builds the gates checking that `x` matches `w` on positions `0, ..., k - 1`. -/
def eqCircuitAux (w : Word) : Nat → List BoolGate
  | 0 => [.constTrue]
  | k + 1 =>
    let prev := eqCircuitAux w k
    let prevOut := prev.length - 1
    if w.getD k false then
      prev ++ [.input k, .andGate prevOut prev.length]
    else
      prev ++ [.input k, .notGate prev.length, .andGate prevOut (prev.length + 1)]

/-- Circuit testing equality `x = w` on `{0, 1}^n`. -/
def eqCircuit (n : Nat) (w : Word) : Circuit := ⟨eqCircuitAux w n⟩

/-- Size bound for `eqCircuitAux w k`: `1 ≤ length ≤ 3 * k + 1`. -/
theorem eqCircuitAux_length_bounds (w : Word) (k : Nat) :
    1 ≤ (eqCircuitAux w k).length ∧ (eqCircuitAux w k).length ≤ 3 * k + 1 := by
  induction k with
  | zero => simp [eqCircuitAux]
  | succ k ih => unfold eqCircuitAux; split_ifs <;> (simp; omega)

/-- Well-formedness of `eqCircuitAux w k` when `k ≤ n`. -/
theorem eqCircuitAux_wellFormed (n : Nat) (w : Word) :
    ∀ k, k ≤ n → (Circuit.mk (eqCircuitAux w k)).WellFormed n
  | 0, _ => (constTrueCircuit_spec n []).1
  | k + 1, hk => by
    have ⟨hpos, hprev⟩ := eqCircuitAux_wellFormed n w k (by omega)
    unfold eqCircuitAux
    split_ifs with hb
    · refine ⟨by simp, fun i hi => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases h1 : i < (eqCircuitAux w k).length
      · rw [List.getElem_append_left h1]; exact hprev i h1
      · by_cases h2 : i = (eqCircuitAux w k).length
        · subst h2
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero, BoolGate.WellFormed]
          omega
        · have h3 : i = (eqCircuitAux w k).length + 1 := by omega
          subst h3
          rw [List.getElem_append_right (Nat.le_succ _)]
          have hsub : (eqCircuitAux w k).length + 1 - (eqCircuitAux w k).length = 1 := by omega
          simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, BoolGate.WellFormed]
          omega
    · refine ⟨by simp, fun i hi => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil] at hi
      by_cases h1 : i < (eqCircuitAux w k).length
      · rw [List.getElem_append_left h1]; exact hprev i h1
      · by_cases h2 : i = (eqCircuitAux w k).length
        · subst h2
          rw [List.getElem_append_right le_rfl]
          simp only [Nat.sub_self, List.getElem_cons_zero, BoolGate.WellFormed]
          omega
        · by_cases h3 : i = (eqCircuitAux w k).length + 1
          · subst h3
            rw [List.getElem_append_right (Nat.le_succ _)]
            have hsub : (eqCircuitAux w k).length + 1 - (eqCircuitAux w k).length = 1 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, BoolGate.WellFormed]
            omega
          · have h4 : i = (eqCircuitAux w k).length + 2 := by omega
            subst h4
            rw [List.getElem_append_right (by omega : (eqCircuitAux w k).length ≤ _)]
            have hsub : (eqCircuitAux w k).length + 2 - (eqCircuitAux w k).length = 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_cons_zero, BoolGate.WellFormed]
            omega

/-- Evaluation soundness of `eqCircuitAux w k`. -/
theorem eqCircuitAux_eval (w x : Word) :
    ∀ k, (Circuit.mk (eqCircuitAux w k)).eval x = true ↔
      ∀ j, j < k → x.getD j false = w.getD j false
  | 0 => by simp [eqCircuitAux, Circuit.eval, Circuit.evalWires, evalGatesAcc, BoolGate.eval]
  | k + 1 => by
    have ih := eqCircuitAux_eval w x k
    set prev := eqCircuitAux w k
    have hpos : 0 < prev.length := (eqCircuitAux_length_bounds w k).1
    have hprev_len : (evalGatesAcc x [] prev).length = prev.length := by
      simp [evalGatesAcc_length]
    have hprev_eval : (evalGatesAcc x [] prev).getD (prev.length - 1) false =
        (Circuit.mk prev).eval x := (Circuit.eval_eq_getD_last ⟨prev⟩ x hpos).symm
    have hget_end : ∀ (vs : List Bool) (b : Bool), (vs ++ [b]).getD vs.length false = b := by
      intro vs b; simp [List.getD]
    have hget_lt : ∀ (vs ext : List Bool) {i : Nat}, i < vs.length →
        (vs ++ ext).getD i false = vs.getD i false := by
      intro vs ext i hi; simp [List.getD, List.getElem?_append_left hi]
    unfold eqCircuitAux
    split_ifs with hb
    · have hw : (Circuit.mk (prev ++ [.input k, .andGate (prev.length - 1) prev.length])).eval x =
          ((Circuit.mk prev).eval x && x.getD k false) := by
        unfold Circuit.eval Circuit.evalWires
        rw [evalGatesAcc_append]
        set vs := evalGatesAcc x [] prev
        have hvs_len : vs.length = prev.length := hprev_len
        have hvs_eval : vs.getD (prev.length - 1) false = (Circuit.mk prev).eval x := hprev_eval
        simp only [evalGatesAcc, BoolGate.eval]
        rw [getLastD_append_singleton,
          hget_lt vs [x.getD k false] (by omega), hvs_eval]
        have he1 : (vs ++ [x.getD k false]).getD prev.length false = x.getD k false := by
          rw [← hvs_len]; exact hget_end vs (x.getD k false)
        rw [he1]; rfl
      change (Circuit.mk (prev ++ [.input k, .andGate (prev.length - 1) prev.length])).eval x = true ↔ _
      rw [hw, Bool.and_eq_true, ih]
      exact ⟨fun ⟨h1, h2⟩ j hj => by
          by_cases hjk : j < k
          · exact h1 j hjk
          · have : j = k := by omega
            subst this; rw [hb, h2],
        fun hall => ⟨fun j hj => hall j (by omega), by rw [hall k (Nat.lt_succ_self k), hb]⟩⟩
    · have hbf : w.getD k false = false := by cases h : w.getD k false <;> simp_all
      have hw : (Circuit.mk (prev ++ [.input k, .notGate prev.length,
          .andGate (prev.length - 1) (prev.length + 1)])).eval x =
          ((Circuit.mk prev).eval x && !(x.getD k false)) := by
        unfold Circuit.eval Circuit.evalWires
        rw [evalGatesAcc_append]
        set vs := evalGatesAcc x [] prev
        have hvs_len : vs.length = prev.length := hprev_len
        have hvs_eval : vs.getD (prev.length - 1) false = (Circuit.mk prev).eval x := hprev_eval
        simp only [evalGatesAcc, BoolGate.eval]
        rw [getLastD_append_singleton,
          hget_lt (vs ++ [x.getD k false]) _ (by simp [hvs_len]; omega),
          hget_lt vs [x.getD k false] (by omega), hvs_eval]
        have hvslen1 : (vs ++ [x.getD k false]).length = prev.length + 1 := by simp [hvs_len]
        have he1 : (vs ++ [x.getD k false]).getD prev.length false = x.getD k false := by
          rw [← hvs_len]; exact hget_end vs (x.getD k false)
        have he2 : ((vs ++ [x.getD k false]) ++ [!(vs ++ [x.getD k false]).getD prev.length false]).getD
            (prev.length + 1) false = !(vs ++ [x.getD k false]).getD prev.length false := by
          rw [← hvslen1]; exact hget_end _ _
        rw [he2, he1]; rfl
      change (Circuit.mk (prev ++ [.input k, .notGate prev.length,
        .andGate (prev.length - 1) (prev.length + 1)])).eval x = true ↔ _
      rw [hw, Bool.and_eq_true, Bool.not_eq_true', ih]
      exact ⟨fun ⟨h1, h2⟩ j hj => by
          by_cases hjk : j < k
          · exact h1 j hjk
          · have : j = k := by omega
            subst this; rw [hbf, h2],
        fun hall => ⟨fun j hj => hall j (by omega), by rw [hall k (Nat.lt_succ_self k), hbf]⟩⟩

/-- Two words of length `n` are equal iff they agree at every index `j < n`. -/
theorem word_eq_of_getD_eq {n : Nat} {x w : Word} (hx : x.length = n) (hw : w.length = n)
    (h : ∀ j, j < n → x.getD j false = w.getD j false) : x = w := by
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  simpa [List.getD, hi1, hi2] using h i (by omega)

/-- Complete specification of `eqCircuit n w`: size `≤ 3 * n + 1`, well-formed, decides `x = w`. -/
theorem eqCircuit_spec (n : Nat) (w : Word) (hw : w.length = n) :
    (eqCircuit n w).WellFormed n ∧
      (eqCircuit n w).size ≤ 3 * n + 1 ∧
      ∀ x : Word, x.length = n → ((eqCircuit n w).eval x = true ↔ x = w) := by
  refine ⟨eqCircuitAux_wellFormed n w n le_rfl, (eqCircuitAux_length_bounds w n).2, fun x hx => ?_⟩
  rw [eqCircuit, eqCircuitAux_eval]
  exact ⟨word_eq_of_getD_eq hx hw, fun heq j _ => by subst heq; rfl⟩

/-- Disjunction of two circuits `C₁` and `C₂` via gate-index shifting. -/
def orCircuit (C₁ C₂ : Circuit) : Circuit :=
  ⟨C₁.gates ++ C₂.gates.map (BoolGate.shift C₁.gates.length) ++
    [.orGate (C₁.gates.length - 1) (C₁.gates.length + C₂.gates.length - 1)]⟩

/-- `orCircuit` size is `C₁.size + C₂.size + 1`. -/
@[simp] theorem orCircuit_size (C₁ C₂ : Circuit) :
    (orCircuit C₁ C₂).size = C₁.size + C₂.size + 1 := by
  simp [orCircuit, Circuit.size]; omega

/-- `orCircuit` preserves well-formedness. -/
theorem orCircuit_wellFormed {n : Nat} {C₁ C₂ : Circuit}
    (h₁ : C₁.WellFormed n) (h₂ : C₂.WellFormed n) :
    (orCircuit C₁ C₂).WellFormed n := by
  rcases h₁ with ⟨hp₁, hg₁⟩
  rcases h₂ with ⟨hp₂, hg₂⟩
  refine ⟨by simp [orCircuit], fun i hi => ?_⟩
  simp only [orCircuit, List.length_append, List.length_map, List.length_singleton] at hi
  by_cases hlt1 : i < C₁.gates.length
  · have hlt12 : i < (C₁.gates ++ C₂.gates.map (BoolGate.shift C₁.gates.length)).length := by
      simp; omega
    have hget : (orCircuit C₁ C₂).gates[i] = C₁.gates[i]'hlt1 := by
      simp only [orCircuit]
      rw [List.getElem_append_left hlt12, List.getElem_append_left hlt1]
    rw [hget]; exact hg₁ i hlt1
  · by_cases hlt2 : i < C₁.gates.length + C₂.gates.length
    · have hlt12 : i < (C₁.gates ++ C₂.gates.map (BoolGate.shift C₁.gates.length)).length := by
        simp; omega
      have hget : (orCircuit C₁ C₂).gates[i] =
          (C₂.gates[i - C₁.gates.length]'(by omega)).shift C₁.gates.length := by
        simp only [orCircuit]
        rw [List.getElem_append_left hlt12, List.getElem_append_right (Nat.le_of_not_lt hlt1),
          List.getElem_map]
      rw [hget]
      have hsh := (hg₂ (i - C₁.gates.length) (by omega)).shift C₁.gates.length
      rwa [show i - C₁.gates.length + C₁.gates.length = i by omega] at hsh
    · have hge12 : (C₁.gates ++ C₂.gates.map (BoolGate.shift C₁.gates.length)).length ≤ i := by
        simp; omega
      have hsub : i - (C₁.gates ++ C₂.gates.map (BoolGate.shift C₁.gates.length)).length = 0 := by
        simp; omega
      have hget : (orCircuit C₁ C₂).gates[i] =
          .orGate (C₁.gates.length - 1) (C₁.gates.length + C₂.gates.length - 1) := by
        simp only [orCircuit]
        rw [List.getElem_append_right hge12]
        simp
      rw [hget]
      simp only [BoolGate.WellFormed]
      omega

/-- `orCircuit C₁ C₂` evaluates to `C₁.eval x || C₂.eval x` on nonempty circuits. -/
theorem orCircuit_eval {C₁ C₂ : Circuit} (h₁ : 0 < C₁.size) (h₂ : 0 < C₂.size) (x : Word) :
    (orCircuit C₁ C₂).eval x = (C₁.eval x || C₂.eval x) := by
  unfold orCircuit Circuit.eval Circuit.evalWires
  rw [evalGatesAcc_append, evalGatesAcc_append]
  set v₁ := evalGatesAcc x [] C₁.gates
  have hv₁len : v₁.length = C₁.gates.length := by simp [v₁, evalGatesAcc_length]
  have hshift : evalGatesAcc x v₁ (C₂.gates.map (BoolGate.shift C₁.gates.length)) =
      v₁ ++ C₂.evalWires x := by
    simpa [hv₁len, Circuit.evalWires] using evalGatesAcc_shift x v₁ [] C₂.gates
  rw [hshift]
  simp only [evalGatesAcc, BoolGate.eval]
  rw [getLastD_append_singleton]
  have hlt1 : C₁.gates.length - 1 < v₁.length := by simp only [Circuit.size] at h₁; omega
  have h1' : (v₁ ++ C₂.evalWires x).getD (C₁.gates.length - 1) false = C₁.eval x := by
    rw [List.getD, List.getElem?_append_left hlt1]
    exact (C₁.eval_eq_getD_last x h₁).symm
  have hge2 : v₁.length ≤ C₁.gates.length + C₂.gates.length - 1 := by
    simp only [Circuit.size] at h₂; omega
  have hsub2 : C₁.gates.length + C₂.gates.length - 1 - v₁.length = C₂.size - 1 := by
    simp only [Circuit.size] at h₂ ⊢; omega
  have h2' : (v₁ ++ C₂.evalWires x).getD (C₁.gates.length + C₂.gates.length - 1) false =
      C₂.eval x := by
    rw [List.getD, List.getElem?_append_right hge2, hsub2]
    exact (C₂.eval_eq_getD_last x h₂).symm
  change ((v₁ ++ C₂.evalWires x).getD (C₁.gates.length - 1) false ||
    (v₁ ++ C₂.evalWires x).getD (C₁.gates.length + C₂.gates.length - 1) false) = _
  rw [h1', h2']; rfl

/-- Lookup circuit deciding membership in a list `ws` of length-`n` words. -/
def listCircuit (n : Nat) : List Word → Circuit
  | [] => constFalseCircuit
  | w :: ws => orCircuit (eqCircuit n w) (listCircuit n ws)

/-- Complete specification of `listCircuit n ws` for length-`n` word lists. -/
theorem listCircuit_spec (n : Nat) (ws : List Word) (hws : ∀ w ∈ ws, w.length = n) :
    (listCircuit n ws).WellFormed n ∧
      (listCircuit n ws).size ≤ ws.length * (3 * n + 2) + 1 ∧
      ∀ x : Word, x.length = n → ((listCircuit n ws).eval x = true ↔ x ∈ ws) := by
  induction ws with
  | nil =>
    have ⟨hwf, hsz, _⟩ := constFalseCircuit_spec n []
    exact ⟨hwf, by simp [listCircuit, hsz], fun x _ => by
      simp [listCircuit, (constFalseCircuit_spec n x).2.2]⟩
  | cons w ws ih =>
    have ⟨heq_wf, heq_sz, heq_ev⟩ := eqCircuit_spec n w (hws w (List.mem_cons_self ..))
    have ⟨hws_wf, hws_sz, hws_ev⟩ := ih (fun u hu => hws u (List.mem_cons_of_mem w hu))
    refine ⟨orCircuit_wellFormed heq_wf hws_wf, ?_, fun x hx => ?_⟩
    · simp only [listCircuit, orCircuit_size, List.length_cons]
      have : (ws.length + 1) * (3 * n + 2) + 1 =
          (3 * n + 1) + (ws.length * (3 * n + 2) + 1) + 1 := by ring
      omega
    · rw [listCircuit, orCircuit_eval heq_wf.1 hws_wf.1, Bool.or_eq_true, heq_ev x hx,
        hws_ev x hx, List.mem_cons]

/-- Non-uniform polynomial-size Boolean circuits (`P/poly`). -/
def InPPoly (A : Oracle) : Prop :=
  ∃ p : PolyBound, ∀ n : Nat,
    ∃ C : Circuit, C.WellFormed n ∧ C.size ≤ p.eval n ∧
      ∀ x : Word, x.length = n → C.eval x = A x

/-- Polynomial sparsity: at each length `n`, at most `p.eval n` words belong to `A`. -/
def IsSparse (A : Oracle) (p : PolyBound) : Prop :=
  ∀ n : Nat, ∃ ws : List Word,
    ws.length ≤ p.eval n ∧ (∀ w ∈ ws, w.length = n) ∧
    ∀ x : Word, x.length = n → (A x = true ↔ x ∈ ws)

/-- Every polynomially sparse oracle lies in `InPPoly` via `listCircuit`. -/
theorem isSparse_inPPoly {A : Oracle} {p : PolyBound} (hs : IsSparse A p) : InPPoly A := by
  refine ⟨(p.mul (PolyBound.linear 5)).add (PolyBound.const 2), fun n => ?_⟩
  obtain ⟨ws, hlen, hwlen, hmem⟩ := hs n
  have ⟨hwf, hsz, hev⟩ := listCircuit_spec n ws hwlen
  refine ⟨listCircuit n ws, hwf, ?_, fun x hx => ?_⟩
  · have hlin : 3 * n + 2 ≤ (PolyBound.linear 5).eval n := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hmul := Nat.mul_le_mul hlen hlin
    have hpm := PolyBound.mul_le p (PolyBound.linear 5) n
    have hadd := PolyBound.add_le (p.mul (PolyBound.linear 5)) (PolyBound.const 2) n
    have hc := PolyBound.le_const 2 n
    omega
  · cases hAx : A x with
    | true => exact (hev x hx).2 ((hmem x hx).1 hAx)
    | false =>
      cases hCx : (listCircuit n ws).eval x with
      | false => rfl
      | true => have := (hmem x hx).2 ((hev x hx).1 hCx); rw [hAx] at this; cases this

/-- Evaluates an encoded table of per-length circuits `[e_0, e_1, ..., e_m]` on query `q`. -/
def evalCircuitTable (s : Nat) (tbl q : Word) : Bool :=
  match (decodeWordList tbl)[q.length]? with
  | none => false
  | some e => evalEncodedCircuit q.length s e q

/-- Encodes a lookup circuit for `decodeWordList xsW` padded to size `s` on `n`-bit inputs. -/
def encodeListCircuitWord (n s : Nat) (xsW : Word) : Word :=
  encodeCircuit n s (listCircuit n ((decodeWordList xsW).filter (fun w => w.length == n)))

/-- Existence of a polynomial-size circuit table deciding `A` on all lengths `≤ n`. -/
theorem exists_circuit_table_for_ppoly (A : Oracle) (p : PolyBound)
    (hA : ∀ n : Nat, ∃ C : Circuit, C.WellFormed n ∧ C.size ≤ p.eval n ∧
      ∀ x : Word, x.length = n → C.eval x = A x) :
    ∃ tblBound : PolyBound, ∀ n : Nat,
      ∃ tbl : Word, tbl.length ≤ tblBound.eval n ∧
        ∀ x : Word, x.length ≤ n → evalCircuitTable (p.eval n) tbl x = A x := by
  classical
  obtain ⟨encB, hencB⟩ := circuitEncLen_poly_bound p
  let tblBound : PolyBound :=
    (PolyBound.linear 1).mul ((encB.mul (PolyBound.const 2)).add (PolyBound.const 1))
  refine ⟨tblBound, fun n => ?_⟩
  set s := p.eval n
  have hex_k : ∀ k, k ≤ n → ∃ e : Word, e.length = circuitEncLen k s ∧
      ∀ x : Word, x.length = k → evalEncodedCircuit k s e x = A x := by
    intro k hk
    obtain ⟨C, hwf, hsz, hev⟩ := hA k
    have hsz_s : C.size ≤ s := le_trans hsz (p.mono hk)
    refine ⟨encodeCircuit k s C, encodeCircuit_length k s C hsz_s, fun x hx => ?_⟩
    simp [evalEncodedCircuit, decodeCircuit_encodeCircuit k s C hwf hsz_s,
      C.eval_padTo s x hwf.1, hev x hx]
  choose eOf heOf using hex_k
  let es : List Word := List.ofFn (fun i : Fin (n + 1) => eOf i.val (Nat.le_of_lt_succ i.isLt))
  refine ⟨encodeWordList es, ?_, fun x hx => ?_⟩
  · have hmem : ∀ w ∈ es, w.length ≤ encB.eval n := by
      intro w hw
      rcases List.mem_ofFn.1 hw with ⟨i, rfl⟩
      rw [(heOf i.val (Nat.le_of_lt_succ i.isLt)).1]
      exact hencB n i.val (Nat.le_of_lt_succ i.isLt)
    have hl := encodeWordList_length_le es (encB.eval n) hmem
    have hes_len : es.length = n + 1 := by simp [es]
    rw [hes_len] at hl
    have hlin1 : n + 1 ≤ (PolyBound.linear 1).eval n := by
      simp [PolyBound.linear, PolyBound.eval]
    have h2e : 2 * encB.eval n ≤ (encB.mul (PolyBound.const 2)).eval n := by
      have hm := PolyBound.mul_le encB (PolyBound.const 2) n
      have hc2 := PolyBound.le_const 2 n
      have : encB.eval n * 2 ≤ encB.eval n * (PolyBound.const 2).eval n :=
        Nat.mul_le_mul_left _ hc2
      omega
    have ha := PolyBound.add_le (encB.mul (PolyBound.const 2)) (PolyBound.const 1) n
    have hc1 := PolyBound.le_const 1 n
    have hmul := PolyBound.mul_le (PolyBound.linear 1)
      ((encB.mul (PolyBound.const 2)).add (PolyBound.const 1)) n
    exact le_trans hl (le_trans (Nat.mul_le_mul hlin1 (by omega)) hmul)
  · unfold evalCircuitTable
    rw [decodeWordList_encodeWordList]
    have hlt : x.length < es.length := by simp [es]; omega
    rw [List.getElem?_eq_getElem hlt]
    have helem : es[x.length]'hlt = eOf x.length hx := by simp only [es, List.getElem_ofFn]
    simp only [helem]
    exact (heOf x.length hx).2 x rfl

/-! ## Section 4: Concrete Clocked Relativized Oracle Programs and Complexity Classes -/

/-- Pure (oracle-free) polynomial-time primitive word operations. -/
inductive PrimOp : Type where
  -- Identity `w ↦ w`.
  | id : PrimOp
  -- Constant word `_ ↦ c`.
  | const : Word → PrimOp
  -- First projection `w ↦ fstWord w`.
  | fst : PrimOp
  -- Second projection `w ↦ sndWord w`.
  | snd : PrimOp
  -- Concatenation of a paired word `pairWord a b ↦ a ++ b`.
  | appPair : PrimOp
  -- Word equality of a paired word `pairWord a b ↦ [decide (a = b)]`.
  | eqPair : PrimOp
  -- Length equality of a paired word `pairWord a b ↦ [decide (|a| = |b|)]`.
  | lenEqPair : PrimOp
  -- Length inequality of a paired word `pairWord a b ↦ [decide (|a| ≤ |b|)]`.
  | lenLePair : PrimOp
  -- Evaluates polynomial bound `p` in unary on `w.length`.
  | polyU : PolyBound → PrimOp
  -- Unary `circuitEncLen |fstWord w| |sndWord w|`.
  | circEncLenU : PrimOp
  -- Checks `isValidCircuitEnc |a| |b| e` on `pairWord (pairWord a b) e`.
  | validCirc : PrimOp
  -- Evaluates `evalEncodedCircuit |a| |b| e x` on `pairWord (pairWord a b) (pairWord e x)`.
  | evalCirc : PrimOp
  -- Evaluates `evalCircuitTable |s| tbl q` on `pairWord (pairWord s tbl) q`.
  | evalCircTable : PrimOp
  -- Membership check `fstWord w ∈ decodeWordList (sndWord w)`.
  | inList : PrimOp
  -- Encodes `listCircuit |a| (decodeWordList xs)` padded to `|b|` on `pairWord (pairWord a b) xs`.
  | listCircEnc : PrimOp
  deriving DecidableEq, Repr

/-- Evaluation semantics of `PrimOp`. -/
def PrimOp.eval : PrimOp → Word → Word
  | .id, w => w
  | .const c, _ => c
  | .fst, w => fstWord w
  | .snd, w => sndWord w
  | .appPair, w => fstWord w ++ sndWord w
  | .eqPair, w => [decide (fstWord w = sndWord w)]
  | .lenEqPair, w => [decide ((fstWord w).length = (sndWord w).length)]
  | .lenLePair, w => [decide ((fstWord w).length ≤ (sndWord w).length)]
  | .polyU p, w => unary (p.eval w.length)
  | .circEncLenU, w => unary (circuitEncLen (fstWord w).length (sndWord w).length)
  | .validCirc, w =>
    [isValidCircuitEnc (fstWord (fstWord w)).length (sndWord (fstWord w)).length (sndWord w)]
  | .evalCirc, w =>
    [evalEncodedCircuit (fstWord (fstWord w)).length (sndWord (fstWord w)).length
      (fstWord (sndWord w)) (sndWord (sndWord w))]
  | .evalCircTable, w =>
    [evalCircuitTable (fstWord (fstWord w)).length (sndWord (fstWord w)) (sndWord w)]
  | .inList, w => [decide (fstWord w ∈ decodeWordList (sndWord w))]
  | .listCircEnc, w =>
    encodeListCircuitWord (fstWord (fstWord w)).length (sndWord (fstWord w)).length (sndWord w)

/-- Explicit step-cost of a `PrimOp` on word `w`. -/
def PrimOp.cost : PrimOp → Word → Nat
  | .id, w => w.length + 1
  | .const c, _ => c.length + 1
  | .fst, w => w.length + 1
  | .snd, w => w.length + 1
  | .appPair, w => 2 * w.length + 1
  | .eqPair, w => 2 * w.length + 1
  | .lenEqPair, w => w.length + 1
  | .lenLePair, w => w.length + 1
  | .polyU p, w => p.eval w.length + 1
  | .circEncLenU, w => 12 * (w.length + 1) ^ 2 + 1
  | .validCirc, w => 12 * (w.length + 1) ^ 2 + 1
  | .evalCirc, w => 12 * (w.length + 1) ^ 2 + 1
  | .evalCircTable, w => 12 * (w.length + 1) ^ 2 + 1
  | .inList, w => 2 * w.length + 1
  | .listCircEnc, w => 60 * (w.length + 1) ^ 3 + 1

/-- Every `PrimOp` output length is bounded by its cost. -/
theorem PrimOp.eval_length_le_cost (op : PrimOp) (w : Word) :
    (op.eval w).length ≤ op.cost w := by
  have hf := fstWord_length_le w
  have hs := sndWord_length_le w
  cases op with
  | id | const _ | fst | snd | eqPair | lenEqPair | lenLePair | validCirc | evalCirc |
    evalCircTable | inList =>
    simp [PrimOp.eval, PrimOp.cost]; try omega
  | appPair => simp [PrimOp.eval, PrimOp.cost]; omega
  | polyU p => simp [PrimOp.eval, PrimOp.cost]
  | circEncLenU =>
    simp only [PrimOp.eval, PrimOp.cost, unary_length]
    have hcl := circuitEncLen_le (fstWord w).length (sndWord w).length
    nlinarith
  | listCircEnc =>
    simp only [PrimOp.eval, PrimOp.cost, encodeListCircuitWord]
    set n := (fstWord (fstWord w)).length
    set s := (sndWord (fstWord w)).length
    set xs := sndWord w
    have hn : n ≤ w.length := le_trans (fstWord_length_le _) hf
    have hsn : s ≤ w.length := le_trans (sndWord_length_le _) hf
    set ws := (decodeWordList xs).filter (fun u => u.length == n)
    have hws_len : ws.length ≤ xs.length :=
      le_trans (List.length_filter_le _ _) (decodeWordListAux_length_le xs.length xs)
    have hws_mem : ∀ u ∈ ws, u.length = n := fun u hu => by simpa using (List.mem_filter.1 hu).2
    have hls := (listCircuit_spec n ws hws_mem).2.1
    unfold encodeCircuit
    rw [encodeGates_length]
    have hpad_sz : ((listCircuit n ws).padTo s).gates.length ≤ max s (listCircuit n ws).size := by
      by_cases hle : (listCircuit n ws).size ≤ s
      · have hsz := Circuit.size_padTo (listCircuit n ws) s hle
        unfold Circuit.size at hsz; rw [hsz]; exact le_max_left _ _
      · unfold Circuit.padTo
        have h0 : s - (listCircuit n ws).gates.length = 0 := by simp only [Circuit.size] at hle; omega
        rw [h0]; exact le_max_right _ _
    have hgb : gateBits n s ≤ 2 * n + 2 * s + 7 := by
      unfold gateBits wireBits
      have := Nat.log_le_self 2 (n + s + 1); omega
    have hsz1 : (listCircuit n ws).size ≤ xs.length * (3 * n + 2) + 1 := by
      have := Nat.mul_le_mul_right (3 * n + 2) hws_len; omega
    have hmul_xs : xs.length * (3 * n + 2) ≤ w.length * (3 * w.length + 2) :=
      Nat.mul_le_mul hs (by omega)
    have hsz2 : ((listCircuit n ws).padTo s).gates.length ≤ 5 * (w.length + 1) ^ 2 := by
      have : max s (listCircuit n ws).size ≤ s + (listCircuit n ws).size := by omega
      nlinarith
    have hgb2 : gateBits n s ≤ 11 * (w.length + 1) := by omega
    calc ((listCircuit n ws).padTo s).gates.length * gateBits n s
        ≤ (5 * (w.length + 1) ^ 2) * (11 * (w.length + 1)) := Nat.mul_le_mul hsz2 hgb2
      _ = 55 * (w.length + 1) ^ 3 := by ring
      _ ≤ 60 * (w.length + 1) ^ 3 + 1 := by omega

/-- Every `PrimOp` has a `PolyBound` dominating its cost. -/
theorem PrimOp.exists_poly_cost (op : PrimOp) :
    ∃ b : PolyBound, ∀ w : Word, op.cost w ≤ b.eval w.length := by
  cases op with
  | id | fst | snd | appPair | eqPair | lenEqPair | lenLePair | inList =>
    refine ⟨PolyBound.linear 2, fun w => ?_⟩
    simp [PrimOp.cost, PolyBound.linear, PolyBound.eval]; omega
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp [PrimOp.cost, PolyBound.const, PolyBound.eval]
  | polyU p =>
    refine ⟨p.add (PolyBound.const 1), fun w => ?_⟩
    have ha := PolyBound.add_le p (PolyBound.const 1) w.length
    have hc := PolyBound.le_const 1 w.length
    simp only [PrimOp.cost]; omega
  | circEncLenU | validCirc | evalCirc | evalCircTable =>
    refine ⟨⟨12, 2⟩, fun w => ?_⟩
    simp [PrimOp.cost, PolyBound.eval]
  | listCircEnc =>
    refine ⟨⟨60, 3⟩, fun w => ?_⟩
    simp [PrimOp.cost, PolyBound.eval]

/-- Six-constructor syntactic clocked oracle programs operating on binary words. -/
inductive OracleProg : Type where
  -- Pure primitive polynomial-time word operation.
  | prim : PrimOp → OracleProg
  -- Sequential composition `w ↦ p (q w)`.
  | comp : OracleProg → OracleProg → OracleProg
  -- Self-delimiting pairing `w ↦ pairWord (p w) (q w)`.
  | pair : OracleProg → OracleProg → OracleProg
  -- Conditional branch on `wordToBool (c w)`.
  | ite : OracleProg → OracleProg → OracleProg → OracleProg
  -- Oracle query `w ↦ [O (p w)]`.
  | query : OracleProg → OracleProg
  -- Length-clamped bounded iteration `iter bound clamp init step`.
  | iter : OracleProg → OracleProg → OracleProg → OracleProg → OracleProg
  deriving DecidableEq, Repr

/-- Shorthand constructors for common `OracleProg` combinators. -/
abbrev OracleProg.id : OracleProg := .prim .id
/-- Constant-word `OracleProg`. -/
abbrev OracleProg.const (c : Word) : OracleProg := .prim (.const c)
/-- First projection `OracleProg`. -/
abbrev OracleProg.fst : OracleProg := .prim .fst
/-- Second projection `OracleProg`. -/
abbrev OracleProg.snd : OracleProg := .prim .snd
/-- Word concatenation `OracleProg`. -/
abbrev OracleProg.app (p q : OracleProg) : OracleProg := .comp (.prim .appPair) (.pair p q)
/-- Word equality test `OracleProg`. -/
abbrev OracleProg.eqW (p q : OracleProg) : OracleProg := .comp (.prim .eqPair) (.pair p q)
/-- Length equality test `OracleProg`. -/
abbrev OracleProg.lenEq (p q : OracleProg) : OracleProg := .comp (.prim .lenEqPair) (.pair p q)
/-- Length inequality test `OracleProg`. -/
abbrev OracleProg.lenLe (p q : OracleProg) : OracleProg := .comp (.prim .lenLePair) (.pair p q)
/-- Unary polynomial evaluation `OracleProg`. -/
abbrev OracleProg.polyU (b : PolyBound) (p : OracleProg) : OracleProg := .comp (.prim (.polyU b)) p
/-- Unary `circuitEncLen` `OracleProg`. -/
abbrev OracleProg.circEncLenU (nP sP : OracleProg) : OracleProg :=
  .comp (.prim .circEncLenU) (.pair nP sP)
/-- Circuit-encoding validity check `OracleProg`. -/
abbrev OracleProg.validCirc (nP sP eP : OracleProg) : OracleProg :=
  .comp (.prim .validCirc) (.pair (.pair nP sP) eP)
/-- Encoded-circuit evaluator `OracleProg`. -/
abbrev OracleProg.evalCirc (nP sP eP xP : OracleProg) : OracleProg :=
  .comp (.prim .evalCirc) (.pair (.pair nP sP) (.pair eP xP))
/-- Circuit-table evaluator `OracleProg`. -/
abbrev OracleProg.evalCircTable (sP tblP qP : OracleProg) : OracleProg :=
  .comp (.prim .evalCircTable) (.pair (.pair sP tblP) qP)
/-- List-membership test `OracleProg`. -/
abbrev OracleProg.inList (xP xsP : OracleProg) : OracleProg :=
  .comp (.prim .inList) (.pair xP xsP)
/-- Encoded lookup-circuit builder `OracleProg`. -/
abbrev OracleProg.listCircEnc (nP sP xsP : OracleProg) : OracleProg :=
  .comp (.prim .listCircEnc) (.pair (.pair nP sP) xsP)

/-- Length-clamped `k`-step iteration helper for `OracleProg.eval`. -/
def iterEval (stepFn : Word → Word) (orig : Word) (clamp : Nat) : Nat → Word → Word
  | 0, acc => acc.take clamp
  | k + 1, acc =>
    let next := (stepFn (pairWord orig (pairWord (unary k) acc))).take clamp
    iterEval stepFn orig clamp k next

/-- `iterEval` always produces a word of length at most `clamp`. -/
theorem iterEval_length_le (stepFn : Word → Word) (orig : Word) (clamp : Nat) :
    ∀ (k : Nat) (acc : Word), (iterEval stepFn orig clamp k acc).length ≤ clamp
  | 0, _ => by simp [iterEval]
  | k + 1, _ => iterEval_length_le stepFn orig clamp k _

/-- Functional evaluation semantics of `OracleProg` relative to oracle `O`. -/
def OracleProg.eval (O : Oracle) : OracleProg → Word → Word
  | .prim op, w => op.eval w
  | .comp p q, w => p.eval O (q.eval O w)
  | .pair p q, w => pairWord (p.eval O w) (q.eval O w)
  | .ite c t e, w => if wordToBool (c.eval O w) then t.eval O w else e.eval O w
  | .query p, w => [O (p.eval O w)]
  | .iter bound clamp init step, w =>
    iterEval (step.eval O) w (clamp.eval O w).length (bound.eval O w).length (init.eval O w)

/-- Boolean acceptance semantics of `OracleProg`. -/
def OracleProg.accepts (O : Oracle) (P : OracleProg) (w : Word) : Bool :=
  wordToBool (P.eval O w)

/-- Iteration cost accumulator matching `iterEval`. -/
def iterCost (stepEval : Word → Word) (stepCost : Word → Nat)
    (orig : Word) (clamp : Nat) : Nat → Word → Nat
  | 0, _ => 1
  | k + 1, acc =>
    let arg := pairWord orig (pairWord (unary k) acc)
    let next := (stepEval arg).take clamp
    stepCost arg + 1 + iterCost stepEval stepCost orig clamp k next

/-- Explicit step-and-query cost model of `OracleProg` relative to oracle `O`. -/
def OracleProg.cost (O : Oracle) : OracleProg → Word → Nat
  | .prim op, w => op.cost w
  | .comp p q, w => q.cost O w + p.cost O (q.eval O w) + 1
  | .pair p q, w => p.cost O w + q.cost O w + 2 * (p.eval O w).length + (q.eval O w).length + 2
  | .ite c t e, w =>
    c.cost O w + (if wordToBool (c.eval O w) then t.cost O w else e.cost O w) + 1
  | .query p, w => p.cost O w + (p.eval O w).length + 1
  | .iter bound clamp init step, w =>
    bound.cost O w + clamp.cost O w + init.cost O w +
      iterCost (step.eval O) (step.cost O) w (clamp.eval O w).length
        (bound.eval O w).length (init.eval O w) + 1

/-- Iteration query trace matching `iterEval`. -/
def iterQueries (stepEval : Word → Word) (stepQ : Word → List Word)
    (orig : Word) (clamp : Nat) : Nat → Word → List Word
  | 0, _ => []
  | k + 1, acc =>
    let arg := pairWord orig (pairWord (unary k) acc)
    let next := (stepEval arg).take clamp
    stepQ arg ++ iterQueries stepEval stepQ orig clamp k next

/-- Exact chronological list of oracle queries issued by `P` on `w` under oracle `O`. -/
def OracleProg.queries (O : Oracle) : OracleProg → Word → List Word
  | .prim _, _ => []
  | .comp p q, w => q.queries O w ++ p.queries O (q.eval O w)
  | .pair p q, w => p.queries O w ++ q.queries O w
  | .ite c t e, w =>
    c.queries O w ++ (if wordToBool (c.eval O w) then t.queries O w else e.queries O w)
  | .query p, w => p.queries O w ++ [p.eval O w]
  | .iter bound clamp init step, w =>
    bound.queries O w ++ clamp.queries O w ++ init.queries O w ++
      iterQueries (step.eval O) (step.queries O) w (clamp.eval O w).length
        (bound.eval O w).length (init.eval O w)

/-- Helper: `iterQueries` count and query lengths are bounded by `iterCost`. -/
theorem iterQueries_le_iterCost (stepEval : Word → Word) (stepCost : Word → Nat)
    (stepQ : Word → List Word)
    (hstep : ∀ u, (stepQ u).length ≤ stepCost u ∧ ∀ q ∈ stepQ u, q.length ≤ stepCost u)
    (orig : Word) (clamp : Nat) :
    ∀ (k : Nat) (acc : Word),
      (iterQueries stepEval stepQ orig clamp k acc).length ≤
        iterCost stepEval stepCost orig clamp k acc ∧
      ∀ q ∈ iterQueries stepEval stepQ orig clamp k acc,
        q.length ≤ iterCost stepEval stepCost orig clamp k acc
  | 0, _ => by simp [iterQueries, iterCost]
  | k + 1, acc => by
    have ⟨hl1, hq1⟩ := hstep (pairWord orig (pairWord (unary k) acc))
    have ⟨hl2, hq2⟩ := iterQueries_le_iterCost stepEval stepCost stepQ hstep orig clamp k
      ((stepEval (pairWord orig (pairWord (unary k) acc))).take clamp)
    simp only [iterQueries, iterCost, List.length_append, List.mem_append]
    exact ⟨by omega, fun q hq => by
      rcases hq with hq | hq
      · have := hq1 q hq; omega
      · have := hq2 q hq; omega⟩

/-- Every `OracleProg` issues at most `P.cost O w` queries, each of length at most `P.cost O w`. -/
theorem OracleProg.queries_le_cost (O : Oracle) (P : OracleProg) :
    ∀ w, (P.queries O w).length ≤ P.cost O w ∧ ∀ q ∈ P.queries O w, q.length ≤ P.cost O w := by
  induction P with
  | prim _ => intro w; simp [OracleProg.queries]
  | comp p q ihp ihq =>
    intro w
    have ⟨hl1, hq1⟩ := ihq w; have ⟨hl2, hq2⟩ := ihp (q.eval O w)
    simp only [OracleProg.queries, OracleProg.cost, List.length_append, List.mem_append]
    exact ⟨by omega, fun u hu => by rcases hu with hu | hu; · exact le_trans (hq1 u hu) (by omega)
                                    · exact le_trans (hq2 u hu) (by omega)⟩
  | pair p q ihp ihq =>
    intro w
    have ⟨hl1, hq1⟩ := ihp w; have ⟨hl2, hq2⟩ := ihq w
    simp only [OracleProg.queries, OracleProg.cost, List.length_append, List.mem_append]
    exact ⟨by omega, fun u hu => by rcases hu with hu | hu; · exact le_trans (hq1 u hu) (by omega)
                                    · exact le_trans (hq2 u hu) (by omega)⟩
  | ite c t e ihc iht ihe =>
    intro w
    have ⟨hlc, hqc⟩ := ihc w; have ⟨hlt, hqt⟩ := iht w; have ⟨hle, hqe⟩ := ihe w
    simp only [OracleProg.queries, OracleProg.cost]
    split_ifs
    · simp only [List.length_append, List.mem_append]
      exact ⟨by omega, fun u hu => by rcases hu with hu | hu; · exact le_trans (hqc u hu) (by omega)
                                      · exact le_trans (hqt u hu) (by omega)⟩
    · simp only [List.length_append, List.mem_append]
      exact ⟨by omega, fun u hu => by rcases hu with hu | hu; · exact le_trans (hqc u hu) (by omega)
                                      · exact le_trans (hqe u hu) (by omega)⟩
  | query p ihp =>
    intro w
    have ⟨hl, hq⟩ := ihp w
    simp only [OracleProg.queries, OracleProg.cost, List.length_append, List.length_singleton,
      List.mem_append, List.mem_singleton]
    exact ⟨by omega, fun u hu => by rcases hu with hu | rfl; · exact le_trans (hq u hu) (by omega)
                                    · omega⟩
  | iter b c i s ihb ihc ihi ihs =>
    intro w
    have ⟨hlb, hqb⟩ := ihb w; have ⟨hlc, hqc⟩ := ihc w; have ⟨hli, hqi⟩ := ihi w
    have ⟨hlit, hqit⟩ := iterQueries_le_iterCost (s.eval O) (s.cost O) (s.queries O)
      ihs w (c.eval O w).length (b.eval O w).length (i.eval O w)
    simp only [OracleProg.queries, OracleProg.cost, List.length_append, List.mem_append]
    refine ⟨by omega, fun u hu => ?_⟩
    rcases hu with ((hu | hu) | hu) | hu
    · exact le_trans (hqb u hu) (by omega)
    · exact le_trans (hqc u hu) (by omega)
    · exact le_trans (hqi u hu) (by omega)
    · exact le_trans (hqit u hu) (by omega)

/-- Helper: `iterEval`, `iterCost`, and `iterQueries` agree whenever `step` agrees on queries. -/
theorem iter_congr_queries
    (ev₁ ev₂ : Word → Word) (c₁ c₂ : Word → Nat) (q₁ q₂ : Word → List Word)
    (O₁ O₂ : Oracle)
    (hstep : ∀ u, (∀ q ∈ q₁ u, O₁ q = O₂ q) → ev₁ u = ev₂ u ∧ c₁ u = c₂ u ∧ q₁ u = q₂ u)
    (orig : Word) (clamp : Nat) :
    ∀ (k : Nat) (acc : Word),
      (∀ q ∈ iterQueries ev₁ q₁ orig clamp k acc, O₁ q = O₂ q) →
      iterEval ev₁ orig clamp k acc = iterEval ev₂ orig clamp k acc ∧
        iterCost ev₁ c₁ orig clamp k acc = iterCost ev₂ c₂ orig clamp k acc ∧
        iterQueries ev₁ q₁ orig clamp k acc = iterQueries ev₂ q₂ orig clamp k acc
  | 0, _, _ => ⟨rfl, rfl, rfl⟩
  | k + 1, acc, hagree => by
    simp only [iterQueries, List.mem_append] at hagree
    have h1 := hstep (pairWord orig (pairWord (unary k) acc)) (fun q hq => hagree q (Or.inl hq))
    have h2 := iter_congr_queries ev₁ ev₂ c₁ c₂ q₁ q₂ O₁ O₂ hstep orig clamp k
      ((ev₁ (pairWord orig (pairWord (unary k) acc))).take clamp)
      (fun q hq => hagree q (Or.inr hq))
    simp only [iterEval, iterCost, iterQueries]
    rw [← h1.1, h1.2.1, h1.2.2, h2.1, h2.2.1, h2.2.2]
    exact ⟨rfl, rfl, rfl⟩

/-- Oracle congruence: agreeing on `P.queries O₁ w` preserves `eval`, `cost`, and `queries`. -/
theorem OracleProg.congr_queries (O₁ O₂ : Oracle) (P : OracleProg) :
    ∀ w, (∀ q ∈ P.queries O₁ w, O₁ q = O₂ q) →
      P.eval O₁ w = P.eval O₂ w ∧ P.cost O₁ w = P.cost O₂ w ∧ P.queries O₁ w = P.queries O₂ w := by
  induction P with
  | prim _ => intro w _; exact ⟨rfl, rfl, rfl⟩
  | comp p q ihp ihq =>
    intro w h
    simp only [OracleProg.queries, List.mem_append] at h
    have hq := ihq w (fun u hu => h u (Or.inl hu))
    have hp := ihp (q.eval O₁ w) (fun u hu => h u (Or.inr hu))
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.queries]
    rw [← hq.1, hq.2.1, hq.2.2, hp.1, hp.2.1, hp.2.2]
    exact ⟨rfl, rfl, rfl⟩
  | pair p q ihp ihq =>
    intro w h
    simp only [OracleProg.queries, List.mem_append] at h
    have hp := ihp w (fun u hu => h u (Or.inl hu))
    have hq := ihq w (fun u hu => h u (Or.inr hu))
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.queries]
    exact ⟨by rw [hp.1, hq.1], by rw [hp.1, hq.1, hp.2.1, hq.2.1], by rw [hp.2.2, hq.2.2]⟩
  | ite c t e ihc iht ihe =>
    intro w h
    simp only [OracleProg.queries, List.mem_append] at h
    have hc := ihc w (fun u hu => h u (Or.inl hu))
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.queries]
    rw [← hc.1, hc.2.1, hc.2.2]
    split_ifs with hcond
    · have ht := iht w (fun u hu => h u (Or.inr (by simp [hcond, hu])))
      exact ⟨ht.1, by rw [ht.2.1], by rw [ht.2.2]⟩
    · have he := ihe w (fun u hu => h u (Or.inr (by simp [hcond, hu])))
      exact ⟨he.1, by rw [he.2.1], by rw [he.2.2]⟩
  | query p ihp =>
    intro w h
    simp only [OracleProg.queries, List.mem_append, List.mem_singleton] at h
    have hp := ihp w (fun u hu => h u (Or.inl hu))
    have hq : O₁ (p.eval O₁ w) = O₂ (p.eval O₁ w) := h (p.eval O₁ w) (Or.inr rfl)
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.queries]
    exact ⟨by rw [← hp.1, hq], by rw [hp.2.1, hp.1], by rw [hp.2.2, hp.1]⟩
  | iter b c i s ihb ihc ihi ihs =>
    intro w h
    simp only [OracleProg.queries, List.mem_append] at h
    have hb := ihb w (fun u hu => h u (Or.inl (Or.inl (Or.inl hu))))
    have hc := ihc w (fun u hu => h u (Or.inl (Or.inl (Or.inr hu))))
    have hi := ihi w (fun u hu => h u (Or.inl (Or.inr hu)))
    have hit := iter_congr_queries (s.eval O₁) (s.eval O₂) (s.cost O₁) (s.cost O₂)
      (s.queries O₁) (s.queries O₂) O₁ O₂ ihs w (c.eval O₁ w).length (b.eval O₁ w).length
      (i.eval O₁ w) (fun u hu => h u (Or.inr hu))
    simp only [OracleProg.eval, OracleProg.cost, OracleProg.queries]
    exact ⟨by rw [← hb.1, ← hc.1, ← hi.1]; exact hit.1,
      by rw [← hb.1, ← hc.1, ← hi.1, hb.2.1, hc.2.1, hi.2.1, hit.2.1],
      by rw [← hb.1, ← hc.1, ← hi.1, hb.2.2, hc.2.2, hi.2.2, hit.2.2]⟩

/-- If `O₁` and `O₂` agree on all queries of length `≤ P.cost O₁ w`, then `P` behaves identically. -/
theorem OracleProg.congr_len (O₁ O₂ : Oracle) (P : OracleProg) (w : Word)
    (h : ∀ q : Word, q.length ≤ P.cost O₁ w → O₁ q = O₂ q) :
    P.eval O₁ w = P.eval O₂ w ∧ P.cost O₁ w = P.cost O₂ w ∧ P.queries O₁ w = P.queries O₂ w :=
  P.congr_queries O₁ O₂ w (fun q hq => h q ((P.queries_le_cost O₁ w).2 q hq))

/-- Replaces every `.query` in `P` by a circuit-table lookup using `fstWord` (`pairWord sW tbl`). -/
def OracleProg.substTable : OracleProg → OracleProg
  | .prim op => .comp (.prim op) .snd
  | .comp p q => .comp p.substTable (.pair .fst q.substTable)
  | .pair p q => .pair p.substTable q.substTable
  | .ite c t e => .ite c.substTable t.substTable e.substTable
  | .query p => .comp (.prim .evalCircTable) (.pair .fst p.substTable)
  | .iter bound clamp init step =>
    .iter bound.substTable clamp.substTable init.substTable
      (.comp step.substTable
        (.pair (.comp .fst .fst) (.pair (.comp .snd .fst) .snd)))

/-- Helper: `substTable` preserves `iterEval`. -/
theorem iterEval_substTable (ctx orig : Word) (step : OracleProg)
    (ih : ∀ u, step.substTable.eval emptyOracle (pairWord ctx u) =
      step.eval (evalCircuitTable (fstWord ctx).length (sndWord ctx)) u)
    (clamp : Nat) :
    ∀ (k : Nat) (acc : Word),
      iterEval
        (fun z => step.substTable.eval emptyOracle
          (pairWord (fstWord (fstWord z)) (pairWord (sndWord (fstWord z)) (sndWord z))))
        (pairWord ctx orig) clamp k acc =
      iterEval (step.eval (evalCircuitTable (fstWord ctx).length (sndWord ctx)))
        orig clamp k acc
  | 0, _ => rfl
  | k + 1, acc => by
    simp only [iterEval, fstWord_pairWord, sndWord_pairWord, ih]
    exact iterEval_substTable ctx orig step ih clamp k _

/-- `P.substTable` simulates `P` with the circuit-table oracle without issuing oracle queries. -/
theorem OracleProg.substTable_eval (P : OracleProg) (sW tbl : Word) :
    ∀ w, P.substTable.eval emptyOracle (pairWord (pairWord sW tbl) w) =
      P.eval (evalCircuitTable sW.length tbl) w := by
  set ctx := pairWord sW tbl
  have hfst : fstWord ctx = sW := fstWord_pairWord sW tbl
  have hsnd : sndWord ctx = tbl := sndWord_pairWord sW tbl
  induction P with
  | prim _ => intro w; simp [OracleProg.substTable, OracleProg.eval, PrimOp.eval]
  | comp p q ihp ihq =>
    intro w; simp [OracleProg.substTable, OracleProg.eval, PrimOp.eval, ihq w, ihp (q.eval _ w)]
  | pair p q ihp ihq => intro w; simp [OracleProg.substTable, OracleProg.eval, ihp w, ihq w]
  | ite c t e ihc iht ihe => intro w; simp [OracleProg.substTable, OracleProg.eval, ihc w, iht w, ihe w]
  | query p ihp =>
    intro w; simp [OracleProg.substTable, OracleProg.eval, PrimOp.eval, ihp w, hfst, hsnd]
  | iter b c i s ihb ihc ihi ihs =>
    intro w
    simp only [OracleProg.substTable, OracleProg.eval, PrimOp.eval, ihb w, ihc w, ihi w]
    have hstep := iterEval_substTable ctx w s (by simpa [hfst, hsnd] using ihs)
      (c.eval (evalCircuitTable sW.length tbl) w).length
      (b.eval (evalCircuitTable sW.length tbl) w).length
      (i.eval (evalCircuitTable sW.length tbl) w)
    simpa [hfst, hsnd, OracleProg.eval, PrimOp.eval] using hstep

/-- Output length of any `OracleProg` is bounded by `P.cost O w`. -/
theorem OracleProg.eval_length_le_cost (O : Oracle) (P : OracleProg) :
    ∀ w, (P.eval O w).length ≤ P.cost O w := by
  induction P with
  | prim op => intro w; exact op.eval_length_le_cost w
  | comp p q ihp _ => intro w; have := ihp (q.eval O w); simp only [OracleProg.eval, OracleProg.cost]; omega
  | pair p q _ _ => intro w; simp only [OracleProg.eval, OracleProg.cost, pairWord_length]; omega
  | ite c t e _ iht ihe =>
    intro w; have ht := iht w; have he := ihe w
    simp only [OracleProg.eval, OracleProg.cost]; split_ifs <;> omega
  | query _ => intro w; simp only [OracleProg.eval, OracleProg.cost, List.length_singleton]; omega
  | iter b c i s _ ihc _ _ =>
    intro w
    have hcl := iterEval_length_le (s.eval O) w (c.eval O w).length (b.eval O w).length (i.eval O w)
    have hc := ihc w
    simp only [OracleProg.eval, OracleProg.cost]; omega

/-- Helper: polynomial cost bound for `iterCost` when `step` has polynomial cost `bStep`. -/
theorem iterCost_poly_le (stepEval : Word → Word) (stepCost : Word → Nat) (bStep : PolyBound)
    (hb : ∀ u, stepCost u ≤ bStep.eval u.length)
    (orig : Word) (clamp : Nat) :
    ∀ (k : Nat) (acc : Word) (A : Nat), acc.length ≤ A → clamp ≤ A →
      iterCost stepEval stepCost orig clamp k acc ≤
        k * (bStep.eval (2 * orig.length + 2 * k + A + 2) + 1) + 1
  | 0, _, _, _, _ => by simp [iterCost]
  | k + 1, acc, A, hacc, hcl => by
    simp only [iterCost]
    have harg : (pairWord orig (pairWord (unary k) acc)).length ≤
        2 * orig.length + 2 * (k + 1) + A + 2 := by
      simp only [pairWord_length, unary_length]; omega
    have h1 : stepCost (pairWord orig (pairWord (unary k) acc)) ≤
        bStep.eval (2 * orig.length + 2 * (k + 1) + A + 2) := le_trans (hb _) (bStep.mono harg)
    let next := (stepEval (pairWord orig (pairWord (unary k) acc))).take clamp
    have ih := iterCost_poly_le stepEval stepCost bStep hb orig clamp k next A
      (le_trans (List.length_take_le _ _) hcl) hcl
    have hmul : k * (bStep.eval (2 * orig.length + 2 * k + A + 2) + 1) ≤
        k * (bStep.eval (2 * orig.length + 2 * (k + 1) + A + 2) + 1) :=
      Nat.mul_le_mul_left k (Nat.add_le_add_right (bStep.mono (by omega)) 1)
    calc stepCost (pairWord orig (pairWord (unary k) acc)) + 1 +
          iterCost stepEval stepCost orig clamp k next
        ≤ (bStep.eval (2 * orig.length + 2 * (k + 1) + A + 2) + 1) +
          (k * (bStep.eval (2 * orig.length + 2 * (k + 1) + A + 2) + 1) + 1) := by omega
      _ = (k + 1) * (bStep.eval (2 * orig.length + 2 * (k + 1) + A + 2) + 1) + 1 := by ring

/-- Every `OracleProg` has an oracle-independent polynomial cost bound `b : PolyBound`. -/
theorem OracleProg.exists_poly_cost (P : OracleProg) :
    ∃ b : PolyBound, ∀ (O : Oracle) (w : Word), P.cost O w ≤ b.eval w.length := by
  induction P with
  | prim op =>
    obtain ⟨b, hb⟩ := op.exists_poly_cost
    exact ⟨b, fun _ w => hb w⟩
  | comp p q ihp ihq =>
    obtain ⟨bp, hbp⟩ := ihp; obtain ⟨bq, hbq⟩ := ihq
    refine ⟨(bq.add (bp.comp bq)).add (PolyBound.const 1), fun O w => ?_⟩
    have hq := hbq O w
    have hp : p.cost O (q.eval O w) ≤ (bp.comp bq).eval w.length :=
      le_trans (hbp O (q.eval O w))
        (le_trans (bp.mono (le_trans (q.eval_length_le_cost O w) hq)) (PolyBound.comp_le bp bq w.length))
    have ha1 := PolyBound.add_le bq (bp.comp bq) w.length
    have ha2 := PolyBound.add_le (bq.add (bp.comp bq)) (PolyBound.const 1) w.length
    have hc1 := PolyBound.le_const 1 w.length
    simp only [OracleProg.cost]; omega
  | pair p q ihp ihq =>
    obtain ⟨bp, hbp⟩ := ihp; obtain ⟨bq, hbq⟩ := ihq
    obtain ⟨res, hres⟩ := PolyBound.exists_cube_dom 4 (bp.add bq)
    refine ⟨res, fun O w => ?_⟩
    have hp := hbp O w; have hq := hbq O w
    have hpl := p.eval_length_le_cost O w; have hql := q.eval_length_le_cost O w
    have ha := PolyBound.add_le bp bq w.length
    have hr := hres w.length
    have hcube : (bp.add bq).eval w.length + 1 ≤ ((bp.add bq).eval w.length + 1) ^ 3 :=
      Nat.le_self_pow (by decide) _
    simp only [OracleProg.cost]; omega
  | ite c t e ihc iht ihe =>
    obtain ⟨bc, hbc⟩ := ihc; obtain ⟨bt, hbt⟩ := iht; obtain ⟨be, hbe⟩ := ihe
    refine ⟨(bc.add (bt.add be)).add (PolyBound.const 1), fun O w => ?_⟩
    have hc := hbc O w; have ht := hbt O w; have he := hbe O w
    have ha1 := PolyBound.add_le bt be w.length
    have ha2 := PolyBound.add_le bc (bt.add be) w.length
    have ha3 := PolyBound.add_le (bc.add (bt.add be)) (PolyBound.const 1) w.length
    have hc1 := PolyBound.le_const 1 w.length
    simp only [OracleProg.cost]; split_ifs <;> omega
  | query p ihp =>
    obtain ⟨bp, hbp⟩ := ihp
    refine ⟨(bp.add bp).add (PolyBound.const 1), fun O w => ?_⟩
    have hp := hbp O w; have hpl := p.eval_length_le_cost O w
    have ha1 := PolyBound.add_le bp bp w.length
    have ha2 := PolyBound.add_le (bp.add bp) (PolyBound.const 1) w.length
    have hc1 := PolyBound.le_const 1 w.length
    simp only [OracleProg.cost]; omega
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨bb, hbb⟩ := ihb; obtain ⟨bc, hbc⟩ := ihc
    obtain ⟨bi, hbi⟩ := ihi; obtain ⟨bs, hbs⟩ := ihs
    let A := bc.add bi
    let argB := (((PolyBound.linear 2).add (bb.mul (PolyBound.const 2))).add A).add (PolyBound.const 2)
    let stepB := (bs.comp argB).add (PolyBound.const 1)
    let loopB := (bb.mul stepB).add (PolyBound.const 1)
    refine ⟨(((bb.add bc).add bi).add loopB).add (PolyBound.const 1), fun O w => ?_⟩
    have hb := hbb O w; have hc := hbc O w; have hi := hbi O w
    have hbl : (b.eval O w).length ≤ bb.eval w.length := le_trans (b.eval_length_le_cost O w) hb
    have hA : (c.eval O w).length ≤ A.eval w.length ∧ (i.eval O w).length ≤ A.eval w.length := by
      have ha := PolyBound.add_le bc bi w.length
      dsimp only [A]
      exact ⟨le_trans (le_trans (c.eval_length_le_cost O w) hc) (by omega),
        le_trans (le_trans (i.eval_length_le_cost O w) hi) (by omega)⟩
    have hit := iterCost_poly_le (s.eval O) (s.cost O) bs (hbs O) w (c.eval O w).length
      (b.eval O w).length (i.eval O w) (A.eval w.length) hA.2 hA.1
    have harg : 2 * w.length + 2 * (b.eval O w).length + A.eval w.length + 2 ≤ argB.eval w.length := by
      have hlin2 : 2 * w.length ≤ (PolyBound.linear 2).eval w.length := by
        simp [PolyBound.linear, PolyBound.eval]; omega
      have h2b : 2 * bb.eval w.length ≤ (bb.mul (PolyBound.const 2)).eval w.length := by
        have hm := PolyBound.mul_le bb (PolyBound.const 2) w.length
        have hc2 := PolyBound.le_const 2 w.length
        have : bb.eval w.length * 2 ≤ bb.eval w.length * (PolyBound.const 2).eval w.length :=
          Nat.mul_le_mul_left _ hc2
        omega
      have ha1 := PolyBound.add_le (PolyBound.linear 2) (bb.mul (PolyBound.const 2)) w.length
      have ha2 := PolyBound.add_le ((PolyBound.linear 2).add (bb.mul (PolyBound.const 2))) A w.length
      have ha3 := PolyBound.add_le
        (((PolyBound.linear 2).add (bb.mul (PolyBound.const 2))).add A) (PolyBound.const 2) w.length
      have hc2 := PolyBound.le_const 2 w.length
      dsimp only [argB]; omega
    have hstep_le : bs.eval (2 * w.length + 2 * (b.eval O w).length + A.eval w.length + 2) + 1 ≤
        stepB.eval w.length := by
      have h1 := le_trans (bs.mono harg) (PolyBound.comp_le bs argB w.length)
      have ha := PolyBound.add_le (bs.comp argB) (PolyBound.const 1) w.length
      have hc1 := PolyBound.le_const 1 w.length
      dsimp only [stepB]; omega
    have hloop_le :
        iterCost (s.eval O) (s.cost O) w (c.eval O w).length (b.eval O w).length (i.eval O w) ≤
          loopB.eval w.length := by
      have hmul := le_trans (Nat.mul_le_mul hbl hstep_le) (PolyBound.mul_le bb stepB w.length)
      have ha := PolyBound.add_le (bb.mul stepB) (PolyBound.const 1) w.length
      have hc1 := PolyBound.le_const 1 w.length
      dsimp only [loopB]; omega
    have ha1 := PolyBound.add_le bb bc w.length
    have ha2 := PolyBound.add_le (bb.add bc) bi w.length
    have ha3 := PolyBound.add_le ((bb.add bc).add bi) loopB w.length
    have ha4 := PolyBound.add_le (((bb.add bc).add bi).add loopB) (PolyBound.const 1) w.length
    have hc1 := PolyBound.le_const 1 w.length
    simp only [OracleProg.cost]; omega

/-- Polynomial cost bound on `pairWord x y` in terms of `|x| + |y|`. -/
theorem OracleProg.exists_poly_cost_pair2 (P : OracleProg) :
    ∃ b : PolyBound, ∀ (O : Oracle) (x y : Word),
      P.cost O (pairWord x y) ≤ b.eval (x.length + y.length) := by
  obtain ⟨b, hb⟩ := P.exists_poly_cost
  refine ⟨b.comp (PolyBound.linear 3), fun O x y => ?_⟩
  have hlen : (pairWord x y).length ≤ (PolyBound.linear 3).eval (x.length + y.length) := by
    simp [pairWord_length, PolyBound.linear, PolyBound.eval]; omega
  exact le_trans (hb O _) (le_trans (b.mono hlen) (PolyBound.comp_le b (PolyBound.linear 3) _))

/-- Polynomial cost bound on `pairWord x (pairWord y z)` in terms of `|x| + |y| + |z|`. -/
theorem OracleProg.exists_poly_cost_pair3 (P : OracleProg) :
    ∃ b : PolyBound, ∀ (O : Oracle) (x y z : Word),
      P.cost O (pairWord x (pairWord y z)) ≤ b.eval (x.length + y.length + z.length) := by
  obtain ⟨b, hb⟩ := P.exists_poly_cost
  refine ⟨b.comp (PolyBound.linear 4), fun O x y z => ?_⟩
  have hlen : (pairWord x (pairWord y z)).length ≤
      (PolyBound.linear 4).eval (x.length + y.length + z.length) := by
    simp [pairWord_length, PolyBound.linear, PolyBound.eval]; omega
  exact le_trans (hb O _) (le_trans (b.mono hlen) (PolyBound.comp_le b (PolyBound.linear 4) _))

/-! ### Relativized Complexity Classes -/

/-- Relativized polynomial-time functions `FP^O`. -/
def InFPRel (O : Oracle) (f : Word → Word) : Prop :=
  ∃ P : OracleProg, ∃ t : PolyBound,
    (∀ w, P.eval O w = f w) ∧ (∀ w, P.cost O w ≤ t.eval w.length)

/-- Relativized polynomial-time decision languages `P^O`. -/
def InPRel (O : Oracle) (L : Oracle) : Prop :=
  ∃ P : OracleProg, ∃ t : PolyBound,
    (∀ w, P.accepts O w = L w) ∧ (∀ w, P.cost O w ≤ t.eval w.length)

/-- Relativized nondeterministic polynomial time `NP^A`. -/
def InNPRel (A : Oracle) (L : Oracle) : Prop :=
  ∃ V : OracleProg, ∃ wBound t : PolyBound,
    (∀ x y, V.cost A (pairWord x y) ≤ t.eval (x.length + y.length)) ∧
    ∀ x, L x = true ↔ ∃ y : Word, y.length ≤ wBound.eval x.length ∧
      V.accepts A (pairWord x y) = true

/-- Relativized second level of the polynomial hierarchy `Σ₂^{P, A}`. -/
def InSigma2Rel (A : Oracle) (L : Oracle) : Prop :=
  ∃ V : OracleProg, ∃ w₁Bound w₂Bound t : PolyBound,
    (∀ x y z, V.cost A (pairWord x (pairWord y z)) ≤ t.eval (x.length + y.length + z.length)) ∧
    ∀ x, L x = true ↔
      ∃ y : Word, y.length ≤ w₁Bound.eval x.length ∧
        ∀ z : Word, z.length ≤ w₂Bound.eval x.length →
          V.accepts A (pairWord x (pairWord y z)) = true

/-- Relativized third level of the polynomial hierarchy `Σ₃^{P, A}`. -/
def InSigma3Rel (A : Oracle) (L : Oracle) : Prop :=
  ∃ V : OracleProg, ∃ w₁Bound w₂Bound w₃Bound t : PolyBound,
    (∀ x y₁ y₂ y₃,
      V.cost A (pairWord x (pairWord y₁ (pairWord y₂ y₃))) ≤
        t.eval (x.length + y₁.length + y₂.length + y₃.length)) ∧
    ∀ x, L x = true ↔
      ∃ y₁ : Word, y₁.length ≤ w₁Bound.eval x.length ∧
        ∀ y₂ : Word, y₂.length ≤ w₂Bound.eval x.length →
          ∃ y₃ : Word, y₃.length ≤ w₃Bound.eval x.length ∧
            V.accepts A (pairWord x (pairWord y₁ (pairWord y₂ y₃))) = true

/-- Relativized `FP^{NP^A}` (`Δ₂^{P, A}` function class). -/
def InFPSigma1Rel (A : Oracle) (f : Word → Word) : Prop :=
  ∃ O : Oracle, InNPRel A O ∧ InFPRel O f

/-- Relativized `FP^{Σ₂^{P, A}}` (`Δ₃^{P, A}` function class). -/
def InFPSigma2Rel (A : Oracle) (f : Word → Word) : Prop :=
  ∃ O : Oracle, InSigma2Rel A O ∧ InFPRel O f

/-- Small-description search problem: `f(1^n)` outputs a valid size-`≤ q(n)` circuit for `A^{=n}`. -/
def FindsCircuitsFor (f : Word → Word) (A : Oracle) (q : PolyBound) : Prop :=
  ∀ n : Nat, ∃ C : Circuit,
    decodeCircuit n (q.eval n) (f (unary n)) = some C ∧
    C.WellFormed n ∧ C.size ≤ q.eval n ∧
    ∀ x : Word, x.length = n → C.eval x = A x

/-- Lexicographically minimal small-description search: `f(1^n)` outputs the `bitsToNatMSB`-minimal
valid size-`q(n)` circuit encoding deciding `A^{=n}`. -/
def FindsMinLexCircuitsFor (f : Word → Word) (A : Oracle) (q : PolyBound) : Prop :=
  FindsCircuitsFor f A q ∧
    ∀ n : Nat, ∀ e : Word, e.length = circuitEncLen n (q.eval n) →
      (∃ C : Circuit, decodeCircuit n (q.eval n) e = some C ∧
        ∀ x : Word, x.length = n → C.eval x = A x) →
      bitsToNatMSB (f (unary n)) ≤ bitsToNatMSB e

/-- Every `InNPRel A L` also lies in `InSigma2Rel A L` (dummy universal quantifier). -/
theorem inNPRel_subset_inSigma2Rel {A L : Oracle} (h : InNPRel A L) : InSigma2Rel A L := by
  obtain ⟨V, wB, _, _, hspec⟩ := h
  let V' : OracleProg := .comp V (.pair .fst (.comp .fst .snd))
  obtain ⟨t', ht'⟩ := V'.exists_poly_cost_pair3
  refine ⟨V', wB, PolyBound.const 0, t', ht' A, fun x => ?_⟩
  rw [hspec x]
  exact ⟨fun ⟨y, hy, hacc⟩ => ⟨y, hy, fun z _ => by
      simpa [V', OracleProg.accepts, OracleProg.eval, PrimOp.eval] using hacc⟩,
    fun ⟨y, hy, hall⟩ => ⟨y, hy, by
      simpa [V', OracleProg.accepts, OracleProg.eval, PrimOp.eval] using hall [] (by simp)⟩⟩

/-- Every `InFPSigma1Rel A f` also lies in `InFPSigma2Rel A f`. -/
theorem inFPSigma1Rel_subset_inFPSigma2Rel {A : Oracle} {f : Word → Word}
    (h : InFPSigma1Rel A f) : InFPSigma2Rel A f := by
  obtain ⟨O, hO, hf⟩ := h
  exact ⟨O, inNPRel_subset_inSigma2Rel hO, hf⟩

/-! ## Section 5: Prefix Binary Search, Upper Bounds, and `EL₃` Containment -/

/-- Step function for MSB-first prefix binary search: extends `acc` by `false` when the prefix
oracle accepts `pairWord orig (acc ++ [false])`, and by `true` otherwise. -/
def prefixStepProg : OracleProg :=
  .ite
    (.query (.pair .fst (.app (.comp .snd .snd) (.const [false]))))
    (.app (.comp .snd .snd) (.const [false]))
    (.app (.comp .snd .snd) (.const [true]))

/-- Concrete `OracleProg` computing `m`-bit adaptive prefix binary search (`m = |boundP w|`). -/
def prefixSearchProg (boundP : OracleProg) : OracleProg :=
  .iter boundP boundP (.const []) prefixStepProg

/-- Functional prefix-search recurrence corresponding to `prefixSearchProg`. -/
def prefixSearchRec (O : Oracle) (orig : Word) : Nat → Word → Word
  | 0, acc => acc
  | k + 1, acc =>
    let b := if O (pairWord orig (acc ++ [false])) then false else true
    prefixSearchRec O orig k (acc ++ [b])

/-- `iterEval` on `prefixStepProg` equals `prefixSearchRec` whenever `acc.length + k ≤ clamp`. -/
theorem iterEval_prefixStep (O : Oracle) (orig : Word) (clamp : Nat) :
    ∀ k acc, acc.length + k ≤ clamp →
      iterEval (prefixStepProg.eval O) orig clamp k acc = prefixSearchRec O orig k acc
  | 0, acc, hle => by simp [iterEval, prefixSearchRec, List.take_of_length_le hle]
  | k + 1, acc, hle => by
    have hstep : prefixStepProg.eval O (pairWord orig (pairWord (unary k) acc)) =
        acc ++ [if O (pairWord orig (acc ++ [false])) then false else true] := by
      unfold prefixStepProg
      simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton]
      cases O (pairWord orig (acc ++ [false])) <;> rfl
    simp only [iterEval, prefixSearchRec, hstep]
    have hlen : (acc ++ [if O (pairWord orig (acc ++ [false])) then false else true]).length ≤
        clamp := by simp; omega
    rw [List.take_of_length_le hlen]
    exact iterEval_prefixStep O orig clamp k _ (by simp; omega)

/-- Exact query count of `iterQueries` on `prefixStepProg`: exactly `k` queries. -/
theorem iterQueries_prefixStep_length (O : Oracle) (orig : Word) (clamp : Nat) :
    ∀ k acc,
      (iterQueries (prefixStepProg.eval O) (prefixStepProg.queries O) orig clamp k acc).length = k
  | 0, _ => rfl
  | k + 1, acc => by
    have hq : (prefixStepProg.queries O (pairWord orig (pairWord (unary k) acc))).length = 1 := by
      unfold prefixStepProg
      simp only [OracleProg.queries, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, List.nil_append, List.append_nil]
      cases O (pairWord orig (acc ++ [false])) <;> simp
    simp only [iterQueries, List.length_append, hq, iterQueries_prefixStep_length]; omega

/-- Correctness and lexicographic minimality of `prefixSearchRec` on `m`-bit words. -/
theorem prefixSearchRec_correct (O : Oracle) (orig : Word) (P : Word → Prop) (m : Nat)
    (hO : ∀ pref : Word, pref.length ≤ m →
      (O (pairWord orig pref) = true ↔ ∃ ext : Word, ext.length = m - pref.length ∧ P (pref ++ ext))) :
    ∀ (k : Nat) (acc : Word), acc.length + k = m →
      (∃ ext : Word, ext.length = k ∧ P (acc ++ ext)) →
      (∀ w : Word, w.length = m → P w →
        bitsToNatMSB (acc ++ List.replicate k false) ≤ bitsToNatMSB w) →
      let res := prefixSearchRec O orig k acc
      res.length = m ∧ P res ∧ ∀ w : Word, w.length = m → P w → bitsToNatMSB res ≤ bitsToNatMSB w
  | 0, acc, hlen, hex, hmin => by
    simp only [prefixSearchRec]
    obtain ⟨ext, hext, hP⟩ := hex
    cases ext with
    | nil =>
      simp only [List.append_nil] at hP
      exact ⟨by omega, hP, fun w hw hPw => by simpa using hmin w hw hPw⟩
    | cons _ _ => simp at hext
  | k + 1, acc, hlen, hex, hmin => by
    simp only [prefixSearchRec]
    have hpref_len : (acc ++ [false]).length ≤ m := by simp; omega
    have hsub : m - (acc ++ [false]).length = k := by simp; omega
    by_cases h0 : O (pairWord orig (acc ++ [false])) = true
    · simp only [h0, ↓reduceIte]
      have hex' : ∃ ext : Word, ext.length = k ∧ P ((acc ++ [false]) ++ ext) := by
        obtain ⟨ext, hext, hP⟩ := (hO (acc ++ [false]) hpref_len).1 h0
        exact ⟨ext, by rw [hsub] at hext; exact hext, hP⟩
      apply prefixSearchRec_correct O orig P m hO k (acc ++ [false]) (by simp; omega) hex'
      intro w hw hPw
      have hEq : (acc ++ [false]) ++ List.replicate k false =
          acc ++ List.replicate (k + 1) false := by simp [List.replicate_succ, List.append_assoc]
      rw [hEq]; exact hmin w hw hPw
    · have hf : O (pairWord orig (acc ++ [false])) = false := by
        cases h : O (pairWord orig (acc ++ [false])) <;> simp_all
      simp only [hf, Bool.false_eq_true, ↓reduceIte]
      have hno0 : ¬ ∃ ext : Word, ext.length = k ∧ P ((acc ++ [false]) ++ ext) := by
        rintro ⟨ext, hext, hP⟩
        have := (hO (acc ++ [false]) hpref_len).2 ⟨ext, by rw [hsub]; exact hext, hP⟩
        rw [hf] at this; cases this
      obtain ⟨ext, hext, hP⟩ := hex
      cases ext with
      | nil => simp at hext
      | cons b bs =>
        have hbs : bs.length = k := by simp at hext; omega
        have hb : b = true := by
          cases b with
          | true => rfl
          | false => exact absurd ⟨bs, hbs, by simpa [List.append_assoc] using hP⟩ hno0
        subst hb
        have hex' : ∃ ext : Word, ext.length = k ∧ P ((acc ++ [true]) ++ ext) :=
          ⟨bs, hbs, by simpa [List.append_assoc] using hP⟩
        apply prefixSearchRec_correct O orig P m hO k (acc ++ [true]) (by simp; omega) hex'
        intro w hw hPw
        have hwmin := hmin w hw hPw
        have hsplit : w = w.take acc.length ++ w.drop acc.length := (List.take_append_drop _ _).symm
        have htake_len : (w.take acc.length).length = acc.length := by
          rw [List.length_take]; omega
        have hdrop_len : (w.drop acc.length).length = k + 1 := by simp; omega
        have hwmin1 : bitsToNatMSB acc * 2 ^ (k + 1) ≤
            bitsToNatMSB (w.take acc.length) * 2 ^ (k + 1) + bitsToNatMSB (w.drop acc.length) := by
          have hlhs : bitsToNatMSB (acc ++ List.replicate (k + 1) false) =
              bitsToNatMSB acc * 2 ^ (k + 1) := by
            rw [bitsToNatMSB_append, bitsToNatMSB_replicate_false, List.length_replicate, add_zero]
          have hrhs : bitsToNatMSB w =
              bitsToNatMSB (w.take acc.length) * 2 ^ (k + 1) + bitsToNatMSB (w.drop acc.length) := by
            conv_lhs => rw [hsplit]
            rw [bitsToNatMSB_append, hdrop_len]
          omega
        have hcmp : bitsToNatMSB acc ≤ bitsToNatMSB (w.take acc.length) := by
          have hdrop_lt : bitsToNatMSB (w.drop acc.length) < 2 ^ (k + 1) := by
            rw [← hdrop_len]; exact bitsToNatMSB_lt_two_pow _
          by_contra hlt
          push Not at hlt
          have hstep := Nat.mul_le_mul_right (2 ^ (k + 1))
            (by omega : bitsToNatMSB (w.take acc.length) + 1 ≤ bitsToNatMSB acc)
          have hdist : (bitsToNatMSB (w.take acc.length) + 1) * 2 ^ (k + 1) =
              bitsToNatMSB (w.take acc.length) * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          omega
        have hlhs_goal : bitsToNatMSB ((acc ++ [true]) ++ List.replicate k false) =
            bitsToNatMSB acc * 2 ^ (k + 1) + 2 ^ k := by
          rw [List.append_assoc, List.singleton_append, bitsToNatMSB_append]
          simp only [List.length_cons, List.length_replicate, bitsToNatMSB, ↓reduceIte,
            bitsToNatMSB_replicate_false, add_zero]
        have hrhs_goal : bitsToNatMSB w =
            bitsToNatMSB (w.take acc.length) * 2 ^ (k + 1) + bitsToNatMSB (w.drop acc.length) := by
          conv_lhs => rw [hsplit]
          rw [bitsToNatMSB_append, hdrop_len]
        rw [hlhs_goal, hrhs_goal]
        by_cases heq_pref : bitsToNatMSB acc = bitsToNatMSB (w.take acc.length)
        · have hacc_eq : acc = w.take acc.length :=
            bitsToNatMSB_inj_of_length_eq htake_len.symm heq_pref
          cases hd : w.drop acc.length with
          | nil => rw [hd] at hdrop_len; simp at hdrop_len
          | cons d ds =>
            rw [hd] at hdrop_len
            have hds : ds.length = k := by simp at hdrop_len; omega
            have hd_true : d = true := by
              cases d with
              | true => rfl
              | false =>
                exfalso; apply hno0
                refine ⟨ds, hds, ?_⟩
                have hwEq : (acc ++ [false]) ++ ds = w := by
                  rw [hacc_eq, List.append_assoc, List.singleton_append, ← hd, List.take_append_drop]
                rwa [hwEq]
            subst hd_true
            rw [heq_pref]
            simp only [bitsToNatMSB, hds, ↓reduceIte]
            omega
        · have hgt : bitsToNatMSB acc + 1 ≤ bitsToNatMSB (w.take acc.length) := by omega
          have hmul := Nat.mul_le_mul_right (2 ^ (k + 1)) hgt
          have hdist : (bitsToNatMSB acc + 1) * 2 ^ (k + 1) =
              bitsToNatMSB acc * 2 ^ (k + 1) + 2 ^ (k + 1) := by ring
          have hpow2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ k)
          omega

/-- **Upper Bound Theorem 1 (`FP^{Σ₂^{P, A}}` circuit finding for every `A ∈ InPPoly`):**
For every `A ∈ InPPoly` with polynomial circuit-size bound `p`, prefix binary search with a
concrete `Σ₂^{P, A}` oracle computes the lexicographically smallest size-`p(n)` circuit for `A^{=n}`
in `FP^{Σ₂^{P, A}}`, using `circuitEncLen n (p.eval n)` adaptive `Σ₂^{P, A}` queries. -/
theorem gw93_sigma2_oracle_finds_circuits_for_ppoly (A : Oracle) (p : PolyBound)
    (hA : ∀ n : Nat, ∃ C : Circuit, C.WellFormed n ∧ C.size ≤ p.eval n ∧
      ∀ x : Word, x.length = n → C.eval x = A x) :
    ∃ f : Word → Word, InFPSigma2Rel A f ∧ FindsMinLexCircuitsFor f A p := by
  classical
  obtain ⟨encB, hencB⟩ := circuitEncLen_poly_bound p
  let O_pref : Oracle := fun q =>
    let n := (fstWord q).length
    let pref := sndWord q
    let s := p.eval n
    decide (∃ ext : Word, ext.length = circuitEncLen n s - pref.length ∧
      ∃ C : Circuit, decodeCircuit n s (pref ++ ext) = some C ∧
        ∀ x : Word, x.length = n → C.eval x = A x)
  let V : OracleProg :=
    let uP := OracleProg.comp .fst .fst
    let prefP := OracleProg.comp .snd .fst
    let extP := OracleProg.comp .fst .snd
    let xP := OracleProg.comp .snd .snd
    let sP := OracleProg.polyU p uP
    let encP := OracleProg.app prefP extP
    let encLenP := OracleProg.circEncLenU uP sP
    .ite (.lenEq encP encLenP)
      (.ite (.validCirc uP sP encP)
        (.ite (.lenEq xP uP)
          (.eqW (.evalCirc uP sP encP xP) (.query xP))
          (.const [true]))
        (.const [false]))
      (.const [false])
  have hO_sigma2 : InSigma2Rel A O_pref := by
    obtain ⟨tB, htB⟩ := V.exists_poly_cost_pair3
    refine ⟨V, encB, PolyBound.linear 1, tB, htB A, fun q => ?_⟩
    dsimp only [O_pref]; rw [decide_eq_true_iff]
    set n := (fstWord q).length; set s := p.eval n; set m := circuitEncLen n s; set pref := sndWord q
    have hV_acc : ∀ ext x,
        V.accepts A (pairWord q (pairWord ext x)) = true ↔
          (pref ++ ext).length = m ∧ isValidCircuitEnc n s (pref ++ ext) = true ∧
          (x.length = n → evalEncodedCircuit n s (pref ++ ext) x = A x) := by
      intro ext x
      dsimp only [V]
      simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, unary_length]
      change wordToBool (if decide ((pref ++ ext).length = m) then
        if isValidCircuitEnc n s (pref ++ ext) then
          if decide (x.length = n) then [decide ([evalEncodedCircuit n s (pref ++ ext) x] = [A x])]
          else [true]
        else [false]
      else [false]) = true ↔ _
      by_cases h1 : (pref ++ ext).length = m
      · by_cases h2 : isValidCircuitEnc n s (pref ++ ext) = true
        · by_cases h3 : x.length = n
          · simp only [h1, h2, h3, decide_true, ↓reduceIte, wordToBool_singleton, true_and,
              true_imp_iff, decide_eq_true_eq, List.cons.injEq, and_true]
          · simp only [h1, h2, h3, decide_true, decide_false, ↓reduceIte, wordToBool_singleton,
              true_and, false_imp_iff, Bool.false_eq_true]
        · simp only [h1, h2, decide_true, ↓reduceIte, wordToBool_singleton, true_and,
            Bool.false_eq_true, false_iff, not_and]
          intro h2'; cases h2'
      · simp only [h1, decide_false, ↓reduceIte, wordToBool_singleton, Bool.false_eq_true,
          false_iff, not_and]
        intro h1'; cases h1'
    constructor
    · rintro ⟨ext, _, C, hdec, hC⟩
      have hlen_pe : (pref ++ ext).length = m := (decodeCircuit_sound hdec).2.2
      have hlen_ext : ext.length ≤ encB.eval q.length :=
        le_trans (by simp at hlen_pe; omega : ext.length ≤ m)
          (le_trans (hencB n n le_rfl) (encB.mono (fstWord_length_le q)))
      refine ⟨ext, hlen_ext, fun x _ => (hV_acc ext x).2 ⟨hlen_pe, by simp [isValidCircuitEnc, hdec],
        fun hx => by simp [evalEncodedCircuit, hdec, hC x hx]⟩⟩
    · rintro ⟨ext, _, hall⟩
      have h0 := (hV_acc ext []).1 (hall [] (by simp))
      have hvalid := h0.2.1; unfold isValidCircuitEnc at hvalid
      cases hdec : decodeCircuit n s (pref ++ ext) with
      | none => rw [hdec] at hvalid; cases hvalid
      | some C =>
        refine ⟨ext, by simp at h0; omega, C, hdec, fun x hx => ?_⟩
        have hn_le : n ≤ q.length := fstWord_length_le q
        have hx_le : x.length ≤ (PolyBound.linear 1).eval q.length :=
          le_trans (by omega : x.length ≤ q.length) (PolyBound.le_linear q.length)
        simpa [evalEncodedCircuit, hdec] using ((hV_acc ext x).1 (hall x hx_le)).2.2 hx
  let M : OracleProg := prefixSearchProg (.circEncLenU .id (.polyU p .id))
  obtain ⟨tM, htM⟩ := M.exists_poly_cost
  refine ⟨M.eval O_pref, ⟨O_pref, hO_sigma2, ⟨M, tM, fun _ => rfl, htM O_pref⟩⟩, ?_⟩
  have hrun : ∀ n,
      let s := p.eval n
      let m := circuitEncLen n s
      let P : Word → Prop := fun e => ∃ C : Circuit, decodeCircuit n s e = some C ∧
        ∀ x : Word, x.length = n → C.eval x = A x
      (M.eval O_pref (unary n)).length = m ∧ P (M.eval O_pref (unary n)) ∧
        ∀ e : Word, e.length = m → P e →
          bitsToNatMSB (M.eval O_pref (unary n)) ≤ bitsToNatMSB e := by
    intro n
    set s := p.eval n; set m := circuitEncLen n s
    let P : Word → Prop := fun e => ∃ C : Circuit, decodeCircuit n s e = some C ∧
      ∀ x : Word, x.length = n → C.eval x = A x
    have hMeq : M.eval O_pref (unary n) = prefixSearchRec O_pref (unary n) m [] := by
      dsimp only [M, prefixSearchProg]
      simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
      change iterEval (prefixStepProg.eval O_pref) (unary n) m m [] = _
      exact iterEval_prefixStep O_pref (unary n) m m [] (by simp)
    rw [hMeq]
    obtain ⟨C₀, hwf₀, hsz₀, hev₀⟩ := hA n
    have hex₀ : ∃ ext : Word, ext.length = m ∧ P ([] ++ ext) :=
      ⟨encodeCircuit n s C₀, encodeCircuit_length n s C₀ hsz₀,
        ⟨C₀.padTo s, decodeCircuit_encodeCircuit n s C₀ hwf₀ hsz₀, fun x hx => by
          rw [C₀.eval_padTo s x hwf₀.1, hev₀ x hx]⟩⟩
    have hO_eq : ∀ pref : Word, pref.length ≤ m →
        (O_pref (pairWord (unary n) pref) = true ↔
          ∃ ext : Word, ext.length = m - pref.length ∧ P (pref ++ ext)) := by
      intro pref _; dsimp only [O_pref, P]
      simp only [fstWord_pairWord, sndWord_pairWord, unary_length, decide_eq_true_iff]; rfl
    exact prefixSearchRec_correct O_pref (unary n) P m hO_eq m [] (by simp) hex₀
      (fun _ _ _ => by simp [bitsToNatMSB_replicate_false])
  refine ⟨fun n => ?_, fun n e he hP => (hrun n).2.2 e he hP⟩
  obtain ⟨C, hdec, hC⟩ := (hrun n).2.1
  have ⟨hwf, hsz, _⟩ := decodeCircuit_sound hdec
  exact ⟨C, hdec, hwf, by omega, hC⟩

/-- **Upper Bound Theorem 2 (`FP^{NP^A}` circuit finding for every polynomially sparse set):**
For every `p`-sparse oracle `A`, enumerating all `≤ p(n)` strings of `A^{=n}` by adaptive prefix
search with an `NP^A` oracle computes polynomial-size circuits for `A` in `FP^{NP^A}`. -/
theorem gw93_sparse_np_oracle_finds_circuits (A : Oracle) (p : PolyBound) (hs : IsSparse A p) :
    ∃ f : Word → Word, ∃ q : PolyBound, InFPSigma1Rel A f ∧ FindsCircuitsFor f A q := by
  classical
  let O_ext : Oracle := fun q =>
    let ctx := fstWord q
    let n := (fstWord ctx).length
    let foundW := sndWord ctx
    let pref := sndWord q
    decide (∃ ext : Word, (pref ++ ext).length = n ∧
      A (pref ++ ext) = true ∧ (pref ++ ext) ∉ decodeWordList foundW)
  let V : OracleProg :=
    let ctxP := OracleProg.comp .fst .fst
    let uP := OracleProg.comp .fst ctxP
    let foundP := OracleProg.comp .snd ctxP
    let prefP := OracleProg.comp .snd .fst
    let candP := OracleProg.app prefP .snd
    .ite (.lenEq candP uP)
      (.ite (.query candP)
        (.ite (.inList candP foundP) (.const [false]) (.const [true]))
        (.const [false]))
      (.const [false])
  have hO_np : InNPRel A O_ext := by
    obtain ⟨tV, htV⟩ := V.exists_poly_cost_pair2
    refine ⟨V, PolyBound.linear 1, tV, htV A, fun q => ?_⟩
    dsimp only [O_ext]; rw [decide_eq_true_iff]
    set ctx := fstWord q; set n := (fstWord ctx).length
    set foundW := sndWord ctx; set pref := sndWord q
    have hV_acc : ∀ ext,
        V.accepts A (pairWord q ext) = true ↔
          (pref ++ ext).length = n ∧ A (pref ++ ext) = true ∧
            (pref ++ ext) ∉ decodeWordList foundW := by
      intro ext
      dsimp only [V]
      simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton]
      change wordToBool (if decide ((pref ++ ext).length = n) then
        if A (pref ++ ext) then
          if decide (pref ++ ext ∈ decodeWordList foundW) then [false] else [true]
        else [false]
      else [false]) = true ↔ _
      by_cases h1 : (pref ++ ext).length = n
      · cases h2 : A (pref ++ ext)
        · simp only [h1, decide_true, ↓reduceIte, wordToBool_singleton, Bool.false_eq_true,
            false_iff, not_and]
          intro _ h; cases h
        · by_cases h3 : pref ++ ext ∈ decodeWordList foundW
          · simp only [h1, h3, decide_true, ↓reduceIte, wordToBool_singleton,
              Bool.false_eq_true, false_iff, not_and, not_not]
            intro _ _; trivial
          · simp only [h1, h3, decide_true, decide_false, ↓reduceIte, wordToBool_singleton,
              Bool.false_eq_true, true_and, not_false_eq_true]
      · simp only [h1, decide_false, ↓reduceIte, wordToBool_singleton, Bool.false_eq_true,
          false_iff, not_and]
        intro h1'; cases h1'
    constructor
    · rintro ⟨ext, hlen, hA, hnot⟩
      have hn_le : n ≤ q.length := le_trans (fstWord_length_le _) (fstWord_length_le _)
      have hlin := PolyBound.le_linear q.length
      exact ⟨ext, by simp at hlen; omega, (hV_acc ext).2 ⟨hlen, hA, hnot⟩⟩
    · rintro ⟨ext, _, hacc⟩; exact ⟨ext, (hV_acc ext).1 hacc⟩
  let qB : PolyBound := (p.mul (PolyBound.linear 5)).add (PolyBound.const 2)
  let clampB : PolyBound := p.mul (PolyBound.linear 4)
  let outerStep : OracleProg :=
    let origP := OracleProg.fst
    let foundP := OracleProg.comp .snd .snd
    let ctxP := OracleProg.pair origP foundP
    let hasNewP := OracleProg.query (.pair ctxP (.const []))
    let findOneP := OracleProg.comp (prefixSearchProg .fst) ctxP
    .ite hasNewP (.pair findOneP foundP) foundP
  let M : OracleProg :=
    .listCircEnc .id (.polyU qB .id)
      (.iter (.polyU p .id) (.polyU clampB .id) (.const []) outerStep)
  have hcl_bound : ∀ (n : Nat) (ws : List Word),
      ws.length ≤ p.eval n → (∀ w ∈ ws, w.length = n) → (encodeWordList ws).length ≤ clampB.eval n := by
    intro n ws hlen hwlen
    have he := encodeWordList_length_le ws n (fun w hw => le_of_eq (hwlen w hw))
    have hlin4 : 2 * n + 1 ≤ (PolyBound.linear 4).eval n := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    exact le_trans he (le_trans (Nat.mul_le_mul hlen hlin4) (PolyBound.mul_le p (PolyBound.linear 4) n))
  have hloop : ∀ n k (ws : List Word),
      ws.Nodup → (∀ w ∈ ws, w.length = n ∧ A w = true) → ws.length + k ≤ p.eval n →
      let res := iterEval (outerStep.eval O_ext) (unary n) (clampB.eval n) k (encodeWordList ws)
      ∃ ws' : List Word, res = encodeWordList ws' ∧ ws'.Nodup ∧
        (∀ w ∈ ws', w.length = n ∧ A w = true) ∧ (∀ w ∈ ws, w ∈ ws') ∧
        (ws'.length = ws.length + k ∨ ∀ x : Word, x.length = n → A x = true → x ∈ ws') := by
    intro n k
    induction k with
    | zero =>
      intro ws hnd hsub hle
      have hcl := hcl_bound n ws (by omega) (fun w hw => (hsub w hw).1)
      exact ⟨ws, by simp [iterEval, List.take_of_length_le hcl], hnd, hsub, fun _ h => h, Or.inl (by omega)⟩
    | succ m ih =>
      intro ws hnd hsub hle
      set ctx := pairWord (unary n) (encodeWordList ws)
      have hstep_eq : outerStep.eval O_ext (pairWord (unary n) (pairWord (unary m) (encodeWordList ws))) =
          if O_ext (pairWord ctx []) then pairWord (prefixSearchRec O_ext ctx n []) (encodeWordList ws)
          else encodeWordList ws := by
        dsimp only [outerStep, prefixSearchProg, ctx]
        simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord,
          wordToBool_singleton, unary_length]
        split_ifs
        · congr 1; exact iterEval_prefixStep O_ext _ n n [] (by simp)
        · rfl
      simp only [iterEval, hstep_eq]
      by_cases hnew : O_ext (pairWord ctx []) = true
      · simp only [hnew, ↓reduceIte]
        set w_new := prefixSearchRec O_ext ctx n []
        let P : Word → Prop := fun x => x.length = n ∧ A x = true ∧ x ∉ ws
        have hO_eq : ∀ pref : Word, pref.length ≤ n →
            (O_ext (pairWord ctx pref) = true ↔
              ∃ ext : Word, ext.length = n - pref.length ∧ P (pref ++ ext)) := by
          intro pref _; dsimp only [O_ext, ctx, P]
          simp only [fstWord_pairWord, sndWord_pairWord, unary_length,
            decodeWordList_encodeWordList, decide_eq_true_iff]
          exact ⟨fun ⟨e, hl, hA, hn⟩ => ⟨e, by simp at hl; omega, hl, hA, hn⟩,
            fun ⟨e, _, hl, hA, hn⟩ => ⟨e, hl, hA, hn⟩⟩
        have hex0 : ∃ ext : Word, ext.length = n ∧ P ([] ++ ext) := by
          simpa using (hO_eq [] (Nat.zero_le n)).1 hnew
        have ⟨_, hPw, _⟩ := prefixSearchRec_correct O_ext ctx P n hO_eq n [] (by simp) hex0
          (fun _ _ _ => by simp [bitsToNatMSB_replicate_false])
        have hcl1 := hcl_bound n (w_new :: ws) (by simp; omega) (fun u hu => by
          rcases List.mem_cons.1 hu with rfl | hu
          · exact hPw.1
          · exact (hsub u hu).1)
        have htake : (pairWord w_new (encodeWordList ws)).take (clampB.eval n) =
            encodeWordList (w_new :: ws) := List.take_of_length_le hcl1
        rw [htake]
        obtain ⟨ws', hres, hnd', hsub', hmem', hdone⟩ :=
          ih (w_new :: ws) (List.nodup_cons.2 ⟨hPw.2.2, hnd⟩)
            (fun u hu => by
              rcases List.mem_cons.1 hu with rfl | hu
              · exact ⟨hPw.1, hPw.2.1⟩
              · exact hsub u hu)
            (by simp; omega)
        exact ⟨ws', hres, hnd', hsub', fun u hu => hmem' u (List.mem_cons_of_mem _ hu),
          hdone.imp (by simp; omega) id⟩
      · have hf : O_ext (pairWord ctx []) = false := by
          cases h : O_ext (pairWord ctx []) <;> simp_all
        simp only [hf, Bool.false_eq_true, ↓reduceIte]
        have hall : ∀ x : Word, x.length = n → A x = true → x ∈ ws := by
          intro x hx hAx; by_contra hnot
          have ht : O_ext (pairWord ctx []) = true := by
            dsimp only [O_ext, ctx]
            simp only [fstWord_pairWord, sndWord_pairWord, unary_length,
              decodeWordList_encodeWordList, decide_eq_true_iff]
            exact ⟨x, hx, hAx, hnot⟩
          rw [hf] at ht; cases ht
        have hcl := hcl_bound n ws (by omega) (fun w hw => (hsub w hw).1)
        rw [List.take_of_length_le hcl]
        obtain ⟨ws', hres, hnd', hsub', hmem', _⟩ := ih ws hnd hsub (by omega)
        exact ⟨ws', hres, hnd', hsub', hmem', Or.inr (fun x hx hAx => hmem' x (hall x hx hAx))⟩
  obtain ⟨tM, htM⟩ := M.exists_poly_cost
  refine ⟨M.eval O_ext, qB, ⟨O_ext, hO_np, ⟨M, tM, fun _ => rfl, htM O_ext⟩⟩, fun n => ?_⟩
  obtain ⟨ws_true, hws_len, _, hws_mem⟩ := hs n
  obtain ⟨ws', hres, hnd', hsub', _, hdone⟩ :=
    hloop n (p.eval n) [] List.nodup_nil (fun _ h => by cases h) (by simp)
  have hcard_bound : ∀ (ls : List Word), ls.Nodup → (∀ u ∈ ls, u.length = n ∧ A u = true) →
      ls.length ≤ p.eval n := by
    intro ls hnd_ls hsub_ls
    have h1 : ls.toFinset.card = ls.length := List.toFinset_card_of_nodup hnd_ls
    have h2 : ls.toFinset ⊆ ws_true.toFinset := fun u hu =>
      List.mem_toFinset.2 ((hws_mem u (hsub_ls u (List.mem_toFinset.1 hu)).1).1
        (hsub_ls u (List.mem_toFinset.1 hu)).2)
    have h3 := Finset.card_le_card h2
    have h4 := List.toFinset_card_le ws_true
    omega
  have hall : ∀ x : Word, x.length = n → A x = true → x ∈ ws' := by
    rcases hdone with hcard | hall
    · intro x hx hAx; by_contra hnot
      have hbad := hcard_bound (x :: ws') (List.nodup_cons.2 ⟨hnot, hnd'⟩) (fun u hu => by
        rcases List.mem_cons.1 hu with rfl | hu
        · exact ⟨hx, hAx⟩
        · exact hsub' u hu)
      simp at hcard hbad; omega
    · exact hall
  have hM_eq : M.eval O_ext (unary n) = encodeCircuit n (qB.eval n) (listCircuit n ws') := by
    dsimp only [M]
    simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
    change encodeListCircuitWord n (qB.eval n)
      (iterEval (outerStep.eval O_ext) (unary n) (clampB.eval n) (p.eval n) (encodeWordList [])) = _
    rw [hres]; unfold encodeListCircuitWord; rw [decodeWordList_encodeWordList]
    have hfilt : ws'.filter (fun u => u.length == n) = ws' :=
      List.filter_eq_self.2 (fun u hu => by simp [(hsub' u hu).1])
    rw [hfilt]
  have ⟨hwf, hsz, hev⟩ := listCircuit_spec n ws' (fun u hu => (hsub' u hu).1)
  have hsz_qB : (listCircuit n ws').size ≤ qB.eval n := by
    have hws'_le := hcard_bound ws' hnd' hsub'
    have hlin : 3 * n + 2 ≤ (PolyBound.linear 5).eval n := by
      simp [PolyBound.linear, PolyBound.eval]; omega
    have hmul := Nat.mul_le_mul hws'_le hlin
    have hpm := PolyBound.mul_le p (PolyBound.linear 5) n
    have hadd := PolyBound.add_le (p.mul (PolyBound.linear 5)) (PolyBound.const 2) n
    have hc := PolyBound.le_const 2 n
    dsimp only [qB]; omega
  refine ⟨(listCircuit n ws').padTo (qB.eval n), ?_, hwf.padTo _, ?_, fun x hx => ?_⟩
  · rw [hM_eq]; exact decodeCircuit_encodeCircuit n (qB.eval n) (listCircuit n ws') hwf hsz_qB
  · rw [Circuit.size_padTo _ _ hsz_qB]
  · rw [Circuit.eval_padTo _ _ _ hwf.1]
    cases hAx : A x with
    | true => exact (hev x hx).2 (hall x hx hAx)
    | false =>
      cases hCx : (listCircuit n ws').eval x with
      | false => rfl
      | true => have := (hsub' x ((hev x hx).1 hCx)).2; rw [hAx] at this; cases this

/-- Downward self-reducibility: a clocked `OracleProg` `R` decides `A x` by querying only
strictly shorter strings `q.length < x.length`. -/
def IsDownwardSelfReducible (A : Oracle) : Prop :=
  ∃ R : OracleProg, ∃ t : PolyBound,
    (∀ x, R.accepts A x = A x) ∧
    (∀ x, R.cost A x ≤ t.eval x.length) ∧
    (∀ x, ∀ q ∈ R.queries A x, q.length < x.length)

/-- **Upper Bound Theorem 3 (Downward Self-Reducible `P/poly` Sets in Unrelativized `FP^{Σ₂^P}`):**
Every downward self-reducible `A ∈ InPPoly` admits polynomial-size circuits computable in
unrelativized `FP^{Σ₂^P}` (making zero queries to `A`). -/
theorem gw93_self_reducible_unrelativized_sigma2_finds_circuits (A : Oracle) (p : PolyBound)
    (hA : ∀ n : Nat, ∃ C : Circuit, C.WellFormed n ∧ C.size ≤ p.eval n ∧
      ∀ x : Word, x.length = n → C.eval x = A x)
    (hDSR : IsDownwardSelfReducible A) :
    ∃ f : Word → Word, InFPSigma2Rel emptyOracle f ∧ FindsCircuitsFor f A p := by
  classical
  obtain ⟨R, _, hR_acc, _, hR_short⟩ := hDSR
  obtain ⟨encB, hencB⟩ := circuitEncLen_poly_bound p
  obtain ⟨tblB, htblB⟩ := exists_circuit_table_for_ppoly A p hA
  have htbl_self_cons : ∀ (n s : Nat) (tbl : Word),
      (∀ x : Word, x.length ≤ n →
        evalCircuitTable s tbl x = R.accepts (evalCircuitTable s tbl) x) →
      ∀ x : Word, x.length ≤ n → evalCircuitTable s tbl x = A x := by
    intro n s tbl hcons x hx
    generalize hm : x.length = m at hx ⊢
    induction m using Nat.strong_induction_on generalizing x with
    | h m ih =>
      rw [hcons x (by omega)]
      have hcongr := R.congr_queries A (evalCircuitTable s tbl) x (fun q hq => by
        have hlt : q.length < m := by rw [← hm]; exact hR_short x q hq
        exact (ih q.length hlt q rfl (by omega)).symm)
      have hacc : R.accepts A x = R.accepts (evalCircuitTable s tbl) x := by
        unfold OracleProg.accepts; rw [hcongr.1]
      rw [← hacc, hR_acc x]
  let O_sr : Oracle := fun q =>
    let n := (fstWord q).length
    let pref := sndWord q
    let s := p.eval n
    decide (∃ ext : Word, ext.length = circuitEncLen n s - pref.length ∧
      ∃ C : Circuit, decodeCircuit n s (pref ++ ext) = some C ∧
        ∀ x : Word, x.length = n → C.eval x = A x)
  let V_sr : OracleProg :=
    let uP := OracleProg.comp .fst .fst
    let prefP := OracleProg.comp .snd .fst
    let yP := OracleProg.comp .fst .snd
    let extP := OracleProg.comp .fst yP
    let tblP := OracleProg.comp .snd yP
    let xP := OracleProg.comp .snd .snd
    let sP := OracleProg.polyU p uP
    let encP := OracleProg.app prefP extP
    let encLenP := OracleProg.circEncLenU uP sP
    let tblEvalP := OracleProg.evalCircTable sP tblP xP
    let rSimBitP := OracleProg.ite
      (.comp R.substTable (.pair (.pair sP tblP) xP)) (.const [true]) (.const [false])
    .ite (.lenEq encP encLenP)
      (.ite (.validCirc uP sP encP)
        (.ite (.lenLe xP uP)
          (.ite (.eqW tblEvalP rSimBitP)
            (.ite (.lenEq xP uP)
              (.eqW (.evalCirc uP sP encP xP) tblEvalP)
              (.const [true]))
            (.const [false]))
          (.const [true]))
        (.const [false]))
      (.const [false])
  have hO_sigma2 : InSigma2Rel emptyOracle O_sr := by
    let w₁B : PolyBound := ((encB.mul (PolyBound.const 2)).add tblB).add (PolyBound.const 1)
    obtain ⟨tB, htB⟩ := V_sr.exists_poly_cost_pair3
    refine ⟨V_sr, w₁B, PolyBound.linear 1, tB, htB emptyOracle, fun q => ?_⟩
    dsimp only [O_sr]; rw [decide_eq_true_iff]
    set n := (fstWord q).length; set s := p.eval n; set m := circuitEncLen n s; set pref := sndWord q
    have hV_acc : ∀ y x,
        V_sr.accepts emptyOracle (pairWord q (pairWord y x)) = true ↔
          (pref ++ fstWord y).length = m ∧ isValidCircuitEnc n s (pref ++ fstWord y) = true ∧
          (x.length ≤ n →
            evalCircuitTable s (sndWord y) x = R.accepts (evalCircuitTable s (sndWord y)) x ∧
            (x.length = n →
              evalEncodedCircuit n s (pref ++ fstWord y) x = evalCircuitTable s (sndWord y) x)) := by
      intro y x
      have hsim : R.substTable.eval emptyOracle
          (pairWord (pairWord (unary s) (sndWord y)) x) = R.eval (evalCircuitTable s (sndWord y)) x := by
        simpa using R.substTable_eval (unary s) (sndWord y) x
      have hrb :
          (if wordToBool (R.substTable.eval emptyOracle
            (pairWord (pairWord (unary s) (sndWord y)) x)) then [true] else [false]) =
            [R.accepts (evalCircuitTable s (sndWord y)) x] := by
        rw [hsim]; unfold OracleProg.accepts
        cases wordToBool (R.eval (evalCircuitTable s (sndWord y)) x) <;> rfl
      have hL : V_sr.accepts emptyOracle (pairWord q (pairWord y x)) =
          wordToBool (if decide ((pref ++ fstWord y).length = m) then
            if isValidCircuitEnc n s (pref ++ fstWord y) then
              if decide (x.length ≤ n) then
                if decide ([evalCircuitTable s (sndWord y) x] =
                    [R.accepts (evalCircuitTable s (sndWord y)) x]) then
                  if decide (x.length = n) then
                    [decide ([evalEncodedCircuit n s (pref ++ fstWord y) x] =
                      [evalCircuitTable s (sndWord y) x])]
                  else [true]
                else [false]
              else [true]
            else [false]
          else [false]) := by
        dsimp only [V_sr]
        simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
          sndWord_pairWord, wordToBool_singleton, unary_length]
        have hrb' :
            (if wordToBool (R.substTable.eval emptyOracle
              (pairWord (pairWord (unary (p.eval (fstWord q).length)) (sndWord y)) x)) then [true]
            else [false]) = [R.accepts (evalCircuitTable s (sndWord y)) x] := hrb
        simp only [hrb']
        rfl
      rw [hL]
      by_cases h1 : (pref ++ fstWord y).length = m
      · by_cases h2 : isValidCircuitEnc n s (pref ++ fstWord y) = true
        · by_cases h3 : x.length ≤ n
          · by_cases h4 : evalCircuitTable s (sndWord y) x =
                R.accepts (evalCircuitTable s (sndWord y)) x
            · by_cases h5 : x.length = n
              · simp [h1, h2, h4, h5]
              · simp [h1, h2, h3, h4, h5]
            · simp [h1, h2, h3, h4]
          · simp [h1, h2, h3]
        · simp [h1, h2]
      · simp only [h1, decide_false, ↓reduceIte, wordToBool_singleton, Bool.false_eq_true,
          false_iff, not_and]
        intro h; cases h
    constructor
    · rintro ⟨ext, _, C, hdec, hC⟩
      obtain ⟨tbl, htbl_len, htbl_eq⟩ := htblB n
      have hlen_pe : (pref ++ ext).length = m := (decodeCircuit_sound hdec).2.2
      have hn_le : n ≤ q.length := fstWord_length_le q
      have hext_le : ext.length ≤ encB.eval q.length :=
        le_trans (by simp at hlen_pe; omega : ext.length ≤ m)
          (le_trans (hencB n n le_rfl) (encB.mono hn_le))
      have hy_le : (pairWord ext tbl).length ≤ w₁B.eval q.length := by
        rw [pairWord_length]
        have htbl_q : tbl.length ≤ tblB.eval q.length := le_trans htbl_len (tblB.mono hn_le)
        have h2e : 2 * encB.eval q.length ≤ (encB.mul (PolyBound.const 2)).eval q.length := by
          have hm := PolyBound.mul_le encB (PolyBound.const 2) q.length
          have hc2 := PolyBound.le_const 2 q.length
          have : encB.eval q.length * 2 ≤ encB.eval q.length * (PolyBound.const 2).eval q.length :=
            Nat.mul_le_mul_left _ hc2
          omega
        have ha1 := PolyBound.add_le (encB.mul (PolyBound.const 2)) tblB q.length
        have ha2 := PolyBound.add_le ((encB.mul (PolyBound.const 2)).add tblB)
          (PolyBound.const 1) q.length
        have hc1 := PolyBound.le_const 1 q.length
        dsimp only [w₁B]; omega
      refine ⟨pairWord ext tbl, hy_le, fun x _ => (hV_acc (pairWord ext tbl) x).2 ?_⟩
      simp only [fstWord_pairWord, sndWord_pairWord]
      refine ⟨hlen_pe, by simp [isValidCircuitEnc, hdec], fun hxle => ⟨?_, fun hxn => ?_⟩⟩
      · rw [htbl_eq x hxle]
        have hcongr := R.congr_queries A (evalCircuitTable s tbl) x (fun q' hq' =>
          (htbl_eq q' (by have := hR_short x q' hq'; omega)).symm)
        have hacc : R.accepts A x = R.accepts (evalCircuitTable s tbl) x := by
          unfold OracleProg.accepts; rw [hcongr.1]
        rw [← hacc, hR_acc x]
      · rw [htbl_eq x hxle]; simp [evalEncodedCircuit, hdec, hC x hxn]
    · rintro ⟨y, _, hall⟩
      have h0 := (hV_acc y []).1 (hall [] (by simp))
      have hvalid := h0.2.1; unfold isValidCircuitEnc at hvalid
      cases hdec : decodeCircuit n s (pref ++ fstWord y) with
      | none => rw [hdec] at hvalid; cases hvalid
      | some C =>
        have hcons : ∀ x : Word, x.length ≤ n →
            evalCircuitTable s (sndWord y) x = R.accepts (evalCircuitTable s (sndWord y)) x := by
          intro x hx
          have hx_le : x.length ≤ (PolyBound.linear 1).eval q.length :=
            le_trans (le_trans hx (fstWord_length_le q)) (PolyBound.le_linear q.length)
          exact ((hV_acc y x).1 (hall x hx_le)).2.2 hx |>.1
        have htbl_A := htbl_self_cons n s (sndWord y) hcons
        refine ⟨fstWord y, by simp at h0; omega, C, hdec, fun x hx => ?_⟩
        have hx_le : x.length ≤ (PolyBound.linear 1).eval q.length :=
          le_trans (le_trans (by omega : x.length ≤ n) (fstWord_length_le q))
            (PolyBound.le_linear q.length)
        have heq := ((hV_acc y x).1 (hall x hx_le)).2.2 (by omega) |>.2 hx
        rw [htbl_A x (by omega)] at heq
        simpa [evalEncodedCircuit, hdec] using heq
  let M : OracleProg := prefixSearchProg (.circEncLenU .id (.polyU p .id))
  obtain ⟨tM, htM⟩ := M.exists_poly_cost
  refine ⟨M.eval O_sr, ⟨O_sr, hO_sigma2, ⟨M, tM, fun _ => rfl, htM O_sr⟩⟩, fun n => ?_⟩
  set s := p.eval n; set m := circuitEncLen n s
  let P : Word → Prop := fun e => ∃ C : Circuit, decodeCircuit n s e = some C ∧
    ∀ x : Word, x.length = n → C.eval x = A x
  have hMeq : M.eval O_sr (unary n) = prefixSearchRec O_sr (unary n) m [] := by
    dsimp only [M, prefixSearchProg]
    simp only [OracleProg.eval, PrimOp.eval, fstWord_pairWord, sndWord_pairWord, unary_length]
    change iterEval (prefixStepProg.eval O_sr) (unary n) m m [] = _
    exact iterEval_prefixStep O_sr (unary n) m m [] (by simp)
  obtain ⟨C₀, hwf₀, hsz₀, hev₀⟩ := hA n
  have hex₀ : ∃ ext : Word, ext.length = m ∧ P ([] ++ ext) :=
    ⟨encodeCircuit n s C₀, encodeCircuit_length n s C₀ hsz₀,
      ⟨C₀.padTo s, decodeCircuit_encodeCircuit n s C₀ hwf₀ hsz₀, fun x hx => by
        rw [C₀.eval_padTo s x hwf₀.1, hev₀ x hx]⟩⟩
  have hO_eq : ∀ pref : Word, pref.length ≤ m →
      (O_sr (pairWord (unary n) pref) = true ↔
        ∃ ext : Word, ext.length = m - pref.length ∧ P (pref ++ ext)) := by
    intro pref _; dsimp only [O_sr, P]
    simp only [fstWord_pairWord, sndWord_pairWord, unary_length, decide_eq_true_iff]; rfl
  have ⟨_, ⟨C, hdec, hC⟩, _⟩ := prefixSearchRec_correct O_sr (unary n) P m hO_eq m [] (by simp)
    hex₀ (fun _ _ _ => by simp [bitsToNatMSB_replicate_false])
  rw [← hMeq] at hdec
  have ⟨hwf, hsz, _⟩ := decodeCircuit_sound hdec
  exact ⟨C, hdec, hwf, by omega, hC⟩

/-- **Extended Low Hierarchy Level 3 (`A ∈ InPPoly → A ∈ EL₃`):**
For every `A ∈ InPPoly` and every `L ∈ Σ₃^{P, A}`, there exists an unrelativized `NP` oracle
`S ∈ NP` (`InNPRel emptyOracle S`) such that `L ∈ Σ₂^{P, A ⊕ S}`. -/
theorem gw93_ppoly_in_el3 (A : Oracle) (hA : InPPoly A) (L : Oracle) (hL : InSigma3Rel A L) :
    ∃ S : Oracle, InNPRel emptyOracle S ∧ InSigma2Rel (joinOracle A S) L := by
  classical
  obtain ⟨p, hp⟩ := hA
  obtain ⟨V, w₁B, w₂B, w₃B, tV, htV, hLspec⟩ := hL
  obtain ⟨tblB, htblB⟩ := exists_circuit_table_for_ppoly A p hp
  let sumB : PolyBound := (((PolyBound.linear 1).add w₁B).add w₂B).add w₃B
  let qMaxB : PolyBound := tV.comp sumB
  have hqMax : ∀ x y₁ y₂ y₃ : Word,
      y₁.length ≤ w₁B.eval x.length → y₂.length ≤ w₂B.eval x.length →
      y₃.length ≤ w₃B.eval x.length →
      V.cost A (pairWord x (pairWord y₁ (pairWord y₂ y₃))) ≤ qMaxB.eval x.length := by
    intro x y₁ y₂ y₃ hy₁ hy₂ hy₃
    have hsum : x.length + y₁.length + y₂.length + y₃.length ≤ sumB.eval x.length := by
      have hlin := PolyBound.le_linear x.length
      have ha1 := PolyBound.add_le (PolyBound.linear 1) w₁B x.length
      have ha2 := PolyBound.add_le ((PolyBound.linear 1).add w₁B) w₂B x.length
      have ha3 := PolyBound.add_le (((PolyBound.linear 1).add w₁B).add w₂B) w₃B x.length
      dsimp only [sumB]; omega
    exact le_trans (htV x y₁ y₂ y₃) (le_trans (tV.mono hsum) (PolyBound.comp_le tV sumB x.length))
  let S : Oracle := fun u =>
    let ctx := fstWord u
    let sW := fstWord ctx; let tbl := sndWord ctx
    let body := sndWord u
    let x := fstWord body; let y₁ := fstWord (sndWord body); let y₂ := sndWord (sndWord body)
    decide (∃ y₃ : Word, y₃.length ≤ w₃B.eval x.length ∧
      V.accepts (evalCircuitTable sW.length tbl) (pairWord x (pairWord y₁ (pairWord y₂ y₃))) = true)
  let V_S : OracleProg :=
    let uP := OracleProg.fst
    let ctxP := OracleProg.comp .fst uP
    let bodyP := OracleProg.comp .snd uP
    let xP := OracleProg.comp .fst bodyP
    let y₁P := OracleProg.comp .fst (.comp .snd bodyP)
    let y₂P := OracleProg.comp .snd (.comp .snd bodyP)
    let argP := OracleProg.pair xP (.pair y₁P (.pair y₂P .snd))
    .ite (.lenLe .snd (.polyU w₃B xP))
      (.comp V.substTable (.pair (.pair (.comp .fst ctxP) (.comp .snd ctxP)) argP))
      (.const [false])
  have hS_np : InNPRel emptyOracle S := by
    obtain ⟨tS, htS⟩ := V_S.exists_poly_cost_pair2
    refine ⟨V_S, w₃B, tS, htS emptyOracle, fun u => ?_⟩
    dsimp only [S]; rw [decide_eq_true_iff]
    set ctx := fstWord u; set sW := fstWord ctx; set tbl := sndWord ctx
    set body := sndWord u; set x := fstWord body
    set y₁ := fstWord (sndWord body); set y₂ := sndWord (sndWord body)
    have hx_le : x.length ≤ u.length := le_trans (fstWord_length_le _) (sndWord_length_le _)
    have hVS_acc : ∀ y₃,
        V_S.accepts emptyOracle (pairWord u y₃) = true ↔
          y₃.length ≤ w₃B.eval x.length ∧
          V.accepts (evalCircuitTable sW.length tbl)
            (pairWord x (pairWord y₁ (pairWord y₂ y₃))) = true := by
      intro y₃
      dsimp only [V_S]
      simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, unary_length]
      change wordToBool (if decide (y₃.length ≤ w₃B.eval x.length) then
        V.substTable.eval emptyOracle (pairWord (pairWord sW tbl)
          (pairWord x (pairWord y₁ (pairWord y₂ y₃))))
        else [false]) = true ↔ _
      by_cases hlen : y₃.length ≤ w₃B.eval x.length
      · simp only [hlen, decide_true, ↓reduceIte, true_and]
        rw [V.substTable_eval sW tbl (pairWord x (pairWord y₁ (pairWord y₂ y₃)))]
      · simp [hlen]
    exact ⟨fun ⟨y₃, hy₃, hacc⟩ => ⟨y₃, le_trans hy₃ (w₃B.mono hx_le), (hVS_acc y₃).2 ⟨hy₃, hacc⟩⟩,
      fun ⟨y₃, _, hacc⟩ => ⟨y₃, (hVS_acc y₃).1 hacc⟩⟩
  let V_el3 : OracleProg :=
    let xP := OracleProg.fst
    let yP := OracleProg.comp .fst .snd
    let y₁P := OracleProg.comp .fst yP
    let tblP := OracleProg.comp .snd yP
    let zP := OracleProg.comp .snd .snd
    let uP := OracleProg.comp .fst zP
    let y₂P := OracleProg.comp .snd zP
    let qMaxP := OracleProg.polyU qMaxB xP
    let sP := OracleProg.polyU p qMaxP
    let chkTbl := OracleProg.ite (.lenLe uP qMaxP)
      (.eqW (.evalCircTable sP tblP uP) (.query (.app (.const [false]) uP))) (.const [true])
    let chkS := OracleProg.ite (.lenLe y₂P (.polyU w₂B xP))
      (.query (.app (.const [true]) (.pair (.pair sP tblP) (.pair xP (.pair y₁P y₂P)))))
      (.const [true])
    .ite (.lenLe y₁P (.polyU w₁B xP)) (.ite chkTbl chkS (.const [false])) (.const [false])
  obtain ⟨tE, htE⟩ := V_el3.exists_poly_cost_pair3
  let wY : PolyBound := ((w₁B.mul (PolyBound.const 2)).add (tblB.comp qMaxB)).add (PolyBound.const 1)
  let wZ : PolyBound := ((qMaxB.mul (PolyBound.const 2)).add w₂B).add (PolyBound.const 1)
  refine ⟨S, hS_np, V_el3, wY, wZ, tE, htE (joinOracle A S), fun x => ?_⟩
  rw [hLspec x]
  set m := qMaxB.eval x.length; set s := p.eval m
  have hV_acc : ∀ y z,
      V_el3.accepts (joinOracle A S) (pairWord x (pairWord y z)) = true ↔
        (fstWord y).length ≤ w₁B.eval x.length ∧
        ((fstWord z).length ≤ m → evalCircuitTable s (sndWord y) (fstWord z) = A (fstWord z)) ∧
        ((sndWord z).length ≤ w₂B.eval x.length →
          ∃ y₃ : Word, y₃.length ≤ w₃B.eval x.length ∧
            V.accepts (evalCircuitTable s (sndWord y))
              (pairWord x (pairWord (fstWord y) (pairWord (sndWord z) y₃))) = true) := by
    intro y z
    have hS_eval :
        S (pairWord (pairWord (unary s) (sndWord y))
            (pairWord x (pairWord (fstWord y) (sndWord z)))) =
          decide (∃ y₃ : Word, y₃.length ≤ w₃B.eval x.length ∧
            V.accepts (evalCircuitTable s (sndWord y))
              (pairWord x (pairWord (fstWord y) (pairWord (sndWord z) y₃))) = true) := by
      dsimp only [S]; simp [fstWord_pairWord, sndWord_pairWord, unary_length]
    have hL : V_el3.accepts (joinOracle A S) (pairWord x (pairWord y z)) =
        wordToBool (if decide ((fstWord y).length ≤ w₁B.eval x.length) then
          if wordToBool (if decide ((fstWord z).length ≤ m) then
              [decide ([evalCircuitTable s (sndWord y) (fstWord z)] = [A (fstWord z)])]
            else [true]) then
            if decide ((sndWord z).length ≤ w₂B.eval x.length) then
              [S (pairWord (pairWord (unary s) (sndWord y))
                (pairWord x (pairWord (fstWord y) (sndWord z))))]
            else [true]
          else [false]
        else [false]) := by
      dsimp only [V_el3]
      simp only [OracleProg.accepts, OracleProg.eval, PrimOp.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, unary_length, List.singleton_append,
        joinOracle_left, joinOracle_right]
      rfl
    rw [hL, hS_eval]
    by_cases h1 : (fstWord y).length ≤ w₁B.eval x.length
    · by_cases h2 : (fstWord z).length ≤ m
      · by_cases h3 : evalCircuitTable s (sndWord y) (fstWord z) = A (fstWord z)
        · by_cases h4 : (sndWord z).length ≤ w₂B.eval x.length <;> simp [h1, h2, h3, h4]
        · simp [h1, h2, h3]
      · by_cases h4 : (sndWord z).length ≤ w₂B.eval x.length <;> simp [h1, h2, h4]
    · simp [h1]
  constructor
  · rintro ⟨y₁, hy₁, hall⟩
    obtain ⟨tbl, htbl_len, htbl_eq⟩ := htblB m
    have hy_le : (pairWord y₁ tbl).length ≤ wY.eval x.length := by
      rw [pairWord_length]
      have h2w : 2 * w₁B.eval x.length ≤ (w₁B.mul (PolyBound.const 2)).eval x.length := by
        have hm := PolyBound.mul_le w₁B (PolyBound.const 2) x.length
        have hc2 := PolyBound.le_const 2 x.length
        have : w₁B.eval x.length * 2 ≤ w₁B.eval x.length * (PolyBound.const 2).eval x.length :=
          Nat.mul_le_mul_left _ hc2
        omega
      have htbl_comp := le_trans htbl_len (PolyBound.comp_le tblB qMaxB x.length)
      have ha1 := PolyBound.add_le (w₁B.mul (PolyBound.const 2)) (tblB.comp qMaxB) x.length
      have ha2 := PolyBound.add_le ((w₁B.mul (PolyBound.const 2)).add (tblB.comp qMaxB))
        (PolyBound.const 1) x.length
      have hc1 := PolyBound.le_const 1 x.length
      dsimp only [wY]; omega
    refine ⟨pairWord y₁ tbl, hy_le, fun z _ => (hV_acc (pairWord y₁ tbl) z).2 ?_⟩
    simp only [fstWord_pairWord, sndWord_pairWord]
    refine ⟨hy₁, fun hu => htbl_eq (fstWord z) hu, fun hy₂ => ?_⟩
    obtain ⟨y₃, hy₃, haccA⟩ := hall (sndWord z) hy₂
    have hcongr := V.congr_len A (evalCircuitTable s tbl)
      (pairWord x (pairWord y₁ (pairWord (sndWord z) y₃)))
      (fun q hq => (htbl_eq q (le_trans hq (hqMax x y₁ (sndWord z) y₃ hy₁ hy₂ hy₃))).symm)
    exact ⟨y₃, hy₃, by unfold OracleProg.accepts at haccA ⊢; rwa [← hcongr.1]⟩
  · rintro ⟨y, _, hall⟩
    set y₁ := fstWord y; set tbl := sndWord y
    have hpair_z : ∀ (u v : Word), u.length ≤ m → v.length ≤ w₂B.eval x.length →
        (pairWord u v).length ≤ wZ.eval x.length := by
      intro u v hu hv
      rw [pairWord_length]
      have h2q : 2 * m ≤ (qMaxB.mul (PolyBound.const 2)).eval x.length := by
        have hm := PolyBound.mul_le qMaxB (PolyBound.const 2) x.length
        have hc2 := PolyBound.le_const 2 x.length
        have hmul : qMaxB.eval x.length * 2 ≤ qMaxB.eval x.length * (PolyBound.const 2).eval x.length :=
          Nat.mul_le_mul_left _ hc2
        have hmeq : m = qMaxB.eval x.length := rfl
        omega
      have ha1 := PolyBound.add_le (qMaxB.mul (PolyBound.const 2)) w₂B x.length
      have ha2 := PolyBound.add_le ((qMaxB.mul (PolyBound.const 2)).add w₂B)
        (PolyBound.const 1) x.length
      have hc1 := PolyBound.le_const 1 x.length
      dsimp only [wZ]; omega
    have hy₁ : y₁.length ≤ w₁B.eval x.length :=
      ((hV_acc y (pairWord [] [])).1 (hall _ (hpair_z [] [] (Nat.zero_le _) (Nat.zero_le _)))).1
    have htbl_A : ∀ u : Word, u.length ≤ m → evalCircuitTable s tbl u = A u := fun u hu => by
      have h := ((hV_acc y (pairWord u [])).1 (hall _ (hpair_z u [] hu (Nat.zero_le _)))).2.1
      simp only [fstWord_pairWord] at h
      exact h hu
    refine ⟨y₁, hy₁, fun y₂ hy₂ => ?_⟩
    have hS_true := ((hV_acc y (pairWord [] y₂)).1 (hall _ (hpair_z [] y₂ (Nat.zero_le _) hy₂))).2.2
    simp only [sndWord_pairWord] at hS_true
    obtain ⟨y₃, hy₃, hacc_tbl⟩ := hS_true hy₂
    have hcongr := V.congr_len A (evalCircuitTable s tbl)
      (pairWord x (pairWord y₁ (pairWord y₂ y₃)))
      (fun q hq => (htbl_A q (le_trans hq (hqMax x y₁ y₂ y₃ hy₁ hy₂ hy₃))).symm)
    exact ⟨y₃, hy₃, by unfold OracleProg.accepts at hacc_tbl ⊢; rwa [hcongr.1]⟩

end PNP.GW93
