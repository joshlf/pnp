/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Perm.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Agrawal–Arvind (1996): Clocked Word Programs, `p`-Selective Sets, and the Linear-Order Pivot Cut Lemma

This module establishes the computational model and combinatorial foundation for Manindra Agrawal
and V. Arvind, *"Quasi-linear truth-table reductions to `p`-selective sets"*, *Theoretical
Computer Science* **158**(1–2):361–370 (1996), `doi:10.1016/0304-3975(95)00167-0`.

## Main Components

1. **Binary words, self-delimiting pairing, binary naturals, and word lists (Section 1).**
   Binary strings `Word := List Bool`, decision languages `Lang := Word → Bool`, self-delimiting
   pairing `pairWord`/`fstWord`/`sndWord`, LSB-first natural encodings `natOfBits`/`natToBits`,
   and self-delimiting list encodings `encodeWordList`/`decodeWordList` with linear size bounds.
2. **Polynomial bounds and clocked word-program algebra (Section 2).** Explicit polynomial
   upper bounds `PolyBound`, the recursive pivot-partition sort `pivotSort`, and a concrete
   Cobham-style syntactic word-and-list program algebra `WordProg` with step cost `WordProg.cost`
   and universal polynomial clock theorem `WordProg.exists_clock`.
3. **Boolean circuits, complexity classes, `p`-selective sets, and truth-table reductions
   (Section 3).** Concrete acyclic Boolean circuits `BoolCircuit`, syntactic complexity classes
   `InP`, `InNP`, `InPPoly`, polynomial-time many-one reductions `ReducesM`, `p`-selective sets
   `InPSelective`, and query-bounded nonadaptive truth-table reductions `ReducesTT`.
4. **The Linear-Order Pivot Cut Lemma (Section 4).** Proves `psel_pivot_sort_prefix_cut`:
   for any `p`-selective set `A` with selector `sel` and any finite query list `xs`,
   `pivotSort sel xs` partitions all members of `A` into a single contiguous prefix `[0 .. t - 1]`,
   so membership in `A` on `xs` matches membership in `(pivotSort sel xs).take t` even when `xs`
   contains duplicates (`psel_pivot_sort_take_iff`).
5. **Consequence 1 — Multi-instance linear cut enumeration (Section 5).** Constructs the explicit
   polynomial-time `WordProg` `cutEnumProg` and proves `tt_psel_consistent_vectors_le`: on any
   `r` instances `[x₁, …, xᵣ]` fed through a `q`-tt reduction to a `p`-selective set `A`,
   `cutEnumProg` enumerates at most `∑ q(|xᵢ|) + 1` candidate `r`-bit vectors guaranteed to
   include `(L x₁, …, L xᵣ)`.
6. **Consequence 2 — Tournament dominating chains and `P-sel ⊆ P/poly` (Section 6).** Uses a
   tournament halving lemma (`tournament_dominating_chain`) to build a length-`n` dominating list
   of at most `n + 1` strings in `A^{=n}`, proving `inPSelective_implies_inPPoly` with explicit
   quadratic advice.

## Scope Notes

- `WordProg` is a concrete syntactic polynomial-time word-and-list function algebra whose step
  cost charges explicit polynomial costs for every word, list, pivot-sort, and length-clamped
  iteration primitive. Equivalence with multitape Turing machines is not mechanized; complexity
  classes (`InP`, `InNP`, `InPPoly`, `InPSelective`, `ReducesTT`) are stated natively for this
  clocked system.
- `InNP` is defined via polynomial-time `WordProg`-generated Boolean circuits (uniform circuit
  satisfiability), which connects directly to `CNF-SAT` via the Tseitin transformation in
  `PNP.AA96BitIndexedORPruningCore`.
-/

set_option autoImplicit false

namespace PNP.AA96

/-! ## Section 1: Binary Words, Pairing, Binary Naturals, and Self-Delimiting Word Lists -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- Fixed-length binary vectors of length `n`. -/
abbrev BinVec (n : Nat) : Type := Fin n → Bool

/-- Reads the Boolean value of a word from its leading bit (`false` on the empty word). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- `wordToBool` recovers the Boolean value of a singleton word. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

/-- `wordToBool` returns `false` on the empty word. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- The unary word `1^n`. -/
def unary (n : Nat) : Word := List.replicate n true

/-- The unary word `1^n` has length `n`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n := by
  simp [unary]

/-- `unary (n + 1)` is `true` consed onto `unary n`. -/
theorem unary_succ (n : Nat) : unary (n + 1) = true :: unary n := by
  simp [unary, List.replicate_succ]

/-- The number of leading `true` bits of a word. -/
def leadOnes (z : Word) : Nat := (z.takeWhile (fun b => b)).length

/-- Self-delimiting pairing: `pairWord a b = 1^{|a|} 0 a b`. -/
def pairWord (a b : Word) : Word := unary a.length ++ false :: (a ++ b)

/-- First projection of `pairWord` (total on all words). -/
def fstWord (z : Word) : Word := (z.drop (leadOnes z + 1)).take (leadOnes z)

/-- Second projection of `pairWord` (total on all words). -/
def sndWord (z : Word) : Word := z.drop (2 * leadOnes z + 1)

/-- The length of `pairWord a b` is `2 * |a| + 1 + |b|`. -/
@[simp] theorem pairWord_length (a b : Word) :
    (pairWord a b).length = 2 * a.length + 1 + b.length := by
  simp only [pairWord, List.length_append, unary_length, List.length_cons]
  omega

/-- The empty word has zero leading `true` bits. -/
@[simp] theorem leadOnes_nil : leadOnes [] = 0 := rfl

/-- A leading `true` bit increments `leadOnes` by one. -/
@[simp] theorem leadOnes_cons_true (w : Word) : leadOnes (true :: w) = leadOnes w + 1 := by
  simp [leadOnes]

/-- A leading `false` bit resets `leadOnes` to zero. -/
@[simp] theorem leadOnes_cons_false (w : Word) : leadOnes (false :: w) = 0 := by
  simp [leadOnes]

/-- The unary header length of `unary n ++ false :: r` is recovered exactly by `leadOnes`. -/
theorem leadOnes_header (n : Nat) (r : Word) : leadOnes (unary n ++ false :: r) = n := by
  induction n with
  | zero => simp [unary]
  | succ n ih =>
    rw [unary_succ, List.cons_append, leadOnes_cons_true, ih]

/-- `fstWord` is a left inverse to `pairWord` in the first component. -/
@[simp] theorem fstWord_pairWord (a b : Word) : fstWord (pairWord a b) = a := by
  unfold fstWord pairWord
  rw [leadOnes_header]
  have hdrop : (unary a.length ++ false :: (a ++ b)).drop (a.length + 1) = a ++ b := by
    have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false]) ++ (a ++ b) := by
      simp [List.append_assoc]
    rw [h1, List.drop_left' (by simp)]
  rw [hdrop, List.take_left]

/-- `sndWord` is a left inverse to `pairWord` in the second component. -/
@[simp] theorem sndWord_pairWord (a b : Word) : sndWord (pairWord a b) = b := by
  unfold sndWord pairWord
  rw [leadOnes_header]
  have h1 :
      unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false] ++ a) ++ b := by
    simp [List.append_assoc]
  rw [h1, List.drop_left' (by simp; omega)]

/-- `fstWord z` never exceeds the length of `z`. -/
theorem fstWord_length_le (z : Word) : (fstWord z).length ≤ z.length := by
  unfold fstWord
  have h1 : ((z.drop (leadOnes z + 1)).take (leadOnes z)).length ≤
      (z.drop (leadOnes z + 1)).length := by
    simp [List.length_take]
  have h2 : (z.drop (leadOnes z + 1)).length ≤ z.length := by simp
  omega

/-- `sndWord z` never exceeds the length of `z`. -/
theorem sndWord_length_le (z : Word) : (sndWord z).length ≤ z.length := by
  simp [sndWord]

/-- LSB-first natural number decoding of a binary word. -/
def natOfBits : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * natOfBits bs

/-- Canonical LSB-first binary encoding of a natural number (`natToBits 0 = []`). -/
def natToBits : Nat → Word
  | 0 => []
  | n + 1 => (decide ((n + 1) % 2 = 1)) :: natToBits ((n + 1) / 2)

/-- `natOfBits` is a left inverse to `natToBits`. -/
@[simp] theorem natOfBits_natToBits (n : Nat) : natOfBits (natToBits n) = n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits, natOfBits]
    | succ m =>
      rw [natToBits, natOfBits]
      have hdiv : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih _ hdiv]
      have hmod := Nat.mod_two_eq_zero_or_one (m + 1)
      rcases hmod with h0 | h1
      · simp only [h0, show decide (0 = 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        omega
      · simp only [h1, decide_true, ↓reduceIte]
        omega

/-- `natToBits (2 * n)` prepends `false` when `n > 0`, and is `[]` when `n = 0`. -/
theorem natToBits_two_mul (n : Nat) :
    natToBits (2 * n) = if n = 0 then [] else false :: natToBits n := by
  cases n with
  | zero => simp [natToBits]
  | succ k =>
    have hpos : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hpos, natToBits]
    have hmod : ((2 * k + 1) + 1) % 2 = 0 := by omega
    have hdiv : ((2 * k + 1) + 1) / 2 = k + 1 := by omega
    simp [hmod, hdiv]

/-- `natToBits (2 * n + 1)` always equals `true :: natToBits n`. -/
theorem natToBits_two_mul_add_one (n : Nat) :
    natToBits (2 * n + 1) = true :: natToBits n := by
  rw [natToBits]
  have hmod : (2 * n + 1) % 2 = 1 := by omega
  have hdiv : (2 * n + 1) / 2 = n := by omega
  simp [hmod, hdiv]

/-- The binary encoding `natToBits n` has length at most `Nat.log 2 n + 1` (and `0` for `n = 0`). -/
theorem natToBits_length_le_log (n : Nat) :
    (natToBits n).length ≤ Nat.log 2 n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ m =>
      by_cases hm : m = 0
      · subst hm; simp [natToBits]
      · unfold natToBits
        simp only [List.length_cons]
        have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
        have hih := ih ((m + 1) / 2) hdiv_lt
        have hge2 : 2 ≤ m + 1 := by omega
        have hlog : Nat.log 2 (m + 1) = Nat.log 2 ((m + 1) / 2) + 1 := by
          rw [Nat.log_eq_iff (by omega)]
          have hdiv_pos : 1 ≤ (m + 1) / 2 := by omega
          have hlo : 2 ^ Nat.log 2 ((m + 1) / 2) ≤ (m + 1) / 2 :=
            Nat.pow_log_le_self 2 (by omega)
          have hhi : (m + 1) / 2 < 2 ^ (Nat.log 2 ((m + 1) / 2) + 1) :=
            Nat.lt_pow_succ_log_self (by decide) _
          constructor
          · rw [pow_succ]; omega
          · rw [pow_succ, pow_succ]; omega
        omega

/-- For every `n`, `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [natToBits]
    | succ m =>
      unfold natToBits
      simp only [List.length_cons]
      have hdiv_lt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      have hih := ih ((m + 1) / 2) hdiv_lt
      omega

/-- `natToBits (natOfBits w)` never exceeds the length of `w`. -/
theorem natToBits_natOfBits_length_le (w : Word) : (natToBits (natOfBits w)).length ≤ w.length := by
  induction w with
  | nil => simp [natOfBits, natToBits]
  | cons b bs ih =>
    simp only [natOfBits, List.length_cons]
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [natToBits_two_mul]
      split
      · simp
      · simp only [List.length_cons]; omega
    | true =>
      simp only [↓reduceIte]
      rw [Nat.add_comm, natToBits_two_mul_add_one]
      simp only [List.length_cons]
      omega

/-- Self-delimiting encoding of a list of binary words into a single binary word. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: pairWord w (encodeWordList ws)

/-- Total structural decoder inverting `encodeWordList` on all valid list encodings. -/
def decodeWordList : Word → List Word
  | true :: rest =>
    let head := fstWord rest
    let tail := sndWord rest
    head :: decodeWordList tail
  | _ => []
termination_by w => w.length
decreasing_by
  have h := sndWord_length_le rest
  simp only [List.length_cons]
  omega

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (xs : List Word) :
    decodeWordList (encodeWordList xs) = xs := by
  induction xs with
  | nil => simp [encodeWordList, decodeWordList]
  | cons w ws ih =>
    unfold encodeWordList
    rw [decodeWordList]
    simp [fstWord_pairWord, sndWord_pairWord, ih]

/-- `encodeWordList` is injective. -/
theorem encodeWordList_injective : Function.Injective encodeWordList := by
  intro xs ys h
  have := congrArg decodeWordList h
  simpa using this

/-- Exact length formula for `encodeWordList []`. -/
@[simp] theorem encodeWordList_nil_length : (encodeWordList []).length = 1 := rfl

/-- Exact length recurrence for `encodeWordList (w :: ws)`. -/
@[simp] theorem encodeWordList_cons_length (w : Word) (ws : List Word) :
    (encodeWordList (w :: ws)).length = 2 * w.length + 2 + (encodeWordList ws).length := by
  simp only [encodeWordList, List.length_cons, pairWord_length]
  omega

/-- Exact length formula for `encodeWordList xs` as `1 + ∑ (2 * |w| + 2)`. -/
theorem encodeWordList_length_sum (xs : List Word) :
    (encodeWordList xs).length = 1 + (xs.map (fun w => 2 * w.length + 2)).sum := by
  induction xs with
  | nil => rfl
  | cons w ws ih =>
    simp only [encodeWordList_cons_length, List.map_cons, List.sum_cons, ih]
    omega

/-- Length of `encodeWordList (xs ++ ys)` decomposes additively up to the single terminator bit. -/
theorem encodeWordList_append_length (xs ys : List Word) :
    (encodeWordList (xs ++ ys)).length + 1 =
      (encodeWordList xs).length + (encodeWordList ys).length := by
  induction xs with
  | nil => simp; omega
  | cons w ws ih =>
    simp only [List.cons_append, encodeWordList_cons_length]
    omega

/-- Permuting a word list preserves its `encodeWordList` length exactly. -/
theorem encodeWordList_perm_length {xs ys : List Word} (h : xs.Perm ys) :
    (encodeWordList xs).length = (encodeWordList ys).length := by
  rw [encodeWordList_length_sum, encodeWordList_length_sum]
  have hmap : (xs.map (fun w => 2 * w.length + 2)).Perm (ys.map (fun w => 2 * w.length + 2)) :=
    h.map _
  rw [hmap.sum_eq]

/-- Uniform upper bound on `encodeWordList xs` when every element has length at most `M`. -/
theorem encodeWordList_length_le_of_forall {xs : List Word} {M : Nat}
    (hM : ∀ w ∈ xs, w.length ≤ M) :
    (encodeWordList xs).length ≤ xs.length * (2 * M + 2) + 1 := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    have hw : w.length ≤ M := hM w (List.mem_cons_self ..)
    have hws := ih (fun u hu => hM u (List.mem_cons_of_mem w hu))
    simp only [encodeWordList_cons_length, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

/-- Re-encoding `decodeWordList w` has length at most `2 * w.length + 1`. -/
theorem encodeWordList_decodeWordList_length_le (w : Word) :
    (encodeWordList (decodeWordList w)).length ≤ 2 * w.length + 1 := by
  induction hlen : w.length using Nat.strong_induction_on generalizing w with
  | h n ih =>
    cases w with
    | nil => simp [decodeWordList]
    | cons b rest =>
      cases b with
      | false => simp [decodeWordList]
      | true =>
        rw [decodeWordList]
        simp only [encodeWordList_cons_length]
        have hlen_cons : rest.length + 1 = n := by simpa using hlen
        set k := leadOnes rest
        have htail_lt : (sndWord rest).length < n := by
          have hs := sndWord_length_le rest
          omega
        have hih := ih (sndWord rest).length htail_lt (sndWord rest) rfl
        have hhead_le_k : (fstWord rest).length ≤ k := by
          unfold fstWord
          exact List.length_take_le _ _
        have hhead_le_rest : (fstWord rest).length ≤ rest.length := fstWord_length_le rest
        have htail_eq : (sndWord rest).length = rest.length - (2 * k + 1) := by
          simp [sndWord, k]
        by_cases hcase : 2 * k + 1 ≤ rest.length
        · omega
        · have htail_nil : sndWord rest = [] := by
            apply List.eq_nil_of_length_eq_zero
            omega
          rw [htail_nil]
          simp only [decodeWordList, encodeWordList_nil_length]
          omega

/-- The number of elements decoded from `w` is at most `w.length`. -/
theorem decodeWordList_length_le (w : Word) : (decodeWordList w).length ≤ w.length := by
  have h1 : 2 * (decodeWordList w).length + 1 ≤ (encodeWordList (decodeWordList w)).length := by
    suffices ∀ xs : List Word, 2 * xs.length + 1 ≤ (encodeWordList xs).length from this _
    intro xs
    induction xs with
    | nil => simp
    | cons u us ih =>
      simp only [encodeWordList_cons_length, List.length_cons]
      omega
  have h2 := encodeWordList_decodeWordList_length_le w
  omega

/-- Every word decoded from `w` has length at most `w.length`. -/
theorem mem_decodeWordList_length_le {w x : Word} (hx : x ∈ decodeWordList w) :
    x.length ≤ w.length := by
  have h1 : ∀ (xs : List Word), x ∈ xs → 2 * x.length + 2 ≤ (encodeWordList xs).length := by
    intro xs
    induction xs with
    | nil => intro h; cases h
    | cons u us ih =>
      intro h
      simp only [encodeWordList_cons_length]
      rcases List.mem_cons.mp h with rfl | hmem
      · omega
      · have := ih hmem; omega
  have h2 := h1 (decodeWordList w) hx
  have h3 := encodeWordList_decodeWordList_length_le w
  omega

/-- Taking a prefix of a word list never increases `encodeWordList` length. -/
theorem encodeWordList_take_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.take k)).length ≤ (encodeWordList xs).length := by
  induction xs generalizing k with
  | nil => simp
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.take_zero, encodeWordList_nil_length, encodeWordList_cons_length]
      have hpos : 1 ≤ (encodeWordList ws).length := by
        rw [encodeWordList_length_sum]; omega
      omega
    | succ k' =>
      simp only [List.take_succ_cons, encodeWordList_cons_length]
      have := ih k'
      omega

/-- Dropping a prefix of a word list never increases `encodeWordList` length. -/
theorem encodeWordList_drop_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.drop k)).length ≤ (encodeWordList xs).length := by
  induction xs generalizing k with
  | nil => simp
  | cons w ws ih =>
    cases k with
    | zero => simp
    | succ k' =>
      simp only [List.drop_succ_cons, encodeWordList_cons_length]
      have := ih k'
      omega

/-- Erasing an index from a word list never increases `encodeWordList` length. -/
theorem encodeWordList_eraseIdx_length_le (xs : List Word) (k : Nat) :
    (encodeWordList (xs.eraseIdx k)).length ≤ (encodeWordList xs).length := by
  induction xs generalizing k with
  | nil => simp
  | cons w ws ih =>
    cases k with
    | zero =>
      simp only [List.eraseIdx_zero, List.tail_cons, encodeWordList_cons_length]
      omega
    | succ k' =>
      simp only [List.eraseIdx_cons_succ, encodeWordList_cons_length]
      have := ih k'
      omega

/-- Filtering a word list never increases `encodeWordList` length. -/
theorem encodeWordList_filter_length_le (p : Word → Bool) (xs : List Word) :
    (encodeWordList (xs.filter p)).length ≤ (encodeWordList xs).length := by
  induction xs with
  | nil => simp
  | cons w ws ih =>
    simp only [List.filter_cons, encodeWordList_cons_length]
    split
    · simp only [encodeWordList_cons_length]; omega
    · omega

/-! ## Section 2: Polynomial Bounds, `pivotSort`, and Concrete Clocked `WordProg` -/

/-- Explicit polynomial upper bound `n ↦ coeff * (n + 1) ^ deg`. -/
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

/-- Concrete pivot-partition sort driven by a binary selector `sel : Word → Word → Word`.
On `p :: rest`, elements `y ∈ rest` with `sel y p = y` are placed to the left of `p` and
the remaining elements to the right, recursing on both halves. -/
def pivotSort (sel : Word → Word → Word) : List Word → List Word
  | [] => []
  | p :: rest =>
    let left := rest.filter (fun y => decide (sel y p = y))
    let right := rest.filter (fun y => decide (sel y p ≠ y))
    pivotSort sel left ++ [p] ++ pivotSort sel right
termination_by xs => xs.length
decreasing_by
  · simp only [List.length_cons, List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))
  · simp only [List.length_cons, List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))

/-- Step-cost counter for `pivotSort` charging `selCost (pairWord y p) + 1` per comparison. -/
def pivotSortCost (sel : Word → Word → Word) (selCost : Word → Nat) : List Word → Nat
  | [] => 1
  | p :: rest =>
    let left := rest.filter (fun y => decide (sel y p = y))
    let right := rest.filter (fun y => decide (sel y p ≠ y))
    let partCost := (rest.map (fun y => selCost (pairWord y p) + 1)).sum
    partCost + 1 + pivotSortCost sel selCost left + pivotSortCost sel selCost right
termination_by xs => xs.length
decreasing_by
  · simp only [List.length_cons, List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))
  · simp only [List.length_cons, List.length_unattach]
    exact Nat.lt_succ_of_le (le_trans (List.length_filter_le _ _) (by simp))

/-- Partitioning a list by a Boolean predicate and its negation yields a permutation of the list. -/
theorem filter_partition_perm {α : Type} (P : α → Bool) (xs : List α) :
    (xs.filter P ++ xs.filter (fun x => !P x)).Perm xs := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.filter_cons]
    cases h : P a with
    | true =>
      simp only [Bool.not_true]
      exact ih.cons a
    | false =>
      simp only [Bool.not_false]
      exact (List.perm_middle.trans (ih.cons a))

/-- `pivotSort sel xs` is always a permutation of `xs`. -/
theorem pivotSort_perm (sel : Word → Word → Word) (xs : List Word) :
    (pivotSort sel xs).Perm xs := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil => simp [pivotSort]
    | cons p rest =>
      rw [pivotSort]
      set left := rest.filter (fun y => decide (sel y p = y))
      set right := rest.filter (fun y => decide (sel y p ≠ y))
      have hlen_c : rest.length + 1 = n := by simpa using hlen
      have hL_lt : left.length < n := by
        have h := List.length_filter_le (fun y => decide (sel y p = y)) rest
        exact Nat.lt_of_le_of_lt h (by omega)
      have hR_lt : right.length < n := by
        have h := List.length_filter_le (fun y => decide (sel y p ≠ y)) rest
        exact Nat.lt_of_le_of_lt h (by omega)
      have hL := ih left.length hL_lt left rfl
      have hR := ih right.length hR_lt right rfl
      have hpart : (left ++ right).Perm rest := by
        have hp := filter_partition_perm (fun y => decide (sel y p = y)) rest
        have hright_eq : right = rest.filter (fun y => !decide (sel y p = y)) := by
          apply List.filter_congr
          intro y _
          by_cases h : sel y p = y <;> simp [h]
        rw [hright_eq]
        exact hp
      have h1 : (pivotSort sel left ++ [p] ++ pivotSort sel right).Perm (left ++ [p] ++ right) :=
        ((hL.append_right [p]).append hR)
      have h2 : (left ++ [p] ++ right).Perm (p :: (left ++ right)) := by
        rw [List.append_assoc]
        exact List.perm_middle
      exact h1.trans (h2.trans (hpart.cons p))

/-- `pivotSort sel xs` preserves the length of `xs`. -/
@[simp] theorem pivotSort_length (sel : Word → Word → Word) (xs : List Word) :
    (pivotSort sel xs).length = xs.length :=
  (pivotSort_perm sel xs).length_eq

/-- Membership in `pivotSort sel xs` coincides with membership in `xs`. -/
@[simp] theorem mem_pivotSort (sel : Word → Word → Word) (xs : List Word) (y : Word) :
    y ∈ pivotSort sel xs ↔ y ∈ xs :=
  (pivotSort_perm sel xs).mem_iff

/-- Quadratic upper bound on `pivotSortCost` when every element has bounded length and `selCost`
is uniformly bounded by `B` on pairs of elements from `xs`. -/
theorem pivotSortCost_le (sel : Word → Word → Word) (selCost : Word → Nat) (B : Nat) :
    ∀ (xs : List Word),
      (∀ x ∈ xs, ∀ y ∈ xs, selCost (pairWord x y) ≤ B) →
      pivotSortCost sel selCost xs ≤ (xs.length + 1) * (xs.length + 1) * (B + 1) := by
  intro xs
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    intro hB
    cases xs with
    | nil =>
      have h0 : 0 = n := by simpa using hlen
      subst h0
      rw [pivotSortCost]
      omega
    | cons p rest =>
      rw [pivotSortCost]
      set left := rest.filter (fun y => decide (sel y p = y))
      set right := rest.filter (fun y => decide (sel y p ≠ y))
      have hlen_c : rest.length + 1 = n := by simpa using hlen
      have hpart_len : left.length + right.length = rest.length := by
        have hp := filter_partition_perm (fun y => decide (sel y p = y)) rest
        have hright_eq : right = rest.filter (fun y => !decide (sel y p = y)) := by
          apply List.filter_congr
          intro y _
          by_cases h : sel y p = y <;> simp [h]
        rw [← List.length_append, hright_eq]
        exact hp.length_eq
      have hL_lt : left.length < n := by omega
      have hR_lt : right.length < n := by omega
      have hL_sub : ∀ x ∈ left, x ∈ p :: rest := fun x hx =>
        List.mem_cons_of_mem p (List.mem_of_mem_filter hx)
      have hR_sub : ∀ x ∈ right, x ∈ p :: rest := fun x hx =>
        List.mem_cons_of_mem p (List.mem_of_mem_filter hx)
      have hL_cost := ih left.length hL_lt left rfl (fun x hx y hy => hB x (hL_sub x hx) y (hL_sub y hy))
      have hR_cost := ih right.length hR_lt right rfl (fun x hx y hy => hB x (hR_sub x hx) y (hR_sub y hy))
      have hpart_sum : (rest.map (fun y => selCost (pairWord y p) + 1)).sum ≤ rest.length * (B + 1) := by
        have haux : ∀ (l : List Word), (∀ y ∈ l, selCost (pairWord y p) ≤ B) →
            (l.map (fun y => selCost (pairWord y p) + 1)).sum ≤ l.length * (B + 1) := by
          intro l
          induction l with
          | nil => intro _; simp
          | cons a as ihl =>
            intro ha
            simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
            have h1 := ha a (List.mem_cons_self ..)
            have h2 := ihl (fun y hy => ha y (List.mem_cons_of_mem a hy))
            omega
        exact haux rest (fun y hy => hB y (List.mem_cons_of_mem p hy) p (List.mem_cons_self ..))
      have hquad :
          (left.length + 1) * (left.length + 1) + (right.length + 1) * (right.length + 1) +
            rest.length + 1 ≤ (n + 1) * (n + 1) := by
        nlinarith
      nlinarith

/-- Concrete Cobham-style syntactic polynomial-time word-and-list program algebra. -/
inductive WordProg : Type where
  -- Identity word map `w ↦ w`.
  | id : WordProg
  -- Constant word map `_ ↦ c`.
  | const : Word → WordProg
  -- Sequential composition `w ↦ p (q w)`.
  | comp : WordProg → WordProg → WordProg
  -- Self-delimiting pairing `w ↦ pairWord (p w) (q w)`.
  | pair : WordProg → WordProg → WordProg
  -- First projection `w ↦ fstWord w`.
  | fst : WordProg
  -- Second projection `w ↦ sndWord w`.
  | snd : WordProg
  -- Conditional branch on `wordToBool (c w)`.
  | ite : WordProg → WordProg → WordProg → WordProg
  -- Word concatenation `w ↦ p w ++ q w`.
  | app : WordProg → WordProg → WordProg
  -- Word equality test `w ↦ [decide (p w = q w)]`.
  | eqW : WordProg → WordProg → WordProg
  -- Strict length comparison `w ↦ [decide ((p w).length < (q w).length)]`.
  | lenLt : WordProg → WordProg → WordProg
  -- Unary length `w ↦ unary (p w).length`.
  | unaryLen : WordProg → WordProg
  -- Unary product length `w ↦ unary ((p w).length * (q w).length)`.
  | mulLen : WordProg → WordProg → WordProg
  -- Unary logarithmic length `w ↦ unary (Nat.log 2 (p w).length + 1)`.
  | log2Len : WordProg → WordProg
  -- Polynomial-size power of two `w ↦ unary (2 ^ (d * (Nat.log 2 (p w).length + 1) + c0))`.
  | pow2Log : Nat → Nat → WordProg → WordProg
  -- Bit test on unary lengths `w ↦ [Nat.testBit (p w).length (q w).length]`.
  | testBitU : WordProg → WordProg → WordProg
  -- Converts a unary length into canonical LSB-first binary `w ↦ natToBits (p w).length`.
  | natToBitsU : WordProg → WordProg
  -- Canonicalizes an LSB-first binary word `w ↦ natToBits (natOfBits (p w))`.
  | canonBin : WordProg → WordProg
  -- Conses a word onto an encoded word list.
  | consList : WordProg → WordProg → WordProg
  -- Appends two encoded word lists.
  | appendList : WordProg → WordProg → WordProg
  -- Unary length of an encoded word list.
  | lenList : WordProg → WordProg
  -- Takes the first `|p w|` elements of an encoded word list `q w`.
  | takeList : WordProg → WordProg → WordProg
  -- Drops the first `|p w|` elements of an encoded word list `q w`.
  | dropList : WordProg → WordProg → WordProg
  -- Erases the element at index `|p w|` from an encoded word list `q w`.
  | eraseIdxList : WordProg → WordProg → WordProg
  -- Head of an encoded word list (default `[]`).
  | headList : WordProg → WordProg
  -- Element at index `|p w|` of an encoded word list `q w` (default `[]`).
  | nthList : WordProg → WordProg → WordProg
  -- Encoded unary range `[unary 0, ..., unary (|p w| - 1)]`.
  | rangeList : WordProg → WordProg
  -- Pairs each element of an encoded word list with its unary index `pairWord (unary i) x`.
  | enumList : WordProg → WordProg
  -- Context-passing map over `pairWord ctx listW`: maps `x ↦ body (pairWord ctx x)`.
  | mapList : WordProg → WordProg
  -- Context-passing filter over `pairWord ctx listW` by `wordToBool (pred (pairWord ctx x))`.
  | filterList : WordProg → WordProg
  -- Context-passing flatMap over `pairWord ctx listW`.
  | flatMapList : WordProg → WordProg
  -- Context-passing existential check over `pairWord ctx listW`.
  | anyList : WordProg → WordProg
  -- Context-passing bit map over `pairWord ctx listW` producing a `Word` directly.
  | mapBits : WordProg → WordProg
  -- Runs `pivotSort` using selector program `sel` on an encoded word list.
  | pivotSortBy : WordProg → WordProg
  -- Length-clamped bounded iteration `iter bound clamp init step`.
  | iter : WordProg → WordProg → WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Executes `k` length-clamped iterations of `stepFn` with read-only context `orig`. -/
def iterEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, acc => acc.take clampLen
  | k + 1, acc =>
    let next := (stepFn (pairWord orig (pairWord (unary k) acc))).take clampLen
    iterEval stepFn orig clampLen k next

/-- The output length of `iterEval` is always bounded by `clampLen`. -/
theorem iterEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (acc : Word), (iterEval stepFn orig clampLen k acc).length ≤ clampLen
  | 0, acc => by simp [iterEval]
  | k + 1, acc => iterEval_length_le stepFn orig clampLen k _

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
  | .eqW p q, w => [decide (p.eval w = q.eval w)]
  | .lenLt p q, w => [decide ((p.eval w).length < (q.eval w).length)]
  | .unaryLen p, w => unary (p.eval w).length
  | .mulLen p q, w => unary ((p.eval w).length * (q.eval w).length)
  | .log2Len p, w => unary (Nat.log 2 (p.eval w).length + 1)
  | .pow2Log d c0 p, w => unary (2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0))
  | .testBitU p q, w => [Nat.testBit (p.eval w).length (q.eval w).length]
  | .natToBitsU p, w => natToBits (p.eval w).length
  | .canonBin p, w => natToBits (natOfBits (p.eval w))
  | .consList p q, w => encodeWordList (p.eval w :: decodeWordList (q.eval w))
  | .appendList p q, w => encodeWordList (decodeWordList (p.eval w) ++ decodeWordList (q.eval w))
  | .lenList p, w => unary (decodeWordList (p.eval w)).length
  | .takeList p q, w => encodeWordList ((decodeWordList (q.eval w)).take (p.eval w).length)
  | .dropList p q, w => encodeWordList ((decodeWordList (q.eval w)).drop (p.eval w).length)
  | .eraseIdxList p q, w => encodeWordList ((decodeWordList (q.eval w)).eraseIdx (p.eval w).length)
  | .headList p, w => (decodeWordList (p.eval w)).headD []
  | .nthList p q, w => (decodeWordList (q.eval w)).getD (p.eval w).length []
  | .rangeList p, w => encodeWordList ((List.range (p.eval w).length).map unary)
  | .enumList p, w =>
      encodeWordList ((decodeWordList (p.eval w)).zipIdx.map fun x => pairWord (unary x.2) x.1)
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.map fun x => body.eval (pairWord ctx x))
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.filter fun x => wordToBool (pred.eval (pairWord ctx x)))
  | .flatMapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.flatMap fun x => decodeWordList (body.eval (pairWord ctx x)))
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      [xs.any fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .mapBits pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      xs.map fun x => wordToBool (pred.eval (pairWord ctx x))
  | .pivotSortBy sel, w =>
      encodeWordList (pivotSort (fun a b => sel.eval (pairWord a b)) (decodeWordList w))
  | .iter b c i s, w =>
      iterEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)

/-- Boolean acceptance semantics of a `WordProg`. -/
def WordProg.accepts (p : WordProg) (w : Word) : Bool :=
  wordToBool (p.eval w)

/-- Step-cost loop accumulator for `WordProg.iter`. -/
def iterStepCost (sEval : Word → Word) (sCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, acc => acc.length + 1
  | k + 1, acc =>
    let inp := pairWord orig (pairWord (unary k) acc)
    let next := (sEval inp).take clampLen
    sCost inp + clampLen + 1 + iterStepCost sEval sCost orig clampLen k next

/-- Explicit polynomial step-cost semantics of `WordProg`. -/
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
  | .eqW p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .lenLt p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .unaryLen p, w => p.cost w + (p.eval w).length + 1
  | .mulLen p q, w => p.cost w + q.cost w + (p.eval w).length * (q.eval w).length + 1
  | .log2Len p, w => p.cost w + (p.eval w).length + 2
  | .pow2Log d c0 p, w => p.cost w + 2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0) + 1
  | .testBitU p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .natToBitsU p, w => p.cost w + (p.eval w).length + 1
  | .canonBin p, w => p.cost w + (p.eval w).length + 1
  | .consList p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + 2 * (q.eval w).length + 4
  | .appendList p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + 2 * (q.eval w).length + 4
  | .lenList p, w => p.cost w + (p.eval w).length + 1
  | .takeList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .dropList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .eraseIdxList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .headList p, w => p.cost w + (p.eval w).length + 1
  | .nthList p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .rangeList p, w => p.cost w + ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) + 2
  | .enumList p, w => p.cost w + ((p.eval w).length + 1) * (6 * (p.eval w).length + 4) + 2
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2).sum
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => pred.cost (pairWord ctx x) + 2 * x.length + 2).sum
  | .flatMapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 +
        (xs.map fun x => body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2).sum
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .mapBits pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 2 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .pivotSortBy sel, w =>
      w.length + 2 +
        pivotSortCost (fun a b => sel.eval (pairWord a b)) sel.cost (decodeWordList w)
  | .iter b c i s, w =>
      b.cost w + c.cost w + i.cost w +
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) + 1

/-- Boolean negation combinator on `WordProg`. -/
def WordProg.notB (p : WordProg) : WordProg :=
  WordProg.ite p (.const [false]) (.const [true])

/-- Boolean conjunction combinator on `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg :=
  WordProg.ite p q (.const [false])

/-- Boolean disjunction combinator on `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg :=
  WordProg.ite p (.const [true]) q

/-- `notB` negates `accepts`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    p.notB.accepts w = !p.accepts w := by
  simp only [WordProg.notB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- `andB` computes the conjunction of `accepts`. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  simp only [WordProg.andB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> simp

/-- `orB` computes the disjunction of `accepts`. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  simp only [WordProg.orB, WordProg.accepts, WordProg.eval]
  cases wordToBool (p.eval w) <;> simp

/-- Explicit polynomial-time `WordProg` recognizer for membership in a finite list of words. -/
def listMemberProg : List Word → WordProg
  | [] => .const [false]
  | w :: ws => (WordProg.eqW .id (.const w)).orB (listMemberProg ws)

/-- `listMemberProg words` accepts `input` iff `input ∈ words`. -/
theorem accepts_listMemberProg :
    ∀ (words : List Word) (input : Word),
      (listMemberProg words).accepts input = decide (input ∈ words)
  | [], input => by simp [listMemberProg, WordProg.accepts, WordProg.eval]
  | w :: ws, input => by
    have ih := accepts_listMemberProg ws input
    simp only [listMemberProg, WordProg.accepts_orB, ih, List.mem_cons]
    have heq : (WordProg.eqW .id (.const w)).accepts input = decide (input = w) := by
      simp [WordProg.accepts, WordProg.eval]
      rfl
    rw [heq]
    by_cases h1 : input = w <;> by_cases h2 : input ∈ ws <;> simp [h1, h2]

/-- Helper bound: `2 ^ (d * (Nat.log 2 m + 1) + c0) ≤ 2 ^ (d + c0) * (m + 1) ^ d`. -/
theorem pow2_log_poly_le (d c0 m : Nat) :
    2 ^ (d * (Nat.log 2 m + 1) + c0) ≤ 2 ^ (d + c0) * (m + 1) ^ d := by
  have h1 : 2 ^ (Nat.log 2 m + 1) ≤ 2 * (m + 1) := by
    cases m with
    | zero => simp
    | succ k =>
      have hlog : 2 ^ Nat.log 2 (k + 1) ≤ k + 1 := Nat.pow_log_le_self 2 (by omega)
      rw [pow_succ]
      omega
  calc
    2 ^ (d * (Nat.log 2 m + 1) + c0)
        = (2 ^ (Nat.log 2 m + 1)) ^ d * 2 ^ c0 := by rw [pow_add, mul_comm d, pow_mul]
    _ ≤ (2 * (m + 1)) ^ d * 2 ^ c0 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h1 d)
    _ = 2 ^ (d + c0) * (m + 1) ^ d := by rw [mul_pow, pow_add]; ring

/-- Helper bound for summing a uniformly bounded function over a list. -/
private theorem list_sum_map_le {α : Type} (f : α → Nat) (xs : List α) (B : Nat)
    (hB : ∀ x ∈ xs, f x ≤ B) :
    (xs.map f).sum ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

/-- Helper bound: encoding length of `xs.flatMap g` when each `encodeWordList (g x)` is bounded. -/
private theorem encodeWordList_flatMap_length_le {α : Type} (g : α → List Word) (xs : List α)
    (B : Nat) (hB : ∀ x ∈ xs, (encodeWordList (g x)).length ≤ B) :
    (encodeWordList (xs.flatMap g)).length ≤ xs.length * B + 1 := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    simp only [List.flatMap_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have happ := encodeWordList_append_length (g a) (as.flatMap g)
    have h1 := hB a (List.mem_cons_self ..)
    have h2 := ih (fun x hx => hB x (List.mem_cons_of_mem a hx))
    omega

/-- Helper bound for `iterStepCost` when `sCost` is uniformly bounded by `B` on clamped inputs. -/
private theorem iterStepCost_le (sEval : Word → Word) (sCost : Word → Nat)
    (orig : Word) (clampLen : Nat) (B : Nat) :
    ∀ (k : Nat) (acc : Word),
      acc.length ≤ clampLen →
      (∀ (j : Nat) (a : Word), j < k → a.length ≤ clampLen →
        sCost (pairWord orig (pairWord (unary j) a)) ≤ B) →
      iterStepCost sEval sCost orig clampLen k acc ≤ k * (B + clampLen + 1) + clampLen + 1
  | 0, acc, hacc, _ => by
    simp only [iterStepCost, Nat.zero_mul, Nat.zero_add]
    omega
  | k + 1, acc, hacc, hB => by
    simp only [iterStepCost]
    have hcur := hB k acc (Nat.lt_succ_self k) hacc
    have hnext_len : ((sEval (pairWord orig (pairWord (unary k) acc))).take clampLen).length ≤
        clampLen := List.length_take_le _ _
    have hih := iterStepCost_le sEval sCost orig clampLen B k _ hnext_len
      (fun j a hj ha => hB j a (Nat.lt_succ_of_lt hj) ha)
    have hmul : (k + 1) * (B + clampLen + 1) = k * (B + clampLen + 1) + (B + clampLen + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

/-- Helper: every `getD` element of a word list obeys a uniform length bound. -/
private theorem list_getD_length_le (xs : List Word) (i M : Nat)
    (hM : ∀ x ∈ xs, x.length ≤ M) : (xs.getD i []).length ≤ M := by
  induction xs generalizing i with
  | nil => simp
  | cons a as ih =>
    cases i with
    | zero => simpa using hM a (List.mem_cons_self ..)
    | succ j => exact ih j (fun x hx => hM x (List.mem_cons_of_mem a hx))

/-- Helper: every entry `(a, idx)` of `xs.zipIdx k` satisfies `a ∈ xs` and `idx < k + xs.length`. -/
private theorem mem_zipIdx_bounds {α : Type} :
    ∀ (xs : List α) (k : Nat) {a : α} {idx : Nat},
      (a, idx) ∈ xs.zipIdx k → a ∈ xs ∧ idx < k + xs.length
  | [], _, _, _, h => by simp at h
  | x :: xs, k, a, idx, h => by
    simp only [List.zipIdx_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | hmem
    · exact ⟨List.mem_cons_self .., by simp⟩
    · obtain ⟨ha, hi⟩ := mem_zipIdx_bounds xs (k + 1) hmem
      exact ⟨List.mem_cons_of_mem x ha, by simp; omega⟩

/-- Every `WordProg` admits a `PolyBound` simultaneously bounding its step cost and output length
on all input words. -/
theorem WordProg.exists_clock (p : WordProg) :
    ∃ T : PolyBound, ∀ w : Word, p.cost w ≤ T.eval w.length ∧ (p.eval w).length ≤ T.eval w.length := by
  induction p with
  | id =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    simp [WordProg.cost, WordProg.eval]
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp [WordProg.cost, WordProg.eval]
  | comp p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨(Tq.add (Tp.comp Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have h1 := hTq w
    have h2 := hTp (q.eval w)
    have h3 : Tp.eval (q.eval w).length ≤ (Tp.comp Tq).eval w.length :=
      le_trans (Tp.mono h1.2) (Tp.eval_comp_le Tq w.length)
    have hadd1 := Tq.eval_add_le (Tp.comp Tq) w.length
    have hadd2 := (Tq.add (Tp.comp Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at hadd2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | pair p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hsum := Tp.eval_add_le Tq w.length
    have hmul := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have hadd := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at hmul hadd
    simp only [WordProg.cost, WordProg.eval, pairWord_length]
    omega
  | fst =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := fstWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.eval_lin]
    omega
  | snd =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    have h := sndWord_length_le w
    simp only [WordProg.cost, WordProg.eval, PolyBound.eval_lin]
    omega
  | ite c t e ihc iht ihe =>
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Tt, hTt⟩ := iht
    obtain ⟨Te, hTe⟩ := ihe
    refine ⟨((Tc.add Tt).add Te).add (PolyBound.const 1), fun w => ?_⟩
    have hc := hTc w
    have ht := hTt w
    have he := hTe w
    have h1 := Tc.eval_add_le Tt w.length
    have h2 := (Tc.add Tt).eval_add_le Te w.length
    have h3 := ((Tc.add Tt).add Te).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h3
    simp only [WordProg.cost, WordProg.eval]
    split <;> omega
  | app p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_append]
    omega
  | eqW p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | lenLt p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | unaryLen p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | mulLen p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((Tp.add Tq).add (Tp.mul Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (Tp.add Tq).eval_add_le (Tp.mul Tq) w.length
    have h3 := ((Tp.add Tq).add (Tp.mul Tq)).eval_add_le (PolyBound.const 1) w.length
    have hmul := Tp.eval_mul Tq w.length
    have hprod : (p.eval w).length * (q.eval w).length ≤ Tp.eval w.length * Tq.eval w.length :=
      Nat.mul_le_mul hp.2 hq.2
    simp only [PolyBound.eval_const] at h3
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | log2Len p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hlog : Nat.log 2 (p.eval w).length ≤ (p.eval w).length := Nat.log_le_self 2 _
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | pow2Log d c0 p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let Ppow : PolyBound := ⟨2 ^ (d + c0), d⟩
    refine ⟨(Tp.add (Ppow.comp Tp)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hpow1 : 2 ^ (d * (Nat.log 2 (p.eval w).length + 1) + c0) ≤
        Ppow.eval (p.eval w).length := by
      simpa [Ppow, PolyBound.eval] using pow2_log_poly_le d c0 (p.eval w).length
    have hpow2 : Ppow.eval (p.eval w).length ≤ (Ppow.comp Tp).eval w.length :=
      le_trans (Ppow.mono hp.2) (Ppow.eval_comp_le Tp w.length)
    have h1 := Tp.eval_add_le (Ppow.comp Tp) w.length
    have h2 := (Tp.add (Ppow.comp Tp)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | testBitU p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    omega
  | natToBitsU p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hlen := natToBits_length_le (p.eval w).length
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | canonBin p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hlen := natToBits_natOfBits_length_le (p.eval w)
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | consList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 6), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 6) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval, encodeWordList_cons_length]
    omega
  | appendList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 6), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdp := encodeWordList_decodeWordList_length_le (p.eval w)
    have hdq := encodeWordList_decodeWordList_length_le (q.eval w)
    have happ := encodeWordList_append_length (decodeWordList (p.eval w)) (decodeWordList (q.eval w))
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 6) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | lenList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hdec := decodeWordList_length_le (p.eval w)
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval, unary_length]
    omega
  | takeList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have htake := encodeWordList_take_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | dropList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hdrop := encodeWordList_drop_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | eraseIdxList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 4).mul (Tp.add Tq)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have her := encodeWordList_eraseIdx_length_le (decodeWordList (q.eval w)) (p.eval w).length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 4).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 4).mul (Tp.add Tq)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | headList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    refine ⟨((PolyBound.const 2).mul Tp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hlen : ((decodeWordList (p.eval w)).headD []).length ≤ (p.eval w).length := by
      cases h : decodeWordList (p.eval w) with
      | nil => simp
      | cons a as =>
        simp only [List.headD_cons]
        exact mem_decodeWordList_length_le (by rw [h]; exact List.mem_cons_self ..)
    have h1 := (PolyBound.const 2).eval_mul Tp w.length
    have h2 := ((PolyBound.const 2).mul Tp).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h1 h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | nthList p q ihp ihq =>
    obtain ⟨Tp, hTp⟩ := ihp
    obtain ⟨Tq, hTq⟩ := ihq
    refine ⟨((PolyBound.const 2).mul (Tp.add Tq)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hTp w
    have hq := hTq w
    have hlen : ((decodeWordList (q.eval w)).getD (p.eval w).length []).length ≤ (q.eval w).length :=
      list_getD_length_le _ _ _ (fun _ hx => mem_decodeWordList_length_le hx)
    have h1 := Tp.eval_add_le Tq w.length
    have h2 := (PolyBound.const 2).eval_mul (Tp.add Tq) w.length
    have h3 := ((PolyBound.const 2).mul (Tp.add Tq)).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h2 h3
    simp only [WordProg.cost, WordProg.eval]
    omega
  | rangeList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let Pq : PolyBound := ⟨4, 2⟩
    refine ⟨(Tp.add (Pq.comp Tp)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hlist : (encodeWordList ((List.range (p.eval w).length).map unary)).length ≤
        (p.eval w).length * (2 * (p.eval w).length + 2) + 1 := by
      have hfor : ∀ u ∈ (List.range (p.eval w).length).map unary, u.length ≤ (p.eval w).length := by
        intro u hu
        simp only [List.mem_map, List.mem_range] at hu
        obtain ⟨i, hi, rfl⟩ := hu
        simp; omega
      have := encodeWordList_length_le_of_forall hfor
      simpa using this
    have hle_prod : (p.eval w).length * (2 * (p.eval w).length + 2) ≤
        ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hquad : ((p.eval w).length + 1) * (2 * (p.eval w).length + 2) ≤ Pq.eval (p.eval w).length := by
      simp only [Pq, PolyBound.eval]; nlinarith
    have hcomp : Pq.eval (p.eval w).length ≤ (Pq.comp Tp).eval w.length :=
      le_trans (Pq.mono hp.2) (Pq.eval_comp_le Tp w.length)
    have h1 := Tp.eval_add_le (Pq.comp Tp) w.length
    have h2 := (Tp.add (Pq.comp Tp)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | enumList p ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let Pq : PolyBound := ⟨10, 2⟩
    refine ⟨(Tp.add (Pq.comp Tp)).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hTp w
    have hlist :
        (encodeWordList
          ((decodeWordList (p.eval w)).zipIdx.map fun x => pairWord (unary x.2) x.1)).length ≤
          (p.eval w).length * (6 * (p.eval w).length + 4) + 1 := by
      have hfor : ∀ u ∈ (decodeWordList (p.eval w)).zipIdx.map (fun x => pairWord (unary x.2) x.1),
          u.length ≤ 3 * (p.eval w).length + 1 := by
        intro u hu
        simp only [List.mem_map] at hu
        obtain ⟨⟨elem, idx⟩, hmem, rfl⟩ := hu
        obtain ⟨helem, hidx⟩ := mem_zipIdx_bounds (decodeWordList (p.eval w)) 0 hmem
        have hlen_dec := decodeWordList_length_le (p.eval w)
        have helem_len := mem_decodeWordList_length_le helem
        simp only [pairWord_length, unary_length]
        omega
      have hle := encodeWordList_length_le_of_forall hfor
      have hlen_zip : ((decodeWordList (p.eval w)).zipIdx.map
          (fun x => pairWord (unary x.2) x.1)).length ≤ (p.eval w).length := by
        simp only [List.length_map, List.length_zipIdx]
        exact decodeWordList_length_le (p.eval w)
      have hmul : ((decodeWordList (p.eval w)).zipIdx.map
          (fun x => pairWord (unary x.2) x.1)).length * (6 * (p.eval w).length + 4) ≤
          (p.eval w).length * (6 * (p.eval w).length + 4) :=
        Nat.mul_le_mul_right _ hlen_zip
      have heq_f : 2 * (3 * (p.eval w).length + 1) + 2 = 6 * (p.eval w).length + 4 := by omega
      rw [heq_f] at hle
      omega
    have hle_prod : (p.eval w).length * (6 * (p.eval w).length + 4) ≤
        ((p.eval w).length + 1) * (6 * (p.eval w).length + 4) :=
      Nat.mul_le_mul_right _ (Nat.le_succ _)
    have hquad : ((p.eval w).length + 1) * (6 * (p.eval w).length + 4) ≤ Pq.eval (p.eval w).length := by
      simp only [Pq, PolyBound.eval]; nlinarith
    have hcomp : Pq.eval (p.eval w).length ≤ (Pq.comp Tp).eval w.length :=
      le_trans (Pq.mono hp.2) (Pq.eval_comp_le Tp w.length)
    have h1 := Tp.eval_add_le (Pq.comp Tp) w.length
    have h2 := (Tp.add (Pq.comp Tp)).eval_add_le (PolyBound.const 4) w.length
    simp only [PolyBound.eval_const] at h2
    simp only [WordProg.cost, WordProg.eval]
    omega
  | mapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hpair_le : ∀ x ∈ xs, (pairWord ctx x).length ≤ L3.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      simp only [pairWord_length, L3, PolyBound.eval, pow_one]
      omega
    have hitem : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2 ≤ B.eval w.length := by
      intro x hx
      have hb := hTb (pairWord ctx x)
      have hmono : Tb.eval (pairWord ctx x).length ≤ (Tb.comp L3).eval w.length :=
        le_trans (Tb.mono (hpair_le x hx)) (Tb.eval_comp_le L3 w.length)
      have hm := (PolyBound.const 3).eval_mul (Tb.comp L3) w.length
      have ha := ((PolyBound.const 3).mul (Tb.comp L3)).eval_add_le (PolyBound.const 2) w.length
      simp only [PolyBound.eval_const] at hm ha
      have hB : ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hlen_out :
        (encodeWordList (xs.map fun x => body.eval (pairWord ctx x))).length ≤
          xs.length * B.eval w.length + 1 := by
      rw [encodeWordList_length_sum, List.map_map]
      have h2 := list_sum_map_le (fun x => 2 * (body.eval (pairWord ctx x)).length + 2) xs
        (B.eval w.length) (fun x hx => by have := hitem x hx; omega)
      have h3 : (List.map ((fun w => 2 * w.length + 2) ∘ fun x => body.eval (pairWord ctx x)) xs).sum =
          (List.map (fun x => 2 * (body.eval (pairWord ctx x)).length + 2) xs).sum := rfl
      omega
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | filterList pred ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add ((PolyBound.const 3).mul PolyBound.lin), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hpair_le : ∀ x ∈ xs, (pairWord ctx x).length ≤ L3.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      simp only [pairWord_length, L3, PolyBound.eval, pow_one]
      omega
    have hitem : ∀ x ∈ xs,
        pred.cost (pairWord ctx x) + 2 * x.length + 2 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hp := hTp (pairWord ctx x)
      have hmono : Tp.eval (pairWord ctx x).length ≤ (Tp.comp L3).eval w.length :=
        le_trans (Tp.mono (hpair_le x hx)) (Tp.eval_comp_le L3 w.length)
      have h1 := (Tp.comp L3).eval_add_le ((PolyBound.const 2).mul PolyBound.lin) w.length
      have h2 := ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).eval_add_le
        (PolyBound.const 2) w.length
      have h3 := (PolyBound.const 2).eval_mul PolyBound.lin w.length
      simp only [PolyBound.eval_const, PolyBound.eval_lin] at h2 h3
      have hB : ((Tp.comp L3).add ((PolyBound.const 2).mul PolyBound.lin)).add (PolyBound.const 2) = B := rfl
      rw [hB] at h2
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hlen_out :
        (encodeWordList (xs.filter fun x => wordToBool (pred.eval (pairWord ctx x)))).length ≤
          2 * w.length + 1 := by
      have h1 := encodeWordList_filter_length_le (fun x => wordToBool (pred.eval (pairWord ctx x))) xs
      have h2 : (encodeWordList xs).length ≤ 2 * (sndWord w).length + 1 :=
        encodeWordList_decodeWordList_length_le (sndWord w)
      omega
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd := (PolyBound.lin.mul B).eval_add_le ((PolyBound.const 3).mul PolyBound.lin) w.length
    have h3l := (PolyBound.const 3).eval_mul PolyBound.lin w.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h3l
    exact ⟨by omega, by omega⟩
  | flatMapList body ihb =>
    obtain ⟨Tb, hTb⟩ := ihb
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hpair_le : ∀ x ∈ xs, (pairWord ctx x).length ≤ L3.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      simp only [pairWord_length, L3, PolyBound.eval, pow_one]
      omega
    have hitem : ∀ x ∈ xs,
        body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 2 ≤ B.eval w.length := by
      intro x hx
      have hb := hTb (pairWord ctx x)
      have hmono : Tb.eval (pairWord ctx x).length ≤ (Tb.comp L3).eval w.length :=
        le_trans (Tb.mono (hpair_le x hx)) (Tb.eval_comp_le L3 w.length)
      have hm := (PolyBound.const 3).eval_mul (Tb.comp L3) w.length
      have ha := ((PolyBound.const 3).mul (Tb.comp L3)).eval_add_le (PolyBound.const 2) w.length
      simp only [PolyBound.eval_const] at hm ha
      have hB : ((PolyBound.const 3).mul (Tb.comp L3)).add (PolyBound.const 2) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hlen_out :
        (encodeWordList (xs.flatMap fun x => decodeWordList (body.eval (pairWord ctx x)))).length ≤
          xs.length * B.eval w.length + 1 := by
      refine encodeWordList_flatMap_length_le _ xs (B.eval w.length) (fun x hx => ?_)
      have hdec := encodeWordList_decodeWordList_length_le (body.eval (pairWord ctx x))
      have hi := hitem x hx
      omega
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | anyList pred ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := (Tp.comp L3).add (PolyBound.const 1)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval, List.length_singleton]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs, pred.cost (pairWord ctx x) + 1 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hp := hTp (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tp.eval (pairWord ctx x).length ≤ (Tp.comp L3).eval w.length :=
        le_trans (Tp.mono hpair) (Tp.eval_comp_le L3 w.length)
      have ha := (Tp.comp L3).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at ha
      have hB : (Tp.comp L3).add (PolyBound.const 1) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | mapBits pred ihp =>
    obtain ⟨Tp, hTp⟩ := ihp
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := (Tp.comp L3).add (PolyBound.const 1)
    refine ⟨(PolyBound.lin.mul B).add (PolyBound.lin.add (PolyBound.const 2)), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval, List.length_map]
    set ctx := fstWord w
    set xs := decodeWordList (sndWord w)
    have hctx : ctx.length ≤ w.length := fstWord_length_le w
    have hsnd : (sndWord w).length ≤ w.length := sndWord_length_le w
    have hxs_len : xs.length ≤ w.length := le_trans (decodeWordList_length_le (sndWord w)) hsnd
    have hitem : ∀ x ∈ xs, pred.cost (pairWord ctx x) + 1 ≤ B.eval w.length := by
      intro x hx
      have hx_len : x.length ≤ w.length := le_trans (mem_decodeWordList_length_le hx) hsnd
      have hp := hTp (pairWord ctx x)
      have hpair : (pairWord ctx x).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      have hmono : Tp.eval (pairWord ctx x).length ≤ (Tp.comp L3).eval w.length :=
        le_trans (Tp.mono hpair) (Tp.eval_comp_le L3 w.length)
      have ha := (Tp.comp L3).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at ha
      have hB : (Tp.comp L3).add (PolyBound.const 1) = B := rfl
      rw [hB] at ha
      omega
    have hsum := list_sum_map_le _ xs (B.eval w.length) hitem
    have hprod : xs.length * B.eval w.length ≤ (PolyBound.lin.mul B).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd1 := (PolyBound.lin.mul B).eval_add_le (PolyBound.lin.add (PolyBound.const 2)) w.length
    have hadd2 := PolyBound.lin.eval_add_le (PolyBound.const 2) w.length
    simp only [PolyBound.eval_lin, PolyBound.eval_const] at hadd2
    exact ⟨by omega, by omega⟩
  | pivotSortBy sel ihs =>
    obtain ⟨Ts, hTs⟩ := ihs
    let L3 : PolyBound := ⟨3, 1⟩
    let B : PolyBound := (Ts.comp L3).add (PolyBound.const 1)
    let Q : PolyBound := (PolyBound.lin.mul PolyBound.lin).mul B
    refine ⟨Q.add ((PolyBound.const 3).mul PolyBound.lin), fun w => ?_⟩
    simp only [WordProg.cost, WordProg.eval]
    set xs := decodeWordList w
    have hxs_len : xs.length ≤ w.length := decodeWordList_length_le w
    have hB_pair : ∀ x ∈ xs, ∀ y ∈ xs, sel.cost (pairWord x y) ≤ (Ts.comp L3).eval w.length := by
      intro x hx y hy
      have hx_len := mem_decodeWordList_length_le hx
      have hy_len := mem_decodeWordList_length_le hy
      have hpair : (pairWord x y).length ≤ L3.eval w.length := by
        simp only [pairWord_length, L3, PolyBound.eval, pow_one]; omega
      exact le_trans (hTs (pairWord x y)).1 (le_trans (Ts.mono hpair) (Ts.eval_comp_le L3 w.length))
    have hpcost := pivotSortCost_le (fun a b => sel.eval (pairWord a b)) sel.cost
      ((Ts.comp L3).eval w.length) xs hB_pair
    have hB_le : (Ts.comp L3).eval w.length + 1 ≤ B.eval w.length := by
      have ha := (Ts.comp L3).eval_add_le (PolyBound.const 1) w.length
      simpa [B, PolyBound.eval_const] using ha
    have hQ : (xs.length + 1) * (xs.length + 1) * ((Ts.comp L3).eval w.length + 1) ≤ Q.eval w.length := by
      simp only [Q, PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) hB_le
    have hlen_out :
        (encodeWordList (pivotSort (fun a b => sel.eval (pairWord a b)) xs)).length ≤ 2 * w.length + 1 := by
      rw [encodeWordList_perm_length (pivotSort_perm _ xs)]
      exact encodeWordList_decodeWordList_length_le w
    have hadd := Q.eval_add_le ((PolyBound.const 3).mul PolyBound.lin) w.length
    have h3l := (PolyBound.const 3).eval_mul PolyBound.lin w.length
    simp only [PolyBound.eval_const, PolyBound.eval_lin] at h3l
    exact ⟨by omega, by omega⟩
  | iter b c i s ihb ihc ihi ihs =>
    obtain ⟨Tb, hTb⟩ := ihb
    obtain ⟨Tc, hTc⟩ := ihc
    obtain ⟨Ti, hTi⟩ := ihi
    obtain ⟨Ts, hTs⟩ := ihs
    let Lstep : PolyBound :=
      (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).add
        ((Tc.add Ti).add (PolyBound.const 4))
    let Bstep : PolyBound := ((Ts.comp Lstep).add Tc).add (PolyBound.const 1)
    let Tloop : PolyBound := (Tb.mul Bstep).add ((Tc.add Ti).add (PolyBound.const 1))
    let Ttotal : PolyBound := (((Tb.add Tc).add Ti).add Tloop).add (PolyBound.const 1)
    refine ⟨Ttotal, fun w => ?_⟩
    have hb := hTb w
    have hc := hTc w
    have hi := hTi w
    have hstep_bound : ∀ (j : Nat) (a : Word), j < (b.eval w).length →
        a.length ≤ max (c.eval w).length (i.eval w).length →
        s.cost (pairWord w (pairWord (unary j) a)) ≤ (Ts.comp Lstep).eval w.length := by
      intro j a hj ha
      have hlen_inp : (pairWord w (pairWord (unary j) a)).length ≤ Lstep.eval w.length := by
        have h1 := ((PolyBound.const 2).mul PolyBound.lin).eval_add_le
          ((PolyBound.const 2).mul Tb) w.length
        have h2 := (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).eval_add_le
          ((Tc.add Ti).add (PolyBound.const 4)) w.length
        have h3 := (Tc.add Ti).eval_add_le (PolyBound.const 4) w.length
        have h3b := Tc.eval_add_le Ti w.length
        have h4 := (PolyBound.const 2).eval_mul PolyBound.lin w.length
        have h5 := (PolyBound.const 2).eval_mul Tb w.length
        simp only [PolyBound.eval_const, PolyBound.eval_lin] at h3 h4 h5
        have hL : (((PolyBound.const 2).mul PolyBound.lin).add ((PolyBound.const 2).mul Tb)).add
            ((Tc.add Ti).add (PolyBound.const 4)) = Lstep := rfl
        rw [hL] at h2
        simp only [pairWord_length, unary_length]
        omega
      exact le_trans (hTs _).1 (le_trans (Ts.mono hlen_inp) (Ts.eval_comp_le Lstep w.length))
    have hiter_cost :
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
          (b.eval w).length * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) +
            (c.eval w).length + (i.eval w).length + 1 := by
      cases hblen : (b.eval w).length with
      | zero =>
        simp only [iterStepCost, Nat.zero_mul, Nat.zero_add]
        omega
      | succ k =>
        simp only [iterStepCost]
        have hcur := hstep_bound k (i.eval w) (by omega) (Nat.le_max_right _ _)
        have hih := iterStepCost_le s.eval s.cost w (c.eval w).length
          ((Ts.comp Lstep).eval w.length) k
          ((s.eval (pairWord w (pairWord (unary k) (i.eval w)))).take (c.eval w).length)
          (List.length_take_le _ _)
          (fun j a hj ha => hstep_bound j a (by omega) (le_trans ha (Nat.le_max_left _ _)))
        have hmul : (k + 1) * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) =
            k * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) +
              ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) := by
          rw [Nat.add_mul, Nat.one_mul]
        omega
    have hBstep : (Ts.comp Lstep).eval w.length + (c.eval w).length + 1 ≤ Bstep.eval w.length := by
      have h1 := (Ts.comp Lstep).eval_add_le Tc w.length
      have h2 := ((Ts.comp Lstep).add Tc).eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at h2
      have hB : ((Ts.comp Lstep).add Tc).add (PolyBound.const 1) = Bstep := rfl
      rw [hB] at h2
      omega
    have hloop_le :
        iterStepCost s.eval s.cost w (c.eval w).length (b.eval w).length (i.eval w) ≤
          Tloop.eval w.length := by
      have hmul : (b.eval w).length * ((Ts.comp Lstep).eval w.length + (c.eval w).length + 1) ≤
          (Tb.mul Bstep).eval w.length := by
        rw [PolyBound.eval_mul]
        exact Nat.mul_le_mul hb.2 hBstep
      have h1 := (Tb.mul Bstep).eval_add_le ((Tc.add Ti).add (PolyBound.const 1)) w.length
      have h2 := (Tc.add Ti).eval_add_le (PolyBound.const 1) w.length
      have h3 := Tc.eval_add_le Ti w.length
      simp only [PolyBound.eval_const] at h2
      have hTl : (Tb.mul Bstep).add ((Tc.add Ti).add (PolyBound.const 1)) = Tloop := rfl
      rw [hTl] at h1
      omega
    have hlen_out :
        (iterEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)).length ≤
          (c.eval w).length := iterEval_length_le _ _ _ _ _
    have h1 := Tb.eval_add_le Tc w.length
    have h2 := (Tb.add Tc).eval_add_le Ti w.length
    have h3 := ((Tb.add Tc).add Ti).eval_add_le Tloop w.length
    have h4 := (((Tb.add Tc).add Ti).add Tloop).eval_add_le (PolyBound.const 1) w.length
    simp only [PolyBound.eval_const] at h4
    have hTt : (((Tb.add Tc).add Ti).add Tloop).add (PolyBound.const 1) = Ttotal := rfl
    rw [hTt] at h4
    simp only [WordProg.cost, WordProg.eval]
    omega

/-! ## Section 3: Boolean Circuits, Complexity Classes, `p`-Selectivity, and `tt`-Reductions -/

/-- A single gate in a concrete acyclic Boolean circuit (`BoolCircuit`). Wire references refer to
indices of earlier gates; out-of-range indices evaluate to `false`. -/
inductive GateOp : Type where
  -- Constant Boolean gate.
  | const : Bool → GateOp
  -- Input variable gate reading assignment bit `idx`.
  | input : Nat → GateOp
  -- Negation of wire `a`.
  | notG : Nat → GateOp
  -- Conjunction of wires `a` and `b`.
  | andG : Nat → Nat → GateOp
  -- Disjunction of wires `a` and `b`.
  | orG : Nat → Nat → GateOp
  deriving DecidableEq, Repr

/-- An acyclic Boolean circuit represented as a topologically ordered list of gates. -/
abbrev BoolCircuit : Type := List GateOp

/-- Evaluates a single `GateOp` given the input assignment `α` and the list `vals` of already
computed wire values (ordered from wire `0` up to the current gate). -/
def GateOp.eval (α : Nat → Bool) (vals : List Bool) : GateOp → Bool
  | .const b => b
  | .input idx => α idx
  | .notG a => !(vals.getD a false)
  | .andG a b => vals.getD a false && vals.getD b false
  | .orG a b => vals.getD a false || vals.getD b false

/-- Computes all wire values of a `BoolCircuit` in topological order under assignment `α`. -/
def BoolCircuit.evalWires (α : Nat → Bool) : BoolCircuit → List Bool
  | [] => []
  | g :: gs =>
    let rec go (acc : List Bool) : List GateOp → List Bool
      | [] => acc
      | h :: hs => go (acc ++ [h.eval α acc]) hs
    go [g.eval α []] gs

/-- Evaluates a `BoolCircuit` under assignment `α` (the output is the final gate, or `false`
for the empty circuit). -/
def BoolCircuit.eval (C : BoolCircuit) (α : Nat → Bool) : Bool :=
  (C.evalWires α).getLastD false

/-- A `BoolCircuit` is satisfiable iff some Boolean assignment makes it evaluate to `true`. -/
def BoolCircuit.sat (C : BoolCircuit) : Prop :=
  ∃ α : Nat → Bool, C.eval α = true

/-- Encodes a `GateOp` as a binary word via a 3-bit opcode tag and paired operands. -/
def encodeGate : GateOp → Word
  | .const b => pairWord [false, false, false] [b]
  | .input idx => pairWord [false, false, true] (natToBits idx)
  | .notG a => pairWord [false, true, false] (natToBits a)
  | .andG a b => pairWord [false, true, true] (pairWord (natToBits a) (natToBits b))
  | .orG a b => pairWord [true, false, false] (pairWord (natToBits a) (natToBits b))

/-- Total structural decoder inverting `encodeGate`. -/
def decodeGate (w : Word) : GateOp :=
  let tag := fstWord w
  let body := sndWord w
  if tag = [false, false, false] then .const (wordToBool body)
  else if tag = [false, false, true] then .input (natOfBits body)
  else if tag = [false, true, false] then .notG (natOfBits body)
  else if tag = [false, true, true] then .andG (natOfBits (fstWord body)) (natOfBits (sndWord body))
  else if tag = [true, false, false] then .orG (natOfBits (fstWord body)) (natOfBits (sndWord body))
  else .const false

/-- `decodeGate` is a left inverse to `encodeGate`. -/
@[simp] theorem decodeGate_encodeGate (g : GateOp) : decodeGate (encodeGate g) = g := by
  cases g with
  | const b => simp [encodeGate, decodeGate]
  | input idx => simp [encodeGate, decodeGate]
  | notG a => simp [encodeGate, decodeGate]
  | andG a b => simp [encodeGate, decodeGate]
  | orG a b => simp [encodeGate, decodeGate]

/-- Encodes a `BoolCircuit` as an encoded word list of encoded gates. -/
def encodeCircuit (C : BoolCircuit) : Word :=
  encodeWordList (C.map encodeGate)

/-- Total structural decoder inverting `encodeCircuit`. -/
def decodeCircuit (w : Word) : BoolCircuit :=
  (decodeWordList w).map decodeGate

/-- `decodeCircuit` is a left inverse to `encodeCircuit`. -/
@[simp] theorem decodeCircuit_encodeCircuit (C : BoolCircuit) :
    decodeCircuit (encodeCircuit C) = C := by
  simp [encodeCircuit, decodeCircuit, List.map_map, Function.comp_def]

/-- Deterministic polynomial time (`P`) via concrete clocked `WordProg`. -/
def InP (L : Lang) : Prop :=
  ∃ (p : WordProg) (T : PolyBound),
    (∀ w : Word, p.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, p.accepts w = L w)

/-- Nondeterministic polynomial time (`NP`) via polynomial-time `WordProg`-generated Boolean
circuits (uniform circuit satisfiability). -/
def InNP (L : Lang) : Prop :=
  ∃ (gen : WordProg) (T : PolyBound),
    (∀ w : Word, gen.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, L w = true ↔ (decodeCircuit (gen.eval w)).sat)

/-- Polynomial-time computation with polynomial-size advice (`P/poly`). -/
def InPPoly (L : Lang) : Prop :=
  ∃ (p : WordProg) (T W : PolyBound) (adv : Nat → Word),
    (∀ z : Word, p.cost z ≤ T.eval z.length) ∧
    (∀ n : Nat, (adv n).length ≤ W.eval n) ∧
    (∀ x : Word, p.accepts (pairWord x (adv x.length)) = L x)

/-- Polynomial-time many-one (Karp) reduction `L₁ ≤_m^p L₂`. -/
def ReducesM (L₁ L₂ : Lang) : Prop :=
  ∃ (f : WordProg) (T : PolyBound),
    (∀ w : Word, f.cost w ≤ T.eval w.length) ∧
    (∀ w : Word, L₁ w = L₂ (f.eval w))

/-- Every language in `InP` belongs to `InNP` (via a constant 1-gate circuit). -/
theorem inP_implies_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨p, _, _, hacc⟩ := hL
  let gen : WordProg :=
    WordProg.ite p (.const (encodeCircuit [.const true])) (.const (encodeCircuit [.const false]))
  obtain ⟨Tg, hTg⟩ := gen.exists_clock
  refine ⟨gen, Tg, fun w => (hTg w).1, fun w => ?_⟩
  simp only [gen, WordProg.eval]
  have hpw : wordToBool (p.eval w) = L w := hacc w
  rw [hpw]
  cases L w with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, decodeCircuit_encodeCircuit, BoolCircuit.sat,
      BoolCircuit.eval, BoolCircuit.evalWires, BoolCircuit.evalWires.go, GateOp.eval,
      List.getLastD, false_iff, not_exists]
    intro _; simp
  | true =>
    simp only [↓reduceIte, decodeCircuit_encodeCircuit, BoolCircuit.sat,
      BoolCircuit.eval, BoolCircuit.evalWires, BoolCircuit.evalWires.go, GateOp.eval,
      List.getLastD, true_iff]
    exact ⟨fun _ => false, rfl⟩

/-- `InP` is closed downward under polynomial-time many-one reductions `ReducesM`. -/
theorem inP_of_reducesM {L₁ L₂ : Lang} (hred : ReducesM L₁ L₂) (hL₂ : InP L₂) : InP L₁ := by
  obtain ⟨f, _, _, hf⟩ := hred
  obtain ⟨p, _, _, hp⟩ := hL₂
  let q : WordProg := WordProg.comp p f
  obtain ⟨Tq, hTq⟩ := q.exists_clock
  refine ⟨q, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp only [q, WordProg.accepts, WordProg.eval]
  rw [show wordToBool (p.eval (f.eval w)) = L₂ (f.eval w) from hp (f.eval w), ← hf w]

/-- `InNP` is closed downward under polynomial-time many-one reductions `ReducesM`. -/
theorem inNP_of_reducesM {L₁ L₂ : Lang} (hred : ReducesM L₁ L₂) (hL₂ : InNP L₂) : InNP L₁ := by
  obtain ⟨f, _, _, hf⟩ := hred
  obtain ⟨gen, _, _, hgen⟩ := hL₂
  let q : WordProg := WordProg.comp gen f
  obtain ⟨Tq, hTq⟩ := q.exists_clock
  refine ⟨q, Tq, fun w => (hTq w).1, fun w => ?_⟩
  simp only [q, WordProg.eval, hf w]
  exact hgen (f.eval w)

/-- A binary function `sel : Word → Word → Word` is a selector for language `A` if it always
returns one of its two inputs and chooses a member of `A` whenever at least one input is in `A`. -/
def IsSelectorFor (sel : Word → Word → Word) (A : Lang) : Prop :=
  (∀ x y : Word, sel x y = x ∨ sel x y = y) ∧
  (∀ x y : Word, (A x = true ∨ A y = true) → A (sel x y) = true)

/-- A language `A` is `p`-selective (`InPSelective A`) if it admits a polynomial-time selector
computed by a `WordProg` on `pairWord x y`. -/
def InPSelective (A : Lang) : Prop :=
  ∃ (selProg : WordProg) (T : PolyBound),
    (∀ z : Word, selProg.cost z ≤ T.eval z.length) ∧
    IsSelectorFor (fun x y => selProg.eval (pairWord x y)) A

/-- Every language in `InP` is `p`-selective. -/
theorem inP_implies_inPSelective {A : Lang} (hA : InP A) : InPSelective A := by
  obtain ⟨p, _, _, hp⟩ := hA
  let selProg : WordProg := WordProg.ite (WordProg.comp p .fst) .fst .snd
  obtain ⟨Ts, hTs⟩ := selProg.exists_clock
  refine ⟨selProg, Ts, fun z => (hTs z).1, ⟨?_, ?_⟩⟩
  · intro x y
    simp only [selProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    split <;> simp
  · intro x y hxy
    simp only [selProg, WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    have hpx : wordToBool (p.eval x) = A x := hp x
    rw [hpx]
    cases hx : A x with
    | true => simp [hx]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      rcases hxy with h1 | h2
      · rw [hx] at h1; cases h1
      · exact h2

/-- Polynomial-time nonadaptive truth-table reduction `L ≤_{q-tt}^p A`:
`qgen` generates a list of at most `q |x|` oracle queries, and `evalP` evaluates `L x` from `x`
paired with the Boolean oracle-response vector `(A y₁, …, A yₖ)`. -/
def ReducesTT (q : Nat → Nat) (L A : Lang) : Prop :=
  ∃ (qgen evalP : WordProg) (Tq Te : PolyBound),
    (∀ w : Word, qgen.cost w ≤ Tq.eval w.length) ∧
    (∀ w : Word, evalP.cost w ≤ Te.eval w.length) ∧
    (∀ x : Word, (decodeWordList (qgen.eval x)).length ≤ q x.length) ∧
    (∀ x : Word, evalP.accepts (pairWord x ((decodeWordList (qgen.eval x)).map A)) = L x)

/-- Monotonicity of `ReducesTT` in the query bound `q`. -/
theorem ReducesTT.mono {q₁ q₂ : Nat → Nat} {L A : Lang}
    (h : ReducesTT q₁ L A) (hle : ∀ n, q₁ n ≤ q₂ n) : ReducesTT q₂ L A := by
  obtain ⟨qgen, evalP, Tq, Te, hTq, hTe, hq, hev⟩ := h
  exact ⟨qgen, evalP, Tq, Te, hTq, hTe, fun x => le_trans (hq x) (hle x.length), hev⟩

/-! ## Section 4: The Linear-Order Pivot Cut Lemma -/

/-- Helper: indexing a nonempty list at a positive index `d ≥ 1` shifts to the tail at `d - 1`. -/
private theorem getElem_cons_pos {α : Type} (p : α) (xs : List α) {d : Nat}
    (hd : 1 ≤ d) (hlt : d < (p :: xs).length) :
    (p :: xs)[d]'hlt = xs[d - 1]'(by simp at hlt; omega) := by
  cases d with
  | zero => omega
  | succ k => rfl

/-- **The Linear-Order Pivot Cut Lemma (`psel_pivot_sort_prefix_cut`):**
For any `p`-selective set `A` with selector `sel` and any finite query list `xs`, `pivotSort sel xs`
places every member of `A` in a contiguous prefix `[0 .. t - 1]` and every non-member in the
remaining suffix `[t .. |xs| - 1]`. -/
theorem psel_pivot_sort_prefix_cut {sel : Word → Word → Word} {A : Lang}
    (hsel : IsSelectorFor sel A) (xs : List Word) :
    ∃ t ≤ (pivotSort sel xs).length,
      ∀ (i : Nat) (hi : i < (pivotSort sel xs).length),
        A ((pivotSort sel xs)[i]) = true ↔ i < t := by
  induction hlen : xs.length using Nat.strong_induction_on generalizing xs with
  | h n ih =>
    cases xs with
    | nil =>
      refine ⟨0, by simp [pivotSort], fun i hi => by simp [pivotSort] at hi⟩
    | cons p rest =>
      rw [pivotSort]
      set left := rest.filter (fun y => decide (sel y p = y))
      set right := rest.filter (fun y => decide (sel y p ≠ y))
      have hlen_c : rest.length + 1 = n := by simpa using hlen
      have hL_lt : left.length < n := by
        have h := List.length_filter_le (fun y => decide (sel y p = y)) rest
        exact Nat.lt_of_le_of_lt h (by omega)
      have hR_lt : right.length < n := by
        have h := List.length_filter_le (fun y => decide (sel y p ≠ y)) rest
        exact Nat.lt_of_le_of_lt h (by omega)
      set sL := pivotSort sel left
      set sR := pivotSort sel right
      have hcat_eq : sL ++ [p] ++ sR = sL ++ (p :: sR) := by simp [List.append_assoc]
      have hcat_len : (sL ++ [p] ++ sR).length = sL.length + 1 + sR.length := by
        simp [List.length_append]
        omega
      cases hp : A p with
      | true =>
        -- Since `p ∈ A`, every `y ∈ left` satisfies `sel y p = y`, hence `y ∈ A`.
        have hallL : ∀ y ∈ sL, A y = true := by
          intro y hy
          have hy' : y ∈ left := (mem_pivotSort sel left y).mp hy
          have hsel_eq : sel y p = y := by
            have := (List.mem_filter.mp hy').2
            simpa using this
          have hA_sel : A (sel y p) = true := hsel.2 y p (Or.inr hp)
          rwa [hsel_eq] at hA_sel
        obtain ⟨tR, htR_le, htR⟩ := ih right.length hR_lt right rfl
        have htR_le' : tR ≤ sR.length := htR_le
        refine ⟨sL.length + 1 + tR, by rw [hcat_len]; omega, fun i hi => ?_⟩
        have hi' : i < (sL ++ (p :: sR)).length := by simpa [hcat_eq] using hi
        have hget_eq : (sL ++ [p] ++ sR)[i]'hi = (sL ++ (p :: sR))[i]'hi' := by
          simp [hcat_eq]
        rw [hget_eq]
        by_cases hiL : i < sL.length
        · rw [List.getElem_append_left hiL]
          have hmem : sL[i] ∈ sL := List.getElem_mem hiL
          exact ⟨fun _ => by omega, fun _ => hallL _ hmem⟩
        · rw [List.getElem_append_right (Nat.le_of_not_lt hiL)]
          by_cases hieq : i = sL.length
          · subst hieq
            simp only [Nat.sub_self, List.getElem_cons_zero]
            exact ⟨fun _ => by omega, fun _ => hp⟩
          · have hidxR : i - sL.length - 1 < sR.length := by
              rw [hcat_len] at hi; omega
            have helem : (p :: sR)[i - sL.length]'(by simp; rw [hcat_len] at hi; omega) =
                sR[i - sL.length - 1]'hidxR :=
              getElem_cons_pos p sR (by omega) (by simp; rw [hcat_len] at hi; omega)
            rw [helem]
            have hiff := htR (i - sL.length - 1) hidxR
            rw [hiff]
            omega
      | false =>
        -- Since `p ∉ A`, every `y ∈ right` satisfies `sel y p = p`, hence `y ∉ A`.
        have hnoneR : ∀ y ∈ sR, A y = false := by
          intro y hy
          have hy' : y ∈ right := (mem_pivotSort sel right y).mp hy
          have hsel_ne : sel y p ≠ y := by
            have := (List.mem_filter.mp hy').2
            simpa using this
          have hsel_p : sel y p = p := by
            rcases hsel.1 y p with h1 | h2
            · exact False.elim (hsel_ne h1)
            · exact h2
          cases hyA : A y with
          | false => rfl
          | true =>
            have hA_sel : A (sel y p) = true := hsel.2 y p (Or.inl hyA)
            rw [hsel_p, hp] at hA_sel
            cases hA_sel
        obtain ⟨tL, htL_le, htL⟩ := ih left.length hL_lt left rfl
        have htL_le' : tL ≤ sL.length := htL_le
        refine ⟨tL, by rw [hcat_len]; omega, fun i hi => ?_⟩
        have hi' : i < (sL ++ (p :: sR)).length := by simpa [hcat_eq] using hi
        have hget_eq : (sL ++ [p] ++ sR)[i]'hi = (sL ++ (p :: sR))[i]'hi' := by
          simp [hcat_eq]
        rw [hget_eq]
        by_cases hiL : i < sL.length
        · rw [List.getElem_append_left hiL]
          exact htL i hiL
        · rw [List.getElem_append_right (Nat.le_of_not_lt hiL)]
          by_cases hieq : i = sL.length
          · subst hieq
            simp only [Nat.sub_self, List.getElem_cons_zero, hp]
            constructor
            · intro h; cases h
            · intro h; omega
          · have hidxR : i - sL.length - 1 < sR.length := by
              rw [hcat_len] at hi; omega
            have helem : (p :: sR)[i - sL.length]'(by simp; rw [hcat_len] at hi; omega) =
                sR[i - sL.length - 1]'hidxR :=
              getElem_cons_pos p sR (by omega) (by simp; rw [hcat_len] at hi; omega)
            rw [helem]
            have hmem : sR[i - sL.length - 1] ∈ sR := List.getElem_mem hidxR
            rw [hnoneR _ hmem]
            constructor
            · intro h; cases h
            · intro h; omega

/-- **Duplicate-Safe Prefix Membership Corollary (`psel_pivot_sort_take_iff`):**
For the prefix cut `t` given by `psel_pivot_sort_prefix_cut`, membership in the prefix
`(pivotSort sel xs).take t` agrees with `A` on EVERY element `y ∈ xs`, even when `xs` contains
duplicate queries. -/
theorem psel_pivot_sort_take_iff {sel : Word → Word → Word} {A : Lang}
    (hsel : IsSelectorFor sel A) (xs : List Word) :
    ∃ t ≤ (pivotSort sel xs).length,
      ∀ y ∈ xs, decide (y ∈ (pivotSort sel xs).take t) = A y := by
  obtain ⟨t, ht_le, ht⟩ := psel_pivot_sort_prefix_cut hsel xs
  refine ⟨t, ht_le, fun y hy => ?_⟩
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq]
  constructor
  · intro hmem
    obtain ⟨i, hi_len, hi_eq⟩ := List.getElem_of_mem hmem
    have hi_lt_t : i < t := by
      have : i < min t (pivotSort sel xs).length := by simpa [List.length_take] using hi_len
      omega
    have hi_lt : i < (pivotSort sel xs).length := lt_of_lt_of_le hi_lt_t ht_le
    have hval : (pivotSort sel xs)[i]'hi_lt = y := by
      simpa [List.getElem_take] using hi_eq
    rw [← hval]
    exact (ht i hi_lt).mpr hi_lt_t
  · intro hAy
    have hy_sorted : y ∈ pivotSort sel xs := (mem_pivotSort sel xs y).mpr hy
    obtain ⟨i, hi_lt, hi_eq⟩ := List.getElem_of_mem hy_sorted
    have hi_lt_t : i < t := (ht i hi_lt).mp (by rwa [hi_eq])
    have hi_take : i < ((pivotSort sel xs).take t).length := by
      rw [List.length_take]; omega
    rw [← hi_eq]
    have hget : ((pivotSort sel xs).take t)[i]'hi_take = (pivotSort sel xs)[i]'hi_lt := by
      simp [List.getElem_take]
    rw [← hget]
    exact List.getElem_mem hi_take

/-! ## Section 5: Consequence 1 — Multi-Instance Linear Cut Enumeration -/

/-- Pure semantic function enumerating all `|Q| + 1` prefix-cut candidate answer vectors for a
list of instances `xs` under selector `sel`, query generator `qgen`, and truth-table evaluator
`evalP`. -/
def cutEnumList (sel : Word → Word → Word) (qgen : Word → List Word)
    (evalP : Word → Word → Bool) (xs : List Word) : List Word :=
  let allQ := xs.flatMap qgen
  let sortedQ := pivotSort sel allQ
  (List.range (sortedQ.length + 1)).map fun t =>
    let pref := sortedQ.take t
    xs.map fun x =>
      let ans := (qgen x).map (fun y => decide (y ∈ pref))
      evalP x ans

/-- Concrete polynomial-time `WordProg` realizing `cutEnumList` on an encoded list of instances
`encodeWordList xs`. -/
def cutEnumProg (selProg qgenProg evalProg : WordProg) : WordProg :=
  -- Input: `w = encodeWordList xs`.
  -- Step 1: `allQ = xs.flatMap (fun x => decodeWordList (qgenProg.eval x))`.
  let allQ : WordProg :=
    WordProg.comp (WordProg.flatMapList (WordProg.comp qgenProg .snd))
      (WordProg.pair (.const []) .id)
  -- Step 2: `sortedQ = pivotSortBy selProg allQ`.
  let sortedQ : WordProg := WordProg.comp (WordProg.pivotSortBy selProg) allQ
  -- Step 3: `cuts = rangeList (app [true] (lenList sortedQ))` = `[unary 0, ..., unary |sortedQ|]`.
  let cuts : WordProg :=
    WordProg.rangeList (WordProg.app (.const [true]) (WordProg.lenList sortedQ))
  -- Membership check `y ∈ pref` for input `pairWord pref y`:
  let inPref : WordProg :=
    WordProg.comp (WordProg.anyList (WordProg.eqW .fst .snd))
      (WordProg.pair .snd .fst)
  -- For input `pairWord pref x`: computes `evalProg (pairWord x ((qgenProg x).map (· ∈ pref)))`.
  let evalAtCut : WordProg :=
    WordProg.comp evalProg
      (WordProg.pair .snd
        (WordProg.comp (WordProg.mapBits inPref)
          (WordProg.pair .fst (WordProg.comp qgenProg .snd))))
  -- For input `pairWord (pairWord xs sortedQ) (unary t)`:
  -- computes `xs.map (fun x => evalAtCut (pairWord (sortedQ.take t) x))`.
  let vecAtCut : WordProg :=
    WordProg.comp (WordProg.mapBits evalAtCut)
      (WordProg.pair
        (WordProg.takeList .snd (WordProg.comp .snd .fst))
        (WordProg.comp .fst .fst))
  WordProg.comp (WordProg.mapList vecAtCut)
    (WordProg.pair (WordProg.pair .id sortedQ) cuts)

/-- `cutEnumProg` evaluates identically to `cutEnumList` on every encoded instance list. -/
theorem cutEnumProg_eval (selProg qgenProg evalProg : WordProg) (xs : List Word) :
    decodeWordList ((cutEnumProg selProg qgenProg evalProg).eval (encodeWordList xs)) =
      cutEnumList
        (fun a b => selProg.eval (pairWord a b))
        (fun x => decodeWordList (qgenProg.eval x))
        (fun x ans => evalProg.accepts (pairWord x ans))
        xs := by
  unfold cutEnumProg cutEnumList
  simp only [WordProg.eval, WordProg.accepts, fstWord_pairWord, sndWord_pairWord,
    decodeWordList_encodeWordList, List.length_append, List.length_singleton, unary_length,
    List.map_map]
  have h1 : 1 + (pivotSort (fun a b => selProg.eval (pairWord a b))
      (xs.flatMap fun x => decodeWordList (qgenProg.eval x))).length =
      (pivotSort (fun a b => selProg.eval (pairWord a b))
      (xs.flatMap fun x => decodeWordList (qgenProg.eval x))).length + 1 := Nat.add_comm _ _
  rw [h1]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, unary_length]
  apply List.map_congr_left
  intro x _
  congr 2
  apply congrArg (pairWord x)
  apply List.map_congr_left
  intro y _
  simp only [wordToBool_singleton]
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_eq, List.any_eq_true]
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzeq : y = z := by simpa using heq
    rwa [hzeq]
  · intro hy
    exact ⟨y, hy, by simp⟩

/-- Exact length of `cutEnumList`: it always equals `|xs.flatMap qgen| + 1`. -/
theorem cutEnumList_length (sel : Word → Word → Word) (qgen : Word → List Word)
    (evalP : Word → Word → Bool) (xs : List Word) :
    (cutEnumList sel qgen evalP xs).length = (xs.flatMap qgen).length + 1 := by
  simp [cutEnumList, pivotSort_length]

/-- Every candidate vector in `cutEnumList` has length equal to `xs.length`. -/
theorem cutEnumList_mem_length {sel : Word → Word → Word} {qgen : Word → List Word}
    {evalP : Word → Word → Bool} {xs : List Word} {v : Word}
    (hv : v ∈ cutEnumList sel qgen evalP xs) :
    v.length = xs.length := by
  unfold cutEnumList at hv
  rw [List.mem_map] at hv
  obtain ⟨_, _, rfl⟩ := hv
  simp

/-- **Consequence 1 — Multi-Instance Linear Cut Enumeration (`tt_psel_consistent_vectors_le`):**
Given any `ReducesTT q L A` reduction to a `p`-selective set `A`, there is a polynomial-time
`WordProg` `enumP` producing on any instance list `xs` a candidate vector list of length at most
`(xs.map (fun x => q x.length)).sum + 1` that is guaranteed to contain the true characteristic
vector `xs.map L`. -/
theorem tt_psel_consistent_vectors_le {q : Nat → Nat} {L A : Lang}
    (hA : InPSelective A) (hred : ReducesTT q L A) :
    ∃ (enumP : WordProg) (T : PolyBound),
      (∀ w : Word, enumP.cost w ≤ T.eval w.length) ∧
      (∀ xs : List Word,
        let cands := decodeWordList (enumP.eval (encodeWordList xs))
        cands.length ≤ (xs.map (fun x => q x.length)).sum + 1 ∧
        xs.map L ∈ cands) := by
  obtain ⟨selProg, _, _, hsel⟩ := hA
  obtain ⟨qgen, evalP, _, _, _, _, hq, hev⟩ := hred
  let enumP := cutEnumProg selProg qgen evalP
  obtain ⟨Te, hTe⟩ := enumP.exists_clock
  refine ⟨enumP, Te, fun w => (hTe w).1, fun xs => ?_⟩
  change
    (decodeWordList (enumP.eval (encodeWordList xs))).length ≤
      (xs.map (fun x => q x.length)).sum + 1 ∧
    xs.map L ∈ decodeWordList (enumP.eval (encodeWordList xs))
  rw [cutEnumProg_eval]
  constructor
  · rw [cutEnumList_length]
    have hflat : (xs.flatMap (fun x => decodeWordList (qgen.eval x))).length ≤
        (xs.map (fun x => q x.length)).sum := by
      induction xs with
      | nil => simp
      | cons a as ih =>
        simp only [List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
        have ha := hq a
        omega
    omega
  · set allQ := xs.flatMap (fun x => decodeWordList (qgen.eval x))
    obtain ⟨t, ht_le, ht⟩ := psel_pivot_sort_take_iff hsel allQ
    unfold cutEnumList
    rw [List.mem_map]
    refine ⟨t, List.mem_range.mpr (Nat.lt_succ_of_le ht_le), ?_⟩
    apply List.map_congr_left
    intro x hx
    have hmap :
        (decodeWordList (qgen.eval x)).map
          (fun y => decide (y ∈ (pivotSort (fun a b => selProg.eval (pairWord a b)) allQ).take t)) =
        (decodeWordList (qgen.eval x)).map A := by
      apply List.map_congr_left
      intro y hy
      exact ht y (List.mem_flatMap.mpr ⟨x, hx, hy⟩)
    rw [hmap]
    exact hev x

/-! ## Section 6: Consequence 2 — Tournament Dominating Chains and `P-sel ⊆ P/poly` -/

/-- Helper: every finite tournament-like covering relation on a nonempty `Finset Word` has a
single vertex covering at least half of the set. -/
theorem tournament_half_cover {sel : Word → Word → Word}
    (hsel : ∀ x y : Word, sel x y = x ∨ sel x y = y)
    {T : Finset Word} (hne : T.Nonempty) :
    ∃ u ∈ T, T.card ≤ 2 * (T.filter fun x => decide (sel x u = x ∨ sel u x = x)).card := by
  let test : Word → Word → Bool := fun x u => decide (sel x u = x ∨ sel u x = x)
  have hcov : ∀ x ∈ T, ∀ u ∈ T,
      (if test x u = true then 1 else 0) + (if test u x = true then 1 else 0) ≥ 1 := by
    intro x _ u _
    rcases hsel x u with h1 | h2
    · have ht : test x u = true := by simp [test, h1]
      simp [ht]
    · have ht : test u x = true := by simp [test, h2]
      simp [ht]
  have hdouble :
      T.card * T.card ≤
        2 * ∑ u ∈ T, (T.filter fun x => test x u).card := by
    have hsum_eq :
        ∑ u ∈ T, (T.filter fun x => test x u).card =
          ∑ u ∈ T, ∑ x ∈ T, (if test x u = true then 1 else 0) := by
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.card_filter]
    rw [hsum_eq]
    have hswap :
        ∑ u ∈ T, ∑ x ∈ T, (if test x u = true then 1 else 0) =
          ∑ x ∈ T, ∑ u ∈ T, (if test x u = true then 1 else 0) :=
      Finset.sum_comm
    have hpair :
        T.card * T.card ≤
          ∑ x ∈ T, ∑ u ∈ T,
            ((if test x u = true then 1 else 0) + (if test u x = true then 1 else 0)) := by
      calc
        T.card * T.card = ∑ _x ∈ T, ∑ _u ∈ T, 1 := by
          simp [Finset.sum_const]
        _ ≤ ∑ x ∈ T, ∑ u ∈ T,
            ((if test x u = true then 1 else 0) + (if test u x = true then 1 else 0)) := by
          refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun u hu => hcov x hx u hu
    have hsplit :
        ∑ x ∈ T, ∑ u ∈ T,
            ((if test x u = true then 1 else 0) + (if test u x = true then 1 else 0)) =
          (∑ x ∈ T, ∑ u ∈ T, (if test x u = true then 1 else 0)) +
            (∑ x ∈ T, ∑ u ∈ T, (if test u x = true then 1 else 0)) := by
      simp_rw [Finset.sum_add_distrib]
    have hsymm :
        ∑ x ∈ T, ∑ u ∈ T, (if test u x = true then 1 else 0) =
          ∑ u ∈ T, ∑ x ∈ T, (if test x u = true then 1 else 0) := rfl
    omega
  by_contra hno
  push Not at hno
  have hstrict :
      ∑ u ∈ T, 2 * (T.filter fun x => test x u).card < ∑ _u ∈ T, T.card := by
    refine Finset.sum_lt_sum_of_nonempty hne fun u hu => hno u hu
  rw [← Finset.mul_sum, Finset.sum_const, Nat.nsmul_eq_mul] at hstrict
  omega

/-- **Tournament Dominating Chain Lemma (`tournament_dominating_chain`):**
Every finite set `T : Finset Word` with `|T| < 2 ^ m` admits a dominating list `D : List Word`
of length at most `m`, all lying in `T`, such that every `x ∈ T` is selected against some
`u ∈ D` (i.e., `sel x u = x ∨ sel u x = x`). -/
theorem tournament_dominating_chain {sel : Word → Word → Word}
    (hsel : ∀ x y : Word, sel x y = x ∨ sel x y = y) :
    ∀ (m : Nat) (T : Finset Word),
      T.card < 2 ^ m →
      ∃ D : List Word, D.length ≤ m ∧ (∀ u ∈ D, u ∈ T) ∧
        ∀ x ∈ T, ∃ u ∈ D, sel x u = x ∨ sel u x = x := by
  intro m
  induction m with
  | zero =>
    intro T hcard
    have hemp : T = ∅ := by simpa using hcard
    refine ⟨[], by simp, fun _ hu => False.elim (List.not_mem_nil hu), fun x hx => ?_⟩
    rw [hemp] at hx
    exact False.elim (Finset.notMem_empty x hx)
  | succ m ih =>
    intro T hcard
    by_cases hne : T.Nonempty
    · obtain ⟨u, huT, hcov⟩ := tournament_half_cover hsel hne
      let P : Word → Bool := fun x => decide (sel x u = x ∨ sel u x = x)
      let T' : Finset Word := T.filter fun x => !P x
      let Tyes : Finset Word := T.filter fun x => P x
      have hdisj : Disjoint T' Tyes := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 : (!P x) = true := (Finset.mem_filter.mp hx1).2
        have h2 : P x = true := (Finset.mem_filter.mp hx2).2
        simp [h2] at h1
      have hunion : T' ∪ Tyes = T := by
        ext x
        simp only [T', Tyes, Finset.mem_union, Finset.mem_filter]
        cases P x <;> simp
      have hpart : T'.card + Tyes.card = T.card := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hcard' : T'.card < 2 ^ m := by
        have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by rw [pow_succ, mul_comm]
        have hcov' : T.card ≤ 2 * Tyes.card := hcov
        omega
      obtain ⟨D', hD'_len, hD'_sub, hD'_cov⟩ := ih T' hcard'
      refine ⟨u :: D', by simp; omega, ?_, ?_⟩
      · intro v hv
        rcases List.mem_cons.mp hv with rfl | hmem
        · exact huT
        · exact (Finset.mem_filter.mp (hD'_sub v hmem)).1
      · intro x hx
        by_cases hxu : sel x u = x ∨ sel u x = x
        · exact ⟨u, List.mem_cons_self .., hxu⟩
        · have hPx : P x = false := decide_eq_false hxu
          have hx' : x ∈ T' := Finset.mem_filter.mpr ⟨hx, by simp [hPx]⟩
          obtain ⟨v, hvD', hxv⟩ := hD'_cov x hx'
          exact ⟨v, List.mem_cons_of_mem u hvD', hxv⟩
    · have hemp : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      refine ⟨[], by simp, fun _ hu => False.elim (List.not_mem_nil hu), fun x hx => ?_⟩
      rw [hemp] at hx
      exact False.elim (Finset.notMem_empty x hx)

/-- **Consequence 2 (`inPSelective_implies_inPPoly`):**
Every `p`-selective language belongs to `P/poly` (`InPSelective A → InPPoly A`), via an explicit
polynomial-time `WordProg` advice decider and quadratic-length dominating-chain advice. -/
theorem inPSelective_implies_inPPoly {A : Lang} (hA : InPSelective A) : InPPoly A := by
  obtain ⟨selProg, _, _, hsel⟩ := hA
  let sel : Word → Word → Word := fun x y => selProg.eval (pairWord x y)
  -- For each length `n`, extract a dominating chain `D_n ⊆ A^{=n}` of length `≤ n + 1`.
  have hex : ∀ n : Nat,
      ∃ D : List Word,
        D.length ≤ n + 1 ∧
        (∀ u ∈ D, u.length = n ∧ A u = true) ∧
        (∀ x : Word, x.length = n → (A x = true ↔ ∃ u ∈ D, sel x u = x ∨ sel u x = x)) := by
    intro n
    let S : Finset Word :=
      (Finset.univ : Finset (BinVec n)).image List.ofFn
    let T : Finset Word := S.filter fun w => A w = true
    have hT_card : T.card < 2 ^ (n + 1) := by
      have h1 : T.card ≤ S.card := Finset.card_filter_le _ _
      have h2 : S.card ≤ (Finset.univ : Finset (BinVec n)).card := Finset.card_image_le
      have h3 : (Finset.univ : Finset (BinVec n)).card = 2 ^ n := by
        simp [BinVec]
      have hpow : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self n)
      omega
    obtain ⟨D, hD_len, hD_sub, hD_cov⟩ := tournament_dominating_chain hsel.1 (n + 1) T hT_card
    refine ⟨D, hD_len, ?_, ?_⟩
    · intro u hu
      have huT := hD_sub u hu
      have huS := (Finset.mem_filter.mp huT).1
      have huA : A u = true := by simpa using (Finset.mem_filter.mp huT).2
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp huS
      exact ⟨by simp, huA⟩
    · intro x hxn
      constructor
      · intro hAx
        have hxS : x ∈ S := by
          rw [Finset.mem_image]
          refine ⟨fun i : Fin n => x[i.1]'(by omega), Finset.mem_univ _, ?_⟩
          apply List.ext_getElem
          · simp [hxn]
          · intro i h1 h2; simp
        have hxT : x ∈ T := Finset.mem_filter.mpr ⟨hxS, by simp [hAx]⟩
        exact hD_cov x hxT
      · rintro ⟨u, huD, hsel_or⟩
        have huA : A u = true := by
          have huT := hD_sub u huD
          simpa using (Finset.mem_filter.mp huT).2
        rcases hsel_or with h1 | h2
        · have hselA : A (sel x u) = true := hsel.2 x u (Or.inr huA)
          rwa [h1] at hselA
        · have hselA : A (sel u x) = true := hsel.2 u x (Or.inl huA)
          rwa [h2] at hselA
  choose D hD_len hD_mem hD_iff using hex
  let adv : Nat → Word := fun n => encodeWordList (D n)
  let checkPair : WordProg :=
    (WordProg.eqW (WordProg.comp selProg (WordProg.pair .fst .snd)) .fst).orB
      (WordProg.eqW (WordProg.comp selProg (WordProg.pair .snd .fst)) .fst)
  let decProg : WordProg := WordProg.anyList checkPair
  obtain ⟨Tp, hTp⟩ := decProg.exists_clock
  let W : PolyBound := ⟨4, 2⟩
  refine ⟨decProg, Tp, W, adv, fun z => (hTp z).1, ?_, ?_⟩
  · intro n
    have hlen := encodeWordList_length_le_of_forall (xs := D n) (M := n)
      (fun u hu => le_of_eq (hD_mem n u hu).1)
    have h1 : (D n).length * (2 * n + 2) + 1 ≤ (n + 1) * (2 * n + 2) + 1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_right _ (hD_len n)) 1
    simp only [adv, W, PolyBound.eval]
    nlinarith
  · intro x
    apply Bool.eq_iff_iff.mpr
    have heval_dec :
        decProg.accepts (pairWord x (adv x.length)) = true ↔
          ∃ u ∈ D x.length, checkPair.accepts (pairWord x u) = true := by
      simp [decProg, adv, WordProg.accepts, WordProg.eval, List.any_eq_true]
    rw [heval_dec, hD_iff x.length x rfl]
    constructor
    · rintro ⟨u, hu, hchk⟩
      have hchk' :
          (WordProg.eqW (WordProg.comp selProg (WordProg.pair .fst .snd)) .fst).accepts
            (pairWord x u) ||
          (WordProg.eqW (WordProg.comp selProg (WordProg.pair .snd .fst)) .fst).accepts
            (pairWord x u) = true := by
        simpa [checkPair, WordProg.accepts_orB] using hchk
      simp only [Bool.or_eq_true, WordProg.accepts, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, decide_eq_true_eq] at hchk'
      exact ⟨u, hu, hchk'⟩
    · rintro ⟨u, hu, hsel_or⟩
      refine ⟨u, hu, ?_⟩
      change ((WordProg.eqW (WordProg.comp selProg (WordProg.pair .fst .snd)) .fst).orB
        (WordProg.eqW (WordProg.comp selProg (WordProg.pair .snd .fst)) .fst)).accepts
        (pairWord x u) = true
      rw [WordProg.accepts_orB]
      simp only [Bool.or_eq_true, WordProg.accepts, WordProg.eval, fstWord_pairWord,
        sndWord_pairWord, wordToBool_singleton, decide_eq_true_eq]
      exact hsel_or

end PNP.AA96

