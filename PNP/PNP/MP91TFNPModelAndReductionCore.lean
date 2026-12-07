/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Data.Nat.Log
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Megiddo–Papadimitriou (1991): Clocked `TFNP` Model, Reductions, and `NP ∩ co-NP` Embedding

This module establishes the concrete clocked polynomial-time functional and relational search
framework for Nimrod Megiddo and Christos H. Papadimitriou, *"On total functions, existence
theorems and computational complexity"*, *Theoretical Computer Science* **81**(2):317–324 (1991),
`doi:10.1016/0304-3975(91)90200-l`.

## Main Components

1. **Binary words, self-delimiting pairing, binary naturals, and word lists (Section 1).**
   Binary strings `Word := List Bool`, decision languages `Lang := Word → Bool`, search relations
   `SearchRel := Word → Word → Bool`, self-delimiting pairing `pairWord`/`fstWord`/`sndWord`,
   LSB-first binary naturals `natOfBits`/`natToBits`, and self-delimiting list encodings
   `encodeWordList`/`decodeWordList` with linear size bounds.
2. **Polynomial bounds and clocked word-program algebra (Section 2).**
   Explicit polynomial bounds `PolyBound`, a concrete Cobham-style polynomial-time program
   algebra `WordProg` with exact binary arithmetic, list combinators, and forward length-clamped
   bounded iteration `iterUp`, together with the universal polynomial clock theorem
   `WordProg.exists_clock` and derived combinators (`notB`, `andB`, `orB`, `polyUnaryProg`).
3. **Complexity classes `P`, `NP`, `co-NP`, `FP`, `FNP`, and `TFNP` (Section 3).**
   Defines `InFP`, `InP`, `InNP`, `InCoNP`, `InFNP` (polynomial-balanced, polynomial-time
   decidable binary relations), `IsTotal`, Megiddo–Papadimitriou's `InTFNP`, and `SolvableInFP`,
   along with complementation and decision-relation (`decRel`) properties.
4. **Levin-style search reductions and adaptive oracle Turing reductions (Section 4).**
   Formalizes polynomial-time many-one search reductions `SearchRed`, proving reflexivity,
   transitivity, downward closure of `FP` (`SearchRed.solvableInFP`), and **downward closure of
   `TFNP` under `SearchRed`** (`SearchRed.inTFNP`). Formalizes adaptive polynomial-time oracle
   machines `OracleWordProg`, functional oracle realizations `Realizes`, and Turing search
   reductions `TuringSearchRed`, with exact oracle-inlining compilation (`OracleWordProg.inline`)
   yielding `TuringSearchRed.solvableInFP` and `SearchRed.toTuringSearchRed`.
5. **Canonical `NP ∩ co-NP` embedding and `P = NP` collapse consequences (Section 5).**
   Proves `mp91_np_inter_conp_embeds_in_tfnp` (every `L ∈ NP ∩ co-NP` induces a total search
   relation `witnessRel` in `TFNP` whose `FP`-solvability places `L ∈ P`), yielding
   `TFNP = FP → P = NP ∩ co-NP` (`mp91_tfnp_eq_fp_implies_p_eq_np_inter_conp`) and its
   contrapositive `P ≠ NP ∩ co-NP → FP ⊊ TFNP`. Also proves the prefix-search self-reduction
   `P = NP → FNP = FP → TFNP = FP` (`mp91_p_eq_np_implies_fnp_eq_fp`,
   `mp91_p_eq_np_implies_tfnp_eq_fp`).

## Scope Notes

- `WordProg` is a concrete syntactic Cobham-style polynomial-time word-and-list algebra whose
  step cost charges explicit polynomial costs for every word, binary-arithmetic, list, and
  clamped iteration primitive. Equivalence with multitape Turing machines is not mechanized;
  complexity classes (`InP`, `InNP`, `InCoNP`, `InFP`, `InFNP`, `InTFNP`) are stated natively
  for this clocked system.
-/

set_option autoImplicit false

namespace PNP.MP91

/-! ## Section 1: Binary Words, Pairing, Binary Naturals, and Self-Delimiting Lists -/

/-- Binary words over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- A decision language is a total Boolean predicate on binary words. -/
abbrev Lang : Type := Word → Bool

/-- A binary search relation is a total Boolean predicate on `(instance, witness)` word pairs. -/
abbrev SearchRel : Type := Word → Word → Bool

/-- Complement of a decision language. -/
def complLang (L : Lang) : Lang := fun x => !L x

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
  | succ n ih => rw [unary_succ, List.cons_append, leadOnes_cons_true, ih]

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
  have h1 : unary a.length ++ false :: (a ++ b) = (unary a.length ++ [false] ++ a) ++ b := by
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

/-- `pairWord` is injective in both arguments. -/
theorem pairWord_injective {a₁ b₁ a₂ b₂ : Word} (h : pairWord a₁ b₁ = pairWord a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · have := congrArg fstWord h; simpa using this
  · have := congrArg sndWord h; simpa using this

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
      rcases Nat.mod_two_eq_zero_or_one (m + 1) with h0 | h1
      · simp only [h0, show decide (0 = 1) = false by decide, Bool.false_eq_true, ↓reduceIte,
          Nat.zero_add]
        omega
      · simp only [h1, decide_true, ↓reduceIte]
        omega

/-- Every binary word `w` decodes to a natural number strictly below `2 ^ w.length`. -/
theorem natOfBits_lt_two_pow : ∀ w : Word, natOfBits w < 2 ^ w.length
  | [] => by simp [natOfBits]
  | b :: bs => by
    have ih := natOfBits_lt_two_pow bs
    simp only [natOfBits, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- If `n < 2 ^ k`, then the canonical binary encoding `natToBits n` has length at most `k`. -/
theorem natToBits_length_le_of_lt_two_pow :
    ∀ {k n : Nat}, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, hn => by
    have h0 : n = 0 := by simp at hn; omega
    subst h0; simp [natToBits]
  | k + 1, 0, _ => by simp [natToBits]
  | k + 1, m + 1, hn => by
    rw [natToBits, List.length_cons]
    have hdiv : (m + 1) / 2 < 2 ^ k := by
      rw [pow_succ] at hn
      omega
    have ih := natToBits_length_le_of_lt_two_pow hdiv
    omega

/-- For every `n`, `(natToBits n).length ≤ Nat.log 2 n + 1`. -/
theorem natToBits_length_le_log (n : Nat) : (natToBits n).length ≤ Nat.log 2 n + 1 := by
  exact natToBits_length_le_of_lt_two_pow (Nat.lt_pow_succ_log_self (by decide) n)

/-- For every `n`, `(natToBits n).length ≤ n`. -/
theorem natToBits_length_le (n : Nat) : (natToBits n).length ≤ n := by
  exact natToBits_length_le_of_lt_two_pow (Nat.lt_two_pow_self)

/-- Self-delimiting encoding of a list of words: `[] ↦ [false]`, `x :: xs ↦ true :: pairWord x (enc xs)`. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | x :: xs => true :: pairWord x (encodeWordList xs)

/-- Exact length of `encodeWordList []`. -/
@[simp] theorem encodeWordList_nil_length : (encodeWordList []).length = 1 := rfl

/-- Exact length of `encodeWordList (x :: xs)`. -/
@[simp] theorem encodeWordList_cons_length (x : Word) (xs : List Word) :
    (encodeWordList (x :: xs)).length = 2 * x.length + 2 + (encodeWordList xs).length := by
  simp only [encodeWordList, List.length_cons, pairWord_length]
  omega

/-- Total decoding of an encoded word list. -/
def decodeWordList (w : Word) : List Word :=
  match w with
  | [] => []
  | false :: _ => []
  | true :: rest => fstWord rest :: decodeWordList (sndWord rest)
termination_by w.length
decreasing_by
  have hs := sndWord_length_le rest
  simp only [List.length_cons]
  omega

/-- `decodeWordList` is a left inverse to `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList : ∀ xs : List Word, decodeWordList (encodeWordList xs) = xs
  | [] => by simp [encodeWordList, decodeWordList]
  | x :: xs => by
    rw [encodeWordList, decodeWordList, fstWord_pairWord, sndWord_pairWord,
      decodeWordList_encodeWordList xs]

/-- Upper bound on `encodeWordList xs` when every element has length at most `M`. -/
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
      omega
    | succ k' =>
      simp only [List.take_succ_cons, encodeWordList_cons_length]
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

/-! ## Section 2: Polynomial Bounds and Concrete Clocked `WordProg` Algebra -/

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

/-- The sum bound dominates each summand. -/
theorem PolyBound.le_eval_add_left (p q : PolyBound) (n : Nat) :
    p.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_right _ _) (p.eval_add_le q n)

/-- The sum bound dominates the right summand. -/
theorem PolyBound.le_eval_add_right (p q : PolyBound) (n : Nat) :
    q.eval n ≤ (p.add q).eval n :=
  le_trans (Nat.le_add_left _ _) (p.eval_add_le q n)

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

/-- Concrete Cobham-style syntactic polynomial-time word, binary-arithmetic, and list algebra. -/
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
  -- Prefix truncation `w ↦ (q w).take (p w).length`.
  | takeW : WordProg → WordProg → WordProg
  -- Prefix drop `w ↦ (q w).drop (p w).length`.
  | dropW : WordProg → WordProg → WordProg
  -- Bit lookup `w ↦ [(q w).getD (p w).length false]`.
  | getBit : WordProg → WordProg → WordProg
  -- Binary natural addition `w ↦ natToBits (natOfBits (p w) + natOfBits (q w))`.
  | natAddB : WordProg → WordProg → WordProg
  -- Binary natural truncated subtraction `w ↦ natToBits (natOfBits (p w) - natOfBits (q w))`.
  | natSubB : WordProg → WordProg → WordProg
  -- Binary natural multiplication `w ↦ natToBits (natOfBits (p w) * natOfBits (q w))`.
  | natMulB : WordProg → WordProg → WordProg
  -- Binary natural quotient `w ↦ natToBits (natOfBits (p w) / natOfBits (q w))`.
  | natDivB : WordProg → WordProg → WordProg
  -- Binary natural remainder `w ↦ natToBits (natOfBits (p w) % natOfBits (q w))`.
  | natModB : WordProg → WordProg → WordProg
  -- Binary natural strict comparison `w ↦ [decide (natOfBits (p w) < natOfBits (q w))]`.
  | natLtB : WordProg → WordProg → WordProg
  -- Binary modular exponentiation (`[]` when modulus decodes to `0`).
  | natPowModB : WordProg → WordProg → WordProg → WordProg
  -- Canonicalizes an LSB-first binary natural `w ↦ natToBits (natOfBits (p w))`.
  | canonBin : WordProg → WordProg
  -- Converts a unary length to canonical binary `w ↦ natToBits (p w).length`.
  | natToBitsU : WordProg → WordProg
  -- Bit test on unary lengths `w ↦ [Nat.testBit (p w).length (q w).length]`.
  | testBitU : WordProg → WordProg → WordProg
  -- Conses a word onto an encoded word list.
  | consList : WordProg → WordProg → WordProg
  -- Unary length of an encoded word list.
  | lenList : WordProg → WordProg
  -- Element at unary index `|p w|` of an encoded word list `q w` (default `[]`).
  | nthList : WordProg → WordProg → WordProg
  -- Prefix of length `|p w|` of an encoded word list `q w`.
  | takeList : WordProg → WordProg → WordProg
  -- Context-passing universal check over `pairWord ctx listW`.
  | allList : WordProg → WordProg
  -- Context-passing existential check over `pairWord ctx listW`.
  | anyList : WordProg → WordProg
  -- Context-passing map over `pairWord ctx listW`.
  | mapList : WordProg → WordProg
  -- Context-passing bit map over `pairWord ctx listW`.
  | mapBits : WordProg → WordProg
  -- Context-passing filter over `pairWord ctx listW`.
  | filterList : WordProg → WordProg
  -- Forward length-clamped bounded iteration `iterUp bound clamp init step`.
  | iterUp : WordProg → WordProg → WordProg → WordProg → WordProg
  deriving DecidableEq, Repr

/-- Forward length-clamped iteration executing `k` steps `i = 0, 1, ..., k - 1` with read-only
context `orig` and output clamped to `clampLen` bits at each step. -/
def iterUpEval (stepFn : Word → Word) (orig : Word) (clampLen : Nat) : Nat → Word → Word
  | 0, init => init.take clampLen
  | k + 1, init =>
    let prev := iterUpEval stepFn orig clampLen k init
    (stepFn (pairWord orig (pairWord (unary k) prev))).take clampLen

/-- Output length of `iterUpEval` is always bounded by `clampLen`. -/
theorem iterUpEval_length_le (stepFn : Word → Word) (orig : Word) (clampLen : Nat) :
    ∀ (k : Nat) (init : Word), (iterUpEval stepFn orig clampLen k init).length ≤ clampLen
  | 0, init => by simp [iterUpEval]
  | k + 1, init => by simp [iterUpEval]

/-- Step-cost counter for `iterUpEval`. -/
def iterUpCost (stepFn : Word → Word) (stepCost : Word → Nat) (orig : Word) (clampLen : Nat) :
    Nat → Word → Nat
  | 0, init => init.length + 1
  | k + 1, init =>
    let prev := iterUpEval stepFn orig clampLen k init
    iterUpCost stepFn stepCost orig clampLen k init +
      stepCost (pairWord orig (pairWord (unary k) prev)) + clampLen + 1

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
  | .takeW p q, w => (q.eval w).take (p.eval w).length
  | .dropW p q, w => (q.eval w).drop (p.eval w).length
  | .getBit p q, w => [(q.eval w).getD (p.eval w).length false]
  | .natAddB p q, w => natToBits (natOfBits (p.eval w) + natOfBits (q.eval w))
  | .natSubB p q, w => natToBits (natOfBits (p.eval w) - natOfBits (q.eval w))
  | .natMulB p q, w => natToBits (natOfBits (p.eval w) * natOfBits (q.eval w))
  | .natDivB p q, w => natToBits (natOfBits (p.eval w) / natOfBits (q.eval w))
  | .natModB p q, w => natToBits (natOfBits (p.eval w) % natOfBits (q.eval w))
  | .natLtB p q, w => [decide (natOfBits (p.eval w) < natOfBits (q.eval w))]
  | .natPowModB a e m, w =>
      if natOfBits (m.eval w) = 0 then []
      else natToBits ((natOfBits (a.eval w) ^ natOfBits (e.eval w)) % natOfBits (m.eval w))
  | .canonBin p, w => natToBits (natOfBits (p.eval w))
  | .natToBitsU p, w => natToBits (p.eval w).length
  | .testBitU p q, w => [Nat.testBit (p.eval w).length (q.eval w).length]
  | .consList p q, w => encodeWordList (p.eval w :: decodeWordList (q.eval w))
  | .lenList p, w => unary (decodeWordList (p.eval w)).length
  | .nthList p q, w => (decodeWordList (q.eval w)).getD (p.eval w).length []
  | .takeList p q, w => encodeWordList ((decodeWordList (q.eval w)).take (p.eval w).length)
  | .allList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      [xs.all fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      [xs.any fun x => wordToBool (pred.eval (pairWord ctx x))]
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.map fun x => body.eval (pairWord ctx x))
  | .mapBits pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      xs.map fun x => wordToBool (pred.eval (pairWord ctx x))
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      encodeWordList (xs.filter fun x => wordToBool (pred.eval (pairWord ctx x)))
  | .iterUp b c i s, w =>
      iterUpEval s.eval w (c.eval w).length (b.eval w).length (i.eval w)

/-- Boolean acceptance semantics of a `WordProg`. -/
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
  | .natAddB p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 2
  | .natSubB p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 2
  | .natMulB p q, w =>
      p.cost w + q.cost w + ((p.eval w).length + 1) * ((q.eval w).length + 1) + 1
  | .natDivB p q, w =>
      p.cost w + q.cost w + ((p.eval w).length + 1) * ((q.eval w).length + 1) + 1
  | .natModB p q, w =>
      p.cost w + q.cost w + ((p.eval w).length + 1) * ((q.eval w).length + 1) + 1
  | .natLtB p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .natPowModB a e m, w =>
      a.cost w + e.cost w + m.cost w +
        ((e.eval w).length + 1) * ((m.eval w).length + 1) * ((m.eval w).length + 1) +
        (a.eval w).length + 1
  | .canonBin p, w => p.cost w + (p.eval w).length + 1
  | .natToBitsU p, w => p.cost w + (p.eval w).length + 1
  | .testBitU p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .consList p q, w => p.cost w + q.cost w + 2 * (p.eval w).length + 2 * (q.eval w).length + 4
  | .lenList p, w => p.cost w + (p.eval w).length + 1
  | .nthList p q, w => p.cost w + q.cost w + (p.eval w).length + (q.eval w).length + 1
  | .takeList p q, w => p.cost w + q.cost w + (p.eval w).length + 2 * (q.eval w).length + 2
  | .allList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 1 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .anyList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 1 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .mapList body, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 1 +
        (xs.map fun x => body.cost (pairWord ctx x) + 2 * (body.eval (pairWord ctx x)).length + 3).sum
  | .mapBits pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      w.length + 1 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
  | .filterList pred, w =>
      let ctx := fstWord w
      let xs := decodeWordList (sndWord w)
      2 * w.length + 2 + (xs.map fun x => pred.cost (pairWord ctx x) + 1).sum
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
its step cost on all inputs. -/
theorem WordProg.exists_clock (p : WordProg) :
    ∃ pb : PolyBound, ∀ w : Word, (p.eval w).length ≤ pb.eval w.length ∧ p.cost w ≤ pb.eval w.length := by
  induction p with
  | id =>
    refine ⟨PolyBound.lin, fun w => ?_⟩
    simp [WordProg.eval, WordProg.cost]
  | const c =>
    refine ⟨PolyBound.const (c.length + 1), fun w => ?_⟩
    simp [WordProg.eval, WordProg.cost]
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
  | natAddB p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 2) w.length
    have hlen : (natToBits (natOfBits (p.eval w) + natOfBits (q.eval w))).length ≤
        (p.eval w).length + (q.eval w).length + 1 := by
      apply natToBits_length_le_of_lt_two_pow
      have ha := natOfBits_lt_two_pow (p.eval w)
      have hb := natOfBits_lt_two_pow (q.eval w)
      have hpa : 2 ^ (p.eval w).length ≤ 2 ^ ((p.eval w).length + (q.eval w).length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
      have hpb : 2 ^ (q.eval w).length ≤ 2 ^ ((p.eval w).length + (q.eval w).length) :=
        Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
      rw [pow_succ]
      omega
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natSubB p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    refine ⟨((Pp.add Pp).add (Pq.add Pq)).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := Pq.eval_add_le Pq w.length
    have h3 := (Pp.add Pp).eval_add_le (Pq.add Pq) w.length
    have h4 := ((Pp.add Pp).add (Pq.add Pq)).eval_add_le (PolyBound.const 2) w.length
    have hlen : (natToBits (natOfBits (p.eval w) - natOfBits (q.eval w))).length ≤
        (p.eval w).length := by
      apply natToBits_length_le_of_lt_two_pow
      exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (natOfBits_lt_two_pow _)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natMulB p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    let P1 := Pp.add (PolyBound.const 1)
    let Q1 := Pq.add (PolyBound.const 1)
    refine ⟨((Pp.add Pq).add (P1.mul Q1)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have hP1 : (p.eval w).length + 1 ≤ P1.eval w.length := by
      have hle := Pp.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (p.eval w).length + 1 ≤ (Pp.add (PolyBound.const 1)).eval w.length; omega
    have hQ1 : (q.eval w).length + 1 ≤ Q1.eval w.length := by
      have hle := Pq.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (q.eval w).length + 1 ≤ (Pq.add (PolyBound.const 1)).eval w.length; omega
    have hmul : ((p.eval w).length + 1) * ((q.eval w).length + 1) ≤ (P1.mul Q1).eval w.length := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hP1 hQ1
    have h1 := Pp.eval_add_le Pq w.length
    have h2 := (Pp.add Pq).eval_add_le (P1.mul Q1) w.length
    have h3 := ((Pp.add Pq).add (P1.mul Q1)).eval_add_le (PolyBound.const 1) w.length
    have hlen : (natToBits (natOfBits (p.eval w) * natOfBits (q.eval w))).length ≤
        (p.eval w).length + (q.eval w).length := by
      apply natToBits_length_le_of_lt_two_pow
      rw [pow_add]
      exact Nat.mul_lt_mul'' (natOfBits_lt_two_pow _) (natOfBits_lt_two_pow _)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natDivB p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    let P1 := Pp.add (PolyBound.const 1)
    let Q1 := Pq.add (PolyBound.const 1)
    refine ⟨((Pp.add Pq).add (P1.mul Q1)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have hP1 : (p.eval w).length + 1 ≤ P1.eval w.length := by
      have hle := Pp.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (p.eval w).length + 1 ≤ (Pp.add (PolyBound.const 1)).eval w.length; omega
    have hQ1 : (q.eval w).length + 1 ≤ Q1.eval w.length := by
      have hle := Pq.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (q.eval w).length + 1 ≤ (Pq.add (PolyBound.const 1)).eval w.length; omega
    have hmul : ((p.eval w).length + 1) * ((q.eval w).length + 1) ≤ (P1.mul Q1).eval w.length := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hP1 hQ1
    have h1 := Pp.eval_add_le Pq w.length
    have h2 := (Pp.add Pq).eval_add_le (P1.mul Q1) w.length
    have h3 := ((Pp.add Pq).add (P1.mul Q1)).eval_add_le (PolyBound.const 1) w.length
    have hlen : (natToBits (natOfBits (p.eval w) / natOfBits (q.eval w))).length ≤
        (p.eval w).length := by
      apply natToBits_length_le_of_lt_two_pow
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (natOfBits_lt_two_pow _)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natModB p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    let P1 := Pp.add (PolyBound.const 1)
    let Q1 := Pq.add (PolyBound.const 1)
    refine ⟨((Pp.add Pq).add (P1.mul Q1)).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have hP1 : (p.eval w).length + 1 ≤ P1.eval w.length := by
      have hle := Pp.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (p.eval w).length + 1 ≤ (Pp.add (PolyBound.const 1)).eval w.length; omega
    have hQ1 : (q.eval w).length + 1 ≤ Q1.eval w.length := by
      have hle := Pq.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (q.eval w).length + 1 ≤ (Pq.add (PolyBound.const 1)).eval w.length; omega
    have hmul : ((p.eval w).length + 1) * ((q.eval w).length + 1) ≤ (P1.mul Q1).eval w.length := by
      rw [PolyBound.eval_mul]; exact Nat.mul_le_mul hP1 hQ1
    have h1 := Pp.eval_add_le Pq w.length
    have h2 := (Pp.add Pq).eval_add_le (P1.mul Q1) w.length
    have h3 := ((Pp.add Pq).add (P1.mul Q1)).eval_add_le (PolyBound.const 1) w.length
    have hlen : (natToBits (natOfBits (p.eval w) % natOfBits (q.eval w))).length ≤
        (p.eval w).length := by
      apply natToBits_length_le_of_lt_two_pow
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (natOfBits_lt_two_pow _)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natLtB p q ihp ihq =>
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
  | natPowModB a e m iha ihe ihm =>
    obtain ⟨Pa, hPa⟩ := iha
    obtain ⟨Pe, hPe⟩ := ihe
    obtain ⟨Pm, hPm⟩ := ihm
    let E1 := Pe.add (PolyBound.const 1)
    let M1 := Pm.add (PolyBound.const 1)
    let Cterm := (E1.mul M1).mul M1
    refine ⟨(((Pa.add Pa).add (Pe.add Pm)).add Cterm).add (PolyBound.const 1), fun w => ?_⟩
    have ha := hPa w
    have he := hPe w
    have hm := hPm w
    have hE1 : (e.eval w).length + 1 ≤ E1.eval w.length := by
      have hle := Pe.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (e.eval w).length + 1 ≤ (Pe.add (PolyBound.const 1)).eval w.length; omega
    have hM1 : (m.eval w).length + 1 ≤ M1.eval w.length := by
      have hle := Pm.eval_add_le (PolyBound.const 1) w.length
      simp only [PolyBound.eval_const] at hle
      change (m.eval w).length + 1 ≤ (Pm.add (PolyBound.const 1)).eval w.length; omega
    have hct : ((e.eval w).length + 1) * ((m.eval w).length + 1) * ((m.eval w).length + 1) ≤
        Cterm.eval w.length := by
      dsimp only [Cterm]
      rw [PolyBound.eval_mul, PolyBound.eval_mul]
      exact Nat.mul_le_mul (Nat.mul_le_mul hE1 hM1) hM1
    have h1 := Pa.eval_add_le Pa w.length
    have h2 := Pe.eval_add_le Pm w.length
    have h3 := (Pa.add Pa).eval_add_le (Pe.add Pm) w.length
    have h4 := ((Pa.add Pa).add (Pe.add Pm)).eval_add_le Cterm w.length
    have h5 := (((Pa.add Pa).add (Pe.add Pm)).add Cterm).eval_add_le (PolyBound.const 1) w.length
    have hlen : (WordProg.eval (.natPowModB a e m) w).length ≤ (m.eval w).length := by
      simp only [WordProg.eval]
      split_ifs with hz
      · simp
      · apply natToBits_length_le_of_lt_two_pow
        have hpos : 0 < natOfBits (m.eval w) := Nat.pos_of_ne_zero hz
        exact Nat.lt_trans (Nat.mod_lt _ hpos) (natOfBits_lt_two_pow _)
    simp only [WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | canonBin p ihp =>
    obtain ⟨Pp, hPp⟩ := ihp
    refine ⟨(Pp.add Pp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le (PolyBound.const 1) w.length
    have hlen : (natToBits (natOfBits (p.eval w))).length ≤ (p.eval w).length :=
      natToBits_length_le_of_lt_two_pow (natOfBits_lt_two_pow _)
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | natToBitsU p ihp =>
    obtain ⟨Pp, hPp⟩ := ihp
    refine ⟨(Pp.add Pp).add (PolyBound.const 1), fun w => ?_⟩
    have hp := hPp w
    have h1 := Pp.eval_add_le Pp w.length
    have h2 := (Pp.add Pp).eval_add_le (PolyBound.const 1) w.length
    have hlen : (natToBits (p.eval w).length).length ≤ (p.eval w).length :=
      natToBits_length_le _
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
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
  | consList p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    let A := (Pp.add Pp).add Pp
    let B := (Pq.add Pq).add Pq
    refine ⟨(A.add B).add (PolyBound.const 4), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have hA1 := Pp.eval_add_le Pp w.length
    have hA2 := (Pp.add Pp).eval_add_le Pp w.length
    have hB1 := Pq.eval_add_le Pq w.length
    have hB2 := (Pq.add Pq).eval_add_le Pq w.length
    have hAB := A.eval_add_le B w.length
    have htot := (A.add B).eval_add_le (PolyBound.const 4) w.length
    have hdec := encodeWordList_decodeWordList_length_le (q.eval w)
    simp only [A, B, WordProg.eval, WordProg.cost, encodeWordList_cons_length,
      PolyBound.eval_const] at *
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
  | takeList p q ihp ihq =>
    obtain ⟨Pp, hPp⟩ := ihp
    obtain ⟨Pq, hPq⟩ := ihq
    let B := (Pq.add Pq).add Pq
    refine ⟨((Pp.add Pp).add B).add (PolyBound.const 2), fun w => ?_⟩
    have hp := hPp w
    have hq := hPq w
    have h1 := Pp.eval_add_le Pp w.length
    have hB1 := Pq.eval_add_le Pq w.length
    have hB2 := (Pq.add Pq).eval_add_le Pq w.length
    have h2 := (Pp.add Pp).eval_add_le B w.length
    have h3 := ((Pp.add Pp).add B).eval_add_le (PolyBound.const 2) w.length
    have htk := le_trans (encodeWordList_take_length_le (decodeWordList (q.eval w)) (p.eval w).length)
      (encodeWordList_decodeWordList_length_le (q.eval w))
    simp only [B, WordProg.eval, WordProg.cost, PolyBound.eval_const] at *
    exact ⟨by omega, by omega⟩
  | allList pred ih =>
    obtain ⟨Pp, hPp⟩ := ih
    let InB : PolyBound := ⟨3, 1⟩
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
        simp only [pairWord_length, InB, PolyBound.eval, pow_one]
        omega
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
    let InB : PolyBound := ⟨3, 1⟩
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
        simp only [pairWord_length, InB, PolyBound.eval, pow_one]
        omega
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
  | mapList body ih =>
    obtain ⟨Pb, hPb⟩ := ih
    let InB : PolyBound := ⟨3, 1⟩
    let CompB := Pb.comp InB
    let ElemB := ((CompB.add CompB).add CompB).add (PolyBound.const 3)
    refine ⟨PolyBound.lin.add (PolyBound.lin.mul ElemB), fun w => ?_⟩
    have hfst := fstWord_length_le w
    have hlen_xs : (decodeWordList (sndWord w)).length ≤ w.length :=
      le_trans (decodeWordList_length_le _) (sndWord_length_le w)
    have helem : ∀ x ∈ decodeWordList (sndWord w),
        (body.eval (pairWord (fstWord w) x)).length ≤ CompB.eval w.length ∧
        body.cost (pairWord (fstWord w) x) ≤ CompB.eval w.length := by
      intro x hx
      have hxlen : x.length ≤ w.length :=
        le_trans (mem_decodeWordList_length_le hx) (sndWord_length_le w)
      have hin : (pairWord (fstWord w) x).length ≤ InB.eval w.length := by
        simp only [pairWord_length, InB, PolyBound.eval, pow_one]; omega
      have hb := hPb (pairWord (fstWord w) x)
      have hmo := le_trans (Pb.mono hin) (Pb.eval_comp_le InB w.length)
      exact ⟨le_trans hb.1 hmo, le_trans hb.2 hmo⟩
    have hE1 := CompB.eval_add_le CompB w.length
    have hE2 := (CompB.add CompB).eval_add_le CompB w.length
    have hE3 := ((CompB.add CompB).add CompB).eval_add_le (PolyBound.const 3) w.length
    simp only [PolyBound.eval_const] at hE3
    have hElem_ge : 3 * CompB.eval w.length + 3 ≤ ElemB.eval w.length := by
      dsimp only [ElemB]; omega
    have hout : (encodeWordList ((decodeWordList (sndWord w)).map
        fun x => body.eval (pairWord (fstWord w) x))).length ≤
        (decodeWordList (sndWord w)).length * (2 * CompB.eval w.length + 2) + 1 := by
      have := encodeWordList_length_le_of_forall (M := CompB.eval w.length)
        (xs := (decodeWordList (sndWord w)).map fun x => body.eval (pairWord (fstWord w) x))
        (fun y hy => by
          rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
          exact (helem x hx).1)
      simpa [List.length_map] using this
    have hsum : ((decodeWordList (sndWord w)).map fun x =>
        body.cost (pairWord (fstWord w) x) +
          2 * (body.eval (pairWord (fstWord w) x)).length + 3).sum ≤
        (decodeWordList (sndWord w)).length * ElemB.eval w.length := by
      apply list_sum_map_le
      intro x hx
      have hxe := helem x hx
      omega
    have hmul : (decodeWordList (sndWord w)).length * ElemB.eval w.length ≤
        (PolyBound.lin.mul ElemB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hmul2 : (decodeWordList (sndWord w)).length * (2 * CompB.eval w.length + 2) ≤
        (PolyBound.lin.mul ElemB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hadd := PolyBound.lin.eval_add_le (PolyBound.lin.mul ElemB) w.length
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_lin] at *
    exact ⟨by omega, by omega⟩
  | mapBits pred ih =>
    obtain ⟨Pp, hPp⟩ := ih
    let InB : PolyBound := ⟨3, 1⟩
    let StepB := (Pp.comp InB).add (PolyBound.const 1)
    refine ⟨PolyBound.lin.add (PolyBound.lin.mul StepB), fun w => ?_⟩
    have hlen_xs : (decodeWordList (sndWord w)).length ≤ w.length :=
      le_trans (decodeWordList_length_le _) (sndWord_length_le w)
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
    have hmul : (decodeWordList (sndWord w)).length * StepB.eval w.length ≤
        (PolyBound.lin.mul StepB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hadd := PolyBound.lin.eval_add_le (PolyBound.lin.mul StepB) w.length
    simp only [WordProg.eval, WordProg.cost, List.length_map, PolyBound.eval_lin] at *
    exact ⟨by omega, by omega⟩
  | filterList pred ih =>
    obtain ⟨Pp, hPp⟩ := ih
    let InB : PolyBound := ⟨3, 1⟩
    let StepB := (Pp.comp InB).add (PolyBound.const 1)
    refine ⟨(PolyBound.lin.add PolyBound.lin).add (PolyBound.lin.mul StepB), fun w => ?_⟩
    have hlen_xs : (decodeWordList (sndWord w)).length ≤ w.length :=
      le_trans (decodeWordList_length_le _) (sndWord_length_le w)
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
    have hmul : (decodeWordList (sndWord w)).length * StepB.eval w.length ≤
        (PolyBound.lin.mul StepB).eval w.length := by
      rw [PolyBound.eval_mul, PolyBound.eval_lin]
      exact Nat.mul_le_mul_right _ (by omega)
    have hout : (encodeWordList ((decodeWordList (sndWord w)).filter
        fun x => wordToBool (pred.eval (pairWord (fstWord w) x)))).length ≤
        2 * w.length + 1 := by
      have h1 := encodeWordList_filter_length_le
        (fun x => wordToBool (pred.eval (pairWord (fstWord w) x))) (decodeWordList (sndWord w))
      have h2 := encodeWordList_decodeWordList_length_le (sndWord w)
      have h3 := sndWord_length_le w
      omega
    have hL2 := PolyBound.lin.eval_add_le PolyBound.lin w.length
    have hadd := (PolyBound.lin.add PolyBound.lin).eval_add_le (PolyBound.lin.mul StepB) w.length
    simp only [WordProg.eval, WordProg.cost, PolyBound.eval_lin] at *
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

/-- Evaluation of `WordProg.notB`. -/
@[simp] theorem WordProg.accepts_notB (p : WordProg) (w : Word) :
    p.notB.accepts w = !p.accepts w := by
  unfold WordProg.accepts WordProg.notB
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> rfl

/-- Boolean conjunction combinator on `WordProg`. -/
def WordProg.andB (p q : WordProg) : WordProg :=
  .ite p (.ite q (.const [true]) (.const [false])) (.const [false])

/-- Evaluation of `WordProg.andB`. -/
@[simp] theorem WordProg.accepts_andB (p q : WordProg) (w : Word) :
    (p.andB q).accepts w = (p.accepts w && q.accepts w) := by
  unfold WordProg.accepts WordProg.andB
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- Boolean disjunction combinator on `WordProg`. -/
def WordProg.orB (p q : WordProg) : WordProg :=
  .ite p (.const [true]) (.ite q (.const [true]) (.const [false]))

/-- Evaluation of `WordProg.orB`. -/
@[simp] theorem WordProg.accepts_orB (p q : WordProg) (w : Word) :
    (p.orB q).accepts w = (p.accepts w || q.accepts w) := by
  unfold WordProg.accepts WordProg.orB
  simp only [WordProg.eval]
  cases wordToBool (p.eval w) <;> cases wordToBool (q.eval w) <;> rfl

/-- Boolean implication combinator on `WordProg`. -/
def WordProg.impB (p q : WordProg) : WordProg :=
  p.notB.orB q

/-- Evaluation of `WordProg.impB`. -/
@[simp] theorem WordProg.accepts_impB (p q : WordProg) (w : Word) :
    (p.impB q).accepts w = (!p.accepts w || q.accepts w) := by
  simp [WordProg.impB]

/-- Non-strict length comparison `|p w| ≤ |q w|`. -/
def WordProg.lenLe (p q : WordProg) : WordProg :=
  (WordProg.lenLt q p).notB

/-- Evaluation of `WordProg.lenLe`. -/
@[simp] theorem WordProg.accepts_lenLe (p q : WordProg) (w : Word) :
    (p.lenLe q).accepts w = decide ((p.eval w).length ≤ (q.eval w).length) := by
  rw [WordProg.lenLe, WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
  by_cases h : (p.eval w).length ≤ (q.eval w).length
  · have hlt : ¬ (q.eval w).length < (p.eval w).length := by omega
    simp [h, hlt]
  · have hlt : (q.eval w).length < (p.eval w).length := by omega
    simp [h, hlt]

/-- Non-strict binary natural comparison `natOfBits (p w) ≤ natOfBits (q w)`. -/
def WordProg.natLeB (p q : WordProg) : WordProg :=
  (WordProg.natLtB q p).notB

/-- Evaluation of `WordProg.natLeB`. -/
@[simp] theorem WordProg.accepts_natLeB (p q : WordProg) (w : Word) :
    (p.natLeB q).accepts w = decide (natOfBits (p.eval w) ≤ natOfBits (q.eval w)) := by
  rw [WordProg.natLeB, WordProg.accepts_notB]
  simp only [WordProg.accepts, WordProg.eval, wordToBool_singleton]
  by_cases h : natOfBits (p.eval w) ≤ natOfBits (q.eval w)
  · have hlt : ¬ natOfBits (q.eval w) < natOfBits (p.eval w) := by omega
    simp [h, hlt]
  · have hlt : natOfBits (q.eval w) < natOfBits (p.eval w) := by omega
    simp [h, hlt]

/-- Computes `unary ((|w| + 1) ^ d)` as a `WordProg`. -/
def unarySuccPowProg : Nat → WordProg
  | 0 => .const [true]
  | d + 1 => .mulLen (.app (.unaryLen .id) (.const [true])) (unarySuccPowProg d)

/-- `unarySuccPowProg d` evaluates to `unary ((w.length + 1) ^ d)`. -/
@[simp] theorem unarySuccPowProg_eval (d : Nat) (w : Word) :
    (unarySuccPowProg d).eval w = unary ((w.length + 1) ^ d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [unarySuccPowProg, WordProg.eval, ih, List.length_append, unary_length,
      List.length_singleton, pow_succ]
    rw [Nat.mul_comm]

/-- Computes `unary (p.eval w.length)` for any `PolyBound` `p`. -/
def polyUnaryProg (p : PolyBound) : WordProg :=
  .mulLen (.const (unary p.coeff)) (unarySuccPowProg p.deg)

/-- `polyUnaryProg p` evaluates to `unary (p.eval w.length)`. -/
@[simp] theorem polyUnaryProg_eval (p : PolyBound) (w : Word) :
    (polyUnaryProg p).eval w = unary (p.eval w.length) := by
  simp [polyUnaryProg, WordProg.eval, PolyBound.eval]

/-! ## Section 3: Complexity Classes `FP`, `P`, `NP`, `co-NP`, `FNP`, and `TFNP` -/

/-- Polynomial-time computable word functions (`FP`). -/
def InFP (f : Word → Word) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.eval x = f x

/-- Polynomial-time decidable languages (`P`). -/
def InP (L : Lang) : Prop :=
  ∃ p : WordProg, ∀ x : Word, p.accepts x = L x

/-- Nondeterministic polynomial-time languages (`NP`). -/
def InNP (L : Lang) : Prop :=
  ∃ (pb : PolyBound) (V : WordProg), ∀ x : Word,
    L x = true ↔ ∃ y : Word, y.length ≤ pb.eval x.length ∧ V.accepts (pairWord x y) = true

/-- Co-nondeterministic polynomial-time languages (`co-NP`). -/
def InCoNP (L : Lang) : Prop :=
  InNP (complLang L)

/-- Polynomial-balanced, polynomial-time decidable binary search relations (`FNP`). -/
def InFNP (R : SearchRel) : Prop :=
  ∃ (pb : PolyBound) (V : WordProg),
    (∀ x y : Word, R x y = true → y.length ≤ pb.eval x.length) ∧
    (∀ x y : Word, V.accepts (pairWord x y) = R x y)

/-- A search relation `R` is total when every input `x` has at least one valid witness `y`. -/
def IsTotal (R : SearchRel) : Prop :=
  ∀ x : Word, ∃ y : Word, R x y = true

/-- Megiddo–Papadimitriou's Total Functional `NP` (`TFNP`): total `FNP` search relations. -/
def InTFNP (R : SearchRel) : Prop :=
  InFNP R ∧ IsTotal R

/-- A search relation `R` is solvable in `FP` when a `WordProg` produces a witness on every input. -/
def SolvableInFP (R : SearchRel) : Prop :=
  ∃ S : WordProg, ∀ x : Word, R x (S.eval x) = true

/-- Canonical decision search relation: the unique valid witness for `x` is `[L x]`. -/
def decRel (L : Lang) : SearchRel :=
  fun x y => decide (y = [L x])

/-- Double complementation on `Lang` is the identity. -/
@[simp] theorem complLang_complLang (L : Lang) : complLang (complLang L) = L := by
  funext x; simp [complLang]

/-- `L ∈ InCoNP` iff `complLang L ∈ InNP`. -/
theorem inCoNP_iff_inNP_compl (L : Lang) : InCoNP L ↔ InNP (complLang L) := Iff.rfl

/-- `L ∈ InNP` iff `complLang L ∈ InCoNP`. -/
theorem inNP_iff_inCoNP_compl (L : Lang) : InNP L ↔ InCoNP (complLang L) := by
  simp [InCoNP]

/-- Explicit witness-length bound characterization of `InTFNP`. -/
theorem inTFNP_exists_bounded_witness {R : SearchRel} (hR : InTFNP R) :
    ∃ pb : PolyBound, ∀ x : Word, ∃ y : Word, y.length ≤ pb.eval x.length ∧ R x y = true := by
  obtain ⟨⟨pb, _, hbal, _⟩, htot⟩ := hR
  refine ⟨pb, fun x => ?_⟩
  obtain ⟨y, hy⟩ := htot x
  exact ⟨y, hbal x y hy, hy⟩

/-- Every `P` language is closed under complementation. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  obtain ⟨p, hp⟩ := hL
  refine ⟨p.notB, fun x => ?_⟩
  simp [complLang, hp]

/-- Every `P` language lies in `NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  obtain ⟨p, hp⟩ := hL
  refine ⟨PolyBound.const 0, .comp p .fst, fun x => ?_⟩
  simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord]
  constructor
  · intro hx
    exact ⟨[], by simp, by simpa [WordProg.accepts] using (hp x).trans hx⟩
  · rintro ⟨_, _, hv⟩
    have hpx := hp x
    unfold WordProg.accepts at hpx
    rw [← hpx, hv]

/-- Every `P` language lies in `NP ∩ co-NP`. -/
theorem inP_subset_inNP_and_inCoNP {L : Lang} (hL : InP L) : InNP L ∧ InCoNP L :=
  ⟨inP_subset_inNP hL, inP_subset_inNP (inP_compl hL)⟩

/-- `decRel L` is always total (`y = [L x]` is a valid witness). -/
theorem decRel_isTotal (L : Lang) : IsTotal (decRel L) :=
  fun x => ⟨[L x], by simp [decRel]⟩

/-- For any `L ∈ P`, `decRel L` lies in `FNP`, `TFNP`, and is solvable in `FP`. -/
theorem decRel_of_inP {L : Lang} (hL : InP L) :
    InFNP (decRel L) ∧ InTFNP (decRel L) ∧ SolvableInFP (decRel L) := by
  obtain ⟨p, hp⟩ := hL
  have hFNP : InFNP (decRel L) := by
    refine ⟨PolyBound.const 1, .eqW .snd (.ite (.comp p .fst) (.const [true]) (.const [false])), ?_, ?_⟩
    · intro x y hy
      simp only [decRel, decide_eq_true_eq] at hy
      subst hy; simp
    · intro x y
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, decRel]
      have hpx : wordToBool (p.eval x) = L x := hp x
      rw [hpx]
      cases L x <;> rfl
  refine ⟨hFNP, ⟨hFNP, decRel_isTotal L⟩, ?_⟩
  refine ⟨.ite p (.const [true]) (.const [false]), fun x => ?_⟩
  unfold decRel
  rw [decide_eq_true_eq]
  simp only [WordProg.eval]
  have hpx : wordToBool (p.eval x) = L x := hp x
  rw [hpx]
  cases L x <;> rfl

/-- If `decRel L` is solvable in `FP`, then `L ∈ P`. -/
theorem inP_of_solvableInFP_decRel {L : Lang} (h : SolvableInFP (decRel L)) : InP L := by
  obtain ⟨S, hS⟩ := h
  refine ⟨S, fun x => ?_⟩
  have hx := hS x
  simp only [decRel, decide_eq_true_eq] at hx
  simp [WordProg.accepts, hx]

/-! ## Section 4: Polynomial-Time Search Reductions (`SearchRed`) and Turing Search Reductions -/

/-- Polynomial-time many-one (Karp) reduction between decision languages. -/
def ReducesM (L₁ L₂ : Lang) : Prop :=
  ∃ f : WordProg, ∀ x : Word, L₁ x = L₂ (f.eval x)

/-- Reflexivity of `ReducesM`. -/
theorem ReducesM.refl (L : Lang) : ReducesM L L :=
  ⟨.id, fun _ => rfl⟩

/-- Transitivity of `ReducesM`. -/
theorem ReducesM.trans {L₁ L₂ L₃ : Lang} (h₁ : ReducesM L₁ L₂) (h₂ : ReducesM L₂ L₃) :
    ReducesM L₁ L₃ := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  exact ⟨.comp g f, fun x => by rw [hf x, hg (f.eval x)]; rfl⟩

/-- `ReducesM` preserves `InP` downward. -/
theorem ReducesM.inP {L₁ L₂ : Lang} (hr : ReducesM L₁ L₂) (h₂ : InP L₂) : InP L₁ := by
  obtain ⟨f, hf⟩ := hr
  obtain ⟨p, hp⟩ := h₂
  exact ⟨.comp p f, fun x => by simp [WordProg.accepts, WordProg.eval, hf, ← hp]⟩

/-- `ReducesM` preserves `InNP` downward. -/
theorem ReducesM.inNP {L₁ L₂ : Lang} (hr : ReducesM L₁ L₂) (h₂ : InNP L₂) : InNP L₁ := by
  obtain ⟨f, hf⟩ := hr
  obtain ⟨pb₂, V₂, hV₂⟩ := h₂
  obtain ⟨pf, hpf⟩ := f.exists_clock
  let V₁ : WordProg :=
    (WordProg.lenLe .snd (.comp (polyUnaryProg pb₂) (.comp f .fst))).andB
      (.comp V₂ (.pair (.comp f .fst) .snd))
  refine ⟨pb₂.comp pf, V₁, fun x => ?_⟩
  rw [hf x, hV₂ (f.eval x)]
  constructor
  · rintro ⟨y, hylen, hv⟩
    refine ⟨y, le_trans hylen (le_trans (pb₂.mono (hpf x).1) (pb₂.eval_comp_le pf x.length)), ?_⟩
    dsimp only [V₁]
    rw [WordProg.accepts_andB, WordProg.accepts_lenLe]
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      polyUnaryProg_eval, unary_length, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hylen, hv⟩
  · rintro ⟨y, _, hv⟩
    dsimp only [V₁] at hv
    rw [WordProg.accepts_andB, WordProg.accepts_lenLe] at hv
    simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
      polyUnaryProg_eval, unary_length, Bool.and_eq_true, decide_eq_true_eq] at hv
    exact ⟨y, hv.1, hv.2⟩

/-- `ReducesM` preserves `InCoNP` downward. -/
theorem ReducesM.inCoNP {L₁ L₂ : Lang} (hr : ReducesM L₁ L₂) (h₂ : InCoNP L₂) : InCoNP L₁ := by
  obtain ⟨f, hf⟩ := hr
  have hrC : ReducesM (complLang L₁) (complLang L₂) :=
    ⟨f, fun x => by simp [complLang, hf x]⟩
  exact hrC.inNP h₂

/-- Polynomial-time Levin-style many-one search reduction (`SearchRed R₁ R₂`):
`(f, g) ∈ FP × FP` mapping instances `x ↦ f(x)` and pulling back any valid `R₂`-witness `y`
to a valid `R₁`-witness `g(x, y)`. -/
def SearchRed (R₁ R₂ : SearchRel) : Prop :=
  ∃ f g : WordProg, ∀ x y : Word, R₂ (f.eval x) y = true → R₁ x (g.eval (pairWord x y)) = true

/-- Reflexivity of `SearchRed`. -/
theorem SearchRed.refl (R : SearchRel) : SearchRed R R :=
  ⟨.id, .snd, fun _ _ h => by simpa [WordProg.eval] using h⟩

/-- Transitivity of `SearchRed`. -/
theorem SearchRed.trans {R₁ R₂ R₃ : SearchRel} (h₁ : SearchRed R₁ R₂) (h₂ : SearchRed R₂ R₃) :
    SearchRed R₁ R₃ := by
  obtain ⟨f₁, g₁, hfg₁⟩ := h₁
  obtain ⟨f₂, g₂, hfg₂⟩ := h₂
  refine ⟨.comp f₂ f₁, .comp g₁ (.pair .fst (.comp g₂ (.pair (.comp f₁ .fst) .snd))), fun x z hz => ?_⟩
  simp only [WordProg.eval, fstWord_pairWord, sndWord_pairWord] at hz ⊢
  exact hfg₁ x _ (hfg₂ (f₁.eval x) z hz)

/-- Downward closure of `SolvableInFP` under `SearchRed`. -/
theorem SearchRed.solvableInFP {R₁ R₂ : SearchRel} (hr : SearchRed R₁ R₂)
    (h₂ : SolvableInFP R₂) : SolvableInFP R₁ := by
  obtain ⟨f, g, hfg⟩ := hr
  obtain ⟨S, hS⟩ := h₂
  refine ⟨.comp g (.pair .id (.comp S f)), fun x => ?_⟩
  simp only [WordProg.eval]
  exact hfg x (S.eval (f.eval x)) (hS (f.eval x))

/-- Downward closure of totality under `SearchRed`. -/
theorem SearchRed.isTotal {R₁ R₂ : SearchRel} (hr : SearchRed R₁ R₂)
    (h₂ : IsTotal R₂) : IsTotal R₁ := by
  obtain ⟨f, g, hfg⟩ := hr
  intro x
  obtain ⟨y, hy⟩ := h₂ (f.eval x)
  exact ⟨g.eval (pairWord x y), hfg x y hy⟩

/-- **Downward Closure of `TFNP` Under `SearchRed`:**
Every `FNP` problem search-reducible to a total `TFNP` problem is itself in `TFNP`. -/
theorem SearchRed.inTFNP {R₁ R₂ : SearchRel} (hFNP : InFNP R₁) (hr : SearchRed R₁ R₂)
    (h₂ : InTFNP R₂) : InTFNP R₁ :=
  ⟨hFNP, hr.isTotal h₂.2⟩

/-- Every Karp reduction `ReducesM L₁ L₂` induces a `SearchRed` between `decRel L₁` and `decRel L₂`. -/
theorem ReducesM.toSearchRed_decRel {L₁ L₂ : Lang} (hr : ReducesM L₁ L₂) :
    SearchRed (decRel L₁) (decRel L₂) := by
  obtain ⟨f, hf⟩ := hr
  refine ⟨f, .snd, fun x y hy => ?_⟩
  simp only [decRel, decide_eq_true_eq, WordProg.eval, sndWord_pairWord] at hy ⊢
  rw [hf x, hy]

/-- Deterministic polynomial-time adaptive oracle machine making up to `|roundsProg(x)|`
adaptive queries to a search oracle `O : Word → Word`. -/
structure OracleWordProg where
  -- Computes the initial state from input `x`.
  initProg : WordProg
  -- Unary length of `roundsProg.eval x` bounds the number of adaptive oracle rounds.
  roundsProg : WordProg
  -- Unary length of `stateClamp.eval x` clamps the machine state bit-length at every step.
  stateClamp : WordProg
  -- Given `pairWord x s`, accepts iff the machine has already halted in state `s`.
  isHaltProg : WordProg
  -- Given `pairWord x s`, computes the oracle query `q` issued from active state `s`.
  queryProg : WordProg
  -- Given `pairWord x (pairWord s y)`, computes the next state from state `s` and oracle answer `y`.
  transProg : WordProg
  -- Given `pairWord x s`, extracts the final output word from the terminal state `s`.
  outProg : WordProg
  deriving DecidableEq, Repr

/-- Executes `k` adaptive rounds of `M` with oracle `O` on input `x`, returning the state after `k` rounds. -/
def OracleWordProg.runState (M : OracleWordProg) (O : Word → Word) (x : Word) : Nat → Word
  | 0 => (M.initProg.eval x).take (M.stateClamp.eval x).length
  | k + 1 =>
    let s := M.runState O x k
    if M.isHaltProg.accepts (pairWord x s) then
      s
    else
      let q := M.queryProg.eval (pairWord x s)
      let y := O q
      (M.transProg.eval (pairWord x (pairWord s y))).take (M.stateClamp.eval x).length

/-- State bit-length invariant: `runState` never exceeds `(M.stateClamp.eval x).length`. -/
theorem OracleWordProg.runState_length_le (M : OracleWordProg) (O : Word → Word) (x : Word) :
    ∀ k : Nat, (M.runState O x k).length ≤ (M.stateClamp.eval x).length
  | 0 => by simp [OracleWordProg.runState]
  | k + 1 => by
    simp only [OracleWordProg.runState]
    split_ifs
    · exact M.runState_length_le O x k
    · simp

/-- Output of oracle machine `M` with oracle `O` on input `x`. -/
def OracleWordProg.eval (M : OracleWordProg) (O : Word → Word) (x : Word) : Word :=
  M.outProg.eval (pairWord x (M.runState O x (M.roundsProg.eval x).length))

/-- Single-step `WordProg` used by `OracleWordProg.inline` to advance state under a concrete solver `S`. -/
def OracleWordProg.inlineStep (M : OracleWordProg) (S : WordProg) : WordProg :=
  let xP : WordProg := .fst
  let sP : WordProg := .comp .snd .snd
  let xsP : WordProg := .pair xP sP
  let qP : WordProg := .comp M.queryProg xsP
  let yP : WordProg := .comp S qP
  .ite (.comp M.isHaltProg xsP) sP (.comp M.transProg (.pair xP (.pair sP yP)))

/-- Compiles `M` with a concrete `WordProg` oracle implementation `S` into a single non-oracle `WordProg`. -/
def OracleWordProg.inline (M : OracleWordProg) (S : WordProg) : WordProg :=
  .comp M.outProg (.pair .id (.iterUp M.roundsProg M.stateClamp M.initProg (M.inlineStep S)))

/-- Exact state correspondence between `OracleWordProg.runState M S.eval` and the inlined `iterUpEval`. -/
theorem OracleWordProg.inline_state_eq (M : OracleWordProg) (S : WordProg) (x : Word) (k : Nat) :
    iterUpEval (M.inlineStep S).eval x (M.stateClamp.eval x).length k (M.initProg.eval x) =
      M.runState S.eval x k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iterUpEval, ih, OracleWordProg.runState]
    unfold OracleWordProg.inlineStep
    simp only [WordProg.eval, WordProg.accepts, fstWord_pairWord, sndWord_pairWord]
    by_cases h : wordToBool (M.isHaltProg.eval (pairWord x (M.runState S.eval x k))) = true
    · simp only [h, ↓reduceIte]
      exact List.take_of_length_le (M.runState_length_le S.eval x k)
    · simp only [eq_false h, ↓reduceIte]

/-- Exact evaluation equivalence: `(M.inline S).eval x = M.eval S.eval x`. -/
theorem OracleWordProg.inline_eval (M : OracleWordProg) (S : WordProg) (x : Word) :
    (M.inline S).eval x = M.eval S.eval x := by
  unfold OracleWordProg.inline OracleWordProg.eval
  simp only [WordProg.eval]
  rw [M.inline_state_eq S x (M.roundsProg.eval x).length]

/-- A functional oracle `O : Word → Word` realizes a total search relation `R` when every query
returns a valid `R`-witness. -/
def Realizes (O : Word → Word) (R : SearchRel) : Prop :=
  ∀ q : Word, R q (O q) = true

/-- **Polynomial-Time Adaptive Turing Search Reduction (`TuringSearchRed R₁ R₂`):**
A deterministic polynomial-time oracle machine `M` that outputs a valid `R₁`-witness on every
input `x` under EVERY functional oracle realization `O` of `R₂`. -/
def TuringSearchRed (R₁ R₂ : SearchRel) : Prop :=
  ∃ M : OracleWordProg, ∀ O : Word → Word, Realizes O R₂ → ∀ x : Word, R₁ x (M.eval O x) = true

/-- Downward closure of `SolvableInFP` under adaptive Turing search reductions. -/
theorem TuringSearchRed.solvableInFP {R₁ R₂ : SearchRel} (hr : TuringSearchRed R₁ R₂)
    (h₂ : SolvableInFP R₂) : SolvableInFP R₁ := by
  obtain ⟨M, hM⟩ := hr
  obtain ⟨S, hS⟩ := h₂
  refine ⟨M.inline S, fun x => ?_⟩
  rw [M.inline_eval S x]
  exact hM S.eval hS x

/-- Every Levin-style `SearchRed R₁ R₂` to an `FNP` relation `R₂` is a 1-query
`TuringSearchRed R₁ R₂`. -/
theorem SearchRed.toTuringSearchRed {R₁ R₂ : SearchRel} (hR₂ : InFNP R₂) (hr : SearchRed R₁ R₂) :
    TuringSearchRed R₁ R₂ := by
  obtain ⟨pb₂, _, hbal₂, _⟩ := hR₂
  obtain ⟨f, g, hfg⟩ := hr
  let M : OracleWordProg :=
    { initProg := .const []
      roundsProg := .const [true]
      stateClamp := .comp (polyUnaryProg pb₂) f
      isHaltProg := .const [false]
      queryProg := .comp f .fst
      transProg := .comp .snd .snd
      outProg := g }
  refine ⟨M, fun O hO x => ?_⟩
  have hq : R₂ (f.eval x) (O (f.eval x)) = true := hO (f.eval x)
  have hlen : (O (f.eval x)).length ≤ pb₂.eval (f.eval x).length := hbal₂ _ _ hq
  have hst : M.runState O x 1 = O (f.eval x) := by
    simp only [OracleWordProg.runState, M, WordProg.accepts, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
      polyUnaryProg_eval, unary_length]
    exact List.take_of_length_le hlen
  have hev : M.eval O x = g.eval (pairWord x (O (f.eval x))) := by
    unfold OracleWordProg.eval
    have hr1 : (M.roundsProg.eval x).length = 1 := rfl
    rw [hr1, hst]
  rw [hev]
  exact hfg x (O (f.eval x)) hq

/-- Reflexivity of `TuringSearchRed` on any `FNP` relation. -/
theorem TuringSearchRed.refl {R : SearchRel} (hR : InFNP R) : TuringSearchRed R R :=
  (SearchRed.refl R).toTuringSearchRed hR

/-- Unconditional 1-query `SearchRed (decRel L) R → TuringSearchRed (decRel L) R`
(requiring no witness-length bound on `R`, since `decRel L` outputs a single bit). -/
theorem SearchRed.toTuringSearchRed_decRel {L : Lang} {R : SearchRel}
    (hr : SearchRed (decRel L) R) : TuringSearchRed (decRel L) R := by
  obtain ⟨f, g, hfg⟩ := hr
  let M : OracleWordProg :=
    { initProg := .const []
      roundsProg := .const [true]
      stateClamp := .const [true]
      isHaltProg := .const [false]
      queryProg := .comp f .fst
      transProg := .comp g (.pair .fst (.comp .snd .snd))
      outProg := .snd }
  refine ⟨M, fun O hO x => ?_⟩
  have hq : R (f.eval x) (O (f.eval x)) = true := hO (f.eval x)
  have hg : g.eval (pairWord x (O (f.eval x))) = [L x] := by
    have h := hfg x (O (f.eval x)) hq
    simpa [decRel] using h
  have hst : M.runState O x 1 = [L x] := by
    simp only [OracleWordProg.runState, M, WordProg.accepts, WordProg.eval,
      fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, Bool.false_eq_true, ↓reduceIte,
      hg, List.length_singleton, List.take_succ_cons, List.take_zero]
  have hev : M.eval O x = [L x] := by
    unfold OracleWordProg.eval
    have hr1 : (M.roundsProg.eval x).length = 1 := rfl
    rw [hr1, hst]
    simp [M, WordProg.eval]
  rw [hev]
  simp [decRel]

/-- Precomposing a `TuringSearchRed (decRel L₂) R` with a Karp reduction `ReducesM L₁ L₂`
yields `TuringSearchRed (decRel L₁) R`. -/
theorem TuringSearchRed.precomp_reducesM {L₁ L₂ : Lang} {R : SearchRel}
    (hm : ReducesM L₁ L₂) (ht : TuringSearchRed (decRel L₂) R) :
    TuringSearchRed (decRel L₁) R := by
  obtain ⟨f, hf⟩ := hm
  obtain ⟨M, hM⟩ := ht
  let M' : OracleWordProg :=
    { initProg := .comp M.initProg f
      roundsProg := .comp M.roundsProg f
      stateClamp := .comp M.stateClamp f
      isHaltProg := .comp M.isHaltProg (.pair (.comp f .fst) .snd)
      queryProg := .comp M.queryProg (.pair (.comp f .fst) .snd)
      transProg := .comp M.transProg (.pair (.comp f .fst) .snd)
      outProg := .comp M.outProg (.pair (.comp f .fst) .snd) }
  have hstate : ∀ (O : Word → Word) (x : Word) (k : Nat),
      M'.runState O x k = M.runState O (f.eval x) k := by
    intro O x k
    induction k with
    | zero => simp [OracleWordProg.runState, M', WordProg.eval]
    | succ k ih =>
      rw [OracleWordProg.runState, OracleWordProg.runState, ih]
      dsimp only [M']
      simp only [WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord]
      by_cases h : wordToBool (M.isHaltProg.eval (pairWord (f.eval x) (M.runState O (f.eval x) k))) = true
      · simp only [h, ↓reduceIte]
      · simp only [eq_false h, ↓reduceIte]
  refine ⟨M', fun O hO x => ?_⟩
  have hev : M'.eval O x = M.eval O (f.eval x) := by
    unfold OracleWordProg.eval
    simp only [M', WordProg.eval, fstWord_pairWord, sndWord_pairWord]
    rw [hstate O x (M.roundsProg.eval (f.eval x)).length]
  rw [hev]
  have h2 := hM O hO (f.eval x)
  simp only [decRel, decide_eq_true_eq] at h2 ⊢
  rw [hf x, h2]

/-! ## Section 5: Canonical `NP ∩ co-NP` Embedding Into `TFNP` and `P = NP` Collapses -/

/-- Canonical `NP ∩ co-NP` total witness search relation built from polynomial-bounded `NP` and
`co-NP` verifiers `Vpos` (bound `pbPos`) and `Vneg` (bound `pbNeg`):
a witness `y = pairWord [b] w` certifies `L(x) = true` when `b = true` and `Vpos(x, w)` accepts
with `|w| ≤ pbPos(|x|)`, or certifies `L(x) = false` when `b = false` and `Vneg(x, w)` accepts
with `|w| ≤ pbNeg(|x|)`. -/
def npInterCoNPWitnessRel (pbPos pbNeg : PolyBound) (Vpos Vneg : WordProg) : SearchRel :=
  fun x y =>
    let bWord := fstWord y
    let w := sndWord y
    decide (y = pairWord bWord w) &&
    ((decide (bWord = [true]) && decide (w.length ≤ pbPos.eval x.length) &&
        Vpos.accepts (pairWord x w)) ||
     (decide (bWord = [false]) && decide (w.length ≤ pbNeg.eval x.length) &&
        Vneg.accepts (pairWord x w)))

/-- **Megiddo–Papadimitriou `NP ∩ co-NP` Embedding Into `TFNP` (`mp91_np_inter_conp_embeds_in_tfnp`):**
Every language `L ∈ NP ∩ co-NP` admits an explicit total search relation `R` in `TFNP` whose
witnesses carry `L(x)` in their leading bit (`fstWord y = [L x]`), so solving `R` in `FP`
immediately decides `L` in `P`. -/
theorem mp91_np_inter_conp_embeds_in_tfnp {L : Lang} (hNP : InNP L) (hCoNP : InCoNP L) :
    ∃ R : SearchRel,
      InTFNP R ∧
      (∀ x y : Word, R x y = true → fstWord y = [L x]) ∧
      (SolvableInFP R → InP L) := by
  obtain ⟨pbPos, Vpos, hPos⟩ := hNP
  obtain ⟨pbNeg, Vneg, hNeg⟩ := hCoNP
  let R := npInterCoNPWitnessRel pbPos pbNeg Vpos Vneg
  let bP : WordProg := .comp .fst .snd
  let wP : WordProg := .comp .snd .snd
  let xP : WordProg := .fst
  let fmtOk : WordProg := .eqW .snd (.pair bP wP)
  let posBranch : WordProg :=
    ((WordProg.eqW bP (.const [true])).andB
      (wP.lenLe (.comp (polyUnaryProg pbPos) xP))).andB
      (.comp Vpos (.pair xP wP))
  let negBranch : WordProg :=
    ((WordProg.eqW bP (.const [false])).andB
      (wP.lenLe (.comp (polyUnaryProg pbNeg) xP))).andB
      (.comp Vneg (.pair xP wP))
  let V : WordProg := fmtOk.andB (posBranch.orB negBranch)
  have hFNP : InFNP R := by
    refine ⟨(pbPos.add pbNeg).add (PolyBound.const 3), V, ?_, ?_⟩
    · intro x y hy
      simp only [R, npInterCoNPWitnessRel, Bool.and_eq_true, Bool.or_eq_true,
        decide_eq_true_eq] at hy
      obtain ⟨hy_eq, hbranch⟩ := hy
      have hadd := pbPos.eval_add_le pbNeg x.length
      have hadd2 := (pbPos.add pbNeg).eval_add_le (PolyBound.const 3) x.length
      simp only [PolyBound.eval_const] at hadd2
      rcases hbranch with ⟨⟨hb, hwlen⟩, _⟩ | ⟨⟨hb, hwlen⟩, _⟩
      · rw [hy_eq, pairWord_length, hb, List.length_singleton]; omega
      · rw [hy_eq, pairWord_length, hb, List.length_singleton]; omega
    · intro x y
      dsimp only [V, fmtOk, posBranch, negBranch]
      rw [WordProg.accepts_andB, WordProg.accepts_orB, WordProg.accepts_andB,
        WordProg.accepts_andB, WordProg.accepts_andB, WordProg.accepts_andB,
        WordProg.accepts_lenLe, WordProg.accepts_lenLe]
      simp only [bP, wP, xP, R, npInterCoNPWitnessRel,
        WordProg.accepts, WordProg.eval, fstWord_pairWord, sndWord_pairWord,
        wordToBool_singleton, polyUnaryProg_eval, unary_length]
  have hTot : IsTotal R := by
    intro x
    cases hLx : L x with
    | true =>
      obtain ⟨w, hwlen, hvw⟩ := (hPos x).mp hLx
      refine ⟨pairWord [true] w, ?_⟩
      simp [R, npInterCoNPWitnessRel, hwlen, hvw]
    | false =>
      have hcx : complLang L x = true := by simp [complLang, hLx]
      obtain ⟨w, hwlen, hvw⟩ := (hNeg x).mp hcx
      refine ⟨pairWord [false] w, ?_⟩
      simp [R, npInterCoNPWitnessRel, hwlen, hvw]
  have hBit : ∀ x y : Word, R x y = true → fstWord y = [L x] := by
    intro x y hy
    simp only [R, npInterCoNPWitnessRel, Bool.and_eq_true, Bool.or_eq_true,
      decide_eq_true_eq] at hy
    rcases hy.2 with ⟨⟨hb, hwlen⟩, hvw⟩ | ⟨⟨hb, hwlen⟩, hvw⟩
    · have hLx : L x = true := (hPos x).mpr ⟨sndWord y, hwlen, hvw⟩
      rw [hb, hLx]
    · have hcx : complLang L x = true := (hNeg x).mpr ⟨sndWord y, hwlen, hvw⟩
      have hLx : L x = false := by
        simp only [complLang, Bool.not_eq_true'] at hcx
        exact hcx
      rw [hb, hLx]
  refine ⟨R, ⟨hFNP, hTot⟩, hBit, fun hSolv => ?_⟩
  obtain ⟨S, hS⟩ := hSolv
  refine ⟨.comp .fst S, fun x => ?_⟩
  have hrx := hBit x (S.eval x) (hS x)
  simp [WordProg.accepts, WordProg.eval, hrx]

/-- **Consequence 1 (`mp91_tfnp_eq_fp_implies_p_eq_np_inter_conp`):**
If every `TFNP` search problem is solvable in `FP`, then `P = NP ∩ co-NP`. -/
theorem mp91_tfnp_eq_fp_implies_p_eq_np_inter_conp
    (hCollapse : ∀ R : SearchRel, InTFNP R → SolvableInFP R) :
    ∀ L : Lang, (InNP L ∧ InCoNP L) → InP L := by
  intro L ⟨hNP, hCoNP⟩
  obtain ⟨R, hTFNP, _, hToP⟩ := mp91_np_inter_conp_embeds_in_tfnp hNP hCoNP
  exact hToP (hCollapse R hTFNP)

/-- **Contrapositive (`mp91_p_ne_np_inter_conp_implies_fp_ne_tfnp`):**
If `P ≠ NP ∩ co-NP`, then `FP ⊊ TFNP` (some `TFNP` relation is not solvable in `FP`). -/
theorem mp91_p_ne_np_inter_conp_implies_fp_ne_tfnp
    (hSep : ∃ L : Lang, InNP L ∧ InCoNP L ∧ ¬ InP L) :
    ∃ R : SearchRel, InTFNP R ∧ ¬ SolvableInFP R := by
  obtain ⟨L, hNP, hCoNP, hNotP⟩ := hSep
  obtain ⟨R, hTFNP, _, hToP⟩ := mp91_np_inter_conp_embeds_in_tfnp hNP hCoNP
  exact ⟨R, hTFNP, fun hS => hNotP (hToP hS)⟩

/-- Helper prefix-existence language for self-reduction of any `FNP` relation `R`:
`prefixSearchLang R (pairWord x pref)` holds iff `pref` extends to some valid `R`-witness for `x`. -/
noncomputable def prefixSearchLang (R : SearchRel) : Lang :=
  fun z =>
    letI := Classical.dec (∃ suff : Word, R (fstWord z) (sndWord z ++ suff) = true)
    decide (∃ suff : Word, R (fstWord z) (sndWord z ++ suff) = true)

/-- For any `R ∈ FNP`, its prefix-extension decision language lies in `NP`. -/
theorem prefixSearchLang_inNP {R : SearchRel} (hR : InFNP R) :
    InNP (prefixSearchLang R) := by
  obtain ⟨pb, V, hbal, hV⟩ := hR
  let Vpref : WordProg :=
    .comp V (.pair (.comp .fst .fst) (.app (.comp .snd .fst) .snd))
  refine ⟨pb, Vpref, fun z => ?_⟩
  unfold prefixSearchLang
  simp only [decide_eq_true_eq, Vpref, WordProg.accepts, WordProg.eval,
    fstWord_pairWord, sndWord_pairWord]
  constructor
  · rintro ⟨suff, hsuff⟩
    have hlen_all : (sndWord z ++ suff).length ≤ pb.eval (fstWord z).length :=
      hbal _ _ hsuff
    have hlen_suff : suff.length ≤ pb.eval z.length := by
      have h1 : suff.length ≤ (sndWord z ++ suff).length := by simp
      have h2 := pb.mono (fstWord_length_le z)
      omega
    refine ⟨suff, hlen_suff, ?_⟩
    have hv := hV (fstWord z) (sndWord z ++ suff)
    unfold WordProg.accepts at hv
    rw [hv, hsuff]
  · rintro ⟨suff, _, hv⟩
    have hv' := hV (fstWord z) (sndWord z ++ suff)
    unfold WordProg.accepts at hv'
    rw [hv'] at hv
    exact ⟨suff, hv⟩

/-- **Prefix-Search Self-Reduction (`mp91_p_eq_np_implies_fnp_eq_fp`):**
If `P = NP`, then every `FNP` relation admits a polynomial-time search algorithm finding a valid
witness on every instance that has one. -/
theorem mp91_p_eq_np_implies_fnp_eq_fp (hPeqNP : ∀ L : Lang, InNP L → InP L)
    {R : SearchRel} (hR : InFNP R) :
    ∃ S : WordProg, ∀ x : Word, (∃ y : Word, R x y = true) → R x (S.eval x) = true := by
  obtain ⟨pb, V, hbal, hV⟩ := hR
  obtain ⟨D, hD⟩ := hPeqNP (prefixSearchLang R) (prefixSearchLang_inNP ⟨pb, V, hbal, hV⟩)
  have hD_iff : ∀ x pref : Word,
      D.accepts (pairWord x pref) = true ↔ ∃ suff : Word, R x (pref ++ suff) = true := by
    intro x pref
    rw [hD (pairWord x pref)]
    unfold prefixSearchLang
    simp only [fstWord_pairWord, sndWord_pairWord, decide_eq_true_eq]
  -- Step function: given `pairWord x (pairWord (unary k) pref)`, if `V(x, pref)` already accepts
  -- keep `pref`; else if `pref ++ [false]` extends to a witness append `false`; else append `true`.
  let xP : WordProg := .fst
  let prefP : WordProg := .comp .snd .snd
  let doneP : WordProg := .comp V (.pair xP prefP)
  let extFalseP : WordProg := .comp D (.pair xP (.app prefP (.const [false])))
  let stepP : WordProg :=
    .ite doneP prefP
      (.ite extFalseP (.app prefP (.const [false])) (.app prefP (.const [true])))
  let S : WordProg := .iterUp (polyUnaryProg pb) (polyUnaryProg pb) (.const []) stepP
  refine ⟨S, fun x hex => ?_⟩
  have hinv : ∀ k : Nat, k ≤ pb.eval x.length →
      let pref := iterUpEval stepP.eval x (pb.eval x.length) k []
      (R x pref = true) ∨
        (pref.length = k ∧ ∃ suff : Word, R x (pref ++ suff) = true) := by
    intro k hk
    induction k with
    | zero =>
      dsimp only [iterUpEval]
      right
      refine ⟨by simp, ?_⟩
      obtain ⟨y, hy⟩ := hex
      exact ⟨y, by simpa using hy⟩
    | succ k ih =>
      have hk_le : k ≤ pb.eval x.length := by omega
      have hprev := ih hk_le
      set pref := iterUpEval stepP.eval x (pb.eval x.length) k []
      have hpref_len : pref.length ≤ pb.eval x.length :=
        iterUpEval_length_le stepP.eval x (pb.eval x.length) k []
      have hstep_eq :
          iterUpEval stepP.eval x (pb.eval x.length) (k + 1) [] =
            (stepP.eval (pairWord x (pairWord (unary k) pref))).take (pb.eval x.length) := rfl
      rw [hstep_eq]
      have hdone : doneP.accepts (pairWord x (pairWord (unary k) pref)) = R x pref := by
        simp only [doneP, xP, prefP, WordProg.accepts, WordProg.eval,
          fstWord_pairWord, sndWord_pairWord]
        exact hV x pref
      rcases hprev with hRpref | ⟨hplen, suff, hsuff⟩
      · left
        have htake : pref.take (pb.eval x.length) = pref := List.take_of_length_le hpref_len
        have hev : stepP.eval (pairWord x (pairWord (unary k) pref)) = pref := by
          unfold stepP
          simp only [WordProg.eval]
          change (if doneP.accepts (pairWord x (pairWord (unary k) pref)) then _ else _) = _
          rw [hdone, hRpref]
          simp [prefP, WordProg.eval]
        rw [hev, htake]
        exact hRpref
      · by_cases hcur : R x pref = true
        · left
          have htake : pref.take (pb.eval x.length) = pref := List.take_of_length_le hpref_len
          have hev : stepP.eval (pairWord x (pairWord (unary k) pref)) = pref := by
            unfold stepP
            simp only [WordProg.eval]
            change (if doneP.accepts (pairWord x (pairWord (unary k) pref)) then _ else _) = _
            rw [hdone, hcur]
            simp [prefP, WordProg.eval]
          rw [hev, htake]
          exact hcur
        · have hcurF : R x pref = false := Bool.eq_false_iff.mpr hcur
          cases suff with
          | nil =>
            simp only [List.append_nil] at hsuff
            exact absurd hsuff hcur
          | cons b rest =>
            have hnext_len : (pref ++ [false]).length ≤ pb.eval x.length := by
              simp only [List.length_append, List.length_singleton]; omega
            have hnext_lenT : (pref ++ [true]).length ≤ pb.eval x.length := by
              simp only [List.length_append, List.length_singleton]; omega
            by_cases hext : D.accepts (pairWord x (pref ++ [false])) = true
            · right
              have hev : stepP.eval (pairWord x (pairWord (unary k) pref)) = pref ++ [false] := by
                unfold stepP
                simp only [WordProg.eval]
                change (if doneP.accepts (pairWord x (pairWord (unary k) pref)) then _ else
                  if extFalseP.accepts (pairWord x (pairWord (unary k) pref)) then _ else _) = _
                have hext' : extFalseP.accepts (pairWord x (pairWord (unary k) pref)) = true := by
                  simpa [extFalseP, xP, prefP, WordProg.accepts, WordProg.eval] using hext
                rw [hdone, hcurF, hext']
                simp [prefP, WordProg.eval]
              rw [hev, List.take_of_length_le hnext_len]
              exact ⟨by simp [hplen], (hD_iff x (pref ++ [false])).mp hext⟩
            · right
              have hextF : D.accepts (pairWord x (pref ++ [false])) = false :=
                Bool.eq_false_iff.mpr hext
              have hb_true : b = true := by
                cases b with
                | true => rfl
                | false =>
                  have hcan : ∃ s', R x ((pref ++ [false]) ++ s') = true :=
                    ⟨rest, by simpa [List.append_assoc] using hsuff⟩
                  exact absurd ((hD_iff x (pref ++ [false])).mpr hcan) hext
              subst hb_true
              have hev : stepP.eval (pairWord x (pairWord (unary k) pref)) = pref ++ [true] := by
                unfold stepP
                simp only [WordProg.eval]
                change (if doneP.accepts (pairWord x (pairWord (unary k) pref)) then _ else
                  if extFalseP.accepts (pairWord x (pairWord (unary k) pref)) then _ else _) = _
                have hext' : extFalseP.accepts (pairWord x (pairWord (unary k) pref)) = false := by
                  simpa [extFalseP, xP, prefP, WordProg.accepts, WordProg.eval] using hextF
                rw [hdone, hcurF, hext']
                simp [prefP, WordProg.eval]
              rw [hev, List.take_of_length_le hnext_lenT]
              exact ⟨by simp [hplen], ⟨rest, by simpa [List.append_assoc] using hsuff⟩⟩
  have hfin := hinv (pb.eval x.length) (le_refl _)
  have hSev : S.eval x = iterUpEval stepP.eval x (pb.eval x.length) (pb.eval x.length) [] := by
    simp [S, WordProg.eval, polyUnaryProg_eval, unary_length]
  rw [hSev]
  rcases hfin with hok | ⟨hlen, suff, hsuff⟩
  · exact hok
  · have htot := hbal x _ hsuff
    simp only [List.length_append] at htot
    have hsuff_nil : suff = [] := List.eq_nil_of_length_eq_zero (by omega)
    simpa [hsuff_nil] using hsuff

/-- **Consequence 2 (`mp91_p_eq_np_implies_tfnp_eq_fp`):**
If `P = NP`, then every `TFNP` problem is solvable in `FP`. -/
theorem mp91_p_eq_np_implies_tfnp_eq_fp (hPeqNP : ∀ L : Lang, InNP L → InP L)
    {R : SearchRel} (hR : InTFNP R) : SolvableInFP R := by
  obtain ⟨S, hS⟩ := mp91_p_eq_np_implies_fnp_eq_fp hPeqNP hR.1
  exact ⟨S, fun x => hS x (hR.2 x)⟩

end PNP.MP91
