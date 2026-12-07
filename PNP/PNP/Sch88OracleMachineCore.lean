/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete Clocked Polynomial-Time Oracle Programs and Complexity Classes (Schöning 1988 Foundation)

This module provides the concrete binary codecs, clocked polynomial-time oracle programs
(`OracleWordProg` / `OracleBoolProg`), and concrete complexity class definitions used throughout
our formalization of Uwe Schöning, *"Graph isomorphism is in the low hierarchy"*, *Journal of
Computer and System Sciences* **37**(3):312–323 (1988, `doi:10.1016/0022-0000(88)90010-4`;
conference version in *STACS '87*, LNCS 247, pp. 114–124, Springer, 1987,
`doi:10.1007/bfb0039599`):

1. **Binary Codecs (Section 1):**
   - Self-delimiting unary (`unary`/`parseUnary`), pairing (`pairWord`/`unpairWord`), word-list
     (`encodeWordList`/`decodeWordList`), LSB-first binary integer (`bitsToNat`/`natToBits`),
     uniform length-`m` enumeration (`wordsOfLen`), and bitwise XOR (`wordXor`).
2. **Concrete Clocked Polynomial-Time Oracle Programs (Section 2):**
   - Countable inductive syntax `OracleWordProg` / `OracleBoolProg` with operational step counters
     (`stepsW`/`stepsB`), query traces (`queriesW`/`queriesB`), syntactic oracle-freeness
     (`WordProg`/`BoolProg`), oracle-agreement locality (`eval_congr_queries_mutual`), automatic
     uniform polynomial bounds (`poly_bounds_mutual`), environment-passing oracle substitution
     (`substW`/`substB`), and exact query-trace verification compilation (`checkQueriesW`/
     `checkQueriesB`).
3. **Concrete Clocked Complexity Classes (Section 3):**
   - Concrete clocked definitions of `InP`, `InNP`, `InCoNP`, `InAM`, `InCoAM`, `InAM1`, `InCoAM1`,
     `InSigmaK`, `InPiK`, `InSigma2`, `InPi2`, `InSigma2Oracle`, `InPH`, and `InLow`.
-/

set_option autoImplicit false

namespace PNP.Sch88

/-! ## Section 1: Binary Codecs -/

/-- Binary strings over `{false, true}`. -/
abbrev Word : Type := List Bool

/-- The everywhere-`false` empty oracle. -/
def emptyOracle : Word → Bool := fun _ => false

/-- Self-delimiting unary encoding `1^n 0` of a natural number `n`. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Exact length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parses a leading `unary n` prefix, returning `some (n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0, rest)
  | true :: rest => (parseUnary rest).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [unary, List.replicate_succ, List.cons_append, parseUnary] at ih ⊢
    rw [ih]; rfl

/-- Soundness of `parseUnary`: any successful parse splits `xs` as `unary n ++ rest`. -/
theorem parseUnary_sound :
    ∀ {xs : Word} {n : Nat} {rest : Word}, parseUnary xs = some (n, rest) → xs = unary n ++ rest
  | [], _, _, h => by cases h
  | false :: _, _, _, h => by
    simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; rfl
  | true :: _, _, _, h => by
    simp only [parseUnary, Option.map_eq_some_iff] at h
    rcases h with ⟨⟨m, r⟩, hm, hp⟩
    rcases Prod.mk.inj hp with ⟨rfl, rfl⟩
    have ih := parseUnary_sound hm
    simp only [unary, List.replicate_succ, List.cons_append] at ih ⊢
    exact congrArg (List.cons true) ih

/-- Self-delimiting pairing of two binary words `x` and `w`. -/
def pairWord (x w : Word) : Word := unary x.length ++ x ++ w

/-- Parses `pairWord x w` back into `some (x, w)`, returning `none` if malformed. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) => if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- Total first projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def fstWord (xs : Word) : Word := match unpairWord xs with | some p => p.1 | none => []

/-- Total second projection of `unpairWord`, defaulting to `[]` on malformed inputs. -/
def sndWord (xs : Word) : Word := match unpairWord xs with | some p => p.2 | none => []

/-- Exact bit-length of `pairWord x w`: `2 * |x| + |w| + 1`. -/
@[simp] theorem pairWord_length (x w : Word) :
    (pairWord x w).length = 2 * x.length + w.length + 1 := by
  simp only [pairWord, List.length_append, unary_length]; omega

/-- Round-trip law: `unpairWord (pairWord x w) = some (x, w)`. -/
@[simp] theorem unpairWord_pairWord (x w : Word) : unpairWord (pairWord x w) = some (x, w) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  have hle : x.length ≤ (x ++ w).length := by simp
  simp only [hle, ↓reduceIte, List.take_left, List.drop_left]

/-- Exact first projection on `pairWord x w`. -/
@[simp] theorem fstWord_pairWord (x w : Word) : fstWord (pairWord x w) = x := by simp [fstWord]

/-- Exact second projection on `pairWord x w`. -/
@[simp] theorem sndWord_pairWord (x w : Word) : sndWord (pairWord x w) = w := by simp [sndWord]

/-- `fstWord xs` is never longer than `xs`. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hlen := congrArg List.length (parseUnary_sound hp)
    dsimp only; split_ifs
    · simp only [List.length_append, unary_length, List.length_take] at hlen ⊢; omega
    · simp

/-- `sndWord xs` is never longer than `xs`. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord unpairWord
  cases hp : parseUnary xs with
  | none => simp
  | some p =>
    rcases p with ⟨n, rest⟩
    have hlen := congrArg List.length (parseUnary_sound hp)
    dsimp only; split_ifs
    · simp only [List.length_append, unary_length, List.length_drop] at hlen ⊢; omega
    · simp

/-- `pairWord` is injective in both coordinates. -/
theorem pairWord_injective {x₁ w₁ x₂ w₂ : Word}
    (h : pairWord x₁ w₁ = pairWord x₂ w₂) : x₁ = x₂ ∧ w₁ = w₂ := by
  have h' := congrArg unpairWord h
  simp only [unpairWord_pairWord, Option.some.injEq, Prod.mk.injEq] at h'
  exact h'

/-- Self-delimiting encoding of a list of binary words. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => unary w.length ++ w ++ encodeWordList ws

/-- Fuel-bounded decoder for `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
    match parseUnary xs with
    | none => []
    | some (n, rest) =>
      if n ≤ rest.length then rest.take n :: decodeWordListAux fuel (rest.drop n) else []

/-- Total decoder for `encodeWordList` with automatic fuel `xs.length`. -/
def decodeWordList (xs : Word) : List Word := decodeWordListAux xs.length xs

private theorem decodeWordListAux_eq_of_ge :
    ∀ {fuel₁ fuel₂ : Nat} {xs : Word},
      xs.length ≤ fuel₁ → xs.length ≤ fuel₂ →
      decodeWordListAux fuel₁ xs = decodeWordListAux fuel₂ xs
  | 0, fuel₂, xs, h1, _ => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h1)
    subst hx; cases fuel₂ <;> rfl
  | _ + 1, 0, xs, _, h2 => by
    have hx : xs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero h2)
    subst hx; rfl
  | fuel₁ + 1, fuel₂ + 1, xs, h1, h2 => by
    simp only [decodeWordListAux]
    cases hp : parseUnary xs with
    | none => rfl
    | some p =>
      rcases p with ⟨n, rest⟩
      have hlen := congrArg List.length (parseUnary_sound hp)
      simp only [List.length_append, unary_length] at hlen
      dsimp only; split_ifs with hle
      · congr 1
        apply decodeWordListAux_eq_of_ge <;> (simp only [List.length_drop]; omega)
      · rfl

/-- Exact round-trip decoding of `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    unfold decodeWordList encodeWordList
    have hpos : 0 < (unary w.length ++ w ++ encodeWordList ws).length := by
      simp only [List.length_append, unary_length]; omega
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hm]
    simp only [decodeWordListAux, List.append_assoc, parseUnary_append]
    have hle : w.length ≤ (w ++ encodeWordList ws).length := by simp
    simp only [hle, ↓reduceIte, List.take_left, List.drop_left]
    congr 1
    have hge : (encodeWordList ws).length ≤ m := by
      simp only [List.length_append, unary_length] at hm; omega
    rw [decodeWordListAux_eq_of_ge hge (Nat.le_refl _)]; exact ih

private theorem decodeWordListAux_bounds :
    ∀ (fuel : Nat) (xs : Word),
      (decodeWordListAux fuel xs).length ≤ xs.length ∧
      ∀ w ∈ decodeWordListAux fuel xs, w.length ≤ xs.length
  | 0, _ => ⟨Nat.zero_le _, fun _ h => by cases h⟩
  | fuel + 1, xs => by
    simp only [decodeWordListAux]
    cases hp : parseUnary xs with
    | none => exact ⟨Nat.zero_le _, fun _ h => by cases h⟩
    | some p =>
      rcases p with ⟨n, rest⟩
      have hlen := congrArg List.length (parseUnary_sound hp)
      simp only [List.length_append, unary_length] at hlen
      dsimp only; split_ifs with hle
      · obtain ⟨ihLen, ihMem⟩ := decodeWordListAux_bounds fuel (rest.drop n)
        have hdrop : (rest.drop n).length = rest.length - n := List.length_drop
        refine ⟨by simp only [List.length_cons]; omega, fun w hw => ?_⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | hw
        · simp only [List.length_take]; omega
        · have := ihMem w hw; omega
      · exact ⟨Nat.zero_le _, fun _ h => by cases h⟩

/-- Number of decoded entries is at most the bit-length of the encoded list. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  (decodeWordListAux_bounds xs.length xs).1

/-- Every decoded entry has bit-length at most the bit-length of the encoded list. -/
theorem decodeWordList_mem_length_le {xs w : Word} (hw : w ∈ decodeWordList xs) :
    w.length ≤ xs.length := (decodeWordListAux_bounds xs.length xs).2 w hw

/-- Bit-length upper bound for `encodeWordList ws` when every entry has length `≤ M`. -/
theorem encodeWordList_length_le {ws : List Word} {M : Nat}
    (hM : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 1) := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
    have hw : w.length ≤ M := hM w (List.mem_cons_self ..)
    have hws := ih fun u hu => hM u (List.mem_cons_of_mem _ hu)
    simp only [encodeWordList, List.length_append, unary_length, List.length_cons, Nat.succ_mul]
    nlinarith

/-- Least-significant-bit-first natural-number decoding of a binary word. -/
def bitsToNat : Word → Nat
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

/-- Fuel-bounded least-significant-bit-first binary encoding of a natural number. -/
def natToBitsAux : Nat → Nat → Word
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (n % 2 == 1) :: natToBitsAux fuel (n / 2)

/-- Least-significant-bit-first canonical binary encoding of a natural number (`natToBits 0 = []`). -/
def natToBits (n : Nat) : Word := natToBitsAux n n

/-- Any word of length `m` decodes via `bitsToNat` to a number strictly below `2 ^ m`. -/
theorem bitsToNat_lt_two_pow : ∀ w : Word, bitsToNat w < 2 ^ w.length
  | [] => by decide
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    simp only [bitsToNat, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

private theorem natToBitsAux_eq_of_ge :
    ∀ {fuel₁ fuel₂ n : Nat}, n ≤ fuel₁ → n ≤ fuel₂ →
      natToBitsAux fuel₁ n = natToBitsAux fuel₂ n
  | 0, fuel₂, n, h1, _ => by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h1; cases fuel₂ <;> simp [natToBitsAux]
  | _ + 1, 0, n, _, h2 => by
    obtain rfl : n = 0 := Nat.eq_zero_of_le_zero h2; simp [natToBitsAux]
  | fuel₁ + 1, fuel₂ + 1, n, h1, h2 => by
    simp only [natToBitsAux]
    split_ifs with h0
    · rfl
    · congr 1; exact natToBitsAux_eq_of_ge (by omega) (by omega)

/-- Unfolding identity for `natToBits` on positive natural numbers. -/
theorem natToBits_eq_cons {n : Nat} (hn : 0 < n) :
    natToBits n = (n % 2 == 1) :: natToBits (n / 2) := by
  unfold natToBits
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  have hm' : n / 2 ≤ m := by omega
  conv_lhs => rw [hm]
  simp only [natToBitsAux, Nat.succ_ne_zero, ↓reduceIte]
  rw [← hm]
  exact congrArg _ (natToBitsAux_eq_of_ge hm' (Nat.le_refl _))

/-- Exact round-trip: `bitsToNat (natToBits n) = n`. -/
@[simp] theorem bitsToNat_natToBits (n : Nat) : bitsToNat (natToBits n) = n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn; rfl
    · have hpos := Nat.pos_of_ne_zero hn
      rw [natToBits_eq_cons hpos, bitsToNat, ih (n / 2) (Nat.div_lt_self hpos (by decide))]
      rcases Nat.mod_two_eq_zero_or_one n with h | h <;> simp [h] <;> omega

/-- If `n < 2 ^ k`, then `(natToBits n).length ≤ k`. -/
theorem natToBits_length_le_of_lt : ∀ {k n : Nat}, n < 2 ^ k → (natToBits n).length ≤ k
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    simp [natToBits, natToBitsAux]
  | k + 1, n, h => by
    by_cases hn : n = 0
    · subst hn; simp [natToBits, natToBitsAux]
    · rw [natToBits_eq_cons (Nat.pos_of_ne_zero hn), List.length_cons]
      have hdiv : n / 2 < 2 ^ k := by rw [Nat.pow_succ] at h; omega
      exact Nat.succ_le_succ (natToBits_length_le_of_lt hdiv)

/-- For every positive `n`, `2 ^ (natToBits n).length` sandwiches `n`: `n < 2^L ≤ 2 * n`. -/
theorem two_pow_natToBits_length_bounds {n : Nat} (hn : 0 < n) :
    n < 2 ^ (natToBits n).length ∧ 2 ^ (natToBits n).length ≤ 2 * n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [natToBits_eq_cons hn, List.length_cons, Nat.pow_succ]
    by_cases h1 : n = 1
    · subst h1; simp [natToBits, natToBitsAux]
    · have hdiv_pos : 0 < n / 2 := by omega
      obtain ⟨hlo, hhi⟩ := ih (n / 2) (Nat.div_lt_self hn (by decide)) hdiv_pos
      omega

/-- Enumerates all binary words of exact length `m` without duplicates. -/
def wordsOfLen : Nat → List Word
  | 0 => [[]]
  | m + 1 => (wordsOfLen m).map (false :: ·) ++ (wordsOfLen m).map (true :: ·)

/-- `wordsOfLen m` contains exactly `2 ^ m` words. -/
@[simp] theorem wordsOfLen_length (m : Nat) : (wordsOfLen m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp only [wordsOfLen, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

/-- Membership in `wordsOfLen m` is exact length equality `w.length = m`. -/
@[simp] theorem mem_wordsOfLen_iff (m : Nat) (w : Word) : w ∈ wordsOfLen m ↔ w.length = m := by
  induction m generalizing w with
  | zero => simp only [wordsOfLen, List.mem_singleton, List.length_eq_zero_iff]
  | succ m ih =>
    simp only [wordsOfLen, List.mem_append, List.mem_map]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩) <;> simp [(ih u).mp hu]
    · intro hlen
      cases w with
      | nil => simp at hlen
      | cons b u =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        cases b
        · exact Or.inl ⟨u, (ih u).mpr hlen, rfl⟩
        · exact Or.inr ⟨u, (ih u).mpr hlen, rfl⟩

/-- `wordsOfLen m` has no duplicate entries. -/
theorem wordsOfLen_nodup (m : Nat) : (wordsOfLen m).Nodup := by
  induction m with
  | zero => simp [wordsOfLen]
  | succ m ih =>
    simp only [wordsOfLen, List.nodup_append]
    refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
      ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
    intro x hx y hy
    simp only [List.mem_map] at hx hy
    rcases hx with ⟨u, _, rfl⟩; rcases hy with ⟨v, _, rfl⟩
    intro heq; cases heq

/-- Concatenating `wordsOfLen a` and `wordsOfLen b` produces `wordsOfLen (a + b)` cleanly. -/
theorem wordsOfLen_add_eq_flatMap (a b : Nat) :
    wordsOfLen (a + b) = (wordsOfLen a).flatMap fun u => (wordsOfLen b).map (u ++ ·) := by
  induction a with
  | zero => simp [wordsOfLen]
  | succ a ih =>
    rw [Nat.succ_add]
    simp only [wordsOfLen, ih, List.flatMap_append, List.flatMap_map, List.map_flatMap,
      List.map_map]
    rfl

/-- Bitwise XOR of two binary words. -/
def wordXor (u v : Word) : Word := List.zipWith Bool.xor u v

/-- Length of `wordXor u v` equals `min u.length v.length`. -/
@[simp] theorem wordXor_length (u v : Word) : (wordXor u v).length = min u.length v.length := by
  simp [wordXor]

/-- Self-inverse law of `wordXor` on equal-length words. -/
theorem wordXor_right_cancel {u v : Word} (h : u.length = v.length) :
    wordXor (wordXor u v) v = u := by
  induction u generalizing v with
  | nil => cases v <;> simp_all [wordXor]
  | cons a us ih =>
    cases v with
    | nil => simp at h
    | cons b vs =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp only [wordXor, List.zipWith_cons_cons, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
      exact congrArg (List.cons a) (ih h)


/-! ## Section 2: Concrete Clocked Polynomial-Time Oracle Programs (`OracleWordProg` / `OracleBoolProg`) -/

mutual
  /-- Concrete, countable, clocked syntax for polynomial-time word-valued oracle programs. -/
  inductive OracleWordProg : Type where
    -- Identity word `x ↦ x`.
    | id : OracleWordProg
    -- Constant word `x ↦ w`.
    | const : Word → OracleWordProg
    -- Word concatenation `e₁(x) ++ e₂(x)`.
    | append : OracleWordProg → OracleWordProg → OracleWordProg
    -- Self-delimiting pairing `pairWord (e₁ x) (e₂ x)`.
    | pair : OracleWordProg → OracleWordProg → OracleWordProg
    -- First projection `fstWord (e x)`.
    | fst : OracleWordProg → OracleWordProg
    -- Second projection `sndWord (e x)`.
    | snd : OracleWordProg → OracleWordProg
    -- Truncate `(e x).take |eB x|`.
    | takeLen : OracleWordProg → OracleWordProg → OracleWordProg
    -- Drop prefix `(e x).drop |eB x|`.
    | dropLen : OracleWordProg → OracleWordProg → OracleWordProg
    -- Unary length product `1^{|e₁ x| * |e₂ x|}`.
    | unaryMul : OracleWordProg → OracleWordProg → OracleWordProg
    -- Unary polynomial padding `1^{c * (|e x| + 1)^d}`.
    | polyPad : Nat → Nat → OracleWordProg → OracleWordProg
    -- Bitwise XOR `wordXor (e₁ x) (e₂ x)`.
    | wordXor : OracleWordProg → OracleWordProg → OracleWordProg
    -- Leading run of `true` bits `1^{(e x).takeWhile (· == true).length}`.
    | leadingOnes : OracleWordProg → OracleWordProg
    -- `|eI x|`-th entry of `decodeWordList (eL x)` (default `[]`).
    | nthEntry : OracleWordProg → OracleWordProg → OracleWordProg
    -- Binary integer product `natToBits (bitsToNat (e₁ x) * bitsToNat (e₂ x))`.
    | binMul : OracleWordProg → OracleWordProg → OracleWordProg
    -- Unary length to canonical binary `natToBits |e x|`.
    | unaryToBin : OracleWordProg → OracleWordProg
    -- Cobham length-clamped bounded iteration: `|eSteps x|` steps clamped to `|eBound x|`.
    | iterBounded : OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg → OracleWordProg
    -- Conditional branch `if b(x) then e₁(x) else e₂(x)`.
    | ite : OracleBoolProg → OracleWordProg → OracleWordProg → OracleWordProg
    -- Composition `e₁(e₂(x))`.
    | comp : OracleWordProg → OracleWordProg → OracleWordProg
    deriving DecidableEq

  /-- Concrete, countable, clocked syntax for polynomial-time Boolean oracle predicates. -/
  inductive OracleBoolProg : Type where
    -- Constant Boolean.
    | const : Bool → OracleBoolProg
    -- Word equality `e₁(x) == e₂(x)`.
    | eq : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Word length comparison `|e₁ x| ≤ |e₂ x|`.
    | leLen : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Bit lookup `(eW x)[|eI x|]?.getD false`.
    | bitAt : OracleWordProg → OracleWordProg → OracleBoolProg
    -- Boolean negation.
    | not : OracleBoolProg → OracleBoolProg
    -- Boolean conjunction.
    | and : OracleBoolProg → OracleBoolProg → OracleBoolProg
    -- Oracle membership query `A (e x)`.
    | query : OracleWordProg → OracleBoolProg
    -- Bounded universal scan `∀ i < |eB x|, p (pairWord x 1^i)`.
    | allRange : OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Bounded XOR reduction over `i < |eB x|` of `p (pairWord x 1^i)`.
    | xorRange : OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Bounded threshold count `|eT x| ≤ countP (i < |eB x|) (p (pairWord x 1^i))`.
    | countGe : OracleWordProg → OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Universal scan over `decodeWordList (eL x)`.
    | allEntries : OracleWordProg → OracleBoolProg → OracleBoolProg
    -- Precomposition `p(e(x))`.
    | comp : OracleBoolProg → OracleWordProg → OracleBoolProg
    deriving DecidableEq
end

/-- Derived prepend-bit combinator `b :: e(x)`. -/
def wCons (b : Bool) (e : OracleWordProg) : OracleWordProg := .append (.const [b]) e

/-- Derived disjunction `p₁ ∨ p₂`. -/
def bOr (p₁ p₂ : OracleBoolProg) : OracleBoolProg := .not (.and (.not p₁) (.not p₂))

/-- Derived implication `p₁ → p₂`. -/
def bImp (p₁ p₂ : OracleBoolProg) : OracleBoolProg := bOr (.not p₁) p₂

/-- Derived Boolean equivalence `p₁ ↔ p₂`. -/
def bIff (p₁ p₂ : OracleBoolProg) : OracleBoolProg := .and (bImp p₁ p₂) (bImp p₂ p₁)

/-- Derived length equality `|e₁ x| = |e₂ x|`. -/
def bEqLen (e₁ e₂ : OracleWordProg) : OracleBoolProg := .and (.leLen e₁ e₂) (.leLen e₂ e₁)

/-- Derived existential range scan `∃ i < |eB x|, p (pairWord x 1^i)`. -/
def bAnyRange (eB : OracleWordProg) (p : OracleBoolProg) : OracleBoolProg :=
  .not (.allRange eB (.not p))

/-- Derived existential list scan `∃ w ∈ decodeWordList (eL x), p (pairWord x w)`. -/
def bAnyEntries (eL : OracleWordProg) (p : OracleBoolProg) : OracleBoolProg :=
  .not (.allEntries eL (.not p))

/-- Helper running `k` length-`B`-clamped iterations of `stepFn` indexed by `0, ..., k - 1`. -/
def runIter (stepFn : Nat → Word → Word) (B : Nat) : Nat → Word → Word
  | 0, init => init.take B
  | k + 1, init => (stepFn k (runIter stepFn B k init)).take B

/-- Output of `runIter` always has bit-length at most `B`. -/
theorem runIter_length_le (stepFn : Nat → Word → Word) (B k : Nat) (init : Word) :
    (runIter stepFn B k init).length ≤ B := by cases k <;> simp [runIter, List.length_take]

mutual
  /-- Executable denotational semantics for `OracleWordProg` relative to oracle `A`. -/
  def evalW (A : Word → Bool) : OracleWordProg → Word → Word
    | .id, x => x
    | .const w, _ => w
    | .append e₁ e₂, x => evalW A e₁ x ++ evalW A e₂ x
    | .pair e₁ e₂, x => pairWord (evalW A e₁ x) (evalW A e₂ x)
    | .fst e, x => fstWord (evalW A e x)
    | .snd e, x => sndWord (evalW A e x)
    | .takeLen eB e, x => (evalW A e x).take (evalW A eB x).length
    | .dropLen eB e, x => (evalW A e x).drop (evalW A eB x).length
    | .unaryMul e₁ e₂, x => List.replicate ((evalW A e₁ x).length * (evalW A e₂ x).length) true
    | .polyPad c d e, x => List.replicate (c * ((evalW A e x).length + 1) ^ d) true
    | .wordXor e₁ e₂, x => wordXor (evalW A e₁ x) (evalW A e₂ x)
    | .leadingOnes e, x => List.replicate ((evalW A e x).takeWhile (· == true)).length true
    | .nthEntry eL eI, x => (decodeWordList (evalW A eL x))[(evalW A eI x).length]?.getD []
    | .binMul e₁ e₂, x => natToBits (bitsToNat (evalW A e₁ x) * bitsToNat (evalW A e₂ x))
    | .unaryToBin e, x => natToBits (evalW A e x).length
    | .iterBounded eSteps eBound eInit eStep, x =>
      runIter (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (evalW A eBound x).length (evalW A eSteps x).length (evalW A eInit x)
    | .ite b e₁ e₂, x => if evalB A b x then evalW A e₁ x else evalW A e₂ x
    | .comp e₁ e₂, x => evalW A e₁ (evalW A e₂ x)

  /-- Executable denotational semantics for `OracleBoolProg` relative to oracle `A`. -/
  def evalB (A : Word → Bool) : OracleBoolProg → Word → Bool
    | .const b, _ => b
    | .eq e₁ e₂, x => evalW A e₁ x == evalW A e₂ x
    | .leLen e₁ e₂, x => decide ((evalW A e₁ x).length ≤ (evalW A e₂ x).length)
    | .bitAt eW eI, x => (evalW A eW x)[(evalW A eI x).length]?.getD false
    | .not p, x => !(evalB A p x)
    | .and p₁ p₂, x => evalB A p₁ x && evalB A p₂ x
    | .query e, x => A (evalW A e x)
    | .allRange eB p, x =>
      (List.range (evalW A eB x).length).all fun i =>
        evalB A p (pairWord x (List.replicate i true))
    | .xorRange eB p, x =>
      (List.range (evalW A eB x).length).foldl
        (fun acc i => xor acc (evalB A p (pairWord x (List.replicate i true)))) false
    | .countGe eB eT p, x =>
      decide ((evalW A eT x).length ≤
        (List.range (evalW A eB x).length).countP fun i =>
          evalB A p (pairWord x (List.replicate i true)))
    | .allEntries eL p, x =>
      (decodeWordList (evalW A eL x)).all fun w => evalB A p (pairWord x w)
    | .comp p e, x => evalB A p (evalW A e x)
end

/-- Evaluation law for `wCons`. -/
@[simp] theorem evalW_wCons (A : Word → Bool) (b : Bool) (e : OracleWordProg) (x : Word) :
    evalW A (wCons b e) x = b :: evalW A e x := rfl

/-- Evaluation law for `bOr`. -/
@[simp] theorem evalB_bOr (A : Word → Bool) (p₁ p₂ : OracleBoolProg) (x : Word) :
    evalB A (bOr p₁ p₂) x = (evalB A p₁ x || evalB A p₂ x) := by
  simp [bOr, evalB]

/-- Evaluation law for `bImp`. -/
@[simp] theorem evalB_bImp (A : Word → Bool) (p₁ p₂ : OracleBoolProg) (x : Word) :
    evalB A (bImp p₁ p₂) x = (!(evalB A p₁ x) || evalB A p₂ x) := by
  simp [bImp, evalB]

/-- Evaluation law for `bIff`. -/
@[simp] theorem evalB_bIff (A : Word → Bool) (p₁ p₂ : OracleBoolProg) (x : Word) :
    evalB A (bIff p₁ p₂) x = (evalB A p₁ x == evalB A p₂ x) := by
  cases h1 : evalB A p₁ x <;> cases h2 : evalB A p₂ x <;> simp [bIff, evalB, h1, h2]

/-- Evaluation law for `bEqLen`. -/
@[simp] theorem evalB_bEqLen (A : Word → Bool) (e₁ e₂ : OracleWordProg) (x : Word) :
    evalB A (bEqLen e₁ e₂) x = decide ((evalW A e₁ x).length = (evalW A e₂ x).length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [bEqLen, evalB, Bool.and_eq_true, decide_eq_true_eq]
  omega

/-- Evaluation law for `bAnyRange`. -/
@[simp] theorem evalB_bAnyRange (A : Word → Bool) (eB : OracleWordProg) (p : OracleBoolProg)
    (x : Word) :
    evalB A (bAnyRange eB p) x =
      (List.range (evalW A eB x).length).any fun i =>
        evalB A p (pairWord x (List.replicate i true)) := by
  apply Bool.eq_iff_iff.mpr
  simp [bAnyRange, evalB]

/-- Evaluation law for `bAnyEntries`. -/
@[simp] theorem evalB_bAnyEntries (A : Word → Bool) (eL : OracleWordProg) (p : OracleBoolProg)
    (x : Word) :
    evalB A (bAnyEntries eL p) x =
      (decodeWordList (evalW A eL x)).any fun w => evalB A p (pairWord x w) := by
  apply Bool.eq_iff_iff.mpr
  simp [bAnyEntries, evalB]

/-- Query trace helper for `k` iterations of `iterBounded`. -/
def runIterQueries (stepFn : Nat → Word → Word) (stepQ : Nat → Word → List Word)
    (B : Nat) : Nat → Word → List Word
  | 0, _ => []
  | k + 1, init => runIterQueries stepFn stepQ B k init ++ stepQ k (runIter stepFn B k init)

/-- Step-count helper for `k` iterations of `iterBounded`. -/
def runIterSteps (stepFn : Nat → Word → Word) (stepS : Nat → Word → Nat)
    (B : Nat) : Nat → Word → Nat
  | 0, _ => B + 1
  | k + 1, init => runIterSteps stepFn stepS B k init + stepS k (runIter stepFn B k init) + B + 1

mutual
  /-- Exact list of oracle queries issued while evaluating `OracleWordProg`. -/
  def queriesW (A : Word → Bool) : OracleWordProg → Word → List Word
    | .id, _ => []
    | .const _, _ => []
    | .append e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .pair e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .fst e, x => queriesW A e x
    | .snd e, x => queriesW A e x
    | .takeLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .dropLen eB e, x => queriesW A eB x ++ queriesW A e x
    | .unaryMul e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .polyPad _ _ e, x => queriesW A e x
    | .wordXor e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leadingOnes e, x => queriesW A e x
    | .nthEntry eL eI, x => queriesW A eL x ++ queriesW A eI x
    | .binMul e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .unaryToBin e, x => queriesW A e x
    | .iterBounded eSteps eBound eInit eStep, x =>
      queriesW A eSteps x ++ queriesW A eBound x ++ queriesW A eInit x ++
        runIterQueries
          (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
          (fun i acc => queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
          (evalW A eBound x).length (evalW A eSteps x).length (evalW A eInit x)
    | .ite b e₁ e₂, x =>
      queriesB A b x ++ (if evalB A b x then queriesW A e₁ x else queriesW A e₂ x)
    | .comp e₁ e₂, x => queriesW A e₂ x ++ queriesW A e₁ (evalW A e₂ x)

  /-- Exact list of oracle queries issued while evaluating `OracleBoolProg`. -/
  def queriesB (A : Word → Bool) : OracleBoolProg → Word → List Word
    | .const _, _ => []
    | .eq e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .leLen e₁ e₂, x => queriesW A e₁ x ++ queriesW A e₂ x
    | .bitAt eW eI, x => queriesW A eW x ++ queriesW A eI x
    | .not p, x => queriesB A p x
    | .and p₁ p₂, x => queriesB A p₁ x ++ queriesB A p₂ x
    | .query e, x => queriesW A e x ++ [evalW A e x]
    | .allRange eB p, x =>
      queriesW A eB x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          queriesB A p (pairWord x (List.replicate i true))
    | .xorRange eB p, x =>
      queriesW A eB x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          queriesB A p (pairWord x (List.replicate i true))
    | .countGe eB eT p, x =>
      queriesW A eB x ++ queriesW A eT x ++
        (List.range (evalW A eB x).length).flatMap fun i =>
          queriesB A p (pairWord x (List.replicate i true))
    | .allEntries eL p, x =>
      queriesW A eL x ++
        (decodeWordList (evalW A eL x)).flatMap fun w => queriesB A p (pairWord x w)
    | .comp p e, x => queriesW A e x ++ queriesB A p (evalW A e x)
end

mutual
  /-- Operational elementary step counter for `OracleWordProg`. -/
  def stepsW (A : Word → Bool) : OracleWordProg → Word → Nat
    | .id, x => x.length + 1
    | .const w, _ => w.length + 1
    | .append e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .pair e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + 2 * (evalW A e₁ x).length + 1
    | .fst e, x => stepsW A e x + (evalW A e x).length + 1
    | .snd e, x => stepsW A e x + (evalW A e x).length + 1
    | .takeLen eB e, x => stepsW A eB x + stepsW A e x + (evalW A eB x).length + 1
    | .dropLen eB e, x => stepsW A eB x + stepsW A e x + (evalW A eB x).length + 1
    | .unaryMul e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length * (evalW A e₂ x).length + 1
    | .polyPad c d e, x => stepsW A e x + c * ((evalW A e x).length + 1) ^ d + 1
    | .wordXor e₁ e₂, x => stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + 1
    | .leadingOnes e, x => stepsW A e x + (evalW A e x).length + 1
    | .nthEntry eL eI, x => stepsW A eL x + stepsW A eI x + (evalW A eL x).length + 1
    | .binMul e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x +
        ((evalW A e₁ x).length + 1) * ((evalW A e₂ x).length + 1) + 1
    | .unaryToBin e, x => stepsW A e x + (evalW A e x).length + 1
    | .iterBounded eSteps eBound eInit eStep, x =>
      stepsW A eSteps x + stepsW A eBound x + stepsW A eInit x +
        runIterSteps
          (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
          (fun i acc => stepsW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
          (evalW A eBound x).length (evalW A eSteps x).length (evalW A eInit x)
    | .ite b e₁ e₂, x =>
      stepsB A b x + (if evalB A b x then stepsW A e₁ x else stepsW A e₂ x) + 1
    | .comp e₁ e₂, x => stepsW A e₂ x + stepsW A e₁ (evalW A e₂ x) + 1

  /-- Operational elementary step counter for `OracleBoolProg`. -/
  def stepsB (A : Word → Bool) : OracleBoolProg → Word → Nat
    | .const _, _ => 1
    | .eq e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .leLen e₁ e₂, x =>
      stepsW A e₁ x + stepsW A e₂ x + (evalW A e₁ x).length + (evalW A e₂ x).length + 1
    | .bitAt eW eI, x => stepsW A eW x + stepsW A eI x + (evalW A eW x).length + 1
    | .not p, x => stepsB A p x + 1
    | .and p₁ p₂, x => stepsB A p₁ x + stepsB A p₂ x + 1
    | .query e, x => stepsW A e x + (evalW A e x).length + 1
    | .allRange eB p, x =>
      stepsW A eB x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          stepsB A p (pairWord x (List.replicate i true)) + 1).sum
    | .xorRange eB p, x =>
      stepsW A eB x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          stepsB A p (pairWord x (List.replicate i true)) + 1).sum
    | .countGe eB eT p, x =>
      stepsW A eB x + stepsW A eT x + 1 +
        ((List.range (evalW A eB x).length).map fun i =>
          stepsB A p (pairWord x (List.replicate i true)) + 1).sum
    | .allEntries eL p, x =>
      stepsW A eL x + 1 +
        ((decodeWordList (evalW A eL x)).map fun w => stepsB A p (pairWord x w) + 1).sum
    | .comp p e, x => stepsW A e x + stepsB A p (evalW A e x) + 1
end

mutual
  /-- Syntactic oracle-freeness predicate for `OracleWordProg`. -/
  def IsOracleFreeW : OracleWordProg → Prop
    | .id => True
    | .const _ => True
    | .append e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .pair e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .fst e => IsOracleFreeW e
    | .snd e => IsOracleFreeW e
    | .takeLen eB e => IsOracleFreeW eB ∧ IsOracleFreeW e
    | .dropLen eB e => IsOracleFreeW eB ∧ IsOracleFreeW e
    | .unaryMul e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .polyPad _ _ e => IsOracleFreeW e
    | .wordXor e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .leadingOnes e => IsOracleFreeW e
    | .nthEntry eL eI => IsOracleFreeW eL ∧ IsOracleFreeW eI
    | .binMul e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .unaryToBin e => IsOracleFreeW e
    | .iterBounded eS eB eI eStep =>
      IsOracleFreeW eS ∧ IsOracleFreeW eB ∧ IsOracleFreeW eI ∧ IsOracleFreeW eStep
    | .ite b e₁ e₂ => IsOracleFreeB b ∧ IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .comp e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂

  /-- Syntactic oracle-freeness predicate for `OracleBoolProg`. -/
  def IsOracleFreeB : OracleBoolProg → Prop
    | .const _ => True
    | .eq e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .leLen e₁ e₂ => IsOracleFreeW e₁ ∧ IsOracleFreeW e₂
    | .bitAt eW eI => IsOracleFreeW eW ∧ IsOracleFreeW eI
    | .not p => IsOracleFreeB p
    | .and p₁ p₂ => IsOracleFreeB p₁ ∧ IsOracleFreeB p₂
    | .query _ => False
    | .allRange eB p => IsOracleFreeW eB ∧ IsOracleFreeB p
    | .xorRange eB p => IsOracleFreeW eB ∧ IsOracleFreeB p
    | .countGe eB eT p => IsOracleFreeW eB ∧ IsOracleFreeW eT ∧ IsOracleFreeB p
    | .allEntries eL p => IsOracleFreeW eL ∧ IsOracleFreeB p
    | .comp p e => IsOracleFreeB p ∧ IsOracleFreeW e
end

/-- Concrete oracle-free clocked polynomial-time word program. -/
structure WordProg where
  -- Underlying program AST.
  prog : OracleWordProg
  -- Proof that no oracle `.query` node occurs in `prog`.
  oracleFree : IsOracleFreeW prog

/-- Concrete oracle-free clocked polynomial-time Boolean predicate program. -/
structure BoolProg where
  -- Underlying predicate AST.
  prog : OracleBoolProg
  -- Proof that no oracle `.query` node occurs in `prog`.
  oracleFree : IsOracleFreeB prog

private theorem list_all_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.all f = xs.all g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.all_cons, h x (List.mem_cons_self ..),
      list_all_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

private theorem list_foldl_xor_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α} (init : Bool), (∀ x ∈ xs, f x = g x) →
      xs.foldl (fun a x => xor a (f x)) init = xs.foldl (fun a x => xor a (g x)) init
  | [], _, _ => rfl
  | x :: xs, init, h => by
    simp only [List.foldl_cons, h x (List.mem_cons_self ..)]
    exact list_foldl_xor_congr _ (fun y hy => h y (List.mem_cons_of_mem _ hy))

private theorem list_countP_congr {α : Type} {f g : α → Bool} :
    ∀ {xs : List α}, (∀ x ∈ xs, f x = g x) → xs.countP f = xs.countP g
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.countP_cons, h x (List.mem_cons_self ..),
      list_countP_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- Oracle-agreement locality: if `A₁` and `A₂` agree on every query in the trace of `e` (or `p`),
they produce identical outputs. -/
theorem eval_congr_queries_mutual (A₁ A₂ : Word → Bool) :
    (∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → evalW A₁ e x = evalW A₂ e x) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) → evalB A₁ p x = evalB A₂ p x) := by
  have hW : ∀ (e : OracleWordProg) (x : Word),
      (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) → evalW A₁ e x = evalW A₂ e x := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, (∀ q ∈ queriesW A₁ e x, A₁ q = A₂ q) →
        evalW A₁ e x = evalW A₂ e x)
      (motive_2 := fun p => ∀ x, (∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) →
        evalB A₁ p x = evalB A₂ p x)
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        exact congrArg₂ (· ++ ·) (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        exact congrArg₂ pairWord (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ ihB ih x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ihB x fun q hq => h q (Or.inl hq), ih x fun q hq => h q (Or.inr hq)])
      (fun _ _ ihB ih x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ihB x fun q hq => h q (Or.inl hq), ih x fun q hq => h q (Or.inr hq)])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ _ _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun _ _ ihL ihI x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ihL x fun q hq => h q (Or.inl hq), ihI x fun q hq => h q (Or.inr hq)])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        simp only [evalW, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => by simp only [evalW, ih x h])
      (fun eS eB eI eStep ihS ihB ihI ihStep x h => by
        simp only [queriesW, List.mem_append] at h
        have hS := ihS x fun q hq => h q (Or.inl (Or.inl (Or.inl hq)))
        have hB := ihB x fun q hq => h q (Or.inl (Or.inl (Or.inr hq)))
        have hI := ihI x fun q hq => h q (Or.inl (Or.inr hq))
        simp only [evalW, ← hS, ← hB, ← hI]
        have hloop : ∀ k,
            (∀ q ∈ runIterQueries
              (fun i acc => evalW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (fun i acc => queriesW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x), A₁ q = A₂ q) →
            runIter (fun i acc => evalW A₁ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) =
            runIter (fun i acc => evalW A₂ eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW A₁ eB x).length k (evalW A₁ eI x) := by
          intro k; induction k with
          | zero => intro _; rfl
          | succ k ihk =>
            intro hqk; simp only [runIterQueries, List.mem_append] at hqk
            simp only [runIter, ← ihk fun q hq => hqk q (Or.inl hq)]
            congr 1; exact ihStep _ fun q hq => hqk q (Or.inr hq)
        exact hloop _ fun q hq => h q (Or.inr hq))
      (fun _ _ _ ihb ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        have hb := ihb x fun q hq => h q (Or.inl hq)
        simp only [evalW, ← hb]; split_ifs with hc
        · exact ih₁ x fun q hq => h q (Or.inr (by simpa [hc] using hq))
        · exact ih₂ x fun q hq => h q (Or.inr (by simpa [hc] using hq)))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesW, List.mem_append] at h
        have h2 := ih₂ x fun q hq => h q (Or.inl hq)
        simp only [evalW, ← h2]; exact ih₁ _ fun q hq => h q (Or.inr hq))
      (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ih₁ x fun q hq => h q (Or.inl hq), ih₂ x fun q hq => h q (Or.inr hq)])
      (fun _ ih x h => congrArg Bool.not (ih x h))
      (fun _ _ ih₁ ih₂ x h => by
        simp only [queriesB, List.mem_append] at h
        exact congrArg₂ (· && ·) (ih₁ x fun q hq => h q (Or.inl hq))
          (ih₂ x fun q hq => h q (Or.inr hq)))
      (fun _ ih x h => by
        simp only [queriesB, List.mem_append, List.mem_singleton] at h
        have he := ih x fun q hq => h q (Or.inl hq)
        simp only [evalB, ← he]; exact h _ (Or.inr rfl))
      (fun _ _ ihB ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h
        simp only [evalB, ← ihB x fun q hq => h q (Or.inl hq)]
        exact list_all_congr fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩))
      (fun _ _ ihB ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h
        simp only [evalB, ← ihB x fun q hq => h q (Or.inl hq)]
        exact list_foldl_xor_congr false fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩))
      (fun _ _ _ ihB ihT ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap, List.mem_range] at h
        simp only [evalB, ← ihB x fun q hq => h q (Or.inl (Or.inl hq)),
          ← ihT x fun q hq => h q (Or.inl (Or.inr hq))]
        congr 1
        exact congrArg (_ ≤ ·) (list_countP_congr fun i hi =>
          ihp _ fun q hq => h q (Or.inr ⟨i, List.mem_range.mp hi, hq⟩)))
      (fun _ _ ihL ihp x h => by
        simp only [queriesB, List.mem_append, List.mem_flatMap] at h
        simp only [evalB, ← ihL x fun q hq => h q (Or.inl hq)]
        exact list_all_congr fun w hw => ihp _ fun q hq => h q (Or.inr ⟨w, hw, hq⟩))
      (fun _ _ ihp ihe x h => by
        simp only [queriesB, List.mem_append] at h
        simp only [evalB, ← ihe x fun q hq => h q (Or.inl hq)]
        exact ihp _ fun q hq => h q (Or.inr hq))
      e
  refine ⟨hW, fun p x h => ?_⟩
  have heq := hW (.ite p (.const [true]) (.const [false])) x (by
    intro q hq; simp only [queriesW, List.mem_append] at hq
    rcases hq with hq | hq
    · exact h q hq
    · split_ifs at hq <;> simp at hq)
  simp only [evalW] at heq
  cases h1 : evalB A₁ p x <;> cases h2 : evalB A₂ p x <;> simp [h1, h2] at heq ⊢

/-- Boolean oracle-agreement locality. -/
theorem evalB_congr_queries {A₁ A₂ : Word → Bool} {p : OracleBoolProg} {x : Word}
    (h : ∀ q ∈ queriesB A₁ p x, A₁ q = A₂ q) : evalB A₁ p x = evalB A₂ p x :=
  (eval_congr_queries_mutual A₁ A₂).2 p x h

/-- Oracle-free programs issue zero queries under every oracle. -/
theorem queries_eq_nil_of_oracleFree (A : Word → Bool) :
    (∀ e : OracleWordProg, IsOracleFreeW e → ∀ x, queriesW A e x = []) ∧
    (∀ p : OracleBoolProg, IsOracleFreeB p → ∀ x, queriesB A p x = []) := by
  have hW : ∀ e : OracleWordProg, IsOracleFreeW e → ∀ x, queriesW A e x = [] := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => IsOracleFreeW e → ∀ x, queriesW A e x = [])
      (motive_2 := fun p => IsOracleFreeB p → ∀ x, queriesB A p x = [])
      (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ ih h x => ih h x) (fun _ ih h x => ih h x)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ _ ih h x => ih h x)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ ih h x => ih h x)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ ih h x => ih h x)
      (fun eS eB eI eStep ihS ihB ihI ihStep h x => by
        rcases h with ⟨hS, hB, hI, hStep⟩
        simp only [queriesW, ihS hS x, ihB hB x, ihI hI x, List.nil_append]
        have hloop : ∀ k, runIterQueries
            (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
            (fun i acc => queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
            (evalW A eB x).length k (evalW A eI x) = [] := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk => rw [runIterQueries, ihk, ihStep hStep]; rfl
        exact hloop _)
      (fun _ _ _ ihb ih₁ ih₂ h x => by
        rcases h with ⟨hb, h1, h2⟩
        simp only [queriesW, ihb hb x, List.nil_append]
        split_ifs
        · exact ih₁ h1 x
        · exact ih₂ h2 x)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesW, ih₂ h.2 x, ih₁ h.1])
      (fun _ _ _ => rfl)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesB, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesB, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ ih₁ ih₂ h x => by simp [queriesB, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ ih h x => ih h x)
      (fun _ _ ih₁ ih₂ h x => by simp [queriesB, ih₁ h.1 x, ih₂ h.2 x])
      (fun _ _ h _ => False.elim h)
      (fun _ _ ihB ihp h x => by
        simp only [queriesB, ihB h.1 x, List.nil_append, List.flatMap_eq_nil_iff]
        intro i _; exact ihp h.2 _)
      (fun _ _ ihB ihp h x => by
        simp only [queriesB, ihB h.1 x, List.nil_append, List.flatMap_eq_nil_iff]
        intro i _; exact ihp h.2 _)
      (fun _ _ _ ihB ihT ihp h x => by
        simp only [queriesB, ihB h.1 x, ihT h.2.1 x, List.nil_append, List.flatMap_eq_nil_iff]
        intro i _; exact ihp h.2.2 _)
      (fun _ _ ihL ihp h x => by
        simp only [queriesB, ihL h.1 x, List.nil_append, List.flatMap_eq_nil_iff]
        intro w _; exact ihp h.2 _)
      (fun _ _ ihp ihe h x => by simp [queriesB, ihe h.2 x, ihp h.1])
      e
  refine ⟨hW, fun p hp x => ?_⟩
  have heq := hW (.ite p (.const []) (.const [])) ⟨hp, trivial, trivial⟩ x
  simp only [queriesW, List.append_eq_nil_iff] at heq; exact heq.1

/-- Oracle-free Boolean programs evaluate identically under every oracle. -/
theorem evalB_eq_of_oracleFree {p : OracleBoolProg} (hp : IsOracleFreeB p)
    (A₁ A₂ : Word → Bool) (x : Word) : evalB A₁ p x = evalB A₂ p x :=
  evalB_congr_queries fun q hq => by
    rw [(queries_eq_nil_of_oracleFree A₁).2 p hp x] at hq; cases hq

/-- Oracle-free word programs evaluate identically under every oracle. -/
theorem evalW_eq_of_oracleFree {e : OracleWordProg} (he : IsOracleFreeW e)
    (A₁ A₂ : Word → Bool) (x : Word) : evalW A₁ e x = evalW A₂ e x :=
  (eval_congr_queries_mutual A₁ A₂).1 e x fun q hq => by
    rw [(queries_eq_nil_of_oracleFree A₁).1 e he x] at hq; cases hq

/-- Helper lemma: composing two polynomial bounds yields a polynomial bound. -/
theorem poly_comp_le {c₁ d₁ c₂ d₂ n m : Nat} (hm : m ≤ c₂ * (n + 1) ^ d₂) :
    c₁ * (m + 1) ^ d₁ ≤ (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by
  have h1 : 1 ≤ (n + 1) ^ d₂ := Nat.one_le_pow d₂ (n + 1) (Nat.succ_pos n)
  have hm1 : m + 1 ≤ (c₂ + 1) * (n + 1) ^ d₂ := by
    have : (c₂ + 1) * (n + 1) ^ d₂ = c₂ * (n + 1) ^ d₂ + (n + 1) ^ d₂ := by ring
    omega
  have hpow := Nat.pow_le_pow_left hm1 d₁
  rw [Nat.mul_pow, ← Nat.pow_mul] at hpow
  calc c₁ * (m + 1) ^ d₁
      ≤ c₁ * ((c₂ + 1) ^ d₁ * (n + 1) ^ (d₂ * d₁)) := Nat.mul_le_mul_left c₁ hpow
    _ = (c₁ * (c₂ + 1) ^ d₁) * (n + 1) ^ (d₂ * d₁) := by ring

private theorem poly_mono_deg {c d₁ d₂ n : Nat} (hd : d₁ ≤ d₂) :
    c * (n + 1) ^ d₁ ≤ c * (n + 1) ^ d₂ :=
  Nat.mul_le_mul_left c (Nat.pow_le_pow_right (Nat.succ_pos n) hd)

private theorem list_sum_le_mul {α : Type} (f : α → Nat) (M : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, f x ≤ M) → (xs.map f).sum ≤ xs.length * M
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs := list_sum_le_mul f M xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

private theorem list_flatMap_length_le {α β : Type} (f : α → List β) (M : Nat) :
    ∀ xs : List α, (∀ x ∈ xs, (f x).length ≤ M) → (xs.flatMap f).length ≤ xs.length * M
  | [], _ => Nat.zero_le _
  | x :: xs, h => by
    have hx := h x (List.mem_cons_self ..)
    have hxs := list_flatMap_length_le f M xs fun y hy => h y (List.mem_cons_of_mem _ hy)
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]; omega

private theorem poly_range_loop_helper {eB : OracleWordProg} {p : OracleBoolProg}
    {cB dB cp dp : Nat}
    (ihB : ∀ A x, (evalW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      stepsW A eB x ≤ cB * (x.length + 1) ^ dB ∧
      (queriesW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      ∀ q ∈ queriesW A eB x, q.length ≤ cB * (x.length + 1) ^ dB)
    (ihp : ∀ A x, stepsB A p x ≤ cp * (x.length + 1) ^ dp ∧
      (queriesB A p x).length ≤ cp * (x.length + 1) ^ dp ∧
      ∀ q ∈ queriesB A p x, q.length ≤ cp * (x.length + 1) ^ dp) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsW A eB x + 1 + ((List.range (evalW A eB x).length).map fun i =>
        stepsB A p (pairWord x (List.replicate i true)) + 1).sum ≤ c * (x.length + 1) ^ d ∧
      (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
        queriesB A p (pairWord x (List.replicate i true))).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
        queriesB A p (pairWord x (List.replicate i true))), q.length ≤ c * (x.length + 1) ^ d := by
  let D := max dB 1; let Cin := 2 + cB + 1; let Cp := cp * (Cin + 1) ^ dp; let Dp := D * dp
  refine ⟨cB + cB * (Cp + 1) + Cp + 1, D + Dp, fun A x => ?_⟩
  obtain ⟨hlB, hsB, hqlB, hqmB⟩ := ihB A x
  have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Dp : 1 ≤ (x.length + 1) ^ Dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Tot : 1 ≤ (x.length + 1) ^ (D + Dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hxD : x.length ≤ (x.length + 1) ^ D := by
    have : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_right dB 1)
    omega
  have hlBD : (evalW A eB x).length ≤ cB * (x.length + 1) ^ D :=
    hlB.trans (poly_mono_deg (Nat.le_max_left dB 1))
  have hsBD : stepsW A eB x ≤ cB * (x.length + 1) ^ (D + Dp) :=
    (hsB.trans (poly_mono_deg (Nat.le_max_left dB 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hqlBD : (queriesW A eB x).length ≤ cB * (x.length + 1) ^ (D + Dp) :=
    (hqlB.trans (poly_mono_deg (Nat.le_max_left dB 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hitem : ∀ i ∈ List.range (evalW A eB x).length,
      stepsB A p (pairWord x (List.replicate i true)) + 1 ≤ (Cp + 1) * (x.length + 1) ^ Dp ∧
      (queriesB A p (pairWord x (List.replicate i true))).length ≤ Cp * (x.length + 1) ^ Dp ∧
      ∀ q ∈ queriesB A p (pairWord x (List.replicate i true)),
        q.length ≤ Cp * (x.length + 1) ^ Dp := by
    intro i hi
    have hi' := List.mem_range.mp hi
    have hin : (pairWord x (List.replicate i true)).length ≤ Cin * (x.length + 1) ^ D := by
      simp only [pairWord_length, List.length_replicate, Cin]; nlinarith
    obtain ⟨hs, hql, hqm⟩ := ihp A (pairWord x (List.replicate i true))
    have hcp := poly_comp_le (c₁ := cp) (d₁ := dp) hin
    refine ⟨?_, hql.trans hcp, fun q hq => (hqm q hq).trans hcp⟩
    have hscp : stepsB A p (pairWord x (List.replicate i true)) ≤ Cp * (x.length + 1) ^ Dp := hs.trans hcp
    have : (Cp + 1) * (x.length + 1) ^ Dp = Cp * (x.length + 1) ^ Dp + (x.length + 1) ^ Dp := by ring
    omega
  have hsum := list_sum_le_mul (fun i => stepsB A p (pairWord x (List.replicate i true)) + 1)
    ((Cp + 1) * (x.length + 1) ^ Dp) (List.range (evalW A eB x).length) (fun i hi => (hitem i hi).1)
  have hfm := list_flatMap_length_le (fun i => queriesB A p (pairWord x (List.replicate i true)))
    (Cp * (x.length + 1) ^ Dp) (List.range (evalW A eB x).length) (fun i hi => (hitem i hi).2.1)
  rw [List.length_range] at hsum hfm
  have hprodS : (evalW A eB x).length * ((Cp + 1) * (x.length + 1) ^ Dp) ≤
      (cB * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cB * (x.length + 1) ^ D) * ((Cp + 1) * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hlBD (Nat.le_refl _)
      _ = (cB * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  have hprodQ : (evalW A eB x).length * (Cp * (x.length + 1) ^ Dp) ≤
      (cB * Cp) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cB * (x.length + 1) ^ D) * (Cp * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hlBD (Nat.le_refl _)
      _ = (cB * Cp) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  refine ⟨by nlinarith, by rw [List.length_append]; nlinarith, fun q hq => ?_⟩
  simp only [List.mem_append, List.mem_flatMap] at hq
  rcases hq with hq | ⟨i, hi, hq⟩
  · have := ((hqmB q hq).trans (poly_mono_deg (Nat.le_max_left dB 1))).trans
      (poly_mono_deg (Nat.le_add_right D Dp)); nlinarith
  · have := ((hitem i hi).2.2 q hq).trans (poly_mono_deg (Nat.le_add_left Dp D)); nlinarith

private theorem poly_entries_loop_helper {eL : OracleWordProg} {p : OracleBoolProg}
    {cL dL cp dp : Nat}
    (ihL : ∀ A x, (evalW A eL x).length ≤ cL * (x.length + 1) ^ dL ∧
      stepsW A eL x ≤ cL * (x.length + 1) ^ dL ∧
      (queriesW A eL x).length ≤ cL * (x.length + 1) ^ dL ∧
      ∀ q ∈ queriesW A eL x, q.length ≤ cL * (x.length + 1) ^ dL)
    (ihp : ∀ A x, stepsB A p x ≤ cp * (x.length + 1) ^ dp ∧
      (queriesB A p x).length ≤ cp * (x.length + 1) ^ dp ∧
      ∀ q ∈ queriesB A p x, q.length ≤ cp * (x.length + 1) ^ dp) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsW A eL x + 1 + ((decodeWordList (evalW A eL x)).map fun w =>
        stepsB A p (pairWord x w) + 1).sum ≤ c * (x.length + 1) ^ d ∧
      (queriesW A eL x ++ (decodeWordList (evalW A eL x)).flatMap fun w =>
        queriesB A p (pairWord x w)).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ (queriesW A eL x ++ (decodeWordList (evalW A eL x)).flatMap fun w =>
        queriesB A p (pairWord x w)), q.length ≤ c * (x.length + 1) ^ d := by
  let D := max dL 1; let Cin := 2 + cL + 1; let Cp := cp * (Cin + 1) ^ dp; let Dp := D * dp
  refine ⟨cL + cL * (Cp + 1) + Cp + 1, D + Dp, fun A x => ?_⟩
  obtain ⟨hlL, hsL, hqlL, hqmL⟩ := ihL A x
  have h1D : 1 ≤ (x.length + 1) ^ D := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Dp : 1 ≤ (x.length + 1) ^ Dp := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Tot : 1 ≤ (x.length + 1) ^ (D + Dp) := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hxD : x.length ≤ (x.length + 1) ^ D := by
    have : x.length + 1 ≤ (x.length + 1) ^ D := by
      simpa using Nat.pow_le_pow_right (Nat.succ_pos x.length) (Nat.le_max_right dL 1)
    omega
  have hlLD : (evalW A eL x).length ≤ cL * (x.length + 1) ^ D :=
    hlL.trans (poly_mono_deg (Nat.le_max_left dL 1))
  have hdecLen : (decodeWordList (evalW A eL x)).length ≤ cL * (x.length + 1) ^ D :=
    (decodeWordList_length_le _).trans hlLD
  have hsLD : stepsW A eL x ≤ cL * (x.length + 1) ^ (D + Dp) :=
    (hsL.trans (poly_mono_deg (Nat.le_max_left dL 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hqlLD : (queriesW A eL x).length ≤ cL * (x.length + 1) ^ (D + Dp) :=
    (hqlL.trans (poly_mono_deg (Nat.le_max_left dL 1))).trans (poly_mono_deg (Nat.le_add_right D Dp))
  have hitem : ∀ w ∈ decodeWordList (evalW A eL x),
      stepsB A p (pairWord x w) + 1 ≤ (Cp + 1) * (x.length + 1) ^ Dp ∧
      (queriesB A p (pairWord x w)).length ≤ Cp * (x.length + 1) ^ Dp ∧
      ∀ q ∈ queriesB A p (pairWord x w), q.length ≤ Cp * (x.length + 1) ^ Dp := by
    intro w hw
    have hwl := (decodeWordList_mem_length_le hw).trans hlLD
    have hin : (pairWord x w).length ≤ Cin * (x.length + 1) ^ D := by
      simp only [pairWord_length, Cin]; nlinarith
    obtain ⟨hs, hql, hqm⟩ := ihp A (pairWord x w)
    have hcp := poly_comp_le (c₁ := cp) (d₁ := dp) hin
    refine ⟨?_, hql.trans hcp, fun q hq => (hqm q hq).trans hcp⟩
    have hscp : stepsB A p (pairWord x w) ≤ Cp * (x.length + 1) ^ Dp := hs.trans hcp
    have : (Cp + 1) * (x.length + 1) ^ Dp = Cp * (x.length + 1) ^ Dp + (x.length + 1) ^ Dp := by ring
    omega
  have hsum := list_sum_le_mul (fun w => stepsB A p (pairWord x w) + 1)
    ((Cp + 1) * (x.length + 1) ^ Dp) (decodeWordList (evalW A eL x)) (fun w hw => (hitem w hw).1)
  have hfm := list_flatMap_length_le (fun w => queriesB A p (pairWord x w))
    (Cp * (x.length + 1) ^ Dp) (decodeWordList (evalW A eL x)) (fun w hw => (hitem w hw).2.1)
  have hprodS : (decodeWordList (evalW A eL x)).length * ((Cp + 1) * (x.length + 1) ^ Dp) ≤
      (cL * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cL * (x.length + 1) ^ D) * ((Cp + 1) * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hdecLen (Nat.le_refl _)
      _ = (cL * (Cp + 1)) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  have hprodQ : (decodeWordList (evalW A eL x)).length * (Cp * (x.length + 1) ^ Dp) ≤
      (cL * Cp) * (x.length + 1) ^ (D + Dp) := by
    calc _ ≤ (cL * (x.length + 1) ^ D) * (Cp * (x.length + 1) ^ Dp) :=
          Nat.mul_le_mul hdecLen (Nat.le_refl _)
      _ = (cL * Cp) * (x.length + 1) ^ (D + Dp) := by rw [Nat.pow_add]; ring
  refine ⟨by nlinarith, by rw [List.length_append]; nlinarith, fun q hq => ?_⟩
  simp only [List.mem_append, List.mem_flatMap] at hq
  rcases hq with hq | ⟨w, hw, hq⟩
  · have := ((hqmL q hq).trans (poly_mono_deg (Nat.le_max_left dL 1))).trans
      (poly_mono_deg (Nat.le_add_right D Dp)); nlinarith
  · have := ((hitem w hw).2.2 q hq).trans (poly_mono_deg (Nat.le_add_left Dp D)); nlinarith

private theorem poly_un_word {e₁ : OracleWordProg} {c d : Nat}
    (ih : ∀ A x, (evalW A e₁ x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e₁ x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e₁ x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e₁ x, q.length ≤ c * (x.length + 1) ^ d)
    (e : OracleWordProg) (k₁ k₀ : Nat)
    (hL : ∀ A x, (evalW A e x).length ≤ k₁ * (evalW A e₁ x).length + k₀)
    (hS : ∀ A x, stepsW A e x ≤ stepsW A e₁ x + k₁ * (evalW A e₁ x).length + k₀)
    (hQ : ∀ A x, queriesW A e x = queriesW A e₁ x) :
    ∃ c' d' : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      stepsW A e x ≤ c' * (x.length + 1) ^ d' ∧
      (queriesW A e x).length ≤ c' * (x.length + 1) ^ d' ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c' * (x.length + 1) ^ d' := by
  refine ⟨(k₁ + 1) * c + k₀, d, fun A x => ?_⟩
  obtain ⟨hl, hs, hql, hqm⟩ := ih A x
  have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hLe := hL A x; have hSe := hS A x; have hQe := hQ A x
  exact ⟨by nlinarith, by nlinarith, by rw [hQe]; nlinarith,
    fun q hq => by rw [hQe] at hq; have := hqm q hq; nlinarith⟩

private theorem poly_bin_word {e₁ e₂ : OracleWordProg} {c₁ d₁ c₂ d₂ : Nat}
    (ih₁ : ∀ A x, (evalW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      stepsW A e₁ x ≤ c₁ * (x.length + 1) ^ d₁ ∧
      (queriesW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      ∀ q ∈ queriesW A e₁ x, q.length ≤ c₁ * (x.length + 1) ^ d₁)
    (ih₂ : ∀ A x, (evalW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      stepsW A e₂ x ≤ c₂ * (x.length + 1) ^ d₂ ∧
      (queriesW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      ∀ q ∈ queriesW A e₂ x, q.length ≤ c₂ * (x.length + 1) ^ d₂)
    (e : OracleWordProg) (k₁ k₂ k₀ : Nat)
    (hL : ∀ A x, (evalW A e x).length ≤
      k₁ * (evalW A e₁ x).length + k₂ * (evalW A e₂ x).length + k₀)
    (hS : ∀ A x, stepsW A e x ≤
      stepsW A e₁ x + stepsW A e₂ x + k₁ * (evalW A e₁ x).length +
        k₂ * (evalW A e₂ x).length + k₀)
    (hQ : ∀ A x, queriesW A e x = queriesW A e₁ x ++ queriesW A e₂ x) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d := by
  refine ⟨(k₁ + 1) * c₁ + (k₂ + 1) * c₂ + k₀, max d₁ d₂, fun A x => ?_⟩
  obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
  have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hL1 := hl1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hQ1 := hql1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hL2 := hl2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hQ2 := hql2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hLe := hL A x; have hSe := hS A x; have hQe := hQ A x
  refine ⟨by nlinarith, by nlinarith, by rw [hQe, List.length_append]; nlinarith, fun q hq => ?_⟩
  rw [hQe, List.mem_append] at hq
  rcases hq with hq | hq
  · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
  · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith

private theorem poly_bin_bool {e₁ e₂ : OracleWordProg} {c₁ d₁ c₂ d₂ : Nat}
    (ih₁ : ∀ A x, (evalW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      stepsW A e₁ x ≤ c₁ * (x.length + 1) ^ d₁ ∧
      (queriesW A e₁ x).length ≤ c₁ * (x.length + 1) ^ d₁ ∧
      ∀ q ∈ queriesW A e₁ x, q.length ≤ c₁ * (x.length + 1) ^ d₁)
    (ih₂ : ∀ A x, (evalW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      stepsW A e₂ x ≤ c₂ * (x.length + 1) ^ d₂ ∧
      (queriesW A e₂ x).length ≤ c₂ * (x.length + 1) ^ d₂ ∧
      ∀ q ∈ queriesW A e₂ x, q.length ≤ c₂ * (x.length + 1) ^ d₂)
    (p : OracleBoolProg) (k₁ k₂ k₀ : Nat)
    (hS : ∀ A x, stepsB A p x ≤
      stepsW A e₁ x + stepsW A e₂ x + k₁ * (evalW A e₁ x).length +
        k₂ * (evalW A e₂ x).length + k₀)
    (hQ : ∀ A x, queriesB A p x = queriesW A e₁ x ++ queriesW A e₂ x) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsB A p x ≤ c * (x.length + 1) ^ d ∧
      (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d := by
  refine ⟨(k₁ + 1) * c₁ + (k₂ + 1) * c₂ + k₀, max d₁ d₂, fun A x => ?_⟩
  obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
  have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hL1 := hl1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hQ1 := hql1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
  have hL2 := hl2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hQ2 := hql2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
  have hSe := hS A x; have hQe := hQ A x
  refine ⟨by nlinarith, by rw [hQe, List.length_append]; nlinarith, fun q hq => ?_⟩
  rw [hQe, List.mem_append] at hq
  rcases hq with hq | hq
  · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
  · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith

private theorem poly_iterBounded_helper {eS eB eI eStep : OracleWordProg}
    {cS dS cB dB cI dI cSt dSt : Nat}
    (ihS : ∀ A x, (evalW A eS x).length ≤ cS * (x.length + 1) ^ dS ∧
      stepsW A eS x ≤ cS * (x.length + 1) ^ dS ∧
      (queriesW A eS x).length ≤ cS * (x.length + 1) ^ dS ∧
      ∀ q ∈ queriesW A eS x, q.length ≤ cS * (x.length + 1) ^ dS)
    (ihB : ∀ A x, (evalW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      stepsW A eB x ≤ cB * (x.length + 1) ^ dB ∧
      (queriesW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      ∀ q ∈ queriesW A eB x, q.length ≤ cB * (x.length + 1) ^ dB)
    (ihI : ∀ A x, (evalW A eI x).length ≤ cI * (x.length + 1) ^ dI ∧
      stepsW A eI x ≤ cI * (x.length + 1) ^ dI ∧
      (queriesW A eI x).length ≤ cI * (x.length + 1) ^ dI ∧
      ∀ q ∈ queriesW A eI x, q.length ≤ cI * (x.length + 1) ^ dI)
    (ihSt : ∀ A x, (evalW A eStep x).length ≤ cSt * (x.length + 1) ^ dSt ∧
      stepsW A eStep x ≤ cSt * (x.length + 1) ^ dSt ∧
      (queriesW A eStep x).length ≤ cSt * (x.length + 1) ^ dSt ∧
      ∀ q ∈ queriesW A eStep x, q.length ≤ cSt * (x.length + 1) ^ dSt) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A (.iterBounded eS eB eI eStep) x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A (.iterBounded eS eB eI eStep) x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A (.iterBounded eS eB eI eStep) x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A (.iterBounded eS eB eI eStep) x, q.length ≤ c * (x.length + 1) ^ d := by
  let D := max (max dS dB) (max dI 1)
  let Cin := 4 + 2 * cS + cB + 3
  let Cst := cSt * (Cin + 1) ^ dSt
  let Dst := max D (D * dSt)
  refine ⟨cS + cB + cI + cS * (Cst + cB + 1) + Cst + cB + 1, D + Dst, fun A x => ?_⟩
  obtain ⟨hlS, hsS, hqlS, hqmS⟩ := ihS A x
  obtain ⟨hlB, hsB, hqlB, hqmB⟩ := ihB A x
  obtain ⟨_, hsI, hqlI, hqmI⟩ := ihI A x
  set K := (evalW A eS x).length
  set B := (evalW A eB x).length
  set init := evalW A eI x
  set PD := (x.length + 1) ^ D
  set PDst := (x.length + 1) ^ Dst
  set PT := (x.length + 1) ^ (D + Dst)
  have h1D : 1 ≤ PD := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Dst : 1 ≤ PDst := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have h1Tot : 1 ≤ PT := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hdS : dS ≤ D := le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have hdB : dB ≤ D := le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
  have hdI : dI ≤ D := le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hKD : K ≤ cS * PD := hlS.trans (poly_mono_deg hdS)
  have hBD : B ≤ cB * PD := hlB.trans (poly_mono_deg hdB)
  have hBDst : B ≤ cB * PDst := hBD.trans (poly_mono_deg (Nat.le_max_left _ _))
  have hxD : x.length ≤ PD := by
    have : x.length + 1 ≤ PD := by
      simpa [PD] using Nat.pow_le_pow_right (Nat.succ_pos x.length)
        (le_trans (Nat.le_max_right dI 1) (Nat.le_max_right _ _))
    omega
  have hstep_bd : ∀ (i : Nat) (acc : Word), i < K → acc.length ≤ B →
      stepsW A eStep (pairWord (pairWord x (List.replicate i true)) acc) ≤ Cst * PDst ∧
      (queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc)).length ≤ Cst * PDst ∧
      ∀ q ∈ queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc),
        q.length ≤ Cst * PDst := by
    intro i acc hi hacc
    have hin : (pairWord (pairWord x (List.replicate i true)) acc).length ≤ Cin * PD := by
      have hdist : Cin * PD = 4 * PD + 2 * (cS * PD) + cB * PD + 3 * PD := by
        dsimp only [Cin]; ring
      simp only [pairWord_length, List.length_replicate]; omega
    obtain ⟨_, hs', hql', hqm'⟩ := ihSt A (pairWord (pairWord x (List.replicate i true)) acc)
    have hcp : cSt * ((pairWord (pairWord x (List.replicate i true)) acc).length + 1) ^ dSt ≤
        Cst * PDst := (poly_comp_le (c₁ := cSt) (d₁ := dSt) hin).trans
      (poly_mono_deg (Nat.le_max_right D (D * dSt)))
    exact ⟨hs'.trans hcp, hql'.trans hcp, fun q hq => (hqm' q hq).trans hcp⟩
  have hloop_bd : ∀ k ≤ K,
      runIterSteps
        (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (fun i acc => stepsW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        B k init ≤ k * ((Cst + cB + 1) * PDst) + B + 1 ∧
      (runIterQueries
        (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (fun i acc => queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        B k init).length ≤ k * (Cst * PDst) ∧
      ∀ q ∈ runIterQueries
        (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (fun i acc => queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        B k init, q.length ≤ Cst * PDst := by
    intro k hk
    induction k with
    | zero => simp [runIterSteps, runIterQueries]
    | succ k ihk =>
      obtain ⟨ihs, ihql, ihqm⟩ := ihk (by omega)
      obtain ⟨hs', hql', hqm'⟩ := hstep_bd k _ (by omega) (runIter_length_le _ B k init)
      have hstep : stepsW A eStep (pairWord (pairWord x (List.replicate k true))
          (runIter (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
            B k init)) + B + 1 ≤ (Cst + cB + 1) * PDst := by
        have hdist1 : (Cst + cB + 1) * PDst = Cst * PDst + cB * PDst + PDst := by ring
        rw [hdist1]
        exact Nat.add_le_add (Nat.add_le_add hs' hBDst) h1Dst
      refine ⟨?_, ?_, ?_⟩
      · simp only [runIterSteps, Nat.succ_mul]
        calc runIterSteps _ _ B k init + stepsW A eStep _ + B + 1
            = runIterSteps _ _ B k init + (stepsW A eStep _ + B + 1) := by ring
          _ ≤ (k * ((Cst + cB + 1) * PDst) + B + 1) + (Cst + cB + 1) * PDst :=
              Nat.add_le_add ihs hstep
          _ = k * ((Cst + cB) * PDst + PDst) + ((Cst + cB) * PDst + PDst) + B + 1 := by ring
      · simp only [runIterQueries, List.length_append, Nat.succ_mul]
        exact Nat.add_le_add ihql hql'
      · intro q hq; simp only [runIterQueries, List.mem_append] at hq
        rcases hq with hq | hq
        · exact ihqm q hq
        · exact hqm' q hq
  obtain ⟨hlS', hlQ', hlM'⟩ := hloop_bd K (Nat.le_refl K)
  have hKprod : K * ((Cst + cB + 1) * PDst) ≤ (cS * (Cst + cB + 1)) * PT := by
    calc _ ≤ (cS * PD) * ((Cst + cB + 1) * PDst) := Nat.mul_le_mul hKD (Nat.le_refl _)
      _ = (cS * (Cst + cB + 1)) * PT := by dsimp only [PD, PDst, PT]; rw [Nat.pow_add]; ring
  have hKprodQ : K * (Cst * PDst) ≤ (cS * Cst) * PT := by
    calc _ ≤ (cS * PD) * (Cst * PDst) := Nat.mul_le_mul hKD (Nat.le_refl _)
      _ = (cS * Cst) * PT := by dsimp only [PD, PDst, PT]; rw [Nat.pow_add]; ring
  have hupS : stepsW A eS x ≤ cS * PT :=
    (hsS.trans (poly_mono_deg hdS)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hupB : stepsW A eB x ≤ cB * PT :=
    (hsB.trans (poly_mono_deg hdB)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hupI : stepsW A eI x ≤ cI * PT :=
    (hsI.trans (poly_mono_deg hdI)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hupBT : B ≤ cB * PT := hBD.trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hqS : (queriesW A eS x).length ≤ cS * PT :=
    (hqlS.trans (poly_mono_deg hdS)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hqB : (queriesW A eB x).length ≤ cB * PT :=
    (hqlB.trans (poly_mono_deg hdB)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hqI : (queriesW A eI x).length ≤ cI * PT :=
    (hqlI.trans (poly_mono_deg hdI)).trans (poly_mono_deg (Nat.le_add_right D Dst))
  have hdistT : (cS + cB + cI + cS * (Cst + cB + 1) + Cst + cB + 1) * PT =
      cS * PT + cB * PT + cI * PT + (cS * (Cst + cB + 1)) * PT + Cst * PT + cB * PT + PT := by ring
  have hCstLe : (cS * Cst) * PT ≤ (cS * (Cst + cB + 1)) * PT :=
    Nat.mul_le_mul_right PT (Nat.mul_le_mul_left cS (by omega))
  refine ⟨(runIter_length_le _ B K init).trans (by omega), ?_, ?_, fun q hq => ?_⟩
  · change stepsW A eS x + stepsW A eB x + stepsW A eI x +
      runIterSteps
        (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (fun i acc => stepsW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        B K init ≤ (cS + cB + cI + cS * (Cst + cB + 1) + Cst + cB + 1) * PT
    omega
  · change (queriesW A eS x ++ queriesW A eB x ++ queriesW A eI x ++
      runIterQueries
        (fun i acc => evalW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        (fun i acc => queriesW A eStep (pairWord (pairWord x (List.replicate i true)) acc))
        B K init).length ≤ (cS + cB + cI + cS * (Cst + cB + 1) + Cst + cB + 1) * PT
    simp only [List.length_append]; omega
  simp only [queriesW, List.mem_append] at hq
  rcases hq with ((hq | hq) | hq) | hq
  · have hq' : q.length ≤ cS * PT :=
      ((hqmS q hq).trans (poly_mono_deg hdS)).trans (poly_mono_deg (Nat.le_add_right D Dst))
    omega
  · have hq' : q.length ≤ cB * PT :=
      ((hqmB q hq).trans (poly_mono_deg hdB)).trans (poly_mono_deg (Nat.le_add_right D Dst))
    omega
  · have hq' : q.length ≤ cI * PT :=
      ((hqmI q hq).trans (poly_mono_deg hdI)).trans (poly_mono_deg (Nat.le_add_right D Dst))
    omega
  · have hq' : q.length ≤ Cst * PT := (hlM' q hq).trans (poly_mono_deg (Nat.le_add_left Dst D))
    omega

private theorem poly_countGe_helper {eB eT : OracleWordProg} {p : OracleBoolProg}
    {cB dB cT dT cp dp : Nat}
    (ihB : ∀ A x, (evalW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      stepsW A eB x ≤ cB * (x.length + 1) ^ dB ∧
      (queriesW A eB x).length ≤ cB * (x.length + 1) ^ dB ∧
      ∀ q ∈ queriesW A eB x, q.length ≤ cB * (x.length + 1) ^ dB)
    (ihT : ∀ A x, (evalW A eT x).length ≤ cT * (x.length + 1) ^ dT ∧
      stepsW A eT x ≤ cT * (x.length + 1) ^ dT ∧
      (queriesW A eT x).length ≤ cT * (x.length + 1) ^ dT ∧
      ∀ q ∈ queriesW A eT x, q.length ≤ cT * (x.length + 1) ^ dT)
    (ihp : ∀ A x, stepsB A p x ≤ cp * (x.length + 1) ^ dp ∧
      (queriesB A p x).length ≤ cp * (x.length + 1) ^ dp ∧
      ∀ q ∈ queriesB A p x, q.length ≤ cp * (x.length + 1) ^ dp) :
    ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsB A (.countGe eB eT p) x ≤ c * (x.length + 1) ^ d ∧
      (queriesB A (.countGe eB eT p) x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesB A (.countGe eB eT p) x, q.length ≤ c * (x.length + 1) ^ d := by
  obtain ⟨cR, dR, hR⟩ := poly_range_loop_helper ihB ihp
  refine ⟨cR + cT, max dR dT, fun A x => ?_⟩
  obtain ⟨hRs, hRq, hRm⟩ := hR A x
  obtain ⟨_, hsT, hqT, hmT⟩ := ihT A x
  set P := (x.length + 1) ^ max dR dT
  have hRs' : stepsW A eB x + 1 + ((List.range (evalW A eB x).length).map fun i =>
      stepsB A p (pairWord x (List.replicate i true)) + 1).sum ≤ cR * P :=
    hRs.trans (poly_mono_deg (Nat.le_max_left dR dT))
  have hRq' : (queriesW A eB x ++ (List.range (evalW A eB x).length).flatMap fun i =>
      queriesB A p (pairWord x (List.replicate i true))).length ≤ cR * P :=
    hRq.trans (poly_mono_deg (Nat.le_max_left dR dT))
  have hsT' : stepsW A eT x ≤ cT * P := hsT.trans (poly_mono_deg (Nat.le_max_right dR dT))
  have hqT' : (queriesW A eT x).length ≤ cT * P := hqT.trans (poly_mono_deg (Nat.le_max_right dR dT))
  have hdist : (cR + cT) * P = cR * P + cT * P := by ring
  refine ⟨by simp only [stepsB]; omega,
    by simp only [queriesB, List.length_append] at hRq' ⊢; omega, fun q hq => ?_⟩
  simp only [queriesB, List.mem_append] at hq
  rcases hq with (hq | hq) | hq
  · have h1 : q.length ≤ cR * P :=
      (hRm q (List.mem_append_left _ hq)).trans (poly_mono_deg (Nat.le_max_left dR dT))
    omega
  · have h1 : q.length ≤ cT * P := (hmT q hq).trans (poly_mono_deg (Nat.le_max_right dR dT))
    omega
  · have h1 : q.length ≤ cR * P :=
      (hRm q (List.mem_append_right _ hq)).trans (poly_mono_deg (Nat.le_max_left dR dT))
    omega

/-- **Automatic Uniform Polynomial Bounds (`poly_bounds_mutual`):**
Every concrete `OracleWordProg` and `OracleBoolProg` enjoys uniform (oracle-independent) polynomial
bounds on output length, elementary step count, query count, and every issued query's length. -/
theorem poly_bounds_mutual :
    (∀ e : OracleWordProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d) ∧
    (∀ p : OracleBoolProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      stepsB A p x ≤ c * (x.length + 1) ^ d ∧
      (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d) := by
  have hW : ∀ e : OracleWordProg, ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
      (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
      stepsW A e x ≤ c * (x.length + 1) ^ d ∧
      (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
      ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
        (evalW A e x).length ≤ c * (x.length + 1) ^ d ∧
        stepsW A e x ≤ c * (x.length + 1) ^ d ∧
        (queriesW A e x).length ≤ c * (x.length + 1) ^ d ∧
        ∀ q ∈ queriesW A e x, q.length ≤ c * (x.length + 1) ^ d)
      (motive_2 := fun p => ∃ c d : Nat, ∀ (A : Word → Bool) (x : Word),
        stepsB A p x ≤ c * (x.length + 1) ^ d ∧
        (queriesB A p x).length ≤ c * (x.length + 1) ^ d ∧
        ∀ q ∈ queriesB A p x, q.length ≤ c * (x.length + 1) ^ d)
      ⟨1, 1, fun _ x => ⟨by simp [evalW], by simp [stepsW], by simp [queriesW], fun _ h => by cases h⟩⟩
      (fun w => ⟨w.length + 1, 0, fun _ _ => ⟨by simp [evalW], by simp [stepsW],
        by simp [queriesW], fun _ h => by cases h⟩⟩)
      -- append
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.append e₁ e₂) 1 1 1
        (fun A x => by simp [evalW]) (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- pair
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.pair e₁ e₂) 2 1 1
        (fun A x => by simp [evalW]) (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- fst, snd
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.fst e₁) 1 1
        (fun A x => by simp only [evalW]; exact (fstWord_length_le _).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.snd e₁) 1 1
        (fun A x => by simp only [evalW]; exact (sndWord_length_le _).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- takeLen, dropLen
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.takeLen e₁ e₂) 1 1 1
        (fun A x => by simp only [evalW, List.length_take]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.dropLen e₁ e₂) 1 1 1
        (fun A x => by simp only [evalW, List.length_drop]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- unaryMul
      (fun e₁ e₂ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨c₁ + c₂ + c₁ * c₂ + 1, d₁ + d₂, fun A x => by
        obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ (d₁ + d₂) := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
        have hQ1 := hql1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
        have hQ2 := hql2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
        have hprod : (evalW A e₁ x).length * (evalW A e₂ x).length ≤
            (c₁ * c₂) * (x.length + 1) ^ (d₁ + d₂) := by
          calc _ ≤ (c₁ * (x.length + 1) ^ d₁) * (c₂ * (x.length + 1) ^ d₂) := Nat.mul_le_mul hl1 hl2
            _ = (c₁ * c₂) * (x.length + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
        refine ⟨by simp [evalW]; nlinarith, by simp [stepsW]; nlinarith,
          by simp [queriesW]; nlinarith, fun q hq => ?_⟩
        simp only [queriesW, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_add_right d₁ d₂)); nlinarith
        · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_add_left d₂ d₁)); nlinarith⟩)
      -- polyPad
      (fun cp dp e₁ ⟨c, d, ih⟩ => ⟨c + cp * (c + 1) ^ dp + 1, max d (d * dp), fun A x => by
        obtain ⟨hl, hs, hql, hqm⟩ := ih A x
        set P := (x.length + 1) ^ max d (d * dp)
        have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hcomp : cp * ((evalW A e₁ x).length + 1) ^ dp ≤ (cp * (c + 1) ^ dp) * P :=
          (poly_comp_le hl).trans (poly_mono_deg (Nat.le_max_right _ _))
        have hS : stepsW A e₁ x ≤ c * P := hs.trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        have hQ : (queriesW A e₁ x).length ≤ c * P := hql.trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        have hdist : (c + cp * (c + 1) ^ dp + 1) * P = c * P + (cp * (c + 1) ^ dp) * P + P := by ring
        refine ⟨by simp only [evalW, List.length_replicate]; omega,
          by simp only [stepsW]; omega,
          by simp only [queriesW]; omega, fun q hq => ?_⟩
        have hqm' : q.length ≤ c * P := (hqm q hq).trans (poly_mono_deg (Nat.le_max_left d (d * dp)))
        omega⟩)
      -- wordXor
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.wordXor e₁ e₂) 1 0 1
        (fun A x => by simp only [evalW, wordXor_length]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- leadingOnes
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.leadingOnes e₁) 1 1
        (fun A x => by
          have htw : ((evalW A e₁ x).takeWhile (· == true)).length ≤ (evalW A e₁ x).length :=
            List.Sublist.length_le (List.takeWhile_prefix _).sublist
          simp only [evalW, List.length_replicate]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- nthEntry
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_word ih₁ ih₂ (.nthEntry e₁ e₂) 1 0 1
        (fun A x => by
          simp only [evalW]
          cases hg : (decodeWordList (evalW A e₁ x))[(evalW A e₂ x).length]? with
          | none => simp
          | some w =>
            simp only [Option.getD_some]
            exact (decodeWordList_mem_length_le (List.mem_of_getElem? hg)).trans (by omega))
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- binMul
      (fun e₁ e₂ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ =>
        ⟨c₁ + c₂ + (c₁ + 1) * (c₂ + 1) + 1, d₁ + d₂, fun A x => by
          obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
          have h1 : 1 ≤ (x.length + 1) ^ (d₁ + d₂) := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have h1d1 : 1 ≤ (x.length + 1) ^ d₁ := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have h1d2 : 1 ≤ (x.length + 1) ^ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hlt : bitsToNat (evalW A e₁ x) * bitsToNat (evalW A e₂ x) <
              2 ^ ((evalW A e₁ x).length + (evalW A e₂ x).length) := by
            rw [Nat.pow_add]; exact Nat.mul_lt_mul'' (bitsToNat_lt_two_pow _) (bitsToNat_lt_two_pow _)
          have hblen := natToBits_length_le_of_lt hlt
          have hprod : ((evalW A e₁ x).length + 1) * ((evalW A e₂ x).length + 1) ≤
              ((c₁ + 1) * (c₂ + 1)) * (x.length + 1) ^ (d₁ + d₂) := by
            have ha1 : (evalW A e₁ x).length + 1 ≤ (c₁ + 1) * (x.length + 1) ^ d₁ := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            have ha2 : (evalW A e₂ x).length + 1 ≤ (c₂ + 1) * (x.length + 1) ^ d₂ := by
              rw [Nat.add_mul, Nat.one_mul]; omega
            calc _ ≤ ((c₁ + 1) * (x.length + 1) ^ d₁) * ((c₂ + 1) * (x.length + 1) ^ d₂) :=
                  Nat.mul_le_mul ha1 ha2
              _ = ((c₁ + 1) * (c₂ + 1)) * (x.length + 1) ^ (d₁ + d₂) := by rw [Nat.pow_add]; ring
          have hL1 := hl1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
          have hL2 := hl2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
          have hS1 := hs1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
          have hS2 := hs2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
          have hQ1 := hql1.trans (poly_mono_deg (Nat.le_add_right d₁ d₂))
          have hQ2 := hql2.trans (poly_mono_deg (Nat.le_add_left d₂ d₁))
          refine ⟨by simp only [evalW]; nlinarith, by simp only [stepsW]; nlinarith,
            by simp [queriesW]; nlinarith, fun q hq => ?_⟩
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_add_right d₁ d₂)); nlinarith
          · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_add_left d₂ d₁)); nlinarith⟩)
      -- unaryToBin
      (fun e₁ ⟨_, _, ih⟩ => poly_un_word ih (.unaryToBin e₁) 1 1
        (fun A x => by
          have hblen := natToBits_length_le_of_lt (Nat.lt_two_pow_self (n := (evalW A e₁ x).length))
          simp only [evalW]; omega)
        (fun A x => by simp [stepsW]) (fun _ _ => rfl))
      -- iterBounded
      (fun _ _ _ _ ⟨_, _, ihS⟩ ⟨_, _, ihB⟩ ⟨_, _, ihI⟩ ⟨_, _, ihSt⟩ =>
        poly_iterBounded_helper ihS ihB ihI ihSt)
      -- ite
      (fun b e₁ e₂ ⟨cb, db, ihb⟩ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ =>
        ⟨cb + c₁ + c₂ + 1, max db (max d₁ d₂), fun A x => by
          obtain ⟨hsb, hqlb, hqmb⟩ := ihb A x
          obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A x
          obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
          set P := (x.length + 1) ^ max db (max d₁ d₂)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hsb' : stepsB A b x ≤ cb * P := hsb.trans (poly_mono_deg (Nat.le_max_left db (max d₁ d₂)))
          have hqb' : (queriesB A b x).length ≤ cb * P := hqlb.trans (poly_mono_deg (Nat.le_max_left db (max d₁ d₂)))
          have hl1' : (evalW A e₁ x).length ≤ c₁ * P :=
            hl1.trans (poly_mono_deg (le_trans (Nat.le_max_left d₁ d₂) (Nat.le_max_right db _)))
          have hs1' : stepsW A e₁ x ≤ c₁ * P :=
            hs1.trans (poly_mono_deg (le_trans (Nat.le_max_left d₁ d₂) (Nat.le_max_right db _)))
          have hq1' : (queriesW A e₁ x).length ≤ c₁ * P :=
            hql1.trans (poly_mono_deg (le_trans (Nat.le_max_left d₁ d₂) (Nat.le_max_right db _)))
          have hl2' : (evalW A e₂ x).length ≤ c₂ * P :=
            hl2.trans (poly_mono_deg (le_trans (Nat.le_max_right d₁ d₂) (Nat.le_max_right db _)))
          have hs2' : stepsW A e₂ x ≤ c₂ * P :=
            hs2.trans (poly_mono_deg (le_trans (Nat.le_max_right d₁ d₂) (Nat.le_max_right db _)))
          have hq2' : (queriesW A e₂ x).length ≤ c₂ * P :=
            hql2.trans (poly_mono_deg (le_trans (Nat.le_max_right d₁ d₂) (Nat.le_max_right db _)))
          have hdist : (cb + c₁ + c₂ + 1) * P = cb * P + c₁ * P + c₂ * P + P := by ring
          refine ⟨by simp only [evalW]; split_ifs <;> omega,
            by simp only [stepsW]; split_ifs <;> omega,
            by simp only [queriesW, List.length_append]; split_ifs <;> omega, fun q hq => ?_⟩
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · have : q.length ≤ cb * P := (hqmb q hq).trans (poly_mono_deg (Nat.le_max_left db (max d₁ d₂)))
            omega
          · split_ifs at hq
            · have : q.length ≤ c₁ * P :=
                (hqm1 q hq).trans (poly_mono_deg (le_trans (Nat.le_max_left d₁ d₂) (Nat.le_max_right db _)))
              omega
            · have : q.length ≤ c₂ * P :=
                (hqm2 q hq).trans (poly_mono_deg (le_trans (Nat.le_max_right d₁ d₂) (Nat.le_max_right db _)))
              omega⟩)
      -- comp (word)
      (fun e₁ e₂ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ =>
        ⟨c₂ + c₁ * (c₂ + 1) ^ d₁ + 1, max d₂ (d₂ * d₁), fun A x => by
          obtain ⟨hl2, hs2, hql2, hqm2⟩ := ih₂ A x
          obtain ⟨hl1, hs1, hql1, hqm1⟩ := ih₁ A (evalW A e₂ x)
          set P := (x.length + 1) ^ max d₂ (d₂ * d₁)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hcp : c₁ * ((evalW A e₂ x).length + 1) ^ d₁ ≤ (c₁ * (c₂ + 1) ^ d₁) * P :=
            (poly_comp_le (c₁ := c₁) (d₁ := d₁) hl2).trans (poly_mono_deg (Nat.le_max_right d₂ _))
          have hs2' : stepsW A e₂ x ≤ c₂ * P := hs2.trans (poly_mono_deg (Nat.le_max_left d₂ _))
          have hq2' : (queriesW A e₂ x).length ≤ c₂ * P := hql2.trans (poly_mono_deg (Nat.le_max_left d₂ _))
          have hdist : (c₂ + c₁ * (c₂ + 1) ^ d₁ + 1) * P =
              c₂ * P + (c₁ * (c₂ + 1) ^ d₁) * P + P := by ring
          refine ⟨by simp only [evalW]; have := hl1.trans hcp; omega,
            by simp only [stepsW]; have := hs1.trans hcp; omega,
            by simp only [queriesW, List.length_append]; have := hql1.trans hcp; omega,
            fun q hq => ?_⟩
          simp only [queriesW, List.mem_append] at hq
          rcases hq with hq | hq
          · have : q.length ≤ c₂ * P := (hqm2 q hq).trans (poly_mono_deg (Nat.le_max_left d₂ _))
            omega
          · have : q.length ≤ (c₁ * (c₂ + 1) ^ d₁) * P := (hqm1 q hq).trans hcp
            omega⟩)
      -- Bool: const
      (fun _ => ⟨1, 0, fun _ _ => ⟨by simp [stepsB], by simp [queriesB], fun _ h => by cases h⟩⟩)
      -- Bool: eq, leLen, bitAt
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_bool ih₁ ih₂ (.eq e₁ e₂) 1 1 1
        (fun A x => by simp [stepsB]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_bool ih₁ ih₂ (.leLen e₁ e₂) 1 1 1
        (fun A x => by simp [stepsB]) (fun _ _ => rfl))
      (fun e₁ e₂ ⟨_, _, ih₁⟩ ⟨_, _, ih₂⟩ => poly_bin_bool ih₁ ih₂ (.bitAt e₁ e₂) 1 0 1
        (fun A x => by simp [stepsB]) (fun _ _ => rfl))
      -- Bool: not
      (fun _ ⟨c, d, ih⟩ => ⟨c + 1, d, fun A x => by
        obtain ⟨hs, hql, hqm⟩ := ih A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        exact ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith,
          fun q hq => by have := hqm q hq; nlinarith⟩⟩)
      -- Bool: and
      (fun _ _ ⟨c₁, d₁, ih₁⟩ ⟨c₂, d₂, ih₂⟩ => ⟨c₁ + c₂ + 1, max d₁ d₂, fun A x => by
        obtain ⟨hs1, hql1, hqm1⟩ := ih₁ A x; obtain ⟨hs2, hql2, hqm2⟩ := ih₂ A x
        have h1 : 1 ≤ (x.length + 1) ^ max d₁ d₂ := Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hS1 := hs1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hQ1 := hql1.trans (poly_mono_deg (Nat.le_max_left d₁ d₂))
        have hS2 := hs2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        have hQ2 := hql2.trans (poly_mono_deg (Nat.le_max_right d₁ d₂))
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append] at hq
        rcases hq with hq | hq
        · have := (hqm1 q hq).trans (poly_mono_deg (Nat.le_max_left d₁ d₂)); nlinarith
        · have := (hqm2 q hq).trans (poly_mono_deg (Nat.le_max_right d₁ d₂)); nlinarith⟩)
      -- Bool: query
      (fun _ ⟨c, d, ih⟩ => ⟨2 * c + 1, d, fun A x => by
        obtain ⟨hl, hs, hql, hqm⟩ := ih A x
        have h1 : 1 ≤ (x.length + 1) ^ d := Nat.one_le_pow _ _ (Nat.succ_pos _)
        refine ⟨by simp [stepsB]; nlinarith, by simp [queriesB]; nlinarith, fun q hq => ?_⟩
        simp only [queriesB, List.mem_append, List.mem_singleton] at hq
        rcases hq with hq | rfl
        · have := hqm q hq; nlinarith
        · nlinarith⟩)
      -- Bool: allRange, xorRange
      (fun _ _ ⟨_, _, ihB⟩ ⟨_, _, ihp⟩ => poly_range_loop_helper ihB ihp)
      (fun _ _ ⟨_, _, ihB⟩ ⟨_, _, ihp⟩ => poly_range_loop_helper ihB ihp)
      -- Bool: countGe
      (fun _ _ _ ⟨_, _, ihB⟩ ⟨_, _, ihT⟩ ⟨_, _, ihp⟩ => poly_countGe_helper ihB ihT ihp)
      -- Bool: allEntries
      (fun _ _ ⟨_, _, ihL⟩ ⟨_, _, ihp⟩ => poly_entries_loop_helper ihL ihp)
      -- Bool: comp
      (fun _ e₁ ⟨cp, dp, ihp⟩ ⟨ce, de, ihe⟩ =>
        ⟨ce + cp * (ce + 1) ^ dp + 1, max de (de * dp), fun A x => by
          obtain ⟨hle, hse, hqle, hqme⟩ := ihe A x
          obtain ⟨hsp, hqlp, hqmp⟩ := ihp A (evalW A e₁ x)
          set P := (x.length + 1) ^ max de (de * dp)
          have h1 : 1 ≤ P := Nat.one_le_pow _ _ (Nat.succ_pos _)
          have hcp : cp * ((evalW A e₁ x).length + 1) ^ dp ≤ (cp * (ce + 1) ^ dp) * P :=
            (poly_comp_le (c₁ := cp) (d₁ := dp) hle).trans (poly_mono_deg (Nat.le_max_right de _))
          have hse' : stepsW A e₁ x ≤ ce * P := hse.trans (poly_mono_deg (Nat.le_max_left de _))
          have hqe' : (queriesW A e₁ x).length ≤ ce * P := hqle.trans (poly_mono_deg (Nat.le_max_left de _))
          have hdist : (ce + cp * (ce + 1) ^ dp + 1) * P =
              ce * P + (cp * (ce + 1) ^ dp) * P + P := by ring
          refine ⟨by simp only [stepsB]; have := hsp.trans hcp; omega,
            by simp only [queriesB, List.length_append]; have := hqlp.trans hcp; omega,
            fun q hq => ?_⟩
          simp only [queriesB, List.mem_append] at hq
          rcases hq with hq | hq
          · have : q.length ≤ ce * P := (hqme q hq).trans (poly_mono_deg (Nat.le_max_left de _))
            omega
          · have : q.length ≤ (cp * (ce + 1) ^ dp) * P := (hqmp q hq).trans hcp
            omega⟩)
      e
  refine ⟨hW, fun p => ?_⟩
  obtain ⟨c, d, h⟩ := hW (.ite p (.const []) (.const []))
  refine ⟨c, d, fun A x => ?_⟩
  obtain ⟨_, hs, hql, hqm⟩ := h A x
  simp only [stepsW, queriesW, List.length_append] at hs hql hqm
  exact ⟨by omega, by omega, fun q hq => hqm q (List.mem_append_left _ hq)⟩

/-- Helper reassociating `pairWord (pairWord ctx x) y` to `pairWord ctx (pairWord x y)`. -/
def reassocCtx : OracleWordProg :=
  .pair (.fst (.fst .id)) (.pair (.snd (.fst .id)) (.snd .id))

/-- `reassocCtx` is syntactically oracle-free. -/
theorem reassocCtx_oracleFree : IsOracleFreeW reassocCtx := by
  simp [reassocCtx, IsOracleFreeW]

@[simp] private theorem evalW_reassocCtx (A : Word → Bool) (ctx x y : Word) :
    evalW A reassocCtx (pairWord (pairWord ctx x) y) = pairWord ctx (pairWord x y) := by
  simp [reassocCtx, evalW]

mutual
  /-- Environment-passing oracle substitution for `OracleWordProg`: replaces `.query e` with
  `oracleProg (pairWord ctx (substW e))` on inputs `pairWord ctx x`. -/
  def substW (oracleProg : OracleBoolProg) : OracleWordProg → OracleWordProg
    | .id => .snd .id
    | .const w => .const w
    | .append e₁ e₂ => .append (substW oracleProg e₁) (substW oracleProg e₂)
    | .pair e₁ e₂ => .pair (substW oracleProg e₁) (substW oracleProg e₂)
    | .fst e => .fst (substW oracleProg e)
    | .snd e => .snd (substW oracleProg e)
    | .takeLen eB e => .takeLen (substW oracleProg eB) (substW oracleProg e)
    | .dropLen eB e => .dropLen (substW oracleProg eB) (substW oracleProg e)
    | .unaryMul e₁ e₂ => .unaryMul (substW oracleProg e₁) (substW oracleProg e₂)
    | .polyPad c d e => .polyPad c d (substW oracleProg e)
    | .wordXor e₁ e₂ => .wordXor (substW oracleProg e₁) (substW oracleProg e₂)
    | .leadingOnes e => .leadingOnes (substW oracleProg e)
    | .nthEntry eL eI => .nthEntry (substW oracleProg eL) (substW oracleProg eI)
    | .binMul e₁ e₂ => .binMul (substW oracleProg e₁) (substW oracleProg e₂)
    | .unaryToBin e => .unaryToBin (substW oracleProg e)
    | .iterBounded eS eB eI eStep =>
      let stepArg : OracleWordProg :=
        .pair (.fst (.fst (.fst .id)))
          (.pair (.pair (.snd (.fst (.fst .id))) (.snd (.fst .id))) (.snd .id))
      .iterBounded (substW oracleProg eS) (substW oracleProg eB) (substW oracleProg eI)
        (.comp (substW oracleProg eStep) stepArg)
    | .ite b e₁ e₂ => .ite (substB oracleProg b) (substW oracleProg e₁) (substW oracleProg e₂)
    | .comp e₁ e₂ => .comp (substW oracleProg e₁) (.pair (.fst .id) (substW oracleProg e₂))

  /-- Environment-passing oracle substitution for `OracleBoolProg`. -/
  def substB (oracleProg : OracleBoolProg) : OracleBoolProg → OracleBoolProg
    | .const b => .const b
    | .eq e₁ e₂ => .eq (substW oracleProg e₁) (substW oracleProg e₂)
    | .leLen e₁ e₂ => .leLen (substW oracleProg e₁) (substW oracleProg e₂)
    | .bitAt eW eI => .bitAt (substW oracleProg eW) (substW oracleProg eI)
    | .not p => .not (substB oracleProg p)
    | .and p₁ p₂ => .and (substB oracleProg p₁) (substB oracleProg p₂)
    | .query e => .comp oracleProg (.pair (.fst .id) (substW oracleProg e))
    | .allRange eB p => .allRange (substW oracleProg eB) (.comp (substB oracleProg p) reassocCtx)
    | .xorRange eB p => .xorRange (substW oracleProg eB) (.comp (substB oracleProg p) reassocCtx)
    | .countGe eB eT p =>
      .countGe (substW oracleProg eB) (substW oracleProg eT)
        (.comp (substB oracleProg p) reassocCtx)
    | .allEntries eL p => .allEntries (substW oracleProg eL) (.comp (substB oracleProg p) reassocCtx)
    | .comp p e => .comp (substB oracleProg p) (.pair (.fst .id) (substW oracleProg e))
end

/-- `substW`/`substB` preserve syntactic oracle-freeness when `oracleProg` is oracle-free. -/
theorem subst_oracleFree_mutual {op : OracleBoolProg} (hop : IsOracleFreeB op) :
    (∀ e : OracleWordProg, IsOracleFreeW (substW op e)) ∧
    (∀ p : OracleBoolProg, IsOracleFreeB (substB op p)) := by
  have hW : ∀ e : OracleWordProg, IsOracleFreeW (substW op e) := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => IsOracleFreeW (substW op e))
      (motive_2 := fun p => IsOracleFreeB (substB op p))
      trivial (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih)
      (fun _ _ _ _ ihS ihB ihI ihSt => ⟨ihS, ihB, ihI, ihSt, ⟨trivial, ⟨⟨trivial, trivial⟩, trivial⟩⟩⟩)
      (fun _ _ _ ihb ih₁ ih₂ => ⟨ihb, ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, trivial, ih₂⟩)
      (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ⟨hop, trivial, ih⟩)
      (fun _ _ ihB ihp => ⟨ihB, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ ihB ihp => ⟨ihB, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ _ ihB ihT ihp => ⟨ihB, ihT, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ ihL ihp => ⟨ihL, ihp, reassocCtx_oracleFree⟩)
      (fun _ _ ihp ihe => ⟨ihp, trivial, ihe⟩)
      e
  exact ⟨hW, fun p => (hW (.ite p (.const []) (.const []))).1⟩

/-- Exact denotational correctness of `substW`/`substB` under any base oracle `A`. -/
theorem eval_subst_mutual (A : Word → Bool) (op : OracleBoolProg) (ctx : Word) :
    (∀ (e : OracleWordProg) (x : Word),
      evalW A (substW op e) (pairWord ctx x) =
        evalW (fun q => evalB A op (pairWord ctx q)) e x) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      evalB A (substB op p) (pairWord ctx x) =
        evalB (fun q => evalB A op (pairWord ctx q)) p x) := by
  let O : Word → Bool := fun q => evalB A op (pairWord ctx q)
  have hW : ∀ (e : OracleWordProg) (x : Word),
      evalW A (substW op e) (pairWord ctx x) = evalW O e x := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, evalW A (substW op e) (pairWord ctx x) = evalW O e x)
      (motive_2 := fun p => ∀ x, evalB A (substB op p) (pairWord ctx x) = evalB O p x)
      (fun _ => by simp [substW, evalW]) (fun _ _ => rfl)
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ _ ih x => by simp [substW, evalW, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substW, evalW, ih x])
      (fun eS eB eI eStep ihS ihB ihI ihStep x => by
        simp only [substW, evalW, ihS x, ihB x, ihI x]
        have hstep : ∀ i acc,
            evalW A (substW op eStep) (pairWord ctx (pairWord (pairWord x (List.replicate i true)) acc)) =
              evalW O eStep (pairWord (pairWord x (List.replicate i true)) acc) := fun i acc => ihStep _
        have hloop : ∀ k,
            runIter (fun i acc => evalW A (.comp (substW op eStep)
                (.pair (.fst (.fst (.fst .id)))
                  (.pair (.pair (.snd (.fst (.fst .id))) (.snd (.fst .id))) (.snd .id))))
                (pairWord (pairWord (pairWord ctx x) (List.replicate i true)) acc))
              (evalW O eB x).length k (evalW O eI x) =
            runIter (fun i acc => evalW O eStep (pairWord (pairWord x (List.replicate i true)) acc))
              (evalW O eB x).length k (evalW O eI x) := by
          intro k; induction k with
          | zero => rfl
          | succ k ihk =>
            rw [runIter, runIter, ihk]
            simp only [evalW, fstWord_pairWord, sndWord_pairWord, hstep]
        exact hloop _)
      (fun _ _ _ ihb ih₁ ih₂ x => by simp [substW, evalW, ihb x, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substW, evalW, ih₂ x, ih₁])
      (fun _ _ => rfl)
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substB, evalB, ih x])
      (fun _ _ ih₁ ih₂ x => by simp [substB, evalB, ih₁ x, ih₂ x])
      (fun _ ih x => by simp [substB, evalB, evalW, ih x, O])
      (fun _ _ ihB ihp x => by
        simp only [substB, evalB, ihB x, evalW_reassocCtx]
        exact list_all_congr fun i _ => ihp _)
      (fun _ _ ihB ihp x => by
        simp only [substB, evalB, ihB x, evalW_reassocCtx]
        exact list_foldl_xor_congr false fun i _ => ihp _)
      (fun _ _ _ ihB ihT ihp x => by
        simp only [substB, evalB, ihB x, ihT x, evalW_reassocCtx]
        congr 1; exact congrArg (_ ≤ ·) (list_countP_congr fun i _ => ihp _))
      (fun _ _ ihL ihp x => by
        simp only [substB, evalB, ihL x, evalW_reassocCtx]
        exact list_all_congr fun w _ => ihp _)
      (fun _ _ ihp ihe x => by simp [substB, evalB, evalW, ihe x, ihp])
      e
  refine ⟨hW, fun p x => ?_⟩
  have heq := hW (.ite p (.const [true]) (.const [false])) x
  simp only [substW, evalW] at heq
  cases h1 : evalB A (substB op p) (pairWord ctx x) <;>
    cases h2 : evalB O p x <;> simp [h1, h2] at heq ⊢

mutual
  /-- Exact query-trace verification compiler for `OracleWordProg`: returns `true` on `pairWord ctx x`
  iff every query in `queriesW (oracleOf ctx) e x` satisfies `cq (pairWord ctx q) = true`. -/
  def checkQueriesW (op cq : OracleBoolProg) : OracleWordProg → OracleBoolProg
    | .id => .const true
    | .const _ => .const true
    | .append e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .pair e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .fst e => checkQueriesW op cq e
    | .snd e => checkQueriesW op cq e
    | .takeLen eB e => .and (checkQueriesW op cq eB) (checkQueriesW op cq e)
    | .dropLen eB e => .and (checkQueriesW op cq eB) (checkQueriesW op cq e)
    | .unaryMul e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .polyPad _ _ e => checkQueriesW op cq e
    | .wordXor e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .leadingOnes e => checkQueriesW op cq e
    | .nthEntry eL eI => .and (checkQueriesW op cq eL) (checkQueriesW op cq eI)
    | .binMul e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .unaryToBin e => checkQueriesW op cq e
    | .iterBounded eS eB eI eStep =>
      let eB' := substW op eB
      let boundPlus3 : OracleWordProg := .append (.const [true, true, true]) eB'
      let initState : OracleWordProg := .pair (.const [true]) (.takeLen eB' (substW op eI))
      let baseCtxX : OracleWordProg := .fst (.fst .id)
      let ctxE : OracleWordProg := .fst baseCtxX
      let xE : OracleWordProg := .snd baseCtxX
      let iE : OracleWordProg := .snd (.fst .id)
      let stateE : OracleWordProg := .snd .id
      let okPrev : OracleBoolProg := .bitAt (.fst stateE) (.const [])
      let accPrev : OracleWordProg := .snd stateE
      let stepArg : OracleWordProg := .pair ctxE (.pair (.pair xE iE) accPrev)
      let okNext : OracleBoolProg := .and okPrev (.comp (checkQueriesW op cq eStep) stepArg)
      let accNext : OracleWordProg :=
        .takeLen (.comp eB' baseCtxX) (.comp (substW op eStep) stepArg)
      let stepProg : OracleWordProg :=
        .pair (.ite okNext (.const [true]) (.const [false])) accNext
      let loopRes : OracleWordProg := .iterBounded (substW op eS) boundPlus3 initState stepProg
      .and (.and (.and (checkQueriesW op cq eS) (checkQueriesW op cq eB))
        (checkQueriesW op cq eI)) (.bitAt (.fst loopRes) (.const []))
    | .ite b e₁ e₂ =>
      .and (checkQueriesB op cq b)
        (bOr (.and (substB op b) (checkQueriesW op cq e₁))
          (.and (.not (substB op b)) (checkQueriesW op cq e₂)))
    | .comp e₁ e₂ =>
      .and (checkQueriesW op cq e₂)
        (.comp (checkQueriesW op cq e₁) (.pair (.fst .id) (substW op e₂)))

  /-- Exact query-trace verification compiler for `OracleBoolProg`. -/
  def checkQueriesB (op cq : OracleBoolProg) : OracleBoolProg → OracleBoolProg
    | .const _ => .const true
    | .eq e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .leLen e₁ e₂ => .and (checkQueriesW op cq e₁) (checkQueriesW op cq e₂)
    | .bitAt eW eI => .and (checkQueriesW op cq eW) (checkQueriesW op cq eI)
    | .not p => checkQueriesB op cq p
    | .and p₁ p₂ => .and (checkQueriesB op cq p₁) (checkQueriesB op cq p₂)
    | .query e => .and (checkQueriesW op cq e) (.comp cq (.pair (.fst .id) (substW op e)))
    | .allRange eB p =>
      .and (checkQueriesW op cq eB)
        (.allRange (substW op eB) (.comp (checkQueriesB op cq p) reassocCtx))
    | .xorRange eB p =>
      .and (checkQueriesW op cq eB)
        (.allRange (substW op eB) (.comp (checkQueriesB op cq p) reassocCtx))
    | .countGe eB eT p =>
      .and (.and (checkQueriesW op cq eB) (checkQueriesW op cq eT))
        (.allRange (substW op eB) (.comp (checkQueriesB op cq p) reassocCtx))
    | .allEntries eL p =>
      .and (checkQueriesW op cq eL)
        (.allEntries (substW op eL) (.comp (checkQueriesB op cq p) reassocCtx))
    | .comp p e =>
      .and (checkQueriesW op cq e)
        (.comp (checkQueriesB op cq p) (.pair (.fst .id) (substW op e)))
end

/-- `checkQueriesW`/`checkQueriesB` are syntactically oracle-free whenever `op` and `cq` are. -/
theorem checkQueries_oracleFree_mutual {op cq : OracleBoolProg}
    (hop : IsOracleFreeB op) (hcq : IsOracleFreeB cq) :
    (∀ e : OracleWordProg, IsOracleFreeB (checkQueriesW op cq e)) ∧
    (∀ p : OracleBoolProg, IsOracleFreeB (checkQueriesB op cq p)) := by
  have hsub := subst_oracleFree_mutual hop
  have hW : ∀ e : OracleWordProg, IsOracleFreeB (checkQueriesW op cq e) := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => IsOracleFreeB (checkQueriesW op cq e))
      (motive_2 := fun p => IsOracleFreeB (checkQueriesB op cq p))
      trivial (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ ih => ih)
      (fun eS eB eI eStep ihS ihB ihI ihSt => by
        simp [checkQueriesW, IsOracleFreeW, IsOracleFreeB, ihS, ihB, ihI, ihSt,
          hsub.1 eS, hsub.1 eB, hsub.1 eI, hsub.1 eStep])
      (fun b _ _ ihb ih₁ ih₂ => ⟨ihb, ⟨hsub.2 b, ih₁⟩, hsub.2 b, ih₂⟩)
      (fun _ e₂ ih₁ ih₂ => ⟨ih₂, ih₁, trivial, hsub.1 e₂⟩)
      (fun _ => trivial)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩) (fun _ ih => ih)
      (fun _ _ ih₁ ih₂ => ⟨ih₁, ih₂⟩)
      (fun e ih => ⟨ih, hcq, trivial, hsub.1 e⟩)
      (fun eB _ ihB ihp => ⟨ihB, hsub.1 eB, ihp, reassocCtx_oracleFree⟩)
      (fun eB _ ihB ihp => ⟨ihB, hsub.1 eB, ihp, reassocCtx_oracleFree⟩)
      (fun eB _ _ ihB ihT ihp => ⟨⟨ihB, ihT⟩, hsub.1 eB, ihp, reassocCtx_oracleFree⟩)
      (fun eL _ ihL ihp => ⟨ihL, hsub.1 eL, ihp, reassocCtx_oracleFree⟩)
      (fun _ e ihp ihe => ⟨ihe, ihp, trivial, hsub.1 e⟩)
      e
  exact ⟨hW, fun p => (hW (.ite p (.const []) (.const []))).1⟩

/-- Exact denotational correctness of `checkQueriesW`/`checkQueriesB`. -/
theorem eval_checkQueries_mutual (op cq : OracleBoolProg) (ctx : Word) :
    (∀ (e : OracleWordProg) (x : Word),
      evalB emptyOracle (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW (fun q => evalB emptyOracle op (pairWord ctx q)) e x,
          evalB emptyOracle cq (pairWord ctx q) = true) ∧
    (∀ (p : OracleBoolProg) (x : Word),
      evalB emptyOracle (checkQueriesB op cq p) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesB (fun q => evalB emptyOracle op (pairWord ctx q)) p x,
          evalB emptyOracle cq (pairWord ctx q) = true) := by
  let O : Word → Bool := fun q => evalB emptyOracle op (pairWord ctx q)
  have hsub := eval_subst_mutual emptyOracle op ctx
  have hW : ∀ (e : OracleWordProg) (x : Word),
      evalB emptyOracle (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW O e x, evalB emptyOracle cq (pairWord ctx q) = true := fun e =>
    OracleWordProg.rec
      (motive_1 := fun e => ∀ x, evalB emptyOracle (checkQueriesW op cq e) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesW O e x, evalB emptyOracle cq (pairWord ctx q) = true)
      (motive_2 := fun p => ∀ x, evalB emptyOracle (checkQueriesB op cq p) (pairWord ctx x) = true ↔
        ∀ q ∈ queriesB O p x, evalB emptyOracle cq (pairWord ctx q) = true)
      (fun _ => by simp [checkQueriesW, evalB, queriesW])
      (fun _ _ => by simp [checkQueriesW, evalB, queriesW])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x) (fun _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesW, evalB, queriesW, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x)
      -- iterBounded
      (fun eS eB eI eStep ihS ihB ihI ihSt x => by
        let B := (evalW O eB x).length
        let init := evalW O eI x
        let stepFn : Nat → Word → Word := fun i acc =>
          evalW O eStep (pairWord (pairWord x (List.replicate i true)) acc)
        let stepQ : Nat → Word → List Word := fun i acc =>
          queriesW O eStep (pairWord (pairWord x (List.replicate i true)) acc)
        have hinv : ∀ k : Nat,
            ∃ ok : Bool,
              runIter (fun i st =>
                  let okP := (fstWord st)[0]?.getD false
                  let accP := sndWord st
                  let okN := okP && evalB emptyOracle (checkQueriesW op cq eStep)
                    (pairWord ctx (pairWord (pairWord x (List.replicate i true)) accP))
                  let accN := (evalW emptyOracle (substW op eStep)
                    (pairWord ctx (pairWord (pairWord x (List.replicate i true)) accP))).take B
                  pairWord (if okN then [true] else [false]) accN)
                (3 + B) k (pairWord [true] (init.take B)) =
                pairWord [ok] (runIter stepFn B k init) ∧
              (ok = true ↔ ∀ q ∈ runIterQueries stepFn stepQ B k init,
                evalB emptyOracle cq (pairWord ctx q) = true) := by
          intro k; induction k with
          | zero =>
            refine ⟨true, ?_, by simp [runIterQueries]⟩
            simp only [runIter]
            rw [List.take_of_length_le (by simp [List.length_take]; omega)]
          | succ k ihk =>
            rcases ihk with ⟨ok, hst, hok⟩
            let acc := runIter stepFn B k init
            let okN := ok && evalB emptyOracle (checkQueriesW op cq eStep)
              (pairWord ctx (pairWord (pairWord x (List.replicate k true)) acc))
            refine ⟨okN, ?_, ?_⟩
            · simp only [runIter, hst, fstWord_pairWord, sndWord_pairWord, List.getElem?_cons_zero,
                Option.getD_some]
              have haccEq : (evalW emptyOracle (substW op eStep)
                  (pairWord ctx (pairWord (pairWord x (List.replicate k true)) acc))).take B =
                  (stepFn k acc).take B := by rw [hsub.1 eStep]
              have hbit : (if okN then [true] else [false]) = [okN] := by cases okN <;> rfl
              rw [haccEq, hbit, List.take_of_length_le (by simp [List.length_take]; omega)]
            · simp only [okN, Bool.and_eq_true, hok, ihSt, runIterQueries, List.mem_append,
                or_imp, forall_and, acc, stepQ]
        obtain ⟨ok, hloop, hok⟩ := hinv (evalW O eS x).length
        simp only [checkQueriesW, evalB, evalW, hsub.1 eS, hsub.1 eB, hsub.1 eI, List.length_append,
          fstWord_pairWord, sndWord_pairWord]
        have h3 : ([true, true, true] : Word).length = 3 := rfl
        have h0 : ([] : Word).length = 0 := rfl
        rw [h3, h0]
        change (((evalB emptyOracle (checkQueriesW op cq eS) (pairWord ctx x) &&
            evalB emptyOracle (checkQueriesW op cq eB) (pairWord ctx x)) &&
            evalB emptyOracle (checkQueriesW op cq eI) (pairWord ctx x)) &&
            (fstWord (runIter (fun i st =>
                let okP := (fstWord st)[0]?.getD false
                let accP := sndWord st
                let okN := okP && evalB emptyOracle (checkQueriesW op cq eStep)
                  (pairWord ctx (pairWord (pairWord x (List.replicate i true)) accP))
                let accN := (evalW emptyOracle (substW op eStep)
                  (pairWord ctx (pairWord (pairWord x (List.replicate i true)) accP))).take B
                pairWord (if okN then [true] else [false]) accN)
              (3 + B) (evalW O eS x).length (pairWord [true] (init.take B))))[0]?.getD false) = true ↔ _
        rw [hloop, fstWord_pairWord, List.getElem?_cons_zero, Option.getD_some]
        simp only [Bool.and_eq_true, ihS x, ihB x, ihI x, hok, queriesW, List.mem_append,
          or_imp, forall_and, and_assoc]; rfl)
      -- ite
      (fun b _ _ ihb ih₁ ih₂ x => by
        simp only [checkQueriesW, evalB, evalB_bOr, hsub.2 b, queriesW, List.mem_append,
          Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', ihb x, ih₁ x, ih₂ x]
        cases hb : evalB O b x <;> simp [or_imp, forall_and])
      -- comp (word)
      (fun _ e₂ ih₁ ih₂ x => by
        simp only [checkQueriesW, evalB, evalW, hsub.1 e₂, fstWord_pairWord, queriesW,
          List.mem_append, Bool.and_eq_true, ih₂ x, ih₁, or_imp, forall_and]; rfl)
      -- Bool cases
      (fun _ _ => by simp [checkQueriesB, evalB, queriesB])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun _ ih x => ih x)
      (fun _ _ ih₁ ih₂ x => by simp [checkQueriesB, evalB, queriesB, ih₁ x, ih₂ x, or_imp, forall_and])
      (fun e ih x => by
        simp only [checkQueriesB, evalB, evalW, hsub.1 e, fstWord_pairWord, queriesB,
          List.mem_append, List.mem_singleton, Bool.and_eq_true, ih x, or_imp, forall_and,
          forall_eq]; rfl)
      (fun eB _ ihB ihp x => by
        simp only [checkQueriesB, evalB, hsub.1 eB, evalW_reassocCtx, queriesB, List.mem_append,
          List.mem_flatMap, List.mem_range, List.all_eq_true, Bool.and_eq_true, ihB x, ihp,
          or_imp, forall_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun q ⟨i, hi, hq⟩ => h2 i hi q hq⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun i hi q hq => h2 q ⟨i, hi, hq⟩⟩⟩)
      (fun eB _ ihB ihp x => by
        simp only [checkQueriesB, evalB, hsub.1 eB, evalW_reassocCtx, queriesB, List.mem_append,
          List.mem_flatMap, List.mem_range, List.all_eq_true, Bool.and_eq_true, ihB x, ihp,
          or_imp, forall_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun q ⟨i, hi, hq⟩ => h2 i hi q hq⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun i hi q hq => h2 q ⟨i, hi, hq⟩⟩⟩)
      (fun eB _ _ ihB ihT ihp x => by
        simp only [checkQueriesB, evalB, hsub.1 eB, evalW_reassocCtx, queriesB, List.mem_append,
          List.mem_flatMap, List.mem_range, List.all_eq_true, Bool.and_eq_true, ihB x, ihT x, ihp,
          or_imp, forall_and]
        exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun q ⟨i, hi, hq⟩ => h3 i hi q hq⟩,
          fun ⟨⟨h1, h2⟩, h3⟩ => ⟨⟨h1, h2⟩, fun i hi q hq => h3 q ⟨i, hi, hq⟩⟩⟩)
      (fun eL _ ihL ihp x => by
        simp only [checkQueriesB, evalB, hsub.1 eL, evalW_reassocCtx, queriesB, List.mem_append,
          List.mem_flatMap, List.all_eq_true, Bool.and_eq_true, ihL x, ihp, or_imp, forall_and]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun q ⟨w, hw, hq⟩ => h2 w hw q hq⟩,
          fun ⟨h1, h2⟩ => ⟨h1, fun w hw q hq => h2 q ⟨w, hw, hq⟩⟩⟩)
      (fun _ e ihp ihe x => by
        simp only [checkQueriesB, evalB, evalW, hsub.1 e, fstWord_pairWord, queriesB,
          List.mem_append, Bool.and_eq_true, ihe x, ihp, or_imp, forall_and]; rfl)
      e
  refine ⟨hW, fun p x => ?_⟩
  have heq := hW (.ite p (.const []) (.const [])) x
  simp only [checkQueriesW, evalB, evalB_bOr, queriesW, List.mem_append, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true'] at heq
  cases evalB O p x <;> simpa using heq

/-! ## Section 3: Concrete Clocked Complexity Classes (`P`, `NP`, `AM`, `Σ_k^P`, `Π_k^P`, `PH`, `L_k`) -/

/-- Bounded alternating quantifier semantics for concrete clocked `OracleBoolProg` verifiers. -/
def evalAlt (A : Word → Bool) (p : OracleBoolProg) (m : Nat) : Nat → Bool → Word → Prop
  | 0, _, x => evalB A p x = true
  | k + 1, true, x => ∃ w : Word, w.length ≤ m ∧ evalAlt A p m k false (pairWord x w)
  | k + 1, false, x => ∀ w : Word, w.length ≤ m → evalAlt A p m k true (pairWord x w)

/-- Relativized `Σ_k^{P, A}` over concrete clocked `OracleBoolProg` verifiers. -/
def InSigmaK (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (c d : Nat),
    ∀ x : Word, L x = true ↔ evalAlt A p (c * (x.length + 1) ^ d) k true x

/-- Relativized `Π_k^{P, A}` over concrete clocked `OracleBoolProg` verifiers. -/
def InPiK (k : Nat) (A : Word → Bool) (L : Word → Bool) : Prop :=
  ∃ (p : OracleBoolProg) (c d : Nat),
    ∀ x : Word, L x = true ↔ evalAlt A p (c * (x.length + 1) ^ d) k false x

/-- Relativized `P^A = Σ_0^{P, A}`. -/
abbrev InP (A : Word → Bool) (L : Word → Bool) : Prop := InSigmaK 0 A L

/-- Relativized `NP^A = Σ_1^{P, A}`. -/
abbrev InNP (A : Word → Bool) (L : Word → Bool) : Prop := InSigmaK 1 A L

/-- Relativized `co-NP^A = Π_1^{P, A}`. -/
abbrev InCoNP (A : Word → Bool) (L : Word → Bool) : Prop := InPiK 1 A L

/-- Relativized `Σ_2^{P, A}`. -/
abbrev InSigma2 (A : Word → Bool) (L : Word → Bool) : Prop := InSigmaK 2 A L

/-- Relativized `Π_2^{P, A}`. -/
abbrev InPi2 (A : Word → Bool) (L : Word → Bool) : Prop := InPiK 2 A L

/-- Named alias for relativized `Σ_2^{P, A}`. -/
abbrev InSigma2Oracle (A : Word → Bool) (L : Word → Bool) : Prop := InSigmaK 2 A L

/-- Unrelativized `P`. -/
abbrev InP0 (L : Word → Bool) : Prop := InP emptyOracle L

/-- Unrelativized `NP`. -/
abbrev InNP0 (L : Word → Bool) : Prop := InNP emptyOracle L

/-- Unrelativized `co-NP`. -/
abbrev InCoNP0 (L : Word → Bool) : Prop := InCoNP emptyOracle L

/-- Unrelativized Polynomial Hierarchy `PH = ⋃_k Σ_k^P`. -/
def InPH (L : Word → Bool) : Prop := ∃ k : Nat, InSigmaK k emptyOracle L

/-- Schöning's `k`-th level of the Low Hierarchy: `L ∈ L_k` iff `Σ_k^{P, L} ⊆ Σ_k^P`. -/
def InLow (k : Nat) (L : Word → Bool) : Prop :=
  ∀ B : Word → Bool, InSigmaK k L B → InSigmaK k emptyOracle B

/-- Negating the verifier flips the quantifier polarity of `evalAlt`. -/
theorem evalAlt_not (A : Word → Bool) (p : OracleBoolProg) (m : Nat) :
    ∀ (k : Nat) (ex : Bool) (x : Word),
      evalAlt A (.not p) m k ex x ↔ ¬ evalAlt A p m k (!ex) x
  | 0, _, x => by simp [evalAlt, evalB]
  | k + 1, true, x => by
    simp only [evalAlt, Bool.not_true, evalAlt_not A p m k false, not_forall]
    constructor
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, h⟩
    · rintro ⟨w, hw, h⟩; exact ⟨w, hw, h⟩
  | k + 1, false, x => by
    simp only [evalAlt, Bool.not_false, evalAlt_not A p m k true, not_exists, not_and]
    rfl

/-- Exact complement duality: `L ∈ Π_k^{P, A} ↔ ¬ L ∈ Σ_k^{P, A}`. -/
theorem inPiK_iff_compl_inSigmaK (k : Nat) (A L : Word → Bool) :
    InPiK k A L ↔ InSigmaK k A (fun x => !L x) := by
  constructor
  · rintro ⟨p, c, d, h⟩
    refine ⟨.not p, c, d, fun x => ?_⟩
    rw [evalAlt_not]; simp [← h x]
  · rintro ⟨p, c, d, h⟩
    refine ⟨.not p, c, d, fun x => ?_⟩
    rw [evalAlt_not]; simp [← h x]

/-- Every unrelativized `Σ_k^P` language trivially belongs to `Σ_k^{P, A}` for every oracle `A`. -/
theorem inSigmaK_empty_to_oracle (k : Nat) (A L : Word → Bool)
    (h : InSigmaK k emptyOracle L) : InSigmaK k A L := by
  rcases h with ⟨p, c, d, hp⟩
  let p' : OracleBoolProg := .comp (substB (.const false) p) (.pair (.const []) .id)
  have hfree : IsOracleFreeB p' :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 p, trivial, trivial⟩
  have heq : ∀ y, evalB A p' y = evalB emptyOracle p y := fun y => by
    rw [evalB_eq_of_oracleFree hfree A emptyOracle y]
    simp only [p', evalB, evalW]
    rw [(eval_subst_mutual emptyOracle (.const false) []).2 p y]; rfl
  have halt : ∀ (j : Nat) (ex : Bool) (y : Word) (m : Nat),
      evalAlt A p' m j ex y ↔ evalAlt emptyOracle p m j ex y := by
    intro j; induction j with
    | zero => intro ex y m; simp [evalAlt, heq]
    | succ j ih =>
      intro ex y m; cases ex
      · simp only [evalAlt, ih true]
      · simp only [evalAlt, ih false]
  exact ⟨p', c, d, fun x => (hp x).trans (halt k true x _).symm⟩

/-- `InLow k L` is equivalent to full relativization invariance `Σ_k^{P, L} = Σ_k^P`. -/
theorem inLow_iff_eq (k : Nat) (L : Word → Bool) :
    InLow k L ↔ ∀ B : Word → Bool, InSigmaK k L B ↔ InSigmaK k emptyOracle B :=
  ⟨fun h B => ⟨h B, inSigmaK_empty_to_oracle k L B⟩, fun h B hB => (h B).mp hB⟩

/-- Concrete clocked Arthur–Merlin verifier `V(x, r, y)` with polynomial coin and witness bounds. -/
structure AMVerifier where
  -- Oracle-free clocked polynomial-time verifier on `pairWord (pairWord x r) y`.
  prog : BoolProg
  -- Random-coin polynomial coefficient.
  rCoeff : Nat
  -- Random-coin polynomial degree.
  rDeg : Nat
  -- Merlin-witness polynomial coefficient.
  wCoeff : Nat
  -- Merlin-witness polynomial degree.
  wDeg : Nat

/-- Random coin bit-length `rCoeff * (|x| + 1) ^ rDeg`. -/
def AMVerifier.rLen (V : AMVerifier) (x : Word) : Nat := V.rCoeff * (x.length + 1) ^ V.rDeg

/-- Merlin witness bit-length bound `wCoeff * (|x| + 1) ^ wDeg`. -/
def AMVerifier.wLen (V : AMVerifier) (x : Word) : Nat := V.wCoeff * (x.length + 1) ^ V.wDeg

/-- Acceptance predicate on fixed input `x` and Arthur random tape `r`: Merlin has a valid proof. -/
def AMVerifier.acceptsOn (V : AMVerifier) (x r : Word) : Prop :=
  ∃ y : Word, y.length ≤ V.wLen x ∧
    evalB emptyOracle V.prog.prog (pairWord (pairWord x r) y) = true

/-- Number of random tapes `r ∈ {0, 1}^{rLen x}` on which `V` has an accepting Merlin proof. -/
noncomputable def AMVerifier.acceptCount (V : AMVerifier) (x : Word) : Nat :=
  open Classical in ((wordsOfLen (V.rLen x)).filter fun r => decide (V.acceptsOn x r)).length

/-- Concrete clocked Arthur–Merlin class `AM` (completeness `≥ 2/3`, soundness `≤ 1/3`). -/
def InAM (L : Word → Bool) : Prop :=
  ∃ V : AMVerifier, ∀ x : Word,
    (L x = true → 2 * 2 ^ (V.rLen x) ≤ 3 * V.acceptCount x) ∧
    (L x = false → 3 * V.acceptCount x ≤ 2 ^ (V.rLen x))

/-- Concrete clocked `co-AM` (`L ∈ co-AM ↔ ¬ L ∈ AM`). -/
def InCoAM (L : Word → Bool) : Prop := InAM (fun x => !L x)

/-- Concrete clocked perfect-completeness `AM₁` (completeness `= 1`, soundness `≤ 1/3`). -/
def InAM1 (L : Word → Bool) : Prop :=
  ∃ V : AMVerifier, ∀ x : Word,
    (L x = true → ∀ r : Word, r.length = V.rLen x → V.acceptsOn x r) ∧
    (L x = false → 3 * V.acceptCount x ≤ 2 ^ (V.rLen x))

/-- Concrete clocked perfect-completeness `co-AM₁`. -/
def InCoAM1 (L : Word → Bool) : Prop := InAM1 (fun x => !L x)

/-- Every perfect-completeness `AM₁` language belongs to `AM`. -/
theorem inAM1_to_inAM {L : Word → Bool} (h : InAM1 L) : InAM L := by
  rcases h with ⟨V, hV⟩
  refine ⟨V, fun x => ⟨fun hx => ?_, (hV x).2⟩⟩
  have hall : V.acceptCount x = 2 ^ V.rLen x := by
    unfold AMVerifier.acceptCount; classical
    rw [List.filter_eq_self.mpr (fun r hr => by
      simp [(hV x).1 hx r ((mem_wordsOfLen_iff _ r).mp hr)]), wordsOfLen_length]
  rw [hall]; omega

/-- Every `NP` language embeds into `AM₁` (zero random coins, soundness `0`). -/
theorem inNP0_to_inAM1 {L : Word → Bool} (h : InNP0 L) : InAM1 L := by
  rcases h with ⟨p, c, d, hp⟩
  let pFree : OracleBoolProg := .comp (substB (.const false) p) (.pair (.const []) .id)
  have hpFree : IsOracleFreeB pFree :=
    ⟨(subst_oracleFree_mutual (op := .const false) trivial).2 p, trivial, trivial⟩
  let Vprog : OracleBoolProg := .comp pFree (.pair (.fst (.fst .id)) (.snd .id))
  have hVfree : IsOracleFreeB Vprog := ⟨hpFree, trivial, trivial⟩
  refine ⟨⟨⟨Vprog, hVfree⟩, 0, 0, c, d⟩, fun x => ⟨fun hx r _ => ?_, fun hx => ?_⟩⟩
  · rcases (hp x).mp hx with ⟨w, hw, hacc⟩
    refine ⟨w, hw, ?_⟩
    simp only [Vprog, pFree, evalB, evalW, fstWord_pairWord, sndWord_pairWord]
    rw [(eval_subst_mutual emptyOracle (.const false) []).2 p]; exact hacc
  · have hno : ∀ r, ¬ (AMVerifier.mk ⟨Vprog, hVfree⟩ 0 0 c d).acceptsOn x r := by
      intro r ⟨w, hw, hacc⟩
      simp only [Vprog, pFree, evalB, evalW, fstWord_pairWord, sndWord_pairWord] at hacc
      rw [(eval_subst_mutual emptyOracle (.const false) []).2 p] at hacc
      have hT := (hp x).mpr ⟨w, hw, hacc⟩; rw [hx] at hT; cases hT
    have hzero : (AMVerifier.mk ⟨Vprog, hVfree⟩ 0 0 c d).acceptCount x = 0 := by
      unfold AMVerifier.acceptCount; classical
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro r _; simp [hno r]
    rw [hzero]; simp

/-- `P ⊆ NP` via zero-length dummy witnesses. -/
theorem inP0_to_inNP0 {L : Word → Bool} (h : InP0 L) : InNP0 L := by
  rcases h with ⟨p, _, _, hp⟩
  refine ⟨.comp p (.fst .id), 0, 0, fun x => ?_⟩
  rw [hp x]; simp only [evalAlt, evalB, evalW, fstWord_pairWord]
  exact ⟨fun h1 => ⟨[], by simp, h1⟩, fun ⟨_, _, h1⟩ => h1⟩

/-- `P ⊆ co-NP` via zero-length dummy witnesses. -/
theorem inP0_to_inCoNP0 {L : Word → Bool} (h : InP0 L) : InCoNP0 L := by
  rcases h with ⟨p, _, _, hp⟩
  refine ⟨.comp p (.fst .id), 0, 0, fun x => ?_⟩
  rw [hp x]; simp only [evalAlt, evalB, evalW, fstWord_pairWord]
  exact ⟨fun h1 _ _ => h1, fun h1 => h1 [] (by simp)⟩


end PNP.Sch88
