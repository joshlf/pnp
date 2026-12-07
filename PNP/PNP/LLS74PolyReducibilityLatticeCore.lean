/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polynomial-Time Reducibility Lattice Core (Ladner–Lynch–Selman 1974)

This module constructs a concrete, step-counted, bit-charged oracle word-machine model
(`LLSProg`) over binary strings (`Word := List Bool`) and formalizes the complete lattice of
eight polynomial-time reducibilities studied by Richard E. Ladner, Nancy A. Lynch, and Alan L.
Selman (*"Comparison of polynomial-time reducibilities"*, *6th Annual ACM Symposium on Theory
of Computing (STOC '74)*, pp. 110–121, 1974, `doi:10.1145/800119.803891`; journal version
*Theor. Comput. Sci.* **1**(2):103–123, 1975):

1. **Binary Words, Self-Delimiting Pairing, Word Lists & Bijective Base-2 (`Section 1`):**
   - `Word`, `Lang`, `complLang`, `wordToBool`, `boolToWord`, `unary`/`parseUnary`,
     `pairWord`/`unpairWord`/`fstWord`/`sndWord`, `encodeWordList`/`decodeWordList`,
     bijective base-2 `succWord`/`wordToNat`/`natToWord`, and pointwise `BitwiseLe`.
2. **Concrete Clocked Oracle Word Machine (`Section 2`):**
   - `UnaryOp`, `BinOp`, `LLSProg`, concrete Gödel coding `encodeProg`/`decodeProg` with
     `decodeProg_encodeProg`, and well-founded step-counted evaluator `evalLLS`/`evalLoop`
     returning `(output, stepsUsed, queriedWords)`.
   - Operational invariants: exact step budget (`evalLLS_steps_le`), query count bound
     (`evalLLS_queries_le`), output-length and query-length bounds (`evalLLS_output_length_le`,
     `evalLLS_query_length_le`), fuel monotonicity (`evalLLS_fuel_mono`), oracle-freeness
     (`evalLLS_oracleFree`), exact queried-set extensionality (`evalLLS_oracle_ext`),
     scope-closedness (`evalLLS_closedAt`), general loop bound (`evalLoop_bound`), and
     syntactic oracle inlining (`inlineOracle`).
3. **Concrete Complexity Classes `PolyFn`, `InP`, `InNP`, `InE` & Combinators (`Section 3`):**
   - Explicit polynomial bound `polyBound c n := n ^ c + c` and exponential budget
     `expBound c n := 2 ^ (c * n + c)`.
   - Verified `PolyFn` combinator library (composition, pairing, conditionals, Boolean ops,
     encoded word-list `all`/`any`/`map`/`flatMap`, and sliced truth-table evaluation).
   - Closure laws: `inP_subset_inNP`, `inP_subset_inE`, `inP_compl`, `inE_compl`.
4. **The Complete 8-Reducibility Lattice (`Section 4`):**
   - Many-one `RedM` (`≤_m^p`), 1-truth-table `Red1TT` (`≤_{1-tt}^p`, with explicit 4-entry
     1-bit Boolean post-table `OneBitTable := {const0, id, not, const1}`), conjunctive
     `RedCTT` (`≤_{ctt}^p`), disjunctive `RedDTT` (`≤_{dtt}^p`), bounded `RedKTT k`
     (`≤_{k-tt}^p`) and `RedBTT` (`≤_{btt}^p`), positive `RedPosTT` (`≤_{pos}^p`), general
     truth-table `RedTT` (`≤_{tt}^p`), and adaptive Turing `RedT` (`≤_T^p`).
   - Reflexivity & transitivity of every transitive reducibility (`m`, `1-tt`, `ctt`, `dtt`,
     `btt`, `pos`, `tt`, `T`), quadratic composition law `RedKTT k₁ → RedKTT k₂ → RedKTT (k₁*k₂)`,
     exact equivalence `Red1TT ↔ RedKTT 1`, complementation (`Aᶜ ≤_{1-tt}^p A`), De Morgan
     duality (`RedCTT A B ↔ RedDTT Aᶜ Bᶜ`), and the unified inclusion theorem
     `red_lattice_inclusions`.
-/

set_option autoImplicit false

namespace PNP.LLS74PolyReducibilityLatticeCore

/-! ## Section 1: Binary Words, Self-Delimiting Pairing, Word Lists & Bijective Base-2 -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language over binary strings. -/
abbrev Lang := Word → Bool

/-- Complement of a binary decision language. -/
def complLang (A : Lang) : Lang := fun x => !A x

/-- Double complement of a language is itself. -/
@[simp] theorem complLang_compl (A : Lang) : complLang (complLang A) = A := by funext x; simp [complLang]

/-- Interpret the leading bit of a word as a Boolean (`true :: _` is `true`, otherwise `false`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Encode a Boolean as a 1-bit word. -/
def boolToWord (b : Bool) : Word := [b]

/-- `wordToBool` inverts `boolToWord`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by cases b <;> rfl

/-- `wordToBool [b] = b`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by cases b <;> rfl

/-- `wordToBool [] = false`. -/
@[simp] theorem wordToBool_nil : wordToBool [] = false := rfl

/-- Self-delimiting unary encoding of `n`: `n` copies of `true` followed by a `false` delimiter. -/
def unary (n : Nat) : Word := List.replicate n true ++ [false]

/-- Length of `unary n` is `n + 1`. -/
@[simp] theorem unary_length (n : Nat) : (unary n).length = n + 1 := by simp [unary]

/-- Parse a leading `unary n` prefix, returning `some (n, rest)` or `none` if malformed. -/
def parseUnary : Word → Option (Nat × Word)
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (parseUnary xs).map fun p => (p.1 + 1, p.2)

/-- `parseUnary` recovers `(n, rest)` from `unary n ++ rest`. -/
@[simp] theorem parseUnary_append (n : Nat) (rest : Word) :
    parseUnary (unary n ++ rest) = some (n, rest) := by
  induction n with
  | zero => simp [unary, parseUnary]
  | succ n ih =>
      simp only [unary, List.replicate_succ, List.cons_append, parseUnary]
      rw [show List.replicate n true ++ [false] ++ rest = unary n ++ rest from rfl, ih]
      rfl

/-- Soundness of `parseUnary`: any parsed word has canonical prefix `unary n ++ rest`. -/
theorem parseUnary_sound {xs : Word} {n : Nat} {rest : Word}
    (h : parseUnary xs = some (n, rest)) : xs = unary n ++ rest := by
  induction xs generalizing n rest with
  | nil => simp [parseUnary] at h
  | cons b xs ih =>
      cases b with
      | false =>
          simp [parseUnary] at h
          rcases h with ⟨rfl, rfl⟩; simp [unary]
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h; rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by simp [pairWord]; omega

/-- `pairWord x y` is never empty. -/
theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by intro h; have hl := congrArg List.length h; simp at hl

/-- Parse a self-delimiting pair word back into `(x, y)`. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- `unpairWord` inverts `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord; rw [List.append_assoc, parseUnary_append]
  simp

/-- Soundness of `unpairWord`: any parsed word equals `pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with | none => simp [hp] at h | some r =>
      rcases r with ⟨n, rest⟩; simp only [hp] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩
      have hxs := parseUnary_sound hp; have hlen : (rest.take n).length = n := by simp [List.length_take, hle]
      rw [hxs, pairWord, hlen, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have h1 := congrArg unpairWord h; simp at h1
  exact h1

/-- Total first projection of a paired word (`[]` on malformed inputs). -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with | some (x, _) => x | none => []

/-- Total second projection of a paired word (`[]` on malformed inputs). -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with | some (_, y) => y | none => []

/-- `fstWord` recovers the first component of `pairWord`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by simp [fstWord]

/-- `sndWord` recovers the second component of `pairWord`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with | none => simp | some r =>
      rcases r with ⟨x, y⟩; have hs := unpairWord_sound hu; simp only []; rw [hs, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with | none => simp | some r =>
      rcases r with ⟨x, y⟩; have hs := unpairWord_sound hu; simp only []; rw [hs, pairWord_length]; omega

/-- Both components of a valid `unpairWord` are strictly shorter than the paired word. -/
theorem fstWord_length_lt_of_unpair {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    x.length < xs.length := by
  have hs := unpairWord_sound h; rw [hs, pairWord_length]; omega

/-- The second component of a valid `unpairWord` is strictly shorter than the paired word. -/
theorem sndWord_length_lt_of_unpair {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    y.length < xs.length := by
  have hs := unpairWord_sound h; rw [hs, pairWord_length]; omega

/-- Encode a list of binary words via nested `pairWord`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- `encodeWordList []` is empty. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- `encodeWordList (w :: ws)` is `pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Nonempty word lists have nonempty encodings. -/
theorem encodeWordList_ne_nil {w : Word} {ws : List Word} : encodeWordList (w :: ws) ≠ [] :=
  pairWord_ne_nil w (encodeWordList ws)

/-- The number of words in `ws` is at most the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with | nil => simp | cons w ws ih => simp [encodeWordList]; omega

/-- Every word in `ws` is strictly shorter than `encodeWordList ws`. -/
theorem mem_length_lt_encodeWordList {ws : List Word} {q : Word} (hq : q ∈ ws) :
    q.length < (encodeWordList ws).length := by
  induction ws with
  | nil => cases hq
  | cons w ws ih =>
      simp only [List.mem_cons] at hq; rcases hq with rfl | hrest
      · simp [encodeWordList]; omega
      · have := ih hrest; simp [encodeWordList]; omega

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
      match unpairWord xs with | none => [] | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical total decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word := decodeWordListAux xs.length xs

private theorem decodeWordListAux_encodeWordList :
    ∀ (ws : List Word) (fuel : Nat), ws.length ≤ fuel →
      decodeWordListAux fuel (encodeWordList ws) = ws
  | [], 0, _ => rfl
  | [], _ + 1, _ => by simp [decodeWordListAux, unpairWord, parseUnary]
  | w :: ws, fuel + 1, hle => by
      simp only [encodeWordList, decodeWordListAux, unpairWord_pairWord]
      rw [decodeWordListAux_encodeWordList ws fuel (by simp at hle; omega)]

/-- Round-trip law: `decodeWordList (encodeWordList ws) = ws`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws :=
  decodeWordListAux_encodeWordList ws _ (list_length_le_encodeWordList ws)

/-- `decodeWordList [] = []`. -/
@[simp] theorem decodeWordList_nil : decodeWordList [] = [] := rfl

/-- `decodeWordList` is unaffected by extra fuel above `xs.length`. -/
theorem decodeWordListAux_eq_of_ge :
    ∀ (xs : Word) (f₁ f₂ : Nat), xs.length ≤ f₁ → xs.length ≤ f₂ →
      decodeWordListAux f₁ xs = decodeWordListAux f₂ xs := by
  intro xs
  induction hn : xs.length using Nat.strong_induction_on generalizing xs with
  | _ n ih =>
      intro f₁ f₂ h₁ h₂
      cases hu : unpairWord xs with
      | none =>
          cases f₁ with
          | zero =>
              cases f₂ with | zero => rfl | succ f₂ => simp [decodeWordListAux, hu]
          | succ f₁ =>
              cases f₂ with | zero => simp [decodeWordListAux, hu] | succ f₂ => simp [decodeWordListAux, hu]
      | some r =>
          rcases r with ⟨w, rest⟩; have hlt := sndWord_length_lt_of_unpair hu; have hpos : 0 < xs.length := by omega
          cases f₁ with
          | zero => omega | succ f₁ =>
              cases f₂ with
              | zero => omega | succ f₂ =>
                  simp only [decodeWordListAux, hu, List.cons.injEq, true_and]
                  exact ih rest.length (by omega) rest rfl f₁ f₂ (by omega) (by omega)

/-- Unfolding law for `decodeWordList` on a valid pair word. -/
theorem decodeWordList_unpair {xs w rest : Word} (h : unpairWord xs = some (w, rest)) :
    decodeWordList xs = w :: decodeWordList rest := by
  have hlt := sndWord_length_lt_of_unpair h
  cases hx : xs.length with
  | zero => omega | succ m =>
      unfold decodeWordList; rw [hx]; simp only [decodeWordListAux, h, List.cons.injEq, true_and]
      exact decodeWordListAux_eq_of_ge rest m rest.length (by omega) (le_refl _)

/-- `decodeWordList` returns `[]` whenever `unpairWord xs = none`. -/
theorem decodeWordList_of_unpair_none {xs : Word} (h : unpairWord xs = none) :
    decodeWordList xs = [] := by
  unfold decodeWordList
  cases xs.length with | zero => rfl | succ m => simp [decodeWordListAux, h]

/-- Every decoded word from `decodeWordListAux` has length strictly less than `xs.length`. -/
theorem decodeWordListAux_mem_length_lt :
    ∀ (fuel : Nat) (xs q : Word), q ∈ decodeWordListAux fuel xs → q.length < xs.length
  | 0, _, _, h => by cases h
  | fuel + 1, xs, q, h => by
      unfold decodeWordListAux at h
      cases hu : unpairWord xs with | none => simp [hu] at h | some r =>
          rcases r with ⟨w, rest⟩; simp only [hu, List.mem_cons] at h
          have hs := unpairWord_sound hu; rcases h with rfl | hrest
          · rw [hs, pairWord_length]; omega
          · have := decodeWordListAux_mem_length_lt fuel rest q hrest
            rw [hs, pairWord_length]; omega

/-- Every word in `decodeWordList xs` has length strictly less than `xs.length`. -/
theorem decodeWordList_mem_length_lt {xs q : Word} (hq : q ∈ decodeWordList xs) :
    q.length < xs.length :=
  decodeWordListAux_mem_length_lt xs.length xs q hq

/-- Number of words in `decodeWordListAux fuel xs` is at most `xs.length`. -/
theorem decodeWordListAux_length_le :
    ∀ (fuel : Nat) (xs : Word), (decodeWordListAux fuel xs).length ≤ xs.length
  | 0, _ => Nat.zero_le _
  | fuel + 1, xs => by
      unfold decodeWordListAux
      cases hu : unpairWord xs with | none => simp | some r =>
          rcases r with ⟨w, rest⟩
          have hlt := sndWord_length_lt_of_unpair hu; have ih := decodeWordListAux_length_le fuel rest
          simp; omega

/-- Number of words in `decodeWordList xs` is at most `xs.length`. -/
theorem decodeWordList_length_le (xs : Word) : (decodeWordList xs).length ≤ xs.length :=
  decodeWordListAux_length_le xs.length xs

/-- Bijective base-2 successor on binary words (`[] ↦ [false] ↦ [true] ↦ [false, false] ↦ ...`). -/
def succWord : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: succWord bs

/-- `succWord` increases word length by at most `1`. -/
theorem succWord_length_le (w : Word) : (succWord w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [succWord]
  | cons b bs ih =>
      cases b with | false => simp [succWord] | true => simp [succWord]; omega

/-- Bijective base-2 decoding of a binary word to a natural number. -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: bs => 2 * wordToNat bs + 1
  | true :: bs => 2 * wordToNat bs + 2

/-- Bijective base-2 encoding of a natural number to a binary word. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)

/-- `wordToNat (succWord w) = wordToNat w + 1`. -/
@[simp] theorem wordToNat_succWord (w : Word) : wordToNat (succWord w) = wordToNat w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      cases b with | false => simp [succWord, wordToNat] | true => simp [succWord, wordToNat, ih]; omega

/-- Round-trip: `wordToNat (natToWord n) = n`. -/
@[simp] theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToWord, wordToNat] | succ k =>
          rw [natToWord]
          have hdiv : k / 2 < k + 1 := (by omega); have hih := ih (k / 2) hdiv
          by_cases hmod : k % 2 = 1
          · simp [hmod, wordToNat, hih]; omega
          · have hmod0 : k % 2 = 0 := by omega
            simp [hmod0, wordToNat, hih]; omega

/-- Round-trip: `natToWord (wordToNat w) = w`. -/
@[simp] theorem natToWord_wordToNat (w : Word) : natToWord (wordToNat w) = w := by
  induction w with
  | nil => simp [wordToNat, natToWord]
  | cons b bs ih =>
      cases b with
      | false =>
          simp only [wordToNat, natToWord]
          have h1 : (2 * wordToNat bs) % 2 = 0 := by omega
          have h2 : (2 * wordToNat bs) / 2 = wordToNat bs := (by omega); simp [h1, h2, ih]
      | true =>
          have hstep : 2 * wordToNat bs + 2 = (2 * wordToNat bs + 1) + 1 := by omega
          simp only [wordToNat, hstep, natToWord]
          have h1 : (2 * wordToNat bs + 1) % 2 = 1 := by omega
          have h2 : (2 * wordToNat bs + 1) / 2 = wordToNat bs := (by omega); simp [h1, h2, ih]

/-- `natToWord (n + 1) = succWord (natToWord n)`. -/
theorem natToWord_succ (n : Nat) : natToWord (n + 1) = succWord (natToWord n) := by
  have h1 : wordToNat (succWord (natToWord n)) = n + 1 := (by simp); rw [← h1, natToWord_wordToNat]

/-- Length of `natToWord n` is at most `n`. -/
theorem natToWord_length_le (n : Nat) : (natToWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToWord] | succ k =>
          rw [natToWord]
          have hih := ih (k / 2) (by omega)
          simp; omega

/-- Pointwise Boolean ordering on equal-length bit vectors (`false ≤ true`). -/
def BitwiseLe (v₁ v₂ : List Bool) : Prop :=
  List.Forall₂ (fun a b => a = true → b = true) v₁ v₂

/-- Reflexivity of `BitwiseLe`. -/
theorem bitwiseLe_refl (v : List Bool) : BitwiseLe v v := by
  induction v with | nil => exact List.Forall₂.nil | cons b bs ih => exact List.Forall₂.cons (fun h => h) ih

/-- Transitivity of `BitwiseLe`. -/
theorem bitwiseLe_trans {v₁ v₂ v₃ : List Bool}
    (h₁ : BitwiseLe v₁ v₂) (h₂ : BitwiseLe v₂ v₃) : BitwiseLe v₁ v₃ := by
  induction h₁ generalizing v₃ with
  | nil => cases h₂; exact List.Forall₂.nil
  | cons hab _ ih =>
      cases h₂ with
      | cons hbc htl => exact List.Forall₂.cons (fun ha => hbc (hab ha)) (ih htl)

/-- `BitwiseLe` preserves list length. -/
theorem bitwiseLe_length {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) :
    v₁.length = v₂.length := by induction h with | nil => rfl | cons _ _ ih => simp [ih]

/-- `BitwiseLe` is preserved by `List.take`. -/
theorem bitwiseLe_take {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) (k : Nat) :
    BitwiseLe (v₁.take k) (v₂.take k) := by
  induction h generalizing k with
  | nil => simp [BitwiseLe]
  | cons hab _ ih =>
      cases k with | zero => simp [BitwiseLe] | succ k => exact List.Forall₂.cons hab (ih k)

/-- `BitwiseLe` is preserved by `List.drop`. -/
theorem bitwiseLe_drop {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) (k : Nat) :
    BitwiseLe (v₁.drop k) (v₂.drop k) := by
  induction h generalizing k with
  | nil => simp [BitwiseLe]
  | cons hab htl ih =>
      cases k with | zero => exact List.Forall₂.cons hab htl | succ k => exact ih k

/-- `BitwiseLe` is preserved by `List.all id`. -/
theorem bitwiseLe_all {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂)
    (hall : v₁.all id = true) : v₂.all id = true := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall ⊢; exact ⟨hab hall.1, ih hall.2⟩

/-- `BitwiseLe` is preserved by `List.any id`. -/
theorem bitwiseLe_any {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂)
    (hany : v₁.any id = true) : v₂.any id = true := by
  induction h with
  | nil => simp at hany
  | cons hab _ ih =>
      simp only [List.any_cons, id_eq, Bool.or_eq_true] at hany ⊢; rcases hany with h1 | h2
      · exact Or.inl (hab h1)
      · exact Or.inr (ih h2)

/-- If `A q = true → B q = true` on all elements of `qs`, then `qs.map A ≤ qs.map B`. -/
theorem bitwiseLe_map {qs : List Word} {A B : Lang}
    (h : ∀ q ∈ qs, A q = true → B q = true) :
    BitwiseLe (qs.map A) (qs.map B) := by
  induction qs with
  | nil => exact List.Forall₂.nil
  | cons q qs ih =>
      exact List.Forall₂.cons
        (h q (List.mem_cons_self ..))
        (ih fun q' hq' => h q' (List.mem_cons_of_mem q hq'))

/-! ## Section 2: Concrete Step-Counted Oracle Word Machine (`LLSProg`) -/

/-- Unary primitive bit-word operations of `LLSProg`. -/
inductive UnaryOp : Type where
  | consBit (b : Bool)
  | headBit
  | tailW
  | isNil
  | fstW
  | sndW
  | revW
  | succW
  deriving DecidableEq, Repr

/-- Semantics of unary primitives on binary words. -/
def evalUnaryOp : UnaryOp → Word → Word
  | .consBit b, v => b :: v
  | .headBit, [] => []
  | .headBit, b :: _ => [b]
  | .tailW, v => v.tail
  | .isNil, v => [v.isEmpty]
  | .fstW, v => fstWord v
  | .sndW, v => sndWord v
  | .revW, v => v.reverse
  | .succW, v => succWord v

/-- Explicit bit-level step cost of unary primitives beyond dispatch. -/
def unaryOpCost : UnaryOp → Word → Nat
  | .consBit _, _ => 0
  | .headBit, _ => 0
  | .tailW, _ => 0
  | .isNil, _ => 0
  | .fstW, v => v.length
  | .sndW, v => v.length
  | .revW, v => v.length
  | .succW, v => v.length

/-- Every unary primitive increases word length by at most `1`. -/
theorem evalUnaryOp_length_le (op : UnaryOp) (v : Word) :
    (evalUnaryOp op v).length ≤ v.length + 1 := by
  cases op with
  | consBit _ => simp [evalUnaryOp]
  | headBit => cases v <;> simp [evalUnaryOp]
  | tailW => cases v with
      | nil => simp [evalUnaryOp]
      | cons _ _ => simp [evalUnaryOp]; omega
  | isNil => simp [evalUnaryOp]
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp]; omega
  | revW => simp [evalUnaryOp]
  | succW => exact succWord_length_le v

/-- Binary primitive bit-word operations of `LLSProg`. -/
inductive BinOp : Type where
  | eqWord
  | appendW
  | pairW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂

/-- Explicit bit-write step cost of binary primitives beyond dispatch. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete finite syntactic oracle word-machine program over binary strings.
Every instruction carries explicit bit-level step cost in `evalLLS`, `oracleQuery` logs every
queried word, and `simProg` performs step-charged oracle-free universal simulation. -/
inductive LLSProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : LLSProg)
  | binary (op : BinOp) (e₁ e₂ : LLSProg)
  | ite (c t f : LLSProg)
  | letE (v body : LLSProg)
  | loopBits (xs init step : LLSProg)
  | oracleQuery (q : LLSProg)
  | simProg (codeE argE budE : LLSProg)
  deriving DecidableEq, Repr

/-- Shorthand for prepending a bit `b`. -/
abbrev LLSProg.consBit (b : Bool) (e : LLSProg) : LLSProg := .unary (.consBit b) e
/-- Shorthand for reading the leading bit. -/
abbrev LLSProg.headBit (e : LLSProg) : LLSProg := .unary .headBit e
/-- Shorthand for dropping the leading bit. -/
abbrev LLSProg.tailW (e : LLSProg) : LLSProg := .unary .tailW e
/-- Shorthand for emptiness test. -/
abbrev LLSProg.isNil (e : LLSProg) : LLSProg := .unary .isNil e
/-- Shorthand for `fstWord`. -/
abbrev LLSProg.fstE (e : LLSProg) : LLSProg := .unary .fstW e
/-- Shorthand for `sndWord`. -/
abbrev LLSProg.sndE (e : LLSProg) : LLSProg := .unary .sndW e
/-- Shorthand for word reversal. -/
abbrev LLSProg.revE (e : LLSProg) : LLSProg := .unary .revW e
/-- Shorthand for bijective base-2 successor. -/
abbrev LLSProg.succE (e : LLSProg) : LLSProg := .unary .succW e
/-- Shorthand for word equality test. -/
abbrev LLSProg.eqWord (e₁ e₂ : LLSProg) : LLSProg := .binary .eqWord e₁ e₂
/-- Shorthand for word concatenation. -/
abbrev LLSProg.appendE (e₁ e₂ : LLSProg) : LLSProg := .binary .appendW e₁ e₂
/-- Shorthand for self-delimiting word pairing. -/
abbrev LLSProg.pairE (e₁ e₂ : LLSProg) : LLSProg := .binary .pairW e₁ e₂

/-- Check syntactically that a program contains no `oracleQuery` instructions. -/
def oracleFree : LLSProg → Bool
  | .var _ => true
  | .const _ => true
  | .unary _ e => oracleFree e
  | .binary _ e₁ e₂ => oracleFree e₁ && oracleFree e₂
  | .ite c t f => oracleFree c && oracleFree t && oracleFree f
  | .letE v body => oracleFree v && oracleFree body
  | .loopBits xs init step => oracleFree xs && oracleFree init && oracleFree step
  | .oracleQuery _ => false
  | .simProg c a b => oracleFree c && oracleFree a && oracleFree b

/-- Check syntactically that every free variable index in `p` is strictly below `depth`. -/
def closedAt (depth : Nat) : LLSProg → Bool
  | .var i => decide (i < depth)
  | .const _ => true
  | .unary _ e => closedAt depth e
  | .binary _ e₁ e₂ => closedAt depth e₁ && closedAt depth e₂
  | .ite c t f => closedAt depth c && closedAt depth t && closedAt depth f
  | .letE v body => closedAt depth v && closedAt (depth + 1) body
  | .loopBits xs init step =>
      closedAt depth xs && closedAt depth init && closedAt (depth + 2) step
  | .oracleQuery q => closedAt depth q
  | .simProg c a b => closedAt depth c && closedAt depth a && closedAt depth b

/-- `closedAt` is monotone in the environment depth. -/
theorem closedAt_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) (p : LLSProg) :
    closedAt d₁ p = true → closedAt d₂ p = true := by
  induction p generalizing d₁ d₂ with
  | var i => simp [closedAt]; omega
  | const _ => simp [closedAt]
  | unary _ e ih => exact ih h
  | binary _ e₁ e₂ ih₁ ih₂ =>
      simp only [closedAt, Bool.and_eq_true]; exact fun ⟨h₁, h₂⟩ => ⟨ih₁ h h₁, ih₂ h h₂⟩
  | ite c t f ihc iht ihf =>
      simp only [closedAt, Bool.and_eq_true]; exact fun ⟨⟨hc, ht⟩, hf⟩ => ⟨⟨ihc h hc, iht h ht⟩, ihf h hf⟩
  | letE v body ihv ihb =>
      simp only [closedAt, Bool.and_eq_true]; exact fun ⟨hv, hb⟩ => ⟨ihv h hv, ihb (by omega) hb⟩
  | loopBits xs init step ihx ihi ihs =>
      simp only [closedAt, Bool.and_eq_true]; exact fun ⟨⟨hx, hi⟩, hs⟩ => ⟨⟨ihx h hx, ihi h hi⟩, ihs (by omega) hs⟩
  | oracleQuery q ih => exact ih h
  | simProg c a b ihc iha ihb =>
      simp only [closedAt, Bool.and_eq_true]; exact fun ⟨⟨hc, ha⟩, hb⟩ => ⟨⟨ihc h hc, iha h ha⟩, ihb h hb⟩

/-- Encode a `UnaryOp` as a natural number tag `0..8`. -/
def encodeUnaryOp : UnaryOp → Nat
  | .consBit false => 0
  | .consBit true => 1
  | .headBit => 2
  | .tailW => 3
  | .isNil => 4
  | .fstW => 5
  | .sndW => 6
  | .revW => 7
  | .succW => 8

/-- Decode a natural number tag to a `UnaryOp`. -/
def decodeUnaryOp : Nat → UnaryOp
  | 0 => .consBit false
  | 1 => .consBit true
  | 2 => .headBit
  | 3 => .tailW
  | 4 => .isNil
  | 5 => .fstW
  | 6 => .sndW
  | 7 => .revW
  | _ => .succW

/-- Round-trip: `decodeUnaryOp (encodeUnaryOp op) = op`. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = op := by cases op with | consBit b => cases b <;> rfl | _ => rfl

/-- Encode a `BinOp` as a natural number tag `0..2`. -/
def encodeBinOp : BinOp → Nat
  | .eqWord => 0
  | .appendW => 1
  | .pairW => 2

/-- Decode a natural number tag to a `BinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqWord
  | 1 => .appendW
  | _ => .pairW

/-- Round-trip: `decodeBinOp (encodeBinOp op) = op`. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = op := by cases op <;> rfl

/-- Concrete Gödel encoding of `LLSProg` into binary words via self-delimiting `pairWord`. -/
def encodeProg : LLSProg → Word
  | .var i => pairWord (natToWord 0) (natToWord i)
  | .const w => pairWord (natToWord 1) w
  | .unary op e => pairWord (natToWord 2) (pairWord (natToWord (encodeUnaryOp op)) (encodeProg e))
  | .binary op e₁ e₂ =>
      pairWord (natToWord 3)
        (pairWord (natToWord (encodeBinOp op)) (pairWord (encodeProg e₁) (encodeProg e₂)))
  | .ite c t f =>
      pairWord (natToWord 4) (pairWord (encodeProg c) (pairWord (encodeProg t) (encodeProg f)))
  | .letE v body => pairWord (natToWord 5) (pairWord (encodeProg v) (encodeProg body))
  | .loopBits xs init step =>
      pairWord (natToWord 6)
        (pairWord (encodeProg xs) (pairWord (encodeProg init) (encodeProg step)))
  | .oracleQuery q => pairWord (natToWord 7) (encodeProg q)
  | .simProg c a b =>
      pairWord (natToWord 8) (pairWord (encodeProg c) (pairWord (encodeProg a) (encodeProg b)))

/-- Structural depth of an `LLSProg` (bounded by `(encodeProg p).length`). -/
def progDepth : LLSProg → Nat
  | .var _ => 1
  | .const _ => 1
  | .unary _ e => progDepth e + 1
  | .binary _ e₁ e₂ => max (progDepth e₁) (progDepth e₂) + 1
  | .ite c t f => max (progDepth c) (max (progDepth t) (progDepth f)) + 1
  | .letE v body => max (progDepth v) (progDepth body) + 1
  | .loopBits xs init step => max (progDepth xs) (max (progDepth init) (progDepth step)) + 1
  | .oracleQuery q => progDepth q + 1
  | .simProg c a b => max (progDepth c) (max (progDepth a) (progDepth b)) + 1

/-- Every program's structural depth is at most the bit length of `encodeProg p`. -/
theorem progDepth_le_encodeProg_length (p : LLSProg) : progDepth p ≤ (encodeProg p).length := by
  induction p with
  | var _ => simp [progDepth, encodeProg]
  | const _ => simp [progDepth, encodeProg]
  | unary _ _ ih => simp [progDepth, encodeProg]; omega
  | binary _ _ _ ih₁ ih₂ => simp [progDepth, encodeProg]; omega
  | ite _ _ _ ihc iht ihf => simp [progDepth, encodeProg]; omega
  | letE _ _ ihv ihb => simp [progDepth, encodeProg]; omega
  | loopBits _ _ _ ihx ihi ihs => simp [progDepth, encodeProg]; omega
  | oracleQuery _ ih => simp [progDepth, encodeProg]; omega
  | simProg _ _ _ ihc iha ihb => simp [progDepth, encodeProg]; omega

/-- Fuel-bounded decoder inverting `encodeProg`. -/
def decodeProgAux : Nat → Word → LLSProg
  | 0, _ => .const []
  | fuel + 1, w =>
      match unpairWord w with
      | none => .const []
      | some (tagW, body) =>
          match wordToNat tagW with
          | 0 => .var (wordToNat body)
          | 1 => .const body
          | 2 => match unpairWord body with
              | some (opW, eW) => .unary (decodeUnaryOp (wordToNat opW)) (decodeProgAux fuel eW) | none => .const []
          | 3 => match unpairWord body with
              | some (opW, rest) => match unpairWord rest with
                  | some (e₁W, e₂W) =>
                      .binary (decodeBinOp (wordToNat opW)) (decodeProgAux fuel e₁W) (decodeProgAux fuel e₂W)
                  | none => .const []
              | none => .const []
          | 4 => match unpairWord body with
              | some (cW, rest) => match unpairWord rest with
                  | some (tW, fW) => .ite (decodeProgAux fuel cW) (decodeProgAux fuel tW) (decodeProgAux fuel fW)
                  | none => .const []
              | none => .const []
          | 5 => match unpairWord body with
              | some (vW, bW) => .letE (decodeProgAux fuel vW) (decodeProgAux fuel bW) | none => .const []
          | 6 => match unpairWord body with
              | some (xW, rest) => match unpairWord rest with
                  | some (iW, sW) => .loopBits (decodeProgAux fuel xW) (decodeProgAux fuel iW) (decodeProgAux fuel sW)
                  | none => .const []
              | none => .const []
          | 7 => .oracleQuery (decodeProgAux fuel body)
          | 8 => match unpairWord body with
              | some (cW, rest) => match unpairWord rest with
                  | some (aW, bW) => .simProg (decodeProgAux fuel cW) (decodeProgAux fuel aW) (decodeProgAux fuel bW)
                  | none => .const []
              | none => .const []
          | _ => .const []

/-- Canonical total decoder inverting `encodeProg`. -/
def decodeProg (w : Word) : LLSProg := decodeProgAux w.length w

private theorem decodeProgAux_encodeProg :
    ∀ (p : LLSProg) (fuel : Nat), progDepth p ≤ fuel →
      decodeProgAux fuel (encodeProg p) = p := by
  intro p; induction p with
  | var _ | const _ => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ _ =>
      simp [encodeProg, decodeProgAux]
  | unary _ _ ih => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ih f (by simp [progDepth] at hf; omega)]
  | binary _ _ _ ih₁ ih₂ => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ih₁ f (by simp [progDepth] at hf; omega),
        ih₂ f (by simp [progDepth] at hf; omega)]
  | ite _ _ _ ihc iht ihf => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ihc f (by simp [progDepth] at hf; omega),
        iht f (by simp [progDepth] at hf; omega), ihf f (by simp [progDepth] at hf; omega)]
  | letE _ _ ihv ihb => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ihv f (by simp [progDepth] at hf; omega),
        ihb f (by simp [progDepth] at hf; omega)]
  | loopBits _ _ _ ihx ihi ihs => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ihx f (by simp [progDepth] at hf; omega),
        ihi f (by simp [progDepth] at hf; omega), ihs f (by simp [progDepth] at hf; omega)]
  | oracleQuery _ ih => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ih f (by simp [progDepth] at hf; omega)]
  | simProg _ _ _ ihc iha ihb => intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
      simp [encodeProg, decodeProgAux, ihc f (by simp [progDepth] at hf; omega),
        iha f (by simp [progDepth] at hf; omega), ihb f (by simp [progDepth] at hf; omega)]

/-- Exact Gödel-numbering round-trip: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : LLSProg) : decodeProg (encodeProg p) = p :=
  decodeProgAux_encodeProg p _ (progDepth_le_encodeProg_length p)

/-- Maximum bit length of words currently bound in an environment. -/
def envMaxLen (env : List Word) : Nat := env.foldl (fun m w => max m w.length) 0

private theorem envMaxLen_foldl_eq (env : List Word) (init : Nat) :
    env.foldl (fun m w => max m w.length) init = max init (envMaxLen env) := by
  induction env generalizing init with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
      simp only [envMaxLen, List.foldl_cons, Nat.zero_max]; rw [ih (max init w.length), ih w.length, Nat.max_assoc]

/-- `envMaxLen [] = 0`. -/
@[simp] theorem envMaxLen_nil : envMaxLen [] = 0 := rfl

/-- `envMaxLen (w :: env) = max w.length (envMaxLen env)`. -/
@[simp] theorem envMaxLen_cons (w : Word) (env : List Word) :
    envMaxLen (w :: env) = max w.length (envMaxLen env) := by
  unfold envMaxLen; simp only [List.foldl_cons, Nat.zero_max]; exact envMaxLen_foldl_eq env w.length

/-- Every lookup `env.getD i []` has length at most `envMaxLen env`. -/
theorem getD_length_le_envMaxLen (env : List Word) (i : Nat) :
    (env.getD i []).length ≤ envMaxLen env := by
  induction env generalizing i with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
      cases i with
      | zero => simp [envMaxLen_cons] | succ j =>
          simp only [List.getD_cons_succ, envMaxLen_cons]; exact le_trans (ih j) (le_max_right _ _)

mutual

/-- Step-counted, bit-charged operational semantics of `LLSProg` with oracle `A`, environment `env`,
and step budget `fuel`. Returns `some (out, stepsUsed, queriedWords)` or `none` on timeout. -/
def evalLLS (A : Lang) (p : LLSProg) (env : List Word) (fuel : Nat) :
    Option (Word × Nat × List Word) :=
  match fuel with
  | 0 => none
  | fuel + 1 =>
      match p with
      | .var idx => some (env.getD idx [], 1, [])
      | .const w =>
          if w.length + 1 ≤ fuel + 1 then some (w, w.length + 1, []) else none
      | .unary op e =>
          match evalLLS A e env fuel with
          | none => none
          | some (v, s, qs) =>
              let cost := s + unaryOpCost op v + 2
              if cost ≤ fuel + 1 then some (evalUnaryOp op v, cost, qs) else none
      | .binary op e₁ e₂ =>
          match evalLLS A e₁ env fuel with
          | none => none
          | some (v₁, s₁, qs₁) =>
              match evalLLS A e₂ env (fuel - s₁) with
              | none => none
              | some (v₂, s₂, qs₂) =>
                  let cost := s₁ + s₂ + binOpCost op v₁ v₂ + 2
                  if cost ≤ fuel + 1 then
                    some (evalBinOp op v₁ v₂, cost, qs₁ ++ qs₂)
                  else none
      | .ite c t f =>
          match evalLLS A c env fuel with
          | none => none
          | some (vc, sc, qsc) =>
              match evalLLS A (if wordToBool vc then t else f) env (fuel - sc) with
              | none => none | some (vr, sr, qsr) => some (vr, sc + sr + 1, qsc ++ qsr)
      | .letE v body =>
          match evalLLS A v env fuel with
          | none => none
          | some (vv, sv, qsv) =>
              match evalLLS A body (vv :: env) (fuel - sv) with
              | none => none | some (vb, sb, qsb) => some (vb, sv + sb + 1, qsv ++ qsb)
      | .loopBits xs init step =>
          match evalLLS A xs env fuel with
          | none => none
          | some (vxs, sxs, qsxs) =>
              match evalLLS A init env (fuel - sxs) with
              | none => none
              | some (vacc, sacc, qsacc) =>
                  match evalLoop A step env vxs vacc (fuel - sxs - sacc) with
                  | none => none
                  | some (vres, sloop, qsloop) =>
                      some (vres, sxs + sacc + sloop + 1, qsxs ++ qsacc ++ qsloop)
      | .oracleQuery q =>
          match evalLLS A q env fuel with
          | none => none
          | some (vq, sq, qsq) =>
              let cost := sq + vq.length + 2
              if cost ≤ fuel + 1 then some ([A vq], cost, qsq ++ [vq]) else none
      | .simProg codeE argE budE =>
          match evalLLS A codeE env fuel with
          | none => none
          | some (vc, sc, qsc) =>
              match evalLLS A argE env (fuel - sc) with
              | none => none
              | some (vx, sx, qsx) =>
                  match evalLLS A budE env (fuel - sc - sx) with
                  | none => none
                  | some (vb, sb, qsb) =>
                      let t := vb.length
                      let rem := fuel - sc - sx - sb
                      if hrem : t + vx.length + 4 ≤ rem then
                        have _ : t < fuel + 1 := by omega
                        let outW :=
                          match evalLLS (fun _ => false) (decodeProg vc) [vx] t with
                          | some (out, _, _) => pairWord [true] out | none => []
                        some (outW, sc + sx + sb + t + vx.length + 5, qsc ++ qsx ++ qsb)
                      else none
termination_by fuel
decreasing_by all_goals omega

/-- Step-counted bit-fold helper for `LLSProg.loopBits`. -/
def evalLoop (A : Lang) (step : LLSProg) (env : List Word)
    (bs : List Bool) (acc : Word) (fuel : Nat) :
    Option (Word × Nat × List Word) :=
  match bs, fuel with
  | [], _ => some (acc, 0, [])
  | _, 0 => none
  | b :: bs, fuel + 1 =>
      match evalLLS A step (acc :: [b] :: env) fuel with
      | none => none
      | some (acc', s₁, qs₁) =>
          match evalLoop A step env bs acc' (fuel - s₁) with
          | none => none | some (res, s₂, qs₂) => some (res, s₁ + s₂ + 1, qs₁ ++ qs₂)
termination_by fuel
decreasing_by all_goals omega

end

/-- Joint operational invariants for `evalLLS` and `evalLoop`: step budget, query count, output
length, query length, and empty query trace for `oracleFree` programs. -/
private theorem evalLLS_evalLoop_invariants (n : Nat) :
    (∀ A p env fuel v s qs, fuel ≤ n → evalLLS A p env fuel = some (v, s, qs) →
      s ≤ fuel ∧ 1 ≤ s ∧ qs.length ≤ s ∧ v.length ≤ envMaxLen env + s ∧
      (∀ q ∈ qs, q.length ≤ envMaxLen env + s) ∧ (oracleFree p = true → qs = [])) ∧
    (∀ A step env bs acc fuel v s qs, fuel ≤ n → evalLoop A step env bs acc fuel = some (v, s, qs) →
      s ≤ fuel ∧ qs.length ≤ s ∧ v.length ≤ max acc.length (envMaxLen env) + s ∧
      (∀ q ∈ qs, q.length ≤ max acc.length (envMaxLen env) + s) ∧
      (oracleFree step = true → qs = [])) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro A p env fuel v s qs hfn hev
        cases fuel with
        | zero => simp [evalLLS] at hev | succ f =>
            have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
            cases p with
            | var idx =>
                simp only [evalLLS, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                have := getD_length_le_envMaxLen env idx
                exact ⟨by omega, by omega, by simp, by omega, (fun _ h => by cases h), fun _ => rfl⟩
            | const w =>
                simp only [evalLLS] at hev; split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨hle, by omega, by simp, by omega, (fun _ h => by cases h), fun _ => rfl⟩
            | unary op e =>
                simp only [evalLLS] at hev
                cases he : evalLLS A e env f with | none => simp [he] at hev | some r =>
                    rcases r with ⟨ve, se, qse⟩; simp only [he] at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, _, hq, hv, hql, hof⟩ := ihE A e env f ve se qse (le_refl f) he
                    have hu := evalUnaryOp_length_le op ve; exact ⟨hle, by omega, by omega, by omega,
                      fun q hq' => by have := hql q hq'; omega, fun h => hof h⟩
            | binary op e₁ e₂ =>
                simp only [evalLLS] at hev
                cases h1 : evalLLS A e₁ env f with | none => simp [h1] at hev | some r =>
                    rcases r with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLLS A e₂ env (f - s₁) with | none => simp [h2] at hev | some r =>
                        rcases r with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨_, _, hq1, _, hql1, hof1⟩ := ihE A e₁ env f v₁ s₁ qs₁ (le_refl f) h1
                        obtain ⟨_, _, hq2, _, hql2, hof2⟩ := ihE A e₂ env (f - s₁) v₂ s₂ qs₂ (by omega) h2
                        have hb := evalBinOp_length_le op v₁ v₂
                        refine ⟨hle, by omega, by simp; omega, by omega, fun q hq' => ?_, fun h => ?_⟩
                        · rcases List.mem_append.mp hq' with hq' | hq' <;>
                            [have := hql1 q hq'; have := hql2 q hq'] <;> omega
                        · simp only [oracleFree, Bool.and_eq_true] at h; simp [hof1 h.1, hof2 h.2]
            | ite c t fbr =>
                simp only [evalLLS] at hev
                cases hc : evalLLS A c env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hr : evalLLS A (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [hr] at hev | some r =>
                        rcases r with ⟨vr, sr, qsr⟩
                        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, _, hq1, _, hql1, hof1⟩ := ihE A c env f vc sc qsc (le_refl f) hc
                        obtain ⟨hs2, _, hq2, hv2, hql2, hof2⟩ := ihE A _ env (f - sc) vr sr qsr (by omega) hr
                        refine ⟨by omega, by omega, by simp; omega, by omega, fun q hq' => ?_, fun h => ?_⟩
                        · rcases List.mem_append.mp hq' with hq' | hq' <;>
                            [have := hql1 q hq'; have := hql2 q hq'] <;> omega
                        · simp only [oracleFree, Bool.and_eq_true] at h
                          have hbr : oracleFree (if wordToBool vc then t else fbr) = true := by
                            split_ifs <;> [exact h.1.2; exact h.2]
                          simp [hof1 h.1.1, hof2 hbr]
            | letE val body =>
                simp only [evalLLS] at hev
                cases hv : evalLLS A val env f with | none => simp [hv] at hev | some r =>
                    rcases r with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalLLS A body (vv :: env) (f - sv) with
                    | none => simp [hb] at hev | some r =>
                        rcases r with ⟨vb, sb, qsb⟩
                        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, _, hq1, hv1, hql1, hof1⟩ := ihE A val env f vv sv qsv (le_refl f) hv
                        obtain ⟨hs2, _, hq2, hv2, hql2, hof2⟩ :=
                          ihE A body (vv :: env) (f - sv) vb sb qsb (by omega) hb
                        rw [envMaxLen_cons] at hv2
                        refine ⟨by omega, by omega, by simp; omega, by omega, fun q hq' => ?_, fun h => ?_⟩
                        · rcases List.mem_append.mp hq' with hq' | hq'
                          · have := hql1 q hq'; omega
                          · have := hql2 q hq'; rw [envMaxLen_cons] at this; omega
                        · simp only [oracleFree, Bool.and_eq_true] at h; simp [hof1 h.1, hof2 h.2]
            | loopBits xs init step =>
                simp only [evalLLS] at hev
                cases hx : evalLLS A xs env f with | none => simp [hx] at hev | some r =>
                    rcases r with ⟨vxs, sxs, qsxs⟩; simp only [hx] at hev
                    cases hi : evalLLS A init env (f - sxs) with
                    | none => simp [hi] at hev | some r =>
                        rcases r with ⟨vacc, sacc, qsacc⟩; simp only [hi] at hev
                        cases hl : evalLoop A step env vxs vacc (f - sxs - sacc) with
                        | none => simp [hl] at hev | some r =>
                            rcases r with ⟨vres, sloop, qsloop⟩
                            simp only [hl, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨hs1, _, hq1, _, hql1, hof1⟩ := ihE A xs env f vxs sxs qsxs (le_refl f) hx
                            obtain ⟨hs2, _, hq2, hv2, hql2, hof2⟩ :=
                              ihE A init env (f - sxs) vacc sacc qsacc (by omega) hi
                            obtain ⟨hs3, hq3, hv3, hql3, hof3⟩ :=
                              ihL A step env vxs vacc (f - sxs - sacc) vres sloop qsloop (by omega) hl
                            refine ⟨by omega, by omega, by simp; omega, by omega, fun q hq' => ?_, fun h => ?_⟩
                            · simp only [List.mem_append] at hq'
                              rcases hq' with (hq' | hq') | hq' <;>
                                [have := hql1 q hq'; have := hql2 q hq'; have := hql3 q hq'] <;> omega
                            · simp only [oracleFree, Bool.and_eq_true] at h
                              simp [hof1 h.1.1, hof2 h.1.2, hof3 h.2]
            | oracleQuery q =>
                simp only [evalLLS] at hev
                cases hq : evalLLS A q env f with | none => simp [hq] at hev | some r =>
                    rcases r with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, _, hq1, hv1, hql1, _⟩ := ihE A q env f vq sq qsq (le_refl f) hq
                    refine ⟨hle, by omega, by simp; omega, by simp; omega, fun q' hmem => ?_,
                      fun h => by simp [oracleFree] at h⟩
                    simp only [List.mem_append, List.mem_singleton] at hmem
                    rcases hmem with hmem | rfl
                    · have := hql1 q' hmem; omega
                    · omega
            | simProg cE aE bE =>
                simp only [evalLLS] at hev
                cases hc : evalLLS A cE env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalLLS A aE env (f - sc) with | none => simp [ha] at hev | some r =>
                        rcases r with ⟨vx, sx, qsx⟩; simp only [ha] at hev
                        cases hb : evalLLS A bE env (f - sc - sx) with
                        | none => simp [hb] at hev | some r =>
                            rcases r with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev with hrem
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨hs1, _, hq1, _, hql1, hof1⟩ := ihE A cE env f vc sc qsc (le_refl f) hc
                            obtain ⟨hs2, _, hq2, _, hql2, hof2⟩ := ihE A aE env (f - sc) vx sx qsx (by omega) ha
                            obtain ⟨hs3, _, hq3, _, hql3, hof3⟩ :=
                              ihE A bE env (f - sc - sx) vb sb qsb (by omega) hb
                            have hout : (match evalLLS (fun _ => false) (decodeProg vc) [vx] vb.length with
                                | some (out, _, _) => pairWord [true] out | none => []).length ≤
                                  envMaxLen env + (sc + sx + sb + vb.length + vx.length + 5) := by
                              cases hsim : evalLLS (fun _ => false) (decodeProg vc) [vx] vb.length with
                              | none => simp | some r =>
                                  rcases r with ⟨out, ssim, qssim⟩; obtain ⟨hss, _, _, hvsim, _, _⟩ :=
                                    ihE (fun _ => false) (decodeProg vc) [vx] vb.length out ssim qssim
                                      (by omega) hsim
                                  simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hvsim
                                  simp [pairWord_length]; omega
                            refine ⟨by omega, by omega, by simp; omega, hout, fun q hq' => ?_, fun h => ?_⟩
                            · simp only [List.mem_append] at hq'
                              rcases hq' with (hq' | hq') | hq' <;>
                                [have := hql1 q hq'; have := hql2 q hq'; have := hql3 q hq'] <;> omega
                            · simp only [oracleFree, Bool.and_eq_true] at h
                              simp [hof1 h.1.1, hof2 h.1.2, hof3 h.2]
      · intro A step env bs acc fuel v s qs hfn hev
        cases bs with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            exact ⟨Nat.zero_le _, by simp, by omega, (fun _ h => by cases h), fun _ => rfl⟩
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at hev | succ f =>
                have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2; simp only [evalLoop] at hev
                cases h1 : evalLLS A step (acc :: [b] :: env) f with
                | none => simp [h1] at hev | some r =>
                    rcases r with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop A step env bs acc' (f - s₁) with
                    | none => simp [h2] at hev | some r =>
                        rcases r with ⟨res, s₂, qs₂⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, _, hq1, hv1, hql1, hof1⟩ :=
                          ihE A step (acc :: [b] :: env) f acc' s₁ qs₁ (le_refl f) h1
                        obtain ⟨hs2, hq2, hv2, hql2, hof2⟩ :=
                          ihL A step env bs acc' (f - s₁) res s₂ qs₂ (by omega) h2
                        simp only [envMaxLen_cons, List.length_singleton] at hv1
                        refine ⟨by omega, by simp; omega, by omega, fun q hq' => ?_, fun h => ?_⟩
                        · rcases List.mem_append.mp hq' with hq' | hq'
                          · have := hql1 q hq'; simp only [envMaxLen_cons, List.length_singleton] at this; omega
                          · have := hql2 q hq'; omega
                        · simp [hof1 h, hof2 h]

/-- Steps used by `evalLLS` never exceed the fuel budget. -/
theorem evalLLS_steps_le {A p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) : s ≤ fuel :=
  ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).1

/-- Every halting `evalLLS` execution charges at least `1` step. -/
theorem evalLLS_steps_pos {A p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) : 1 ≤ s :=
  ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).2.1

/-- Number of oracle queries made by `evalLLS` is at most its step count. -/
theorem evalLLS_queries_le {A p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) : qs.length ≤ s :=
  ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).2.2.1

/-- Output length of `evalLLS` is bounded by `envMaxLen env + stepsUsed`. -/
theorem evalLLS_output_length_le {A p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) : v.length ≤ envMaxLen env + s :=
  ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).2.2.2.1

/-- Every oracle query made by `evalLLS` has length at most `envMaxLen env + stepsUsed`. -/
theorem evalLLS_query_length_le {A p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) {q : Word} (hq : q ∈ qs) :
    q.length ≤ envMaxLen env + s :=
  ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).2.2.2.2.1 q hq

/-- Steps used by `evalLoop` never exceed its fuel budget. -/
theorem evalLoop_steps_le {A step env bs acc fuel v s qs}
    (h : evalLoop A step env bs acc fuel = some (v, s, qs)) : s ≤ fuel :=
  ((evalLLS_evalLoop_invariants fuel).2 A step env bs acc fuel v s qs (le_refl _) h).1

/-- Fuel monotonicity for `evalLLS` and `evalLoop`. -/
private theorem evalLLS_evalLoop_fuel_mono (n : Nat) :
    (∀ A p env f₁ f₂ res, f₁ ≤ n → f₁ ≤ f₂ →
      evalLLS A p env f₁ = some res → evalLLS A p env f₂ = some res) ∧
    (∀ A step env bs acc f₁ f₂ res, f₁ ≤ n → f₁ ≤ f₂ →
      evalLoop A step env bs acc f₁ = some res → evalLoop A step env bs acc f₂ = some res) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro A p env f₁ f₂ res hf1 hle hev
        cases f₁ with
        | zero => simp [evalLLS] at hev | succ f =>
            cases f₂ with
            | zero => omega | succ g =>
                have hfg : f ≤ g := (by omega); have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
                cases p with
                | var _ => simpa [evalLLS] using hev
                | const w =>
                    simp only [evalLLS] at hev ⊢; split_ifs at hev with h1
                    simpa [show w.length + 1 ≤ g + 1 by omega] using hev
                | unary op e =>
                    simp only [evalLLS] at hev ⊢
                    cases he : evalLLS A e env f with | none => simp [he] at hev | some r =>
                        rcases r with ⟨ve, se, qse⟩; simp only [ihE A e env f g _ (le_refl _) hfg he]
                        simp only [he] at hev; split_ifs at hev with h1
                        simpa [show se + unaryOpCost op ve + 2 ≤ g + 1 by omega] using hev
                | binary op e₁ e₂ =>
                    simp only [evalLLS] at hev ⊢
                    cases h1 : evalLLS A e₁ env f with | none => simp [h1] at hev | some r =>
                        rcases r with ⟨v₁, s₁, qs₁⟩
                        simp only [ihE A e₁ env f g _ (le_refl _) hfg h1]; simp only [h1] at hev
                        cases h2 : evalLLS A e₂ env (f - s₁) with | none => simp [h2] at hev | some r =>
                            rcases r with ⟨v₂, s₂, qs₂⟩
                            simp only [ihE A e₂ env (f - s₁) (g - s₁) _ (by omega) (by omega) h2]
                            simp only [h2] at hev; split_ifs at hev with hc
                            simpa [show s₁ + s₂ + binOpCost op v₁ v₂ + 2 ≤ g + 1 by omega] using hev
                | ite c t fbr =>
                    simp only [evalLLS] at hev ⊢
                    cases hc : evalLLS A c env f with | none => simp [hc] at hev | some r =>
                        rcases r with ⟨vc, sc, qsc⟩
                        simp only [ihE A c env f g _ (le_refl _) hfg hc]; simp only [hc] at hev
                        cases hr : evalLLS A (if wordToBool vc then t else fbr) env (f - sc) with
                        | none => simp [hr] at hev | some _ =>
                            simp only [ihE A _ env (f - sc) (g - sc) _ (by omega) (by omega) hr]; simpa [hr] using hev
                | letE val body =>
                    simp only [evalLLS] at hev ⊢
                    cases hv : evalLLS A val env f with | none => simp [hv] at hev | some r =>
                        rcases r with ⟨vv, sv, qsv⟩
                        simp only [ihE A val env f g _ (le_refl _) hfg hv]; simp only [hv] at hev
                        cases hb : evalLLS A body (vv :: env) (f - sv) with | none => simp [hb] at hev | some _ =>
                            simp only [ihE A body (vv :: env) (f - sv) (g - sv) _ (by omega) (by omega) hb]
                            simpa [hb] using hev
                | loopBits xs init step =>
                    simp only [evalLLS] at hev ⊢
                    cases hx : evalLLS A xs env f with | none => simp [hx] at hev | some r =>
                        rcases r with ⟨vxs, sxs, qsxs⟩
                        simp only [ihE A xs env f g _ (le_refl _) hfg hx]; simp only [hx] at hev
                        cases hi : evalLLS A init env (f - sxs) with
                        | none => simp [hi] at hev | some r =>
                            rcases r with ⟨vacc, sacc, qsacc⟩
                            simp only [ihE A init env (f - sxs) (g - sxs) _ (by omega) (by omega) hi]
                            simp only [hi] at hev
                            cases hl : evalLoop A step env vxs vacc (f - sxs - sacc) with
                            | none => simp [hl] at hev | some _ =>
                                simp only [ihL A step env vxs vacc (f - sxs - sacc) (g - sxs - sacc) _
                                  (by omega) (by omega) hl]; simpa [hl] using hev
                | oracleQuery q =>
                    simp only [evalLLS] at hev ⊢
                    cases hq : evalLLS A q env f with | none => simp [hq] at hev | some r =>
                        rcases r with ⟨vq, sq, qsq⟩; simp only [ihE A q env f g _ (le_refl _) hfg hq]
                        simp only [hq] at hev; split_ifs at hev with hc
                        simpa [show sq + vq.length + 2 ≤ g + 1 by omega] using hev
                | simProg cE aE bE =>
                    simp only [evalLLS] at hev ⊢
                    cases hc : evalLLS A cE env f with | none => simp [hc] at hev | some r =>
                        rcases r with ⟨vc, sc, qsc⟩
                        simp only [ihE A cE env f g _ (le_refl _) hfg hc]; simp only [hc] at hev
                        cases ha : evalLLS A aE env (f - sc) with | none => simp [ha] at hev | some r =>
                            rcases r with ⟨vx, sx, qsx⟩
                            simp only [ihE A aE env (f - sc) (g - sc) _ (by omega) (by omega) ha]; simp only [ha] at hev
                            cases hb : evalLLS A bE env (f - sc - sx) with
                            | none => simp [hb] at hev | some r =>
                                rcases r with ⟨vb, sb, qsb⟩
                                simp only [ihE A bE env (f - sc - sx) (g - sc - sx) _ (by omega) (by omega) hb]
                                simp only [hb] at hev; split_ifs at hev with hrem
                                simpa [show vb.length + vx.length + 4 ≤ g - sc - sx - sb by omega] using hev
      · intro A step env bs acc f₁ f₂ res hf1 hle hev
        cases bs with
        | nil => simpa [evalLoop] using hev | cons b bs =>
            cases f₁ with
            | zero => simp [evalLoop] at hev | succ f =>
                cases f₂ with
                | zero => omega | succ g =>
                    have hfg : f ≤ g := (by omega); have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
                    simp only [evalLoop] at hev ⊢
                    cases h1 : evalLLS A step (acc :: [b] :: env) f with
                    | none => simp [h1] at hev | some r =>
                        rcases r with ⟨acc', s₁, qs₁⟩
                        simp only [ihE A step (acc :: [b] :: env) f g _ (le_refl _) hfg h1]; simp only [h1] at hev
                        cases h2 : evalLoop A step env bs acc' (f - s₁) with | none => simp [h2] at hev | some _ =>
                            simp only [ihL A step env bs acc' (f - s₁) (g - s₁) _ (by omega) (by omega) h2]
                            simpa [h2] using hev

/-- Fuel monotonicity for `evalLLS`. -/
theorem evalLLS_fuel_mono {A p env f₁ f₂ res} (hle : f₁ ≤ f₂)
    (h : evalLLS A p env f₁ = some res) : evalLLS A p env f₂ = some res :=
  (evalLLS_evalLoop_fuel_mono f₁).1 A p env f₁ f₂ res (le_refl _) hle h

/-- Fuel monotonicity for `evalLoop`. -/
theorem evalLoop_fuel_mono {A step env bs acc f₁ f₂ res} (hle : f₁ ≤ f₂)
    (h : evalLoop A step env bs acc f₁ = some res) : evalLoop A step env bs acc f₂ = some res :=
  (evalLLS_evalLoop_fuel_mono f₁).2 A step env bs acc f₁ f₂ res (le_refl _) hle h

/-- Step helper for `LLSProg.var`. -/
theorem evalLLS_var {A i env f} (hf : 1 ≤ f) :
    evalLLS A (.var i) env f = some (env.getD i [], 1, []) := by
  have h : f = (f - 1) + 1 := (by omega); rw [h, evalLLS]

/-- Step helper for `var 0` on a cons environment. -/
theorem evalLLS_var0 {A v env f} (hf : 1 ≤ f) :
    evalLLS A (.var 0) (v :: env) f = some (v, 1, []) := evalLLS_var hf

/-- Step helper for `var 1` on a 2-element cons environment. -/
theorem evalLLS_var1 {A v₀ v₁ env f} (hf : 1 ≤ f) :
    evalLLS A (.var 1) (v₀ :: v₁ :: env) f = some (v₁, 1, []) := evalLLS_var hf

/-- Step helper for `var 2` on a 3-element cons environment. -/
theorem evalLLS_var2 {A v₀ v₁ v₂ env f} (hf : 1 ≤ f) :
    evalLLS A (.var 2) (v₀ :: v₁ :: v₂ :: env) f = some (v₂, 1, []) := evalLLS_var hf

/-- Step helper for `LLSProg.const`. -/
theorem evalLLS_const {A w env f} (hf : w.length + 1 ≤ f) :
    evalLLS A (.const w) env f = some (w, w.length + 1, []) := by
  have h : f = (f - 1) + 1 := (by omega); rw [h, evalLLS]; simp [show w.length + 1 ≤ f - 1 + 1 by omega]

/-- Step helper for `LLSProg.unary`. -/
theorem evalLLS_unary {A op e env f₁ f v s qs}
    (he : evalLLS A e env f₁ = some (v, s, qs)) (h1 : f₁ + 1 ≤ f)
    (h2 : s + unaryOpCost op v + 2 ≤ f) :
    evalLLS A (.unary op e) env f = some (evalUnaryOp op v, s + unaryOpCost op v + 2, qs) := by
  have h : f = (f - 1) + 1 := (by omega); have he' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) he
  rw [h, evalLLS, he']; dsimp only; simp [show s + unaryOpCost op v + 2 ≤ f - 1 + 1 by omega]

/-- Step helper for `LLSProg.binary`. -/
theorem evalLLS_binary {A op e₁ e₂ env f₁ f₂ f v₁ s₁ qs₁ v₂ s₂ qs₂}
    (h₁ : evalLLS A e₁ env f₁ = some (v₁, s₁, qs₁))
    (h₂ : evalLLS A e₂ env f₂ = some (v₂, s₂, qs₂))
    (hf1 : f₁ + 1 ≤ f) (hf2 : s₁ + f₂ + 1 ≤ f)
    (hc : s₁ + s₂ + binOpCost op v₁ v₂ + 2 ≤ f) :
    evalLLS A (.binary op e₁ e₂) env f =
      some (evalBinOp op v₁ v₂, s₁ + s₂ + binOpCost op v₁ v₂ + 2, qs₁ ++ qs₂) := by
  have h : f = (f - 1) + 1 := (by omega); have h₁' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) h₁
  have h₂' := evalLLS_fuel_mono (f₂ := (f - 1) - s₁) (by omega) h₂
  rw [h, evalLLS, h₁']; dsimp only; rw [h₂']; dsimp only
  simp [show s₁ + s₂ + binOpCost op v₁ v₂ + 2 ≤ f - 1 + 1 by omega]

/-- Step helper for `LLSProg.ite`. -/
theorem evalLLS_ite {A c t fbr env f₁ f₂ f vc sc qsc vr sr qsr}
    (hc : evalLLS A c env f₁ = some (vc, sc, qsc))
    (hr : evalLLS A (if wordToBool vc then t else fbr) env f₂ = some (vr, sr, qsr))
    (hf1 : f₁ + 1 ≤ f) (hf2 : sc + f₂ + 1 ≤ f) :
    evalLLS A (.ite c t fbr) env f = some (vr, sc + sr + 1, qsc ++ qsr) := by
  have h : f = (f - 1) + 1 := (by omega); have hc' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) hc
  have hr' := evalLLS_fuel_mono (f₂ := (f - 1) - sc) (by omega) hr; rw [h, evalLLS, hc']; dsimp only; rw [hr']

/-- Step helper for `LLSProg.letE`. -/
theorem evalLLS_letE {A val body env f₁ f₂ f vv sv qsv vb sb qsb}
    (hv : evalLLS A val env f₁ = some (vv, sv, qsv))
    (hb : evalLLS A body (vv :: env) f₂ = some (vb, sb, qsb))
    (hf1 : f₁ + 1 ≤ f) (hf2 : sv + f₂ + 1 ≤ f) :
    evalLLS A (.letE val body) env f = some (vb, sv + sb + 1, qsv ++ qsb) := by
  have h : f = (f - 1) + 1 := (by omega); have hv' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) hv
  have hb' := evalLLS_fuel_mono (f₂ := (f - 1) - sv) (by omega) hb; rw [h, evalLLS, hv']; dsimp only; rw [hb']

/-- Step helper for `LLSProg.oracleQuery`. -/
theorem evalLLS_oracleQuery {A q env f₁ f vq sq qsq}
    (hq : evalLLS A q env f₁ = some (vq, sq, qsq)) (h1 : f₁ + 1 ≤ f)
    (h2 : sq + vq.length + 2 ≤ f) :
    evalLLS A (.oracleQuery q) env f = some ([A vq], sq + vq.length + 2, qsq ++ [vq]) := by
  have h : f = (f - 1) + 1 := (by omega); have hq' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) hq
  rw [h, evalLLS, hq']; dsimp only; simp [show sq + vq.length + 2 ≤ f - 1 + 1 by omega]

/-- Step helper for `LLSProg.simProg`. -/
theorem evalLLS_simProg {A cE aE bE env f₁ f₂ f₃ f vc sc qsc vx sx qsx vb sb qsb}
    (hc : evalLLS A cE env f₁ = some (vc, sc, qsc))
    (ha : evalLLS A aE env f₂ = some (vx, sx, qsx))
    (hb : evalLLS A bE env f₃ = some (vb, sb, qsb))
    (hf1 : f₁ + 1 ≤ f) (hf2 : sc + f₂ + 1 ≤ f) (hf3 : sc + sx + f₃ + 1 ≤ f)
    (hrem : sc + sx + sb + vb.length + vx.length + 5 ≤ f) :
    evalLLS A (.simProg cE aE bE) env f =
      some (match evalLLS (fun _ => false) (decodeProg vc) [vx] vb.length with
            | some (out, _, _) => pairWord [true] out
            | none => [],
            sc + sx + sb + vb.length + vx.length + 5, qsc ++ qsx ++ qsb) := by
  have h : f = (f - 1) + 1 := (by omega); have hc' := evalLLS_fuel_mono (f₂ := f - 1) (by omega) hc
  have ha' := evalLLS_fuel_mono (f₂ := (f - 1) - sc) (by omega) ha
  have hb' := evalLLS_fuel_mono (f₂ := (f - 1) - sc - sx) (by omega) hb
  rw [h, evalLLS, hc']; dsimp only; rw [ha']; dsimp only; rw [hb']; dsimp only
  simp [show vb.length + vx.length + 4 ≤ (f - 1) - sc - sx - sb by omega]

/-- Exact queried-set oracle extensionality for `evalLLS` and `evalLoop`. -/
private theorem evalLLS_evalLoop_oracle_ext (n : Nat) :
    (∀ A B p env fuel v s qs, fuel ≤ n →
      evalLLS A p env fuel = some (v, s, qs) → (∀ q ∈ qs, B q = A q) →
      evalLLS B p env fuel = some (v, s, qs)) ∧
    (∀ A B step env bs acc fuel v s qs, fuel ≤ n →
      evalLoop A step env bs acc fuel = some (v, s, qs) → (∀ q ∈ qs, B q = A q) →
      evalLoop B step env bs acc fuel = some (v, s, qs)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro A B p env fuel v s qs hfn hev hagree
        cases fuel with
        | zero => simp [evalLLS] at hev | succ f =>
            have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
            cases p with
            | var _ => simpa [evalLLS] using hev
            | const _ => simpa [evalLLS] using hev
            | unary op e =>
                simp only [evalLLS] at hev ⊢
                cases he : evalLLS A e env f with | none => simp [he] at hev | some r =>
                    rcases r with ⟨ve, se, qse⟩; simp only [he] at hev; split_ifs at hev with hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    simp [ihE A B e env f ve se qse (le_refl _) he hagree, hc]
            | binary op e₁ e₂ =>
                simp only [evalLLS] at hev ⊢
                cases h1 : evalLLS A e₁ env f with | none => simp [h1] at hev | some r =>
                    rcases r with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLLS A e₂ env (f - s₁) with | none => simp [h2] at hev | some r =>
                        rcases r with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev with hc
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp [ihE A B e₁ env f v₁ s₁ qs₁ (le_refl _) h1 (fun q hq => hagree q (by simp [hq])),
                              ihE A B e₂ env (f - s₁) v₂ s₂ qs₂ (by omega) h2 (fun q hq => hagree q (by simp [hq])), hc]
            | ite c t fbr =>
                simp only [evalLLS] at hev ⊢
                cases hc : evalLLS A c env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hr : evalLLS A (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [hr] at hev | some r =>
                        rcases r with ⟨vr, sr, qsr⟩
                        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [ihE A B c env f vc sc qsc (le_refl _) hc (fun q hq => hagree q (by simp [hq])),
                          ihE A B _ env (f - sc) vr sr qsr (by omega) hr (fun q hq => hagree q (by simp [hq]))]
            | letE val body =>
                simp only [evalLLS] at hev ⊢
                cases hv : evalLLS A val env f with | none => simp [hv] at hev | some r =>
                    rcases r with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalLLS A body (vv :: env) (f - sv) with
                    | none => simp [hb] at hev | some r =>
                        rcases r with ⟨vb, sb, qsb⟩
                        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [ihE A B val env f vv sv qsv (le_refl _) hv (fun q hq => hagree q (by simp [hq])),
                          ihE A B body (vv :: env) (f - sv) vb sb qsb (by omega) hb
                            (fun q hq => hagree q (by simp [hq]))]
            | loopBits xs init step =>
                simp only [evalLLS] at hev ⊢
                cases hx : evalLLS A xs env f with | none => simp [hx] at hev | some r =>
                    rcases r with ⟨vxs, sxs, qsxs⟩; simp only [hx] at hev
                    cases hi : evalLLS A init env (f - sxs) with
                    | none => simp [hi] at hev | some r =>
                        rcases r with ⟨vacc, sacc, qsacc⟩; simp only [hi] at hev
                        cases hl : evalLoop A step env vxs vacc (f - sxs - sacc) with
                        | none => simp [hl] at hev | some r =>
                            rcases r with ⟨vres, sloop, qsloop⟩
                            simp only [hl, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            simp only [ihE A B xs env f vxs sxs qsxs (le_refl _) hx
                                (fun q hq => hagree q (by simp [hq])),
                              ihE A B init env (f - sxs) vacc sacc qsacc (by omega) hi
                                (fun q hq => hagree q (by simp [hq])),
                              ihL A B step env vxs vacc (f - sxs - sacc) vres sloop qsloop (by omega) hl
                                (fun q hq => hagree q (by simp [hq]))]
            | oracleQuery q =>
                simp only [evalLLS] at hev ⊢
                cases hq : evalLLS A q env f with | none => simp [hq] at hev | some r =>
                    rcases r with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev with hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    simp [ihE A B q env f vq sq qsq (le_refl _) hq (fun q' hq' => hagree q' (by simp [hq'])),
                          hc, hagree vq (by simp)]
            | simProg cE aE bE =>
                simp only [evalLLS] at hev ⊢
                cases hc : evalLLS A cE env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalLLS A aE env (f - sc) with | none => simp [ha] at hev | some r =>
                        rcases r with ⟨vx, sx, qsx⟩; simp only [ha] at hev
                        cases hb : evalLLS A bE env (f - sc - sx) with
                        | none => simp [hb] at hev | some r =>
                            rcases r with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev with hrem
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            simp [ihE A B cE env f vc sc qsc (le_refl _) hc (fun q hq => hagree q (by simp [hq])),
                              ihE A B aE env (f - sc) vx sx qsx (by omega) ha (fun q hq => hagree q (by simp [hq])),
                              ihE A B bE env (f - sc - sx) vb sb qsb (by omega) hb
                                (fun q hq => hagree q (by simp [hq])),
                              hrem]
      · intro A B step env bs acc fuel v s qs hfn hev hagree
        cases bs with
        | nil => simpa [evalLoop] using hev | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at hev | succ f =>
                have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2; simp only [evalLoop] at hev ⊢
                cases h1 : evalLLS A step (acc :: [b] :: env) f with
                | none => simp [h1] at hev | some r =>
                    rcases r with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop A step env bs acc' (f - s₁) with
                    | none => simp [h2] at hev | some r =>
                        rcases r with ⟨res, s₂, qs₂⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [ihE A B step (acc :: [b] :: env) f acc' s₁ qs₁ (le_refl _) h1
                            (fun q hq => hagree q (by simp [hq])),
                          ihL A B step env bs acc' (f - s₁) res s₂ qs₂ (by omega) h2
                            (fun q hq => hagree q (by simp [hq]))]

/-- Exact queried-set oracle extensionality for `evalLLS`. -/
theorem evalLLS_oracle_ext {A B p env fuel v s qs}
    (h : evalLLS A p env fuel = some (v, s, qs)) (hagree : ∀ q ∈ qs, B q = A q) :
    evalLLS B p env fuel = some (v, s, qs) :=
  (evalLLS_evalLoop_oracle_ext fuel).1 A B p env fuel v s qs (le_refl _) h hagree

/-- An oracle-free program makes no queries and evaluates identically under every oracle `B`. -/
theorem evalLLS_oracleFree {A B p env fuel v s qs} (hof : oracleFree p = true)
    (h : evalLLS A p env fuel = some (v, s, qs)) :
    qs = [] ∧ evalLLS B p env fuel = some (v, s, []) := by
  have hq := ((evalLLS_evalLoop_invariants fuel).1 A p env fuel v s qs (le_refl _) h).2.2.2.2.2 hof
  subst hq; exact ⟨rfl, evalLLS_oracle_ext h (fun _ hmem => by cases hmem)⟩

/-- Scope-closedness: a program closed at `env.length` ignores trailing environment bindings. -/
private theorem evalLLS_evalLoop_closedAt (n : Nat) :
    (∀ A p env extra fuel, fuel ≤ n → closedAt env.length p = true →
      evalLLS A p (env ++ extra) fuel = evalLLS A p env fuel) ∧
    (∀ A step env extra bs acc fuel, fuel ≤ n → closedAt (env.length + 2) step = true →
      evalLoop A step (env ++ extra) bs acc fuel = evalLoop A step env bs acc fuel) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro A p env extra fuel hfn hcl
        cases fuel with
        | zero => simp [evalLLS] | succ f =>
            have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
            cases p with
            | var idx =>
                simp only [closedAt, decide_eq_true_eq] at hcl
                simp [evalLLS, List.getD_eq_getElem?_getD, List.getElem?_append_left hcl]
            | const _ => simp [evalLLS]
            | unary _ e => simp only [closedAt] at hcl; simp only [evalLLS, ihE A e env extra f (le_refl _) hcl]
            | binary _ e₁ e₂ =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalLLS, ihE A e₁ env extra f (le_refl _) hcl.1]
                cases evalLLS A e₁ env f with
                | none => rfl
                | some r => rcases r with ⟨_, s₁, _⟩; simp only [ihE A e₂ env extra (f - s₁) (by omega) hcl.2]
            | ite c t fbr =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalLLS, ihE A c env extra f (le_refl _) hcl.1.1]
                cases evalLLS A c env f with | none => rfl | some r =>
                    rcases r with ⟨vc, sc, _⟩
                    have hbr : closedAt env.length (if wordToBool vc then t else fbr) = true := by
                      split_ifs <;> [exact hcl.1.2; exact hcl.2]
                    simp only [ihE A _ env extra (f - sc) (by omega) hbr]
            | letE val body =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalLLS, ihE A val env extra f (le_refl _) hcl.1]
                cases evalLLS A val env f with | none => rfl | some r =>
                    rcases r with ⟨vv, sv, _⟩
                    have heq := ihE A body (vv :: env) extra (f - sv) (by omega) (by simpa using hcl.2)
                    simp only [List.cons_append] at heq; simp only [heq]
            | loopBits xs init step =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalLLS, ihE A xs env extra f (le_refl _) hcl.1.1]
                cases evalLLS A xs env f with | none => rfl | some r =>
                    rcases r with ⟨vxs, sxs, _⟩; simp only [ihE A init env extra (f - sxs) (by omega) hcl.1.2]
                    cases evalLLS A init env (f - sxs) with | none => rfl | some r =>
                        rcases r with ⟨vacc, sacc, _⟩
                        simp only [ihL A step env extra vxs vacc (f - sxs - sacc) (by omega) hcl.2]
            | oracleQuery q => simp only [closedAt] at hcl; simp only [evalLLS, ihE A q env extra f (le_refl _) hcl]
            | simProg cE aE bE =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalLLS, ihE A cE env extra f (le_refl _) hcl.1.1]
                cases evalLLS A cE env f with | none => rfl | some r =>
                    rcases r with ⟨_, sc, _⟩; simp only [ihE A aE env extra (f - sc) (by omega) hcl.1.2]
                    cases evalLLS A aE env (f - sc) with
                    | none => rfl
                    | some r => rcases r with ⟨_, sx, _⟩; simp only [ihE A bE env extra (f - sc - sx) (by omega) hcl.2]
      · intro A step env extra bs acc fuel hfn hcl
        cases bs with
        | nil => simp [evalLoop] | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] | succ f =>
                have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2; simp only [evalLoop]
                have heq := ihE A step (acc :: [b] :: env) extra f (le_refl _) (by simpa using hcl)
                simp only [List.cons_append] at heq; rw [heq]
                cases evalLLS A step (acc :: [b] :: env) f with
                | none => rfl
                | some r =>
                    rcases r with ⟨acc', s₁, _⟩; simp only [ihL A step env extra bs acc' (f - s₁) (by omega) hcl]

/-- Scope-closedness for `evalLLS`. -/
theorem evalLLS_closedAt {A p env extra fuel} (hcl : closedAt env.length p = true) :
    evalLLS A p (env ++ extra) fuel = evalLLS A p env fuel :=
  (evalLLS_evalLoop_closedAt fuel).1 A p env extra fuel (le_refl _) hcl

/-- General fold correctness & step-bound lemma for `evalLoop`: if each bit step maps `acc` to
`next acc b` within `stepCost` steps (and maintains `Inv`), then `evalLoop` computes
`bs.foldl next acc` within `bs.length * (stepCost + 1)` steps. -/
theorem evalLoop_bound {A : Lang} {step : LLSProg} {env : List Word}
    {Inv : Word → Prop} {next : Word → Bool → Word} {stepCost : Nat}
    (hstep : ∀ acc b, Inv acc →
      ∃ s, s ≤ stepCost ∧
        evalLLS A step (acc :: [b] :: env) stepCost = some (next acc b, s, []) ∧
        Inv (next acc b)) :
    ∀ (bs : List Bool) (acc : Word) (fuel : Nat),
      Inv acc → bs.length * (stepCost + 1) ≤ fuel →
      ∃ s, s ≤ bs.length * (stepCost + 1) ∧
        evalLoop A step env bs acc fuel = some (bs.foldl next acc, s, []) ∧
        Inv (bs.foldl next acc) := by
  intro bs; induction bs with
  | nil => intro acc fuel hInv _; exact ⟨0, Nat.zero_le _, by simp [evalLoop], hInv⟩
  | cons b bs ih =>
      intro acc fuel hInv hfuel
      cases fuel with
      | zero => simp at hfuel | succ f =>
          have hmul : (bs.length + 1) * (stepCost + 1) = bs.length * (stepCost + 1) + (stepCost + 1) := by
            ring
          have hf_eq : bs.length * (stepCost + 1) + (stepCost + 1) ≤ f + 1 := by
            simpa [List.length_cons, hmul] using hfuel
          obtain ⟨s₁, hs₁, hev₁, hInv'⟩ := hstep acc b hInv
          have hev₁' := evalLLS_fuel_mono (f₂ := f) (by omega) hev₁
          obtain ⟨s₂, hs₂, hev₂, hInv''⟩ := ih (next acc b) (f - s₁) hInv' (by omega)
          refine ⟨s₁ + s₂ + 1, by simp only [List.length_cons, hmul]; omega, ?_, hInv''⟩
          rw [evalLoop, hev₁']; dsimp only; rw [hev₂]; rfl

/-- Syntactically inline a closed 1-argument oracle machine `pB` (normalized to output a 1-bit
word `[wordToBool out]`) at every `oracleQuery` site of `p`. -/
def inlineOracle (pB : LLSProg) : LLSProg → LLSProg
  | .var i => .var i
  | .const w => .const w
  | .unary op e => .unary op (inlineOracle pB e)
  | .binary op e₁ e₂ => .binary op (inlineOracle pB e₁) (inlineOracle pB e₂)
  | .ite c t f => .ite (inlineOracle pB c) (inlineOracle pB t) (inlineOracle pB f)
  | .letE v body => .letE (inlineOracle pB v) (inlineOracle pB body)
  | .loopBits xs init step =>
      .loopBits (inlineOracle pB xs) (inlineOracle pB init) (inlineOracle pB step)
  | .oracleQuery q => .letE (inlineOracle pB q) (.ite pB (.const [true]) (.const [false]))
  | .simProg c a b => .simProg (inlineOracle pB c) (inlineOracle pB a) (inlineOracle pB b)

/-- `inlineOracle pB p` preserves `closedAt d` whenever `closedAt 1 pB = true`. -/
theorem inlineOracle_closedAt {pB : LLSProg} (hclB : closedAt 1 pB = true) (d : Nat) (p : LLSProg) :
    closedAt d p = true → closedAt d (inlineOracle pB p) = true := by
  induction p generalizing d with
  | var _ => exact id
  | const _ => exact id
  | unary _ _ ih => exact ih d
  | binary _ _ _ ih₁ ih₂ =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]; exact fun ⟨h₁, h₂⟩ => ⟨ih₁ d h₁, ih₂ d h₂⟩
  | ite _ _ _ ihc iht ihf =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]
      exact fun ⟨⟨hc, ht⟩, hf⟩ => ⟨⟨ihc d hc, iht d ht⟩, ihf d hf⟩
  | letE _ _ ihv ihb =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]; exact fun ⟨hv, hb⟩ => ⟨ihv d hv, ihb (d + 1) hb⟩
  | loopBits _ _ _ ihx ihi ihs =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]
      exact fun ⟨⟨hx, hi⟩, hs⟩ => ⟨⟨ihx d hx, ihi d hi⟩, ihs (d + 2) hs⟩
  | oracleQuery _ ih =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]
      exact fun h => ⟨ih d h, ⟨⟨closedAt_mono (by omega : 1 ≤ d + 1) pB hclB, trivial⟩, trivial⟩⟩
  | simProg _ _ _ ihc iha ihb =>
      simp only [inlineOracle, closedAt, Bool.and_eq_true]
      exact fun ⟨⟨hc, ha⟩, hb⟩ => ⟨⟨ihc d hc, iha d ha⟩, ihb d hb⟩

/-- Simulation theorem for `inlineOracle`: if `pB` (closed at depth `1`) decides `B` using oracle
`C` within `M` steps on all queries in `qs`, then `inlineOracle pB p` reproduces every execution
of `p` with oracle `B` using oracle `C` within `s * (M + 5)` steps. -/
private theorem evalLLS_evalLoop_inlineOracle (n : Nat) :
    (∀ B C p pB env fuel v s qs M, fuel ≤ n → closedAt 1 pB = true →
      (∀ q ∈ qs, ∃ out sB qsB, evalLLS C pB [q] M = some (out, sB, qsB) ∧ wordToBool out = B q) →
      evalLLS B p env fuel = some (v, s, qs) →
      ∃ s' qs', s' ≤ s * (M + 5) ∧ evalLLS C (inlineOracle pB p) env (s * (M + 5)) = some (v, s', qs')) ∧
    (∀ B C step pB env bs acc fuel v s qs M, fuel ≤ n → closedAt 1 pB = true →
      (∀ q ∈ qs, ∃ out sB qsB, evalLLS C pB [q] M = some (out, sB, qsB) ∧ wordToBool out = B q) →
      evalLoop B step env bs acc fuel = some (v, s, qs) →
      ∃ s' qs', s' ≤ s * (M + 5) ∧
        evalLoop C (inlineOracle pB step) env bs acc (s * (M + 5)) = some (v, s', qs')) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      constructor
      · intro B C p pB env fuel v s qs M hfn hcl hB hev
        cases fuel with
        | zero => simp [evalLLS] at hev | succ f =>
            have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2
            cases p with
            | var _ =>
                simp only [evalLLS, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨1, [], by omega, evalLLS_var (by omega)⟩
            | const w =>
                simp only [evalLLS] at hev; split_ifs at hev with hc
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                exact ⟨w.length + 1, [], by nlinarith, evalLLS_const (by nlinarith)⟩
            | unary op e =>
                simp only [evalLLS] at hev
                cases he : evalLLS B e env f with | none => simp [he] at hev | some r =>
                    rcases r with ⟨ve, se, qse⟩; simp only [he] at hev; split_ifs at hev with hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨se', qse', hse', hev'⟩ := ihE B C e pB env f ve se qse M (le_refl _) hcl hB he
                    exact ⟨_, qse', by nlinarith, evalLLS_unary hev' (by nlinarith) (by nlinarith)⟩
            | binary op e₁ e₂ =>
                simp only [evalLLS] at hev
                cases h1 : evalLLS B e₁ env f with | none => simp [h1] at hev | some r =>
                    rcases r with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLLS B e₂ env (f - s₁) with | none => simp [h2] at hev | some r =>
                        rcases r with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev; split_ifs at hev with hc
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨s₁', qs₁', hs₁', hev₁'⟩ :=
                          ihE B C e₁ pB env f v₁ s₁ qs₁ M (le_refl _) hcl (fun q hq => hB q (by simp [hq])) h1
                        obtain ⟨s₂', qs₂', hs₂', hev₂'⟩ :=
                          ihE B C e₂ pB env (f - s₁) v₂ s₂ qs₂ M (by omega) hcl (fun q hq => hB q (by simp [hq])) h2
                        exact ⟨_, _, by nlinarith,
                          evalLLS_binary hev₁' hev₂' (by nlinarith) (by nlinarith) (by nlinarith)⟩
            | ite c t fbr =>
                simp only [evalLLS] at hev
                cases hc : evalLLS B c env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases hr : evalLLS B (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [hr] at hev | some r =>
                        rcases r with ⟨vr, sr, qsr⟩
                        simp only [hr, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨sc', qsc', hsc', hevc'⟩ :=
                          ihE B C c pB env f vc sc qsc M (le_refl _) hcl (fun q hq => hB q (by simp [hq])) hc
                        obtain ⟨sr', qsr', hsr', hevr'⟩ := ihE B C (if wordToBool vc then t else fbr)
                          pB env (f - sc) vr sr qsr M (by omega) hcl (fun q hq => hB q (by simp [hq])) hr
                        have hbr : inlineOracle pB (if wordToBool vc then t else fbr) =
                            if wordToBool vc then inlineOracle pB t else inlineOracle pB fbr := by split_ifs <;> rfl
                        rw [hbr] at hevr'
                        exact ⟨_, _, by nlinarith, evalLLS_ite hevc' hevr' (by nlinarith) (by nlinarith)⟩
            | letE val body =>
                simp only [evalLLS] at hev
                cases hv : evalLLS B val env f with | none => simp [hv] at hev | some r =>
                    rcases r with ⟨vv, sv, qsv⟩; simp only [hv] at hev
                    cases hb : evalLLS B body (vv :: env) (f - sv) with
                    | none => simp [hb] at hev | some r =>
                        rcases r with ⟨vb, sb, qsb⟩
                        simp only [hb, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨sv', qsv', hsv', hevv'⟩ :=
                          ihE B C val pB env f vv sv qsv M (le_refl _) hcl (fun q hq => hB q (by simp [hq])) hv
                        obtain ⟨sb', qsb', hsb', hevb'⟩ := ihE B C body pB (vv :: env) (f - sv) vb sb qsb M
                          (by omega) hcl (fun q hq => hB q (by simp [hq])) hb
                        exact ⟨_, _, by nlinarith, evalLLS_letE hevv' hevb' (by nlinarith) (by nlinarith)⟩
            | loopBits xs init step =>
                simp only [evalLLS] at hev
                cases hx : evalLLS B xs env f with | none => simp [hx] at hev | some r =>
                    rcases r with ⟨vxs, sxs, qsxs⟩; simp only [hx] at hev
                    cases hi : evalLLS B init env (f - sxs) with
                    | none => simp [hi] at hev | some r =>
                        rcases r with ⟨vacc, sacc, qsacc⟩; simp only [hi] at hev
                        cases hl : evalLoop B step env vxs vacc (f - sxs - sacc) with
                        | none => simp [hl] at hev | some r =>
                            rcases r with ⟨vres, sloop, qsloop⟩
                            simp only [hl, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨sxs', qsxs', hsxs', hevx'⟩ :=
                              ihE B C xs pB env f vxs sxs qsxs M (le_refl _) hcl (fun q hq => hB q (by simp [hq])) hx
                            obtain ⟨sacc', qsacc', hsacc', hevi'⟩ := ihE B C init pB env (f - sxs) vacc sacc qsacc M
                              (by omega) hcl (fun q hq => hB q (by simp [hq])) hi
                            obtain ⟨sloop', qsloop', hsloop', hevl'⟩ := ihL B C step pB env vxs vacc (f - sxs - sacc)
                              vres sloop qsloop M (by omega) hcl (fun q hq => hB q (by simp [hq])) hl
                            have hdist : (sxs + sacc + sloop + 1) * (M + 5) =
                                sxs * (M + 5) + sacc * (M + 5) + sloop * (M + 5) + (M + 5) := by ring
                            have htot : (sxs + sacc + sloop + 1) * (M + 5) =
                                ((sxs + sacc + sloop + 1) * (M + 5) - 1) + 1 := by omega
                            have hevx'' := evalLLS_fuel_mono
                              (f₂ := (sxs + sacc + sloop + 1) * (M + 5) - 1) (by omega) hevx'
                            have hevi'' := evalLLS_fuel_mono
                              (f₂ := ((sxs + sacc + sloop + 1) * (M + 5) - 1) - sxs') (by omega) hevi'
                            have hevl'' := evalLoop_fuel_mono
                              (f₂ := ((sxs + sacc + sloop + 1) * (M + 5) - 1) - sxs' - sacc') (by omega) hevl'
                            refine ⟨sxs' + sacc' + sloop' + 1, qsxs' ++ qsacc' ++ qsloop', by omega, ?_⟩
                            rw [inlineOracle, htot, evalLLS, hevx'']; dsimp only; rw [hevi'']; dsimp only; rw [hevl'']
            | oracleQuery q =>
                simp only [evalLLS] at hev
                cases hq : evalLLS B q env f with | none => simp [hq] at hev | some r =>
                    rcases r with ⟨vq, sq, qsq⟩; simp only [hq] at hev; split_ifs at hev with hc
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨sq', qsq', hsq', hevq'⟩ :=
                      ihE B C q pB env f vq sq qsq M (le_refl _) hcl (fun q' hq' => hB q' (by simp [hq'])) hq
                    obtain ⟨outB, sB, qsB, hevB, houtB⟩ := hB vq (by simp)
                    have hsB : sB ≤ M := evalLLS_steps_le hevB
                    have hevB_env : evalLLS C pB (vq :: env) M = some (outB, sB, qsB) := by
                      simpa using (evalLLS_closedAt (A := C) (env := [vq]) (extra := env) (fuel := M) hcl).trans hevB
                    have hbr : evalLLS C (if wordToBool outB then .const [true] else .const [false])
                        (vq :: env) 2 = some ([B vq], 2, []) := by
                      rw [houtB]; cases B vq <;> exact evalLLS_const (by simp)
                    have hite := evalLLS_ite hevB_env hbr (f := M + 3) (by omega) (by omega)
                    exact ⟨_, _, by nlinarith, evalLLS_letE hevq' hite (by nlinarith) (by nlinarith)⟩
            | simProg cE aE bE =>
                simp only [evalLLS] at hev
                cases hc : evalLLS B cE env f with | none => simp [hc] at hev | some r =>
                    rcases r with ⟨vc, sc, qsc⟩; simp only [hc] at hev
                    cases ha : evalLLS B aE env (f - sc) with | none => simp [ha] at hev | some r =>
                        rcases r with ⟨vx, sx, qsx⟩; simp only [ha] at hev
                        cases hb : evalLLS B bE env (f - sc - sx) with
                        | none => simp [hb] at hev | some r =>
                            rcases r with ⟨vb, sb, qsb⟩; simp only [hb] at hev; split_ifs at hev with hrem
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨sc', qsc', hsc', hevc'⟩ :=
                              ihE B C cE pB env f vc sc qsc M (le_refl _) hcl (fun q hq => hB q (by simp [hq])) hc
                            obtain ⟨sx', qsx', hsx', heva'⟩ := ihE B C aE pB env (f - sc) vx sx qsx M
                              (by omega) hcl (fun q hq => hB q (by simp [hq])) ha
                            obtain ⟨sb', qsb', hsb', hevb'⟩ := ihE B C bE pB env (f - sc - sx) vb sb qsb M
                              (by omega) hcl (fun q hq => hB q (by simp [hq])) hb
                            exact ⟨_, _, by nlinarith, evalLLS_simProg hevc' heva' hevb'
                              (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)⟩
      · intro B C step pB env bs acc fuel v s qs M hfn hcl hB hev
        cases bs with
        | nil =>
            simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
            exact ⟨0, [], Nat.zero_le _, by simp [evalLoop]⟩
        | cons b bs =>
            cases fuel with
            | zero => simp [evalLoop] at hev | succ f =>
                have ihE := (ih f (by omega)).1; have ihL := (ih f (by omega)).2; simp only [evalLoop] at hev
                cases h1 : evalLLS B step (acc :: [b] :: env) f with
                | none => simp [h1] at hev | some r =>
                    rcases r with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop B step env bs acc' (f - s₁) with
                    | none => simp [h2] at hev | some r =>
                        rcases r with ⟨res, s₂, qs₂⟩
                        simp only [h2, Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨s₁', qs₁', hs₁', hev₁'⟩ := ihE B C step pB (acc :: [b] :: env) f acc' s₁ qs₁ M
                          (le_refl _) hcl (fun q hq => hB q (by simp [hq])) h1
                        obtain ⟨s₂', qs₂', hs₂', hev₂'⟩ := ihL B C step pB env bs acc' (f - s₁) res s₂ qs₂ M
                          (by omega) hcl (fun q hq => hB q (by simp [hq])) h2
                        have hdist : (s₁ + s₂ + 1) * (M + 5) = s₁ * (M + 5) + s₂ * (M + 5) + (M + 5) := by ring
                        have htot : (s₁ + s₂ + 1) * (M + 5) = ((s₁ + s₂ + 1) * (M + 5) - 1) + 1 := by omega
                        have hev₁'' := evalLLS_fuel_mono (f₂ := (s₁ + s₂ + 1) * (M + 5) - 1) (by omega) hev₁'
                        have hev₂'' := evalLoop_fuel_mono
                          (f₂ := ((s₁ + s₂ + 1) * (M + 5) - 1) - s₁') (by omega) hev₂'
                        refine ⟨s₁' + s₂' + 1, qs₁' ++ qs₂', by omega, ?_⟩
                        rw [htot, evalLoop, hev₁'']; dsimp only; rw [hev₂'']

/-- Top-level oracle inlining theorem for `evalLLS`. -/
theorem evalLLS_inlineOracle {B C p pB env fuel v s qs M}
    (hcl : closedAt 1 pB = true)
    (hB : ∀ q ∈ qs, ∃ out sB qsB,
      evalLLS C pB [q] M = some (out, sB, qsB) ∧ wordToBool out = B q)
    (hev : evalLLS B p env fuel = some (v, s, qs)) :
    ∃ s' qs', s' ≤ s * (M + 5) ∧
      evalLLS C (inlineOracle pB p) env (s * (M + 5)) = some (v, s', qs') :=
  (evalLLS_evalLoop_inlineOracle fuel).1 B C p pB env fuel v s qs M (le_refl _) hcl hB hev

/-! ## Section 3: Polynomial & Exponential Bounds, `PolyFn`, `InP`, `InNP`, `InE` -/

/-- Canonical polynomial time bound `n ^ c + c`. -/
def polyBound (c n : Nat) : Nat := n ^ c + c

/-- Canonical deterministic exponential time bound `2 ^ (c * n + c)`. -/
def expBound (c n : Nat) : Nat := 2 ^ (c * n + c)

/-- `polyBound` is monotone in input length `n`. -/
theorem polyBound_mono_n {c n₁ n₂ : Nat} (h : n₁ ≤ n₂) : polyBound c n₁ ≤ polyBound c n₂ := by
  unfold polyBound; exact Nat.add_le_add_right (Nat.pow_le_pow_left h c) c

/-- `polyBound` is monotone in exponent `c` whenever `c₁ ≥ 1`. -/
theorem polyBound_mono_c {c₁ c₂ n : Nat} (hc : 1 ≤ c₁) (hle : c₁ ≤ c₂) :
    polyBound c₁ n ≤ polyBound c₂ n := by
  unfold polyBound
  cases n with
  | zero =>
      rw [Nat.zero_pow (by omega), Nat.zero_pow (by omega)]; omega
  | succ k =>
      have hpow : (k + 1) ^ c₁ ≤ (k + 1) ^ c₂ := Nat.pow_le_pow_right (by omega) hle; omega

/-- Sum of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_add_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ n + polyBound c₂ n ≤ polyBound c n := by
  refine ⟨c₁ + c₂ + 3, fun n => ?_⟩
  unfold polyBound
  match n with
  | 0 =>
      have h1 : 0 ^ c₁ ≤ 1 := (by cases c₁ <;> simp); have h2 : 0 ^ c₂ ≤ 1 := by cases c₂ <;> simp
      have h3 : 0 ^ (c₁ + c₂ + 3) = 0 := Nat.zero_pow (by omega); omega
  | 1 => simp; omega
  | r + 2 =>
      have h1 : (r + 2) ^ c₁ ≤ (r + 2) ^ (c₁ + c₂) := Nat.pow_le_pow_right (by omega) (by omega)
      have h2 : (r + 2) ^ c₂ ≤ (r + 2) ^ (c₁ + c₂) := Nat.pow_le_pow_right (by omega) (by omega)
      have hstep : 2 * (r + 2) ^ (c₁ + c₂) ≤ (r + 2) ^ (c₁ + c₂ + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
      have hstep2 : (r + 2) ^ (c₁ + c₂ + 1) ≤ (r + 2) ^ (c₁ + c₂ + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Product of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_mul_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ n * polyBound c₂ n ≤ polyBound c n := by
  let K := (c₁ + 2) * (c₂ + 2)
  refine ⟨K + c₁ + c₂ + 3, fun n => ?_⟩
  unfold polyBound
  match n with
  | 0 =>
      have h1 : 0 ^ c₁ ≤ 1 := (by cases c₁ <;> simp); have h2 : 0 ^ c₂ ≤ 1 := by cases c₂ <;> simp
      have hprod : (0 ^ c₁ + c₁) * (0 ^ c₂ + c₂) ≤ (1 + c₁) * (1 + c₂) :=
        Nat.mul_le_mul (by omega) (by omega)
      have hK : (1 + c₁) * (1 + c₂) ≤ K := Nat.mul_le_mul (by omega) (by omega)
      have h3 : 0 ^ (K + c₁ + c₂ + 3) = 0 := Nat.zero_pow (by omega); omega
  | 1 =>
      simp only [one_pow]
      have hK : (1 + c₁) * (1 + c₂) ≤ K := Nat.mul_le_mul (by omega) (by omega); omega
  | r + 2 =>
      have h1 : (r + 2) ^ c₁ + c₁ ≤ (1 + c₁) * (r + 2) ^ c₁ := by
        have : 1 ≤ (r + 2) ^ c₁ := Nat.one_le_pow _ _ (by omega); nlinarith
      have h2 : (r + 2) ^ c₂ + c₂ ≤ (1 + c₂) * (r + 2) ^ c₂ := by
        have : 1 ≤ (r + 2) ^ c₂ := Nat.one_le_pow _ _ (by omega); nlinarith
      have hprod : ((r + 2) ^ c₁ + c₁) * ((r + 2) ^ c₂ + c₂) ≤ K * (r + 2) ^ (c₁ + c₂) := by
        calc ((r + 2) ^ c₁ + c₁) * ((r + 2) ^ c₂ + c₂)
            ≤ ((1 + c₁) * (r + 2) ^ c₁) * ((1 + c₂) * (r + 2) ^ c₂) := Nat.mul_le_mul h1 h2
          _ = ((1 + c₁) * (1 + c₂)) * ((r + 2) ^ c₁ * (r + 2) ^ c₂) := by ring
          _ ≤ K * (r + 2) ^ (c₁ + c₂) := by
              rw [← Nat.pow_add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))
      have hKpow : K ≤ (r + 2) ^ K :=
        le_trans (le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left (by omega) K)
      have hbound : K * (r + 2) ^ (c₁ + c₂) ≤ (r + 2) ^ (K + c₁ + c₂) := by
        rw [show K + c₁ + c₂ = K + (c₁ + c₂) by omega, Nat.pow_add (r + 2) K (c₁ + c₂)]
        exact Nat.mul_le_mul_right _ hKpow
      have hfin : (r + 2) ^ (K + c₁ + c₂) ≤ (r + 2) ^ (K + c₁ + c₂ + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Composition of two polynomial bounds is bounded by a single `polyBound`. -/
theorem polyBound_comp_le (c₁ c₂ : Nat) :
    ∃ c, ∀ n, polyBound c₁ (polyBound c₂ n) ≤ polyBound c n := by
  let K := (c₂ + 2) ^ c₁ + c₁
  refine ⟨K + c₁ * c₂ + 3, fun n => ?_⟩
  unfold polyBound
  match n with
  | 0 =>
      have h0 : 0 ^ c₂ ≤ 1 := by cases c₂ <;> simp
      have h1 : (0 ^ c₂ + c₂) ^ c₁ ≤ (c₂ + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) c₁
      have h3 : 0 ^ (K + c₁ * c₂ + 3) = 0 := Nat.zero_pow (by omega); omega
  | 1 =>
      simp only [one_pow]
      have h1 : (1 + c₂) ^ c₁ ≤ (c₂ + 2) ^ c₁ := Nat.pow_le_pow_left (by omega) c₁; omega
  | r + 2 =>
      have hbase : (r + 2) ^ c₂ + c₂ ≤ (c₂ + 2) * (r + 2) ^ c₂ := by
        have : 1 ≤ (r + 2) ^ c₂ := Nat.one_le_pow _ _ (by omega); nlinarith
      have hpow : ((r + 2) ^ c₂ + c₂) ^ c₁ ≤ (c₂ + 2) ^ c₁ * (r + 2) ^ (c₁ * c₂) := by
        calc ((r + 2) ^ c₂ + c₂) ^ c₁
            ≤ ((c₂ + 2) * (r + 2) ^ c₂) ^ c₁ := Nat.pow_le_pow_left hbase c₁
          _ = (c₂ + 2) ^ c₁ * ((r + 2) ^ c₂) ^ c₁ := Nat.mul_pow _ _ _
          _ = (c₂ + 2) ^ c₁ * (r + 2) ^ (c₁ * c₂) := by rw [← Nat.pow_mul, Nat.mul_comm c₂ c₁]
      have hKpow : (c₂ + 2) ^ c₁ ≤ (r + 2) ^ K :=
        le_trans (le_trans (by omega) (le_of_lt Nat.lt_two_pow_self))
          (Nat.pow_le_pow_left (by omega) K)
      have hmul : (c₂ + 2) ^ c₁ * (r + 2) ^ (c₁ * c₂) ≤ (r + 2) ^ (K + c₁ * c₂) := by
        rw [Nat.pow_add (r + 2) K (c₁ * c₂)]; exact Nat.mul_le_mul_right _ hKpow
      have hfin : (r + 2) ^ (K + c₁ * c₂) ≤ (r + 2) ^ (K + c₁ * c₂ + 3) :=
        Nat.pow_le_pow_right (by omega) (by omega)
      omega

/-- Every polynomial bound `polyBound c n` is bounded by `expBound (c + 2) n`. -/
theorem polyBound_le_expBound (c n : Nat) : polyBound c n ≤ expBound (c + 2) n := by
  unfold polyBound expBound
  have h1 : n ^ c ≤ (2 ^ n) ^ c := Nat.pow_le_pow_left (le_of_lt Nat.lt_two_pow_self) c
  rw [← Nat.pow_mul, Nat.mul_comm n c] at h1
  have h2 : c ≤ 2 ^ c := le_of_lt Nat.lt_two_pow_self
  have h3 : 2 ^ (c * n) ≤ 2 ^ ((c + 2) * n + c) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h4 : 2 ^ c ≤ 2 ^ ((c + 2) * n + c) :=
    Nat.pow_le_pow_right (by omega) (by nlinarith)
  have h5 : 2 ^ ((c + 2) * n + c) + 2 ^ ((c + 2) * n + c) ≤ 2 ^ ((c + 2) * n + (c + 2)) := by
    have : 2 * 2 ^ ((c + 2) * n + c) = 2 ^ ((c + 2) * n + c + 1) := by
      rw [Nat.pow_succ, Nat.mul_comm]
    have hle : 2 ^ ((c + 2) * n + c + 1) ≤ 2 ^ ((c + 2) * n + (c + 2)) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    omega
  omega

/-- An oracle-free closed program `p` computes `f : Word → Word` in `polyBound c |x|` steps. -/
def ComputesIn (p : LLSProg) (c : Nat) (f : Word → Word) : Prop :=
  oracleFree p = true ∧
  closedAt 1 p = true ∧
  ∀ x : Word, ∃ s, evalLLS (fun _ => false) p [x] (polyBound c x.length) = some (f x, s, [])

/-- Polynomial-time computable word transducer. -/
def PolyFn (f : Word → Word) : Prop := ∃ p c, ComputesIn p c f

/-- Every `PolyFn` has a polynomial output-length bound. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c, ∀ x : Word, (f x).length ≤ polyBound c x.length := by
  rcases hf with ⟨p, c, _, _, hev⟩
  obtain ⟨c', hc'⟩ := polyBound_add_le 1 c
  refine ⟨c', fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x
  have hlen := evalLLS_output_length_le hs; have hst := evalLLS_steps_le hs
  simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hlen
  have h1 : x.length ≤ polyBound 1 x.length := (by simp [polyBound]); have := hc' x.length; omega

/-- Concrete deterministic polynomial time `P`. -/
def InP (L : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, wordToBool (f x) = L x

/-- Concrete nondeterministic polynomial time `NP`. -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Word → Word) (c : Nat), PolyFn V ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c x.length ∧ wordToBool (V (pairWord x w)) = true

/-- Concrete deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : LLSProg) (c : Nat),
    oracleFree p = true ∧
    closedAt 1 p = true ∧
    ∀ x : Word, ∃ out s,
      evalLLS (fun _ => false) p [x] (expBound c x.length) = some (out, s, []) ∧
      wordToBool out = L x

/-- Identity function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) :=
  ⟨.var 0, 1, rfl, rfl, fun x => ⟨1, evalLLS_var (by simp [polyBound])⟩⟩

/-- Constant word function is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) := by
  refine ⟨.const w, w.length + 1, rfl, rfl, fun x => ⟨w.length + 1, ?_⟩⟩
  have hle : w.length + 1 ≤ polyBound (w.length + 1) x.length := by unfold polyBound; omega
  have hpos : polyBound (w.length + 1) x.length = (polyBound (w.length + 1) x.length - 1) + 1 := by
    omega
  rw [hpos, evalLLS]; simp [show w.length + 1 ≤ polyBound (w.length + 1) x.length - 1 + 1 by omega]

/-- Composition of two `PolyFn` functions is in `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩; rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨clen, hclen⟩ := polyFn_length_bound ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨c1, hc1⟩ := polyBound_comp_le cf clen; obtain ⟨c2, hc2⟩ := polyBound_add_le cg c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 1
  refine ⟨.letE pg pf, c3, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclg, closedAt_mono (by omega : 1 ≤ 2) pf hclf], fun x => ?_⟩
  obtain ⟨sg, hsg⟩ := hevg x
  obtain ⟨sf, hsf⟩ := hevf (g x)
  have hsg_le : sg ≤ polyBound cg x.length := evalLLS_steps_le hsg
  have hsf_le : sf ≤ polyBound cf (g x).length := evalLLS_steps_le hsf
  have hcf_le : polyBound cf (g x).length ≤ polyBound c1 x.length :=
    le_trans (polyBound_mono_n (hclen x)) (hc1 x.length)
  have htot : polyBound cg x.length + polyBound c1 x.length + 1 ≤ polyBound c3 x.length := by
    have h2 := hc2 x.length; have h3 := hc3 x.length; have h1 : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
  have hpos : polyBound c3 x.length = (polyBound c3 x.length - 1) + 1 := by omega
  have hevg' := evalLLS_fuel_mono (f₂ := polyBound c3 x.length - 1) (by omega) hsg
  have hsf_env :
      evalLLS (fun _ => false) pf [g x, x] (polyBound cf (g x).length) = some (f (g x), sf, []) := by
    have hcl := evalLLS_closedAt (A := fun _ => false) (env := [g x]) (extra := [x])
      (fuel := polyBound cf (g x).length) hclf
    simpa using hcl.trans hsf
  have hevf' := evalLLS_fuel_mono (f₂ := (polyBound c3 x.length - 1) - sg) (by omega) hsf_env
  refine ⟨sg + sf + 1, ?_⟩
  rw [hpos, evalLLS]; simp [hevg', hevf']

/-- Applying a `UnaryOp` to a `PolyFn` output stays in `PolyFn`. -/
theorem polyFn_unary (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨clen, hclen⟩ := polyFn_length_bound ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cf clen; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 2
  refine ⟨.unary op pf, c2, by simpa [oracleFree], by simpa [closedAt], fun x => ?_⟩
  obtain ⟨sf, hsf⟩ := hevf x
  have hsf_le := evalLLS_steps_le hsf
  have hu : unaryOpCost op (f x) ≤ (f x).length := by cases op <;> simp [unaryOpCost]
  have htot : polyBound cf x.length + polyBound clen x.length + 2 ≤ polyBound c2 x.length := by
    have h1 := hc1 x.length; have h2 := hc2 x.length; have h3 : 2 ≤ polyBound 2 x.length := (by simp [polyBound]); omega
  have hpos : polyBound c2 x.length = (polyBound c2 x.length - 1) + 1 := by omega
  have hevf' := evalLLS_fuel_mono (f₂ := polyBound c2 x.length - 1) (by omega) hsf; have hflen := hclen x
  refine ⟨sf + unaryOpCost op (f x) + 2, ?_⟩
  rw [hpos, evalLLS]; simp [hevf', show sf + unaryOpCost op (f x) + 2 ≤ polyBound c2 x.length - 1 + 1 by omega]

/-- Applying a `BinOp` to two `PolyFn` outputs stays in `PolyFn`. -/
theorem polyFn_binary (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩; rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨cl1, hcl1⟩ := polyFn_length_bound ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨cl2, hcl2⟩ := polyFn_length_bound ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cf cg; obtain ⟨c2, hc2⟩ := polyBound_add_le cl1 cl1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 cl2; obtain ⟨c4, hc4⟩ := polyBound_add_le c1 c3
  obtain ⟨c5, hc5⟩ := polyBound_add_le c4 2
  refine ⟨.binary op pf pg, c5, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclf, hclg], fun x => ?_⟩
  obtain ⟨sf, hsf⟩ := hevf x
  obtain ⟨sg, hsg⟩ := hevg x
  have hsf_le := evalLLS_steps_le hsf; have hsg_le := evalLLS_steps_le hsg
  have hb : binOpCost op (f x) (g x) ≤ 2 * (f x).length + (g x).length := by
    cases op <;> simp [binOpCost] <;> omega
  have htot : polyBound cf x.length + polyBound cg x.length +
      2 * polyBound cl1 x.length + polyBound cl2 x.length + 2 ≤ polyBound c5 x.length := by
    have := hc1 x.length; have := hc2 x.length; have := hc3 x.length; have := hc4 x.length; have := hc5 x.length
    have : 2 ≤ polyBound 2 x.length := (by simp [polyBound]); omega
  have hpos : polyBound c5 x.length = (polyBound c5 x.length - 1) + 1 := by omega
  have hevf' := evalLLS_fuel_mono (f₂ := polyBound c5 x.length - 1) (by omega) hsf
  have hevg' := evalLLS_fuel_mono (f₂ := (polyBound c5 x.length - 1) - sf) (by omega) hsg
  have hfl := hcl1 x; have hgl := hcl2 x
  refine ⟨sf + sg + binOpCost op (f x) (g x) + 2, ?_⟩
  rw [hpos, evalLLS]; simp [hevf', hevg',
    show sf + sg + binOpCost op (f x) (g x) + 2 ≤ polyBound c5 x.length - 1 + 1 by omega]

/-- `pairWord` of two `PolyFn`s is `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) :=
  polyFn_binary .pairW hf hg

/-- `append` of two `PolyFn`s is `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) :=
  polyFn_binary .appendW hf hg

/-- Equality test `[f x == g x]` of two `PolyFn`s is `PolyFn`. -/
theorem polyFn_eqWord {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) :=
  polyFn_binary .eqWord hf hg

/-- `fstWord ∘ f` is `PolyFn`. -/
theorem polyFn_fst {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => fstWord (f x)) :=
  polyFn_unary .fstW hf

/-- `sndWord ∘ f` is `PolyFn`. -/
theorem polyFn_snd {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => sndWord (f x)) :=
  polyFn_unary .sndW hf

/-- `consBit b ∘ f` is `PolyFn`. -/
theorem polyFn_consBit (b : Bool) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => b :: f x) :=
  polyFn_unary (.consBit b) hf

/-- `List.reverse ∘ f` is `PolyFn`. -/
theorem polyFn_rev {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => (f x).reverse) :=
  polyFn_unary .revW hf

/-- Conditional branching on `wordToBool (c x)` preserves `PolyFn`. -/
theorem polyFn_ite {c t f : Word → Word} (hc : PolyFn c) (ht : PolyFn t) (hf : PolyFn f) :
    PolyFn (fun x => if wordToBool (c x) then t x else f x) := by
  rcases hc with ⟨pc, cc, hofc, hclc, hevc⟩; rcases ht with ⟨pt, ct, hoft, hclt, hevt⟩
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le ct cf; obtain ⟨c2, hc2⟩ := polyBound_add_le cc c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 1
  refine ⟨.ite pc pt pf, c3, by simp [oracleFree, hofc, hoft, hoff],
    by simp [closedAt, hclc, hclt, hclf], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hevc x
  have hsc_le := evalLLS_steps_le hsc
  have htot : polyBound cc x.length + polyBound ct x.length + polyBound cf x.length + 1 ≤
      polyBound c3 x.length := by
    have := hc1 x.length; have := hc2 x.length; have := hc3 x.length
    have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
  have hpos : polyBound c3 x.length = (polyBound c3 x.length - 1) + 1 := by omega
  have hevc' := evalLLS_fuel_mono (f₂ := polyBound c3 x.length - 1) (by omega) hsc
  cases hb : wordToBool (c x) with
  | true =>
      obtain ⟨st, hst⟩ := hevt x
      have hevt' := evalLLS_fuel_mono (f₂ := (polyBound c3 x.length - 1) - sc) (by omega) hst
      refine ⟨sc + st + 1, ?_⟩
      rw [hpos, evalLLS, hevc']; simp [hb, hevt']
  | false =>
      obtain ⟨sf, hsf⟩ := hevf x
      have hevf' := evalLLS_fuel_mono (f₂ := (polyBound c3 x.length - 1) - sc) (by omega) hsf
      refine ⟨sc + sf + 1, ?_⟩
      rw [hpos, evalLLS, hevc']; simp [hb, hevf']

/-- Boolean negation `[!wordToBool (f x)]` preserves `PolyFn`. -/
theorem polyFn_boolNot {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [!wordToBool (f x)]) := by
  have h := polyFn_ite hf (polyFn_const [false]) (polyFn_const [true])
  convert h using 1
  funext x
  cases wordToBool (f x) <;> rfl

/-- Boolean conjunction `[wordToBool (f x) && wordToBool (g x)]` preserves `PolyFn`. -/
theorem polyFn_boolAnd {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [wordToBool (f x) && wordToBool (g x)]) := by
  have h := polyFn_ite hf (polyFn_ite hg (polyFn_const [true]) (polyFn_const [false]))
    (polyFn_const [false])
  convert h using 1
  funext x
  cases wordToBool (f x) <;> cases wordToBool (g x) <;> rfl

/-- Boolean disjunction `[wordToBool (f x) || wordToBool (g x)]` preserves `PolyFn`. -/
theorem polyFn_boolOr {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [wordToBool (f x) || wordToBool (g x)]) := by
  have h := polyFn_ite hf (polyFn_const [true])
    (polyFn_ite hg (polyFn_const [true]) (polyFn_const [false]))
  convert h using 1
  funext x
  cases wordToBool (f x) <;> cases wordToBool (g x) <;> rfl

/-- Boolean XOR `[xor (wordToBool (f x)) (wordToBool (g x))]` preserves `PolyFn`. -/
theorem polyFn_boolXor {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [xor (wordToBool (f x)) (wordToBool (g x))]) := by
  have h := polyFn_ite hf (polyFn_boolNot hg)
    (polyFn_ite hg (polyFn_const [true]) (polyFn_const [false]))
  convert h using 1
  funext x
  cases wordToBool (f x) <;> cases wordToBool (g x) <;> rfl

/-- Every `PolyFn` fold over the bits of `xs x` with a `PolyFn` step function (with uniform
output-length invariant) is in `PolyFn`. -/
theorem polyFn_bitFold {xs init : Word → Word} {stepFn : Word → Bool → Word → Word}
    (hxs : PolyFn xs) (hinit : PolyFn init)
    (hstep : PolyFn (fun p => stepFn (fstWord p) (wordToBool (fstWord (sndWord p)))
      (sndWord (sndWord p))))
    (hbound : ∃ cb, ∀ x (k : Nat),
      k ≤ (xs x).length →
      (((xs x).take k).foldl (fun acc b => stepFn acc b x) (init x)).length ≤
        polyBound cb x.length) :
    PolyFn (fun x => (xs x).foldl (fun acc b => stepFn acc b x) (init x)) := by
  rcases hxs with ⟨pxs, cxs, hofxs, hclxs, hevxs⟩; rcases hinit with ⟨pinit, cinit, hofi, hcli, hevi⟩
  rcases hstep with ⟨pstep, cstep, hofs, hcls, hevs⟩; rcases hbound with ⟨cb, hcb⟩
  obtain ⟨cxsL, hcxsL⟩ := polyFn_length_bound ⟨pxs, cxs, hofxs, hclxs, hevxs⟩
  -- Step program: pack `pairWord (var 0) (pairWord (var 1) (var 2))` and run `pstep`.
  let stepProg : LLSProg :=
    .letE (.pairE (.var 0) (.pairE (.var 1) (.var 2))) pstep
  have hofStep : oracleFree stepProg = true := by simp [stepProg, oracleFree, hofs]
  have hclStep : closedAt 3 stepProg = true := by
    simp [stepProg, closedAt, closedAt_mono (by omega : 1 ≤ 4) pstep hcls]
  obtain ⟨cPair1, hcPair1⟩ := polyBound_add_le cb cb; obtain ⟨cPair2, hcPair2⟩ := polyBound_add_le cPair1 1
  obtain ⟨cPair3, hcPair3⟩ := polyBound_add_le cPair2 4
  obtain ⟨cStepRun, hcStepRun⟩ := polyBound_comp_le cstep cPair3
  obtain ⟨cPairDbl, hcPairDbl⟩ := polyBound_add_le cPair3 cPair3
  obtain ⟨cStepTot, hcStepTot⟩ := polyBound_add_le cStepRun cPairDbl
  obtain ⟨cStepTot2, hcStepTot2⟩ := polyBound_add_le cStepTot 20
  obtain ⟨cStepPlus, hcStepPlus⟩ := polyBound_add_le cStepTot2 1
  obtain ⟨cLoop, hcLoop⟩ := polyBound_mul_le cxsL cStepPlus; obtain ⟨cPre, hcPre⟩ := polyBound_add_le cxs cinit
  obtain ⟨cAll1, hcAll1⟩ := polyBound_add_le cPre cLoop; obtain ⟨cAll, hcAll⟩ := polyBound_add_le cAll1 4
  refine ⟨.loopBits pxs pinit stepProg, cAll,
    by simp [oracleFree, hofxs, hofi, hofStep],
    by simp [closedAt, hclxs, hcli, hclStep], fun x => ?_⟩
  obtain ⟨sxs, hsxs⟩ := hevxs x
  obtain ⟨si, hsi⟩ := hevi x
  have hsxs_le := evalLLS_steps_le hsxs; have hsi_le := evalLLS_steps_le hsi; have hxsLen := hcxsL x
  let S := polyBound cStepTot2 x.length
  have hloop : ∀ (k : Nat), k ≤ (xs x).length →
      ∀ (rem : Nat), ((xs x).drop k).length * (S + 1) ≤ rem →
      ∃ sL, sL ≤ ((xs x).drop k).length * (S + 1) ∧
        evalLoop (fun _ => false) stepProg [x] ((xs x).drop k)
          (((xs x).take k).foldl (fun acc b => stepFn acc b x) (init x)) rem =
        some ((xs x).foldl (fun acc b => stepFn acc b x) (init x), sL, []) := by
    intro k hk
    induction hd : (xs x).length - k generalizing k with
    | zero =>
        intro rem _; have hkeq : k = (xs x).length := by omega
        subst hkeq; simp [evalLoop]
    | succ d ih =>
        intro rem hrem
        have hlt : k < (xs x).length := by omega
        have hdrop : (xs x).drop k = (xs x)[k] :: (xs x).drop (k + 1) :=
          List.drop_eq_getElem_cons hlt
        rw [hdrop] at hrem ⊢
        have hmul_step : (((xs x).drop (k + 1)).length + 1) * (S + 1) =
            ((xs x).drop (k + 1)).length * (S + 1) + (S + 1) := by ring
        rw [List.length_cons, hmul_step] at hrem
        cases rem with
        | zero => omega | succ f =>
            let acc := ((xs x).take k).foldl (fun a b => stepFn a b x) (init x)
            let b := (xs x)[k]
            let arg := pairWord acc (pairWord [b] x)
            have haccLen : acc.length ≤ polyBound cb x.length := hcb x k (le_of_lt hlt)
            have hargLen : arg.length ≤ polyBound cPair3 x.length := by
              have := hcPair1 x.length; have := hcPair2 x.length; have := hcPair3 x.length
              have : x.length ≤ polyBound 1 x.length := by simp [polyBound]
              have : 4 ≤ polyBound 4 x.length := by simp [polyBound]
              simp only [arg, pairWord_length, List.length_singleton]; omega
            obtain ⟨ss, hss⟩ := hevs arg
            have hss_bd : ss ≤ polyBound cStepRun x.length :=
              le_trans (evalLLS_steps_le hss) (le_trans (polyBound_mono_n hargLen) (hcStepRun x.length))
            have hS_ge : polyBound cStepRun x.length + 2 * polyBound cPair3 x.length + 20 ≤ S := by
              have := hcPairDbl x.length; have := hcStepTot x.length; have := hcStepTot2 x.length
              have : 20 ≤ polyBound 20 x.length := (by simp [polyBound]); omega
            have hpack_fuel : S ≤ f := by omega
            have hlen_arg : arg.length = 2 * acc.length + (2 + x.length + 1) + 1 := by
              simp [arg, pairWord_length]
            have hpair_in := evalLLS_binary (op := .pairW)
              (evalLLS_var1 (A := fun _ => false) (v₀ := acc) (v₁ := [b]) (env := [x]) (f := 1) (le_refl 1))
              (evalLLS_var2 (A := fun _ => false) (v₀ := acc) (v₁ := [b]) (v₂ := x) (env := []) (f := 1) (le_refl 1))
              (f := x.length + 8) (by omega) (by omega) (by simp [binOpCost]; omega)
            have hpair_out := evalLLS_binary (op := .pairW)
              (evalLLS_var0 (A := fun _ => false) (v := acc) (env := [[b], x]) (f := 1) (le_refl 1))
              hpair_in (f := 2 * arg.length + 14) (by omega) (by omega)
              (by simp [binOpCost, evalBinOp, pairWord_length]; omega)
            have hpair_out' : ∃ sP, sP ≤ 2 * arg.length + 14 ∧
                evalLLS (fun _ => false) (.pairE (.var 0) (.pairE (.var 1) (.var 2)))
                  [acc, [b], x] (2 * arg.length + 14) = some (arg, sP, []) :=
              ⟨_, evalLLS_steps_le hpair_out, by simpa [evalBinOp, arg] using hpair_out⟩
            obtain ⟨sP, hsP, hevP⟩ := hpair_out'
            have hss_env : evalLLS (fun _ => false) pstep [arg, acc, [b], x]
                (polyBound cstep arg.length) = some (stepFn acc b x, ss, []) := by
              have hcl := evalLLS_closedAt (A := fun _ => false) (env := [arg])
                (extra := [acc, [b], x]) (fuel := polyBound cstep arg.length) hcls
              have hss' : evalLLS (fun _ => false) pstep [arg] (polyBound cstep arg.length) =
                  some (stepFn acc b x, ss, []) := by simpa [arg] using hss
              simpa using hcl.trans hss'
            have hstep_bd : polyBound cstep arg.length ≤ polyBound cStepRun x.length :=
              le_trans (polyBound_mono_n hargLen) (hcStepRun x.length)
            have hstep_full := evalLLS_letE hevP hss_env (f := f) (by omega) (by omega)
            have htake : ((xs x).take (k + 1)).foldl (fun a b => stepFn a b x) (init x) =
                stepFn acc b x := by rw [List.take_succ_eq_append_getElem hlt, List.foldl_append]; rfl
            obtain ⟨s₂, hs₂, hev₂⟩ := ih (k + 1) (by omega) (by omega) (f - (sP + ss + 1)) (by omega)
            rw [htake] at hev₂
            refine ⟨(sP + ss + 1) + s₂ + 1, by simp only [List.length_cons, hmul_step]; omega, ?_⟩
            rw [evalLoop, hstep_full]; dsimp only; rw [hev₂]; rfl
  have hSplus : S + 1 ≤ polyBound cStepPlus x.length := by
    have := hcStepPlus x.length; have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
  have hmul : (xs x).length * (S + 1) ≤ polyBound cLoop x.length :=
    le_trans (Nat.mul_le_mul hxsLen hSplus) (hcLoop x.length)
  have htot : polyBound cxs x.length + polyBound cinit x.length +
      (xs x).length * (S + 1) + 1 ≤ polyBound cAll x.length := by
    have := hcPre x.length; have := hcAll1 x.length
    have := hcAll x.length; have : 4 ≤ polyBound 4 x.length := (by simp [polyBound]); omega
  have hpos : polyBound cAll x.length = (polyBound cAll x.length - 1) + 1 := by omega
  have hevxs' := evalLLS_fuel_mono (f₂ := polyBound cAll x.length - 1) (by omega) hsxs
  have hevi' := evalLLS_fuel_mono (f₂ := (polyBound cAll x.length - 1) - sxs) (by omega) hsi
  obtain ⟨sL, hsL, hevL⟩ := hloop 0 (Nat.zero_le _)
    ((polyBound cAll x.length - 1) - sxs - si) (by simp; omega)
  simp only [List.drop_zero, List.take_zero, List.foldl_nil] at hevL
  refine ⟨sxs + si + sL + 1, ?_⟩
  rw [hpos, evalLLS, hevxs']; dsimp only; rw [hevi']; dsimp only; rw [hevL]; rfl

/-- Decidable check whether a word is a canonical `pairWord` encoding. -/
def isValidPair (w : Word) : Bool := pairWord (fstWord w) (sndWord w) == w

/-- `isValidPair w = true` iff `unpairWord w` succeeds. -/
theorem isValidPair_eq_true_iff (w : Word) :
    isValidPair w = true ↔ ∃ a b, unpairWord w = some (a, b) := by
  unfold isValidPair
  cases hu : unpairWord w with
  | none =>
      simp only [fstWord, sndWord, hu, beq_iff_eq]
      constructor
      · intro h; exfalso
        have h1 : unpairWord (pairWord [] []) = some ([], []) := unpairWord_pairWord [] []; rw [h, hu] at h1; cases h1
      · rintro ⟨_, _, h⟩; cases h
  | some r =>
      rcases r with ⟨a, b⟩
      simp only [fstWord, sndWord, hu, beq_iff_eq]; exact ⟨fun _ => ⟨a, b, rfl⟩, fun _ => (unpairWord_sound hu).symm⟩

/-- `isValidPair ∘ f` is `PolyFn`. -/
theorem polyFn_isValidPair {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [isValidPair (f x)]) :=
  polyFn_eqWord (polyFn_pair (polyFn_fst hf) (polyFn_snd hf)) hf

private theorem foldl_const_step {α β : Type} (step : α → β → α) (a : α) (bs : List β)
    (h : ∀ b, step a b = a) : bs.foldl step a = a := by
  induction bs with | nil => rfl | cons b bs ih => simp [List.foldl_cons, h b, ih]

/-- Apply `sndWord` `k` times to an encoded word list tail. -/
def iterateSnd : Nat → Word → Word
  | 0, w => w
  | k + 1, w => iterateSnd k (sndWord w)

private theorem iterateSnd_length_le (k : Nat) (w : Word) :
    (iterateSnd k w).length ≤ w.length := by
  induction k generalizing w with | zero => exact le_refl _ | succ k ih => exact le_trans (ih _) (sndWord_length_le w)

/-- General polynomial-time left fold over `decodeWordList (xs x)`. -/
theorem polyFn_wordListFold {xs init : Word → Word} {stepW : Word → Word → Word → Word}
    (hxs : PolyFn xs) (hinit : PolyFn init)
    (hstep : PolyFn (fun p => stepW (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))))
    (hbound : ∃ cb, ∀ x (k : Nat), k ≤ (decodeWordList (xs x)).length →
      (((decodeWordList (xs x)).take k).foldl (fun acc w => stepW acc w x) (init x)).length ≤
        polyBound cb x.length) :
    PolyFn (fun x => (decodeWordList (xs x)).foldl (fun acc w => stepW acc w x) (init x)) := by
  rcases hbound with ⟨cb, hcb⟩
  obtain ⟨cxsL, hcxsL⟩ := polyFn_length_bound hxs
  let stepState : Word → Bool → Word → Word := fun st _ x =>
    let rem := fstWord st
    let acc := sndWord st
    if isValidPair rem then pairWord (sndWord rem) (stepW acc (fstWord rem) x) else st
  have hpeel : ∀ (rem : Word) (k : Nat) (acc x : Word),
      let ws := decodeWordList rem
      (List.replicate k false).foldl (fun st b => stepState st b x) (pairWord rem acc) =
        pairWord (iterateSnd (min k ws.length) rem)
          ((ws.take k).foldl (fun a w => stepW a w x) acc) := by
    intro rem k
    induction k generalizing rem with
    | zero => intro acc x; simp [iterateSnd]
    | succ k ih =>
        intro acc x
        cases hu : unpairWord rem with
        | none =>
            have hws : decodeWordList rem = [] := decodeWordList_of_unpair_none hu
            have hvp : isValidPair rem = false := by
              cases h : isValidPair rem with
              | false => rfl
              | true => obtain ⟨a, b, hab⟩ := (isValidPair_eq_true_iff rem).mp h; rw [hu] at hab; cases hab
            simp only [List.replicate_succ, List.foldl_cons, stepState, fstWord_pairWord,
              hvp, Bool.false_eq_true, ↓reduceIte, hws, List.length_nil,
              Nat.min_zero, iterateSnd, List.take_nil, List.foldl_nil]
            exact foldl_const_step _ _ _ fun _ => by simp [hvp]
        | some p =>
            rcases p with ⟨w, rest⟩
            have hws : decodeWordList rem = w :: decodeWordList rest := decodeWordList_unpair hu
            have hvp : isValidPair rem = true := (isValidPair_eq_true_iff rem).mpr ⟨w, rest, hu⟩
            have hfst : fstWord rem = w := by simp [fstWord, hu]
            have hsnd : sndWord rem = rest := by simp [sndWord, hu]
            simp only [List.replicate_succ, List.foldl_cons, stepState, fstWord_pairWord,
              sndWord_pairWord, hvp, ↓reduceIte, hfst, hsnd]
            rw [ih rest (stepW acc w x) x, hws]; simp [Nat.succ_min_succ, iterateSnd, hsnd]
  have hign : ∀ (bs : List Bool) (st x : Word),
      bs.foldl (fun s b => stepState s b x) st =
        (List.replicate bs.length false).foldl (fun s b => stepState s b x) st := by
    intro bs; induction bs with
    | nil => intros; rfl
    | cons b bs ih => intro st x; simp only [List.length_cons, List.replicate_succ, List.foldl_cons]
                      exact ih (stepState st false x) x
  have hstepFn : PolyFn (fun p => stepState (fstWord p) (wordToBool (fstWord (sndWord p)))
      (sndWord (sndWord p))) := by
    have hrem : PolyFn (fun p => fstWord (fstWord p)) := polyFn_fst (polyFn_fst polyFn_id)
    have hacc : PolyFn (fun p => sndWord (fstWord p)) := polyFn_snd (polyFn_fst polyFn_id)
    have hx : PolyFn (fun p => sndWord (sndWord p)) := polyFn_snd (polyFn_snd polyFn_id)
    have hcall : PolyFn (fun p => stepW (sndWord (fstWord p)) (fstWord (fstWord (fstWord p)))
        (sndWord (sndWord p))) := by
      have harg := polyFn_pair hacc (polyFn_pair (polyFn_fst hrem) hx); have hc := polyFn_comp hstep harg
      convert hc using 1; funext p; simp
    have h := polyFn_ite (polyFn_isValidPair hrem) (polyFn_pair (polyFn_snd hrem) hcall)
      (polyFn_fst polyFn_id)
    convert h using 1; funext p; simp [stepState]
  obtain ⟨c1, hc1⟩ := polyBound_add_le cxsL cxsL; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cb
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 1
  have hbf := polyFn_bitFold hxs (polyFn_pair hxs hinit) hstepFn ⟨c3, fun x k hk => by
    rw [hign]
    have hlen : ((xs x).take k).length = k := List.length_take_of_le hk
    rw [hlen, hpeel (xs x) k (init x) x, pairWord_length]
    have hrle := iterateSnd_length_le (min k (decodeWordList (xs x)).length) (xs x)
    have hale : (((decodeWordList (xs x)).take k).foldl (fun a w => stepW a w x) (init x)).length ≤
        polyBound cb x.length := by
      by_cases hlt : k ≤ (decodeWordList (xs x)).length
      · exact hcb x k hlt
      · have heq : (decodeWordList (xs x)).take k =
            (decodeWordList (xs x)).take (decodeWordList (xs x)).length := by
          simp [List.take_of_length_le (by omega : (decodeWordList (xs x)).length ≤ k)]
        rw [heq]; exact hcb x _ (le_refl _)
    have := hcxsL x; have := hc1 x.length; have := hc2 x.length; have := hc3 x.length
    have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega⟩
  have hfin := polyFn_snd hbf
  convert hfin using 1
  funext x
  rw [hign, hpeel (xs x) (xs x).length (init x) x, sndWord_pairWord,
    List.take_of_length_le (decodeWordList_length_le (xs x))]

private theorem foldl_pairWord_eq (ws acc : List Word) :
    ws.foldl (fun a w => pairWord w a) (encodeWordList acc) =
      encodeWordList (ws.reverse ++ acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
      simp only [List.foldl_cons, List.reverse_cons, List.append_assoc, List.singleton_append]; exact ih (w :: acc)

private theorem encodeWordList_append_length (a b : List Word) :
    (encodeWordList (a ++ b)).length = (encodeWordList a).length + (encodeWordList b).length := by
  induction a with | nil => simp | cons u as ih => simp [ih]; omega

private theorem encodeWordList_reverse_length (ws : List Word) :
    (encodeWordList ws.reverse).length = (encodeWordList ws).length := by
  induction ws with | nil => rfl | cons w ws ih => simp [List.reverse_cons, encodeWordList_append_length, ih]; omega

private theorem encodeWordList_take_length (ws : List Word) (k : Nat) :
    (encodeWordList (ws.take k)).length ≤ (encodeWordList ws).length := by
  induction ws generalizing k with
  | nil => simp
  | cons w ws ih => cases k with | zero => simp | succ k => simp [List.take_succ_cons]; have := ih k; omega

private theorem encodeWordList_decodeWordList_length (r : Word) :
    (encodeWordList (decodeWordList r)).length ≤ r.length := by
  induction hn : r.length using Nat.strong_induction_on generalizing r with
  | _ n ih =>
      cases hu : unpairWord r with | none => rw [decodeWordList_of_unpair_none hu]; simp | some r =>
          rcases r with ⟨a, rest⟩; rw [decodeWordList_unpair hu, encodeWordList_cons]
          have hs := unpairWord_sound hu; have hlt := sndWord_length_lt_of_unpair hu
          have h1 := ih rest.length (by omega) rest rfl
          have hrlen : r.length = 2 * a.length + rest.length + 1 := by
            rw [hs, pairWord_length]
          rw [pairWord_length]; omega

/-- Reversing an encoded word list is `PolyFn`. -/
theorem polyFn_wordListReverse {xs : Word → Word} (hxs : PolyFn xs) :
    PolyFn (fun x => encodeWordList (decodeWordList (xs x)).reverse) := by
  obtain ⟨cL, hcL⟩ := polyFn_length_bound hxs
  have hstep : PolyFn (fun p => pairWord (fstWord (sndWord p)) (fstWord p)) :=
    polyFn_pair (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_fst polyFn_id)
  have hfold := polyFn_wordListFold hxs (polyFn_const []) hstep ⟨cL, fun x k _ => by
    have h1 := foldl_pairWord_eq ((decodeWordList (xs x)).take k) []
    simp only [encodeWordList_nil, List.append_nil] at h1; rw [h1, encodeWordList_reverse_length]
    exact le_trans (encodeWordList_take_length _ k)
      (le_trans (encodeWordList_decodeWordList_length (xs x)) (hcL x))⟩
  convert hfold using 1
  funext x; simpa using (foldl_pairWord_eq (decodeWordList (xs x)) []).symm

/-- Concatenating two encoded word lists is `PolyFn`. -/
theorem polyFn_wordListAppend {xs ys : Word → Word} (hxs : PolyFn xs) (hys : PolyFn ys) :
    PolyFn (fun x => encodeWordList (decodeWordList (xs x) ++ decodeWordList (ys x))) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hxs
  obtain ⟨cy, hcy⟩ := polyFn_length_bound hys
  obtain ⟨c1, hc1⟩ := polyBound_add_le cx cy
  have hys_norm : PolyFn (fun x => encodeWordList (decodeWordList (ys x))) := by
    have h := polyFn_wordListReverse (polyFn_wordListReverse hys)
    simpa [decodeWordList_encodeWordList] using h
  have hstep : PolyFn (fun p => pairWord (fstWord (sndWord p)) (fstWord p)) :=
    polyFn_pair (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_fst polyFn_id)
  have hfold := polyFn_wordListFold (polyFn_wordListReverse hxs) hys_norm hstep ⟨c1, fun x k _ => by
    simp only [decodeWordList_encodeWordList]
    rw [foldl_pairWord_eq, encodeWordList_append_length, encodeWordList_reverse_length]
    have h1 : (encodeWordList ((decodeWordList (xs x)).reverse.take k)).length ≤ (xs x).length := by
      have ht := encodeWordList_take_length (decodeWordList (xs x)).reverse k
      rw [encodeWordList_reverse_length] at ht; exact le_trans ht (encodeWordList_decodeWordList_length (xs x))
    have h2 := encodeWordList_decodeWordList_length (ys x); have := hcx x; have := hcy x; have := hc1 x.length; omega⟩
  convert hfold using 1
  funext x
  simp only [decodeWordList_encodeWordList]
  have heq := foldl_pairWord_eq (decodeWordList (xs x)).reverse (decodeWordList (ys x))
  simpa using heq.symm

/-- `List.flatMap` over an encoded word list is `PolyFn`. -/
theorem polyFn_wordListFlatMap {xs : Word → Word} {f : Word → Word → Word}
    (hxs : PolyFn xs) (hf : PolyFn (fun p => f (fstWord p) (sndWord p))) :
    PolyFn (fun x => encodeWordList
      ((decodeWordList (xs x)).flatMap (fun w => decodeWordList (f x w)))) := by
  obtain ⟨cx, hcx⟩ := polyFn_length_bound hxs
  obtain ⟨cf, hcf⟩ := polyFn_length_bound hf
  obtain ⟨cP1, hcP1⟩ := polyBound_add_le 1 1; obtain ⟨cP2, hcP2⟩ := polyBound_add_le cP1 cx
  obtain ⟨cP3, hcP3⟩ := polyBound_add_le cP2 1; obtain ⟨cFL, hcFL⟩ := polyBound_comp_le cf cP3
  obtain ⟨cTot, hcTot⟩ := polyBound_mul_le cx cFL
  have hstep : PolyFn (fun p =>
      encodeWordList (decodeWordList (f (sndWord (sndWord p)) (fstWord (sndWord p))) ++
        decodeWordList (fstWord p))) := by
    have h := polyFn_wordListAppend
      (polyFn_comp hf (polyFn_pair (polyFn_snd (polyFn_snd polyFn_id))
        (polyFn_fst (polyFn_snd polyFn_id))))
      (polyFn_fst polyFn_id)
    convert h using 1; funext p; simp
  have hfold_eq : ∀ (ws : List Word) (acc : List Word) (x : Word),
      ws.foldl (fun a w => encodeWordList (decodeWordList (f x w) ++ decodeWordList a))
        (encodeWordList acc) =
      encodeWordList (ws.reverse.flatMap (fun w => decodeWordList (f x w)) ++ acc) := by
    intro ws; induction ws with
    | nil => intro acc x; simp
    | cons w ws ih =>
        intro acc x; simp only [List.foldl_cons, decodeWordList_encodeWordList, List.reverse_cons,
          List.flatMap_append, List.flatMap_singleton, List.append_assoc]
        exact ih (decodeWordList (f x w) ++ acc) x
  have hfold := polyFn_wordListFold (polyFn_wordListReverse hxs) (polyFn_const []) hstep
    ⟨cTot, fun x k _ => by
      simp only [decodeWordList_encodeWordList]
      have heq := hfold_eq ((decodeWordList (xs x)).reverse.take k) [] x
      simp only [encodeWordList_nil, List.append_nil] at heq; rw [heq]
      have hsub : ∀ (us : List Word), (∀ w ∈ us, w ∈ decodeWordList (xs x)) →
          (encodeWordList (us.flatMap (fun w => decodeWordList (f x w)))).length ≤
            us.length * polyBound cFL x.length := by
        intro us; induction us with
        | nil => intro _; simp
        | cons w us ih =>
            intro hus; simp only [List.flatMap_cons, encodeWordList_append_length, List.length_cons]
            have hw : w ∈ decodeWordList (xs x) := hus w (List.mem_cons_self ..)
            have hwLen : w.length < (xs x).length := decodeWordList_mem_length_lt hw
            have hpairLen : (pairWord x w).length ≤ polyBound cP3 x.length := by
              rw [pairWord_length]
              have := hcx x; have := hcP1 x.length; have := hcP2 x.length; have := hcP3 x.length
              have : x.length ≤ polyBound 1 x.length := by simp [polyBound]
              have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
            have hfwLen : (encodeWordList (decodeWordList (f x w))).length ≤
                polyBound cFL x.length := by
              have h1 := encodeWordList_decodeWordList_length (f x w)
              have h2 : (f x w).length ≤ polyBound cf (pairWord x w).length := by
                have := hcf (pairWord x w); simpa using this
              exact le_trans h1 (le_trans h2 (le_trans (polyBound_mono_n hpairLen) (hcFL x.length)))
            have hrest := ih fun u hu => hus u (List.mem_cons_of_mem w hu)
            nlinarith
      have hmem : ∀ w ∈ ((decodeWordList (xs x)).reverse.take k).reverse,
          w ∈ decodeWordList (xs x) := by
        intro w hw; rw [List.mem_reverse] at hw; exact List.mem_reverse.mp (List.mem_of_mem_take hw)
      have h1 := hsub _ hmem
      have hlen_u : (((decodeWordList (xs x)).reverse.take k).reverse).length ≤
          polyBound cx x.length := by
        simp only [List.length_reverse, List.length_take]
        exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le _) (hcx x))
      exact le_trans h1 (le_trans (Nat.mul_le_mul_right _ hlen_u) (hcTot x.length))⟩
  convert hfold using 1
  funext x
  simp only [decodeWordList_encodeWordList]
  have heq := hfold_eq (decodeWordList (xs x)).reverse [] x
  simp only [encodeWordList_nil, List.append_nil, List.reverse_reverse] at heq; exact heq.symm

/-- Dropping `k` bits from a word `v` and taking `k` bits padded with `false` on short inputs. -/
def takePad : Nat → Word → Word
  | 0, _ => []
  | k + 1, [] => false :: takePad k []
  | k + 1, b :: bs => b :: takePad k bs

/-- `takePad k v` always has length `k`. -/
@[simp] theorem takePad_length (k : Nat) (v : Word) : (takePad k v).length = k := by
  induction k generalizing v with | zero => rfl | succ k ih => cases v <;> simp [takePad, ih]

/-- `takePad k (u ++ w) = u` whenever `u.length = k`. -/
@[simp] theorem takePad_append_left {k : Nat} {u w : Word} (h : u.length = k) :
    takePad k (u ++ w) = u := by
  induction u generalizing k with
  | nil => subst h; rfl
  | cons b bs ih =>
      cases k with | zero => simp at h | succ k => simp [takePad, ih (by simp at h; omega)]

/-- `takePad` preserves `BitwiseLe`. -/
theorem bitwiseLe_takePad {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) (k : Nat) :
    BitwiseLe (takePad k v₁) (takePad k v₂) := by
  induction k generalizing v₁ v₂ with
  | zero => exact List.Forall₂.nil
  | succ k ih =>
      cases h with
      | nil => exact List.Forall₂.cons (fun h => h) (ih List.Forall₂.nil)
      | cons hab htl => exact List.Forall₂.cons hab (ih htl)

/-- Pop `qs.length` bits from a bit vector `rem`, returning `(rem.drop qs.length, takePad qs.length rem)`. -/
def splitSlice (qs : List Word) (rem : Word) : Word × Word :=
  (rem.drop qs.length, takePad qs.length rem)

/-- `splitSlice` encoded via `pairWord` is `PolyFn`. -/
theorem polyFn_splitSlice {qsF remF : Word → Word} (hqs : PolyFn qsF) (hrem : PolyFn remF) :
    PolyFn (fun x =>
      let m := (decodeWordList (qsF x)).length
      pairWord ((remF x).drop m) (takePad m (remF x))) := by
  obtain ⟨cq, hcq⟩ := polyFn_length_bound hqs
  obtain ⟨cr, hcr⟩ := polyFn_length_bound hrem
  obtain ⟨c1, hc1⟩ := polyBound_add_le cr cr; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 cq
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 1
  -- Fold over `decodeWordList (qsF x)`, popping 1 bit per query onto `acc` (reversed at end).
  let popStep : Word → Word → Word → Word := fun st _ _ =>
    let r := fstWord st
    let acc := sndWord st
    pairWord r.tail (wordToBool r :: acc)
  have hpop_eq : ∀ (ws : List Word) (r acc : Word),
      ws.foldl (fun st w => popStep st w []) (pairWord r acc) =
        pairWord (r.drop ws.length) ((takePad ws.length r).reverse ++ acc) := by
    intro ws; induction ws with
    | nil => intro r acc; simp [takePad]
    | cons _ ws ih =>
        intro r acc
        cases r with
        | nil =>
            simp only [List.foldl_cons, popStep, fstWord_pairWord, sndWord_pairWord,
              List.tail_nil, wordToBool_nil, List.length_cons, List.drop_nil, takePad,
              List.reverse_cons, List.append_assoc, List.singleton_append]
            simpa using ih [] (false :: acc)
        | cons b bs =>
            simp only [List.foldl_cons, popStep, fstWord_pairWord, sndWord_pairWord,
              List.tail_cons, List.length_cons, List.drop_succ_cons, takePad,
              List.reverse_cons, List.append_assoc, List.singleton_append]
            have hwb : wordToBool (b :: bs) = b := (by cases b <;> rfl); rw [hwb]; exact ih bs (b :: acc)
  have hstepFn :=
    polyFn_pair (polyFn_unary .tailW (polyFn_fst (polyFn_fst polyFn_id)))
      (polyFn_ite (polyFn_fst (polyFn_fst polyFn_id))
        (polyFn_consBit true (polyFn_snd (polyFn_fst polyFn_id)))
        (polyFn_consBit false (polyFn_snd (polyFn_fst polyFn_id))))
  have hstepFn' : PolyFn (fun p => popStep (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    convert hstepFn using 1
    funext p
    simp only [popStep, evalUnaryOp]
    cases wordToBool (fstWord (fstWord p)) <;> rfl
  have hfold := polyFn_wordListFold hqs (polyFn_pair hrem (polyFn_const [])) hstepFn'
    ⟨c3, fun x k _ => by
      have hpe := hpop_eq ((decodeWordList (qsF x)).take k) (remF x) []
      have heq : ((decodeWordList (qsF x)).take k).foldl (fun st w => popStep st w x)
          (pairWord (remF x) []) =
          ((decodeWordList (qsF x)).take k).foldl (fun st w => popStep st w [])
          (pairWord (remF x) []) := rfl
      rw [heq, hpe, pairWord_length]
      simp only [List.append_nil, List.length_reverse, takePad_length, List.length_drop]
      have hlen_t : ((decodeWordList (qsF x)).take k).length ≤ polyBound cq x.length := by
        simp only [List.length_take]
        exact le_trans (Nat.min_le_right _ _) (le_trans (decodeWordList_length_le _) (hcq x))
      have := hcr x; have := hc1 x.length; have := hc2 x.length; have := hc3 x.length
      have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega⟩
  have hfin := polyFn_pair (polyFn_fst hfold) (polyFn_rev (polyFn_snd hfold))
  convert hfin using 1
  funext x
  have hpe := hpop_eq (decodeWordList (qsF x)) (remF x) []
  have heq : (decodeWordList (qsF x)).foldl (fun st w => popStep st w x) (pairWord (remF x) []) =
      (decodeWordList (qsF x)).foldl (fun st w => popStep st w []) (pairWord (remF x) []) := rfl
  rw [heq, hpe]; simp

/-- Sliced nested truth-table evaluation: given query generator `Q₁`, inner `(Q₂, E₂)`, and answer
bit-vector `v`, slices `v` across `q ∈ decodeWordList (Q₁ x)` and returns the intermediate answer
bit-vector `[wordToBool (E₂ (pairWord q slice_q)) | q ∈ Q₁ x]`. -/
def sliceEval (Q₂ E₂ : Word → Word) : List Word → Word → Word
  | [], _ => []
  | q :: qs, v =>
      let m := (decodeWordList (Q₂ q)).length
      wordToBool (E₂ (pairWord q (takePad m v))) :: sliceEval Q₂ E₂ qs (v.drop m)

/-- On an oracle answer vector for `qs.flatMap (decodeWordList ∘ Q₂)`, `sliceEval` computes
`qs.map (fun q => wordToBool (E₂ (pairWord q ((decodeWordList (Q₂ q)).map C))))`. -/
theorem sliceEval_flatMap (Q₂ E₂ : Word → Word) (C : Lang) :
    ∀ (qs : List Word) (tail : Word),
      sliceEval Q₂ E₂ qs ((qs.flatMap (fun q => decodeWordList (Q₂ q))).map C ++ tail) =
        qs.map (fun q => wordToBool (E₂ (pairWord q ((decodeWordList (Q₂ q)).map C)))) := by
  intro qs; induction qs with
  | nil => intro _; rfl
  | cons q qs ih =>
      intro tail; simp only [List.flatMap_cons, List.map_append, List.append_assoc, sliceEval, List.map_cons]
      have hlen : ((decodeWordList (Q₂ q)).map C).length = (decodeWordList (Q₂ q)).length :=
        List.length_map ..
      rw [takePad_append_left hlen, List.drop_left' hlen, ih]

/-- If `E₂` is pointwise monotone on equal-length bit vectors, then `sliceEval Q₂ E₂ qs` preserves
`BitwiseLe`. -/
theorem sliceEval_monotone {Q₂ E₂ : Word → Word}
    (hmono : ∀ q v₁ v₂, BitwiseLe v₁ v₂ →
      wordToBool (E₂ (pairWord q v₁)) = true → wordToBool (E₂ (pairWord q v₂)) = true) :
    ∀ (qs : List Word) {v₁ v₂ : Word}, BitwiseLe v₁ v₂ →
      BitwiseLe (sliceEval Q₂ E₂ qs v₁) (sliceEval Q₂ E₂ qs v₂) := by
  intro qs; induction qs with
  | nil => intro _ _ _; exact List.Forall₂.nil
  | cons q qs ih =>
      intro v₁ v₂ hle; simp only [sliceEval]; exact List.Forall₂.cons
        (hmono q _ _ (bitwiseLe_takePad hle _))
        (ih (bitwiseLe_drop hle _))

/-- `sliceEval` is `PolyFn` whenever `Q₁`, `Q₂`, and `E₂` are `PolyFn`. -/
theorem polyFn_sliceEval {Q₁ Q₂ E₂ : Word → Word}
    (hQ₁ : PolyFn Q₁) (hQ₂ : PolyFn Q₂) (hE₂ : PolyFn E₂) :
    PolyFn (fun p => sliceEval Q₂ E₂ (decodeWordList (Q₁ (fstWord p))) (sndWord p)) := by
  obtain ⟨c1, hc1⟩ := polyFn_length_bound hQ₁
  obtain ⟨c2, hc2⟩ := polyBound_add_le c1 1; obtain ⟨c3, hc3⟩ := polyBound_add_le 1 1
  obtain ⟨c4, hc4⟩ := polyBound_add_le c3 c2; obtain ⟨c5, hc5⟩ := polyBound_add_le c4 1
  let stepS : Word → Word → Word → Word := fun st q _ =>
    let rem := fstWord st
    let acc := sndWord st
    let sp := pairWord (rem.drop (decodeWordList (Q₂ q)).length)
      (takePad (decodeWordList (Q₂ q)).length rem)
    let bit := wordToBool (E₂ (pairWord q (sndWord sp)))
    pairWord (fstWord sp) (bit :: acc)
  have hfold_eq : ∀ (qs : List Word) (v acc : Word),
      qs.foldl (fun st q => stepS st q []) (pairWord v acc) =
        pairWord (v.drop (qs.flatMap (fun q => decodeWordList (Q₂ q))).length)
          ((sliceEval Q₂ E₂ qs v).reverse ++ acc) := by
    intro qs; induction qs with
    | nil => intro v acc; simp [sliceEval]
    | cons q qs ih =>
        intro v acc; simp only [List.foldl_cons, stepS, fstWord_pairWord, sndWord_pairWord,
          List.flatMap_cons, List.length_append, sliceEval, List.reverse_cons,
          List.append_assoc, List.singleton_append]
        have h1 := ih (v.drop (decodeWordList (Q₂ q)).length)
          (wordToBool (E₂ (pairWord q (takePad (decodeWordList (Q₂ q)).length v))) :: acc)
        simp only [stepS, fstWord_pairWord, sndWord_pairWord, List.drop_drop] at h1; exact h1
  have hsp :=
    polyFn_splitSlice (polyFn_comp hQ₂ (polyFn_fst (polyFn_snd polyFn_id)))
      (polyFn_fst (polyFn_fst polyFn_id))
  have hbit :=
    polyFn_comp hE₂ (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_snd hsp))
  have hstepFn : PolyFn (fun p => stepS (fstWord p) (fstWord (sndWord p)) (sndWord (sndWord p))) := by
    have h := polyFn_pair (polyFn_fst hsp)
      (polyFn_ite hbit
        (polyFn_consBit true (polyFn_snd (polyFn_fst polyFn_id)))
        (polyFn_consBit false (polyFn_snd (polyFn_fst polyFn_id))))
    convert h using 1
    funext p; simp only [stepS, fstWord_pairWord, sndWord_pairWord]
    cases wordToBool (E₂ (pairWord (fstWord (sndWord p))
      (takePad (decodeWordList (Q₂ (fstWord (sndWord p)))).length (fstWord (fstWord p))))) <;>
      rfl
  have hsliceLen : ∀ qs v, (sliceEval Q₂ E₂ qs v).length = qs.length := by
    intro qs; induction qs with
    | nil => intro _; rfl
    | cons _ _ ih => intro v; simp [sliceEval, ih]
  have hfold := polyFn_wordListFold (polyFn_comp hQ₁ (polyFn_fst polyFn_id))
    (polyFn_pair (polyFn_snd polyFn_id) (polyFn_const [])) hstepFn
    ⟨c5, fun p k _ => by
      have heq : ((decodeWordList (Q₁ (fstWord p))).take k).foldl (fun st q => stepS st q p)
          (pairWord (sndWord p) []) =
          ((decodeWordList (Q₁ (fstWord p))).take k).foldl (fun st q => stepS st q [])
          (pairWord (sndWord p) []) := rfl
      rw [heq, hfold_eq, pairWord_length]
      simp only [List.append_nil, List.length_reverse, hsliceLen, List.length_drop]
      have h1 : (sndWord p).length ≤ p.length := sndWord_length_le p
      have h2 : ((decodeWordList (Q₁ (fstWord p))).take k).length ≤ polyBound c1 p.length := by
        simp only [List.length_take]; exact le_trans (Nat.min_le_right _ _)
          (le_trans (decodeWordList_length_le _)
            (le_trans (hc1 (fstWord p)) (polyBound_mono_n (fstWord_length_le p))))
      have := hc2 p.length; have := hc3 p.length; have := hc4 p.length; have := hc5 p.length
      have : p.length ≤ polyBound 1 p.length := by simp [polyBound]
      have : 1 ≤ polyBound 1 p.length := (by simp [polyBound]); omega⟩
  have hfin := polyFn_rev (polyFn_snd hfold)
  convert hfin using 1
  funext p
  have heq : (decodeWordList (Q₁ (fstWord p))).foldl (fun st q => stepS st q p)
      (pairWord (sndWord p) []) =
      (decodeWordList (Q₁ (fstWord p))).foldl (fun st q => stepS st q [])
      (pairWord (sndWord p) []) := rfl
  rw [heq, hfold_eq]; simp

/-- `InP` is contained in `InNP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf, hdec⟩
  refine ⟨fun p => f (fstWord p), 1, polyFn_comp hf (polyFn_fst polyFn_id), fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp [polyBound], by simpa [hdec] using hx⟩
  · rintro ⟨w, _, hw⟩; simpa [hdec] using hw

/-- `InP` is contained in `InE`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨f, ⟨p, c, hof, hcl, hev⟩, hdec⟩
  refine ⟨p, c + 2, hof, hcl, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x; exact ⟨f x, s, evalLLS_fuel_mono (polyBound_le_expBound c x.length) hs, hdec x⟩

/-- `InP` is closed under complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (complLang L) := by
  rcases hL with ⟨f, hf, hdec⟩
  refine ⟨fun x => [!wordToBool (f x)], polyFn_boolNot hf, fun x => ?_⟩
  simp [complLang, hdec]

/-- `InE` is closed under complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (complLang L) := by
  rcases hL with ⟨p, c, hof, hcl, hev⟩
  refine ⟨.ite p (.const [false]) (.const [true]), c + 4,
    by simp [oracleFree, hof], by simp [closedAt, hcl], fun x => ?_⟩
  obtain ⟨out, s, hs, hout⟩ := hev x
  have hs_le := evalLLS_steps_le hs
  have hexp : expBound c x.length + 4 ≤ expBound (c + 4) x.length := by
    unfold expBound
    have h1 : 2 ^ (c * x.length + c) * 8 ≤ 2 ^ (c * x.length + c + 3) := by
      rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ]; omega
    have h2 : 2 ^ (c * x.length + c + 3) ≤ 2 ^ ((c + 4) * x.length + (c + 4)) :=
      Nat.pow_le_pow_right (by omega) (by nlinarith)
    have h3 : 1 ≤ 2 ^ (c * x.length + c) := Nat.one_le_pow _ _ (by omega); omega
  have hbr : evalLLS (fun _ => false)
      (if wordToBool out then .const [false] else .const [true]) [x] 2 =
      some (if wordToBool out then [false] else [true], 2, []) := by
    cases wordToBool out
    · exact evalLLS_const (A := fun _ => false) (w := [true]) (env := [x]) (f := 2) (by simp)
    · exact evalLLS_const (A := fun _ => false) (w := [false]) (env := [x]) (f := 2) (by simp)
  have hite := evalLLS_ite hs hbr (f := expBound (c + 4) x.length) (by omega) (by omega)
  refine ⟨if wordToBool out then [false] else [true], s + 2 + 1, hite, ?_⟩
  cases hx : L x <;> simp [complLang, hout, hx]

/-! ## Section 4: The Complete 8-Reducibility Lattice (`m, 1-tt, ctt, dtt, k-tt, btt, pos, tt, T`) -/

/-- The four 1-bit Boolean post-evaluation tables for `≤_{1-tt}^p`. -/
inductive OneBitTable : Type where
  | const0
  | id
  | not
  | const1
  deriving DecidableEq, Repr

/-- Evaluate a 1-bit Boolean post-table on an oracle answer bit. -/
def evalOneBitTable : OneBitTable → Bool → Bool
  | .const0, _ => false
  | .id, b => b
  | .not, b => !b
  | .const1, _ => true

/-- Encode a `OneBitTable` as its 2-bit truth table `[f false, f true]`. -/
def encodeOneBitTable : OneBitTable → Word
  | .const0 => [false, false]
  | .id => [false, true]
  | .not => [true, false]
  | .const1 => [true, true]

/-- Decode a 2-bit word `[b₀, b₁]` to a `OneBitTable`. -/
def decodeOneBitTable : Word → OneBitTable
  | false :: true :: _ => .id
  | true :: false :: _ => .not
  | true :: true :: _ => .const1
  | _ => .const0

/-- Round-trip: `decodeOneBitTable (encodeOneBitTable t) = t`. -/
@[simp] theorem decodeOneBitTable_encodeOneBitTable (t : OneBitTable) :
    decodeOneBitTable (encodeOneBitTable t) = t := by cases t <;> rfl

/-- Evaluating a decoded 2-bit table `[b₀, b₁]` on `b` yields `if b then b₁ else b₀`. -/
@[simp] theorem evalOneBitTable_decode_two (b₀ b₁ b : Bool) :
    evalOneBitTable (decodeOneBitTable [b₀, b₁]) b = if b then b₁ else b₀ := by
  cases b₀ <;> cases b₁ <;> cases b <;> rfl

/-- 1. Polynomial-time many-one reducibility `A ≤_m^p B`. -/
def RedM (A B : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, A x = B (f x)

/-- 2. Polynomial-time 1-truth-table reducibility `A ≤_{1-tt}^p B` (1 query + 1-bit post-table). -/
def Red1TT (A B : Lang) : Prop :=
  ∃ (q t : Word → Word), PolyFn q ∧ PolyFn t ∧
    ∀ x : Word, A x = evalOneBitTable (decodeOneBitTable (t x)) (B (q x))

/-- 3. Polynomial-time conjunctive truth-table reducibility `A ≤_{ctt}^p B`. -/
def RedCTT (A B : Lang) : Prop :=
  ∃ Q : Word → Word, PolyFn Q ∧ ∀ x : Word, A x = (decodeWordList (Q x)).all B

/-- 4. Polynomial-time disjunctive truth-table reducibility `A ≤_{dtt}^p B`. -/
def RedDTT (A B : Lang) : Prop :=
  ∃ Q : Word → Word, PolyFn Q ∧ ∀ x : Word, A x = (decodeWordList (Q x)).any B

/-- 5a. Polynomial-time `k`-truth-table reducibility `A ≤_{k-tt}^p B`. -/
def RedKTT (k : Nat) (A B : Lang) : Prop :=
  ∃ (Q E : Word → Word), PolyFn Q ∧ PolyFn E ∧
    (∀ x : Word, (decodeWordList (Q x)).length ≤ k) ∧
    ∀ x : Word, A x = wordToBool (E (pairWord x ((decodeWordList (Q x)).map B)))

/-- 5b. Polynomial-time bounded truth-table reducibility `A ≤_{btt}^p B`. -/
def RedBTT (A B : Lang) : Prop := ∃ k : Nat, RedKTT k A B

/-- 6. Polynomial-time general truth-table reducibility `A ≤_{tt}^p B`. -/
def RedTT (A B : Lang) : Prop :=
  ∃ (Q E : Word → Word), PolyFn Q ∧ PolyFn E ∧
    ∀ x : Word, A x = wordToBool (E (pairWord x ((decodeWordList (Q x)).map B)))

/-- 7. Polynomial-time positive (monotone) truth-table reducibility `A ≤_{pos}^p B`. -/
def RedPosTT (A B : Lang) : Prop :=
  ∃ (Q E : Word → Word), PolyFn Q ∧ PolyFn E ∧
    (∀ x v₁ v₂, BitwiseLe v₁ v₂ →
      wordToBool (E (pairWord x v₁)) = true → wordToBool (E (pairWord x v₂)) = true) ∧
    ∀ x : Word, A x = wordToBool (E (pairWord x ((decodeWordList (Q x)).map B)))

/-- 8. Polynomial-time adaptive Turing reducibility `A ≤_T^p B`. -/
def RedT (A B : Lang) : Prop :=
  ∃ (p : LLSProg) (c : Nat), closedAt 1 p = true ∧ ∀ x : Word,
    ∃ out s qs, evalLLS B p [x] (polyBound c x.length) = some (out, s, qs) ∧ wordToBool out = A x

/-- `RedM` is reflexive. -/
theorem redM_refl (A : Lang) : RedM A A := ⟨fun x => x, polyFn_id, fun _ => rfl⟩

/-- `RedM` is transitive. -/
theorem redM_trans {A B C : Lang} (h₁ : RedM A B) (h₂ : RedM B C) : RedM A C := by
  rcases h₁ with ⟨f, hf, hAB⟩; rcases h₂ with ⟨g, hg, hBC⟩
  exact ⟨fun x => g (f x), polyFn_comp hg hf, fun x => (hAB x).trans (hBC (f x))⟩

/-- Inclusion `≤_m^p ⊆ ≤_{1-tt}^p`. -/
theorem redM_to_red1TT {A B : Lang} (h : RedM A B) : Red1TT A B := by
  rcases h with ⟨f, hf, hAB⟩; exact ⟨f, fun _ => encodeOneBitTable .id, hf, polyFn_const _, fun x => by
    simp [evalOneBitTable, hAB x]⟩

/-- Complementation via `≤_{1-tt}^p`: `Aᶜ ≤_{1-tt}^p A`. -/
theorem red1TT_compl_self (A : Lang) : Red1TT (complLang A) A :=
  ⟨fun x => x, fun _ => encodeOneBitTable .not, polyFn_id, polyFn_const _, fun _ => rfl⟩

/-- Symmetric complementation via `≤_{1-tt}^p`: `A ≤_{1-tt}^p Aᶜ`. -/
theorem red1TT_self_compl (A : Lang) : Red1TT A (complLang A) := by simpa using red1TT_compl_self (complLang A)

/-- Exact equivalence `Red1TT A B ↔ RedKTT 1 A B`. -/
theorem red1TT_iff_redKTT_one {A B : Lang} : Red1TT A B ↔ RedKTT 1 A B := by
  constructor
  · rintro ⟨q, t, hq, ht, hAB⟩
    refine ⟨fun x => encodeWordList [q x],
      fun p =>
        let tw := t (fstWord p)
        let b := wordToBool (sndWord p)
        [evalOneBitTable (decodeOneBitTable tw) b],
      by simpa [encodeWordList] using polyFn_pair hq (polyFn_const []), ?_,
      fun x => by rw [decodeWordList_encodeWordList]; simp,
      fun x => by rw [decodeWordList_encodeWordList]; simpa using hAB x⟩
    have htw := polyFn_comp ht (polyFn_fst polyFn_id)
    have hb0 := polyFn_ite htw (polyFn_const [true]) (polyFn_const [false])
    have hb1 := polyFn_ite (polyFn_unary .tailW htw) (polyFn_const [true]) (polyFn_const [false])
    have h := polyFn_ite (polyFn_snd polyFn_id) hb1 hb0
    -- Match exact `decodeOneBitTable` behavior for arbitrary words `tw`
    have hshort := polyFn_ite (polyFn_unary .isNil (polyFn_unary .tailW htw))
      (polyFn_const [false]) h
    convert hshort using 1
    funext p
    cases hw : t (fstWord p) with
    | nil => simp [decodeOneBitTable, evalOneBitTable, evalUnaryOp, wordToBool] | cons a rest =>
        cases rest with
        | nil => simp [decodeOneBitTable, evalOneBitTable, evalUnaryOp, wordToBool] | cons b rest' =>
            cases a <;> cases b <;> cases wordToBool (sndWord p) <;>
              simp [decodeOneBitTable, evalOneBitTable, evalUnaryOp, wordToBool]
  · rintro ⟨Q, E, hQ, hE, hlen, hAB⟩
    let q : Word → Word := fun x => fstWord (Q x)
    let t : Word → Word := fun x =>
      if isValidPair (Q x) then
        [wordToBool (E (pairWord x [false])), wordToBool (E (pairWord x [true]))]
      else
        let c := wordToBool (E (pairWord x []))
        [c, c]
    have hq : PolyFn q := polyFn_fst hQ; have hE0 := polyFn_comp hE (polyFn_pair polyFn_id (polyFn_const [false]))
    have hE1 := polyFn_comp hE (polyFn_pair polyFn_id (polyFn_const [true]))
    have hEn := polyFn_comp hE (polyFn_pair polyFn_id (polyFn_const []))
    have ht1 : PolyFn (fun x => [wordToBool (E (pairWord x [false])),
        wordToBool (E (pairWord x [true]))]) := by
      have h := polyFn_ite hE0
        (polyFn_ite hE1 (polyFn_const [true, true]) (polyFn_const [true, false]))
        (polyFn_ite hE1 (polyFn_const [false, true]) (polyFn_const [false, false]))
      convert h using 1; funext x
      cases wordToBool (E (pairWord x [false])) <;>
        cases wordToBool (E (pairWord x [true])) <;> rfl
    have ht0 : PolyFn (fun x => let c := wordToBool (E (pairWord x [])); [c, c]) := by
      have h := polyFn_ite hEn (polyFn_const [true, true]) (polyFn_const [false, false])
      convert h using 1; funext x; cases wordToBool (E (pairWord x [])) <;> rfl
    have ht : PolyFn t := by
      convert polyFn_ite (polyFn_isValidPair hQ) ht1 ht0 using 1
      funext x; simp [t]
    refine ⟨q, t, hq, ht, fun x => ?_⟩
    rw [hAB x]
    cases hu : unpairWord (Q x) with
    | none =>
        have hws : decodeWordList (Q x) = [] := decodeWordList_of_unpair_none hu
        have hvp : isValidPair (Q x) = false := by
          cases h : isValidPair (Q x) with
          | false => rfl | true => obtain ⟨a, b, hab⟩ := (isValidPair_eq_true_iff _).mp h; rw [hu] at hab; cases hab
        simp only [t, hvp, Bool.false_eq_true, ↓reduceIte, evalOneBitTable_decode_two, hws,
          List.map_nil, ite_self]
    | some r =>
        rcases r with ⟨w, rest⟩
        have hws : decodeWordList (Q x) = w :: decodeWordList rest := decodeWordList_unpair hu; have hlx := hlen x
        rw [hws] at hlx
        have hrest : decodeWordList rest = [] := by
          cases hr : decodeWordList rest with | nil => rfl | cons _ _ => rw [hr] at hlx; simp at hlx
        have hvp : isValidPair (Q x) = true := (isValidPair_eq_true_iff _).mpr ⟨w, rest, hu⟩
        have hqeq : q x = w := by simp [q, fstWord, hu]
        simp only [t, hvp, ↓reduceIte, evalOneBitTable_decode_two, hws, hrest, List.map_cons,
          List.map_nil, hqeq]
        cases B w <;> rfl

/-- Inclusion `≤_{1-tt}^p ⊆ ≤_{1-tt}^p` (as `RedKTT 1`). -/
theorem red1TT_to_redKTT_one {A B : Lang} (h : Red1TT A B) : RedKTT 1 A B :=
  red1TT_iff_redKTT_one.mp h

/-- Monotonicity of `RedKTT k` in `k`. -/
theorem redKTT_mono {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) {A B : Lang} (h : RedKTT k₁ A B) :
    RedKTT k₂ A B := by
  rcases h with ⟨Q, E, hQ, hE, hl, hAB⟩; exact ⟨Q, E, hQ, hE, fun x => le_trans (hl x) hle, hAB⟩

/-- Inclusion `≤_{k-tt}^p ⊆ ≤_{btt}^p`. -/
theorem redKTT_to_redBTT {k : Nat} {A B : Lang} (h : RedKTT k A B) : RedBTT A B := ⟨k, h⟩

/-- Inclusion `≤_{1-tt}^p ⊆ ≤_{btt}^p`. -/
theorem red1TT_to_redBTT {A B : Lang} (h : Red1TT A B) : RedBTT A B :=
  ⟨1, red1TT_to_redKTT_one h⟩

/-- Inclusion `≤_{btt}^p ⊆ ≤_{tt}^p`. -/
theorem redBTT_to_redTT {A B : Lang} (h : RedBTT A B) : RedTT A B := by
  rcases h with ⟨_, Q, E, hQ, hE, _, hAB⟩; exact ⟨Q, E, hQ, hE, hAB⟩

/-- Inclusion `≤_m^p ⊆ ≤_{ctt}^p`. -/
theorem redM_to_redCTT {A B : Lang} (h : RedM A B) : RedCTT A B := by
  rcases h with ⟨f, hf, hAB⟩; exact ⟨fun x => encodeWordList [f x],
    by simpa [encodeWordList] using polyFn_pair hf (polyFn_const []),
    fun x => by rw [decodeWordList_encodeWordList]; simp [hAB x]⟩

/-- Inclusion `≤_m^p ⊆ ≤_{dtt}^p`. -/
theorem redM_to_redDTT {A B : Lang} (h : RedM A B) : RedDTT A B := by
  rcases h with ⟨f, hf, hAB⟩; exact ⟨fun x => encodeWordList [f x],
    by simpa [encodeWordList] using polyFn_pair hf (polyFn_const []),
    fun x => by rw [decodeWordList_encodeWordList]; simp [hAB x]⟩

/-- `List.all id` on a bit vector is `PolyFn`. -/
theorem polyFn_bitsAll : PolyFn (fun v => [v.all id]) := by
  have hstep : PolyFn (fun p => [wordToBool (fstWord p) && wordToBool (fstWord (sndWord p))]) :=
    polyFn_boolAnd (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  have hfold := polyFn_bitFold polyFn_id (polyFn_const [true]) hstep ⟨1, fun v k _ => by
    have hlen : ∀ (bs : List Bool) (a : Bool), (bs.foldl (fun acc b => [wordToBool acc && b]) [a]).length = 1 := by
      intro bs; induction bs with
      | nil => intro _; rfl
      | cons b bs ih => intro a; simp only [List.foldl_cons, wordToBool_singleton]; exact ih (a && b)
    rw [hlen]; simp [polyBound]⟩
  convert hfold using 1
  funext v
  have heq : ∀ (bs : List Bool) (a : Bool),
      bs.foldl (fun acc b => [wordToBool acc && b]) [a] = [a && bs.all id] := by
    intro bs; induction bs with
    | nil => intro a; simp
    | cons b bs ih => intro a; simp [List.foldl_cons, ih, Bool.and_assoc]
  simpa using (heq v true).symm

/-- `List.any id` on a bit vector is `PolyFn`. -/
theorem polyFn_bitsAny : PolyFn (fun v => [v.any id]) := by
  have hstep : PolyFn (fun p => [wordToBool (fstWord p) || wordToBool (fstWord (sndWord p))]) :=
    polyFn_boolOr (polyFn_fst polyFn_id) (polyFn_fst (polyFn_snd polyFn_id))
  have hfold := polyFn_bitFold polyFn_id (polyFn_const [false]) hstep ⟨1, fun v k _ => by
    have hlen : ∀ (bs : List Bool) (a : Bool), (bs.foldl (fun acc b => [wordToBool acc || b]) [a]).length = 1 := by
      intro bs; induction bs with
      | nil => intro _; rfl
      | cons b bs ih => intro a; simp only [List.foldl_cons, wordToBool_singleton]; exact ih (a || b)
    rw [hlen]; simp [polyBound]⟩
  convert hfold using 1
  funext v
  have heq : ∀ (bs : List Bool) (a : Bool),
      bs.foldl (fun acc b => [wordToBool acc || b]) [a] = [a || bs.any id] := by
    intro bs; induction bs with
    | nil => intro a; simp
    | cons b bs ih => intro a; simp [List.foldl_cons, ih, Bool.or_assoc]
  simpa using (heq v false).symm

/-- Inclusion `≤_{ctt}^p ⊆ ≤_{pos}^p`. -/
theorem redCTT_to_redPosTT {A B : Lang} (h : RedCTT A B) : RedPosTT A B := by
  rcases h with ⟨Q, hQ, hAB⟩
  refine ⟨Q, fun p => [(sndWord p).all id], hQ, polyFn_comp polyFn_bitsAll (polyFn_snd polyFn_id),
    fun x v₁ v₂ hle hv₁ => ?_, fun x => ?_⟩
  · simp only [sndWord_pairWord, wordToBool_singleton] at hv₁ ⊢
    exact bitwiseLe_all hle hv₁
  · simp [hAB x, List.all_map]

/-- Inclusion `≤_{dtt}^p ⊆ ≤_{pos}^p`. -/
theorem redDTT_to_redPosTT {A B : Lang} (h : RedDTT A B) : RedPosTT A B := by
  rcases h with ⟨Q, hQ, hAB⟩
  refine ⟨Q, fun p => [(sndWord p).any id], hQ, polyFn_comp polyFn_bitsAny (polyFn_snd polyFn_id),
    fun x v₁ v₂ hle hv₁ => ?_, fun x => ?_⟩
  · simp only [sndWord_pairWord, wordToBool_singleton] at hv₁ ⊢
    exact bitwiseLe_any hle hv₁
  · simp [hAB x, List.any_map]

/-- Inclusion `≤_{pos}^p ⊆ ≤_{tt}^p`. -/
theorem redPosTT_to_redTT {A B : Lang} (h : RedPosTT A B) : RedTT A B := by
  rcases h with ⟨Q, E, hQ, hE, _, hAB⟩; exact ⟨Q, E, hQ, hE, hAB⟩

/-- Inclusion `≤_{tt}^p ⊆ ≤_T^p`: compute `Q x`, query every `q ∈ decodeWordList (Q x)` in a
loop, and evaluate `E (pairWord x ans)`. -/
theorem redTT_to_redT {A B : Lang} (h : RedTT A B) : RedT A B := by
  rcases h with ⟨Q, E, ⟨pQ, cQ, hofQ, hclQ, hevQ⟩, ⟨pE, cE, hofE, hclE, hevE⟩, hAB⟩
  obtain ⟨cQL, hcQL⟩ := polyFn_length_bound ⟨pQ, cQ, hofQ, hclQ, hevQ⟩
  let qStep : LLSProg :=
    .letE (.fstE (.var 0))
      (.ite (.eqWord (.pairE (.fstE (.var 0)) (.sndE (.var 0))) (.var 0))
        (.pairE (.sndE (.var 0)) (.appendE (.oracleQuery (.fstE (.var 0))) (.sndE (.var 1))))
        (.var 1))
  let prog : LLSProg :=
    .letE pQ
      (.letE (.loopBits (.var 0) (.pairE (.var 0) (.const [])) qStep)
        (.letE (.pairE (.var 2) (.revE (.sndE (.var 0)))) pE))
  obtain ⟨cS1, hcS1⟩ := polyBound_add_le cQL cQL; obtain ⟨cS2, hcS2⟩ := polyBound_add_le cS1 cS1
  obtain ⟨cS3, hcS3⟩ := polyBound_add_le cS2 cS2; obtain ⟨cS4, hcS4⟩ := polyBound_add_le cS3 cS3
  obtain ⟨cS5, hcS5⟩ := polyBound_add_le cS4 cS4; obtain ⟨cStep, hcStep⟩ := polyBound_add_le cS5 120
  obtain ⟨cStepP, hcStepP⟩ := polyBound_add_le cStep 1; obtain ⟨cLoop, hcLoop⟩ := polyBound_mul_le cQL cStepP
  obtain ⟨cP1, hcP1⟩ := polyBound_add_le 1 1; obtain ⟨cP2, hcP2⟩ := polyBound_add_le cP1 cQL
  obtain ⟨cP3, hcP3⟩ := polyBound_add_le cP2 1; obtain ⟨cERun, hcERun⟩ := polyBound_comp_le cE cP3
  obtain ⟨cA1, hcA1⟩ := polyBound_add_le cQ cLoop; obtain ⟨cA2, hcA2⟩ := polyBound_add_le cA1 cERun
  obtain ⟨cA3, hcA3⟩ := polyBound_add_le cA2 cStep; obtain ⟨cA4, hcA4⟩ := polyBound_add_le cA3 cP3
  obtain ⟨cTot, hcTot⟩ := polyBound_add_le cA4 64
  refine ⟨prog, cTot, ?_, fun x => ?_⟩
  · simp [prog, qStep, closedAt, hclQ, closedAt_mono (by omega : 1 ≤ 4) pE hclE]
  obtain ⟨sQ, hsQ⟩ := hevQ x
  have hsQ_B : evalLLS B pQ [x] (polyBound cQ x.length) = some (Q x, sQ, []) :=
    (evalLLS_oracleFree hofQ hsQ).2
  have hsQ_le := evalLLS_steps_le hsQ_B; have hQlen := hcQL x
  let qx := Q x
  let S := polyBound cStep x.length
  have hS_ge : 32 * qx.length + 100 ≤ S := by
    have hql : qx.length ≤ polyBound cQL x.length := hQlen
    have := hcS1 x.length; have := hcS2 x.length; have := hcS3 x.length
    have := hcS4 x.length; have := hcS5 x.length; have := hcStep x.length
    have : 120 ≤ polyBound 120 x.length := (by simp [polyBound]); omega
  have hqloop : ∀ (bs : List Bool) (rem revAns : Word) (fuel : Nat),
      rem.length ≤ qx.length → revAns.length + (decodeWordList rem).length ≤ qx.length →
      bs.length * (S + 1) ≤ fuel →
      ∃ sL qsL, sL ≤ bs.length * (S + 1) ∧
        evalLoop B qStep [qx, x] bs (pairWord rem revAns) fuel =
          some (pairWord (iterateSnd (min bs.length (decodeWordList rem).length) rem)
            ((((decodeWordList rem).take bs.length).map B).reverse ++ revAns), sL, qsL) := by
    intro bs; induction bs with
    | nil => intro rem revAns fuel _ _ _; exact ⟨0, [], Nat.zero_le _, by simp [evalLoop, iterateSnd]⟩
    | cons b bs ih =>
        intro rem revAns fuel hremLen haccLen hfuel
        cases fuel with
        | zero => simp only [List.length_cons] at hfuel; nlinarith | succ f =>
            have hmul : (bs.length + 1) * (S + 1) = bs.length * (S + 1) + (S + 1) := by ring
            have hSf : S ≤ f := by simp only [List.length_cons, hmul] at hfuel; omega
            have hstLen : (pairWord rem revAns).length ≤ 3 * qx.length + 1 := by
              rw [pairWord_length]; omega
            have hfLen := fstWord_length_le rem; have hsLen := sndWord_length_le rem
            have hfst := evalLLS_unary (op := .fstW)
              (evalLLS_var0 (A := B) (v := pairWord rem revAns) (env := [[b], qx, x]) (f := 1) (le_refl 1))
              (f := 6 * qx.length + 10) (by omega) (by simp [unaryOpCost]; omega)
            have hc1 := evalLLS_unary (op := .fstW)
              (evalLLS_var0 (A := B) (v := rem) (env := [pairWord rem revAns, [b], qx, x]) (f := 1) (le_refl 1))
              (f := 2 * qx.length + 6) (by omega) (by simp [unaryOpCost]; omega)
            have hc2 := evalLLS_unary (op := .sndW)
              (evalLLS_var0 (A := B) (v := rem) (env := [pairWord rem revAns, [b], qx, x]) (f := 1) (le_refl 1))
              (f := 2 * qx.length + 6) (by omega) (by simp [unaryOpCost]; omega)
            have hcp := evalLLS_binary (op := .pairW) hc1 hc2 (f := 8 * qx.length + 18)
              (by omega) (by simp [unaryOpCost]; omega) (by simp [unaryOpCost, binOpCost, evalUnaryOp]; omega)
            have hcond := evalLLS_binary (op := .eqWord) hcp
              (evalLLS_var0 (A := B) (v := rem) (env := [pairWord rem revAns, [b], qx, x]) (f := 1) (le_refl 1))
              (f := 12 * qx.length + 28) (by omega)
              (by simp [unaryOpCost, binOpCost, evalUnaryOp]; omega)
              (by simp [unaryOpCost, binOpCost, evalUnaryOp, evalBinOp, pairWord_length]; omega)
            have hcond' : ∃ sC, sC ≤ 12 * qx.length + 28 ∧
                evalLLS B (.eqWord (.pairE (.fstE (.var 0)) (.sndE (.var 0))) (.var 0))
                  (rem :: [pairWord rem revAns, [b], qx, x]) (12 * qx.length + 28) =
                  some ([isValidPair rem], sC, []) :=
              ⟨_, evalLLS_steps_le hcond, by
                simpa [evalBinOp, evalUnaryOp, isValidPair] using hcond⟩
            obtain ⟨sC, hsC, hevC⟩ := hcond'
            have hfst' : ∃ sF, sF ≤ 6 * qx.length + 10 ∧
                evalLLS B (.fstE (.var 0)) [pairWord rem revAns, [b], qx, x] (6 * qx.length + 10) =
                  some (rem, sF, []) :=
              ⟨_, evalLLS_steps_le hfst, by simpa [evalUnaryOp] using hfst⟩
            obtain ⟨sF, hsF, hevF⟩ := hfst'
            have hstep1 : ∃ s₁ qs₁, s₁ ≤ S ∧
                evalLLS B qStep [pairWord rem revAns, [b], qx, x] f =
                  some (if isValidPair rem then
                      pairWord (sndWord rem) (B (fstWord rem) :: revAns)
                    else pairWord rem revAns, s₁, qs₁) := by
              cases hvp : isValidPair rem with
              | false =>
                  have hbr := evalLLS_var1 (A := B) (v₀ := rem) (v₁ := pairWord rem revAns)
                    (env := [[b], qx, x]) (f := 1) (le_refl 1)
                  have hite := evalLLS_ite
                    (t := .pairE (.sndE (.var 0)) (.appendE (.oracleQuery (.fstE (.var 0))) (.sndE (.var 1))))
                    (fbr := .var 1) hevC (hr := by simpa [hvp] using hbr)
                    (f := 12 * qx.length + 32) (by omega) (by omega)
                  have hlet := evalLLS_letE hevF hite (f := S) (by omega) (by omega)
                  exact ⟨_, _, evalLLS_steps_le hlet, by
                    simpa [qStep, hvp] using evalLLS_fuel_mono hSf hlet⟩
              | true =>
                  have hs0 := evalLLS_unary (op := .sndW)
                    (evalLLS_var0 (A := B) (v := rem) (env := [pairWord rem revAns, [b], qx, x])
                      (f := 1) (le_refl 1))
                    (f := 2 * qx.length + 6) (by omega) (by simp [unaryOpCost]; omega)
                  have hq0 := evalLLS_oracleQuery hc1 (f := 3 * qx.length + 10) (by omega)
                    (by simp [unaryOpCost, evalUnaryOp]; omega)
                  have hs1 := evalLLS_unary (op := .sndW)
                    (evalLLS_var1 (A := B) (v₀ := rem) (v₁ := pairWord rem revAns)
                      (env := [[b], qx, x]) (f := 1) (le_refl 1))
                    (f := 6 * qx.length + 10) (by omega) (by simp [unaryOpCost]; omega)
                  have happ := evalLLS_binary (op := .appendW) hq0 hs1 (f := 10 * qx.length + 26)
                    (by omega) (by simp [unaryOpCost, evalUnaryOp]; omega)
                    (by simp [unaryOpCost, binOpCost, evalUnaryOp]; omega)
                  have hpr := evalLLS_binary (op := .pairW) hs0 happ (f := 14 * qx.length + 38)
                    (by omega) (by simp [unaryOpCost]; omega)
                    (by simp [unaryOpCost, binOpCost, evalUnaryOp, evalBinOp]; omega)
                  have hite := evalLLS_ite
                    (t := .pairE (.sndE (.var 0)) (.appendE (.oracleQuery (.fstE (.var 0))) (.sndE (.var 1))))
                    (fbr := .var 1) hevC (hr := by simpa [hvp] using hpr)
                    (f := 26 * qx.length + 68) (by omega) (by omega)
                  have hlet := evalLLS_letE hevF hite (f := S) (by omega) (by omega)
                  exact ⟨_, _, evalLLS_steps_le hlet, by
                    simpa [qStep, evalBinOp, evalUnaryOp, hvp] using evalLLS_fuel_mono hSf hlet⟩
            obtain ⟨s₁, qs₁, hs₁, hev₁⟩ := hstep1
            have hrem' : bs.length * (S + 1) ≤ f - s₁ := by
              simp only [List.length_cons, hmul] at hfuel; omega
            cases hu : unpairWord rem with
            | none =>
                have hws : decodeWordList rem = [] := decodeWordList_of_unpair_none hu
                have hvp : isValidPair rem = false := by
                  cases h : isValidPair rem with
                  | false => rfl
                  | true => obtain ⟨a, b', hab⟩ := (isValidPair_eq_true_iff _).mp h
                            rw [hu] at hab; cases hab
                rw [hvp] at hev₁; simp only [Bool.false_eq_true, ↓reduceIte] at hev₁
                obtain ⟨s₂, qs₂, hs₂, hev₂⟩ := ih rem revAns (f - s₁) hremLen haccLen hrem'
                refine ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simp only [List.length_cons, hmul]; omega, ?_⟩
                rw [evalLoop, hev₁]; dsimp only; rw [hev₂]; simp [hws, iterateSnd]
            | some p =>
                rcases p with ⟨w, rest⟩
                have hws : decodeWordList rem = w :: decodeWordList rest :=
                  decodeWordList_unpair hu
                have hvp : isValidPair rem = true := (isValidPair_eq_true_iff _).mpr ⟨w, rest, hu⟩
                have hfEq : fstWord rem = w := by simp [fstWord, hu]
                have hsEq : sndWord rem = rest := by simp [sndWord, hu]
                rw [hvp, hfEq, hsEq] at hev₁; simp only [↓reduceIte] at hev₁
                have hrestLen : rest.length ≤ qx.length := le_trans (le_of_lt (sndWord_length_lt_of_unpair hu)) hremLen
                have haccLen' : (B w :: revAns).length + (decodeWordList rest).length ≤ qx.length := by
                  rw [hws] at haccLen; simp at haccLen ⊢; omega
                obtain ⟨s₂, qs₂, hs₂, hev₂⟩ := ih rest (B w :: revAns) (f - s₁) hrestLen haccLen' hrem'
                refine ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simp only [List.length_cons, hmul]; omega, ?_⟩
                rw [evalLoop, hev₁]; dsimp only; rw [hev₂]
                simp [hws, Nat.succ_min_succ, iterateSnd, hsEq, List.append_assoc]
  -- Combine `pQ`, `loopBits`, `pairE`, and `pE`.
  let ans := (decodeWordList qx).map B
  have hansLen : ans.length ≤ qx.length := by simp [ans, decodeWordList_length_le]
  let argE := pairWord x ans
  have hargELen : argE.length ≤ polyBound cP3 x.length := by
    rw [pairWord_length]
    have hql : qx.length ≤ polyBound cQL x.length := hQlen
    have := hcP1 x.length; have := hcP2 x.length; have := hcP3 x.length
    have : x.length ≤ polyBound 1 x.length := by simp [polyBound]
    have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
  obtain ⟨sE, hsE⟩ := hevE argE
  have hsE_B : evalLLS B pE [argE] (polyBound cE argE.length) = some (E argE, sE, []) :=
    (evalLLS_oracleFree hofE hsE).2
  have hsE_le : sE ≤ polyBound cERun x.length :=
    le_trans (evalLLS_steps_le hsE_B) (le_trans (polyBound_mono_n hargELen) (hcERun x.length))
  have hloopBud : qx.length * (S + 1) ≤ polyBound cLoop x.length := by
    have hSp : S + 1 ≤ polyBound cStepP x.length := by
      have := hcStepP x.length; have : 1 ≤ polyBound 1 x.length := (by simp [polyBound]); omega
    exact le_trans (Nat.mul_le_mul hQlen hSp) (hcLoop x.length)
  obtain ⟨sL, qsL, hsL, hevL⟩ := hqloop qx qx [] (qx.length * (S + 1)) (le_refl _)
    (by simp [decodeWordList_length_le]) (le_refl _)
  have htakeAll : (decodeWordList qx).take qx.length = decodeWordList qx :=
    List.take_of_length_le (decodeWordList_length_le qx)
  rw [htakeAll] at hevL
  have htot : polyBound cQ x.length + polyBound cLoop x.length + polyBound cERun x.length +
      20 * qx.length + 2 * x.length + 40 ≤ polyBound cTot x.length := by
    have := hcA1 x.length; have := hcA2 x.length; have := hcA3 x.length; have := hcA4 x.length; have := hcTot x.length
    have := hcP1 x.length; have := hcP2 x.length; have := hcP3 x.length
    have : x.length ≤ polyBound 1 x.length := by simp [polyBound]
    have : 64 ≤ polyBound 64 x.length := (by simp [polyBound]); omega
  -- Evaluate the inner body under `[qx, x]`
  let stFin := pairWord (iterateSnd (min qx.length (decodeWordList qx).length) qx) (ans.reverse ++ [])
  have hstFinLen : stFin.length ≤ 3 * qx.length + 1 := by
    simp only [stFin, pairWord_length, List.append_nil, List.length_reverse]
    have := iterateSnd_length_le (min qx.length (decodeWordList qx).length) qx; omega
  have hinit := evalLLS_binary (op := .pairW) (evalLLS_var0 (A := B) (v := qx) (env := [x]) (f := 1) (le_refl 1))
    (evalLLS_const (A := B) (w := []) (env := [qx, x]) (f := 1) (le_refl 1))
    (f := 2 * qx.length + 6) (by omega) (by omega) (by simp [binOpCost]; omega)
  have hloopExpr : evalLLS B (.loopBits (.var 0) (.pairE (.var 0) (.const [])) qStep) [qx, x]
      (2 * qx.length + qx.length * (S + 1) + 10) =
      some (stFin, 1 + (1 + 1 + binOpCost .pairW qx [] + 2) + sL + 1, qsL) := by
    have hfl : 2 * qx.length + qx.length * (S + 1) + 10 = (2 * qx.length + qx.length * (S + 1) + 9) + 1 := by omega
    have hv0 := evalLLS_var0 (A := B) (v := qx) (env := [x]) (f := 2 * qx.length + qx.length * (S + 1) + 9) (by omega)
    have hi' := evalLLS_fuel_mono (f₂ := (2 * qx.length + qx.length * (S + 1) + 9) - 1) (by omega) hinit
    have hl' := evalLoop_fuel_mono
      (f₂ := (2 * qx.length + qx.length * (S + 1) + 9) - 1 - (1 + 1 + binOpCost .pairW qx [] + 2))
      (by simp [binOpCost]; omega) hevL
    rw [hfl, evalLLS, hv0]; dsimp only; rw [hi']; dsimp only
    simp only [evalBinOp, List.length_nil, Nat.zero_add]; rw [hl']; rfl
  have hsnd := evalLLS_unary (op := .sndW) (evalLLS_var0 (A := B) (v := stFin) (env := [qx, x]) (f := 1) (le_refl 1))
    (f := 3 * qx.length + 6) (by omega) (by simp [unaryOpCost]; omega)
  obtain ⟨sSnd, hsSnd, hevSnd⟩ : ∃ sSnd, sSnd ≤ 3 * qx.length + 6 ∧
      evalLLS B (.sndE (.var 0)) [stFin, qx, x] (3 * qx.length + 6) = some (ans.reverse, sSnd, []) :=
    ⟨_, evalLLS_steps_le hsnd, by simpa [evalUnaryOp, stFin] using hsnd⟩
  have hrev := evalLLS_unary (op := .revW) hevSnd (f := 4 * qx.length + 10) (by omega) (by simp [unaryOpCost]; omega)
  obtain ⟨sRev, hsRev, hevRev⟩ : ∃ sRev, sRev ≤ 4 * qx.length + 10 ∧
      evalLLS B (.revE (.sndE (.var 0))) [stFin, qx, x] (4 * qx.length + 10) = some (ans, sRev, []) :=
    ⟨_, evalLLS_steps_le hrev, by simpa [evalUnaryOp] using hrev⟩
  have hpairE := evalLLS_binary (op := .pairW)
    (evalLLS_var2 (A := B) (v₀ := stFin) (v₁ := qx) (v₂ := x) (env := []) (f := 1) (le_refl 1)) hevRev
    (f := 5 * qx.length + 2 * x.length + 16) (by omega) (by omega) (by simp [binOpCost]; omega)
  obtain ⟨sP, hsP, hevP⟩ : ∃ sP, sP ≤ 5 * qx.length + 2 * x.length + 16 ∧
      evalLLS B (.pairE (.var 2) (.revE (.sndE (.var 0)))) [stFin, qx, x]
        (5 * qx.length + 2 * x.length + 16) = some (argE, sP, []) :=
    ⟨_, evalLLS_steps_le hpairE, by simpa [evalBinOp, argE] using hpairE⟩
  have hsE_env : evalLLS B pE (argE :: [stFin, qx, x]) (polyBound cERun x.length) = some (E argE, sE, []) :=
    evalLLS_fuel_mono (le_trans (polyBound_mono_n hargELen) (hcERun x.length))
      (by simpa using (evalLLS_closedAt (A := B) (env := [argE]) (extra := [stFin, qx, x])
        (fuel := polyBound cE argE.length) hclE).trans hsE_B)
  have hbody2 := evalLLS_letE hevP hsE_env
    (f := 5 * qx.length + 2 * x.length + polyBound cERun x.length + 20) (by omega) (by omega)
  have hbody1 := evalLLS_letE hloopExpr hbody2
    (f := 9 * qx.length + 2 * x.length + qx.length * (S + 1) + polyBound cERun x.length + 34)
    (by omega) (by simp [binOpCost]; omega)
  have hfull := evalLLS_letE hsQ_B hbody1 (f := polyBound cTot x.length) (by omega) (by omega)
  exact ⟨E argE, _, _, hfull, (hAB x).symm⟩

/-- `Red1TT` is reflexive. -/
theorem red1TT_refl (A : Lang) : Red1TT A A := redM_to_red1TT (redM_refl A)

/-- `RedCTT` is reflexive. -/
theorem redCTT_refl (A : Lang) : RedCTT A A := redM_to_redCTT (redM_refl A)

/-- `RedDTT` is reflexive. -/
theorem redDTT_refl (A : Lang) : RedDTT A A := redM_to_redDTT (redM_refl A)

/-- `RedKTT k` is reflexive for every `k ≥ 1`. -/
theorem redKTT_refl {k : Nat} (hk : 1 ≤ k) (A : Lang) : RedKTT k A A :=
  redKTT_mono hk (red1TT_to_redKTT_one (red1TT_refl A))

/-- `RedBTT` is reflexive. -/
theorem redBTT_refl (A : Lang) : RedBTT A A := ⟨1, redKTT_refl (le_refl 1) A⟩

/-- `RedPosTT` is reflexive. -/
theorem redPosTT_refl (A : Lang) : RedPosTT A A := redCTT_to_redPosTT (redCTT_refl A)

/-- `RedTT` is reflexive. -/
theorem redTT_refl (A : Lang) : RedTT A A := redBTT_to_redTT (redBTT_refl A)

/-- `RedT` is reflexive. -/
theorem redT_refl (A : Lang) : RedT A A := redTT_to_redT (redTT_refl A)

/-- `RedCTT` is transitive. -/
theorem redCTT_trans {A B C : Lang} (h₁ : RedCTT A B) (h₂ : RedCTT B C) : RedCTT A C := by
  rcases h₁ with ⟨Q₁, hQ₁, hAB⟩; rcases h₂ with ⟨Q₂, hQ₂, hBC⟩
  refine ⟨fun x => encodeWordList
      ((decodeWordList (Q₁ x)).flatMap (fun q => decodeWordList (Q₂ q))),
    polyFn_wordListFlatMap hQ₁ (polyFn_comp hQ₂ (polyFn_snd polyFn_id)), fun x => ?_⟩
  simp only [decodeWordList_encodeWordList, List.all_flatMap, hAB x]
  congr 1; funext q; exact hBC q

/-- `RedDTT` is transitive. -/
theorem redDTT_trans {A B C : Lang} (h₁ : RedDTT A B) (h₂ : RedDTT B C) : RedDTT A C := by
  rcases h₁ with ⟨Q₁, hQ₁, hAB⟩; rcases h₂ with ⟨Q₂, hQ₂, hBC⟩
  refine ⟨fun x => encodeWordList
      ((decodeWordList (Q₁ x)).flatMap (fun q => decodeWordList (Q₂ q))),
    polyFn_wordListFlatMap hQ₁ (polyFn_comp hQ₂ (polyFn_snd polyFn_id)), fun x => ?_⟩
  simp only [decodeWordList_encodeWordList, List.any_flatMap, hAB x]
  congr 1; funext q; exact hBC q

/-- Quadratic composition law for `k`-truth-table reductions: `k₁-tt ∘ k₂-tt ⊆ (k₁ * k₂)-tt`. -/
theorem redKTT_comp {k₁ k₂ : Nat} {A B C : Lang}
    (h₁ : RedKTT k₁ A B) (h₂ : RedKTT k₂ B C) : RedKTT (k₁ * k₂) A C := by
  rcases h₁ with ⟨Q₁, E₁, hQ₁, hE₁, hl₁, hAB⟩; rcases h₂ with ⟨Q₂, E₂, hQ₂, hE₂, hl₂, hBC⟩
  refine ⟨fun x => encodeWordList
      ((decodeWordList (Q₁ x)).flatMap (fun q => decodeWordList (Q₂ q))),
    fun p => E₁ (pairWord (fstWord p) (sliceEval Q₂ E₂ (decodeWordList (Q₁ (fstWord p))) (sndWord p))),
    polyFn_wordListFlatMap hQ₁ (polyFn_comp hQ₂ (polyFn_snd polyFn_id)),
    polyFn_comp hE₁ (polyFn_pair (polyFn_fst polyFn_id) (polyFn_sliceEval hQ₁ hQ₂ hE₂)),
    fun x => ?_, fun x => ?_⟩
  · rw [decodeWordList_encodeWordList]
    have hflat : ∀ (qs : List Word),
        (qs.flatMap (fun q => decodeWordList (Q₂ q))).length ≤ qs.length * k₂ := by
      intro qs; induction qs with
      | nil => simp
      | cons q qs ih =>
          simp only [List.flatMap_cons, List.length_append, List.length_cons]
          have := hl₂ q; nlinarith
    exact le_trans (hflat _) (Nat.mul_le_mul_right k₂ (hl₁ x))
  · simp only [decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
    have hsl := sliceEval_flatMap Q₂ E₂ C (decodeWordList (Q₁ x)) []
    simp only [List.append_nil] at hsl; rw [hsl, hAB x]
    congr 3
    exact List.map_congr_left fun q _ => hBC q

/-- `Red1TT` is transitive (via `Red1TT ↔ RedKTT 1` and `1 * 1 = 1`). -/
theorem red1TT_trans {A B C : Lang} (h₁ : Red1TT A B) (h₂ : Red1TT B C) : Red1TT A C :=
  red1TT_iff_redKTT_one.mpr (by
    simpa using redKTT_comp (red1TT_iff_redKTT_one.mp h₁) (red1TT_iff_redKTT_one.mp h₂))

/-- `RedBTT` is transitive. -/
theorem redBTT_trans {A B C : Lang} (h₁ : RedBTT A B) (h₂ : RedBTT B C) : RedBTT A C := by
  rcases h₁ with ⟨k₁, h₁⟩; rcases h₂ with ⟨k₂, h₂⟩; exact ⟨k₁ * k₂, redKTT_comp h₁ h₂⟩

/-- `RedTT` is transitive. -/
theorem redTT_trans {A B C : Lang} (h₁ : RedTT A B) (h₂ : RedTT B C) : RedTT A C := by
  rcases h₁ with ⟨Q₁, E₁, hQ₁, hE₁, hAB⟩; rcases h₂ with ⟨Q₂, E₂, hQ₂, hE₂, hBC⟩
  refine ⟨fun x => encodeWordList
      ((decodeWordList (Q₁ x)).flatMap (fun q => decodeWordList (Q₂ q))),
    fun p => E₁ (pairWord (fstWord p) (sliceEval Q₂ E₂ (decodeWordList (Q₁ (fstWord p))) (sndWord p))),
    polyFn_wordListFlatMap hQ₁ (polyFn_comp hQ₂ (polyFn_snd polyFn_id)),
    polyFn_comp hE₁ (polyFn_pair (polyFn_fst polyFn_id) (polyFn_sliceEval hQ₁ hQ₂ hE₂)),
    fun x => ?_⟩
  simp only [decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
  have hsl := sliceEval_flatMap Q₂ E₂ C (decodeWordList (Q₁ x)) []
  simp only [List.append_nil] at hsl; rw [hsl, hAB x]
  congr 3
  exact List.map_congr_left fun q _ => hBC q

/-- `RedPosTT` is transitive (preserving monotonicity via `sliceEval_monotone`). -/
theorem redPosTT_trans {A B C : Lang} (h₁ : RedPosTT A B) (h₂ : RedPosTT B C) : RedPosTT A C := by
  rcases h₁ with ⟨Q₁, E₁, hQ₁, hE₁, hm₁, hAB⟩; rcases h₂ with ⟨Q₂, E₂, hQ₂, hE₂, hm₂, hBC⟩
  refine ⟨fun x => encodeWordList
      ((decodeWordList (Q₁ x)).flatMap (fun q => decodeWordList (Q₂ q))),
    fun p => E₁ (pairWord (fstWord p) (sliceEval Q₂ E₂ (decodeWordList (Q₁ (fstWord p))) (sndWord p))),
    polyFn_wordListFlatMap hQ₁ (polyFn_comp hQ₂ (polyFn_snd polyFn_id)),
    polyFn_comp hE₁ (polyFn_pair (polyFn_fst polyFn_id) (polyFn_sliceEval hQ₁ hQ₂ hE₂)),
    fun x v₁ v₂ hle hv₁ => ?_, fun x => ?_⟩
  · simp only [fstWord_pairWord, sndWord_pairWord] at hv₁ ⊢
    exact hm₁ x _ _ (sliceEval_monotone hm₂ _ hle) hv₁
  · simp only [decodeWordList_encodeWordList, fstWord_pairWord, sndWord_pairWord]
    have hsl := sliceEval_flatMap Q₂ E₂ C (decodeWordList (Q₁ x)) []
    simp only [List.append_nil] at hsl; rw [hsl, hAB x]
    congr 3
    exact List.map_congr_left fun q _ => hBC q

/-- `RedT` is transitive (via syntactic oracle inlining `inlineOracle`). -/
theorem redT_trans {A B C : Lang} (h₁ : RedT A B) (h₂ : RedT B C) : RedT A C := by
  rcases h₁ with ⟨pA, cA, hclA, hAB⟩; rcases h₂ with ⟨pB, cB, hclB, hBC⟩
  obtain ⟨cQmax, hcQmax⟩ := polyBound_add_le 1 cA; obtain ⟨cM, hcM⟩ := polyBound_comp_le cB cQmax
  obtain ⟨cM5, hcM5⟩ := polyBound_add_le cM 5; obtain ⟨cTot, hcTot⟩ := polyBound_mul_le cA cM5
  refine ⟨inlineOracle pB pA, cTot, inlineOracle_closedAt hclB 1 pA hclA, fun x => ?_⟩
  obtain ⟨out, s, qs, hev, hout⟩ := hAB x
  have hs_le := evalLLS_steps_le hev
  have hB : ∀ q ∈ qs, ∃ outB sB qsB,
      evalLLS C pB [q] (polyBound cM x.length) = some (outB, sB, qsB) ∧ wordToBool outB = B q := by
    intro q hq
    have hqLen : q.length ≤ polyBound cQmax x.length := by
      have h1 := evalLLS_query_length_le hev hq; simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at h1
      have := hcQmax x.length; have : x.length ≤ polyBound 1 x.length := (by simp [polyBound]); omega
    obtain ⟨outB, sB, qsB, hevB, houtB⟩ := hBC q; exact ⟨outB, sB, qsB,
      evalLLS_fuel_mono (le_trans (polyBound_mono_n hqLen) (hcM x.length)) hevB, houtB⟩
  obtain ⟨s', qs', hs', hev'⟩ := evalLLS_inlineOracle hclB hB hev
  have hbud : s * (polyBound cM x.length + 5) ≤ polyBound cTot x.length := by
    have h5 : polyBound cM x.length + 5 ≤ polyBound cM5 x.length := by
      have := hcM5 x.length; have : 5 ≤ polyBound 5 x.length := (by simp [polyBound]); omega
    exact le_trans (Nat.mul_le_mul hs_le h5) (hcTot x.length)
  exact ⟨out, s', qs', evalLLS_fuel_mono hbud hev', hout⟩

/-- De Morgan duality between conjunctive and disjunctive truth-table reducibilities:
`A ≤_{ctt}^p B ↔ Aᶜ ≤_{dtt}^p Bᶜ`. -/
theorem redCTT_iff_redDTT_compl {A B : Lang} :
    RedCTT A B ↔ RedDTT (complLang A) (complLang B) := by
  constructor
  · rintro ⟨Q, hQ, hAB⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    simp [complLang, hAB x, List.any_eq_not_all_not]
  · rintro ⟨Q, hQ, hAB⟩
    refine ⟨Q, hQ, fun x => ?_⟩
    have h := congrArg Bool.not (hAB x)
    simpa [complLang, List.any_eq_not_all_not] using h

/-- `RedKTT k` is invariant under simultaneous complementation of source and target. -/
theorem redKTT_compl_iff {k : Nat} {A B : Lang} :
    RedKTT k A B ↔ RedKTT k (complLang A) (complLang B) := by
  have flipBitVec : PolyFn (fun v => v.map Bool.not) := by
    have hstep := polyFn_ite (polyFn_fst (polyFn_snd polyFn_id))
      (polyFn_consBit false (polyFn_fst polyFn_id))
      (polyFn_consBit true (polyFn_fst polyFn_id))
    have hstep' : PolyFn (fun p =>
        (!wordToBool (fstWord (sndWord p))) :: fstWord p) := by
      convert hstep using 1
      funext p; cases wordToBool (fstWord (sndWord p)) <;> rfl
    have hfold_eq : ∀ (bs acc : List Bool),
        bs.foldl (fun a b => (!b) :: a) acc = (bs.map Bool.not).reverse ++ acc := by
      intro bs; induction bs with
      | nil => intro _; simp
      | cons b bs ih => intro acc; simp [List.foldl_cons, ih, List.append_assoc]
    have hfold := polyFn_bitFold polyFn_id (polyFn_const []) hstep' ⟨1, fun v k _ => by
      have heq := hfold_eq (v.take k) []; simp only [List.append_nil] at heq; rw [heq]; simp [polyBound]⟩
    have hfin := polyFn_rev hfold
    convert hfin using 1
    funext v; simp [hfold_eq]
  have fwd : ∀ {X Y : Lang}, RedKTT k X Y → RedKTT k (complLang X) (complLang Y) := by
    rintro X Y ⟨Q, E, hQ, hE, hl, hXY⟩
    refine ⟨Q, fun p => [!wordToBool (E (pairWord (fstWord p) ((sndWord p).map Bool.not)))],
      hQ, polyFn_boolNot (polyFn_comp hE (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_comp flipBitVec (polyFn_snd polyFn_id)))), hl, fun x => ?_⟩
    simp only [complLang, fstWord_pairWord, sndWord_pairWord, wordToBool_singleton, List.map_map]
    have hmap : (Bool.not ∘ fun q => !Y q) = Y := by funext q; simp
    have hmap' : (Bool.not ∘ complLang Y) = Y := hmap
    rw [hmap', hXY x]
  exact ⟨fwd, fun h => by simpa using fwd h⟩

/-- `RedBTT` is invariant under simultaneous complementation of source and target. -/
theorem redBTT_compl_iff {A B : Lang} :
    RedBTT A B ↔ RedBTT (complLang A) (complLang B) :=
  ⟨fun ⟨k, h⟩ => ⟨k, redKTT_compl_iff.mp h⟩, fun ⟨k, h⟩ => ⟨k, redKTT_compl_iff.mpr h⟩⟩

/-- **Complete Inclusion Lattice & Preorder Theorem (Ladner–Lynch–Selman 1974):**
Unifies reflexivity, transitivity of all eight transitive reducibilities (`m`, `1-tt`, `ctt`,
`dtt`, `btt`, `pos`, `tt`, `T`), all lattice inclusions (`m ⊆ 1-tt ⊆ btt ⊆ tt ⊆ T`,
`m ⊆ ctt ⊆ pos ⊆ tt`, `m ⊆ dtt ⊆ pos ⊆ tt`, `1-tt ↔ 1-tt(KTT)`), complementation
(`Aᶜ ≤_{1-tt}^p A`), De Morgan duality (`RedCTT A B ↔ RedDTT Aᶜ Bᶜ`), and the quadratic
composition law `k₁-tt ∘ k₂-tt ⊆ (k₁ * k₂)-tt`. -/
theorem red_lattice_inclusions :
    -- 1. Reflexivity of every reducibility in the lattice
    (∀ A, RedM A A ∧ Red1TT A A ∧ RedCTT A A ∧ RedDTT A A ∧
          RedBTT A A ∧ RedPosTT A A ∧ RedTT A A ∧ RedT A A) ∧
    -- 2. Transitivity of all eight transitive reducibilities
    ((∀ {A B C}, RedM A B → RedM B C → RedM A C) ∧
     (∀ {A B C}, Red1TT A B → Red1TT B C → Red1TT A C) ∧
     (∀ {A B C}, RedCTT A B → RedCTT B C → RedCTT A C) ∧
     (∀ {A B C}, RedDTT A B → RedDTT B C → RedDTT A C) ∧
     (∀ {A B C}, RedBTT A B → RedBTT B C → RedBTT A C) ∧
     (∀ {A B C}, RedPosTT A B → RedPosTT B C → RedPosTT A C) ∧
     (∀ {A B C}, RedTT A B → RedTT B C → RedTT A C) ∧
     (∀ {A B C}, RedT A B → RedT B C → RedT A C)) ∧
    -- 3. Complete chain & diamond inclusions
    ((∀ {A B}, RedM A B → Red1TT A B) ∧
     (∀ {A B}, Red1TT A B ↔ RedKTT 1 A B) ∧
     (∀ {k A B}, RedKTT k A B → RedKTT (k + 1) A B) ∧
     (∀ {k A B}, RedKTT k A B → RedBTT A B) ∧
     (∀ {A B}, Red1TT A B → RedBTT A B) ∧
     (∀ {A B}, RedBTT A B → RedTT A B) ∧
     (∀ {A B}, RedTT A B → RedT A B) ∧
     (∀ {A B}, RedM A B → RedCTT A B) ∧
     (∀ {A B}, RedM A B → RedDTT A B) ∧
     (∀ {A B}, RedCTT A B → RedPosTT A B) ∧
     (∀ {A B}, RedDTT A B → RedPosTT A B) ∧
     (∀ {A B}, RedPosTT A B → RedTT A B)) ∧
    -- 4. Complementation, De Morgan duality, and quadratic `k-tt` composition law
    ((∀ A, Red1TT (complLang A) A) ∧
     (∀ {A B}, RedCTT A B ↔ RedDTT (complLang A) (complLang B)) ∧
     (∀ {k₁ k₂ A B C}, RedKTT k₁ A B → RedKTT k₂ B C → RedKTT (k₁ * k₂) A C)) :=
  ⟨fun A => ⟨redM_refl A, red1TT_refl A, redCTT_refl A, redDTT_refl A,
      redBTT_refl A, redPosTT_refl A, redTT_refl A, redT_refl A⟩,
   ⟨redM_trans, red1TT_trans, redCTT_trans, redDTT_trans,
    redBTT_trans, redPosTT_trans, redTT_trans, redT_trans⟩,
   ⟨redM_to_red1TT, red1TT_iff_redKTT_one, fun h => redKTT_mono (Nat.le_succ _) h,
    redKTT_to_redBTT, red1TT_to_redBTT, redBTT_to_redTT, redTT_to_redT,
    redM_to_redCTT, redM_to_redDTT, redCTT_to_redPosTT, redDTT_to_redPosTT, redPosTT_to_redTT⟩,
   ⟨red1TT_compl_self, redCTT_iff_redDTT_compl, redKTT_comp⟩⟩

end PNP.LLS74PolyReducibilityLatticeCore
