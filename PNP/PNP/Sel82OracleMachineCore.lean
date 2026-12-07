/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selman (1982) Clocked Oracle Word-Machine & Polynomial-Time Combinator Core

This module constructs the concrete, step-counted, bit-charged oracle word-machine foundation
(`OracleProg`) over binary strings (`Word := List Bool`) supporting the formalization of
Alan L. Selman (1982),
*"Analogues of semirecursive sets and effective reducibilities to the study of NP complexity"*,
*Information and Control* **52**(1):36–51 (`doi:10.1016/s0019-9958(82)80084-3`):

1. **Binary Words, Self-Delimiting Pairing, Word Lists, Base-2 & Bitwise/Oracle Order:**
   - `Word`, `Lang`, `compLang`, `emptyOracle`, `wordToBool`/`boolToWord`,
     `unary`/`parseUnary`, `pairWord`/`unpairWord`/`fstWord`/`sndWord`,
     `encodeWordList`/`decodeWordList`, bijective base-2 `succWord`/`wordToNat`/`natToWord`,
     `lexLe`, `BitwiseLe`, and pointwise oracle inclusion `OracleLe`.
2. **Concrete Clocked Oracle Word Machine (`OracleProg`) & Parametric Inlining:**
   - `UnaryOp`, `BinOp`, `OracleProg`, Gödel coding `encodeProg`/`decodeProg`,
     step-counted evaluator `evalProg`/`evalLoop`, operational step/query/length invariants,
     queried-set oracle extensionality, oracle-freeness, scope-closedness, indexed loop bounds
     (`evalLoop_bound_idx`), and parametric syntactic oracle inlining (`inlineOracleAt`).
3. **Concrete Complexity Classes (`PolyFn`, `InP`, `InNP`, `InCoNP`, `InE`, `IsPSelective`):**
   - Monotone `polyBound`/`expBound` arithmetic, full `PolyFn` combinator library including
     indexed bit-loops (`polyFn_loopFold_idx`), indexed word-list folds (`polyFn_wordList_fold_idx`),
     polynomial padding/budget builders, list predicates/reversals/maps, `polyFn_simProg`, and
     baseline class closures (`inP_compl`, `inP_subset_inNP`, `inP_subset_inCoNP`,
     `inP_subset_inE`, `inE_compl`).
-/

set_option autoImplicit false

namespace PNP.Sel82

/-! ## Section 1: Binary Words, Pairing, Word Lists, Base-2 & Lexicographic Order -/

/-- Binary string over `{false, true}`. -/
abbrev Word := List Bool

/-- Decision language (or oracle) over binary strings. -/
abbrev Lang := Word → Bool

/-- Empty constant-`false` oracle. -/
def emptyOracle : Lang := fun _ => false

/-- Pointwise Boolean complement of a decision language. -/
def compLang (A : Lang) : Lang := fun x => !A x

/-- Double complement of a language is the original language. -/
@[simp] theorem compLang_compLang (A : Lang) : compLang (compLang A) = A := by
  funext x; simp [compLang]

/-- Interpret the leading bit of a word as a Boolean (`true :: _` is `true`, otherwise `false`). -/
def wordToBool : Word → Bool
  | true :: _ => true
  | _ => false

/-- Encode a Boolean as a 1-bit word. -/
def boolToWord (b : Bool) : Word := [b]

/-- `wordToBool` inverts `boolToWord`. -/
@[simp] theorem wordToBool_boolToWord (b : Bool) : wordToBool (boolToWord b) = b := by
  cases b <;> rfl

/-- `wordToBool [b] = b`. -/
@[simp] theorem wordToBool_singleton (b : Bool) : wordToBool [b] = b := by
  cases b <;> rfl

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
          simp only [parseUnary, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩; rfl
      | true =>
          simp only [parseUnary, Option.map_eq_some_iff] at h
          rcases h with ⟨⟨m, r⟩, hm, hpair⟩
          rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          simpa [unary, List.replicate_succ] using congrArg (List.cons true) (ih hm)

/-- Self-delimiting pairing of two binary words: `unary x.length ++ x ++ y`. -/
def pairWord (x y : Word) : Word := unary x.length ++ x ++ y

/-- Exact bit length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + y.length + 1 := by
  simp [pairWord]; omega

/-- `pairWord x y` is never empty. -/
@[simp] theorem pairWord_ne_nil (x y : Word) : pairWord x y ≠ [] := by
  intro h; have hl := congrArg List.length h; simp at hl

/-- Inverse of `pairWord`, returning `none` on malformed inputs. -/
def unpairWord (xs : Word) : Option (Word × Word) :=
  match parseUnary xs with
  | none => none
  | some (n, rest) =>
      if n ≤ rest.length then some (rest.take n, rest.drop n) else none

/-- `unpairWord` inverts `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) := by
  unfold unpairWord pairWord
  rw [List.append_assoc, parseUnary_append]
  simp

/-- Soundness of `unpairWord`: any parsed word equals `pairWord x y`. -/
theorem unpairWord_sound {xs x y : Word} (h : unpairWord xs = some (x, y)) :
    xs = pairWord x y := by
  unfold unpairWord at h
  cases hp : parseUnary xs with
  | none => simp [hp] at h
  | some r =>
      rcases r with ⟨n, rest⟩
      simp only [hp] at h
      split_ifs at h with hle
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      have hlen : (rest.take n).length = n := by simp [List.length_take, hle]
      rw [parseUnary_sound hp, pairWord, hlen, List.append_assoc, List.take_append_drop]

/-- Injectivity of `pairWord`. -/
theorem pairWord_inj {x₁ y₁ x₂ y₂ : Word} (h : pairWord x₁ y₁ = pairWord x₂ y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  simpa using congrArg unpairWord h

/-- Total first projection of a paired word (`[]` on malformed inputs). -/
def fstWord (xs : Word) : Word :=
  match unpairWord xs with | some (x, _) => x | none => []

/-- Total second projection of a paired word (`[]` on malformed inputs). -/
def sndWord (xs : Word) : Word :=
  match unpairWord xs with | some (_, y) => y | none => []

/-- `fstWord` recovers the first component of `pairWord`. -/
@[simp] theorem fstWord_pairWord (x y : Word) : fstWord (pairWord x y) = x := by
  simp [fstWord]

/-- `sndWord` recovers the second component of `pairWord`. -/
@[simp] theorem sndWord_pairWord (x y : Word) : sndWord (pairWord x y) = y := by
  simp [sndWord]

/-- `fstWord` never increases word length. -/
theorem fstWord_length_le (xs : Word) : (fstWord xs).length ≤ xs.length := by
  unfold fstWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- `sndWord` never increases word length. -/
theorem sndWord_length_le (xs : Word) : (sndWord xs).length ≤ xs.length := by
  unfold sndWord
  cases hu : unpairWord xs with
  | none => simp
  | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega

/-- Encode a finite list of binary words as nested `pairWord` cells terminated by `[]`. -/
def encodeWordList : List Word → Word
  | [] => []
  | w :: ws => pairWord w (encodeWordList ws)

/-- `encodeWordList [] = []`. -/
@[simp] theorem encodeWordList_nil : encodeWordList [] = [] := rfl

/-- `encodeWordList (w :: ws) = pairWord w (encodeWordList ws)`. -/
@[simp] theorem encodeWordList_cons (w : Word) (ws : List Word) :
    encodeWordList (w :: ws) = pairWord w (encodeWordList ws) := rfl

/-- Nonempty word lists have nonempty encodings. -/
@[simp] theorem encodeWordList_ne_nil {w : Word} {ws : List Word} :
    encodeWordList (w :: ws) ≠ [] := by
  simp [encodeWordList]

/-- Length of `ws` is bounded by the bit length of `encodeWordList ws`. -/
theorem list_length_le_encodeWordList (ws : List Word) :
    ws.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp
  | cons w ws ih => simp [encodeWordList]; omega

/-- Every entry `w ∈ ws` has length strictly bounded by `(encodeWordList ws).length`. -/
theorem mem_length_le_encodeWordList {ws : List Word} {w : Word} (hw : w ∈ ws) :
    w.length ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => cases hw
  | cons u us ih =>
      simp only [List.mem_cons] at hw
      rcases hw with rfl | hmem
      · simp [encodeWordList]; omega
      · have := ih hmem; simp [encodeWordList]; omega

/-- Total bit length of `encodeWordList ws` when every entry has length `≤ M`. -/
theorem encodeWordList_length_le (ws : List Word) (M : Nat)
    (hM : ∀ w ∈ ws, w.length ≤ M) :
    (encodeWordList ws).length ≤ ws.length * (2 * M + 1) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
      have hw : w.length ≤ M := hM w (by simp)
      have hws := ih (fun u hu => hM u (by simp [hu]))
      simp only [encodeWordList_cons, pairWord_length, List.length_cons]
      nlinarith

/-- Fuel-bounded decoder inverting `encodeWordList`. -/
def decodeWordListAux : Nat → Word → List Word
  | 0, _ => []
  | fuel + 1, xs =>
      match unpairWord xs with
      | none => []
      | some (w, rest) => w :: decodeWordListAux fuel rest

/-- Canonical total decoder for `encodeWordList`. -/
def decodeWordList (xs : Word) : List Word :=
  decodeWordListAux xs.length xs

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

/-- Injectivity of `encodeWordList`. -/
theorem encodeWordList_inj {ws₁ ws₂ : List Word}
    (h : encodeWordList ws₁ = encodeWordList ws₂) : ws₁ = ws₂ := by
  simpa using congrArg decodeWordList h

/-- Bijective base-2 successor on binary words. -/
def succWord : Word → Word
  | [] => [false]
  | false :: bs => true :: bs
  | true :: bs => false :: succWord bs

/-- `succWord` increases word length by at most `1`. -/
theorem succWord_length_le (w : Word) : (succWord w).length ≤ w.length + 1 := by
  induction w with
  | nil => simp [succWord]
  | cons b bs ih => cases b <;> (simp [succWord]; try omega)

/-- Bijective base-2 value of a binary word (`[] ↦ 0`, `false :: bs ↦ 2 * v + 1`,
`true :: bs ↦ 2 * v + 2`). -/
def wordToNat : Word → Nat
  | [] => 0
  | false :: bs => 2 * wordToNat bs + 1
  | true :: bs => 2 * wordToNat bs + 2

/-- Inverse of `wordToNat` mapping `Nat` bijectively to `Word`. -/
def natToWord : Nat → Word
  | 0 => []
  | n + 1 => (n % 2 == 1) :: natToWord (n / 2)

/-- `wordToNat (succWord w) = wordToNat w + 1`. -/
@[simp] theorem wordToNat_succWord (w : Word) : wordToNat (succWord w) = wordToNat w + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih => cases b <;> (simp [succWord, wordToNat, ih]; try omega)

/-- Round-trip: `wordToNat (natToWord n) = n`. -/
@[simp] theorem wordToNat_natToWord (n : Nat) : wordToNat (natToWord n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToWord, wordToNat]
      | succ k =>
          rw [natToWord]
          have hih := ih (k / 2) (by omega)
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
          have h2 : (2 * wordToNat bs) / 2 = wordToNat bs := by omega
          simp [h1, h2, ih]
      | true =>
          have hstep : 2 * wordToNat bs + 2 = (2 * wordToNat bs + 1) + 1 := by omega
          simp only [wordToNat, hstep, natToWord]
          have h1 : (2 * wordToNat bs + 1) % 2 = 1 := by omega
          have h2 : (2 * wordToNat bs + 1) / 2 = wordToNat bs := by omega
          simp [h1, h2, ih]

/-- `natToWord (n + 1) = succWord (natToWord n)`. -/
theorem natToWord_succ (n : Nat) : natToWord (n + 1) = succWord (natToWord n) := by
  have h1 : wordToNat (succWord (natToWord n)) = n + 1 := by simp
  rw [← h1, natToWord_wordToNat]

/-- Length of `natToWord n` is at most `n`. -/
theorem natToWord_length_le (n : Nat) : (natToWord n).length ≤ n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
      cases n with
      | zero => simp [natToWord]
      | succ k =>
          rw [natToWord]
          have hih := ih (k / 2) (by omega)
          simp; omega

/-- `wordToNat (List.replicate m false) = 2 ^ m - 1`. -/
theorem wordToNat_replicate_false (m : Nat) :
    wordToNat (List.replicate m false) = 2 ^ m - 1 := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [List.replicate_succ, wordToNat, ih, Nat.pow_succ]
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
      omega

/-- `wordToNat (succWord (List.replicate m false)) = 2 ^ m`. -/
theorem wordToNat_succ_replicate_false (m : Nat) :
    wordToNat (succWord (List.replicate m false)) = 2 ^ m := by
  rw [wordToNat_succWord, wordToNat_replicate_false]
  have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by omega)
  omega

/-- Standard prefix-first lexicographic order `u ≤_lex v` on binary words (`false < true`,
shorter prefix precedes longer extension). -/
def lexLe : Word → Word → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then lexLe as bs else !a

/-- Reflexivity of `lexLe`. -/
@[simp] theorem lexLe_refl : ∀ w : Word, lexLe w w = true
  | [] => rfl
  | a :: as => by simp [lexLe, lexLe_refl as]

/-- Pointwise Boolean ordering on equal-length bit vectors (`false ≤ true`). -/
def BitwiseLe (v₁ v₂ : List Bool) : Prop :=
  List.Forall₂ (fun a b => a = true → b = true) v₁ v₂

/-- Reflexivity of `BitwiseLe`. -/
theorem bitwiseLe_refl (v : List Bool) : BitwiseLe v v := by
  induction v with
  | nil => exact List.Forall₂.nil
  | cons _ _ ih => exact List.Forall₂.cons (fun h => h) ih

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
    v₁.length = v₂.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]

/-- `BitwiseLe` is preserved by `List.take`. -/
theorem bitwiseLe_take {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) (k : Nat) :
    BitwiseLe (v₁.take k) (v₂.take k) := by
  induction h generalizing k with
  | nil => simp [BitwiseLe]
  | cons hab _ ih =>
      cases k with
      | zero => simp [BitwiseLe]
      | succ k => exact List.Forall₂.cons hab (ih k)

/-- `BitwiseLe` is preserved by `List.drop`. -/
theorem bitwiseLe_drop {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂) (k : Nat) :
    BitwiseLe (v₁.drop k) (v₂.drop k) := by
  induction h generalizing k with
  | nil => simp [BitwiseLe]
  | cons hab htl ih =>
      cases k with
      | zero => exact List.Forall₂.cons hab htl
      | succ k => exact ih k

/-- `BitwiseLe` is preserved by `List.all id`. -/
theorem bitwiseLe_all {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂)
    (hall : v₁.all id = true) : v₂.all id = true := by
  induction h with
  | nil => rfl
  | cons hab _ ih =>
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hall ⊢
      exact ⟨hab hall.1, ih hall.2⟩

/-- `BitwiseLe` is preserved by `List.any id`. -/
theorem bitwiseLe_any {v₁ v₂ : List Bool} (h : BitwiseLe v₁ v₂)
    (hany : v₁.any id = true) : v₂.any id = true := by
  induction h with
  | nil => simp at hany
  | cons hab _ ih =>
      simp only [List.any_cons, id_eq, Bool.or_eq_true] at hany ⊢
      rcases hany with h1 | h2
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

/-- Pointwise oracle inclusion `O₁ ⊆ O₂`. -/
def OracleLe (O₁ O₂ : Lang) : Prop :=
  ∀ q : Word, O₁ q = true → O₂ q = true

/-- Reflexivity of `OracleLe`. -/
theorem oracleLe_refl (O : Lang) : OracleLe O O := fun _ h => h

/-- Transitivity of `OracleLe`. -/
theorem oracleLe_trans {O₁ O₂ O₃ : Lang}
    (h₁ : OracleLe O₁ O₂) (h₂ : OracleLe O₂ O₃) : OracleLe O₁ O₃ :=
  fun q hq => h₂ q (h₁ q hq)

/-! ## Section 2: Concrete Step-Counted Oracle Word Machine (`OracleProg`) -/

/-- Unary primitive bit-word operations of `OracleProg`. -/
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
  | tailW => cases v with | nil => simp [evalUnaryOp] | cons _ _ => simp [evalUnaryOp]; omega
  | isNil => simp [evalUnaryOp]
  | fstW => have := fstWord_length_le v; simp [evalUnaryOp]; omega
  | sndW => have := sndWord_length_le v; simp [evalUnaryOp]; omega
  | revW => simp [evalUnaryOp]
  | succW => exact succWord_length_le v

/-- Binary primitive bit-word operations of `OracleProg`. -/
inductive BinOp : Type where
  | eqWord
  | appendW
  | pairW
  | lexLeW
  deriving DecidableEq, Repr

/-- Semantics of binary primitives on binary words. -/
def evalBinOp : BinOp → Word → Word → Word
  | .eqWord, v₁, v₂ => [v₁ == v₂]
  | .appendW, v₁, v₂ => v₁ ++ v₂
  | .pairW, v₁, v₂ => pairWord v₁ v₂
  | .lexLeW, v₁, v₂ => [lexLe v₁ v₂]

/-- Explicit bit-write step cost of binary primitives beyond dispatch. -/
def binOpCost : BinOp → Word → Word → Nat
  | .eqWord, v₁, v₂ => v₁.length + v₂.length
  | .appendW, v₁, v₂ => v₁.length + v₂.length
  | .pairW, v₁, v₂ => 2 * v₁.length + v₂.length
  | .lexLeW, v₁, v₂ => v₁.length + v₂.length

/-- Output length of any binary primitive is at most `binOpCost op v₁ v₂ + 1`. -/
theorem evalBinOp_length_le (op : BinOp) (v₁ v₂ : Word) :
    (evalBinOp op v₁ v₂).length ≤ binOpCost op v₁ v₂ + 1 := by
  cases op <;> simp [evalBinOp, binOpCost]

/-- Concrete finite syntactic oracle word-machine program over binary strings.
Every instruction carries explicit bit-level step cost in `evalProg`, `oracleQuery` logs every
queried word, and `simProg` performs step-charged simulation of an encoded program against an
explicit finite oracle table. -/
inductive OracleProg : Type where
  | var (idx : Nat)
  | const (w : Word)
  | unary (op : UnaryOp) (e : OracleProg)
  | binary (op : BinOp) (e₁ e₂ : OracleProg)
  | ite (c t f : OracleProg)
  | letE (v body : OracleProg)
  | loopBits (xs init step : OracleProg)
  | oracleQuery (q : OracleProg)
  | simProg (codeE argE tblE budE : OracleProg)
  deriving DecidableEq, Repr

/-- Shorthand for prepending a bit `b`. -/
abbrev OracleProg.consBit (b : Bool) (e : OracleProg) : OracleProg := .unary (.consBit b) e
/-- Shorthand for reading the leading bit. -/
abbrev OracleProg.headBit (e : OracleProg) : OracleProg := .unary .headBit e
/-- Shorthand for dropping the leading bit. -/
abbrev OracleProg.tailW (e : OracleProg) : OracleProg := .unary .tailW e
/-- Shorthand for emptiness test. -/
abbrev OracleProg.isNil (e : OracleProg) : OracleProg := .unary .isNil e
/-- Shorthand for `fstWord`. -/
abbrev OracleProg.fstE (e : OracleProg) : OracleProg := .unary .fstW e
/-- Shorthand for `sndWord`. -/
abbrev OracleProg.sndE (e : OracleProg) : OracleProg := .unary .sndW e
/-- Shorthand for word reversal. -/
abbrev OracleProg.revE (e : OracleProg) : OracleProg := .unary .revW e
/-- Shorthand for bijective base-2 successor. -/
abbrev OracleProg.succE (e : OracleProg) : OracleProg := .unary .succW e
/-- Shorthand for word equality test. -/
abbrev OracleProg.eqWord (e₁ e₂ : OracleProg) : OracleProg := .binary .eqWord e₁ e₂
/-- Shorthand for word concatenation. -/
abbrev OracleProg.appendE (e₁ e₂ : OracleProg) : OracleProg := .binary .appendW e₁ e₂
/-- Shorthand for self-delimiting word pairing. -/
abbrev OracleProg.pairE (e₁ e₂ : OracleProg) : OracleProg := .binary .pairW e₁ e₂
/-- Shorthand for lexicographic comparison `lexLe`. -/
abbrev OracleProg.lexLeE (e₁ e₂ : OracleProg) : OracleProg := .binary .lexLeW e₁ e₂

/-- Check syntactically that a program contains no `oracleQuery` instructions. -/
def oracleFree : OracleProg → Bool
  | .var _ => true
  | .const _ => true
  | .unary _ e => oracleFree e
  | .binary _ e₁ e₂ => oracleFree e₁ && oracleFree e₂
  | .ite c t f => oracleFree c && oracleFree t && oracleFree f
  | .letE v body => oracleFree v && oracleFree body
  | .loopBits xs init step => oracleFree xs && oracleFree init && oracleFree step
  | .oracleQuery _ => false
  | .simProg c a t b => oracleFree c && oracleFree a && oracleFree t && oracleFree b

/-- Check syntactically that every free variable index in `p` is strictly below `depth`. -/
def closedAt (depth : Nat) : OracleProg → Bool
  | .var i => decide (i < depth)
  | .const _ => true
  | .unary _ e => closedAt depth e
  | .binary _ e₁ e₂ => closedAt depth e₁ && closedAt depth e₂
  | .ite c t f => closedAt depth c && closedAt depth t && closedAt depth f
  | .letE v body => closedAt depth v && closedAt (depth + 1) body
  | .loopBits xs init step =>
      closedAt depth xs && closedAt depth init && closedAt (depth + 2) step
  | .oracleQuery q => closedAt depth q
  | .simProg c a t b =>
      closedAt depth c && closedAt depth a && closedAt depth t && closedAt depth b

/-- `closedAt` is monotone in the environment depth. -/
theorem closedAt_mono {d₁ d₂ : Nat} (h : d₁ ≤ d₂) (p : OracleProg) :
    closedAt d₁ p = true → closedAt d₂ p = true := by
  induction p generalizing d₁ d₂ with
  | var i => intro hi; simp only [closedAt, decide_eq_true_eq] at hi ⊢; omega
  | const _ => intro _; rfl
  | unary _ _ ih => exact ih h
  | binary _ _ _ ih₁ ih₂ =>
      intro hb; simp only [closedAt, Bool.and_eq_true] at hb ⊢
      exact ⟨ih₁ h hb.1, ih₂ h hb.2⟩
  | ite _ _ _ ihc iht ihf =>
      intro hb; simp only [closedAt, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨ihc h hb.1.1, iht h hb.1.2⟩, ihf h hb.2⟩
  | letE _ _ ihv ihb =>
      intro hb; simp only [closedAt, Bool.and_eq_true] at hb ⊢
      exact ⟨ihv h hb.1, ihb (by omega) hb.2⟩
  | loopBits _ _ _ ihx ihi ihs =>
      intro hb; simp only [closedAt, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨ihx h hb.1.1, ihi h hb.1.2⟩, ihs (by omega) hb.2⟩
  | oracleQuery _ ih => exact ih h
  | simProg _ _ _ _ ihc iha iht ihb =>
      intro hb; simp only [closedAt, Bool.and_eq_true] at hb ⊢
      exact ⟨⟨⟨ihc h hb.1.1.1, iha h hb.1.1.2⟩, iht h hb.1.2⟩, ihb h hb.2⟩

/-- Encode a `UnaryOp` as a natural number tag. -/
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

/-- Decode a natural number tag back to a `UnaryOp`. -/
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

/-- Round-trip for `UnaryOp` coding. -/
@[simp] theorem decodeUnaryOp_encodeUnaryOp (op : UnaryOp) :
    decodeUnaryOp (encodeUnaryOp op) = op := by
  cases op with | consBit b => cases b <;> rfl | _ => rfl

/-- Encode a `BinOp` as a natural number tag. -/
def encodeBinOp : BinOp → Nat
  | .eqWord => 0
  | .appendW => 1
  | .pairW => 2
  | .lexLeW => 3

/-- Decode a natural number tag back to a `BinOp`. -/
def decodeBinOp : Nat → BinOp
  | 0 => .eqWord
  | 1 => .appendW
  | 2 => .pairW
  | _ => .lexLeW

/-- Round-trip for `BinOp` coding. -/
@[simp] theorem decodeBinOp_encodeBinOp (op : BinOp) :
    decodeBinOp (encodeBinOp op) = op := by
  cases op <;> rfl

/-- Structural AST depth of an `OracleProg`. -/
def progDepth : OracleProg → Nat
  | .var _ => 1
  | .const _ => 1
  | .unary _ e => progDepth e + 1
  | .binary _ e₁ e₂ => max (progDepth e₁) (progDepth e₂) + 1
  | .ite c t f => max (progDepth c) (max (progDepth t) (progDepth f)) + 1
  | .letE v b => max (progDepth v) (progDepth b) + 1
  | .loopBits xs init step => max (progDepth xs) (max (progDepth init) (progDepth step)) + 1
  | .oracleQuery q => progDepth q + 1
  | .simProg c a t b =>
      max (progDepth c) (max (progDepth a) (max (progDepth t) (progDepth b))) + 1

/-- Canonical self-delimiting binary Gödel encoding of `OracleProg`. -/
def encodeProg : OracleProg → Word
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
  | .oracleQuery q => pairWord (natToWord 7) (encodeProg q)
  | .simProg c a t b =>
      pairWord (natToWord 8)
        (pairWord (encodeProg c)
          (pairWord (encodeProg a) (pairWord (encodeProg t) (encodeProg b))))

/-- Every program's structural depth is at most the bit length of `encodeProg p`. -/
theorem progDepth_le_encodeProg_length (p : OracleProg) : progDepth p ≤ (encodeProg p).length := by
  induction p with
  | var _ | const _ => simp [progDepth, encodeProg]
  | unary _ _ ih => simp [progDepth, encodeProg]; omega
  | binary _ _ _ ih₁ ih₂ => simp [progDepth, encodeProg]; omega
  | ite _ _ _ ihc iht ihf => simp [progDepth, encodeProg]; omega
  | letE _ _ ihv ihb => simp [progDepth, encodeProg]; omega
  | loopBits _ _ _ ihx ihi ihs => simp [progDepth, encodeProg]; omega
  | oracleQuery _ ih => simp [progDepth, encodeProg]; omega
  | simProg _ _ _ _ ihc iha iht ihb => simp [progDepth, encodeProg]; omega

/-- Fuel-bounded decoder inverting `encodeProg`. -/
def decodeProgAux : Nat → Word → OracleProg
  | 0, _ => .const []
  | fuel + 1, w =>
      match unpairWord w with
      | none => .const []
      | some (tagW, body) =>
          match wordToNat tagW with
          | 0 => .var (wordToNat body)
          | 1 => .const body
          | 2 => match unpairWord body with
              | some (opW, eW) => .unary (decodeUnaryOp (wordToNat opW)) (decodeProgAux fuel eW)
              | none => .const []
          | 3 => match unpairWord body with
              | some (opW, rest) => match unpairWord rest with
                  | some (e₁W, e₂W) =>
                      .binary (decodeBinOp (wordToNat opW))
                        (decodeProgAux fuel e₁W) (decodeProgAux fuel e₂W)
                  | none => .const []
              | none => .const []
          | 4 => match unpairWord body with
              | some (cW, rest) => match unpairWord rest with
                  | some (tW, fW) =>
                      .ite (decodeProgAux fuel cW) (decodeProgAux fuel tW) (decodeProgAux fuel fW)
                  | none => .const []
              | none => .const []
          | 5 => match unpairWord body with
              | some (vW, bW) => .letE (decodeProgAux fuel vW) (decodeProgAux fuel bW)
              | none => .const []
          | 6 => match unpairWord body with
              | some (xW, rest) => match unpairWord rest with
                  | some (iW, sW) =>
                      .loopBits (decodeProgAux fuel xW)
                        (decodeProgAux fuel iW) (decodeProgAux fuel sW)
                  | none => .const []
              | none => .const []
          | 7 => .oracleQuery (decodeProgAux fuel body)
          | 8 => match unpairWord body with
              | some (cW, r1) => match unpairWord r1 with
                  | some (aW, r2) => match unpairWord r2 with
                      | some (tW, bW) =>
                          .simProg (decodeProgAux fuel cW) (decodeProgAux fuel aW)
                            (decodeProgAux fuel tW) (decodeProgAux fuel bW)
                      | none => .const []
                  | none => .const []
              | none => .const []
          | _ => .const []

/-- Canonical total decoder inverting `encodeProg`. -/
def decodeProg (w : Word) : OracleProg := decodeProgAux w.length w

private theorem decodeProgAux_encodeProg :
    ∀ (p : OracleProg) (fuel : Nat), progDepth p ≤ fuel →
      decodeProgAux fuel (encodeProg p) = p := by
  intro p; induction p with
  | var _ | const _ =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ _ => simp [encodeProg, decodeProgAux]
  | unary _ _ ih =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f => simp [encodeProg, decodeProgAux, ih f (by simp [progDepth] at hf; omega)]
  | binary _ _ _ ih₁ ih₂ =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
          simp [encodeProg, decodeProgAux,
            ih₁ f (by simp [progDepth] at hf; omega), ih₂ f (by simp [progDepth] at hf; omega)]
  | ite _ _ _ ihc iht ihf =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
          simp [encodeProg, decodeProgAux, ihc f (by simp [progDepth] at hf; omega),
            iht f (by simp [progDepth] at hf; omega), ihf f (by simp [progDepth] at hf; omega)]
  | letE _ _ ihv ihb =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
          simp [encodeProg, decodeProgAux,
            ihv f (by simp [progDepth] at hf; omega), ihb f (by simp [progDepth] at hf; omega)]
  | loopBits _ _ _ ihx ihi ihs =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
          simp [encodeProg, decodeProgAux, ihx f (by simp [progDepth] at hf; omega),
            ihi f (by simp [progDepth] at hf; omega), ihs f (by simp [progDepth] at hf; omega)]
  | oracleQuery _ ih =>
      intro fuel hf; cases fuel with
      | zero => simp [progDepth] at hf
      | succ f => simp [encodeProg, decodeProgAux, ih f (by simp [progDepth] at hf; omega)]
  | simProg _ _ _ _ ihc iha iht ihb =>
      intro fuel hf; cases fuel with | zero => simp [progDepth] at hf | succ f =>
          simp [encodeProg, decodeProgAux,
            ihc f (by simp [progDepth] at hf; omega), iha f (by simp [progDepth] at hf; omega),
            iht f (by simp [progDepth] at hf; omega), ihb f (by simp [progDepth] at hf; omega)]

/-- Exact Gödel-numbering round-trip: `decodeProg (encodeProg p) = p`. -/
@[simp] theorem decodeProg_encodeProg (p : OracleProg) : decodeProg (encodeProg p) = p :=
  decodeProgAux_encodeProg p _ (progDepth_le_encodeProg_length p)

/-- Maximum bit length of words currently bound in an environment. -/
def envMaxLen (env : List Word) : Nat := env.foldl (fun m w => max m w.length) 0

private theorem envMaxLen_foldl_eq (env : List Word) (init : Nat) :
    env.foldl (fun m w => max m w.length) init = max init (envMaxLen env) := by
  induction env generalizing init with
  | nil => simp [envMaxLen]
  | cons w ws ih =>
      simp only [envMaxLen, List.foldl_cons, Nat.zero_max]
      rw [ih (max init w.length), ih w.length, Nat.max_assoc]

/-- `envMaxLen [] = 0`. -/
@[simp] theorem envMaxLen_nil : envMaxLen [] = 0 := rfl

/-- `envMaxLen (w :: env) = max w.length (envMaxLen env)`. -/
@[simp] theorem envMaxLen_cons (w : Word) (env : List Word) :
    envMaxLen (w :: env) = max w.length (envMaxLen env) := by
  unfold envMaxLen; rw [List.foldl_cons, Nat.zero_max, envMaxLen_foldl_eq]; rfl

/-- Every variable lookup `env.getD i []` has length `≤ envMaxLen env`. -/
theorem getD_length_le_envMaxLen (env : List Word) (i : Nat) :
    (env.getD i []).length ≤ envMaxLen env := by
  induction env generalizing i with
  | nil => simp
  | cons w ws ih =>
      cases i with
      | zero => simp
      | succ i => rw [envMaxLen_cons]; exact le_trans (ih i) (Nat.le_max_right _ _)

/-- Finite-table oracle decoded from an encoded word list. -/
def tableOracle (tblW : Word) : Lang :=
  fun q => (decodeWordList tblW).any (· == q)

mutual
/-- Concrete fuel-indexed step-counted oracle word-machine evaluator.
Returns `some (outputWord, stepsUsed, queriedWords)` or `none` on fuel exhaustion. -/
def evalProg (A : Lang) (p : OracleProg) (env : List Word) :
    Nat → Option (Word × Nat × List Word)
  | 0 => none
  | fuel + 1 =>
      match p with
      | .var i => some (env.getD i [], 1, [])
      | .const w =>
          if w.length + 1 ≤ fuel + 1 then some (w, w.length + 1, []) else none
      | .unary op e =>
          match evalProg A e env fuel with
          | none => none
          | some (v, s, qs) =>
              let sTot := s + unaryOpCost op v + 1
              if sTot ≤ fuel + 1 then some (evalUnaryOp op v, sTot, qs) else none
      | .binary op e₁ e₂ =>
          match evalProg A e₁ env fuel with
          | none => none
          | some (v₁, s₁, qs₁) =>
              match evalProg A e₂ env (fuel - s₁) with
              | none => none
              | some (v₂, s₂, qs₂) =>
                  let sTot := s₁ + s₂ + binOpCost op v₁ v₂ + 1
                  if sTot ≤ fuel + 1 then
                    some (evalBinOp op v₁ v₂, sTot, qs₁ ++ qs₂)
                  else none
      | .ite c t f =>
          match evalProg A c env fuel with
          | none => none
          | some (vc, sc, qsc) =>
              let br := if wordToBool vc then t else f
              match evalProg A br env (fuel - sc) with
              | none => none
              | some (vb, sb, qsb) =>
                  let sTot := sc + sb + 1
                  if sTot ≤ fuel + 1 then some (vb, sTot, qsc ++ qsb) else none
      | .letE v body =>
          match evalProg A v env fuel with
          | none => none
          | some (vv, sv, qsv) =>
              match evalProg A body (vv :: env) (fuel - sv) with
              | none => none
              | some (vb, sb, qsb) =>
                  let sTot := sv + sb + 1
                  if sTot ≤ fuel + 1 then some (vb, sTot, qsv ++ qsb) else none
      | .loopBits xs init step =>
          match evalProg A xs env fuel with
          | none => none
          | some (vxs, sxs, qsxs) =>
              match evalProg A init env (fuel - sxs) with
              | none => none
              | some (vinit, sinit, qsinit) =>
                  match evalLoop A step env vxs vinit (fuel - sxs - sinit) with
                  | none => none
                  | some (vres, sloop, qsloop) =>
                      let sTot := sxs + sinit + sloop + 1
                      if sTot ≤ fuel + 1 then
                        some (vres, sTot, qsxs ++ qsinit ++ qsloop)
                      else none
      | .oracleQuery q =>
          match evalProg A q env fuel with
          | none => none
          | some (vq, sq, qsq) =>
              let sTot := sq + 1
              if sTot ≤ fuel + 1 then some ([A vq], sTot, qsq ++ [vq]) else none
      | .simProg codeE argE tblE budE =>
          match evalProg A codeE env fuel with
          | none => none
          | some (codeW, s₁, qs₁) =>
              match evalProg A argE env (fuel - s₁) with
              | none => none
              | some (argW, s₂, qs₂) =>
                  match evalProg A tblE env (fuel - s₁ - s₂) with
                  | none => none
                  | some (tblW, s₃, qs₃) =>
                      match evalProg A budE env (fuel - s₁ - s₂ - s₃) with
                      | none => none
                      | some (budW, s₄, qs₄) =>
                          let sPre := s₁ + s₂ + s₃ + s₄
                          let bud := wordToNat budW
                          let ovh := codeW.length + tblW.length + 5
                          let rem := fuel - sPre
                          let costSim := bud + ovh + bud * (tblW.length + 1)
                          if _ : costSim ≤ rem then
                            let qAll := qs₁ ++ qs₂ ++ qs₃ ++ qs₄
                            let sTot := sPre + costSim + 1
                            if sTot ≤ fuel + 1 then
                              let resW := match evalProg (tableOracle tblW) (decodeProg codeW)
                                  [argW] bud with
                                | some (out, _, _) => pairWord [true] out
                                | none => pairWord [false] []
                              some (resW, sTot, qAll)
                            else none
                          else none
termination_by fuel => fuel
decreasing_by all_goals (simp_wf; try omega)

/-- Bit-indexed loop helper for `OracleProg.loopBits`. -/
def evalLoop (A : Lang) (step : OracleProg) (env : List Word) :
    Word → Word → Nat → Option (Word × Nat × List Word)
  | [], _, 0 => none
  | [], acc, _ + 1 => some (acc, 1, [])
  | _ :: _, _, 0 => none
  | b :: bs, acc, fuel + 1 =>
      match evalProg A step ([b] :: acc :: env) fuel with
      | none => none
      | some (acc', s₁, qs₁) =>
          match evalLoop A step env bs acc' (fuel - s₁) with
          | none => none
          | some (res, s₂, qs₂) =>
              let sTot := s₁ + s₂ + 1
              if sTot ≤ fuel + 1 then some (res, sTot, qs₁ ++ qs₂) else none
termination_by _ _ fuel => fuel
decreasing_by all_goals (simp_wf; try omega)
end

private theorem evalProg_and_loop_invariants :
    ∀ (fuel : Nat),
      (∀ (A : Lang) (p : OracleProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        evalProg A p env fuel = some (out, s, qs) →
          s ≤ fuel ∧ qs.length ≤ s ∧ out.length ≤ envMaxLen env + s ∧
          (∀ q ∈ qs, q.length ≤ envMaxLen env + s) ∧
          (∀ f₂, fuel ≤ f₂ → evalProg A p env f₂ = some (out, s, qs))) ∧
      (∀ (A : Lang) (step : OracleProg) (env : List Word) (xs acc out : Word) (s : Nat) (qs : List Word),
        evalLoop A step env xs acc fuel = some (out, s, qs) →
          s ≤ fuel ∧ qs.length ≤ s ∧ out.length ≤ max acc.length (envMaxLen env) + s ∧
          (∀ q ∈ qs, q.length ≤ max acc.length (envMaxLen env) + s) ∧
          (∀ f₂, fuel ≤ f₂ → evalLoop A step env xs acc f₂ = some (out, s, qs))) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      constructor
      · intro A p env out s qs hev
        cases fuel with | zero => simp [evalProg] at hev | succ f =>
            cases p with
            | var i =>
                simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨by omega, by simp, ?_, by simp, fun f₂ hf₂ => ?_⟩
                · have := getD_length_le_envMaxLen env i; omega
                · cases f₂ with | zero => omega | succ _ => simp [evalProg]
            | const w =>
                simp only [evalProg] at hev
                split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨hle, by simp, by omega, by simp, fun f₂ hf₂ => ?_⟩
                cases f₂ with | zero => omega | succ g =>
                  simp only [evalProg, show w.length + 1 ≤ g + 1 by omega, ↓reduceIte]
            | unary op e =>
                simp only [evalProg] at hev
                cases h1 : evalProg A e env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v, sv, qsv⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨hs1, hq1, hl1, hql1, hm1⟩ := (ih f (by omega)).1 A e env v sv qsv h1
                    have hu := evalUnaryOp_length_le op v
                    refine ⟨hle, by omega, by omega,
                      fun q hq => by have := hql1 q hq; omega, fun f₂ hf₂ => ?_⟩
                    cases f₂ with | zero => omega | succ g =>
                        simp only [evalProg, hm1 g (by omega),
                          show sv + unaryOpCost op v + 1 ≤ g + 1 by omega, ↓reduceIte]
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev
                cases h1 : evalProg A e₁ env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg A e₂ env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, hq1, _, hql1, hm1⟩ := (ih f (by omega)).1 A e₁ env v₁ s₁ qs₁ h1
                        obtain ⟨hs2, hq2, _, hql2, hm2⟩ :=
                          (ih (f - s₁) (by omega)).1 A e₂ env v₂ s₂ qs₂ h2
                        have hb := evalBinOp_length_le op v₁ v₂
                        refine ⟨hle, by simp; omega, by omega, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                        · simp only [List.mem_append] at hq; rcases hq with hq | hq
                          · have := hql1 q hq; omega
                          · have := hql2 q hq; omega
                        · cases f₂ with | zero => omega | succ g =>
                              simp only [evalProg, hm1 g (by omega), hm2 (g - s₁) (by omega),
                                show s₁ + s₂ + binOpCost op v₁ v₂ + 1 ≤ g + 1 by omega, ↓reduceIte]
            | ite c t fbr =>
                simp only [evalProg] at hev
                cases h1 : evalProg A c env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vc, sc, qsc⟩; simp only [h1] at hev
                    cases h2 : evalProg A (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, hq1, _, hql1, hm1⟩ := (ih f (by omega)).1 A c env vc sc qsc h1
                        obtain ⟨hs2, hq2, hl2, hql2, hm2⟩ :=
                          (ih (f - sc) (by omega)).1 A _ env vb sb qsb h2
                        refine ⟨hle, by simp; omega, by omega, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                        · simp only [List.mem_append] at hq; rcases hq with hq | hq
                          · have := hql1 q hq; omega
                          · have := hql2 q hq; omega
                        · cases f₂ with | zero => omega | succ g =>
                              simp only [evalProg, hm1 g (by omega), hm2 (g - sc) (by omega),
                                show sc + sb + 1 ≤ g + 1 by omega, ↓reduceIte]
            | letE v body =>
                simp only [evalProg] at hev
                cases h1 : evalProg A v env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vv, sv, qsv⟩; simp only [h1] at hev
                    cases h2 : evalProg A body (vv :: env) (f - sv) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨hs1, hq1, hl1, hql1, hm1⟩ := (ih f (by omega)).1 A v env vv sv qsv h1
                        obtain ⟨hs2, hq2, hl2, hql2, hm2⟩ :=
                          (ih (f - sv) (by omega)).1 A body (vv :: env) vb sb qsb h2
                        simp only [envMaxLen_cons] at hl2 hql2
                        refine ⟨hle, by simp; omega, by omega, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                        · simp only [List.mem_append] at hq; rcases hq with hq | hq
                          · have := hql1 q hq; omega
                          · have := hql2 q hq; omega
                        · cases f₂ with | zero => omega | succ g =>
                              simp only [evalProg, hm1 g (by omega), hm2 (g - sv) (by omega),
                                show sv + sb + 1 ≤ g + 1 by omega, ↓reduceIte]
            | loopBits xs init step =>
                simp only [evalProg] at hev
                cases h1 : evalProg A xs env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vxs, sxs, qsxs⟩; simp only [h1] at hev
                    cases h2 : evalProg A init env (f - sxs) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vinit, sinit, qsinit⟩; simp only [h2] at hev
                        cases h3 : evalLoop A step env vxs vinit (f - sxs - sinit) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨vres, sloop, qsloop⟩; simp only [h3] at hev
                            split_ifs at hev with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨_, hq1, _, hql1, hm1⟩ :=
                              (ih f (by omega)).1 A xs env vxs sxs qsxs h1
                            obtain ⟨_, hq2, hl2, hql2, hm2⟩ :=
                              (ih (f - sxs) (by omega)).1 A init env vinit sinit qsinit h2
                            obtain ⟨_, hq3, hl3, hql3, hm3⟩ :=
                              (ih (f - sxs - sinit) (by omega)).2 A step env vxs vinit vres sloop
                                qsloop h3
                            refine ⟨hle, by simp; omega, by omega, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                            · simp only [List.mem_append] at hq; rcases hq with (hq | hq) | hq
                              · have := hql1 q hq; omega
                              · have := hql2 q hq; omega
                              · have := hql3 q hq; omega
                            · cases f₂ with | zero => omega | succ g =>
                                  simp only [evalProg, hm1 g (by omega), hm2 (g - sxs) (by omega),
                                    hm3 (g - sxs - sinit) (by omega),
                                    show sxs + sinit + sloop + 1 ≤ g + 1 by omega, ↓reduceIte]
            | oracleQuery q =>
                simp only [evalProg] at hev
                cases h1 : evalProg A q env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vq, sq, qsq⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨_, hq1, hl1, hql1, hm1⟩ := (ih f (by omega)).1 A q env vq sq qsq h1
                    refine ⟨hle, by simp; omega, by simp; omega, fun q' hq' => ?_, fun f₂ hf₂ => ?_⟩
                    · simp only [List.mem_append, List.mem_singleton] at hq'
                      rcases hq' with hq' | rfl
                      · have := hql1 q' hq'; omega
                      · omega
                    · cases f₂ with | zero => omega | succ g =>
                          simp only [evalProg, hm1 g (by omega),
                            show sq + 1 ≤ g + 1 by omega, ↓reduceIte]
            | simProg codeE argE tblE budE =>
                simp only [evalProg] at hev
                cases h1 : evalProg A codeE env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨codeW, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg A argE env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨argW, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalProg A tblE env (f - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨tblW, s₃, qs₃⟩; simp only [h3] at hev
                            cases h4 : evalProg A budE env (f - s₁ - s₂ - s₃) with
                            | none => simp [h4] at hev
                            | some r4 =>
                                rcases r4 with ⟨budW, s₄, qs₄⟩; simp only [h4] at hev
                                split_ifs at hev with hbud hle
                                obtain ⟨_, hq1, _, hql1, hm1⟩ :=
                                  (ih f (by omega)).1 A codeE env codeW s₁ qs₁ h1
                                obtain ⟨_, hq2, hl2, hql2, hm2⟩ :=
                                  (ih (f - s₁) (by omega)).1 A argE env argW s₂ qs₂ h2
                                obtain ⟨_, hq3, _, hql3, hm3⟩ :=
                                  (ih (f - s₁ - s₂) (by omega)).1 A tblE env tblW s₃ qs₃ h3
                                obtain ⟨_, hq4, _, hql4, hm4⟩ :=
                                  (ih (f - s₁ - s₂ - s₃) (by omega)).1 A budE env budW s₄ qs₄ h4
                                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                                rcases hev with ⟨rfl, rfl, rfl⟩
                                refine ⟨hle, by simp; omega, ?_, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                                · cases hsim : evalProg (tableOracle tblW) (decodeProg codeW)
                                      [argW] (wordToNat budW) with
                                  | none => simp only [pairWord_length, List.length_singleton,
                                      List.length_nil]; omega
                                  | some rsim =>
                                      rcases rsim with ⟨outIn, sIn, qsIn⟩
                                      obtain ⟨hsIn, _, hlIn, _, _⟩ :=
                                        (ih (wordToNat budW) (by omega)).1 _ _ [argW] outIn sIn qsIn hsim
                                      simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hlIn
                                      simp only [pairWord_length, List.length_singleton]; omega
                                · simp only [List.mem_append] at hq
                                  rcases hq with ((hq | hq) | hq) | hq
                                  · have := hql1 q hq; omega
                                  · have := hql2 q hq; omega
                                  · have := hql3 q hq; omega
                                  · have := hql4 q hq; omega
                                · cases f₂ with | zero => omega | succ g =>
                                    simp only [evalProg, hm1 g (by omega), hm2 (g - s₁) (by omega),
                                      hm3 (g - s₁ - s₂) (by omega), hm4 (g - s₁ - s₂ - s₃) (by omega),
                                      show wordToNat budW + (codeW.length + tblW.length + 5) +
                                        wordToNat budW * (tblW.length + 1) ≤
                                        g - (s₁ + s₂ + s₃ + s₄) by omega, ↓reduceDIte,
                                      show s₁ + s₂ + s₃ + s₄ + (wordToNat budW +
                                        (codeW.length + tblW.length + 5) +
                                        wordToNat budW * (tblW.length + 1)) + 1 ≤ g + 1 by omega,
                                      ↓reduceIte]
      · intro A step env xs acc out s qs hev
        cases fuel with | zero => cases xs <;> simp [evalLoop] at hev | succ f =>
            cases xs with
            | nil =>
                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨by omega, by simp, by omega, by simp, fun f₂ hf₂ => ?_⟩
                cases f₂ with | zero => omega | succ _ => simp [evalLoop]
            | cons b bs =>
                simp only [evalLoop] at hev
                cases h1 : evalProg A step ([b] :: acc :: env) f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop A step env bs acc' (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨res, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨_, hq1, hl1, hql1, hm1⟩ :=
                          (ih f (by omega)).1 A step ([b] :: acc :: env) acc' s₁ qs₁ h1
                        obtain ⟨_, hq2, hl2, hql2, hm2⟩ :=
                          (ih (f - s₁) (by omega)).2 A step env bs acc' res s₂ qs₂ h2
                        simp only [envMaxLen_cons, List.length_singleton] at hl1 hql1
                        refine ⟨hle, by simp; omega, by omega, fun q hq => ?_, fun f₂ hf₂ => ?_⟩
                        · simp only [List.mem_append] at hq; rcases hq with hq | hq
                          · have := hql1 q hq; omega
                          · have := hql2 q hq; omega
                        · cases f₂ with | zero => omega | succ g =>
                              simp only [evalLoop, hm1 g (by omega), hm2 (g - s₁) (by omega),
                                show s₁ + s₂ + 1 ≤ g + 1 by omega, ↓reduceIte]

/-- Step budget invariant: `stepsUsed ≤ fuel`. -/
theorem evalProg_steps_le {A : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word} (h : evalProg A p env fuel = some (out, s, qs)) :
    s ≤ fuel :=
  (evalProg_and_loop_invariants fuel).1 A p env out s qs h |>.1

/-- Query count invariant: `qs.length ≤ stepsUsed`. -/
theorem evalProg_queries_le {A : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word} (h : evalProg A p env fuel = some (out, s, qs)) :
    qs.length ≤ s :=
  (evalProg_and_loop_invariants fuel).1 A p env out s qs h |>.2.1

/-- Output length invariant: `out.length ≤ envMaxLen env + stepsUsed`. -/
theorem evalProg_output_length_le {A : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word} (h : evalProg A p env fuel = some (out, s, qs)) :
    out.length ≤ envMaxLen env + s :=
  (evalProg_and_loop_invariants fuel).1 A p env out s qs h |>.2.2.1

/-- Query length invariant: every queried word has length `≤ envMaxLen env + stepsUsed`. -/
theorem evalProg_query_length_le {A : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word} (h : evalProg A p env fuel = some (out, s, qs))
    {q : Word} (hq : q ∈ qs) : q.length ≤ envMaxLen env + s :=
  (evalProg_and_loop_invariants fuel).1 A p env out s qs h |>.2.2.2.1 q hq

/-- Fuel monotonicity: increasing fuel preserves halting results identically. -/
theorem evalProg_fuel_mono {A : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {f₁ f₂ s : Nat} {qs : List Word} (hf : f₁ ≤ f₂)
    (h : evalProg A p env f₁ = some (out, s, qs)) :
    evalProg A p env f₂ = some (out, s, qs) :=
  (evalProg_and_loop_invariants f₁).1 A p env out s qs h |>.2.2.2.2 f₂ hf

/-- Fuel monotonicity for `evalLoop`. -/
theorem evalLoop_fuel_mono {A : Lang} {step : OracleProg} {env : List Word} {xs acc out : Word}
    {f₁ f₂ s : Nat} {qs : List Word} (hf : f₁ ≤ f₂)
    (h : evalLoop A step env xs acc f₁ = some (out, s, qs)) :
    evalLoop A step env xs acc f₂ = some (out, s, qs) :=
  (evalProg_and_loop_invariants f₁).2 A step env xs acc out s qs h |>.2.2.2.2 f₂ hf

/-- Oracle extensionality on the logged queried set, plus oracle-freeness invariance. -/
private theorem evalProg_oracle_ext_and_free :
    ∀ (fuel : Nat),
      (∀ (A B : Lang) (p : OracleProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        evalProg A p env fuel = some (out, s, qs) →
        (∀ q ∈ qs, A q = B q) →
        evalProg B p env fuel = some (out, s, qs)) ∧
      (∀ (A B : Lang) (step : OracleProg) (env : List Word) (xs acc out : Word) (s : Nat) (qs : List Word),
        evalLoop A step env xs acc fuel = some (out, s, qs) →
        (∀ q ∈ qs, A q = B q) →
        evalLoop B step env xs acc fuel = some (out, s, qs)) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      constructor
      · intro A B p env out s qs hev hExt
        cases fuel with | zero => simp [evalProg] at hev | succ f =>
            cases p with
            | var _ | const _ => simpa [evalProg] using hev
            | unary op e =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A e env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v, sv, qsv⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    rw [(ih f (by omega)).1 A B e env v sv qsv h1 hExt]
                    simp [hle]
            | binary op e₁ e₂ =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A e₁ env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg A e₂ env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [(ih f (by omega)).1 A B e₁ env v₁ s₁ qs₁ h1
                              (fun q hq => hExt q (by simp [hq])),
                            (ih (f - s₁) (by omega)).1 A B e₂ env v₂ s₂ qs₂ h2
                              (fun q hq => hExt q (by simp [hq])), hle, ↓reduceIte]
            | ite c t fbr =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A c env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vc, sc, qsc⟩; simp only [h1] at hev
                    cases h2 : evalProg A (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [(ih f (by omega)).1 A B c env vc sc qsc h1
                              (fun q hq => hExt q (by simp [hq])),
                            (ih (f - sc) (by omega)).1 A B _ env vb sb qsb h2
                              (fun q hq => hExt q (by simp [hq])), hle, ↓reduceIte]
            | letE v body =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A v env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vv, sv, qsv⟩; simp only [h1] at hev
                    cases h2 : evalProg A body (vv :: env) (f - sv) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [(ih f (by omega)).1 A B v env vv sv qsv h1
                              (fun q hq => hExt q (by simp [hq])),
                            (ih (f - sv) (by omega)).1 A B body (vv :: env) vb sb qsb h2
                              (fun q hq => hExt q (by simp [hq])), hle, ↓reduceIte]
            | loopBits xs init step =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A xs env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vxs, sxs, qsxs⟩; simp only [h1] at hev
                    cases h2 : evalProg A init env (f - sxs) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vinit, sinit, qsinit⟩; simp only [h2] at hev
                        cases h3 : evalLoop A step env vxs vinit (f - sxs - sinit) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨vres, sloop, qsloop⟩; simp only [h3] at hev
                            split_ifs at hev with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            simp only [(ih f (by omega)).1 A B xs env vxs sxs qsxs h1
                                  (fun q hq => hExt q (by simp [hq])),
                                (ih (f - sxs) (by omega)).1 A B init env vinit sinit qsinit h2
                                  (fun q hq => hExt q (by simp [hq])),
                                (ih (f - sxs - sinit) (by omega)).2 A B step env vxs vinit vres
                                  sloop qsloop h3 (fun q hq => hExt q (by simp [hq])),
                                hle, ↓reduceIte]
            | oracleQuery q =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A q env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vq, sq, qsq⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    rw [(ih f (by omega)).1 A B q env vq sq qsq h1
                          (fun q' hq' => hExt q' (by simp [hq']))]
                    have hqv : A vq = B vq := hExt vq (by simp)
                    simp [hle, hqv]
            | simProg codeE argE tblE budE =>
                simp only [evalProg] at hev ⊢
                cases h1 : evalProg A codeE env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨codeW, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg A argE env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨argW, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalProg A tblE env (f - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨tblW, s₃, qs₃⟩; simp only [h3] at hev
                            cases h4 : evalProg A budE env (f - s₁ - s₂ - s₃) with
                            | none => simp [h4] at hev
                            | some r4 =>
                                rcases r4 with ⟨budW, s₄, qs₄⟩; simp only [h4] at hev
                                split_ifs at hev with hbud hle
                                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                                rcases hev with ⟨rfl, rfl, rfl⟩
                                simp only [(ih f (by omega)).1 A B codeE env codeW s₁ qs₁ h1
                                      (fun q hq => hExt q (by simp [hq])),
                                    (ih (f - s₁) (by omega)).1 A B argE env argW s₂ qs₂ h2
                                      (fun q hq => hExt q (by simp [hq])),
                                    (ih (f - s₁ - s₂) (by omega)).1 A B tblE env tblW s₃ qs₃ h3
                                      (fun q hq => hExt q (by simp [hq])),
                                    (ih (f - s₁ - s₂ - s₃) (by omega)).1 A B budE env budW s₄ qs₄ h4
                                      (fun q hq => hExt q (by simp [hq])),
                                    hbud, ↓reduceDIte, hle, ↓reduceIte]
      · intro A B step env xs acc out s qs hev hExt
        cases fuel with | zero => cases xs <;> simp [evalLoop] at hev | succ f =>
            cases xs with
            | nil => simpa [evalLoop] using hev
            | cons b bs =>
                simp only [evalLoop] at hev ⊢
                cases h1 : evalProg A step ([b] :: acc :: env) f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop A step env bs acc' (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨res, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        simp only [(ih f (by omega)).1 A B step ([b] :: acc :: env) acc' s₁ qs₁ h1
                              (fun q hq => hExt q (by simp [hq])),
                            (ih (f - s₁) (by omega)).2 A B step env bs acc' res s₂ qs₂ h2
                              (fun q hq => hExt q (by simp [hq])), hle, ↓reduceIte]

/-- Exact queried-set oracle extensionality for `evalProg`. -/
theorem evalProg_oracle_ext {A B : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word}
    (h : evalProg A p env fuel = some (out, s, qs)) (hExt : ∀ q ∈ qs, A q = B q) :
    evalProg B p env fuel = some (out, s, qs) :=
  (evalProg_oracle_ext_and_free fuel).1 A B p env out s qs h hExt

/-- An `oracleFree` program makes zero oracle queries and produces identical output on all oracles. -/
theorem evalProg_oracleFree_queries :
    ∀ (fuel : Nat) (A : Lang) (p : OracleProg) (env : List Word)
      (out : Word) (s : Nat) (qs : List Word),
      oracleFree p = true →
      evalProg A p env fuel = some (out, s, qs) → qs = [] := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      have hLoop : ∀ (f : Nat), f < fuel →
          ∀ (A : Lang) (step : OracleProg) (env : List Word) (xs acc out : Word) (s : Nat) (qs : List Word),
            oracleFree step = true →
            evalLoop A step env xs acc f = some (out, s, qs) → qs = [] := by
        intro f hf
        induction f using Nat.strong_induction_on with
        | _ f ihL =>
            intro A step env xs acc out s qs hof hev
            cases f with
            | zero => cases xs <;> simp [evalLoop] at hev
            | succ g =>
                cases xs with
                | nil => simp [evalLoop] at hev; exact hev.2.2
                | cons b bs =>
                    simp only [evalLoop] at hev
                    cases h1 : evalProg A step ([b] :: acc :: env) g with
                    | none => simp [h1] at hev
                    | some r1 =>
                        rcases r1 with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                        cases h2 : evalLoop A step env bs acc' (g - s₁) with
                        | none => simp [h2] at hev
                        | some r2 =>
                            rcases r2 with ⟨res, s₂, qs₂⟩; simp only [h2] at hev
                            split_ifs at hev with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            have hq1 := ih g (by omega) A step _ acc' s₁ qs₁ hof h1
                            have hq2 := ihL (g - s₁) (by omega) (by omega) A step env bs acc' res
                              s₂ qs₂ hof h2
                            simp [hq1, hq2]
      intro A p env out s qs hof hev
      cases fuel with | zero => simp [evalProg] at hev | succ f =>
          cases p with
          | var _ => simp [evalProg] at hev; exact hev.2.2
          | const _ => simp [evalProg] at hev; rcases hev with ⟨_, _, _, rfl⟩; rfl
          | unary op e =>
              simp only [oracleFree] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A e env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨v, sv, qsv⟩; simp only [h1] at hev
                  split_ifs at hev
                  simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                  exact ih f (by omega) A e env v sv qsv hof h1
          | binary op e₁ e₂ =>
              simp only [oracleFree, Bool.and_eq_true] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A e₁ env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                  cases h2 : evalProg A e₂ env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                      rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                      split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                      rw [ih f (by omega) A e₁ env v₁ s₁ qs₁ hof.1 h1,
                          ih (f - s₁) (by omega) A e₂ env v₂ s₂ qs₂ hof.2 h2]; rfl
          | ite c t fbr =>
              simp only [oracleFree, Bool.and_eq_true] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A c env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨vc, sc, qsc⟩; simp only [h1] at hev
                  cases h2 : evalProg A (if wordToBool vc then t else fbr) env (f - sc) with
                  | none => simp [h2] at hev
                  | some r2 =>
                      rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                      split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                      have hofBr : oracleFree (if wordToBool vc then t else fbr) = true := by
                        split_ifs <;> [exact hof.1.2; exact hof.2]
                      rw [ih f (by omega) A c env vc sc qsc hof.1.1 h1,
                          ih (f - sc) (by omega) A _ env vb sb qsb hofBr h2]; rfl
          | letE v body =>
              simp only [oracleFree, Bool.and_eq_true] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A v env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨vv, sv, qsv⟩; simp only [h1] at hev
                  cases h2 : evalProg A body (vv :: env) (f - sv) with | none => simp [h2] at hev | some r2 =>
                      rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                      split_ifs at hev
                      simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                      rw [ih f (by omega) A v env vv sv qsv hof.1 h1,
                          ih (f - sv) (by omega) A body (vv :: env) vb sb qsb hof.2 h2]; rfl
          | loopBits xs init step =>
              simp only [oracleFree, Bool.and_eq_true] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A xs env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨vxs, sxs, qsxs⟩; simp only [h1] at hev
                  cases h2 : evalProg A init env (f - sxs) with | none => simp [h2] at hev | some r2 =>
                      rcases r2 with ⟨vinit, sinit, qsinit⟩; simp only [h2] at hev
                      cases h3 : evalLoop A step env vxs vinit (f - sxs - sinit) with
                      | none => simp [h3] at hev
                      | some r3 =>
                          rcases r3 with ⟨vres, sloop, qsloop⟩; simp only [h3] at hev
                          split_ifs at hev
                          simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                          rw [ih f (by omega) A xs env vxs sxs qsxs hof.1.1 h1,
                              ih (f - sxs) (by omega) A init env vinit sinit qsinit hof.1.2 h2,
                              hLoop (f - sxs - sinit) (by omega) A step env vxs vinit vres sloop
                                qsloop hof.2 h3]; rfl
          | oracleQuery _ => simp [oracleFree] at hof
          | simProg codeE argE tblE budE =>
              simp only [oracleFree, Bool.and_eq_true] at hof
              simp only [evalProg] at hev
              cases h1 : evalProg A codeE env f with | none => simp [h1] at hev | some r1 =>
                  rcases r1 with ⟨codeW, s₁, qs₁⟩; simp only [h1] at hev
                  cases h2 : evalProg A argE env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                      rcases r2 with ⟨argW, s₂, qs₂⟩; simp only [h2] at hev
                      cases h3 : evalProg A tblE env (f - s₁ - s₂) with | none => simp [h3] at hev | some r3 =>
                          rcases r3 with ⟨tblW, s₃, qs₃⟩; simp only [h3] at hev
                          cases h4 : evalProg A budE env (f - s₁ - s₂ - s₃) with
                          | none => simp [h4] at hev
                          | some r4 =>
                              rcases r4 with ⟨budW, s₄, qs₄⟩; simp only [h4] at hev
                              split_ifs at hev
                              have hq1 := ih f (by omega) A codeE env codeW s₁ qs₁ hof.1.1.1 h1
                              have hq2 := ih (f - s₁) (by omega) A argE env argW s₂ qs₂ hof.1.1.2 h2
                              have hq3 :=
                                ih (f - s₁ - s₂) (by omega) A tblE env tblW s₃ qs₃ hof.1.2 h3
                              have hq4 :=
                                ih (f - s₁ - s₂ - s₃) (by omega) A budE env budW s₄ qs₄ hof.2 h4
                              simp only [Option.some.injEq, Prod.mk.injEq] at hev
                              rcases hev with ⟨rfl, rfl, rfl⟩; simp [hq1, hq2, hq3, hq4]

/-- An `oracleFree` program evaluates identically under any two oracles. -/
theorem evalProg_oracleFree {A B : Lang} {p : OracleProg} {env : List Word} {out : Word}
    {fuel s : Nat} {qs : List Word} (hof : oracleFree p = true)
    (h : evalProg A p env fuel = some (out, s, qs)) :
    evalProg B p env fuel = some (out, s, []) ∧ qs = [] := by
  have hqs := evalProg_oracleFree_queries fuel A p env out s qs hof h
  subst hqs
  exact ⟨evalProg_oracle_ext h (by simp), rfl⟩

/-- Scope-closedness: trailing environment entries beyond `env.length` do not affect evaluation of
a program satisfying `closedAt env.length p = true`. -/
theorem evalProg_closedAt :
    ∀ (fuel : Nat) (A : Lang) (p : OracleProg) (env extra : List Word),
      closedAt env.length p = true →
      evalProg A p (env ++ extra) fuel = evalProg A p env fuel := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      have hLoop : ∀ (f : Nat), f < fuel →
          ∀ (A : Lang) (step : OracleProg) (env extra : List Word) (xs acc : Word),
            closedAt (env.length + 2) step = true →
            evalLoop A step (env ++ extra) xs acc f = evalLoop A step env xs acc f := by
        intro f hf
        induction f using Nat.strong_induction_on with
        | _ f ihL =>
            intro A step env extra xs acc hcl
            cases f with
            | zero => cases xs <;> simp [evalLoop]
            | succ g =>
                cases xs with
                | nil => simp [evalLoop]
                | cons b bs =>
                    simp only [evalLoop]
                    have hstep := ih g (by omega) A step ([b] :: acc :: env) extra
                      (by simpa [List.length_cons, Nat.add_assoc] using hcl)
                    simp only [List.cons_append] at hstep
                    rw [hstep]
                    cases evalProg A step ([b] :: acc :: env) g with | none => rfl | some r1 =>
                        rcases r1 with ⟨acc', s₁, qs₁⟩
                        simp only [ihL (g - s₁) (by omega) (by omega) A step env extra bs acc' hcl]
      intro A p env extra hcl
      cases fuel with | zero => simp [evalProg] | succ f =>
          cases p with
          | var i =>
              simp only [closedAt, decide_eq_true_eq] at hcl
              simp only [evalProg, List.getD_eq_getElem?_getD, List.getElem?_append_left hcl]
          | const _ => simp [evalProg]
          | unary op e =>
              simp only [evalProg, ih f (by omega) A e env extra hcl]
          | binary op e₁ e₂ =>
              simp only [closedAt, Bool.and_eq_true] at hcl
              simp only [evalProg, ih f (by omega) A e₁ env extra hcl.1]
              cases evalProg A e₁ env f with | none => rfl | some r1 =>
                  rcases r1 with ⟨v₁, s₁, qs₁⟩
                  simp only [ih (f - s₁) (by omega) A e₂ env extra hcl.2]
          | ite c t fbr =>
              simp only [closedAt, Bool.and_eq_true] at hcl
              simp only [evalProg, ih f (by omega) A c env extra hcl.1.1]
              cases evalProg A c env f with | none => rfl | some r1 =>
                  rcases r1 with ⟨vc, sc, qsc⟩
                  have hbr : closedAt env.length (if wordToBool vc then t else fbr) = true := by
                    split_ifs <;> [exact hcl.1.2; exact hcl.2]
                  simp only [ih (f - sc) (by omega) A _ env extra hbr]
          | letE v body =>
              simp only [closedAt, Bool.and_eq_true] at hcl
              simp only [evalProg, ih f (by omega) A v env extra hcl.1]
              cases evalProg A v env f with | none => rfl | some r1 =>
                  rcases r1 with ⟨vv, sv, qsv⟩
                  have hb := ih (f - sv) (by omega) A body (vv :: env) extra
                    (by simpa [List.length_cons] using hcl.2)
                  simp only [List.cons_append] at hb; simp only [hb]
          | loopBits xs init step =>
              simp only [closedAt, Bool.and_eq_true] at hcl
              simp only [evalProg, ih f (by omega) A xs env extra hcl.1.1]
              cases evalProg A xs env f with | none => rfl | some r1 =>
                  rcases r1 with ⟨vxs, sxs, qsxs⟩
                  simp only [ih (f - sxs) (by omega) A init env extra hcl.1.2]
                  cases evalProg A init env (f - sxs) with | none => rfl | some r2 =>
                      rcases r2 with ⟨vinit, sinit, qsinit⟩
                      simp only [hLoop (f - sxs - sinit) (by omega) A step env extra vxs vinit hcl.2]
          | oracleQuery q =>
              simp only [evalProg, ih f (by omega) A q env extra hcl]
          | simProg codeE argE tblE budE =>
              simp only [closedAt, Bool.and_eq_true] at hcl
              simp only [evalProg, ih f (by omega) A codeE env extra hcl.1.1.1]
              cases evalProg A codeE env f with | none => rfl | some r1 =>
                  rcases r1 with ⟨codeW, s₁, qs₁⟩
                  simp only [ih (f - s₁) (by omega) A argE env extra hcl.1.1.2]
                  cases evalProg A argE env (f - s₁) with | none => rfl | some r2 =>
                      rcases r2 with ⟨argW, s₂, qs₂⟩
                      simp only [ih (f - s₁ - s₂) (by omega) A tblE env extra hcl.1.2]
                      cases evalProg A tblE env (f - s₁ - s₂) with | none => rfl | some r3 =>
                          rcases r3 with ⟨tblW, s₃, qs₃⟩
                          simp only [ih (f - s₁ - s₂ - s₃) (by omega) A budE env extra hcl.2]

/-- General indexed step-bound lemma for `evalLoop`: tracks iteration index `k < N` and invariant
`P k acc` across every bit of `xs`. -/
theorem evalLoop_bound_idx {A : Lang} {step : OracleProg} {env : List Word}
    {f : Word → Bool → Word} {B N : Nat} {P : Nat → Word → Prop}
    (hStep : ∀ (k : Nat) (b : Bool) (acc : Word), k < N → P k acc →
      P (k + 1) (f acc b) ∧
      ∃ s qs, s ≤ B ∧ evalProg A step ([b] :: acc :: env) B = some (f acc b, s, qs)) :
    ∀ (xs acc : Word) (k : Nat), k + xs.length ≤ N → P k acc →
      ∃ s qs, s ≤ xs.length * (B + 1) + 1 ∧
        evalLoop A step env xs acc (xs.length * (B + 1) + 1) =
          some (xs.foldl f acc, s, qs) := by
  intro xs
  induction xs with
  | nil => intro acc _ _ _; exact ⟨1, [], by simp, by simp [evalLoop]⟩
  | cons b bs ih =>
      intro acc k hk hP
      have hlt : k < N := by simp at hk; omega
      obtain ⟨hP', s₁, qs₁, hs₁, hev₁⟩ := hStep k b acc hlt hP
      obtain ⟨s₂, qs₂, hs₂, hev₂⟩ := ih (f acc b) (k + 1) (by simp at hk; omega) hP'
      set F := (b :: bs).length * (B + 1)
      have hF : F = bs.length * (B + 1) + B + 1 := by simp [F]; ring
      have h1 : B ≤ F := by omega
      have h2 : bs.length * (B + 1) + 1 ≤ F - s₁ := by omega
      have htot : s₁ + s₂ + 1 ≤ F + 1 := by omega
      refine ⟨s₁ + s₂ + 1, qs₁ ++ qs₂, by simpa [F] using htot, ?_⟩
      change evalLoop A step env (b :: bs) acc (F + 1) = some (bs.foldl f (f acc b), s₁ + s₂ + 1, _)
      simp only [evalLoop, evalProg_fuel_mono h1 hev₁, evalLoop_fuel_mono h2 hev₂, htot, ↓reduceIte]

/-- Unindexed special case of `evalLoop_bound_idx`. -/
theorem evalLoop_bound {A : Lang} {step : OracleProg} {env : List Word}
    {f : Word → Bool → Word} {B : Nat} {P : Word → Prop}
    (hStep : ∀ (b : Bool) (acc : Word), P acc →
      P (f acc b) ∧
      ∃ s qs, s ≤ B ∧ evalProg A step ([b] :: acc :: env) B = some (f acc b, s, qs))
    (xs acc : Word) (hP : P acc) :
    ∃ s qs, s ≤ xs.length * (B + 1) + 1 ∧
      evalLoop A step env xs acc (xs.length * (B + 1) + 1) = some (xs.foldl f acc, s, qs) :=
  evalLoop_bound_idx (N := xs.length) (P := fun _ a => P a)
    (fun _ b a _ h => hStep b a h) xs acc 0 (by simp) hP

/-- Parametric syntactic oracle inlining: replaces every `oracleQuery q` at binding depth `d`
by `.letE q' (qBody (d + 1))`, where `qBody k` reads the query at `var 0` and may access
outer environment parameters at indices `≥ k`. -/
def inlineOracleAt (qBody : Nat → OracleProg) : Nat → OracleProg → OracleProg
  | _, .var i => .var i
  | _, .const w => .const w
  | d, .unary op e => .unary op (inlineOracleAt qBody d e)
  | d, .binary op e₁ e₂ => .binary op (inlineOracleAt qBody d e₁) (inlineOracleAt qBody d e₂)
  | d, .ite c t f =>
      .ite (inlineOracleAt qBody d c) (inlineOracleAt qBody d t) (inlineOracleAt qBody d f)
  | d, .letE v b => .letE (inlineOracleAt qBody d v) (inlineOracleAt qBody (d + 1) b)
  | d, .loopBits xs init step =>
      .loopBits (inlineOracleAt qBody d xs)
        (inlineOracleAt qBody d init) (inlineOracleAt qBody (d + 2) step)
  | d, .oracleQuery q => .letE (inlineOracleAt qBody d q) (qBody (d + 1))
  | d, .simProg c a t b =>
      .simProg (inlineOracleAt qBody d c) (inlineOracleAt qBody d a)
        (inlineOracleAt qBody d t) (inlineOracleAt qBody d b)

/-- If every `qBody k` is `oracleFree`, then `inlineOracleAt qBody d p` is `oracleFree`. -/
theorem oracleFree_inlineOracleAt {qBody : Nat → OracleProg}
    (hof : ∀ k, oracleFree (qBody k) = true) :
    ∀ (d : Nat) (p : OracleProg), oracleFree (inlineOracleAt qBody d p) = true := by
  intro d p
  induction p generalizing d with
  | var _ | const _ => rfl
  | unary _ _ ih => exact ih d
  | binary _ _ _ ih₁ ih₂ => simp [inlineOracleAt, oracleFree, ih₁ d, ih₂ d]
  | ite _ _ _ ihc iht ihf => simp [inlineOracleAt, oracleFree, ihc d, iht d, ihf d]
  | letE _ _ ihv ihb => simp [inlineOracleAt, oracleFree, ihv d, ihb (d + 1)]
  | loopBits _ _ _ ihx ihi ihs => simp [inlineOracleAt, oracleFree, ihx d, ihi d, ihs (d + 2)]
  | oracleQuery _ ih => simp [inlineOracleAt, oracleFree, ih d, hof (d + 1)]
  | simProg _ _ _ _ ihc iha iht ihb =>
      simp [inlineOracleAt, oracleFree, ihc d, iha d, iht d, ihb d]

/-- Scope-closedness of `inlineOracleAt qBody d p` when `qBody k` is closed at `k + extraLen`. -/
theorem closedAt_inlineOracleAt {qBody : Nat → OracleProg} {extraLen : Nat}
    (hclQ : ∀ k, closedAt (k + extraLen) (qBody k) = true) :
    ∀ (d : Nat) (p : OracleProg), closedAt d p = true →
      closedAt (d + extraLen) (inlineOracleAt qBody d p) = true := by
  intro d p hp
  induction p generalizing d with
  | var i =>
      simp only [inlineOracleAt, closedAt, decide_eq_true_eq] at hp ⊢; omega
  | const _ => rfl
  | unary _ _ ih => exact ih d hp
  | binary _ _ _ ih₁ ih₂ =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ih₁ d hp.1, ih₂ d hp.2]
  | ite _ _ _ ihc iht ihf =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1, iht d hp.1.2, ihf d hp.2]
  | letE _ _ ihv ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      have h1 := ihb (d + 1) hp.2
      simp only [inlineOracleAt, closedAt, Bool.and_eq_true]
      exact ⟨ihv d hp.1, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h1⟩
  | loopBits _ _ _ ihx ihi ihs =>
      simp only [closedAt, Bool.and_eq_true] at hp
      have h2 := ihs (d + 2) hp.2
      simp only [inlineOracleAt, closedAt, Bool.and_eq_true]
      exact ⟨⟨ihx d hp.1.1, ihi d hp.1.2⟩,
        by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2⟩
  | oracleQuery _ ih =>
      simp only [closedAt] at hp
      have hq := hclQ (d + 1)
      simp only [inlineOracleAt, closedAt, Bool.and_eq_true]
      exact ⟨ih d hp, by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hq⟩
  | simProg _ _ _ _ ihc iha iht ihb =>
      simp only [closedAt, Bool.and_eq_true] at hp
      simp [inlineOracleAt, closedAt, ihc d hp.1.1.1, iha d hp.1.1.2, iht d hp.1.2, ihb d hp.2]

private theorem evalProg_inlineOracleAt_aux {O O' : Lang} {qBody : Nat → OracleProg}
    {extra : List Word} {Qmax Bq : Nat}
    (hQ : ∀ (env' : List Word) (q : Word), q.length ≤ Qmax →
      ∃ sq qsq, sq ≤ Bq ∧
        evalProg O' (qBody (env'.length + 1)) (q :: env' ++ extra) Bq = some ([O q], sq, qsq)) :
    ∀ (fuel : Nat),
      (∀ (p : OracleProg) (env : List Word) (out : Word) (s : Nat) (qs : List Word),
        closedAt env.length p = true →
        evalProg O p env fuel = some (out, s, qs) →
        (∀ q ∈ qs, q.length ≤ Qmax) →
        ∃ s' qs', s' ≤ s * (Bq + 2) ∧
          evalProg O' (inlineOracleAt qBody env.length p) (env ++ extra) (s * (Bq + 2)) =
            some (out, s', qs')) ∧
      (∀ (step : OracleProg) (env : List Word) (xs acc out : Word) (s : Nat) (qs : List Word),
        closedAt (env.length + 2) step = true →
        evalLoop O step env xs acc fuel = some (out, s, qs) →
        (∀ q ∈ qs, q.length ≤ Qmax) →
        ∃ s' qs', s' ≤ s * (Bq + 2) ∧
          evalLoop O' (inlineOracleAt qBody (env.length + 2) step) (env ++ extra) xs acc
            (s * (Bq + 2)) = some (out, s', qs')) := by
  intro fuel
  induction fuel using Nat.strong_induction_on with
  | _ fuel ih =>
      constructor
      · intro p env out s qs hcl hev hQmax
        cases fuel with | zero => simp [evalProg] at hev | succ f =>
            cases p with
            | var i =>
                simp only [closedAt, decide_eq_true_eq] at hcl
                simp only [evalProg, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨1, [], by omega, ?_⟩
                have hpos : 1 * (Bq + 2) = (Bq + 1) + 1 := by omega
                rw [hpos]
                simp only [inlineOracleAt, evalProg, List.getD_eq_getElem?_getD,
                  List.getElem?_append_left hcl]
            | const w =>
                simp only [evalProg] at hev
                split_ifs at hev with hle
                simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨w.length + 1, [], by nlinarith, ?_⟩
                have hge : w.length + 1 ≤ (w.length + 1) * (Bq + 2) := by nlinarith
                have hpos : (w.length + 1) * (Bq + 2) = ((w.length + 1) * (Bq + 2) - 1) + 1 := by omega
                rw [hpos, inlineOracleAt, evalProg]
                simp [show w.length + 1 ≤ ((w.length + 1) * (Bq + 2) - 1) + 1 by omega]
            | unary op e =>
                simp only [evalProg] at hev
                cases h1 : evalProg O e env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v, sv, qsv⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨sv', qsv', hsv', hev1⟩ :=
                      (ih f (by omega)).1 e env v sv qsv hcl h1 hQmax
                    set tot := (sv + unaryOpCost op v + 1) * (Bq + 2)
                    have htot1 : sv' + unaryOpCost op v + 1 ≤ tot := by dsimp [tot]; nlinarith
                    have hpos : tot = (tot - 1) + 1 := by omega
                    have hsum : sv * (Bq + 2) + 1 ≤ tot := by dsimp [tot]; nlinarith
                    have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                    refine ⟨sv' + unaryOpCost op v + 1, qsv', htot1, ?_⟩
                    rw [hpos, inlineOracleAt, evalProg]
                    simp [hm1, show sv' + unaryOpCost op v + 1 ≤ tot - 1 + 1 by omega]
            | binary op e₁ e₂ =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O e₁ env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨v₁, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg O e₂ env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨v₂, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨s₁', qs₁', hs₁', hev1⟩ :=
                          (ih f (by omega)).1 e₁ env v₁ s₁ qs₁ hcl.1 h1
                            (fun q hq => hQmax q (by simp [hq]))
                        obtain ⟨s₂', qs₂', hs₂', hev2⟩ :=
                          (ih (f - s₁) (by omega)).1 e₂ env v₂ s₂ qs₂ hcl.2 h2
                            (fun q hq => hQmax q (by simp [hq]))
                        set tot := (s₁ + s₂ + binOpCost op v₁ v₂ + 1) * (Bq + 2)
                        have htot1 : s₁' + s₂' + binOpCost op v₁ v₂ + 1 ≤ tot := by
                          dsimp [tot]; nlinarith
                        have hpos : tot = (tot - 1) + 1 := by omega
                        have hsum : s₁ * (Bq + 2) + s₂ * (Bq + 2) + 1 ≤ tot := by
                          dsimp [tot]; nlinarith
                        have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                        have hm2 := evalProg_fuel_mono (f₂ := tot - 1 - s₁') (by omega) hev2
                        refine ⟨s₁' + s₂' + binOpCost op v₁ v₂ + 1, qs₁' ++ qs₂', htot1, ?_⟩
                        rw [hpos, inlineOracleAt, evalProg]
                        simp [hm1, hm2, show s₁' + s₂' + binOpCost op v₁ v₂ + 1 ≤ tot - 1 + 1
                          by omega]
            | ite c t fbr =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O c env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vc, sc, qsc⟩; simp only [h1] at hev
                    cases h2 : evalProg O (if wordToBool vc then t else fbr) env (f - sc) with
                    | none => simp [h2] at hev
                    | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨sc', qsc', hsc', hev1⟩ :=
                          (ih f (by omega)).1 c env vc sc qsc hcl.1.1 h1
                            (fun q hq => hQmax q (by simp [hq]))
                        have hclBr : closedAt env.length (if wordToBool vc then t else fbr) = true :=
                          by split_ifs <;> [exact hcl.1.2; exact hcl.2]
                        obtain ⟨sb', qsb', hsb', hev2⟩ :=
                          (ih (f - sc) (by omega)).1 _ env vb sb qsb hclBr h2
                            (fun q hq => hQmax q (by simp [hq]))
                        set tot := (sc + sb + 1) * (Bq + 2)
                        have htot1 : sc' + sb' + 1 ≤ tot := by dsimp [tot]; nlinarith
                        have hpos : tot = (tot - 1) + 1 := by omega
                        have hsum : sc * (Bq + 2) + sb * (Bq + 2) + 1 ≤ tot := by
                          dsimp [tot]; nlinarith
                        have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                        have hm2 : evalProg O'
                            (if wordToBool vc then inlineOracleAt qBody env.length t
                             else inlineOracleAt qBody env.length fbr) (env ++ extra)
                            (tot - 1 - sc') = some (vb, sb', qsb') := by
                          have hEq : (if wordToBool vc then inlineOracleAt qBody env.length t
                              else inlineOracleAt qBody env.length fbr) =
                              inlineOracleAt qBody env.length (if wordToBool vc then t else fbr) :=
                            by split_ifs <;> rfl
                          rw [hEq]
                          exact evalProg_fuel_mono (by omega) hev2
                        refine ⟨sc' + sb' + 1, qsc' ++ qsb', htot1, ?_⟩
                        rw [hpos, inlineOracleAt, evalProg]
                        simp [hm1, hm2, show sc' + sb' + 1 ≤ tot - 1 + 1 by omega]
            | letE v body =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O v env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vv, sv, qsv⟩; simp only [h1] at hev
                    cases h2 : evalProg O body (vv :: env) (f - sv) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vb, sb, qsb⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨sv', qsv', hsv', hev1⟩ :=
                          (ih f (by omega)).1 v env vv sv qsv hcl.1 h1
                            (fun q hq => hQmax q (by simp [hq]))
                        obtain ⟨sb', qsb', hsb', hev2⟩ :=
                          (ih (f - sv) (by omega)).1 body (vv :: env) vb sb qsb
                            (by simpa [List.length_cons] using hcl.2) h2
                            (fun q hq => hQmax q (by simp [hq]))
                        simp only [List.length_cons, List.cons_append] at hev2
                        set tot := (sv + sb + 1) * (Bq + 2)
                        have htot1 : sv' + sb' + 1 ≤ tot := by dsimp [tot]; nlinarith
                        have hpos : tot = (tot - 1) + 1 := by omega
                        have hsum : sv * (Bq + 2) + sb * (Bq + 2) + 1 ≤ tot := by
                          dsimp [tot]; nlinarith
                        have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                        have hm2 := evalProg_fuel_mono (f₂ := tot - 1 - sv') (by omega) hev2
                        refine ⟨sv' + sb' + 1, qsv' ++ qsb', htot1, ?_⟩
                        rw [hpos, inlineOracleAt, evalProg]
                        simp [hm1, hm2, show sv' + sb' + 1 ≤ tot - 1 + 1 by omega]
            | loopBits xs init step =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O xs env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vxs, sxs, qsxs⟩; simp only [h1] at hev
                    cases h2 : evalProg O init env (f - sxs) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨vinit, sinit, qsinit⟩; simp only [h2] at hev
                        cases h3 : evalLoop O step env vxs vinit (f - sxs - sinit) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨vres, sloop, qsloop⟩; simp only [h3] at hev
                            split_ifs at hev with hle
                            simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                            obtain ⟨sxs', qsxs', hsxs', hev1⟩ :=
                              (ih f (by omega)).1 xs env vxs sxs qsxs hcl.1.1 h1
                                (fun q hq => hQmax q (by simp [hq]))
                            obtain ⟨sinit', qsinit', hsinit', hev2⟩ :=
                              (ih (f - sxs) (by omega)).1 init env vinit sinit qsinit hcl.1.2 h2
                                (fun q hq => hQmax q (by simp [hq]))
                            obtain ⟨sloop', qsloop', hsloop', hev3⟩ :=
                              (ih (f - sxs - sinit) (by omega)).2 step env vxs vinit vres sloop
                                qsloop hcl.2 h3 (fun q hq => hQmax q (by simp [hq]))
                            set tot := (sxs + sinit + sloop + 1) * (Bq + 2)
                            have htot1 : sxs' + sinit' + sloop' + 1 ≤ tot := by
                              dsimp [tot]; nlinarith
                            have hpos : tot = (tot - 1) + 1 := by omega
                            have hsum : sxs * (Bq + 2) + sinit * (Bq + 2) + sloop * (Bq + 2) + 1 ≤
                                tot := by dsimp [tot]; nlinarith
                            have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                            have hm2 := evalProg_fuel_mono (f₂ := tot - 1 - sxs') (by omega) hev2
                            have hm3 := evalLoop_fuel_mono (f₂ := tot - 1 - sxs' - sinit')
                              (by omega) hev3
                            refine ⟨sxs' + sinit' + sloop' + 1, qsxs' ++ qsinit' ++ qsloop',
                              htot1, ?_⟩
                            rw [hpos, inlineOracleAt, evalProg]
                            simp [hm1, hm2, hm3,
                              show sxs' + sinit' + sloop' + 1 ≤ tot - 1 + 1 by omega]
            | oracleQuery q =>
                simp only [closedAt] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O q env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨vq, sq, qsq⟩; simp only [h1] at hev
                    split_ifs at hev with hle
                    simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                    obtain ⟨sq', qsq', hsq', hev1⟩ :=
                      (ih f (by omega)).1 q env vq sq qsq hcl h1
                        (fun q' hq' => hQmax q' (by simp [hq']))
                    have hvqLen : vq.length ≤ Qmax := hQmax vq (by simp)
                    obtain ⟨sAns, qsAns, hsAns, hevAns⟩ := hQ env vq hvqLen
                    set tot := (sq + 1) * (Bq + 2)
                    have htot1 : sq' + sAns + 1 ≤ tot := by dsimp [tot]; nlinarith
                    have hpos : tot = (tot - 1) + 1 := by omega
                    have hsum : sq * (Bq + 2) + Bq + 1 ≤ tot := by dsimp [tot]; nlinarith
                    have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                    have hm2 := evalProg_fuel_mono (f₂ := tot - 1 - sq') (by omega) hevAns
                    simp only [List.cons_append] at hm2
                    refine ⟨sq' + sAns + 1, qsq' ++ qsAns, htot1, ?_⟩
                    rw [hpos, inlineOracleAt, evalProg]
                    simp [hm1, hm2, show sq' + sAns + 1 ≤ tot - 1 + 1 by omega]
            | simProg codeE argE tblE budE =>
                simp only [closedAt, Bool.and_eq_true] at hcl
                simp only [evalProg] at hev
                cases h1 : evalProg O codeE env f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨codeW, s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalProg O argE env (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨argW, s₂, qs₂⟩; simp only [h2] at hev
                        cases h3 : evalProg O tblE env (f - s₁ - s₂) with
                        | none => simp [h3] at hev
                        | some r3 =>
                            rcases r3 with ⟨tblW, s₃, qs₃⟩; simp only [h3] at hev
                            cases h4 : evalProg O budE env (f - s₁ - s₂ - s₃) with
                            | none => simp [h4] at hev
                            | some r4 =>
                                rcases r4 with ⟨budW, s₄, qs₄⟩; simp only [h4] at hev
                                split_ifs at hev with hbud hle
                                simp only [Option.some.injEq, Prod.mk.injEq] at hev
                                rcases hev with ⟨rfl, rfl, rfl⟩
                                obtain ⟨s₁', qs₁', hs₁', hev1⟩ := (ih f (by omega)).1 codeE env
                                  codeW s₁ qs₁ hcl.1.1.1 h1 (fun q hq => hQmax q (by simp [hq]))
                                obtain ⟨s₂', qs₂', hs₂', hev2⟩ := (ih (f - s₁) (by omega)).1 argE
                                  env argW s₂ qs₂ hcl.1.1.2 h2 (fun q hq => hQmax q (by simp [hq]))
                                obtain ⟨s₃', qs₃', hs₃', hev3⟩ := (ih (f - s₁ - s₂) (by omega)).1
                                  tblE env tblW s₃ qs₃ hcl.1.2 h3
                                  (fun q hq => hQmax q (by simp [hq]))
                                obtain ⟨s₄', qs₄', hs₄', hev4⟩ :=
                                  (ih (f - s₁ - s₂ - s₃) (by omega)).1 budE env budW s₄ qs₄ hcl.2
                                    h4 (fun q hq => hQmax q (by simp [hq]))
                                set sPre := s₁ + s₂ + s₃ + s₄; set sPre' := s₁' + s₂' + s₃' + s₄'
                                set ovh := codeW.length + tblW.length + 5
                                set costSim := wordToNat budW + ovh +
                                  wordToNat budW * (tblW.length + 1)
                                set tot := (sPre + costSim + 1) * (Bq + 2)
                                have htot1 : sPre' + costSim + 1 ≤ tot := by
                                  dsimp [tot, sPre, sPre']; nlinarith
                                have hpos : tot = (tot - 1) + 1 := by omega
                                have hsum : s₁ * (Bq + 2) + s₂ * (Bq + 2) + s₃ * (Bq + 2) +
                                    s₄ * (Bq + 2) + costSim + 1 ≤ tot := by
                                  dsimp [tot, sPre]; nlinarith
                                have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                                have hm2 := evalProg_fuel_mono (f₂ := tot - 1 - s₁') (by omega) hev2
                                have hm3 := evalProg_fuel_mono (f₂ := tot - 1 - s₁' - s₂')
                                  (by omega) hev3
                                have hm4 := evalProg_fuel_mono (f₂ := tot - 1 - s₁' - s₂' - s₃')
                                  (by omega) hev4
                                have hbud'' : wordToNat budW + (codeW.length + tblW.length + 5) +
                                    wordToNat budW * (tblW.length + 1) ≤
                                    tot - 1 - (s₁' + s₂' + s₃' + s₄') := by
                                  dsimp [costSim, ovh, sPre'] at *; omega
                                have hle'' : s₁' + s₂' + s₃' + s₄' + (wordToNat budW +
                                    (codeW.length + tblW.length + 5) +
                                    wordToNat budW * (tblW.length + 1)) + 1 ≤ tot - 1 + 1 := by
                                  dsimp [costSim, ovh, sPre'] at *; omega
                                refine ⟨sPre' + costSim + 1, qs₁' ++ qs₂' ++ qs₃' ++ qs₄', htot1, ?_⟩
                                rw [hpos, inlineOracleAt, evalProg]
                                simp only [hm1, hm2, hm3, hm4, hbud'', ↓reduceDIte, hle'',
                                  ↓reduceIte]; rfl
      · intro step env xs acc out s qs hcl hev hQmax
        cases fuel with | zero => cases xs <;> simp [evalLoop] at hev | succ f =>
            cases xs with
            | nil =>
                simp only [evalLoop, Option.some.injEq, Prod.mk.injEq] at hev
                rcases hev with ⟨rfl, rfl, rfl⟩
                refine ⟨1, [], by omega, ?_⟩
                have hpos : 1 * (Bq + 2) = (Bq + 1) + 1 := by omega
                rw [hpos]; simp [evalLoop]
            | cons b bs =>
                simp only [evalLoop] at hev
                cases h1 : evalProg O step ([b] :: acc :: env) f with | none => simp [h1] at hev | some r1 =>
                    rcases r1 with ⟨acc', s₁, qs₁⟩; simp only [h1] at hev
                    cases h2 : evalLoop O step env bs acc' (f - s₁) with | none => simp [h2] at hev | some r2 =>
                        rcases r2 with ⟨res, s₂, qs₂⟩; simp only [h2] at hev
                        split_ifs at hev with hle
                        simp only [Option.some.injEq, Prod.mk.injEq] at hev; rcases hev with ⟨rfl, rfl, rfl⟩
                        obtain ⟨s₁', qs₁', hs₁', hev1⟩ :=
                          (ih f (by omega)).1 step ([b] :: acc :: env) acc' s₁ qs₁
                            (by simpa [List.length_cons, Nat.add_assoc] using hcl) h1
                            (fun q hq => hQmax q (by simp [hq]))
                        simp only [List.length_cons, List.cons_append] at hev1
                        obtain ⟨s₂', qs₂', hs₂', hev2⟩ :=
                          (ih (f - s₁) (by omega)).2 step env bs acc' res s₂ qs₂ hcl h2
                            (fun q hq => hQmax q (by simp [hq]))
                        set tot := (s₁ + s₂ + 1) * (Bq + 2)
                        have htot1 : s₁' + s₂' + 1 ≤ tot := by dsimp [tot]; nlinarith
                        have hpos : tot = (tot - 1) + 1 := by omega
                        have hsum : s₁ * (Bq + 2) + s₂ * (Bq + 2) + 1 ≤ tot := by
                          dsimp [tot]; nlinarith
                        have hm1 := evalProg_fuel_mono (f₂ := tot - 1) (by omega) hev1
                        have hm2 := evalLoop_fuel_mono (f₂ := tot - 1 - s₁') (by omega) hev2
                        refine ⟨s₁' + s₂' + 1, qs₁' ++ qs₂', htot1, ?_⟩
                        rw [hpos, evalLoop]
                        simp [hm1, hm2, show s₁' + s₂' + 1 ≤ tot - 1 + 1 by omega]

/-- Parametric syntactic oracle inlining theorem: replacing every `oracleQuery` by `qBody`
computing `[O q]` within `Bq` steps on all queries of length `≤ Qmax` preserves output with
step factor `Bq + 2`. -/
theorem evalProg_inlineOracleAt {O O' : Lang} {qBody : Nat → OracleProg}
    {extra : List Word} {Qmax Bq : Nat}
    (hQ : ∀ (env' : List Word) (q : Word), q.length ≤ Qmax →
      ∃ sq qsq, sq ≤ Bq ∧
        evalProg O' (qBody (env'.length + 1)) (q :: env' ++ extra) Bq = some ([O q], sq, qsq))
    {p : OracleProg} {env : List Word} {out : Word} {fuel s : Nat} {qs : List Word}
    (hcl : closedAt env.length p = true)
    (hev : evalProg O p env fuel = some (out, s, qs))
    (hQmax : ∀ q ∈ qs, q.length ≤ Qmax) :
    ∃ s' qs', s' ≤ s * (Bq + 2) ∧
      evalProg O' (inlineOracleAt qBody env.length p) (env ++ extra) (s * (Bq + 2)) =
        some (out, s', qs') :=
  (evalProg_inlineOracleAt_aux hQ fuel).1 p env out s qs hcl hev hQmax

/-- Closed oracle inlining (`extra = []`) when `qBody` depends only on `var 0`. -/
theorem evalProg_inlineOracle {O O' : Lang} {qBody : OracleProg} {Qmax Bq : Nat}
    (hclQ : closedAt 1 qBody = true)
    (hQ : ∀ q : Word, q.length ≤ Qmax →
      ∃ sq qsq, sq ≤ Bq ∧ evalProg O' qBody [q] Bq = some ([O q], sq, qsq))
    {p : OracleProg} {x out : Word} {fuel s : Nat} {qs : List Word}
    (hcl : closedAt 1 p = true)
    (hev : evalProg O p [x] fuel = some (out, s, qs))
    (hQmax : ∀ q ∈ qs, q.length ≤ Qmax) :
    ∃ s' qs', s' ≤ s * (Bq + 2) ∧
      evalProg O' (inlineOracleAt (fun _ => qBody) 1 p) [x] (s * (Bq + 2)) =
        some (out, s', qs') := by
  have hQ' : ∀ (env' : List Word) (q : Word), q.length ≤ Qmax →
      ∃ sq qsq, sq ≤ Bq ∧ evalProg O' qBody (q :: env' ++ []) Bq = some ([O q], sq, qsq) := by
    intro env' q hq
    obtain ⟨sq, qsq, hsq, hevq⟩ := hQ q hq
    refine ⟨sq, qsq, hsq, ?_⟩
    have hclE := evalProg_closedAt Bq O' qBody [q] env' hclQ
    simpa using hclE.trans hevq
  simpa using evalProg_inlineOracleAt (extra := []) (env := [x]) hQ' hcl hev hQmax



/-! ## Section 3: Concrete Complexity Classes (`PolyFn`, `InP`, `InNP`, `InCoNP`, `InE`, `IsPSelective`) -/

/-- Explicit monotone polynomial step bound `(n + 1) ^ c + c`. -/
def polyBound (c n : Nat) : Nat := (n + 1) ^ c + c

/-- Explicit single-exponential step bound `2 ^ (c * (n + 1))`. -/
def expBound (c n : Nat) : Nat := 2 ^ (c * (n + 1))

/-- `polyBound` is always positive. -/
theorem polyBound_pos (c n : Nat) : 1 ≤ polyBound c n := by
  unfold polyBound; have := Nat.one_le_pow c (n + 1) (by omega); omega

/-- `polyBound 1 n = n + 2`. -/
@[simp] theorem polyBound_one (n : Nat) : polyBound 1 n = n + 2 := by simp [polyBound]

/-- `polyBound` is monotone in its index `c`. -/
theorem polyBound_mono_c {c₁ c₂ : Nat} (h : c₁ ≤ c₂) (n : Nat) :
    polyBound c₁ n ≤ polyBound c₂ n := by
  unfold polyBound; have := Nat.pow_le_pow_right (by omega : 0 < n + 1) h; omega

/-- `polyBound` is monotone in the input length `n`. -/
theorem polyBound_mono_n (c : Nat) {n₁ n₂ : Nat} (h : n₁ ≤ n₂) :
    polyBound c n₁ ≤ polyBound c n₂ := by
  unfold polyBound; have := Nat.pow_le_pow_left (by omega : n₁ + 1 ≤ n₂ + 1) c; omega

/-- Linear dominance `n ≤ polyBound 1 n`. -/
theorem le_polyBound_one (n : Nat) : n ≤ polyBound 1 n := by simp

/-- Constant dominance `c ≤ polyBound c n`. -/
theorem const_le_polyBound (c n : Nat) : c ≤ polyBound c n := by unfold polyBound; omega

/-- Sum closure of `polyBound`. -/
theorem polyBound_add_le (c₁ c₂ : Nat) :
    ∃ c₃, ∀ n : Nat, polyBound c₁ n + polyBound c₂ n ≤ polyBound c₃ n := by
  refine ⟨c₁ + c₂ + 2, fun n => ?_⟩; unfold polyBound
  by_cases hn : n = 0
  · subst hn; simp; omega
  · have hk : 2 ≤ n + 1 := by omega
    have h1 := Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : c₁ ≤ c₁ + c₂ + 1)
    have h2 := Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : c₂ ≤ c₁ + c₂ + 1)
    have hp : (n + 1) ^ (c₁ + c₂ + 2) = (n + 1) ^ (c₁ + c₂ + 1) * (n + 1) := Nat.pow_succ ..
    have hm := Nat.mul_le_mul_left ((n + 1) ^ (c₁ + c₂ + 1)) hk; linarith

/-- Product closure of `polyBound`. -/
theorem polyBound_mul_le (c₁ c₂ : Nat) :
    ∃ c₃, ∀ n : Nat, polyBound c₁ n * polyBound c₂ n ≤ polyBound c₃ n := by
  refine ⟨(c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 2, fun n => ?_⟩; unfold polyBound
  by_cases hn : n = 0
  · subst hn; simp only [Nat.zero_add, one_pow]; nlinarith
  · have hk : 2 ≤ n + 1 := by omega
    have hc1 : c₁ ≤ (n + 1) ^ c₁ :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hk c₁)
    have hc2 : c₂ ≤ (n + 1) ^ c₂ :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hk c₂)
    have hprod : ((n + 1) ^ c₁ + c₁) * ((n + 1) ^ c₂ + c₂) ≤ 4 * (n + 1) ^ (c₁ + c₂) := by
      rw [Nat.pow_add]; nlinarith
    have h4 : 4 ≤ (n + 1) ^ 2 := by rw [sq]; nlinarith
    have hp : (n + 1) ^ (c₁ + c₂ + 2) = (n + 1) ^ (c₁ + c₂) * (n + 1) ^ 2 := Nat.pow_add ..
    have hm := Nat.mul_le_mul_left ((n + 1) ^ (c₁ + c₂)) h4
    have hmono := Nat.pow_le_pow_right (by omega : 0 < n + 1)
      (by omega : c₁ + c₂ + 2 ≤ (c₁ + 1) * (c₂ + 1) + c₁ + c₂ + 2)
    omega

/-- Composition closure of `polyBound`. -/
theorem polyBound_comp_le (c₁ c₂ : Nat) :
    ∃ c₃, ∀ n : Nat, polyBound c₁ (polyBound c₂ n) ≤ polyBound c₃ n := by
  refine ⟨(c₂ + 2) ^ c₁ + (c₂ + 2) * c₁ + c₁, fun n => ?_⟩; unfold polyBound
  by_cases hn : n = 0
  · subst hn; simp only [Nat.zero_add, one_pow]
    have h1 : (1 + c₂ + 1) ^ c₁ = (c₂ + 2) ^ c₁ := by ring_nf
    rw [h1]; omega
  · have hk : 2 ≤ n + 1 := by omega
    have hc2 : c₂ ≤ (n + 1) ^ c₂ :=
      le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left hk c₂)
    have h1 : 1 ≤ (n + 1) ^ c₂ := Nat.one_le_pow c₂ (n + 1) (by omega)
    have h3 : 3 ≤ (n + 1) ^ 2 := by rw [sq]; nlinarith
    have hbase : (n + 1) ^ c₂ + c₂ + 1 ≤ (n + 1) ^ (c₂ + 2) := by
      rw [Nat.pow_add]; have := Nat.mul_le_mul_left ((n + 1) ^ c₂) h3; omega
    have hpow : ((n + 1) ^ c₂ + c₂ + 1) ^ c₁ ≤ (n + 1) ^ ((c₂ + 2) * c₁) := by
      rw [Nat.pow_mul]; exact Nat.pow_le_pow_left hbase c₁
    have hmono := Nat.pow_le_pow_right (by omega : 0 < n + 1)
      (by omega : (c₂ + 2) * c₁ ≤ (c₂ + 2) ^ c₁ + (c₂ + 2) * c₁ + c₁)
    omega

/-- Every polynomial bound is dominated by a single-exponential `expBound`. -/
theorem polyBound_le_expBound (c : Nat) :
    ∃ e, ∀ n : Nat, polyBound c n ≤ expBound e n := by
  refine ⟨c + 1, fun n => ?_⟩; unfold polyBound expBound
  have hn : n + 1 ≤ 2 ^ (n + 1) := Nat.le_of_lt Nat.lt_two_pow_self
  have h1 : (n + 1) ^ c ≤ 2 ^ (c * (n + 1)) := by
    rw [Nat.mul_comm, Nat.pow_mul]; exact Nat.pow_le_pow_left hn c
  have hc : c ≤ 2 ^ (c * (n + 1)) := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_right c (by omega)))
  have h2 : 2 * 2 ^ (c * (n + 1)) ≤ 2 ^ ((c + 1) * (n + 1)) := by
    have : (c + 1) * (n + 1) = c * (n + 1) + (n + 1) := by ring
    rw [this, Nat.pow_add]
    have hge : 2 ≤ 2 ^ (n + 1) := by
      simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ n + 1)
    nlinarith
  omega

/-- Concrete polynomial-time computable word function (`PF`). -/
def PolyFn (f : Word → Word) : Prop :=
  ∃ (p : OracleProg) (c : Nat), oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ s, evalProg emptyOracle p [x] (polyBound c x.length) = some (f x, s, [])

/-- Every `PolyFn` has a polynomial output-length bound. -/
theorem polyFn_length_bound {f : Word → Word} (hf : PolyFn f) :
    ∃ c, ∀ x : Word, (f x).length ≤ polyBound c x.length := by
  rcases hf with ⟨p, c, _, _, hev⟩
  obtain ⟨c', hc'⟩ := polyBound_add_le 1 c
  refine ⟨c', fun x => ?_⟩; obtain ⟨s, hs⟩ := hev x
  have hlen := evalProg_output_length_le hs; have hst := evalProg_steps_le hs
  simp only [envMaxLen_cons, envMaxLen_nil, Nat.max_zero] at hlen
  have := le_polyBound_one x.length; have := hc' x.length; omega

/-- Concrete deterministic polynomial time (`P`). -/
def InP (L : Lang) : Prop :=
  ∃ f : Word → Word, PolyFn f ∧ ∀ x : Word, wordToBool (f x) = L x

/-- Concrete nondeterministic polynomial time (`NP`). -/
def InNP (L : Lang) : Prop :=
  ∃ (V : Word → Word) (c : Nat), PolyFn V ∧
    ∀ x : Word, L x = true ↔
      ∃ w : Word, w.length ≤ polyBound c x.length ∧ wordToBool (V (pairWord x w)) = true

/-- Concrete co-nondeterministic polynomial time (`co-NP`). -/
def InCoNP (L : Lang) : Prop := InNP (compLang L)

/-- Concrete deterministic linear-exponential time `E = DTIME(2^{O(n)})`. -/
def InE (L : Lang) : Prop :=
  ∃ (p : OracleProg) (c : Nat), oracleFree p = true ∧ closedAt 1 p = true ∧
    ∀ x : Word, ∃ out s,
      evalProg emptyOracle p [x] (expBound c x.length) = some (out, s, []) ∧ wordToBool out = L x

/-- Selector property for `B`: `sel x y ∈ {x, y}` and picks a member if either is in `B`. -/
def IsSelector (B : Lang) (sel : Word → Word → Word) : Prop :=
  ∀ x y : Word, (sel x y = x ∨ sel x y = y) ∧ (B x = true ∨ B y = true → B (sel x y) = true)

/-- Concrete `P`-selectivity (Selman 1979/1982): existence of a `PolyFn` selector for `B`. -/
def IsPSelective (B : Lang) : Prop :=
  ∃ sel : Word → Word → Word, PolyFn (fun w => sel (fstWord w) (sndWord w)) ∧ IsSelector B sel

/-- Extensionality for `PolyFn`. -/
theorem polyFn_of_eq {f g : Word → Word} (hf : PolyFn f) (h : ∀ x, f x = g x) : PolyFn g := by
  have heq : f = g := funext h; rwa [← heq]

/-- Identity function is in `PolyFn`. -/
theorem polyFn_id : PolyFn (fun x => x) := by
  refine ⟨.var 0, 1, rfl, rfl, fun x => ⟨1, ?_⟩⟩; rw [polyBound_one]; simp [evalProg]

/-- Constant word function is in `PolyFn`. -/
theorem polyFn_const (w : Word) : PolyFn (fun _ => w) := by
  refine ⟨.const w, w.length + 1, rfl, rfl, fun x => ⟨w.length + 1, ?_⟩⟩
  have hle := const_le_polyBound (w.length + 1) x.length
  have hpos : polyBound (w.length + 1) x.length = (polyBound (w.length + 1) x.length - 1) + 1 := by
    omega
  rw [hpos, evalProg]; simp [show w.length + 1 ≤ polyBound (w.length + 1) x.length - 1 + 1 by omega]

/-- Composition of two `PolyFn` functions is in `PolyFn`. -/
theorem polyFn_comp {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f (g x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩; rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨clen, hclen⟩ := polyFn_length_bound ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨c1, hc1⟩ := polyBound_comp_le cf clen; obtain ⟨c2, hc2⟩ := polyBound_add_le cg c1
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 1
  refine ⟨.letE pg pf, c3, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclg, closedAt_mono (by omega : 1 ≤ 2) pf hclf], fun x => ?_⟩
  obtain ⟨sg, hsg⟩ := hevg x; obtain ⟨sf, hsf⟩ := hevf (g x)
  have hsg_le := evalProg_steps_le hsg; have hsf_le := evalProg_steps_le hsf
  have hcf_le : polyBound cf (g x).length ≤ polyBound c1 x.length :=
    le_trans (polyBound_mono_n cf (hclen x)) (hc1 x.length)
  have htot : polyBound cg x.length + polyBound c1 x.length + 1 ≤ polyBound c3 x.length := by
    have := hc2 x.length; have := hc3 x.length; have := polyBound_pos 1 x.length; omega
  have hpos : polyBound c3 x.length = (polyBound c3 x.length - 1) + 1 := by omega
  have hevg' := evalProg_fuel_mono (f₂ := polyBound c3 x.length - 1) (by omega) hsg
  have hsf_env : evalProg emptyOracle pf [g x, x] (polyBound cf (g x).length) =
      some (f (g x), sf, []) := by
    simpa using (evalProg_closedAt (polyBound cf (g x).length) emptyOracle pf [g x] [x] hclf).trans
      hsf
  have hevf' := evalProg_fuel_mono (f₂ := polyBound c3 x.length - 1 - sg) (by omega) hsf_env
  refine ⟨sg + sf + 1, ?_⟩
  rw [hpos, evalProg]; simp [hevg', hevf', show sg + sf + 1 ≤ polyBound c3 x.length - 1 + 1 by omega]

/-- Unary primitive closure for `PolyFn`. -/
theorem polyFn_unary (op : UnaryOp) {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => evalUnaryOp op (f x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨clen, hclen⟩ := polyFn_length_bound ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cf clen; obtain ⟨c2, hc2⟩ := polyBound_add_le c1 1
  refine ⟨.unary op pf, c2, hoff, hclf, fun x => ?_⟩
  obtain ⟨sf, hsf⟩ := hevf x; have hsf_le := evalProg_steps_le hsf
  have hcost : unaryOpCost op (f x) ≤ (f x).length := by cases op <;> simp [unaryOpCost]
  have hlen := hclen x
  have htot : polyBound cf x.length + polyBound clen x.length + 1 ≤ polyBound c2 x.length := by
    have := hc1 x.length; have := hc2 x.length; have := polyBound_pos 1 x.length; omega
  have hpos : polyBound c2 x.length = (polyBound c2 x.length - 1) + 1 := by omega
  have hevf' := evalProg_fuel_mono (f₂ := polyBound c2 x.length - 1) (by omega) hsf
  refine ⟨sf + unaryOpCost op (f x) + 1, ?_⟩
  rw [hpos, evalProg]
  simp [hevf', show sf + unaryOpCost op (f x) + 1 ≤ polyBound c2 x.length - 1 + 1 by omega]

/-- Binary primitive closure for `PolyFn`. -/
theorem polyFn_binary (op : BinOp) {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => evalBinOp op (f x) (g x)) := by
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩; rcases hg with ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨clf, hclfL⟩ := polyFn_length_bound ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨clg, hclgL⟩ := polyFn_length_bound ⟨pg, cg, hofg, hclg, hevg⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cf cg; obtain ⟨c2, hc2⟩ := polyBound_add_le clf clf
  obtain ⟨c3, hc3⟩ := polyBound_add_le c2 clg; obtain ⟨c4, hc4⟩ := polyBound_add_le c1 c3
  obtain ⟨c5, hc5⟩ := polyBound_add_le c4 1
  refine ⟨.binary op pf pg, c5, by simp [oracleFree, hoff, hofg],
    by simp [closedAt, hclf, hclg], fun x => ?_⟩
  obtain ⟨sf, hsf⟩ := hevf x; obtain ⟨sg, hsg⟩ := hevg x
  have hsf_le := evalProg_steps_le hsf; have hsg_le := evalProg_steps_le hsg
  have hcost : binOpCost op (f x) (g x) ≤ 2 * (f x).length + (g x).length := by
    cases op <;> simp [binOpCost] <;> omega
  have hlf := hclfL x; have hlg := hclgL x
  have htot : polyBound cf x.length + polyBound cg x.length +
      (2 * polyBound clf x.length + polyBound clg x.length) + 1 ≤ polyBound c5 x.length := by
    have := hc1 x.length; have := hc2 x.length; have := hc3 x.length
    have := hc4 x.length; have := hc5 x.length; have := polyBound_pos 1 x.length; omega
  have hpos : polyBound c5 x.length = (polyBound c5 x.length - 1) + 1 := by omega
  have hevf' := evalProg_fuel_mono (f₂ := polyBound c5 x.length - 1) (by omega) hsf
  have hevg' := evalProg_fuel_mono (f₂ := polyBound c5 x.length - 1 - sf) (by omega) hsg
  refine ⟨sf + sg + binOpCost op (f x) (g x) + 1, ?_⟩
  rw [hpos, evalProg]
  simp [hevf', hevg',
    show sf + sg + binOpCost op (f x) (g x) + 1 ≤ polyBound c5 x.length - 1 + 1 by omega]

/-- Conditional branching closure for `PolyFn`. -/
theorem polyFn_ite {fc ft ff : Word → Word} (hc : PolyFn fc) (ht : PolyFn ft) (hf : PolyFn ff) :
    PolyFn (fun x => if wordToBool (fc x) then ft x else ff x) := by
  rcases hc with ⟨pc, cc, hofc, hclc, hevc⟩; rcases ht with ⟨pt, ct, hoft, hclt, hevt⟩
  rcases hf with ⟨pf, cf, hoff, hclf, hevf⟩
  obtain ⟨c1, hc1⟩ := polyBound_add_le cc (max ct cf); obtain ⟨c2, hc2⟩ := polyBound_add_le c1 1
  refine ⟨.ite pc pt pf, c2, by simp [oracleFree, hofc, hoft, hoff],
    by simp [closedAt, hclc, hclt, hclf], fun x => ?_⟩
  obtain ⟨sc, hsc⟩ := hevc x; have hsc_le := evalProg_steps_le hsc
  have htot : polyBound cc x.length + polyBound (max ct cf) x.length + 1 ≤ polyBound c2 x.length :=
    by have := hc1 x.length; have := hc2 x.length; have := polyBound_pos 1 x.length; omega
  have hpos : polyBound c2 x.length = (polyBound c2 x.length - 1) + 1 := by omega
  have hevc' := evalProg_fuel_mono (f₂ := polyBound c2 x.length - 1) (by omega) hsc
  cases hb : wordToBool (fc x) with
  | true =>
      obtain ⟨st, hst⟩ := hevt x; have hst_le := evalProg_steps_le hst
      have := polyBound_mono_c (Nat.le_max_left ct cf) x.length
      have hevt' := evalProg_fuel_mono (f₂ := polyBound c2 x.length - 1 - sc) (by omega) hst
      refine ⟨sc + st + 1, ?_⟩
      rw [hpos, evalProg]; simp [hevc', hb, hevt',
        show sc + st + 1 ≤ polyBound c2 x.length - 1 + 1 by omega]
  | false =>
      obtain ⟨sf, hsf⟩ := hevf x; have hsf_le := evalProg_steps_le hsf
      have := polyBound_mono_c (Nat.le_max_right ct cf) x.length
      have hevf' := evalProg_fuel_mono (f₂ := polyBound c2 x.length - 1 - sc) (by omega) hsf
      refine ⟨sc + sf + 1, ?_⟩
      rw [hpos, evalProg]; simp [hevc', hb, hevf',
        show sc + sf + 1 ≤ polyBound c2 x.length - 1 + 1 by omega]

/-- `fstWord` combinator for `PolyFn`. -/
theorem polyFn_fst {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => fstWord (f x)) :=
  polyFn_unary .fstW hf

/-- `sndWord` combinator for `PolyFn`. -/
theorem polyFn_snd {f : Word → Word} (hf : PolyFn f) : PolyFn (fun x => sndWord (f x)) :=
  polyFn_unary .sndW hf

/-- `pairWord` combinator for `PolyFn`. -/
theorem polyFn_pair {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => pairWord (f x) (g x)) := polyFn_binary .pairW hf hg

/-- `append` combinator for `PolyFn`. -/
theorem polyFn_append {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => f x ++ g x) := polyFn_binary .appendW hf hg

/-- Word equality combinator for `PolyFn`. -/
theorem polyFn_eqWord {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [f x == g x]) := polyFn_binary .eqWord hf hg

/-- Lexicographic order combinator for `PolyFn`. -/
theorem polyFn_lexLe {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [lexLe (f x) (g x)]) := polyFn_binary .lexLeW hf hg

/-- Boolean negation combinator for `PolyFn`. -/
theorem polyFn_notBool {p : Word → Bool} (hp : PolyFn (fun x => [p x])) :
    PolyFn (fun x => [!p x]) :=
  polyFn_of_eq (polyFn_ite hp (polyFn_const [false]) (polyFn_const [true]))
    (fun x => by cases p x <;> rfl)

/-- Boolean conjunction combinator for `PolyFn`. -/
theorem polyFn_andBool {p q : Word → Bool}
    (hp : PolyFn (fun x => [p x])) (hq : PolyFn (fun x => [q x])) :
    PolyFn (fun x => [p x && q x]) :=
  polyFn_of_eq (polyFn_ite hp hq (polyFn_const [false])) (fun x => by cases p x <;> rfl)

/-- Boolean disjunction combinator for `PolyFn`. -/
theorem polyFn_orBool {p q : Word → Bool}
    (hp : PolyFn (fun x => [p x])) (hq : PolyFn (fun x => [q x])) :
    PolyFn (fun x => [p x || q x]) :=
  polyFn_of_eq (polyFn_ite hp (polyFn_const [true]) hq) (fun x => by cases p x <;> rfl)

/-- Leading-bit extraction `[wordToBool (f x)]` in `PolyFn`. -/
theorem polyFn_toBoolWord {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => [wordToBool (f x)]) :=
  polyFn_of_eq (polyFn_ite hf (polyFn_const [true]) (polyFn_const [false]))
    (fun x => by cases wordToBool (f x) <;> rfl)

private theorem evalProg_var {A : Lang} {i f : Nat} {env : List Word} (hf : 1 ≤ f) :
    evalProg A (.var i) env f = some (env.getD i [], 1, []) := by
  cases f with | zero => omega | succ _ => simp [evalProg]

/-- Generic indexed polynomial-time bit-loop fold combinator (`loopBits`), tracking step index
`k < (fxs x).length` and invariant `P x k acc`. -/
theorem polyFn_loopFold_idx {fxs finit : Word → Word} {step : Word → Bool → Word → Word}
    {P : Word → Nat → Word → Prop} {cA : Nat}
    (hxs : PolyFn fxs) (hinit : PolyFn finit)
    (hstep : PolyFn (fun w => step (fstWord w) (wordToBool (fstWord (sndWord w)))
      (sndWord (sndWord w))))
    (hInitP : ∀ x, P x 0 (finit x) ∧ (finit x).length ≤ polyBound cA x.length)
    (hStepP : ∀ x k b acc, k < (fxs x).length → P x k acc →
      P x (k + 1) (step x b acc) ∧ (step x b acc).length ≤ polyBound cA x.length) :
    PolyFn (fun x => (fxs x).foldl (fun acc b => step x b acc) (finit x)) := by
  rcases hxs with ⟨pxs, cxs, hofxs, hclxs, hevxs⟩
  rcases hinit with ⟨pinit, cinit, hofinit, hclinit, hevinit⟩
  rcases hstep with ⟨pstep, cstep, hofstep, hclstep, hevstep⟩
  obtain ⟨clxs, hclxsL⟩ := polyFn_length_bound ⟨pxs, cxs, hofxs, hclxs, hevxs⟩
  let argExpr : OracleProg := .pairE (.var 2) (.pairE (.var 0) (.var 1))
  let bodyProg : OracleProg := .letE argExpr pstep
  obtain ⟨cLen1, hcLen1⟩ := polyBound_add_le 1 1; obtain ⟨cLen2, hcLen2⟩ := polyBound_add_le cLen1 cA
  obtain ⟨cLen3, hcLen3⟩ := polyBound_add_le cLen2 4; obtain ⟨cB1, hcB1⟩ := polyBound_comp_le cstep cLen3
  obtain ⟨cB2, hcB2⟩ := polyBound_add_le cB1 cLen3; obtain ⟨cB3, hcB3⟩ := polyBound_add_le cB2 cLen3
  obtain ⟨cB, hcB⟩ := polyBound_add_le cB3 16; obtain ⟨cLoop, hcLoop⟩ := polyBound_mul_le clxs cB
  obtain ⟨cLoop2, hcLoop2⟩ := polyBound_add_le cLoop cLoop
  obtain ⟨cT1, hcT1⟩ := polyBound_add_le cxs cinit; obtain ⟨cT2, hcT2⟩ := polyBound_add_le cT1 cLoop2
  obtain ⟨cT, hcT⟩ := polyBound_add_le cT2 4
  have hofAll : oracleFree (.loopBits pxs pinit bodyProg) = true := by
    simp [oracleFree, hofxs, hofinit, hofstep, bodyProg, argExpr]
  refine ⟨.loopBits pxs pinit bodyProg, cT, hofAll,
    by simp [closedAt, hclxs, hclinit, bodyProg, argExpr,
        closedAt_mono (by omega : 1 ≤ 4) pstep hclstep], fun x => ?_⟩
  set B := polyBound cB x.length
  have hStepEv : ∀ (k : Nat) (b : Bool) (acc : Word), k < (fxs x).length →
      (P x k acc ∧ acc.length ≤ polyBound cA x.length) →
      (P x (k + 1) (step x b acc) ∧ (step x b acc).length ≤ polyBound cA x.length) ∧
      ∃ s qs, s ≤ B ∧
        evalProg emptyOracle bodyProg ([b] :: acc :: [x]) B = some (step x b acc, s, qs) := by
    intro k b acc hlt ⟨hPa, haccL⟩
    refine ⟨hStepP x k b acc hlt hPa, ?_⟩
    set arg := pairWord x (pairWord [b] acc)
    have hargL : arg.length ≤ polyBound cLen3 x.length := by
      have := le_polyBound_one x.length; have := hcLen1 x.length; have := hcLen2 x.length
      have := hcLen3 x.length; have := const_le_polyBound 4 x.length
      simp only [arg, pairWord_length, List.length_singleton]; omega
    obtain ⟨ss, hss⟩ := hevstep arg; have hss_le := evalProg_steps_le hss
    have hss_b : polyBound cstep arg.length ≤ polyBound cB1 x.length :=
      le_trans (polyBound_mono_n cstep hargL) (hcB1 x.length)
    have hB_ge : polyBound cB1 x.length + 2 * polyBound cLen3 x.length + 16 ≤ B := by
      have := hcB2 x.length; have := hcB3 x.length; have := hcB x.length
      have := const_le_polyBound 16 x.length; omega
    have hBpos : B = (B - 1) + 1 := by omega
    have hss_env : evalProg emptyOracle pstep (arg :: [b] :: acc :: [x])
        (polyBound cstep arg.length) = some (step x b acc, ss, []) := by
      simpa [arg] using (evalProg_closedAt (polyBound cstep arg.length) emptyOracle pstep [arg]
        ([b] :: acc :: [x]) hclstep).trans hss
    set sArg1 := 1 + 1 + (2 * 1 + acc.length) + 1
    have hinner : evalProg emptyOracle (.pairE (.var 0) (.var 1)) ([b] :: acc :: [x])
        (B - 2 - 1) = some (pairWord [b] acc, sArg1, []) := by
      have hp : B - 2 - 1 = (B - 4) + 1 := by omega
      rw [hp, evalProg]
      simp only [evalProg_var (by omega : 1 ≤ B - 4), evalProg_var (by omega : 1 ≤ B - 4 - 1),
        List.getD_cons_zero, List.getD_cons_succ, binOpCost, evalBinOp, List.length_singleton,
        List.append_nil]
      have hle : sArg1 ≤ B - 4 + 1 := by
        have := hcLen2 x.length; have := hcLen3 x.length; simp only [sArg1]; omega
      simp [sArg1, hle]
    set sArg := 1 + sArg1 + (2 * x.length + (pairWord [b] acc).length) + 1
    have hargEv : evalProg emptyOracle argExpr ([b] :: acc :: [x]) (B - 1) = some (arg, sArg, []) :=
      by
        have hp : B - 1 = (B - 2) + 1 := by omega
        rw [hp, evalProg]
        simp only [evalProg_var (by omega : 1 ≤ B - 2), List.getD_cons_succ, List.getD_cons_zero,
          hinner, binOpCost, evalBinOp, List.append_nil, arg]
        have hleA : 1 + sArg1 + (2 * x.length + (pairWord [b] acc).length) + 1 ≤ B - 2 + 1 := by
          simp only [sArg1, pairWord_length, List.length_singleton]
          have := le_polyBound_one x.length; have := hcLen1 x.length; have := hcLen2 x.length
          have := hcLen3 x.length; omega
        simp only [hleA, ↓reduceIte]; rfl
    have htotB : sArg + polyBound cstep arg.length + 1 ≤ B := by
      simp only [sArg, sArg1, pairWord_length, List.length_singleton]
      have := le_polyBound_one x.length; have := hcLen1 x.length; have := hcLen2 x.length
      have := hcLen3 x.length; omega
    have htotS : sArg + ss + 1 ≤ B := by omega
    have hmBody := evalProg_fuel_mono (f₂ := B - 1 - sArg) (by omega) hss_env
    refine ⟨sArg + ss + 1, [], htotS, ?_⟩
    rw [hBpos, evalProg]; simp [hargEv, hmBody, show sArg + ss + 1 ≤ B - 1 + 1 by omega]
  obtain ⟨sxs, hsxs⟩ := hevxs x; obtain ⟨sinit, hsinit⟩ := hevinit x
  obtain ⟨sloop, qsloop, hsloop, hloop⟩ :=
    evalLoop_bound_idx hStepEv (fxs x) (finit x) 0 (by simp) (hInitP x)
  have hsxs_le := evalProg_steps_le hsxs; have hsinit_le := evalProg_steps_le hsinit
  have hxsL := hclxsL x
  have hclxs_le : polyBound clxs x.length ≤ polyBound cLoop x.length := by
    have := hcLoop x.length; have := polyBound_pos cB x.length
    have : polyBound clxs x.length * 1 ≤ polyBound clxs x.length * polyBound cB x.length :=
      Nat.mul_le_mul_left _ this
    omega
  have hloop_b : (fxs x).length * (B + 1) + 1 ≤ polyBound cLoop2 x.length + 1 := by
    have hm1 : (fxs x).length * B ≤ polyBound clxs x.length * B := Nat.mul_le_mul_right B hxsL
    have hm2 : polyBound clxs x.length * B ≤ polyBound cLoop x.length := hcLoop x.length
    have hm3 := hcLoop2 x.length
    have hmul : (fxs x).length * (B + 1) = (fxs x).length * B + (fxs x).length := by ring
    omega
  have htot : polyBound cxs x.length + polyBound cinit x.length +
      polyBound cLoop2 x.length + 2 ≤ polyBound cT x.length := by
    have := hcT1 x.length; have := hcT2 x.length; have := hcT x.length
    have := const_le_polyBound 4 x.length; omega
  have hpos : polyBound cT x.length = (polyBound cT x.length - 1) + 1 := by omega
  have hxs' := evalProg_fuel_mono (f₂ := polyBound cT x.length - 1) (by omega) hsxs
  have hinit' := evalProg_fuel_mono (f₂ := polyBound cT x.length - 1 - sxs) (by omega) hsinit
  have hloop' := evalLoop_fuel_mono (f₂ := polyBound cT x.length - 1 - sxs - sinit) (by omega) hloop
  have hEv : evalProg emptyOracle (.loopBits pxs pinit bodyProg) [x] (polyBound cT x.length) =
      some ((fxs x).foldl (fun acc b => step x b acc) (finit x), sxs + sinit + sloop + 1, qsloop) :=
    by
      rw [hpos, evalProg]
      simp [hxs', hinit', hloop', show sxs + sinit + sloop + 1 ≤ polyBound cT x.length - 1 + 1
        by omega]
  have hqNil := evalProg_oracleFree_queries _ _ _ _ _ _ _ hofAll hEv
  subst hqNil; exact ⟨sxs + sinit + sloop + 1, hEv⟩

/-- Unindexed special case of `polyFn_loopFold_idx`. -/
theorem polyFn_loopFold {fxs finit : Word → Word} {step : Word → Bool → Word → Word}
    {P : Word → Word → Prop} {cA : Nat}
    (hxs : PolyFn fxs) (hinit : PolyFn finit)
    (hstep : PolyFn (fun w => step (fstWord w) (wordToBool (fstWord (sndWord w)))
      (sndWord (sndWord w))))
    (hInitP : ∀ x, P x (finit x) ∧ (finit x).length ≤ polyBound cA x.length)
    (hStepP : ∀ x b acc, P x acc →
      P x (step x b acc) ∧ (step x b acc).length ≤ polyBound cA x.length) :
    PolyFn (fun x => (fxs x).foldl (fun acc b => step x b acc) (finit x)) :=
  polyFn_loopFold_idx (P := fun x _ acc => P x acc) hxs hinit hstep hInitP
    (fun x _ b acc _ h => hStepP x b acc h)

private theorem decodeWordListAux_none :
    ∀ (k : Nat) (rem : Word), unpairWord rem = none → decodeWordListAux k rem = []
  | 0, _, _ => rfl
  | _ + 1, _, h => by simp [decodeWordListAux, h]

private theorem unpairWord_is_pair_iff (rem : Word) :
    (rem == pairWord (fstWord rem) (sndWord rem)) = true ↔
      ∃ u rest, unpairWord rem = some (u, rest) := by
  simp only [beq_iff_eq]
  constructor
  · intro heq; refine ⟨fstWord rem, sndWord rem, ?_⟩
    conv_lhs => rw [heq]; exact unpairWord_pairWord ..
  · rintro ⟨u, rest, hu⟩
    have h1 : fstWord rem = u := by simp [fstWord, hu]
    have h2 : sndWord rem = rest := by simp [sndWord, hu]
    rw [h1, h2]; exact unpairWord_sound hu

/-- Generic indexed polynomial-time word-list fold over `decodeWordList (flist x)`, tracking
processed element count `k` and remaining-suffix length `remLen` (`remLen + k ≤ (flist x).length`). -/
theorem polyFn_wordList_fold_idx {flist finit : Word → Word} {step : Word → Word → Word → Word}
    {P : Word → Nat → Nat → Word → Prop} {cA : Nat}
    (hlist : PolyFn flist) (hinit : PolyFn finit)
    (hstep : PolyFn (fun w => step (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))))
    (hInitP : ∀ x, P x 0 (flist x).length (finit x) ∧ (finit x).length ≤ polyBound cA x.length)
    (hStepP : ∀ (x : Word) (k remLen : Nat) (u rest acc : Word), remLen = 2 * u.length + rest.length + 1 →
      remLen + k ≤ (flist x).length → P x k remLen acc →
      P x (k + 1) rest.length (step x u acc) ∧ (step x u acc).length ≤ polyBound cA x.length) :
    PolyFn (fun x => (decodeWordList (flist x)).foldl (fun acc u => step x u acc) (finit x)) := by
  obtain ⟨cL, hcL⟩ := polyFn_length_bound hlist
  obtain ⟨cS1, hcS1⟩ := polyBound_add_le cL cL; obtain ⟨cS2, hcS2⟩ := polyBound_add_le cS1 cA
  obtain ⟨cS, hcS⟩ := polyBound_add_le cS2 1
  let bStep : Word → Bool → Word → Word := fun x _ st =>
    let rem := fstWord st; let acc := sndWord st
    if rem == pairWord (fstWord rem) (sndWord rem) then
      pairWord (sndWord rem) (step x (fstWord rem) acc)
    else st
  have hStepFn : PolyFn (fun w => bStep (fstWord w) (wordToBool (fstWord (sndWord w)))
      (sndWord (sndWord w))) := by
    have hX := polyFn_fst polyFn_id; have hSt := polyFn_snd (polyFn_snd polyFn_id)
    have hRem := polyFn_fst hSt; have hAcc := polyFn_snd hSt
    have hCond := polyFn_eqWord hRem (polyFn_pair (polyFn_fst hRem) (polyFn_snd hRem))
    have hNext : PolyFn (fun w => step (fstWord w) (fstWord (fstWord (sndWord (sndWord w))))
        (sndWord (sndWord (sndWord w)))) :=
      polyFn_of_eq (polyFn_comp hstep (polyFn_pair hX (polyFn_pair (polyFn_fst hRem) hAcc)))
        (fun w => by simp)
    exact polyFn_of_eq (polyFn_ite hCond (polyFn_pair (polyFn_snd hRem) hNext) hSt)
      (fun w => by simp [bStep])
  let Inv : Word → Word → Prop := fun x st =>
    ∃ rem k acc, st = pairWord rem acc ∧ rem.length + k ≤ (flist x).length ∧
      P x k rem.length acc ∧ acc.length ≤ polyBound cA x.length
  have hLenInv : ∀ (x rem acc : Word), rem.length ≤ (flist x).length →
      acc.length ≤ polyBound cA x.length → (pairWord rem acc).length ≤ polyBound cS x.length := by
    intro x rem acc hrem hacc
    have := hcL x; have := hcS1 x.length; have := hcS2 x.length; have := hcS x.length
    have := polyBound_pos 1 x.length; simp only [pairWord_length]; omega
  have hFold := polyFn_loopFold (P := Inv) (cA := cS) hlist (polyFn_pair hlist hinit) hStepFn
    (fun x => ⟨⟨flist x, 0, finit x, rfl, by simp, hInitP x⟩,
      hLenInv x _ _ le_rfl (hInitP x).2⟩)
    (fun x _ st ⟨rem, k, acc, hst, hremL, hPa, haccL⟩ => by
      subst hst; simp only [bStep, fstWord_pairWord, sndWord_pairWord]
      cases hc : (rem == pairWord (fstWord rem) (sndWord rem)) with
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨rem, k, acc, rfl, hremL, hPa, haccL⟩, hLenInv x rem acc (by omega) haccL⟩
      | true =>
          simp only [↓reduceIte]
          obtain ⟨u, rest, hu⟩ := (unpairWord_is_pair_iff rem).mp hc
          have h1 : fstWord rem = u := by simp [fstWord, hu]
          have h2 : sndWord rem = rest := by simp [sndWord, hu]
          have hremLen : rem.length = 2 * u.length + rest.length + 1 := by
            rw [unpairWord_sound hu, pairWord_length]
          have hstP := hStepP x k rem.length u rest acc hremLen hremL hPa
          rw [h1, h2]
          exact ⟨⟨rest, k + 1, step x u acc, rfl, by omega, hstP⟩,
            hLenInv x rest _ (by omega) hstP.2⟩)
  have hEq : ∀ (x xs rem acc : Word),
      sndWord (xs.foldl (fun st b => bStep x b st) (pairWord rem acc)) =
        (decodeWordListAux xs.length rem).foldl (fun a u => step x u a) acc := by
    intro x xs; induction xs with
    | nil => intro rem acc; simp [decodeWordListAux]
    | cons b bs ih =>
        intro rem acc; simp only [List.foldl_cons, List.length_cons, decodeWordListAux]
        cases hu : unpairWord rem with
        | none =>
            have hcf : (rem == pairWord (fstWord rem) (sndWord rem)) = false := by
              cases hb : (rem == pairWord (fstWord rem) (sndWord rem)) with
              | false => rfl
              | true => obtain ⟨u, rest, h⟩ := (unpairWord_is_pair_iff rem).mp hb
                        rw [hu] at h; cases h
            simp only [bStep, fstWord_pairWord, hcf, Bool.false_eq_true, ↓reduceIte, List.foldl_nil]
            rw [ih rem acc, decodeWordListAux_none bs.length rem hu]; rfl
        | some p =>
            rcases p with ⟨u, rest⟩
            have hct := (unpairWord_is_pair_iff rem).mpr ⟨u, rest, hu⟩
            have h1 : fstWord rem = u := by simp [fstWord, hu]
            have h2 : sndWord rem = rest := by simp [sndWord, hu]
            have hstepEq : bStep x b (pairWord rem acc) = pairWord rest (step x u acc) := by
              dsimp only [bStep]; rw [fstWord_pairWord, sndWord_pairWord, hct]
              simp only [↓reduceIte, h1, h2]
            rw [hstepEq, List.foldl_cons]; exact ih rest (step x u acc)
  exact polyFn_of_eq (polyFn_snd hFold) (fun x => by
    simpa [decodeWordList] using hEq x (flist x) (flist x) (finit x))

/-- Unindexed special case of `polyFn_wordList_fold_idx`. -/
theorem polyFn_wordList_fold {flist finit : Word → Word} {step : Word → Word → Word → Word}
    {P : Word → Word → Prop} {cA : Nat}
    (hlist : PolyFn flist) (hinit : PolyFn finit)
    (hstep : PolyFn (fun w => step (fstWord w) (fstWord (sndWord w)) (sndWord (sndWord w))))
    (hInitP : ∀ x, P x (finit x) ∧ (finit x).length ≤ polyBound cA x.length)
    (hStepP : ∀ x u acc, P x acc → u.length ≤ (flist x).length →
      P x (step x u acc) ∧ (step x u acc).length ≤ polyBound cA x.length) :
    PolyFn (fun x => (decodeWordList (flist x)).foldl (fun acc u => step x u acc) (finit x)) :=
  polyFn_wordList_fold_idx (P := fun x _ _ acc => P x acc) hlist hinit hstep hInitP
    (fun x _ _ u _ acc hlen hsum hP => hStepP x u acc hP (by omega))

/-- `List.replicate (polyBound c x.length) false` is computable in `PolyFn`. -/
theorem polyFn_polyRep (c : Nat) :
    PolyFn (fun x => List.replicate (polyBound c x.length) false) := by
  have hPow : ∀ k : Nat, PolyFn (fun x => List.replicate ((x.length + 1) ^ k) false) := by
    intro k; induction k with
    | zero => simpa using polyFn_const [false]
    | succ k ih =>
        obtain ⟨cK, hcK⟩ := polyFn_length_bound ih; obtain ⟨cA, hcA⟩ := polyBound_mul_le 1 cK
        have hStep : PolyFn (fun w => sndWord (sndWord w) ++
            List.replicate (((fstWord w).length + 1) ^ k) false) :=
          polyFn_append (polyFn_snd (polyFn_snd polyFn_id)) (polyFn_comp ih (polyFn_fst polyFn_id))
        have hCons : PolyFn (fun x => false :: x) :=
          polyFn_of_eq (polyFn_unary (.consBit false) polyFn_id) (fun _ => rfl)
        have hFold := polyFn_loopFold_idx
          (step := fun x _ acc => acc ++ List.replicate ((x.length + 1) ^ k) false)
          (P := fun x m acc => acc = List.replicate (m * (x.length + 1) ^ k) false) (cA := cA)
          hCons (polyFn_const []) hStep
          (fun _ => ⟨by simp, by simp⟩)
          (fun x m _ acc hm hacc => by
            subst hacc
            have hrep : List.replicate (m * (x.length + 1) ^ k) false ++
                List.replicate ((x.length + 1) ^ k) false =
                List.replicate ((m + 1) * (x.length + 1) ^ k) false := by
              rw [← List.replicate_add]; congr 1; ring
            have h1 : m + 1 ≤ polyBound 1 x.length := by simp at hm ⊢; omega
            have h2 : (x.length + 1) ^ k ≤ polyBound cK x.length := by simpa using hcK x
            refine ⟨hrep, ?_⟩
            rw [hrep, List.length_replicate]
            exact le_trans (Nat.mul_le_mul h1 h2) (hcA x.length))
        have hRun : ∀ (x xs : Word) (m : Nat),
            xs.foldl (fun acc _ => acc ++ List.replicate ((x.length + 1) ^ k) false)
              (List.replicate (m * (x.length + 1) ^ k) false) =
              List.replicate ((m + xs.length) * (x.length + 1) ^ k) false := by
          intro x xs; induction xs with
          | nil => intro m; simp
          | cons _ bs ih =>
              intro m; simp only [List.foldl_cons, List.length_cons]
              have hrep : List.replicate (m * (x.length + 1) ^ k) false ++
                  List.replicate ((x.length + 1) ^ k) false =
                  List.replicate ((m + 1) * (x.length + 1) ^ k) false := by
                rw [← List.replicate_add]; congr 1; ring
              rw [hrep, ih (m + 1)]; congr 1; ring
        exact polyFn_of_eq hFold (fun x => by
          have h0 := hRun x (false :: x) 0
          simp only [Nat.zero_mul, List.replicate_zero, Nat.zero_add, List.length_cons] at h0
          simpa [Nat.pow_succ, Nat.mul_comm] using h0)
  exact polyFn_of_eq (polyFn_append (hPow c) (polyFn_const (List.replicate c false))) (fun x => by
    simp only [polyBound, List.replicate_add])

/-- `natToWord (polyBound c x.length)` is computable in `PolyFn`. -/
theorem polyFn_polyBudgetWord (c : Nat) :
    PolyFn (fun x => natToWord (polyBound c x.length)) := by
  have hSucc : PolyFn (fun w => succWord (sndWord (sndWord w))) :=
    polyFn_of_eq (polyFn_unary .succW (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hFold := polyFn_loopFold_idx
    (step := fun _ _ acc => succWord acc)
    (P := fun _ m acc => acc.length ≤ m) (cA := c)
    (polyFn_polyRep c) (polyFn_const []) hSucc
    (fun _ => ⟨by simp, by simp⟩)
    (fun x m _ acc hm hacc => by
      have hs := succWord_length_le acc; simp only [List.length_replicate] at hm
      exact ⟨by omega, by omega⟩)
  have hRun : ∀ (xs : Word) (n : Nat), xs.foldl (fun acc _ => succWord acc) (natToWord n) =
      natToWord (n + xs.length) := by
    intro xs; induction xs with
    | nil => intro n; simp
    | cons _ bs ih =>
        intro n; simp only [List.foldl_cons, List.length_cons, ← natToWord_succ, ih (n + 1)]
        congr 1; omega
  exact polyFn_of_eq hFold (fun x => by
    simpa [natToWord] using hRun (List.replicate (polyBound c x.length) false) 0)

/-- Length comparison `[decide ((f x).length ≤ (g x).length)]` is computable in `PolyFn`. -/
theorem polyFn_lenLe {f g : Word → Word} (hf : PolyFn f) (hg : PolyFn g) :
    PolyFn (fun x => [decide ((f x).length ≤ (g x).length)]) := by
  obtain ⟨cg, hcg⟩ := polyFn_length_bound hg; obtain ⟨cA, hcA⟩ := polyBound_add_le cg 1
  have hInit : PolyFn (fun x => true :: g x) :=
    polyFn_of_eq (polyFn_unary (.consBit true) hg) (fun _ => rfl)
  have hTail : PolyFn (fun w => (sndWord (sndWord w)).tail) :=
    polyFn_of_eq (polyFn_unary .tailW (polyFn_snd (polyFn_snd polyFn_id))) (fun _ => rfl)
  have hFold := polyFn_loopFold
    (step := fun _ _ acc => acc.tail)
    (P := fun x acc => acc.length ≤ (g x).length + 1) (cA := cA)
    hf hInit hTail
    (fun x => by
      have := hcg x; have := hcA x.length; have := polyBound_pos 1 x.length
      exact ⟨by simp, by simp; omega⟩)
    (fun x _ acc hacc => by
      have := hcg x; have := hcA x.length; have := polyBound_pos 1 x.length
      cases acc with
      | nil => exact ⟨by simp, by simp⟩
      | cons _ tl => simp at hacc ⊢; exact ⟨by omega, by omega⟩)
  have hDrop : ∀ (u v : Word), u.foldl (fun acc _ => acc.tail) v = v.drop u.length := by
    intro u; induction u with
    | nil => intro v; simp
    | cons _ us ih => intro v; simp only [List.foldl_cons, List.length_cons, ih]; cases v <;> simp
  refine polyFn_of_eq (polyFn_notBool (polyFn_of_eq (polyFn_unary .isNil hFold)
    (fun _ => rfl))) (fun x => ?_)
  simp only [hDrop, List.cons.injEq, and_true]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true', List.isEmpty_eq_false_iff, decide_eq_true_eq]
  constructor
  · intro hne; by_contra hlt; exact hne (List.drop_eq_nil_of_le (by simp; omega))
  · intro hle hnil; have := congrArg List.length hnil; simp at this; omega

/-- Word-list universal predicate fold `[(decodeWordList (flist x)).all (pred x)]` in `PolyFn`. -/
theorem polyFn_wordList_all {flist : Word → Word} {pred : Word → Word → Bool}
    (hlist : PolyFn flist) (hpred : PolyFn (fun w => [pred (fstWord w) (sndWord w)])) :
    PolyFn (fun x => [(decodeWordList (flist x)).all (pred x)]) := by
  have hStep : PolyFn (fun w =>
      [wordToBool (sndWord (sndWord w)) && pred (fstWord w) (fstWord (sndWord w))]) :=
    polyFn_andBool (polyFn_toBoolWord (polyFn_snd (polyFn_snd polyFn_id)))
      (polyFn_of_eq (polyFn_comp hpred (polyFn_pair (polyFn_fst polyFn_id)
        (polyFn_fst (polyFn_snd polyFn_id)))) (fun _ => by simp))
  have hFold := polyFn_wordList_fold
    (step := fun x u acc => [wordToBool acc && pred x u])
    (P := fun _ acc => acc.length = 1) (cA := 1)
    hlist (polyFn_const [true]) hStep (fun _ => ⟨rfl, by simp⟩) (fun _ _ _ _ _ => ⟨rfl, by simp⟩)
  have hEq : ∀ (x : Word) (ws : List Word) (b : Bool),
      ws.foldl (fun acc u => [wordToBool acc && pred x u]) [b] = [b && ws.all (pred x)] := by
    intro x ws; induction ws with
    | nil => intro b; simp | cons u us ih => intro b; simp [ih, Bool.and_assoc]
  exact polyFn_of_eq hFold (fun x => by simpa using hEq x (decodeWordList (flist x)) true)

/-- Reversed word-list prepend `revAppendList a b := (decodeWordList a).foldl (flip pairWord) b`. -/
def revAppendList (a b : Word) : Word :=
  (decodeWordList a).foldl (fun acc u => pairWord u acc) b

/-- `revAppendList a (encodeWordList bs) = encodeWordList ((decodeWordList a).reverse ++ bs)`. -/
theorem revAppendList_encodeWordList (a : Word) (bs : List Word) :
    revAppendList a (encodeWordList bs) = encodeWordList ((decodeWordList a).reverse ++ bs) := by
  unfold revAppendList
  have hgen : ∀ (as bs : List Word),
      as.foldl (fun acc u => pairWord u acc) (encodeWordList bs) =
        encodeWordList (as.reverse ++ bs) := by
    intro as; induction as with
    | nil => intro bs; simp
    | cons u us ih =>
        intro bs; simp only [List.foldl_cons]
        rw [← encodeWordList_cons, ih (u :: bs)]; simp [List.reverse_cons, List.append_assoc]
  exact hgen (decodeWordList a) bs

/-- `revAppendList (fstWord w) (sndWord w)` is computable in `PolyFn`. -/
theorem polyFn_revAppendList : PolyFn (fun w => revAppendList (fstWord w) (sndWord w)) := by
  have hInitLe : ∀ w : Word, (fstWord w).length + (sndWord w).length ≤ w.length := by
    intro w; unfold fstWord sndWord
    cases hu : unpairWord w with
    | none => simp
    | some p => dsimp only; rw [unpairWord_sound hu, pairWord_length]; omega
  exact polyFn_wordList_fold_idx
    (P := fun w _ remLen acc => remLen + acc.length ≤ w.length) (cA := 1)
    (polyFn_fst polyFn_id) (polyFn_snd polyFn_id)
    (polyFn_pair (polyFn_fst (polyFn_snd polyFn_id)) (polyFn_snd (polyFn_snd polyFn_id)))
    (fun w => ⟨hInitLe w, le_trans (sndWord_length_le w) (le_polyBound_one w.length)⟩)
    (fun w _ _ u rest acc hlen _ hInv => by
      have h1 : rest.length + (pairWord u acc).length ≤ w.length := by
        simp only [pairWord_length]; omega
      exact ⟨h1, le_trans (by omega) (le_polyBound_one w.length)⟩)

/-- Word-list reversal `encodeWordList (decodeWordList (f x)).reverse` in `PolyFn`. -/
theorem polyFn_wordList_rev {f : Word → Word} (hf : PolyFn f) :
    PolyFn (fun x => encodeWordList (decodeWordList (f x)).reverse) :=
  polyFn_of_eq (polyFn_comp polyFn_revAppendList (polyFn_pair hf (polyFn_const [])))
    (fun x => by simpa [encodeWordList_nil] using revAppendList_encodeWordList (f x) [])

/-- Reversed word-list map `encodeWordList ((decodeWordList (flist x)).map (g x)).reverse` in `PolyFn`. -/
theorem polyFn_wordList_mapRev {flist : Word → Word} {g : Word → Word → Word} {cG : Nat}
    (hlist : PolyFn flist) (hg : PolyFn (fun w => g (fstWord w) (sndWord w)))
    (hGbound : ∀ x u, u.length ≤ (flist x).length → (g x u).length ≤ polyBound cG x.length) :
    PolyFn (fun x => encodeWordList ((decodeWordList (flist x)).map (g x)).reverse) := by
  obtain ⟨cL, hcL⟩ := polyFn_length_bound hlist
  obtain ⟨cM1, hcM1⟩ := polyBound_add_le cG cG; obtain ⟨cM2, hcM2⟩ := polyBound_add_le cM1 1
  obtain ⟨cA, hcA⟩ := polyBound_mul_le cL cM2
  have hStep : PolyFn (fun w => pairWord (g (fstWord w) (fstWord (sndWord w)))
      (sndWord (sndWord w))) :=
    polyFn_pair (polyFn_of_eq (polyFn_comp hg (polyFn_pair (polyFn_fst polyFn_id)
      (polyFn_fst (polyFn_snd polyFn_id)))) (fun _ => by simp))
      (polyFn_snd (polyFn_snd polyFn_id))
  have hFold := polyFn_wordList_fold_idx
    (P := fun x k _ acc => acc.length ≤ k * (2 * polyBound cG x.length + 1)) (cA := cA)
    hlist (polyFn_const []) hStep (fun _ => ⟨by simp, by simp⟩)
    (fun x k _ u _ acc hlen hsum hacc => by
      have hgu := hGbound x u (by omega)
      have hacc' : (pairWord (g x u) acc).length ≤ (k + 1) * (2 * polyBound cG x.length + 1) := by
        simp only [pairWord_length]; nlinarith
      have h2 : 2 * polyBound cG x.length + 1 ≤ polyBound cM2 x.length := by
        have := hcM1 x.length; have := hcM2 x.length; have := polyBound_pos 1 x.length; omega
      have hk1 : k + 1 ≤ polyBound cL x.length := by have := hcL x; omega
      exact ⟨hacc', le_trans hacc' (le_trans (Nat.mul_le_mul hk1 h2) (hcA x.length))⟩)
  have hRun : ∀ (x : Word) (ws accWs : List Word),
      ws.foldl (fun acc u => pairWord (g x u) acc) (encodeWordList accWs) =
        encodeWordList ((ws.map (g x)).reverse ++ accWs) := by
    intro x ws; induction ws with
    | nil => intro accWs; simp
    | cons u us ih =>
        intro accWs; simp only [List.foldl_cons, List.map_cons]
        rw [← encodeWordList_cons, ih (g x u :: accWs)]; simp [List.reverse_cons, List.append_assoc]
  exact polyFn_of_eq hFold (fun x => by
    simpa [encodeWordList_nil] using hRun x (decodeWordList (flist x)) [])

/-- `simProg` combinator in `PolyFn`: simulates a fixed program `p` on `argF x` with finite oracle
table `tblF x` and polynomial step budget `polyBound cb x.length`. -/
theorem polyFn_simProg (p : OracleProg) {argF tblF : Word → Word} (cb : Nat)
    (harg : PolyFn argF) (htbl : PolyFn tblF) :
    PolyFn (fun x =>
      match evalProg (tableOracle (tblF x)) p [argF x] (polyBound cb x.length) with
      | some (out, _, _) => pairWord [true] out
      | none => pairWord [false] []) := by
  rcases harg with ⟨pArg, cArg, hofArg, hclArg, hevArg⟩
  rcases htbl with ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  obtain ⟨pBud, cBud, hofBud, hclBud, hevBud⟩ := polyFn_polyBudgetWord cb
  obtain ⟨cTblL, hcTblL⟩ := polyFn_length_bound ⟨pTbl, cTbl, hofTbl, hclTbl, hevTbl⟩
  let codeW := encodeProg p
  obtain ⟨cS1, hcS1⟩ := polyBound_add_le (codeW.length + 1) cArg
  obtain ⟨cS2, hcS2⟩ := polyBound_add_le cTbl cBud; obtain ⟨cPre, hcPre⟩ := polyBound_add_le cS1 cS2
  obtain ⟨cT1, hcT1⟩ := polyBound_add_le cTblL 1; obtain ⟨cMul, hcMul⟩ := polyBound_mul_le cb cT1
  obtain ⟨cOvh, hcOvh⟩ := polyBound_add_le (codeW.length + 6) cTblL
  obtain ⟨cSim1, hcSim1⟩ := polyBound_add_le cb cOvh; obtain ⟨cSim, hcSim⟩ := polyBound_add_le cSim1 cMul
  obtain ⟨cTot1, hcTot1⟩ := polyBound_add_le cPre cSim; obtain ⟨cTot, hcTot⟩ := polyBound_add_le cTot1 2
  refine ⟨.simProg (.const codeW) pArg pTbl pBud, cTot,
    by simp [oracleFree, hofArg, hofTbl, hofBud],
    by simp [closedAt, hclArg, hclTbl, hclBud], fun x => ?_⟩
  obtain ⟨sArg, hsArg⟩ := hevArg x; obtain ⟨sTbl, hsTbl⟩ := hevTbl x; obtain ⟨sBud, hsBud⟩ := hevBud x
  have h1 := evalProg_steps_le hsArg; have h2 := evalProg_steps_le hsTbl
  have h3 := evalProg_steps_le hsBud; have hTblLen := hcTblL x
  set F := polyBound cTot x.length; set sPre := (codeW.length + 1) + sArg + sTbl + sBud
  set bud := polyBound cb x.length; set ovh := codeW.length + (tblF x).length + 5
  set costSim := bud + ovh + bud * ((tblF x).length + 1)
  have hCostB : costSim ≤ polyBound cSim x.length := by
    have ht1 : (tblF x).length + 1 ≤ polyBound cT1 x.length := by
      have := hcT1 x.length; have := polyBound_pos 1 x.length; omega
    have hm1 := le_trans (Nat.mul_le_mul_left bud ht1) (hcMul x.length)
    have ho : ovh ≤ polyBound cOvh x.length := by
      have := hcOvh x.length; have := const_le_polyBound (codeW.length + 6) x.length; omega
    have := hcSim1 x.length; have := hcSim x.length; dsimp [costSim]; omega
  have hPreB : sPre ≤ polyBound cPre x.length := by
    have := const_le_polyBound (codeW.length + 1) x.length
    have := hcS1 x.length; have := hcS2 x.length; have := hcPre x.length; dsimp [sPre]; omega
  have hTotB : sPre + costSim + 1 ≤ F := by
    have := hcTot1 x.length; have := hcTot x.length; have := const_le_polyBound 2 x.length
    dsimp [F]; omega
  have hPreSum : (codeW.length + 1) + polyBound cArg x.length + polyBound cTbl x.length +
      polyBound cBud x.length ≤ polyBound cPre x.length := by
    have := const_le_polyBound (codeW.length + 1) x.length
    have := hcS1 x.length; have := hcS2 x.length; have := hcPre x.length; omega
  have hFge : polyBound cPre x.length + costSim + 1 ≤ F := by
    have := hcTot1 x.length; have := hcTot x.length; have := const_le_polyBound 2 x.length
    dsimp [F]; omega
  have hFpos : F = (F - 1) + 1 := by omega
  have hCode : evalProg emptyOracle (.const codeW) [x] (F - 1) = some (codeW, codeW.length + 1, []) :=
    by have hp : F - 1 = (F - 2) + 1 := by omega
       rw [hp, evalProg]; simp [show codeW.length + 1 ≤ F - 2 + 1 by omega]
  have hmArg := evalProg_fuel_mono (f₂ := F - 1 - (codeW.length + 1)) (by omega) hsArg
  have hmTbl := evalProg_fuel_mono (f₂ := F - 1 - (codeW.length + 1) - sArg) (by omega) hsTbl
  have hmBud := evalProg_fuel_mono (f₂ := F - 1 - (codeW.length + 1) - sArg - sTbl) (by omega) hsBud
  refine ⟨sPre + costSim + 1, ?_⟩
  rw [hFpos, evalProg]
  simp only [hCode, hmArg, hmTbl, hmBud, wordToNat_natToWord, List.append_nil]
  have hbudOk : bud + ovh + bud * ((tblF x).length + 1) ≤ F - 1 - sPre := by
    dsimp [costSim] at hTotB; omega
  have htotOk : sPre + (bud + ovh + bud * ((tblF x).length + 1)) + 1 ≤ F - 1 + 1 := by
    dsimp [costSim] at hTotB; omega
  dsimp only [bud, ovh, sPre] at hbudOk htotOk ⊢
  simp only [hbudOk, ↓reduceDIte, htotOk, ↓reduceIte]
  dsimp only [codeW, costSim, ovh, bud, sPre]; rw [decodeProg_encodeProg]

/-- `P` is closed under Boolean complement. -/
theorem inP_compl {L : Lang} (hL : InP L) : InP (compLang L) := by
  rcases hL with ⟨f, hf, hfeq⟩
  exact ⟨fun x => [!wordToBool (f x)], polyFn_notBool (polyFn_toBoolWord hf),
    fun x => by simp [compLang, hfeq]⟩

/-- `P ⊆ NP`. -/
theorem inP_subset_inNP {L : Lang} (hL : InP L) : InNP L := by
  rcases hL with ⟨f, hf, hfeq⟩
  refine ⟨fun w => f (fstWord w), 0, polyFn_comp hf (polyFn_fst polyFn_id), fun x => ?_⟩
  constructor
  · intro hx; exact ⟨[], by simp [polyBound], by simp [hfeq, hx]⟩
  · rintro ⟨w, _, hw⟩; simpa [hfeq] using hw

/-- `P ⊆ co-NP`. -/
theorem inP_subset_inCoNP {L : Lang} (hL : InP L) : InCoNP L :=
  inP_subset_inNP (inP_compl hL)

/-- `P ⊆ E`. -/
theorem inP_subset_inE {L : Lang} (hL : InP L) : InE L := by
  rcases hL with ⟨f, ⟨p, c, hof, hcl, hev⟩, hfeq⟩
  obtain ⟨e, he⟩ := polyBound_le_expBound c
  refine ⟨p, e, hof, hcl, fun x => ?_⟩
  obtain ⟨s, hs⟩ := hev x
  exact ⟨f x, s, evalProg_fuel_mono (he x.length) hs, hfeq x⟩

/-- `E` is closed under Boolean complement. -/
theorem inE_compl {L : Lang} (hL : InE L) : InE (compLang L) := by
  rcases hL with ⟨p, c, hof, hcl, hev⟩
  refine ⟨.ite p (.const [false]) (.const [true]), c + 3,
    by simp [oracleFree, hof], by simp [closedAt, hcl], fun x => ?_⟩
  obtain ⟨out, s, hs, hout⟩ := hev x; have hs_le := evalProg_steps_le hs
  have hge : expBound c x.length + 4 ≤ expBound (c + 3) x.length := by
    unfold expBound
    have hpow : (c + 3) * (x.length + 1) = c * (x.length + 1) + 3 * (x.length + 1) := by ring
    rw [hpow, Nat.pow_add]
    have h8 : 8 ≤ 2 ^ (3 * (x.length + 1)) :=
      le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by omega) (by omega))
    have h1 : 1 ≤ 2 ^ (c * (x.length + 1)) := Nat.one_le_pow _ 2 (by omega)
    nlinarith
  have hpos : expBound (c + 3) x.length = (expBound (c + 3) x.length - 1) + 1 := by omega
  have hs' := evalProg_fuel_mono (f₂ := expBound (c + 3) x.length - 1) (by omega) hs
  have hbr : ∀ b : Bool,
      evalProg emptyOracle (.const [b]) [x] (expBound (c + 3) x.length - 1 - s) = some ([b], 2, []) :=
    by intro b; have hp : expBound (c + 3) x.length - 1 - s = (expBound (c + 3) x.length - 2 - s) + 1 :=
         by omega
       rw [hp, evalProg]; simp [show 2 ≤ expBound (c + 3) x.length - 2 - s + 1 by omega]
  refine ⟨[!wordToBool out], s + 2 + 1, ?_, by simp [compLang, hout]⟩
  rw [hpos, evalProg]
  cases hb : wordToBool out with
  | true => simp [hs', hb, hbr false, show s + 2 + 1 ≤ expBound (c + 3) x.length - 1 + 1 by omega]
  | false => simp [hs', hb, hbr true, show s + 2 + 1 ≤ expBound (c + 3) x.length - 1 + 1 by omega]

/-- `L ∈ NP ↔ Lᶜ ∈ co-NP`. -/
theorem inNP_iff_inCoNP_compl (L : Lang) : InNP L ↔ InCoNP (compLang L) := by simp [InCoNP]

end PNP.Sel82
