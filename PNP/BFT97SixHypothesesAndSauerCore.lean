/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import Mathlib.Logic.Equiv.List
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Six Hypotheses of Buhrman–Fortnow–Torenvliet (1997) and Constructive Sauer–Shelah Enumeration

This module establishes the foundational computation model, relativized satisfiability language,
six complexity-theoretic hypotheses, and constructive polynomial-time Sauer–Shelah candidate
enumeration underlying Harry Buhrman, Lance Fortnow, and Leen Torenvliet, *"Six Hypotheses in
Search of a Theorem"* (*Proceedings of the Twelfth Annual IEEE Conference on Computational
Complexity (CCC '97)*, pp. 2–12, `doi:10.1109/ccc.1997.612295`).

## Contents

1. **Bitstrings, Oracles, and Self-Delimiting Encodings (`Section 1`):**
   Prefix-free bitstring encodings for natural numbers, pairs (`pairWord` / `unpairWord`), and
   word lists (`encodeWordList` / `decodeWordList`), with exact roundtrip theorems and linear
   length bounds.
2. **Concrete `CNF` and Relativized `OracleCNF` Formulas (`Section 2`):**
   Syntax, Boolean evaluation, satisfiability (`sat`, `satBool`), uniqueness (`uniqueSat`,
   `isPromiseUSAT`), variable clamping (`substVar`), activation gating (`shiftAndGate`), Sinz
   sequential-counter cardinality formulas (`censusCNF`), and selector-gated subset-satisfiability
   formulas (`subsetSatCNF`), together with an injective binary codec defining `SAT_Oracle A`.
3. **Concrete Clocked Relativized `OracleProg` Model (`Section 3`):**
   A countable syntactic programming language `OracleProg` whose pure zero-oracle primitives
   (`PrimWordOp`) carry explicit polynomial step costs and whose oracle queries (`oracleQuery`)
   pay `|q| + 1` fuel and are recorded in an explicit query trace. Proves query-count bounds,
   query-length bounds, fuel monotonicity, oracle-agreement invariance (`run_congr`), and explicit
   `Encodable OracleProg` / countability.
4. **The Six Relativized Hypotheses `H1Oracle A` .. `H6Oracle A` (`Section 4`):**
   Relativized definitions of `P^A`, `NP^A`, `UP^A`, `P^A-sel`, `P^A-mc(k)`, `P^A-mc(O(log n))`,
   `≤_{tt}^{P,A}`, `FP_{||}^{NP^A}`, `FP^{NP^A[O(log n)]}`, `PromiseUSAT^A ∈ P^A`, and
   `UP^A = P^A`, recovering the unrelativized classes at `emptyOracle`.
5. **Constructive Polynomial-Time Sauer–Shelah Enumeration (`Section 5`):**
   An executable recursive enumerator `sauerEnum` that, given any `k`-exclusion table on `M`
   coordinates, produces the exact duplicate-free list of all consistent truth vectors in
   `{0, 1}^M` of size at most `∑_{j < k} C(M, j) ≤ (M + 1)^{k - 1}`, together with its
   polynomial step-cost bound.
6. **Base Forward Implications (`Section 6`):**
   Relativizing proofs of `bft97_H1_implies_H2` (`P^A = NP^A → SAT^A ≤_{tt}^{P,A} P^A-sel`) and
   `bft97_H2_implies_H3` (`SAT^A ≤_{tt}^{P,A} P^A-sel → ∃ k ≥ 2, SAT^A ≤_{tt}^{P,A} P^A-mc(k)`).
-/

set_option autoImplicit false

namespace PNP.BFT97SixHypothesesAndSauerCore

open scoped BigOperators

/-! ## Section 1: Bitstrings, Oracles, and Self-Delimiting Encodings -/

/-- Binary word over `{false, true}`. -/
abbrev Word := List Bool

/-- Boolean decision oracle mapping binary words to truth values. -/
abbrev Oracle := Word → Bool

/-- The everywhere-false oracle recovering unrelativized complexity classes. -/
def emptyOracle : Oracle := fun _ => false

/-- Prefix-free encoding of a word: each bit `b` becomes `[true, b]`, terminated by `[false]`. -/
def encodePrefixed : Word → Word
  | [] => [false]
  | b :: bs => true :: b :: encodePrefixed bs

/-- Decodes a prefix-free word from the front of a bitstring, returning the decoded word and
remaining suffix. -/
def decodePrefixed : Word → Option (Word × Word)
  | [] => none
  | false :: rest => some ([], rest)
  | true :: b :: rest =>
      match decodePrefixed rest with
      | some (w, tail) => some (b :: w, tail)
      | none => none
  | true :: [] => none

/-- Exact length of `encodePrefixed w` is `2 * w.length + 1`. -/
@[simp] theorem encodePrefixed_length (w : Word) :
    (encodePrefixed w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [encodePrefixed, List.length_cons, ih]
      omega

/-- Decoding `encodePrefixed w ++ rest` recovers `(w, rest)` exactly. -/
@[simp] theorem decodePrefixed_encodePrefixed (w rest : Word) :
    decodePrefixed (encodePrefixed w ++ rest) = some (w, rest) := by
  induction w with
  | nil => rfl
  | cons b bs ih =>
      simp only [encodePrefixed, List.cons_append, decodePrefixed, ih]

/-- Pairing of two words via prefix-free coding of the first component. -/
def pairWord (x y : Word) : Word := encodePrefixed x ++ y

/-- Inverse of `pairWord`, splitting a paired word into its two components. -/
def unpairWord (w : Word) : Option (Word × Word) := decodePrefixed w

/-- Exact length of `pairWord x y`. -/
@[simp] theorem pairWord_length (x y : Word) :
    (pairWord x y).length = 2 * x.length + 1 + y.length := by
  simp [pairWord]

/-- `unpairWord` is a left inverse to `pairWord`. -/
@[simp] theorem unpairWord_pairWord (x y : Word) :
    unpairWord (pairWord x y) = some (x, y) :=
  decodePrefixed_encodePrefixed x y

/-- Unary encoding of a natural number as `n` copies of `true`. -/
def encodeNat (n : Nat) : Word := List.replicate n true

/-- Decodes a natural number from a word by taking its length. -/
def decodeNat (w : Word) : Nat := w.length

/-- `decodeNat` inverts `encodeNat`. -/
@[simp] theorem decodeNat_encodeNat (n : Nat) : decodeNat (encodeNat n) = n := by
  simp [encodeNat, decodeNat]

/-- Length of `encodeNat n` is `n`. -/
@[simp] theorem encodeNat_length (n : Nat) : (encodeNat n).length = n := by
  simp [encodeNat]

/-- Prefix-free encoding of a list of words. -/
def encodeWordList : List Word → Word
  | [] => [false]
  | w :: ws => true :: encodePrefixed w ++ encodeWordList ws

/-- Helper decoder for `encodeWordList` with explicit fuel equal to input length. -/
def decodeWordListAux : Nat → Word → Option (List Word × Word)
  | 0, _ => none
  | _ + 1, false :: rest => some ([], rest)
  | fuel + 1, true :: rest =>
      match decodePrefixed rest with
      | some (w, afterW) =>
          match decodeWordListAux fuel afterW with
          | some (ws, tail) => some (w :: ws, tail)
          | none => none
      | none => none
  | _ + 1, [] => none

/-- Decodes an encoded list of words, returning `[]` on malformed inputs. -/
def decodeWordList (w : Word) : List Word :=
  match decodeWordListAux (w.length + 1) w with
  | some (ws, []) => ws
  | _ => []

/-- Strict option decoder for `encodeWordList`. -/
def decodeWordListOpt (w : Word) : Option (List Word) :=
  match decodeWordListAux (w.length + 1) w with
  | some (ws, []) => some ws
  | _ => none

/-- `decodeWordListAux` recovers `(ws, rest)` whenever fuel exceeds `ws.length`. -/
theorem decodeWordListAux_encodeWordList (ws : List Word) (rest : Word) :
    ∀ fuel : Nat, ws.length < fuel →
      decodeWordListAux fuel (encodeWordList ws ++ rest) = some (ws, rest) := by
  induction ws with
  | nil =>
      intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ f => rfl
  | cons w ws ih =>
      intro fuel hfuel
      cases fuel with
      | zero => omega
      | succ f =>
          simp only [encodeWordList, List.cons_append, List.append_assoc, decodeWordListAux,
            decodePrefixed_encodePrefixed]
          rw [ih f (by simp at hfuel; omega)]

/-- Length lower bound: `ws.length < (encodeWordList ws).length`. -/
theorem length_lt_encodeWordList (ws : List Word) :
    ws.length < (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, List.length_cons, List.length_append, encodePrefixed_length]
      omega

/-- Length identity for `decodePrefixed`: `2 * w.length + 1 + rest.length = x.length`. -/
theorem decodePrefixed_length_eq :
    ∀ (x w rest : Word), decodePrefixed x = some (w, rest) →
      2 * w.length + 1 + rest.length = x.length
  | [], _, _, h => by simp [decodePrefixed] at h
  | false :: rs, w, rest, h => by
      simp only [decodePrefixed, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.length_nil, List.length_cons]
      omega
  | true :: [], _, _, h => by simp [decodePrefixed] at h
  | true :: b :: rs, w, rest, h => by
      simp only [decodePrefixed] at h
      cases hd : decodePrefixed rs with
      | none => rw [hd] at h; cases h
      | some p =>
          rw [hd] at h
          rcases p with ⟨w', tail⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          have ih := decodePrefixed_length_eq rs w' tail hd
          simp only [List.length_cons]
          omega

/-- Length identity for `decodeWordListAux`: the encoded lengths plus remaining suffix equal `x.length`. -/
theorem decodeWordListAux_length_eq :
    ∀ (fuel : Nat) (x : Word) (ws : List Word) (rest : Word),
      decodeWordListAux fuel x = some (ws, rest) →
      1 + (ws.map (fun w => 2 * w.length + 2)).sum + rest.length = x.length
  | 0, _, _, _, h => by simp [decodeWordListAux] at h
  | _ + 1, [], _, _, h => by simp [decodeWordListAux] at h
  | _ + 1, false :: rs, ws, rest, h => by
      simp only [decodeWordListAux, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simp only [List.map_nil, List.sum_nil, List.length_cons]
      omega
  | fuel + 1, true :: rs, ws, rest, h => by
      simp only [decodeWordListAux] at h
      cases hp : decodePrefixed rs with
      | none => rw [hp] at h; cases h
      | some p =>
          rw [hp] at h
          dsimp only at h
          rcases p with ⟨w, afterW⟩
          cases htl : decodeWordListAux fuel afterW with
          | none => rw [htl] at h; cases h
          | some p2 =>
              rw [htl] at h
              dsimp only at h
              rcases p2 with ⟨ws', tail⟩
              simp only [Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨rfl, rfl⟩
              have h1 := decodePrefixed_length_eq rs w afterW hp
              have h2 := decodeWordListAux_length_eq fuel afterW ws' tail htl
              simp only [List.map_cons, List.sum_cons, List.length_cons]
              omega

/-- `decodeWordListOpt` is an exact left inverse of `encodeWordList`. -/
@[simp] theorem decodeWordListOpt_encodeWordList (ws : List Word) :
    decodeWordListOpt (encodeWordList ws) = some ws := by
  unfold decodeWordListOpt
  have h := decodeWordListAux_encodeWordList ws [] ((encodeWordList ws).length + 1)
    (Nat.lt_succ_of_lt (length_lt_encodeWordList ws))
  rw [List.append_nil] at h
  rw [h]

/-- `decodeWordList` is an exact left inverse of `encodeWordList`. -/
@[simp] theorem decodeWordList_encodeWordList (ws : List Word) :
    decodeWordList (encodeWordList ws) = ws := by
  unfold decodeWordList
  have h := decodeWordListAux_encodeWordList ws [] ((encodeWordList ws).length + 1)
    (Nat.lt_succ_of_lt (length_lt_encodeWordList ws))
  rw [List.append_nil] at h
  rw [h]

/-- Exact length of `encodeWordList ws`. -/
theorem encodeWordList_length (ws : List Word) :
    (encodeWordList ws).length = 1 + (ws.map (fun w => 2 * w.length + 2)).sum := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, List.length_cons, List.length_append, encodePrefixed_length,
        List.map_cons, List.sum_cons, ih]
      omega

/-- Every word inside `ws` has length strictly less than `(encodeWordList ws).length`. -/
theorem mem_length_lt_encodeWordList {w : Word} {ws : List Word} (h : w ∈ ws) :
    w.length < (encodeWordList ws).length := by
  induction ws with
  | nil => cases h
  | cons hd tl ih =>
      simp only [encodeWordList, List.length_cons, List.length_append, encodePrefixed_length]
      rcases List.mem_cons.mp h with rfl | htl
      · omega
      · have := ih htl
        omega

/-- Total sum of lengths of words in `ws` is bounded by `(encodeWordList ws).length`. -/
theorem sum_length_le_encodeWordList (ws : List Word) :
    (ws.map List.length).sum ≤ (encodeWordList ws).length := by
  induction ws with
  | nil => simp [encodeWordList]
  | cons w ws ih =>
      simp only [encodeWordList, List.map_cons, List.sum_cons, List.length_cons,
        List.length_append, encodePrefixed_length]
      omega

/-- Reinterprets a word of length `n` as an assignment `Fin n → Bool`. -/
def wordToAssign (n : Nat) (w : Word) : Fin n → Bool :=
  fun i => w.getD i.val false

/-- Reinterprets an assignment `Fin n → Bool` as a word of length `n`. -/
def assignToWord {n : Nat} (σ : Fin n → Bool) : Word :=
  List.ofFn σ

/-- `assignToWord σ` has length `n`. -/
@[simp] theorem assignToWord_length {n : Nat} (σ : Fin n → Bool) :
    (assignToWord σ).length = n := by
  simp [assignToWord]

/-- `wordToAssign` inverts `assignToWord`. -/
@[simp] theorem wordToAssign_assignToWord {n : Nat} (σ : Fin n → Bool) :
    wordToAssign n (assignToWord σ) = σ := by
  funext i
  simp [wordToAssign, assignToWord]

/-- `assignToWord` inverts `wordToAssign` on words of exact length `n`. -/
@[simp] theorem assignToWord_wordToAssign {n : Nat} {w : Word} (hw : w.length = n) :
    assignToWord (wordToAssign n w) = w := by
  apply List.ext_getElem
  · simp [hw]
  · intro i hi₁ hi₂
    simp [assignToWord, wordToAssign, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi₂]

/-- Accessing an in-range bit of `assignToWord (wordToAssign n u)` matches `u.getD i false`. -/
theorem getD_assignToWord_wordToAssign {n i : Nat} (hi : i < n) (u : Word) :
    (assignToWord (wordToAssign n u)).getD i false = u.getD i false := by
  simp only [assignToWord, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by simp [hi])]
  simp [wordToAssign, List.getD_eq_getElem?_getD]

/-- Generates all `2^n` Boolean words of length `n` in lexicographic order. -/
def allBitvecs : Nat → List Word
  | 0 => [[]]
  | n + 1 =>
      let prev := allBitvecs n
      prev.map (fun v => false :: v) ++ prev.map (fun v => true :: v)

/-- Every word in `allBitvecs n` has length `n`. -/
theorem mem_allBitvecs_length {n : Nat} {v : Word} (hv : v ∈ allBitvecs n) :
    v.length = n := by
  induction n generalizing v with
  | zero =>
      simp [allBitvecs] at hv
      subst hv
      rfl
  | succ n ih =>
      simp only [allBitvecs, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩ <;> simp [ih hu]

/-- Every word of length `n` appears in `allBitvecs n`. -/
theorem mem_allBitvecs_iff {n : Nat} {v : Word} :
    v ∈ allBitvecs n ↔ v.length = n := by
  constructor
  · exact mem_allBitvecs_length
  · intro hlen
    induction n generalizing v with
    | zero =>
        cases v with
        | nil => simp [allBitvecs]
        | cons _ _ => simp at hlen
    | succ n ih =>
        cases v with
        | nil => simp at hlen
        | cons b bs =>
            simp only [List.length_cons, Nat.succ.injEq] at hlen
            have hbs := ih hlen
            simp only [allBitvecs, List.mem_append, List.mem_map]
            cases b
            · exact Or.inl ⟨bs, hbs, rfl⟩
            · exact Or.inr ⟨bs, hbs, rfl⟩

/-- `allBitvecs n` has length `2^n`. -/
@[simp] theorem allBitvecs_length (n : Nat) : (allBitvecs n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allBitvecs, List.length_append, List.length_map, ih, pow_succ]
      omega

/-- `allBitvecs n` has no duplicate entries. -/
theorem allBitvecs_nodup (n : Nat) : (allBitvecs n).Nodup := by
  induction n with
  | zero => simp [allBitvecs]
  | succ n ih =>
      simp only [allBitvecs, List.nodup_append]
      refine ⟨ih.map (fun _ _ h => (List.cons.inj h).2),
        ih.map (fun _ _ h => (List.cons.inj h).2), ?_⟩
      intro a ha b hb hab
      simp only [List.mem_map] at ha hb
      rcases ha with ⟨u, _, rfl⟩
      rcases hb with ⟨v, _, rfl⟩
      simp at hab

/-- Hamming weight (number of `true` entries) of a binary word. -/
def hammingWeight (v : Word) : Nat := v.count true

/-- Hamming weight is at most the word length. -/
theorem hammingWeight_le_length (v : Word) : hammingWeight v ≤ v.length :=
  List.count_le_length

/-- Hamming weight of `v ++ [b]` increases by `1` iff `b = true`. -/
theorem hammingWeight_append_singleton (v : Word) (b : Bool) :
    hammingWeight (v ++ [b]) = hammingWeight v + (if b then 1 else 0) := by
  unfold hammingWeight
  rw [List.count_append]
  cases b <;> simp

/-- Lexicographically first `m`-bit word not belonging to `forbidden`, or `none` if all `2^m`
words are present. -/
def lexFirstMissing (m : Nat) (forbidden : List Word) : Option Word :=
  (allBitvecs m).find? (fun v => !(forbidden.contains v))

/-- Whenever `forbidden.length < 2^m`, `lexFirstMissing m forbidden` succeeds and returns an
`m`-bit word not in `forbidden`. -/
theorem lexFirstMissing_some_of_lt {m : Nat} {forbidden : List Word}
    (hlt : forbidden.length < 2 ^ m) :
    ∃ v : Word, lexFirstMissing m forbidden = some v ∧ v.length = m ∧ v ∉ forbidden := by
  have hex : ∃ v ∈ allBitvecs m, (!(forbidden.contains v)) = true := by
    by_contra hall
    push Not at hall
    have hsub : ∀ v ∈ allBitvecs m, v ∈ forbidden := by
      intro v hv
      have h1 := hall v hv
      by_cases hmem : v ∈ forbidden
      · exact hmem
      · simp [hmem] at h1
    have hle : (allBitvecs m).length ≤ forbidden.length := by
      have hcard : (allBitvecs m).toFinset.card ≤ forbidden.toFinset.card :=
        Finset.card_le_card (fun v hv =>
          List.mem_toFinset.mpr (hsub v (List.mem_toFinset.mp hv)))
      rw [List.toFinset_card_of_nodup (allBitvecs_nodup m)] at hcard
      exact le_trans hcard (List.toFinset_card_le forbidden)
    rw [allBitvecs_length] at hle
    omega
  cases hres : lexFirstMissing m forbidden with
  | none =>
      unfold lexFirstMissing at hres
      rw [List.find?_eq_none] at hres
      obtain ⟨w, hw, hwP⟩ := hex
      exact absurd hwP (hres w hw)
  | some u =>
      refine ⟨u, rfl, ?_, ?_⟩
      · exact mem_allBitvecs_length (List.mem_of_find?_eq_some hres)
      · have hp := List.find?_some hres
        intro hmem
        simp [hmem] at hp

/-! ## Section 2: Concrete `CNF` and Relativized `OracleCNF` Formulas -/

/-- A propositional literal referencing variable index `var`, negated when `neg = true`. -/
structure Literal where
  -- Zero-based variable index.
  var : Nat
  -- Negation polarity (`true` means negated literal `¬x_var`).
  neg : Bool
  deriving DecidableEq, Repr

/-- Evaluates a literal under a word assignment `w` (defaulting out-of-range variables to `false`). -/
def Literal.evalWord (l : Literal) (w : Word) : Bool :=
  let b := w.getD l.var false
  if l.neg then !b else b

/-- Evaluates a literal under a total assignment `Fin n → Bool`. -/
def Literal.eval {n : Nat} (l : Literal) (σ : Fin n → Bool) : Bool :=
  Literal.evalWord l (assignToWord σ)

/-- A disjunctive clause of propositional literals. -/
abbrev Clause := List Literal

/-- Evaluates a clause as the disjunction of its literals under word assignment `w`. -/
def Clause.evalWord (c : Clause) (w : Word) : Bool :=
  c.any (fun l => l.evalWord w)

/-- Concrete Conjunctive Normal Form (`CNF`) Boolean formula. -/
structure CNF where
  -- Number of Boolean variables `x_0, …, x_{numVars - 1}`.
  numVars : Nat
  -- Conjunction of disjunctive clauses.
  clauses : List Clause
  deriving DecidableEq, Repr

/-- Evaluates a `CNF` formula on a word assignment `w`. -/
def CNF.evalWord (φ : CNF) (w : Word) : Bool :=
  φ.clauses.all (fun c => c.evalWord w)

/-- Evaluates a `CNF` formula on a total assignment `σ : Fin φ.numVars → Bool`. -/
def CNF.eval (φ : CNF) (σ : Fin φ.numVars → Bool) : Bool :=
  φ.evalWord (assignToWord σ)

/-- Propositional satisfiability of a `CNF` formula. -/
def CNF.sat (φ : CNF) : Prop :=
  ∃ σ : Fin φ.numVars → Bool, φ.eval σ = true

/-- Computable Boolean satisfiability decider for `CNF` via exhaustive search over `allBitvecs`. -/
def CNF.satBool (φ : CNF) : Bool :=
  (allBitvecs φ.numVars).any (fun w => φ.evalWord w)

/-- `CNF.satBool φ = true` iff `φ.sat`. -/
theorem CNF.satBool_eq_true_iff (φ : CNF) : φ.satBool = true ↔ φ.sat := by
  unfold CNF.satBool CNF.sat
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hev⟩
    refine ⟨wordToAssign φ.numVars w, ?_⟩
    unfold CNF.eval
    rw [assignToWord_wordToAssign (mem_allBitvecs_length hw)]
    exact hev
  · rintro ⟨σ, hev⟩
    exact ⟨assignToWord σ, mem_allBitvecs_iff.mpr (assignToWord_length σ), hev⟩

/-- Unique satisfiability of a `CNF` formula: there exists a unique satisfying assignment. -/
def CNF.uniqueSat (φ : CNF) : Prop :=
  ∃! σ : Fin φ.numVars → Bool, φ.eval σ = true

/-- The `PromiseUSAT` promise on a `CNF` formula: at most one satisfying assignment exists. -/
def CNF.isPromiseUSAT (φ : CNF) : Prop :=
  φ.uniqueSat ∨ ¬ φ.sat

/-- Clamps variable `i` of `φ` to Boolean constant `b` by conjoining the unit clause `(x_i = b)`. -/
def CNF.substVar (φ : CNF) (i : Nat) (b : Bool) : CNF :=
  { numVars := φ.numVars
    clauses := [⟨i, !b⟩] :: φ.clauses }

/-- Exact evaluation semantics of `CNF.substVar` for an in-range variable `i < φ.numVars`. -/
theorem CNF.eval_substVar (φ : CNF) (i : Nat) (hi : i < φ.numVars) (b : Bool)
    (σ : Fin φ.numVars → Bool) :
    (φ.substVar i b).eval σ = (decide (σ ⟨i, hi⟩ = b) && φ.eval σ) := by
  simp only [CNF.eval, CNF.evalWord, CNF.substVar, List.all_cons, Clause.evalWord,
    List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord, assignToWord]
  have hget : (List.ofFn σ).getD i false = σ ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
    simp
  rw [hget]
  cases b <;> cases hσ : σ ⟨i, hi⟩ <;> rfl

/-- Single bit inside an oracle query expression of an `OracleCNF` formula: either a constant bit
or the value of a Boolean variable. -/
inductive QueryBit where
  -- Constant Boolean bit.
  | const (b : Bool)
  -- Variable reference `x_v`.
  | var (v : Nat)
  deriving DecidableEq, Repr

/-- Evaluates a `QueryBit` under a word assignment `w`. -/
def QueryBit.evalWord (qb : QueryBit) (w : Word) : Bool :=
  match qb with
  | .const b => b
  | .var v => w.getD v false

/-- A relativized oracle guard inside an `OracleCNF` formula. The guard is active whenever every
activation variable in `guardVars` evaluates to `true`, in which case it requires
`A (query(w)) == expected`. -/
structure OracleGuard where
  -- List of activation variable indices (`[]` means unconditionally active).
  guardVars : List Nat
  -- Template producing the oracle query word from the assignment.
  query : List QueryBit
  -- Expected Boolean answer returned by the oracle.
  expected : Bool
  deriving DecidableEq, Repr

/-- Evaluates an `OracleGuard` relative to oracle `A` and word assignment `w`. -/
def OracleGuard.evalWord (A : Oracle) (g : OracleGuard) (w : Word) : Bool :=
  if g.guardVars.all (fun v => w.getD v false) then
    A (g.query.map (fun qb => qb.evalWord w)) == g.expected
  else
    true

/-- Relativized Conjunctive Normal Form formula with oracle guards (`OracleCNF`), generalizing
plain `CNF` to every oracle `A`. -/
structure OracleCNF where
  -- Number of Boolean variables `x_0, …, x_{numVars - 1}`.
  numVars : Nat
  -- Conjunction of standard propositional clauses.
  clauses : List Clause
  -- Conjunction of oracle-membership guards.
  guards : List OracleGuard
  deriving DecidableEq, Repr

/-- Computable well-formedness check ensuring every variable index referenced in `φ` is strictly
below `φ.numVars`. -/
def OracleCNF.isWellFormed (φ : OracleCNF) : Bool :=
  φ.clauses.all (fun c => c.all (fun l => decide (l.var < φ.numVars))) &&
  φ.guards.all (fun g =>
    g.guardVars.all (fun v => decide (v < φ.numVars)) &&
    g.query.all (fun qb =>
      match qb with
      | .const _ => true
      | .var v => decide (v < φ.numVars)))

/-- Embeds a plain `CNF` formula into `OracleCNF` with no oracle guards. -/
def CNF.toOracleCNF (φ : CNF) : OracleCNF :=
  { numVars := φ.numVars, clauses := φ.clauses, guards := [] }

/-- Evaluates an `OracleCNF` formula relative to oracle `A` on word assignment `w`. -/
def OracleCNF.evalWord (A : Oracle) (φ : OracleCNF) (w : Word) : Bool :=
  φ.clauses.all (fun c => c.evalWord w) && φ.guards.all (fun g => g.evalWord A w)

/-- Evaluates an `OracleCNF` formula relative to oracle `A` on `σ : Fin φ.numVars → Bool`. -/
def OracleCNF.eval (A : Oracle) (φ : OracleCNF) (σ : Fin φ.numVars → Bool) : Bool :=
  φ.evalWord A (assignToWord σ)

/-- Embedding a plain `CNF` into `OracleCNF` preserves evaluation identically for every oracle. -/
@[simp] theorem CNF.toOracleCNF_eval (A : Oracle) (φ : CNF) (σ : Fin φ.numVars → Bool) :
    φ.toOracleCNF.eval A σ = φ.eval σ := by
  simp [CNF.toOracleCNF, OracleCNF.eval, OracleCNF.evalWord, CNF.eval, CNF.evalWord]

/-- If `φ` is well-formed and two words `u, v` agree on all indices `< φ.numVars`, then
`φ.evalWord A u = φ.evalWord A v`. -/
theorem OracleCNF.evalWord_congr_vars (A : Oracle) (φ : OracleCNF) (hwf : φ.isWellFormed = true)
    (u v : Word) (hagree : ∀ i < φ.numVars, u.getD i false = v.getD i false) :
    φ.evalWord A u = φ.evalWord A v := by
  simp only [OracleCNF.isWellFormed, Bool.and_eq_true, List.all_eq_true,
    decide_eq_true_eq] at hwf
  unfold OracleCNF.evalWord
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro h c hc
      have h1 := h c hc
      simp only [Clause.evalWord, List.any_eq_true] at h1 ⊢
      rcases h1 with ⟨l, hl, hlv⟩
      refine ⟨l, hl, ?_⟩
      have hvar := hwf.1 c hc l hl
      unfold Literal.evalWord at hlv ⊢
      rw [← hagree l.var hvar]
      exact hlv
    · intro h c hc
      have h1 := h c hc
      simp only [Clause.evalWord, List.any_eq_true] at h1 ⊢
      rcases h1 with ⟨l, hl, hlv⟩
      refine ⟨l, hl, ?_⟩
      have hvar := hwf.1 c hc l hl
      unfold Literal.evalWord at hlv ⊢
      rw [hagree l.var hvar]
      exact hlv
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    have hg_eq : ∀ g ∈ φ.guards, g.evalWord A u = g.evalWord A v := by
      intro g hg
      have hgw := hwf.2 g hg
      unfold OracleGuard.evalWord
      have hact : g.guardVars.all (fun i => u.getD i false) =
          g.guardVars.all (fun i => v.getD i false) := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro h i hi; rw [← hagree i (hgw.1 i hi)]; exact h i hi
        · intro h i hi; rw [hagree i (hgw.1 i hi)]; exact h i hi
      have hq : g.query.map (fun qb => qb.evalWord u) = g.query.map (fun qb => qb.evalWord v) := by
        apply List.map_congr_left
        intro qb hqb
        cases qb with
        | const b => rfl
        | var i =>
            have hi : i < φ.numVars := by
              have := hgw.2 (.var i) hqb
              simpa using this
            unfold QueryBit.evalWord
            exact hagree i hi
      rw [hact, hq]
    constructor
    · intro h g hg; rw [← hg_eq g hg]; exact h g hg
    · intro h g hg; rw [hg_eq g hg]; exact h g hg

/-- For a well-formed `OracleCNF` formula, evaluating on `wordToAssign φ.numVars u` agrees with
`evalWord A u` for every word `u`. -/
theorem OracleCNF.eval_wordToAssign (A : Oracle) (φ : OracleCNF) (hwf : φ.isWellFormed = true)
    (u : Word) :
    φ.eval A (wordToAssign φ.numVars u) = φ.evalWord A u := by
  apply OracleCNF.evalWord_congr_vars A φ hwf
  intro i hi
  exact getD_assignToWord_wordToAssign hi u

/-- Relativized satisfiability of an `OracleCNF` formula under oracle `A`. -/
def OracleCNF.sat (A : Oracle) (φ : OracleCNF) : Prop :=
  ∃ σ : Fin φ.numVars → Bool, φ.eval A σ = true

/-- Computable Boolean satisfiability decider for `OracleCNF` under oracle `A`. -/
def OracleCNF.satBool (A : Oracle) (φ : OracleCNF) : Bool :=
  (allBitvecs φ.numVars).any (fun w => φ.evalWord A w)

/-- `OracleCNF.satBool A φ = true` iff `OracleCNF.sat A φ`. -/
theorem OracleCNF.satBool_eq_true_iff (A : Oracle) (φ : OracleCNF) :
    φ.satBool A = true ↔ φ.sat A := by
  unfold OracleCNF.satBool OracleCNF.sat
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w, hw, hev⟩
    refine ⟨wordToAssign φ.numVars w, ?_⟩
    unfold OracleCNF.eval
    rw [assignToWord_wordToAssign (mem_allBitvecs_length hw)]
    exact hev
  · rintro ⟨σ, hev⟩
    exact ⟨assignToWord σ, mem_allBitvecs_iff.mpr (assignToWord_length σ), hev⟩

/-- Unique satisfiability of an `OracleCNF` formula under oracle `A`. -/
def OracleCNF.uniqueSat (A : Oracle) (φ : OracleCNF) : Prop :=
  ∃! σ : Fin φ.numVars → Bool, φ.eval A σ = true

/-- Relativized `PromiseUSAT` promise: `φ` has at most one satisfying assignment under `A`. -/
def OracleCNF.isPromiseUSAT (A : Oracle) (φ : OracleCNF) : Prop :=
  φ.uniqueSat A ∨ ¬ φ.sat A

/-- Clamps variable `i` of an `OracleCNF` formula to `b` by conjoining the unit clause `(x_i = b)`. -/
def OracleCNF.substVar (φ : OracleCNF) (i : Nat) (b : Bool) : OracleCNF :=
  { numVars := φ.numVars
    clauses := [⟨i, !b⟩] :: φ.clauses
    guards := φ.guards }

/-- Well-formedness is preserved by `OracleCNF.substVar` when `i < φ.numVars`. -/
theorem OracleCNF.isWellFormed_substVar (φ : OracleCNF) (hwf : φ.isWellFormed = true)
    {i : Nat} (hi : i < φ.numVars) (b : Bool) :
    (φ.substVar i b).isWellFormed = true := by
  simp only [OracleCNF.isWellFormed, OracleCNF.substVar, List.all_cons, List.all_nil,
    Bool.and_true, Bool.and_eq_true] at hwf ⊢
  exact ⟨⟨decide_eq_true hi, hwf.1⟩, hwf.2⟩

/-- Exact evaluation semantics of `OracleCNF.substVar` for `i < φ.numVars`. -/
theorem OracleCNF.eval_substVar (A : Oracle) (φ : OracleCNF) (i : Nat) (hi : i < φ.numVars)
    (b : Bool) (σ : Fin φ.numVars → Bool) :
    (φ.substVar i b).eval A σ = (decide (σ ⟨i, hi⟩ = b) && φ.eval A σ) := by
  simp only [OracleCNF.eval, OracleCNF.evalWord, OracleCNF.substVar, List.all_cons,
    Clause.evalWord, List.any_cons, List.any_nil, Bool.or_false, Literal.evalWord, assignToWord]
  have hget : (List.ofFn σ).getD i false = σ ⟨i, hi⟩ := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
    simp
  rw [hget]
  cases b <;> cases hσ : σ ⟨i, hi⟩ <;> simp

/-- Shifts every variable index in a literal by `offset`. -/
def Literal.shift (offset : Nat) (l : Literal) : Literal :=
  { var := l.var + offset, neg := l.neg }

/-- Shifts every variable index in a `QueryBit` by `offset`. -/
def QueryBit.shift (offset : Nat) : QueryBit → QueryBit
  | .const b => .const b
  | .var v => .var (v + offset)

/-- Shifts every variable index in an `OracleGuard` by `offset` and prepends activation variable
`gateVar`. -/
def OracleGuard.shiftAndGate (offset gateVar : Nat) (g : OracleGuard) : OracleGuard :=
  { guardVars := gateVar :: g.guardVars.map (· + offset)
    query := g.query.map (QueryBit.shift offset)
    expected := g.expected }

/-- Produces clauses and oracle guards enforcing `x_{gateVar} → φ(shifted by offset)`. -/
def OracleCNF.shiftAndGate (φ : OracleCNF) (offset gateVar : Nat) :
    List Clause × List OracleGuard :=
  (φ.clauses.map (fun c => ⟨gateVar, true⟩ :: c.map (Literal.shift offset)),
   φ.guards.map (OracleGuard.shiftAndGate offset gateVar))

/-- Extracts the bit at index `j + offset` from `w` as `(w.drop offset).getD j false`. -/
theorem getD_drop_add (w : Word) (offset j : Nat) :
    w.getD (j + offset) false = (w.drop offset).getD j false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_drop, Nat.add_comm]

/-- Evaluates a shifted-and-gated clause on a full assignment `w`. -/
theorem evalWord_gatedClause (c : Clause) (offset gateVar : Nat) (w : Word) :
    Clause.evalWord (⟨gateVar, true⟩ :: c.map (Literal.shift offset)) w =
      (!(w.getD gateVar false) || c.evalWord (w.drop offset)) := by
  simp only [Clause.evalWord, List.any_cons, List.any_map, Literal.evalWord]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, Function.comp_apply, Literal.shift, getD_drop_add]

/-- Evaluates a shifted-and-gated oracle guard on a full assignment `w`. -/
theorem evalWord_gatedGuard (A : Oracle) (g : OracleGuard) (offset gateVar : Nat) (w : Word) :
    (g.shiftAndGate offset gateVar).evalWord A w =
      (if w.getD gateVar false then g.evalWord A (w.drop offset) else true) := by
  simp only [OracleGuard.shiftAndGate, OracleGuard.evalWord, List.all_cons, List.all_map]
  cases hgv : w.getD gateVar false
  · simp
  · simp only [Bool.true_and, ite_true]
    have hact : g.guardVars.all ((fun v => w.getD v false) ∘ (· + offset)) =
        g.guardVars.all (fun v => (w.drop offset).getD v false) := by
      apply Bool.eq_iff_iff.mpr
      simp only [List.all_eq_true, Function.comp_apply, getD_drop_add]
    have hq : (g.query.map (QueryBit.shift offset)).map (fun qb => qb.evalWord w) =
        g.query.map (fun qb => qb.evalWord (w.drop offset)) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro qb _
      cases qb with
      | const b => rfl
      | var v =>
          simp only [Function.comp_apply, QueryBit.shift, QueryBit.evalWord]
          exact getD_drop_add w offset v
    rw [hact, hq]

/-- Total number of private variables across a list of `OracleCNF` formulas. -/
def totalNumVars (φs : List OracleCNF) : Nat :=
  (φs.map OracleCNF.numVars).sum

/-- Sinz sequential-counter auxiliary variable index `dp(i, j)` for `0 ≤ i ≤ m`, `0 ≤ j ≤ m`,
laid out right after the `m` indicator variables `0 .. m - 1`. -/
def sinzVar (m i j : Nat) : Nat :=
  m + i * (m + 1) + j

/-- Total shared variables (indicators + Sinz counter table) for `m` formulas. -/
def censusSharedVars (m : Nat) : Nat :=
  m + (m + 1) * (m + 1)

/-- `sinzVar m i j` is strictly below `censusSharedVars m` for all `i ≤ m` and `j ≤ m`. -/
theorem sinzVar_lt_censusSharedVars {m i j : Nat} (hi : i ≤ m) (hj : j ≤ m) :
    sinzVar m i j < censusSharedVars m := by
  unfold sinzVar censusSharedVars
  have hmul : i * (m + 1) ≤ m * (m + 1) := Nat.mul_le_mul_right (m + 1) hi
  nlinarith

/-- Clauses for the Sinz sequential counter enforcing `∑_{i < m} s_i ≥ w` on indicator variables
`s_0, …, s_{m - 1}` (indices `0 .. m - 1`). -/
def sinzCounterClauses (m w : Nat) : List Clause :=
  let baseClauses : List Clause :=
    [[⟨sinzVar m 0 0, false⟩]] ++
    (List.range m).map (fun j => [⟨sinzVar m 0 (j + 1), true⟩])
  let transClauses : List Clause :=
    (List.range m).flatMap (fun i =>
      [[⟨sinzVar m (i + 1) 0, false⟩]] ++
      (List.range m).flatMap (fun j =>
        [ [⟨sinzVar m (i + 1) (j + 1), true⟩, ⟨sinzVar m i (j + 1), false⟩, ⟨i, false⟩],
          [⟨sinzVar m (i + 1) (j + 1), true⟩, ⟨sinzVar m i (j + 1), false⟩,
           ⟨sinzVar m i j, false⟩] ]))
  let targetClauses : List Clause :=
    if w ≤ m then [[⟨sinzVar m m w, false⟩]] else [[]]
  baseClauses ++ transClauses ++ targetClauses

/-- Gated copies of all formulas `φ_0, …, φ_{m-1}` placed at disjoint variable offsets starting
at `base`, gated by indicator variables `0, …, m - 1`. -/
def gatedFormulaBlock : Nat → Nat → List OracleCNF → List Clause × List OracleGuard
  | _, _, [] => ([], [])
  | idx, offset, φ :: rest =>
      let (cs, gs) := φ.shiftAndGate offset idx
      let (cs', gs') := gatedFormulaBlock (idx + 1) (offset + φ.numVars) rest
      (cs ++ cs', gs ++ gs')

/-- Concrete polynomial-size `OracleCNF` census formula: satisfiable under `A` iff at least `w`
formulas in `φs` are satisfiable under `A`. -/
def censusCNF (φs : List OracleCNF) (w : Nat) : OracleCNF :=
  let m := φs.length
  let base := censusSharedVars m
  let (gClauses, gGuards) := gatedFormulaBlock 0 base φs
  { numVars := base + totalNumVars φs
    clauses := sinzCounterClauses m w ++ gClauses
    guards := gGuards }

/-- Concrete polynomial-size `OracleCNF` subset-satisfiability formula: satisfiable under `A` iff
there exists a candidate vector `u ∈ candidates` such that every `i` with `u[i] = true` has
`φs[i]` satisfiable under `A`. -/
def subsetSatCNF (φs : List OracleCNF) (candidates : List Word) : OracleCNF :=
  let m := φs.length
  let r := candidates.length
  let base := m + r
  let atLeastOneSelector : Clause :=
    (List.range r).map (fun t => ⟨m + t, false⟩)
  let implClauses : List Clause :=
    (List.range r).flatMap (fun t =>
      let u := candidates.getD t []
      (List.range m).filterMap (fun i =>
        if u.getD i false then some [⟨m + t, true⟩, ⟨i, false⟩] else none))
  let (gClauses, gGuards) := gatedFormulaBlock 0 base φs
  { numVars := base + totalNumVars φs
    clauses := atLeastOneSelector :: (implClauses ++ gClauses)
    guards := gGuards }

/-! ### Injective Binary Codec for `OracleCNF` and `SAT_Oracle A` -/

/-- Encodes a `Literal` into a word. -/
def encodeLiteral (l : Literal) : Word :=
  pairWord (encodeNat l.var) [l.neg]

/-- Decodes a `Literal` from a word. -/
def decodeLiteral (w : Word) : Option Literal :=
  match unpairWord w with
  | some (vW, [b]) => some ⟨decodeNat vW, b⟩
  | _ => none

/-- Roundtrip identity for `encodeLiteral` / `decodeLiteral`. -/
@[simp] theorem decodeLiteral_encodeLiteral (l : Literal) :
    decodeLiteral (encodeLiteral l) = some l := by
  simp [encodeLiteral, decodeLiteral]

/-- Encodes a `Clause` as an encoded list of literal words. -/
def encodeClause (c : Clause) : Word :=
  encodeWordList (c.map encodeLiteral)

/-- Decodes a `Clause` from a word. -/
def decodeClause (w : Word) : Option Clause :=
  match decodeWordListOpt w with
  | some ws => ws.mapM decodeLiteral
  | none => none

/-- Roundtrip identity for `encodeClause` / `decodeClause`. -/
@[simp] theorem decodeClause_encodeClause (c : Clause) :
    decodeClause (encodeClause c) = some c := by
  unfold encodeClause decodeClause
  rw [decodeWordListOpt_encodeWordList]
  dsimp only
  induction c with
  | nil => rfl
  | cons l ls ih =>
      simp only [List.map_cons, List.mapM_cons, decodeLiteral_encodeLiteral]
      rw [ih]
      rfl

/-- Encodes a `QueryBit` into a word. -/
def encodeQueryBit : QueryBit → Word
  | .const b => [false, b]
  | .var v => true :: encodeNat v

/-- Decodes a `QueryBit` from a word. -/
def decodeQueryBit : Word → Option QueryBit
  | [false, b] => some (.const b)
  | true :: rest => some (.var (decodeNat rest))
  | _ => none

/-- Roundtrip identity for `encodeQueryBit` / `decodeQueryBit`. -/
@[simp] theorem decodeQueryBit_encodeQueryBit (qb : QueryBit) :
    decodeQueryBit (encodeQueryBit qb) = some qb := by
  cases qb <;> simp [encodeQueryBit, decodeQueryBit]

/-- Encodes an `OracleGuard` into a word. -/
def encodeOracleGuard (g : OracleGuard) : Word :=
  pairWord (encodeWordList (g.guardVars.map encodeNat))
    (pairWord (encodeWordList (g.query.map encodeQueryBit)) [g.expected])

/-- Decodes an `OracleGuard` from a word. -/
def decodeOracleGuard (w : Word) : Option OracleGuard :=
  match unpairWord w with
  | some (gvW, rest) =>
      match decodeWordListOpt gvW, unpairWord rest with
      | some gvs, some (qW, [exp]) =>
          match decodeWordListOpt qW with
          | some qbs =>
              match qbs.mapM decodeQueryBit with
              | some qs => some ⟨gvs.map decodeNat, qs, exp⟩
              | none => none
          | none => none
      | _, _ => none
  | none => none

/-- Roundtrip identity for `encodeOracleGuard` / `decodeOracleGuard`. -/
@[simp] theorem decodeOracleGuard_encodeOracleGuard (g : OracleGuard) :
    decodeOracleGuard (encodeOracleGuard g) = some g := by
  unfold encodeOracleGuard decodeOracleGuard
  rw [unpairWord_pairWord]
  dsimp only
  rw [decodeWordListOpt_encodeWordList, unpairWord_pairWord]
  dsimp only
  rw [decodeWordListOpt_encodeWordList]
  dsimp only
  have hgv : (g.guardVars.map encodeNat).map decodeNat = g.guardVars := by
    rw [List.map_map]
    induction g.guardVars with
    | nil => rfl
    | cons v vs ih => simp [ih]
  have hqb : (g.query.map encodeQueryBit).mapM decodeQueryBit = some g.query := by
    induction g.query with
    | nil => rfl
    | cons q qs ih =>
        simp only [List.map_cons, List.mapM_cons, decodeQueryBit_encodeQueryBit]
        rw [ih]; rfl
  rw [hqb, hgv]

/-- Encodes an `OracleCNF` formula into a binary word. -/
def encodeOracleCNF (φ : OracleCNF) : Word :=
  pairWord (encodeNat φ.numVars)
    (pairWord (encodeWordList (φ.clauses.map encodeClause))
      (encodeWordList (φ.guards.map encodeOracleGuard)))

/-- Decodes an `OracleCNF` formula from a binary word. -/
def decodeOracleCNF (w : Word) : Option OracleCNF :=
  match unpairWord w with
  | some (nvW, rest) =>
      match unpairWord rest with
      | some (csW, gsW) =>
          match decodeWordListOpt csW, decodeWordListOpt gsW with
          | some cs, some gs =>
              match cs.mapM decodeClause, gs.mapM decodeOracleGuard with
              | some clauses, some guards => some ⟨decodeNat nvW, clauses, guards⟩
              | _, _ => none
          | _, _ => none
      | none => none
  | none => none

/-- Roundtrip identity for `encodeOracleCNF` / `decodeOracleCNF`. -/
@[simp] theorem decodeOracleCNF_encodeOracleCNF (φ : OracleCNF) :
    decodeOracleCNF (encodeOracleCNF φ) = some φ := by
  unfold encodeOracleCNF decodeOracleCNF
  rw [unpairWord_pairWord]
  dsimp only
  rw [unpairWord_pairWord]
  dsimp only
  rw [decodeWordListOpt_encodeWordList, decodeWordListOpt_encodeWordList]
  dsimp only
  have hcs : (φ.clauses.map encodeClause).mapM decodeClause = some φ.clauses := by
    induction φ.clauses with
    | nil => rfl
    | cons c cs ih =>
        simp only [List.map_cons, List.mapM_cons, decodeClause_encodeClause]
        rw [ih]; rfl
  have hgs : (φ.guards.map encodeOracleGuard).mapM decodeOracleGuard = some φ.guards := by
    induction φ.guards with
    | nil => rfl
    | cons g gs ih =>
        simp only [List.map_cons, List.mapM_cons, decodeOracleGuard_encodeOracleGuard]
        rw [ih]; rfl
  rw [hcs, hgs]
  simp

/-- Number of variables of a decoded `OracleCNF` is strictly bounded by the encoded word length. -/
theorem numVars_lt_encodeOracleCNF (φ : OracleCNF) :
    φ.numVars < (encodeOracleCNF φ).length := by
  simp only [encodeOracleCNF, pairWord_length, encodeNat_length]
  omega

/-- Decoded guard query length is strictly bounded by the encoded guard word length. -/
theorem decodeOracleGuard_query_len_le {w : Word} {g : OracleGuard}
    (h : decodeOracleGuard w = some g) :
    2 * g.query.length + 2 ≤ w.length + 2 := by
  unfold decodeOracleGuard at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rw [h1] at h; dsimp only at h
      rcases p1 with ⟨gvW, rest⟩
      have hl1 := decodePrefixed_length_eq w gvW rest h1
      cases h2 : decodeWordListOpt gvW with
      | none => rw [h2] at h; cases h
      | some gvs =>
          rw [h2] at h; dsimp only at h
          cases h3 : unpairWord rest with
          | none => rw [h3] at h; cases h
          | some p2 =>
              rw [h3] at h
              rcases p2 with ⟨qW, expW⟩
              cases expW with
              | nil => cases h
              | cons exp tl =>
                  cases tl with
                  | cons _ _ => cases h
                  | nil =>
                      dsimp only at h
                      have hl3 := decodePrefixed_length_eq rest qW [exp] h3
                      cases h4 : decodeWordListOpt qW with
                      | none => rw [h4] at h; cases h
                      | some qbs =>
                          rw [h4] at h; dsimp only at h
                          cases h5 : qbs.mapM decodeQueryBit with
                          | none => rw [h5] at h; cases h
                          | some qs =>
                              rw [h5] at h; dsimp only at h
                              simp only [Option.some.injEq] at h; subst h
                              have hlen_mapM : ∀ (l : List Word) (res : List QueryBit),
                                  l.mapM decodeQueryBit = some res → res.length = l.length := by
                                intro l; induction l with
                                | nil => intro res hr; simp at hr; subst hr; rfl
                                | cons hd tl ihl =>
                                    intro res hr; simp only [List.mapM_cons] at hr
                                    cases hd' : decodeQueryBit hd <;> rw [hd'] at hr
                                    · cases hr
                                    · cases htl' : tl.mapM decodeQueryBit <;> rw [htl'] at hr
                                      · cases hr
                                      · simp at hr; subst hr; simp [ihl _ htl']
                              have hql : qs.length = qbs.length := hlen_mapM qbs qs h5
                              unfold decodeWordListOpt at h4
                              cases h4a : decodeWordListAux (qW.length + 1) qW with
                              | none => rw [h4a] at h4; cases h4
                              | some p4 =>
                                  rw [h4a] at h4; rcases p4 with ⟨qbs', tail4⟩
                                  cases tail4 with
                                  | cons _ _ => cases h4
                                  | nil =>
                                      rcases Option.some.inj h4 with rfl
                                      have hl4 := decodeWordListAux_length_eq _ qW qbs' [] h4a
                                      have hsum_ge : 2 * qbs'.length ≤
                                          (qbs'.map (fun q => 2 * q.length + 2)).sum := by
                                        induction qbs' with
                                        | nil => simp
                                        | cons x xs ihxs => simp; omega
                                      simp only [List.length_nil, List.length_singleton] at hl3 hl4
                                      dsimp only; omega

/-- Number of variables and total encoded guard query size of any decoded `OracleCNF` are bounded
linearly by the input word length. -/
theorem decodeOracleCNF_size_bounds {w : Word} {φ : OracleCNF} (h : decodeOracleCNF w = some φ) :
    φ.numVars ≤ w.length ∧
    (φ.guards.map (fun g => 2 * g.query.length + 2)).sum ≤ 2 * w.length := by
  unfold decodeOracleCNF at h
  cases h1 : unpairWord w with
  | none => rw [h1] at h; cases h
  | some p1 =>
      rw [h1] at h; dsimp only at h; rcases p1 with ⟨nvW, rest⟩
      have hl1 := decodePrefixed_length_eq w nvW rest h1
      cases h2 : unpairWord rest with
      | none => rw [h2] at h; cases h
      | some p2 =>
          rw [h2] at h; dsimp only at h; rcases p2 with ⟨csW, gsW⟩
          have hl2 := decodePrefixed_length_eq rest csW gsW h2
          cases h3 : decodeWordListOpt csW with
          | none => rw [h3] at h; cases h
          | some cs =>
              rw [h3] at h; dsimp only at h
              cases h4 : decodeWordListOpt gsW with
              | none => rw [h4] at h; cases h
              | some gs =>
                  rw [h4] at h; dsimp only at h
                  cases h5 : cs.mapM decodeClause with
                  | none => rw [h5] at h; cases h
                  | some clauses =>
                      rw [h5] at h
                      cases h6 : gs.mapM decodeOracleGuard with
                      | none => rw [h6] at h; cases h
                      | some guards =>
                          rw [h6] at h; simp only [Option.some.injEq] at h; subst h
                          refine ⟨by simp only [decodeNat]; omega, ?_⟩
                          unfold decodeWordListOpt at h4
                          cases h4a : decodeWordListAux (gsW.length + 1) gsW with
                          | none => rw [h4a] at h4; cases h4
                          | some p4 =>
                              rw [h4a] at h4; rcases p4 with ⟨gs', tail4⟩
                              cases tail4 with
                              | cons _ _ => cases h4
                              | nil =>
                                  rcases Option.some.inj h4 with rfl
                                  have hl4 := decodeWordListAux_length_eq _ gsW gs' [] h4a
                                  have hsum : ∀ (l : List Word) (res : List OracleGuard),
                                      l.mapM decodeOracleGuard = some res →
                                      (res.map (fun g => 2 * g.query.length + 2)).sum ≤
                                        (l.map (fun x => 2 * x.length + 2)).sum := by
                                    intro l; induction l with
                                    | nil => intro res hr; simp at hr; subst hr; simp
                                    | cons hd tl ihl =>
                                        intro res hr; simp only [List.mapM_cons] at hr
                                        cases hd' : decodeOracleGuard hd <;> rw [hd'] at hr
                                        · cases hr
                                        · cases htl' : tl.mapM decodeOracleGuard <;> rw [htl'] at hr
                                          · cases hr
                                          · simp at hr; subst hr
                                            have hg1 := decodeOracleGuard_query_len_le hd'
                                            have hg2 := ihl _ htl'
                                            simp only [List.map_cons, List.sum_cons]; omega
                                  have hle := hsum gs' guards h6
                                  simp only [List.length_nil] at hl4; dsimp only; omega

/-- Number of variables of any decoded `OracleCNF` is bounded by the input word length. -/
theorem decodeOracleCNF_numVars_le {w : Word} {φ : OracleCNF} (h : decodeOracleCNF w = some φ) :
    φ.numVars ≤ w.length :=
  (decodeOracleCNF_size_bounds h).1

/-- Canonical relativized satisfiability language `SAT^A`: accepts encodings of well-formed
`OracleCNF` formulas satisfiable under oracle `A`. -/
def SAT_Oracle (A : Oracle) (w : Word) : Bool :=
  match decodeOracleCNF w with
  | some φ => φ.isWellFormed && φ.satBool A
  | none => false

/-- Unrelativized `SAT` language obtained at `emptyOracle`. -/
def SAT_Unrelativized : Word → Bool := SAT_Oracle emptyOracle

/-- On any encoded well-formed `OracleCNF` formula, `SAT_Oracle A` decides `φ.sat A`. -/
theorem sat_oracle_encodeOracleCNF (A : Oracle) (φ : OracleCNF) (hwf : φ.isWellFormed = true) :
    SAT_Oracle A (encodeOracleCNF φ) = true ↔ φ.sat A := by
  simp [SAT_Oracle, hwf, OracleCNF.satBool_eq_true_iff]

/-- Canonical well-formed unsatisfiable `OracleCNF` (zero variables, one empty clause). -/
def unsatOracleCNF : OracleCNF := ⟨0, [[]], []⟩

/-- Total well-formed decoder for `OracleCNF`: returns `φ` if `decodeOracleCNF w = some φ` and
`φ.isWellFormed = true`, and otherwise returns `unsatOracleCNF`. -/
def decodeOracleCNFSafe (w : Word) : OracleCNF :=
  match decodeOracleCNF w with
  | some φ => if φ.isWellFormed then φ else unsatOracleCNF
  | none => unsatOracleCNF

/-- `decodeOracleCNFSafe w` is always well-formed. -/
@[simp] theorem decodeOracleCNFSafe_isWellFormed (w : Word) :
    (decodeOracleCNFSafe w).isWellFormed = true := by
  unfold decodeOracleCNFSafe
  cases hd : decodeOracleCNF w with
  | none => rfl
  | some φ =>
      by_cases h : φ.isWellFormed = true
      · simp [h]
      · dsimp only; rw [Bool.eq_false_iff.mpr h]; rfl

/-- `decodeOracleCNFSafe w` preserves satisfiability under `SAT_Oracle A` for every word `w`. -/
@[simp] theorem decodeOracleCNFSafe_satBool (A : Oracle) (w : Word) :
    (decodeOracleCNFSafe w).satBool A = SAT_Oracle A w := by
  unfold decodeOracleCNFSafe SAT_Oracle
  cases hd : decodeOracleCNF w with
  | none =>
      apply Bool.eq_false_iff.mpr
      intro h
      rcases (OracleCNF.satBool_eq_true_iff A unsatOracleCNF).mp h with ⟨σ, hσ⟩
      simp [unsatOracleCNF, OracleCNF.eval, OracleCNF.evalWord, Clause.evalWord] at hσ
  | some φ =>
      by_cases h : φ.isWellFormed = true
      · simp [h]
      · have hf : φ.isWellFormed = false := Bool.eq_false_iff.mpr h
        simp only [hf, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
        apply Bool.eq_false_iff.mpr
        intro hs
        rcases (OracleCNF.satBool_eq_true_iff A unsatOracleCNF).mp hs with ⟨σ, hσ⟩
        simp [unsatOracleCNF, OracleCNF.eval, OracleCNF.evalWord, Clause.evalWord] at hσ

/-! ## Section 3: Concrete Clocked Relativized `OracleProg` Model -/

/-- Slices a Boolean vector `v` into consecutive chunks whose lengths are given by `lens`. -/
def sliceByLens : List Nat → Word → List Word
  | [], _ => []
  | l :: ls, v => v.take l :: sliceByLens ls (v.drop l)

/-- Deterministic replay of weight binary search on `[0, m]` driven by a Boolean history `h`. -/
def replayRange (m : Nat) (h : Word) : Nat × Nat :=
  h.foldl (fun (lo, hi) b =>
    let mid := (lo + hi + 1) / 2
    if b then (mid, hi) else (lo, mid - 1)) (0, m)

/-- Deterministic replay of candidate-list halving driven by a Boolean history `h`. -/
def replayCands (cands : List Word) (h : Word) : List Word :=
  h.foldl (fun xs b =>
    let half := (xs.length + 1) / 2
    if b then xs.take half else xs.drop half) cands

/-- Quadratic-length Tag-0 padded coding word `false :: encodePrefixed w ++ 0^{(|w|+2)^2}`. -/
def padSqTag0 (w : Word) : Word :=
  false :: (encodePrefixed w ++ List.replicate ((w.length + 2) ^ 2) false)

/-- Polynomial-length Tag-0 padded coding word encoding `(tag, x)` with length `> c * (|x| + 1)^k`. -/
def padPolyTag0 (tag c k : Nat) (x : Word) : Word :=
  false :: (encodePrefixed (encodeNat tag) ++ encodePrefixed x ++
    List.replicate (c * (x.length + 1) ^ k + 1) false)

/-- Countable inductive family of pure polynomial-time zero-oracle word operations.
Every constructor carries an explicit pure implementation (`evalPrim`) and explicit step cost
(`primCost`); no oracle access is possible inside `PrimWordOp`. -/
inductive PrimWordOp where
  -- Returns the input unchanged.
  | idOp
  -- Returns a fixed constant word.
  | constOp (c : Word)
  -- Projects the first component of a paired word (returning `[]` if malformed).
  | fstOp
  -- Projects the second component of a paired word (returning `[]` if malformed).
  | sndOp
  -- Prepends a constant Boolean bit to the word.
  | prependBit (b : Bool)
  -- Drops the first bit of the word.
  | tailOp
  -- Returns `[true]` if the word starts with `true`, else `[false]`.
  | headBitOp
  -- Negates the head bit of the word.
  | negHeadOp
  -- Tests equality of the two components of a paired word, returning `[true]` or `[false]`.
  | eqPairOp
  -- Wraps a word as a singleton encoded word list `[w]`.
  | singletonListOp
  -- Maps a pair `(x, y)` to the two-element encoded list `[x, y]`.
  | pairToList2Op
  -- Unpacks a two-element encoded list `[x, y]` into `pairWord x y`.
  | list2ToPairOp
  -- Returns the `i`-th element of an encoded word list (default `[]`).
  | listGetOp (i : Nat)
  -- Extracts the list of head bits of each word in an encoded word list.
  | listHeadBitsOp
  -- Evaluates all pure clauses and extracts oracle guard queries from `pairWord (encodeOracleCNF φ) σ`.
  | cnfExtractGuardQueriesOp
  -- Combines `(pairWord (encodeOracleCNF φ) σ)` with guard query answers into `[φ.isWellFormed && φ.evalWord A σ]`.
  | cnfFinishEvalOp
  -- Given `pairWord (encodeOracleCNF φ) (encodeNat i)`, returns `encodeOracleCNF (φ.substVar i true)`.
  | cnfSubstTrueOp
  -- Given `encodeOracleCNF φ`, lists `encodeOracleCNF (φ.substVar i true)` for `i < φ.numVars`.
  | cnfAllSubstTrueListOp
  -- Given `pairWord (encodeWordList φWords) (encodeNat w)`, constructs `encodeOracleCNF (censusCNF φs w)`.
  | cnfCensusOp
  -- Given `pairWord (encodeWordList φWords) (encodeWordList cands)`, builds `subsetSatCNF φs cands`.
  | cnfSubsetSatOp
  -- Generates the encoded list of all strictly increasing `k`-tuples of words from an encoded list.
  | genKTuplesOp (k : Nat)
  -- Given `pairWord (encodeNat M) (encodeWordList pats)`, runs `sauerEnum M k` and returns consistent `M`-bit vectors.
  | sauerEnumOp (k : Nat)
  -- Given `pairWord (encodeWordList candidates) (encodeNat w)`, filters `candidates` to exact Hamming weight `w`.
  | filterWeightOp
  -- Given `pairWord a (encodeWordList cands)`, forms `[pairWord a v | v ∈ cands]`.
  | pairWithEachOp
  -- Given `pairWord (encodeNat m) (encodeWordList forb)`, outputs the lex-first missing `m`-bit vector.
  | lexFirstMissingOp
  -- Given `encodeNat B`, returns `encodeWordList (allBitvecs B)`.
  | allHistoriesOp
  -- Given `x`, returns `encodeNat (c₀ * Nat.log 2 (x.length + 2) + d₀)`.
  | logBudgetOp (c₀ d₀ : Nat)
  -- Returns `[x.any id]`.
  | anyTrueOp
  -- Compares two words in left-cut padded lexicographic order, returning the smaller one.
  | leftCutSelectOp
  -- Evaluates a finite-word membership test (`decide (x ∈ words)`).
  | finiteWordMemOp (words : List Word)
  -- Returns `encodeNat x.length`.
  | lenUnaryOp
  -- Splits an encoded list at `half = (len + 1) / 2` (`false` = take left, `true` = drop left).
  | splitHalfOp (rightHalf : Bool)
  -- Extracts `encodeNat ((lo + hi + 1) / 2)` from `pairWord (encodeNat lo) (encodeNat hi)`.
  | rangeMidOp
  -- Extracts `encodeNat lo` from `pairWord (encodeNat lo) (encodeNat hi)`.
  | extractRangeLoOp
  -- Flattens an encoded list of encoded word lists into a single encoded word list.
  | flattenListsOp
  -- Given `pairWord (pairWord φsW qsListW) v`, slices `v` by inner query list lengths and zips with `φs`.
  | sliceEvalInputsOp
  -- Given `pairWord x hist`, tests `hist.length < c₁ * Nat.log 2 (x.length + 2) + d₁`.
  | histPhaseOp (c₁ d₁ : Nat)
  -- Given `pairWord x hist`, returns `hist.take B₁` (`isDrop = false`) or `hist.drop B₁` (`isDrop = true`).
  | sliceHistOp (c₁ d₁ : Nat) (isDrop : Bool)
  -- Given `pairWord (encodeNat m) h`, returns `pairWord (encodeNat lo) (encodeNat hi)` from `replayRange m h`.
  | replayRangeOp
  -- Given `pairWord (encodeWordList cands) h`, returns `encodeWordList (replayCands cands h)`.
  | replayCandsOp
  -- Encodes `w` as the quadratic-length Tag-0 query `padSqTag0 w`.
  | padSqTag0Op
  -- Encodes `x` as the polynomial-length Tag-0 query `padPolyTag0 tag c k x`.
  | padPolyTag0Op (tag c k : Nat)
  -- Swaps a paired word `(a, b) ↦ (b, a)`.
  | swapPairOp
  -- Reassociates `((a, b), c) ↦ (a, (b, c))`.
  | assocRightOp
  -- Reassociates `(a, (b, c)) ↦ ((a, b), c)`.
  | assocLeftOp
  -- Returns `encodeNat (decodeWordList x).length`.
  | listLenOp
  deriving DecidableEq, Repr

/-- Strictly increasing `k`-tuples of indices in `0 .. M - 1`. -/
def increasingTuples : Nat → Nat → List (List Nat)
  | _, 0 => [[]]
  | 0, _ + 1 => []
  | M + 1, k + 1 =>
      increasingTuples M (k + 1) ++
      (increasingTuples M k).map (fun idx => idx ++ [M])

/-- Every tuple in `increasingTuples M k` has length `k`. -/
theorem mem_increasingTuples_length {M k : Nat} {idx : List Nat}
    (h : idx ∈ increasingTuples M k) : idx.length = k := by
  induction M generalizing k idx with
  | zero =>
      cases k with
      | zero => simp [increasingTuples] at h; subst h; rfl
      | succ k' => simp [increasingTuples] at h
  | succ M ih =>
      cases k with
      | zero => simp [increasingTuples] at h; subst h; rfl
      | succ k' =>
          simp only [increasingTuples, List.mem_append, List.mem_map] at h
          rcases h with h1 | ⟨t, ht, rfl⟩
          · exact ih h1
          · simp [ih ht]

/-- Every index appearing in a tuple of `increasingTuples M k` is `< M`. -/
theorem mem_increasingTuples_lt {M k : Nat} {idx : List Nat}
    (h : idx ∈ increasingTuples M k) : ∀ i ∈ idx, i < M := by
  induction M generalizing k idx with
  | zero =>
      cases k with
      | zero => simp [increasingTuples] at h; subst h; intro i hi; cases hi
      | succ k' => simp [increasingTuples] at h
  | succ M ih =>
      cases k with
      | zero => simp [increasingTuples] at h; subst h; intro i hi; cases hi
      | succ k' =>
          simp only [increasingTuples, List.mem_append, List.mem_map] at h
          rcases h with h1 | ⟨t, ht, rfl⟩
          · intro i hi; exact Nat.lt_succ_of_lt (ih h1 i hi)
          · intro i hi
            simp only [List.mem_append, List.mem_singleton] at hi
            rcases hi with hit | rfl
            · exact Nat.lt_succ_of_lt (ih ht i hit)
            · exact Nat.lt_succ_self _

/-- Exact number of strictly increasing `k`-tuples in `{0, …, M - 1}` is `Nat.choose M k`. -/
theorem increasingTuples_length (M k : Nat) :
    (increasingTuples M k).length = Nat.choose M k := by
  induction M generalizing k with
  | zero =>
      cases k with
      | zero => rfl
      | succ k' => rfl
  | succ M ih =>
      cases k with
      | zero => rfl
      | succ k' =>
          simp only [increasingTuples, List.length_append, List.length_map, Nat.choose_succ_succ,
            Nat.succ_eq_add_one]
          rw [ih (k' + 1), ih k']
          omega

/-- Checks whether a bitvector `v` is consistent with an exclusion function `excl` on all
strictly increasing `k`-tuples in `0 .. M - 1`. -/
def isConsistentVec (M k : Nat) (excl : List Nat → Word) (v : Word) : Bool :=
  decide (v.length = M) &&
  (increasingTuples M k).all (fun idx => decide (idx.map (fun i => v.getD i false) ≠ excl idx))

/-- Checks whether extending a length-`M` vector `v` by `b` at coordinate `M` avoids every
excluded `(k + 1)`-pattern whose last coordinate is `M`. -/
def consistentWithLast (M k : Nat) (excl : List Nat → Word) (v : Word) (b : Bool) : Bool :=
  (increasingTuples M k).all (fun idx =>
    decide (idx.map (fun i => v.getD i false) ++ [b] ≠ excl (idx ++ [M])))

/-- Constructive recursive Sauer–Shelah enumerator: returns the exact duplicate-free list of all
`M`-bit vectors consistent with `excl` on every strictly increasing `k`-tuple in `{0, …, M - 1}`. -/
def sauerEnum : Nat → Nat → (List Nat → Word) → List Word
  | _, 0, _ => []
  | 0, _ + 1, _ => [[]]
  | M + 1, k + 1, excl =>
      let prev := sauerEnum M (k + 1) excl
      prev.flatMap (fun v =>
        (if consistentWithLast M k excl v false then [v ++ [false]] else []) ++
        (if consistentWithLast M k excl v true then [v ++ [true]] else []))

/-- Helper lookup in an association list `(idx, omittedPattern)` produced by running a
`k`-approximator on `increasingTuples M k`, defaulting to `List.replicate idx.length false` on
absent keys so every length-`k` key maps to a length-`k` word. -/
def lookupExclTable (tuples : List (List Nat)) (pats : List Word) (idx : List Nat) : Word :=
  match (tuples.zip pats).find? (fun p => p.1 == idx) with
  | some p => p.2
  | none => List.replicate idx.length false

/-- Padded binary real comparison on words: `x ≤_cut y` iff, padding the shorter word on the
right with `false`, `x` is lexicographically `≤ y`. -/
def leftCutLe : Word → Word → Bool
  | [], [] => true
  | [], b :: bs => if b then true else leftCutLe [] bs
  | a :: as, [] => if a then false else leftCutLe as []
  | a :: as, b :: bs =>
      if a == b then leftCutLe as bs else (!a && b)

/-- Evaluates a pure `PrimWordOp` on an input word (zero oracle queries). -/
def evalPrim : PrimWordOp → Word → Word
  | .idOp, x => x
  | .constOp c, _ => c
  | .fstOp, x => match unpairWord x with | some (a, _) => a | none => []
  | .sndOp, x => match unpairWord x with | some (_, b) => b | none => []
  | .prependBit b, x => b :: x
  | .tailOp, x => x.tail
  | .headBitOp, x => [x.headD false]
  | .negHeadOp, x => [!(x.headD false)]
  | .eqPairOp, x =>
      match unpairWord x with
      | some (a, b) => [decide (a = b)]
      | none => [false]
  | .singletonListOp, x => encodeWordList [x]
  | .pairToList2Op, x =>
      match unpairWord x with
      | some (a, b) => encodeWordList [a, b]
      | none => encodeWordList []
  | .list2ToPairOp, x =>
      match decodeWordList x with
      | [a, b] => pairWord a b
      | _ => pairWord [] []
  | .listGetOp i, x => (decodeWordList x).getD i []
  | .listHeadBitsOp, x => (decodeWordList x).map (fun w => w.headD false)
  | .cnfExtractGuardQueriesOp, x =>
      match unpairWord x with
      | some (φW, σ) =>
          match decodeOracleCNF φW with
          | some φ =>
              encodeWordList (φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ)))
          | none => encodeWordList []
      | none => encodeWordList []
  | .cnfFinishEvalOp, x =>
      match unpairWord x with
      | some (φσW, ansW) =>
          match unpairWord φσW with
          | some (φW, σ) =>
              match decodeOracleCNF φW with
              | some φ =>
                  let ansBits := decodeWordList ansW
                  let clausesOk := φ.clauses.all (fun c => c.evalWord σ)
                  let guardsOk :=
                    (φ.guards.zipIdx).all (fun (g, i) =>
                      if g.guardVars.all (fun v => σ.getD v false) then
                        ((ansBits.getD i []).headD false == g.expected)
                      else true)
                  [φ.isWellFormed && clausesOk && guardsOk]
              | none => [false]
          | none => [false]
      | none => [false]
  | .cnfSubstTrueOp, x =>
      match unpairWord x with
      | some (φW, iW) =>
          match decodeOracleCNF φW with
          | some φ => encodeOracleCNF (φ.substVar (decodeNat iW) true)
          | none => []
      | none => []
  | .cnfAllSubstTrueListOp, x =>
      match decodeOracleCNF x with
      | some φ =>
          encodeWordList ((List.range φ.numVars).map (fun i =>
            encodeOracleCNF (φ.substVar i true)))
      | none => encodeWordList []
  | .cnfCensusOp, x =>
      match unpairWord x with
      | some (φsW, wW) =>
          let φs := (decodeWordList φsW).map decodeOracleCNFSafe
          encodeOracleCNF (censusCNF φs (decodeNat wW))
      | none => []
  | .cnfSubsetSatOp, x =>
      match unpairWord x with
      | some (φsW, candsW) =>
          let φs := (decodeWordList φsW).map decodeOracleCNFSafe
          encodeOracleCNF (subsetSatCNF φs (decodeWordList candsW))
      | none => []
  | .genKTuplesOp k, x =>
      let ys := decodeWordList x
      let tuples := increasingTuples ys.length k
      encodeWordList (tuples.map (fun idx =>
        encodeWordList (idx.map (fun i => ys.getD i []))))
  | .sauerEnumOp k, x =>
      match unpairWord x with
      | some (mW, patsW) =>
          let M := decodeNat mW
          let pats := decodeWordList patsW
          let tuples := increasingTuples M k
          let excl := lookupExclTable tuples pats
          encodeWordList (sauerEnum M k excl)
      | none => encodeWordList []
  | .filterWeightOp, x =>
      match unpairWord x with
      | some (candsW, wW) =>
          let w := decodeNat wW
          encodeWordList ((decodeWordList candsW).filter (fun v => decide (hammingWeight v = w)))
      | none => encodeWordList []
  | .pairWithEachOp, x =>
      match unpairWord x with
      | some (a, candsW) =>
          encodeWordList ((decodeWordList candsW).map (fun v => pairWord a v))
      | none => encodeWordList []
  | .lexFirstMissingOp, x =>
      match unpairWord x with
      | some (mW, forbW) =>
          let m := decodeNat mW
          match lexFirstMissing m (decodeWordList forbW) with
          | some v => v
          | none => List.replicate m false
      | none => []
  | .allHistoriesOp, x =>
      encodeWordList (allBitvecs (decodeNat x))
  | .logBudgetOp c₀ d₀, x =>
      encodeNat (c₀ * Nat.log 2 (x.length + 2) + d₀)
  | .anyTrueOp, x => [x.any id]
  | .leftCutSelectOp, x =>
      match unpairWord x with
      | some (a, b) => if leftCutLe a b then a else b
      | none => []
  | .finiteWordMemOp words, x => [words.contains x]
  | .lenUnaryOp, x => encodeNat x.length
  | .splitHalfOp rightHalf, x =>
      let xs := decodeWordList x
      let half := (xs.length + 1) / 2
      encodeWordList (if rightHalf then xs.drop half else xs.take half)
  | .rangeMidOp, x =>
      match unpairWord x with
      | some (loW, hiW) => encodeNat ((decodeNat loW + decodeNat hiW + 1) / 2)
      | none => encodeNat 0
  | .extractRangeLoOp, x =>
      match unpairWord x with
      | some (loW, _) => loW
      | none => encodeNat 0
  | .flattenListsOp, x =>
      encodeWordList (((decodeWordList x).map decodeWordList).flatten)
  | .sliceEvalInputsOp, x =>
      match unpairWord x with
      | some (hdr, v) =>
          match unpairWord hdr with
          | some (φsW, qsListW) =>
              let φs := decodeWordList φsW
              let lens := (decodeWordList qsListW).map (fun qw => (decodeWordList qw).length)
              let slices := sliceByLens lens v
              encodeWordList ((φs.zip slices).map (fun p => pairWord p.1 p.2))
          | none => encodeWordList []
      | none => encodeWordList []
  | .histPhaseOp c₁ d₁, x =>
      match unpairWord x with
      | some (inp, hist) => [decide (hist.length < c₁ * Nat.log 2 (inp.length + 2) + d₁)]
      | none => [false]
  | .sliceHistOp c₁ d₁ isDrop, x =>
      match unpairWord x with
      | some (inp, hist) =>
          let b := c₁ * Nat.log 2 (inp.length + 2) + d₁
          if isDrop then hist.drop b else hist.take b
      | none => []
  | .replayRangeOp, x =>
      match unpairWord x with
      | some (mW, h) =>
          let (lo, hi) := replayRange (decodeNat mW) h
          pairWord (encodeNat lo) (encodeNat hi)
      | none => pairWord (encodeNat 0) (encodeNat 0)
  | .replayCandsOp, x =>
      match unpairWord x with
      | some (candsW, h) => encodeWordList (replayCands (decodeWordList candsW) h)
      | none => encodeWordList []
  | .padSqTag0Op, x => padSqTag0 x
  | .padPolyTag0Op tag c k, x => padPolyTag0 tag c k x
  | .swapPairOp, x =>
      match unpairWord x with
      | some (a, b) => pairWord b a
      | none => pairWord [] []
  | .assocRightOp, x =>
      match unpairWord x with
      | some (ab, c) =>
          match unpairWord ab with
          | some (a, b) => pairWord a (pairWord b c)
          | none => x
      | none => x
  | .assocLeftOp, x =>
      match unpairWord x with
      | some (a, bc) =>
          match unpairWord bc with
          | some (b, c) => pairWord (pairWord a b) c
          | none => x
      | none => x
  | .listLenOp, x => encodeNat (decodeWordList x).length

/-- Explicit step cost of a pure `PrimWordOp` on input `x` (always at least `1`). -/
def primCost (op : PrimWordOp) (x : Word) : Nat :=
  (evalPrim op x).length + x.length + 1

/-- Concrete countable syntactic AST for clocked relativized oracle programs (`OracleProg`). -/
inductive OracleProg where
  -- Pure polynomial-time word primitive (zero oracle queries).
  | prim (op : PrimWordOp)
  -- Queries oracle `A` on the current word `w`, consuming `|w| + 1` fuel and returning `[A w]`.
  | oracleQuery
  -- Sequential composition: runs `p₁` then feeds its output to `p₂`.
  | seq (p₁ p₂ : OracleProg)
  -- Runs `p₁` and `p₂` on the same input and pairs their outputs.
  | pair (p₁ p₂ : OracleProg)
  -- Conditional branch on the head bit of `cond(x)`.
  | ite (cond tBranch fBranch : OracleProg)
  -- Maps `body` over every element of an encoded `List Word`, accumulating all oracle queries.
  | mapList (body : OracleProg)
  -- Bounded iteration: decodes `pairWord (encodeNat n) state` and iterates `body` `n` times.
  | iterBounded (body : OracleProg)
  deriving DecidableEq, Repr

/-- Execution state returned by a clocked `OracleProg` run: output word, remaining fuel, and the
exact chronological list of oracle queries made. -/
structure RunOut where
  -- Output word produced by the program.
  output : Word
  -- Remaining unused fuel (`≤ initial fuel`).
  remFuel : Nat
  -- Exact chronological list of oracle queries made during execution.
  queries : List Word
  deriving DecidableEq, Repr

/-- Mutual structural helper running `body` across a list of words, threading remaining fuel and
accumulating query traces. -/
def runList (stepFn : Word → Nat → Option RunOut) : List Word → Nat → Option (List Word × Nat × List Word)
  | [], fuel => some ([], fuel, [])
  | w :: ws, fuel =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match stepFn w fuel' with
          | none => none
          | some r1 =>
              match runList stepFn ws r1.remFuel with
              | none => none
              | some (outs, rem, qs2) => some (r1.output :: outs, rem, r1.queries ++ qs2)

/-- Bounded iteration helper threading state, remaining fuel, and query traces across `n` steps. -/
def runIter (stepFn : Word → Nat → Option RunOut) : Nat → Word → Nat → Option RunOut
  | 0, st, fuel => some ⟨st, fuel, []⟩
  | n + 1, st, fuel =>
      match fuel with
      | 0 => none
      | fuel' + 1 =>
          match stepFn st fuel' with
          | none => none
          | some r1 =>
              match runIter stepFn n r1.output r1.remFuel with
              | none => none
              | some r2 => some ⟨r2.output, r2.remFuel, r1.queries ++ r2.queries⟩

/-- Clocked deterministic execution semantics of `OracleProg` relative to oracle `A`, input `x`,
and step budget `fuel`. Every oracle query on `q` requires `q.length + 1 ≤ fuel`, deducts
`q.length + 1` fuel, and appends `q` to `queries`. -/
def OracleProg.run : OracleProg → Oracle → Word → Nat → Option RunOut
  | .prim op, _, x, fuel =>
      let cost := primCost op x
      if cost ≤ fuel then
        some ⟨evalPrim op x, fuel - cost, []⟩
      else none
  | .oracleQuery, A, x, fuel =>
      let cost := x.length + 1
      if cost ≤ fuel then
        some ⟨[A x], fuel - cost, [x]⟩
      else none
  | .seq p₁ p₂, A, x, fuel =>
      match p₁.run A x fuel with
      | none => none
      | some r1 =>
          match p₂.run A r1.output r1.remFuel with
          | none => none
          | some r2 => some ⟨r2.output, r2.remFuel, r1.queries ++ r2.queries⟩
  | .pair p₁ p₂, A, x, fuel =>
      match p₁.run A x fuel with
      | none => none
      | some r1 =>
          match p₂.run A x r1.remFuel with
          | none => none
          | some r2 =>
              let out := pairWord r1.output r2.output
              let cost := out.length + 1
              if cost ≤ r2.remFuel then
                some ⟨out, r2.remFuel - cost, r1.queries ++ r2.queries⟩
              else none
  | .ite c t f, A, x, fuel =>
      match c.run A x fuel with
      | none => none
      | some rc =>
          if rc.output.headD false then
            match t.run A x rc.remFuel with
            | none => none
            | some rb => some ⟨rb.output, rb.remFuel, rc.queries ++ rb.queries⟩
          else
            match f.run A x rc.remFuel with
            | none => none
            | some rb => some ⟨rb.output, rb.remFuel, rc.queries ++ rb.queries⟩
  | .mapList body, A, x, fuel =>
      let xs := decodeWordList x
      let overhead := x.length + 1
      if overhead ≤ fuel then
        match runList (fun w fl => body.run A w fl) xs (fuel - overhead) with
        | none => none
        | some (outs, rem, qs) =>
            let out := encodeWordList outs
            let encCost := out.length + 1
            if encCost ≤ rem then
              some ⟨out, rem - encCost, qs⟩
            else none
      else none
  | .iterBounded body, A, x, fuel =>
      match unpairWord x with
      | some (nW, st) =>
          let overhead := x.length + 1
          if overhead ≤ fuel then
            runIter (fun w fl => body.run A w fl) (decodeNat nW) st (fuel - overhead)
          else none
      | none => none
termination_by p => p

/-- Remaining fuel never exceeds initial fuel, total queries never exceed fuel spent, and every
queried word has length strictly less than the initial fuel. -/
theorem OracleProg.run_bounds (p : OracleProg) (A : Oracle) (x : Word) (fuel : Nat)
    (r : RunOut) (h : p.run A x fuel = some r) :
    r.remFuel ≤ fuel ∧ r.queries.length ≤ fuel - r.remFuel ∧
      ∀ q ∈ r.queries, q.length < fuel := by
  induction p generalizing x fuel r with
  | prim op =>
      simp only [OracleProg.run] at h
      split at h
      · simp only [Option.some.injEq] at h; subst h
        exact ⟨Nat.sub_le _ _, by simp, fun q hq => by cases hq⟩
      · cases h
  | oracleQuery =>
      simp only [OracleProg.run] at h
      split at h
      · rename_i hle; simp only [Option.some.injEq] at h; subst h
        refine ⟨Nat.sub_le _ _, by simp; omega, fun q hq => ?_⟩
        simp only [List.mem_singleton] at hq; subst hq; omega
      · cases h
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A r1.output r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
              obtain ⟨hf1, hq1, hl1⟩ := ih₁ x fuel r1 h1
              obtain ⟨hf2, hq2, hl2⟩ := ih₂ r1.output r1.remFuel r2 h2
              refine ⟨le_trans hf2 hf1, by simp only [List.length_append]; omega, fun q hq => ?_⟩
              rcases List.mem_append.mp hq with hq' | hq'
              · exact hl1 q hq'
              · exact lt_of_lt_of_le (hl2 q hq') hf1
  | pair p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A x r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hcost; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hf1, hq1, hl1⟩ := ih₁ x fuel r1 h1
                obtain ⟨hf2, hq2, hl2⟩ := ih₂ x r1.remFuel r2 h2
                refine ⟨le_trans (Nat.sub_le _ _) (le_trans hf2 hf1),
                  by simp only [List.length_append]; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq' | hq'
                · exact hl1 q hq'
                · exact lt_of_lt_of_le (hl2 q hq') hf1
              · cases h
  | ite c t f ihc iht ihf =>
      simp only [OracleProg.run] at h
      cases hc : c.run A x fuel with
      | none => rw [hc] at h; cases h
      | some rc =>
          rw [hc] at h; dsimp only at h
          obtain ⟨hfc, hqc, hlc⟩ := ihc x fuel rc hc
          split at h
          · cases hb : t.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hfb, hqb, hlb⟩ := iht x rc.remFuel rb hb
                refine ⟨le_trans hfb hfc, by simp only [List.length_append]; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq' | hq'
                · exact hlc q hq'
                · exact lt_of_lt_of_le (hlb q hq') hfc
          · cases hb : f.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
                obtain ⟨hfb, hqb, hlb⟩ := ihf x rc.remFuel rb hb
                refine ⟨le_trans hfb hfc, by simp only [List.length_append]; omega, fun q hq => ?_⟩
                rcases List.mem_append.mp hq with hq' | hq'
                · exact hlc q hq'
                · exact lt_of_lt_of_le (hlb q hq') hfc
  | mapList body ih =>
      simp only [OracleProg.run] at h
      split at h
      · rename_i hov
        have hrl : ∀ (ws : List Word) (fl : Nat) (outs : List Word) (rem : Nat) (qs : List Word),
            runList (fun w f => body.run A w f) ws fl = some (outs, rem, qs) →
            rem ≤ fl ∧ qs.length ≤ fl - rem ∧ ∀ q ∈ qs, q.length < fl := by
          intro ws
          induction ws with
          | nil =>
              intro fl outs rem qs hr
              simp only [runList, Option.some.injEq, Prod.mk.injEq] at hr
              rcases hr with ⟨rfl, rfl, rfl⟩
              exact ⟨le_rfl, by simp, fun q hq => by cases hq⟩
          | cons w ws ihws =>
              intro fl outs rem qs hr
              cases fl with
              | zero => simp [runList] at hr
              | succ fl' =>
                  simp only [runList] at hr
                  cases h1 : body.run A w fl' with
                  | none => rw [h1] at hr; cases hr
                  | some r1 =>
                      rw [h1] at hr; dsimp only at hr
                      cases h2 : runList (fun w f => body.run A w f) ws r1.remFuel with
                      | none => rw [h2] at hr; cases hr
                      | some p2 =>
                          rw [h2] at hr; dsimp only at hr
                          rcases p2 with ⟨outs2, rem2, qs2⟩
                          simp only [Option.some.injEq, Prod.mk.injEq] at hr
                          rcases hr with ⟨rfl, rfl, rfl⟩
                          obtain ⟨hf1, hq1, hl1⟩ := ih w fl' r1 h1
                          obtain ⟨hf2, hq2, hl2⟩ := ihws r1.remFuel outs2 rem2 qs2 h2
                          refine ⟨by omega, ?_, ?_⟩
                          · simp only [List.length_append]; omega
                          · intro q hq
                            rcases List.mem_append.mp hq with hq' | hq'
                            · exact Nat.lt_succ_of_lt (hl1 q hq')
                            · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hl2 q hq') hf1)
        cases hlist : runList (fun w fl => body.run A w fl) (decodeWordList x)
            (fuel - (x.length + 1)) with
        | none => rw [hlist] at h; cases h
        | some p =>
            rw [hlist] at h; dsimp only at h
            rcases p with ⟨outs, rem, qs⟩
            split at h
            · rename_i henc
              dsimp only at henc
              simp only [Option.some.injEq] at h
              subst h
              obtain ⟨hrem, hqlen, hqlt⟩ := hrl _ _ outs rem qs hlist
              dsimp only
              refine ⟨by omega, by omega, fun q hq => lt_of_lt_of_le (hqlt q hq) (Nat.sub_le _ _)⟩
            · cases h
      · cases h
  | iterBounded body ih =>
      simp only [OracleProg.run] at h
      cases hunp : unpairWord x with
      | none => rw [hunp] at h; cases h
      | some pr =>
          rw [hunp] at h; dsimp only at h
          rcases pr with ⟨nW, st⟩
          split at h
          · rename_i hov
            have hri : ∀ (n : Nat) (s : Word) (fl : Nat) (out : RunOut),
                runIter (fun w f => body.run A w f) n s fl = some out →
                out.remFuel ≤ fl ∧ out.queries.length ≤ fl - out.remFuel ∧
                  ∀ q ∈ out.queries, q.length < fl := by
              intro n
              induction n with
              | zero =>
                  intro s fl out hr
                  simp only [runIter, Option.some.injEq] at hr
                  subst hr
                  exact ⟨le_rfl, by simp, fun q hq => by cases hq⟩
              | succ n ihn =>
                  intro s fl out hr
                  cases fl with
                  | zero => simp [runIter] at hr
                  | succ fl' =>
                      simp only [runIter] at hr
                      cases h1 : body.run A s fl' with
                      | none => rw [h1] at hr; cases hr
                      | some r1 =>
                          rw [h1] at hr; dsimp only at hr
                          cases h2 : runIter (fun w f => body.run A w f) n r1.output r1.remFuel with
                          | none => rw [h2] at hr; cases hr
                          | some r2 =>
                              rw [h2] at hr; dsimp only at hr
                              simp only [Option.some.injEq] at hr
                              subst hr
                              obtain ⟨hf1, hq1, hl1⟩ := ih s fl' r1 h1
                              obtain ⟨hf2, hq2, hl2⟩ := ihn r1.output r1.remFuel r2 h2
                              dsimp only
                              refine ⟨by omega, ?_, ?_⟩
                              · simp only [List.length_append]; omega
                              · intro q hq
                                rcases List.mem_append.mp hq with hq' | hq'
                                · exact Nat.lt_succ_of_lt (hl1 q hq')
                                · exact Nat.lt_succ_of_lt (lt_of_lt_of_le (hl2 q hq') hf1)
            obtain ⟨hrem, hqlen, hqlt⟩ := hri (decodeNat nW) st (fuel - (x.length + 1)) r h
            exact ⟨by omega, by omega, fun q hq => lt_of_lt_of_le (hqlt q hq) (Nat.sub_le _ _)⟩
          · cases h

/-- Fuel monotonicity: increasing fuel by `d` preserves output and query trace while adding `d` to
`remFuel`. -/
theorem OracleProg.run_fuel_add (p : OracleProg) (A : Oracle) (x : Word) (fuel d : Nat)
    (r : RunOut) (h : p.run A x fuel = some r) :
    p.run A x (fuel + d) = some ⟨r.output, r.remFuel + d, r.queries⟩ := by
  induction p generalizing x fuel r with
  | prim op =>
      simp only [OracleProg.run] at h ⊢
      split at h
      · rename_i hle; simp only [Option.some.injEq] at h; subst h
        have hle' : primCost op x ≤ fuel + d := by omega
        simp only [hle', ↓reduceIte, Option.some.injEq, RunOut.mk.injEq, true_and, and_true]; omega
      · cases h
  | oracleQuery =>
      simp only [OracleProg.run] at h ⊢
      split at h
      · rename_i hle; simp only [Option.some.injEq] at h; subst h
        have hle' : x.length + 1 ≤ fuel + d := by omega
        simp only [hle', ↓reduceIte, Option.some.injEq, RunOut.mk.injEq, true_and, and_true]; omega
      · cases h
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h ⊢
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A r1.output r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
              rw [ih₁ x fuel r1 h1]; dsimp only; rw [ih₂ r1.output r1.remFuel r2 h2]
  | pair p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h ⊢
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A x r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hcost; simp only [Option.some.injEq] at h; subst h
                rw [ih₁ x fuel r1 h1]; dsimp only; rw [ih₂ x r1.remFuel r2 h2]
                have hcost' : (pairWord r1.output r2.output).length + 1 ≤ r2.remFuel + d := by omega
                simp only [hcost', ↓reduceIte, Option.some.injEq, RunOut.mk.injEq, true_and, and_true]
                omega
              · cases h
  | ite c t f ihc iht ihf =>
      simp only [OracleProg.run] at h ⊢
      cases hc : c.run A x fuel with
      | none => rw [hc] at h; cases h
      | some rc =>
          rw [hc] at h; dsimp only at h; rw [ihc x fuel rc hc]; dsimp only
          split at h
          · rename_i hcond; simp only [hcond, ↓reduceIte]
            cases hb : t.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
                rw [iht x rc.remFuel rb hb]
          · rename_i hcond
            have hcond' : rc.output.headD false = false := Bool.eq_false_iff.mpr hcond
            simp only [hcond', Bool.false_eq_true, ↓reduceIte]
            cases hb : f.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h; simp only [Option.some.injEq] at h; subst h
                rw [ihf x rc.remFuel rb hb]
  | mapList body ih =>
      simp only [OracleProg.run] at h ⊢
      split at h
      · rename_i hov
        have hov' : x.length + 1 ≤ fuel + d := by omega
        simp only [hov', ↓reduceIte]
        have hrl : ∀ (ws : List Word) (fl : Nat) (outs : List Word) (rem : Nat) (qs : List Word),
            runList (fun w f => body.run A w f) ws fl = some (outs, rem, qs) →
            runList (fun w f => body.run A w f) ws (fl + d) = some (outs, rem + d, qs) := by
          intro ws
          induction ws with
          | nil =>
              intro fl outs rem qs hr
              simp only [runList, Option.some.injEq, Prod.mk.injEq] at hr ⊢
              rcases hr with ⟨rfl, rfl, rfl⟩
              exact ⟨rfl, rfl, rfl⟩
          | cons w ws ihws =>
              intro fl outs rem qs hr
              cases fl with
              | zero => simp [runList] at hr
              | succ fl' =>
                  simp only [runList] at hr
                  cases h1 : body.run A w fl' with
                  | none => rw [h1] at hr; cases hr
                  | some r1 =>
                      rw [h1] at hr; dsimp only at hr
                      cases h2 : runList (fun w f => body.run A w f) ws r1.remFuel with
                      | none => rw [h2] at hr; cases hr
                      | some p2 =>
                          rw [h2] at hr; dsimp only at hr
                          rcases p2 with ⟨outs2, rem2, qs2⟩
                          simp only [Option.some.injEq, Prod.mk.injEq] at hr
                          rcases hr with ⟨rfl, rfl, rfl⟩
                          rw [show fl' + 1 + d = (fl' + d) + 1 by omega]
                          simp only [runList]
                          rw [ih w fl' r1 h1]; dsimp only
                          rw [ihws r1.remFuel outs2 rem2 qs2 h2]
        cases hlist : runList (fun w fl => body.run A w fl) (decodeWordList x)
            (fuel - (x.length + 1)) with
        | none => rw [hlist] at h; cases h
        | some p =>
            rw [hlist] at h; dsimp only at h
            rcases p with ⟨outs, rem, qs⟩
            split at h
            · rename_i henc
              dsimp only at henc
              simp only [Option.some.injEq] at h
              subst h
              rw [show fuel + d - (x.length + 1) = (fuel - (x.length + 1)) + d by omega]
              rw [hrl _ _ outs rem qs hlist]
              dsimp only
              have henc' : (encodeWordList outs).length + 1 ≤ rem + d := by omega
              simp only [henc', ↓reduceIte, Option.some.injEq, RunOut.mk.injEq, true_and, and_true]
              omega
            · cases h
      · cases h
  | iterBounded body ih =>
      simp only [OracleProg.run] at h ⊢
      cases hunp : unpairWord x with
      | none => rw [hunp] at h; cases h
      | some pr =>
          rw [hunp] at h; dsimp only at h
          rcases pr with ⟨nW, st⟩
          split at h
          · rename_i hov
            have hov' : x.length + 1 ≤ fuel + d := by omega
            simp only [hov', ↓reduceIte]
            have hri : ∀ (n : Nat) (s : Word) (fl : Nat) (out : RunOut),
                runIter (fun w f => body.run A w f) n s fl = some out →
                runIter (fun w f => body.run A w f) n s (fl + d) =
                  some ⟨out.output, out.remFuel + d, out.queries⟩ := by
              intro n
              induction n with
              | zero =>
                  intro s fl out hr
                  simp only [runIter, Option.some.injEq] at hr ⊢
                  subst hr; rfl
              | succ n ihn =>
                  intro s fl out hr
                  cases fl with
                  | zero => simp [runIter] at hr
                  | succ fl' =>
                      simp only [runIter] at hr
                      cases h1 : body.run A s fl' with
                      | none => rw [h1] at hr; cases hr
                      | some r1 =>
                          rw [h1] at hr; dsimp only at hr
                          cases h2 : runIter (fun w f => body.run A w f) n r1.output r1.remFuel with
                          | none => rw [h2] at hr; cases hr
                          | some r2 =>
                              rw [h2] at hr; dsimp only at hr
                              simp only [Option.some.injEq] at hr
                              subst hr
                              rw [show fl' + 1 + d = (fl' + d) + 1 by omega]
                              simp only [runIter]
                              rw [ih s fl' r1 h1]; dsimp only
                              rw [ihn r1.output r1.remFuel r2 h2]
            rw [show fuel + d - (x.length + 1) = (fuel - (x.length + 1)) + d by omega]
            exact hri (decodeNat nW) st (fuel - (x.length + 1)) r h
          · cases h

/-- Monotonicity corollary: if `p.run A x fuel₁ = some r` and `fuel₁ ≤ fuel₂`, then
`p.run A x fuel₂` succeeds with the exact same `output` and `queries`. -/
theorem OracleProg.run_fuel_mono {p : OracleProg} {A : Oracle} {x : Word} {fuel₁ fuel₂ : Nat}
    {r : RunOut} (hle : fuel₁ ≤ fuel₂) (h : p.run A x fuel₁ = some r) :
    ∃ r', p.run A x fuel₂ = some r' ∧ r'.output = r.output ∧ r'.queries = r.queries := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  exact ⟨⟨r.output, r.remFuel + d, r.queries⟩, p.run_fuel_add A x fuel₁ d r h, rfl, rfl⟩

/-- **Oracle Agreement Invariance (`OracleProg.run_congr`):** If `p.run A x fuel = some r` and
oracle `B` agrees with `A` on every query in `r.queries`, then `p.run B x fuel = some r`. -/
theorem OracleProg.run_congr (p : OracleProg) (A B : Oracle) (x : Word) (fuel : Nat)
    (r : RunOut) (h : p.run A x fuel = some r) (hagree : ∀ q ∈ r.queries, A q = B q) :
    p.run B x fuel = some r := by
  induction p generalizing x fuel r with
  | prim op =>
      simpa [OracleProg.run] using h
  | oracleQuery =>
      simp only [OracleProg.run] at h ⊢
      split at h
      · rename_i hle
        simp only [Option.some.injEq] at h
        subst h
        have hx : A x = B x := hagree x (by simp)
        simp [hle, hx]
      · cases h
  | seq p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h ⊢
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A r1.output r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h
              simp only [Option.some.injEq] at h
              subst h
              rw [ih₁ x fuel r1 h1 (fun q hq => hagree q (List.mem_append_left _ hq))]
              dsimp only
              rw [ih₂ r1.output r1.remFuel r2 h2 (fun q hq => hagree q (List.mem_append_right _ hq))]
  | pair p₁ p₂ ih₁ ih₂ =>
      simp only [OracleProg.run] at h ⊢
      cases h1 : p₁.run A x fuel with
      | none => rw [h1] at h; cases h
      | some r1 =>
          rw [h1] at h; dsimp only at h
          cases h2 : p₂.run A x r1.remFuel with
          | none => rw [h2] at h; cases h
          | some r2 =>
              rw [h2] at h; dsimp only at h
              split at h
              · rename_i hcost
                simp only [Option.some.injEq] at h
                subst h
                rw [ih₁ x fuel r1 h1 (fun q hq => hagree q (List.mem_append_left _ hq))]
                dsimp only
                rw [ih₂ x r1.remFuel r2 h2 (fun q hq => hagree q (List.mem_append_right _ hq))]
                dsimp only
                simp only [hcost, ↓reduceIte]
              · cases h
  | ite c t f ihc iht ihf =>
      simp only [OracleProg.run] at h ⊢
      cases hc : c.run A x fuel with
      | none => rw [hc] at h; cases h
      | some rc =>
          rw [hc] at h; dsimp only at h
          split at h
          · rename_i hcond
            cases hb : t.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h
                simp only [Option.some.injEq] at h
                subst h
                rw [ihc x fuel rc hc (fun q hq => hagree q (List.mem_append_left _ hq))]
                dsimp only
                simp only [hcond, ↓reduceIte]
                rw [iht x rc.remFuel rb hb (fun q hq => hagree q (List.mem_append_right _ hq))]
          · rename_i hcond
            cases hb : f.run A x rc.remFuel with
            | none => rw [hb] at h; cases h
            | some rb =>
                rw [hb] at h; dsimp only at h
                simp only [Option.some.injEq] at h
                subst h
                rw [ihc x fuel rc hc (fun q hq => hagree q (List.mem_append_left _ hq))]
                dsimp only
                have hcond' : rc.output.headD false = false := Bool.eq_false_iff.mpr hcond
                simp only [hcond', Bool.false_eq_true, ↓reduceIte]
                rw [ihf x rc.remFuel rb hb (fun q hq => hagree q (List.mem_append_right _ hq))]
  | mapList body ih =>
      simp only [OracleProg.run] at h ⊢
      split at h
      · rename_i hov
        simp only [hov, ↓reduceIte]
        have hrl : ∀ (ws : List Word) (fl : Nat) (outs : List Word) (rem : Nat) (qs : List Word),
            runList (fun w f => body.run A w f) ws fl = some (outs, rem, qs) →
            (∀ q ∈ qs, A q = B q) →
            runList (fun w f => body.run B w f) ws fl = some (outs, rem, qs) := by
          intro ws
          induction ws with
          | nil => intro fl outs rem qs hr _; exact hr
          | cons w ws ihws =>
              intro fl outs rem qs hr hag
              cases fl with
              | zero => simp [runList] at hr
              | succ fl' =>
                  simp only [runList] at hr ⊢
                  cases h1 : body.run A w fl' with
                  | none => rw [h1] at hr; cases hr
                  | some r1 =>
                      rw [h1] at hr; dsimp only at hr
                      cases h2 : runList (fun w f => body.run A w f) ws r1.remFuel with
                      | none => rw [h2] at hr; cases hr
                      | some p2 =>
                          rw [h2] at hr; dsimp only at hr
                          rcases p2 with ⟨outs2, rem2, qs2⟩
                          simp only [Option.some.injEq, Prod.mk.injEq] at hr
                          rcases hr with ⟨rfl, rfl, rfl⟩
                          rw [ih w fl' r1 h1 (fun q hq => hag q (List.mem_append_left _ hq))]
                          dsimp only
                          rw [ihws r1.remFuel outs2 rem2 qs2 h2
                            (fun q hq => hag q (List.mem_append_right _ hq))]
        cases hlist : runList (fun w fl => body.run A w fl) (decodeWordList x)
            (fuel - (x.length + 1)) with
        | none => rw [hlist] at h; cases h
        | some p =>
            rw [hlist] at h; dsimp only at h
            rcases p with ⟨outs, rem, qs⟩
            split at h
            · rename_i henc
              simp only [Option.some.injEq] at h
              subst h
              rw [hrl _ _ outs rem qs hlist hagree]
              simp [henc]
            · cases h
      · cases h
  | iterBounded body ih =>
      simp only [OracleProg.run] at h ⊢
      cases hunp : unpairWord x with
      | none => rw [hunp] at h; cases h
      | some pr =>
          rw [hunp] at h; dsimp only at h
          rcases pr with ⟨nW, st⟩
          split at h
          · rename_i hov
            simp only [hov, ↓reduceIte]
            have hri : ∀ (n : Nat) (s : Word) (fl : Nat) (out : RunOut),
                runIter (fun w f => body.run A w f) n s fl = some out →
                (∀ q ∈ out.queries, A q = B q) →
                runIter (fun w f => body.run B w f) n s fl = some out := by
              intro n
              induction n with
              | zero => intro s fl out hr _; exact hr
              | succ n ihn =>
                  intro s fl out hr hag
                  cases fl with
                  | zero => simp [runIter] at hr
                  | succ fl' =>
                      simp only [runIter] at hr ⊢
                      cases h1 : body.run A s fl' with
                      | none => rw [h1] at hr; cases hr
                      | some r1 =>
                          rw [h1] at hr; dsimp only at hr
                          cases h2 : runIter (fun w f => body.run A w f) n r1.output r1.remFuel with
                          | none => rw [h2] at hr; cases hr
                          | some r2 =>
                              rw [h2] at hr; dsimp only at hr
                              simp only [Option.some.injEq] at hr
                              subst hr
                              rw [ih s fl' r1 h1 (fun q hq => hag q (List.mem_append_left _ hq))]
                              dsimp only
                              rw [ihn r1.output r1.remFuel r2 h2
                                (fun q hq => hag q (List.mem_append_right _ hq))]
            exact hri (decodeNat nW) st (fuel - (x.length + 1)) r h hagree
          · cases h

/-- Stepping lemma for `.prim op`. -/
theorem OracleProg.run_prim (op : PrimWordOp) (A : Oracle) (x : Word) (fuel : Nat)
    (h : primCost op x ≤ fuel) :
    (OracleProg.prim op).run A x fuel = some ⟨evalPrim op x, fuel - primCost op x, []⟩ := by
  simp only [OracleProg.run, h, ↓reduceIte]

/-- Stepping lemma for `.seq p₁ p₂`. -/
theorem OracleProg.run_seq {p₁ p₂ : OracleProg} {A : Oracle} {x : Word} {fuel : Nat}
    {r1 r2 : RunOut} (h1 : p₁.run A x fuel = some r1)
    (h2 : p₂.run A r1.output r1.remFuel = some r2) :
    (p₁.seq p₂).run A x fuel = some ⟨r2.output, r2.remFuel, r1.queries ++ r2.queries⟩ := by
  simp only [OracleProg.run, h1, h2]

/-- Stepping lemma for `.pair p₁ p₂`. -/
theorem OracleProg.run_pair {p₁ p₂ : OracleProg} {A : Oracle} {x : Word} {fuel : Nat}
    {r1 r2 : RunOut} (h1 : p₁.run A x fuel = some r1) (h2 : p₂.run A x r1.remFuel = some r2)
    (hc : (pairWord r1.output r2.output).length + 1 ≤ r2.remFuel) :
    (p₁.pair p₂).run A x fuel =
      some ⟨pairWord r1.output r2.output, r2.remFuel - ((pairWord r1.output r2.output).length + 1),
        r1.queries ++ r2.queries⟩ := by
  simp only [OracleProg.run, h1, h2, hc, ↓reduceIte]

/-- Stepping lemma for `.ite c t f` when the condition head bit is `true`. -/
theorem OracleProg.run_ite_true {c t f : OracleProg} {A : Oracle} {x : Word} {fuel : Nat}
    {rc rb : RunOut} (hc : c.run A x fuel = some rc) (hbit : rc.output.headD false = true)
    (hb : t.run A x rc.remFuel = some rb) :
    (c.ite t f).run A x fuel = some ⟨rb.output, rb.remFuel, rc.queries ++ rb.queries⟩ := by
  simp only [OracleProg.run, hc, hbit, ↓reduceIte, hb]

/-- Stepping lemma for `.ite c t f` when the condition head bit is `false`. -/
theorem OracleProg.run_ite_false {c t f : OracleProg} {A : Oracle} {x : Word} {fuel : Nat}
    {rc rb : RunOut} (hc : c.run A x fuel = some rc) (hbit : rc.output.headD false = false)
    (hb : f.run A x rc.remFuel = some rb) :
    (c.ite t f).run A x fuel = some ⟨rb.output, rb.remFuel, rc.queries ++ rb.queries⟩ := by
  simp only [OracleProg.run, hc, hbit, Bool.false_eq_true, ↓reduceIte, hb]

/-- Countability of `PrimWordOp` via an explicit encoder/decoder pair into a countable product. -/
instance instCountablePrimWordOp : Countable PrimWordOp := by
  let enc : PrimWordOp → Nat × Word × List Word × Nat × Nat × Nat × Bool := fun
    | .idOp => (0, [], [], 0, 0, 0, false)
    | .constOp c => (1, c, [], 0, 0, 0, false)
    | .fstOp => (2, [], [], 0, 0, 0, false)
    | .sndOp => (3, [], [], 0, 0, 0, false)
    | .prependBit b => (4, [], [], 0, 0, 0, b)
    | .tailOp => (5, [], [], 0, 0, 0, false)
    | .headBitOp => (6, [], [], 0, 0, 0, false)
    | .negHeadOp => (7, [], [], 0, 0, 0, false)
    | .eqPairOp => (8, [], [], 0, 0, 0, false)
    | .singletonListOp => (9, [], [], 0, 0, 0, false)
    | .pairToList2Op => (10, [], [], 0, 0, 0, false)
    | .list2ToPairOp => (11, [], [], 0, 0, 0, false)
    | .listGetOp i => (12, [], [], i, 0, 0, false)
    | .listHeadBitsOp => (13, [], [], 0, 0, 0, false)
    | .cnfExtractGuardQueriesOp => (14, [], [], 0, 0, 0, false)
    | .cnfFinishEvalOp => (15, [], [], 0, 0, 0, false)
    | .cnfSubstTrueOp => (16, [], [], 0, 0, 0, false)
    | .cnfAllSubstTrueListOp => (17, [], [], 0, 0, 0, false)
    | .cnfCensusOp => (18, [], [], 0, 0, 0, false)
    | .cnfSubsetSatOp => (19, [], [], 0, 0, 0, false)
    | .genKTuplesOp k => (20, [], [], k, 0, 0, false)
    | .sauerEnumOp k => (21, [], [], k, 0, 0, false)
    | .filterWeightOp => (22, [], [], 0, 0, 0, false)
    | .pairWithEachOp => (23, [], [], 0, 0, 0, false)
    | .lexFirstMissingOp => (24, [], [], 0, 0, 0, false)
    | .allHistoriesOp => (25, [], [], 0, 0, 0, false)
    | .logBudgetOp c₀ d₀ => (26, [], [], c₀, d₀, 0, false)
    | .anyTrueOp => (27, [], [], 0, 0, 0, false)
    | .leftCutSelectOp => (28, [], [], 0, 0, 0, false)
    | .finiteWordMemOp ws => (29, [], ws, 0, 0, 0, false)
    | .lenUnaryOp => (30, [], [], 0, 0, 0, false)
    | .splitHalfOp b => (31, [], [], 0, 0, 0, b)
    | .rangeMidOp => (32, [], [], 0, 0, 0, false)
    | .extractRangeLoOp => (33, [], [], 0, 0, 0, false)
    | .flattenListsOp => (34, [], [], 0, 0, 0, false)
    | .sliceEvalInputsOp => (35, [], [], 0, 0, 0, false)
    | .histPhaseOp c₁ d₁ => (36, [], [], c₁, d₁, 0, false)
    | .sliceHistOp c₁ d₁ b => (37, [], [], c₁, d₁, 0, b)
    | .replayRangeOp => (38, [], [], 0, 0, 0, false)
    | .replayCandsOp => (39, [], [], 0, 0, 0, false)
    | .padSqTag0Op => (40, [], [], 0, 0, 0, false)
    | .padPolyTag0Op t c k => (41, [], [], t, c, k, false)
    | .swapPairOp => (42, [], [], 0, 0, 0, false)
    | .assocRightOp => (43, [], [], 0, 0, 0, false)
    | .assocLeftOp => (44, [], [], 0, 0, 0, false)
    | .listLenOp => (45, [], [], 0, 0, 0, false)
  let dec : Nat × Word × List Word × Nat × Nat × Nat × Bool → Option PrimWordOp := fun
    | (0, _, _, _, _, _, _) => some .idOp
    | (1, c, _, _, _, _, _) => some (.constOp c)
    | (2, _, _, _, _, _, _) => some .fstOp
    | (3, _, _, _, _, _, _) => some .sndOp
    | (4, _, _, _, _, _, b) => some (.prependBit b)
    | (5, _, _, _, _, _, _) => some .tailOp
    | (6, _, _, _, _, _, _) => some .headBitOp
    | (7, _, _, _, _, _, _) => some .negHeadOp
    | (8, _, _, _, _, _, _) => some .eqPairOp
    | (9, _, _, _, _, _, _) => some .singletonListOp
    | (10, _, _, _, _, _, _) => some .pairToList2Op
    | (11, _, _, _, _, _, _) => some .list2ToPairOp
    | (12, _, _, i, _, _, _) => some (.listGetOp i)
    | (13, _, _, _, _, _, _) => some .listHeadBitsOp
    | (14, _, _, _, _, _, _) => some .cnfExtractGuardQueriesOp
    | (15, _, _, _, _, _, _) => some .cnfFinishEvalOp
    | (16, _, _, _, _, _, _) => some .cnfSubstTrueOp
    | (17, _, _, _, _, _, _) => some .cnfAllSubstTrueListOp
    | (18, _, _, _, _, _, _) => some .cnfCensusOp
    | (19, _, _, _, _, _, _) => some .cnfSubsetSatOp
    | (20, _, _, k, _, _, _) => some (.genKTuplesOp k)
    | (21, _, _, k, _, _, _) => some (.sauerEnumOp k)
    | (22, _, _, _, _, _, _) => some .filterWeightOp
    | (23, _, _, _, _, _, _) => some .pairWithEachOp
    | (24, _, _, _, _, _, _) => some .lexFirstMissingOp
    | (25, _, _, _, _, _, _) => some .allHistoriesOp
    | (26, _, _, c₀, d₀, _, _) => some (.logBudgetOp c₀ d₀)
    | (27, _, _, _, _, _, _) => some .anyTrueOp
    | (28, _, _, _, _, _, _) => some .leftCutSelectOp
    | (29, _, ws, _, _, _, _) => some (.finiteWordMemOp ws)
    | (30, _, _, _, _, _, _) => some .lenUnaryOp
    | (31, _, _, _, _, _, b) => some (.splitHalfOp b)
    | (32, _, _, _, _, _, _) => some .rangeMidOp
    | (33, _, _, _, _, _, _) => some .extractRangeLoOp
    | (34, _, _, _, _, _, _) => some .flattenListsOp
    | (35, _, _, _, _, _, _) => some .sliceEvalInputsOp
    | (36, _, _, c₁, d₁, _, _) => some (.histPhaseOp c₁ d₁)
    | (37, _, _, c₁, d₁, _, b) => some (.sliceHistOp c₁ d₁ b)
    | (38, _, _, _, _, _, _) => some .replayRangeOp
    | (39, _, _, _, _, _, _) => some .replayCandsOp
    | (40, _, _, _, _, _, _) => some .padSqTag0Op
    | (41, _, _, t, c, k, _) => some (.padPolyTag0Op t c k)
    | (42, _, _, _, _, _, _) => some .swapPairOp
    | (43, _, _, _, _, _, _) => some .assocRightOp
    | (44, _, _, _, _, _, _) => some .assocLeftOp
    | (45, _, _, _, _, _, _) => some .listLenOp
    | _ => none
  have hdec : ∀ a : PrimWordOp, dec (enc a) = some a := fun a => by cases a <;> rfl
  exact Function.Injective.countable (f := enc) (fun a b h =>
    Option.some.inj ((hdec a).symm.trans ((congrArg dec h).trans (hdec b))))

/-- Serializes an `OracleProg` AST into a prefix-free list of tagged tokens (`Nat ⊕ PrimWordOp`)
to establish `Countable OracleProg`. -/
def serializeProg : OracleProg → List (Nat ⊕ PrimWordOp)
  | .prim op => [Sum.inl 0, Sum.inr op]
  | .oracleQuery => [Sum.inl 1]
  | .seq p₁ p₂ => Sum.inl 2 :: serializeProg p₁ ++ serializeProg p₂
  | .pair p₁ p₂ => Sum.inl 3 :: serializeProg p₁ ++ serializeProg p₂
  | .ite c t f => Sum.inl 4 :: serializeProg c ++ serializeProg t ++ serializeProg f
  | .mapList b => Sum.inl 5 :: serializeProg b
  | .iterBounded b => Sum.inl 6 :: serializeProg b

/-- Prefix-free injectivity of `serializeProg`. -/
theorem serializeProg_prefix_inj :
    ∀ (p₁ p₂ : OracleProg) (r₁ r₂ : List (Nat ⊕ PrimWordOp)),
      serializeProg p₁ ++ r₁ = serializeProg p₂ ++ r₂ → p₁ = p₂ ∧ r₁ = r₂ := by
  intro p₁
  induction p₁ with
  | prim op₁ =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      exact ⟨congrArg OracleProg.prim h.1, h.2⟩
  | oracleQuery =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      exact ⟨rfl, h⟩
  | seq a₁ b₁ iha ihb =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      obtain ⟨rfl, hrest⟩ := iha _ (serializeProg b₁ ++ r₁) (serializeProg _ ++ r₂)
        (by simpa [List.append_assoc] using h)
      obtain ⟨rfl, hr⟩ := ihb _ r₁ r₂ hrest
      exact ⟨rfl, hr⟩
  | pair a₁ b₁ iha ihb =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      obtain ⟨rfl, hrest⟩ := iha _ (serializeProg b₁ ++ r₁) (serializeProg _ ++ r₂)
        (by simpa [List.append_assoc] using h)
      obtain ⟨rfl, hr⟩ := ihb _ r₁ r₂ hrest
      exact ⟨rfl, hr⟩
  | ite c₁ t₁ f₁ ihc iht ihf =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      obtain ⟨rfl, hrest1⟩ := ihc _
        (serializeProg t₁ ++ serializeProg f₁ ++ r₁)
        (serializeProg _ ++ serializeProg _ ++ r₂) (by simpa [List.append_assoc] using h)
      obtain ⟨rfl, hrest2⟩ := iht _
        (serializeProg f₁ ++ r₁) (serializeProg _ ++ r₂)
        (by simpa [List.append_assoc] using hrest1)
      obtain ⟨rfl, hr⟩ := ihf _ r₁ r₂ hrest2
      exact ⟨rfl, hr⟩
  | mapList b₁ ihb =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      obtain ⟨rfl, hr⟩ := ihb _ r₁ r₂ h
      exact ⟨rfl, hr⟩
  | iterBounded b₁ ihb =>
      intro p₂ r₁ r₂ h
      cases p₂ <;> simp [serializeProg] at h
      obtain ⟨rfl, hr⟩ := ihb _ r₁ r₂ h
      exact ⟨rfl, hr⟩

/-- `OracleProg` is countable, enabling genuine diagonalization over all clocked oracle programs. -/
instance instCountableOracleProg : Countable OracleProg :=
  Function.Injective.countable (f := serializeProg) (fun p₁ p₂ h =>
    (serializeProg_prefix_inj p₁ p₂ [] [] (by simpa using h)).1)

/-! ## Section 4: The Six Relativized Hypotheses `H1Oracle A` .. `H6Oracle A` -/

/-- Relativized deterministic polynomial time `P^A` over `OracleProg`. -/
def InPOracle (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (P : OracleProg) (c k : Nat), ∀ x : Word,
    ∃ r : RunOut, P.run A x (c * (x.length + 1) ^ k) = some r ∧ r.output = [L x]

/-- Relativized polynomial-time function class `FP^A` over `OracleProg`. -/
def InFPOracle (A : Oracle) (f : Word → Word) : Prop :=
  ∃ (P : OracleProg) (c k : Nat), ∀ x : Word,
    ∃ r : RunOut, P.run A x (c * (x.length + 1) ^ k) = some r ∧ r.output = f x

/-- Relativized nondeterministic polynomial time `NP^A` over `OracleProg`. -/
def InNPOracle (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : OracleProg) (c k cw kw : Nat), ∀ x : Word,
    L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
      ∃ r : RunOut, V.run A (pairWord x w) (c * (x.length + 1) ^ k) = some r ∧
        r.output = [true]

/-- Relativized unambiguous nondeterministic polynomial time `UP^A`: an `NP^A` verifier with at
most one accepting witness per input. -/
def InUPOracle (A : Oracle) (L : Word → Bool) : Prop :=
  ∃ (V : OracleProg) (c k cw kw : Nat),
    (∀ x : Word,
      L x = true ↔ ∃ w : Word, w.length ≤ cw * (x.length + 1) ^ kw ∧
        ∃ r : RunOut, V.run A (pairWord x w) (c * (x.length + 1) ^ k) = some r ∧
          r.output = [true]) ∧
    (∀ x w₁ w₂ : Word,
      w₁.length ≤ cw * (x.length + 1) ^ kw →
      w₂.length ≤ cw * (x.length + 1) ^ kw →
      (∃ r₁, V.run A (pairWord x w₁) (c * (x.length + 1) ^ k) = some r₁ ∧ r₁.output = [true]) →
      (∃ r₂, V.run A (pairWord x w₂) (c * (x.length + 1) ^ k) = some r₂ ∧ r₂.output = [true]) →
      w₁ = w₂)

/-- Relativized `P^A`-selective languages (`P^A-sel`, Selman 1979). -/
def InPSelectiveOracle (A : Oracle) (S : Word → Bool) : Prop :=
  ∃ (P : OracleProg) (c k : Nat), ∀ x y : Word,
    let inp := pairWord x y
    ∃ r : RunOut, P.run A inp (c * (inp.length + 1) ^ k) = some r ∧
      (r.output = x ∨ r.output = y) ∧
      ((S x = true ∨ S y = true) → S r.output = true)

/-- Relativized constant-arity membership-comparable / `k`-approximable languages `P^A-mc(k)`. -/
def InPMcConstOracle (A : Oracle) (k : Nat) (S : Word → Bool) : Prop :=
  ∃ (G : OracleProg) (c d : Nat), ∀ xs : List Word, xs.length = k →
    let inp := encodeWordList xs
    ∃ r : RunOut, G.run A inp (c * (inp.length + 1) ^ d) = some r ∧
      r.output.length = k ∧ r.output ≠ xs.map S

/-- Relativized `O(log n)`-approximable / membership-comparable languages `P^A-mc(O(log n))`. -/
def InPMcLogOracle (A : Oracle) (S : Word → Bool) : Prop :=
  ∃ (G : OracleProg) (c₀ d₀ c d : Nat), ∀ xs : List Word,
    let N := (encodeWordList xs).length
    xs.length = c₀ * Nat.log 2 (N + 2) + d₀ + 1 →
    ∃ r : RunOut, G.run A (encodeWordList xs) (c * (N + 1) ^ d) = some r ∧
      r.output.length = xs.length ∧ r.output ≠ xs.map S

/-- Relativized polynomial-time truth-table reducibility `L ≤_{tt}^{P,A} S`: `QGen` generates a
polynomial-size query list, and clocked polynomial-time `Eval` halts on `(x, v)` for every answer
vector `v` of length `queries.length` and outputs `[L x]` on the true answer vector `queries.map S`. -/
def ReducesTTOracle (A : Oracle) (L S : Word → Bool) : Prop :=
  ∃ (QGen Eval : OracleProg) (c k : Nat), ∀ x : Word,
    ∃ r₁ : RunOut, QGen.run A x (c * (x.length + 1) ^ k) = some r₁ ∧
      let queries := decodeWordList r₁.output
      (∀ v : Word, v.length = queries.length →
        ∃ r₂ : RunOut, Eval.run A (pairWord x v) (c * ((pairWord x v).length + 1) ^ k) = some r₂) ∧
      ∃ r₂ : RunOut, Eval.run A (pairWord x (queries.map S))
        (c * ((pairWord x (queries.map S)).length + 1) ^ k) = some r₂ ∧
        r₂.output = [L x]

/-- Relativized parallel `NP^A` function class `FP_{||}^{NP^A}`: generates a polynomial-size list
of `SAT_Oracle A` queries in parallel, and clocked polynomial-time `Post` halts on `(x, v)` for
every answer vector `v` of length `queries.length` and outputs `f x` on `queries.map (SAT_Oracle A)`. -/
def FP_NP_ParOracle (A : Oracle) (f : Word → Word) : Prop :=
  ∃ (QGen Post : OracleProg) (c k : Nat), ∀ x : Word,
    ∃ r₁ : RunOut, QGen.run A x (c * (x.length + 1) ^ k) = some r₁ ∧
      let queries := decodeWordList r₁.output
      let ans := queries.map (SAT_Oracle A)
      (∀ v : Word, v.length = queries.length →
        ∃ r₂ : RunOut, Post.run A (pairWord x v) (c * ((pairWord x v).length + 1) ^ k) = some r₂) ∧
      ∃ r₂ : RunOut, Post.run A (pairWord x ans)
        (c * ((pairWord x ans).length + 1) ^ k) = some r₂ ∧
        r₂.output = f x

/-- Executes an adaptive `NP^A`-querying machine `(NextQ, Finish)` for `rounds` adaptive rounds,
accumulating the answer history `hist` from `SAT_Oracle A`. -/
def runAdaptiveNP (A : Oracle) (NextQ : OracleProg) (clock : Nat) (x : Word) :
    Nat → Word → Option Word
  | 0, hist => some hist
  | r + 1, hist =>
      match NextQ.run A (pairWord x hist) clock with
      | none => none
      | some rq =>
          let ans := SAT_Oracle A rq.output
          runAdaptiveNP A NextQ clock x r (hist ++ [ans])

/-- Relativized logarithmic adaptive `NP^A` function class `FP^{NP^A[O(log n)]}`: makes at most
`c₀ * log₂(|x| + 2) + d₀` adaptive queries to `SAT_Oracle A`, with clocked polynomial-time `NextQ`
and `Finish` halting on every length-`qBound` history `h` and outputting `f x` on the true history. -/
def FP_NP_LogOracle (A : Oracle) (f : Word → Word) : Prop :=
  ∃ (NextQ Finish : OracleProg) (c₀ d₀ c k : Nat), ∀ x : Word,
    let qBound := c₀ * Nat.log 2 (x.length + 2) + d₀
    let clk := c * (x.length + 1) ^ k
    (∀ h : Word, h.length = qBound →
      ∃ rFin : RunOut, Finish.run A (pairWord x h) clk = some rFin) ∧
    ∃ hist : Word,
      runAdaptiveNP A NextQ clk x qBound [] = some hist ∧
      ∃ rFin : RunOut, Finish.run A (pairWord x hist) clk = some rFin ∧
        rFin.output = f x

/-- Relativized `PromiseUSAT^A ∈ P^A`: a single deterministic polynomial-time `OracleProg` decides
every well-formed `OracleCNF` formula satisfying the at-most-one-solution promise under `A`. -/
def PromiseUSATInPOracle (A : Oracle) : Prop :=
  ∃ (P : OracleProg) (c k : Nat), ∀ φ : OracleCNF,
    φ.isWellFormed = true → φ.isPromiseUSAT A →
    let w := encodeOracleCNF φ
    ∃ r : RunOut, P.run A w (c * (w.length + 1) ^ k) = some r ∧
      r.output = [φ.satBool A]

/-- Relativized `UP^A = P^A`: every unambiguous nondeterministic polynomial-time language is in
`P^A`. -/
def UPEqPOracle (A : Oracle) : Prop :=
  ∀ L : Word → Bool, InUPOracle A L → InPOracle A L

/-- Hypothesis `H1^A`: `P^A = NP^A`. -/
def H1Oracle (A : Oracle) : Prop := ∀ L : Word → Bool, InNPOracle A L → InPOracle A L

/-- Hypothesis `H2^A`: `SAT^A ≤_{tt}^{P,A} P^A-sel`. -/
def H2Oracle (A : Oracle) : Prop :=
  ∃ S : Word → Bool, InPSelectiveOracle A S ∧ ReducesTTOracle A (SAT_Oracle A) S

/-- Hypothesis `H3^A`: `∃ k ≥ 2, SAT^A ≤_{tt}^{P,A} P^A-mc(k)`. -/
def H3Oracle (A : Oracle) : Prop :=
  ∃ k ≥ 2, ∃ S : Word → Bool, InPMcConstOracle A k S ∧ ReducesTTOracle A (SAT_Oracle A) S

/-- Hypothesis `H4^A`: `FP_{||}^{NP^A} = FP^{NP^A[O(log n)]}`. -/
def H4Oracle (A : Oracle) : Prop :=
  ∀ f : Word → Word, FP_NP_ParOracle A f → FP_NP_LogOracle A f

/-- Hypothesis `H5^A`: `SAT^A ∈ P^A-mc(O(log n))`. -/
def H5Oracle (A : Oracle) : Prop := InPMcLogOracle A (SAT_Oracle A)

/-- Hypothesis `H6^A`: `PromiseUSAT^A ∈ P^A`. -/
def H6Oracle (A : Oracle) : Prop := PromiseUSATInPOracle A

/-- Unrelativized `P` (`InPOracle emptyOracle`). -/
abbrev InP := InPOracle emptyOracle

/-- Unrelativized `NP` (`InNPOracle emptyOracle`). -/
abbrev InNP := InNPOracle emptyOracle

/-- Unrelativized `UP` (`InUPOracle emptyOracle`). -/
abbrev InUP := InUPOracle emptyOracle

/-- Unrelativized `P-sel` (`InPSelectiveOracle emptyOracle`). -/
abbrev InPSelective := InPSelectiveOracle emptyOracle

/-- Unrelativized `P-mc(k)` (`InPMcConstOracle emptyOracle k`). -/
abbrev InPMcConst (k : Nat) := InPMcConstOracle emptyOracle k

/-- Unrelativized `P-mc(O(log n))` (`InPMcLogOracle emptyOracle`). -/
abbrev InPMcLog := InPMcLogOracle emptyOracle

/-- Unrelativized `≤_{tt}^P` (`ReducesTTOracle emptyOracle`). -/
abbrev ReducesTT := ReducesTTOracle emptyOracle

/-- Unrelativized `FP_{||}^{NP}` (`FP_NP_ParOracle emptyOracle`). -/
abbrev FP_NP_Par := FP_NP_ParOracle emptyOracle

/-- Unrelativized `FP^{NP[O(log n)]}` (`FP_NP_LogOracle emptyOracle`). -/
abbrev FP_NP_Log := FP_NP_LogOracle emptyOracle

/-- Unrelativized `PromiseUSAT ∈ P`. -/
abbrev PromiseUSATInP := PromiseUSATInPOracle emptyOracle

/-- Unrelativized `H1` (`P = NP`). -/
abbrev H1 := H1Oracle emptyOracle

/-- Unrelativized `H2` (`SAT ≤_{tt}^p P-sel`). -/
abbrev H2 := H2Oracle emptyOracle

/-- Unrelativized `H3` (`∃ k ≥ 2, SAT ≤_{tt}^p P-mc(k)`). -/
abbrev H3 := H3Oracle emptyOracle

/-- Unrelativized `H4` (`FP_{||}^{NP} = FP^{NP[O(log n)]}`). -/
abbrev H4 := H4Oracle emptyOracle

/-- Unrelativized `H5` (`SAT ∈ P-mc(O(log n))`). -/
abbrev H5 := H5Oracle emptyOracle

/-- Unrelativized `H6` (`PromiseUSAT ∈ P`). -/
abbrev H6 := H6Oracle emptyOracle

/-- Concrete `OracleProg` evaluating `OracleCNF` formula `φ` on candidate assignment `σ` given
`pairWord (encodeOracleCNF φ) σ`: extracts guard queries, queries `A` via `mapList oracleQuery`,
and combines with clause evaluation. -/
def cnfEvalProg : OracleProg :=
  .seq
    (.pair (.prim .idOp) (.seq (.prim .cnfExtractGuardQueriesOp) (.mapList .oracleQuery)))
    (.prim .cnfFinishEvalOp)

/-- Helper lemma executing `runList (oracleQuery.run A)` on any list of words `ws` whenever fuel
covers the sum of query costs `ws.map (fun w => w.length + 2)`. -/
theorem runList_oracleQuery (A : Oracle) (ws : List Word) (fuel : Nat)
    (hfuel : (ws.map (fun w => w.length + 2)).sum ≤ fuel) :
    runList (fun w fl => OracleProg.oracleQuery.run A w fl) ws fuel =
      some (ws.map (fun w => [A w]), fuel - (ws.map (fun w => w.length + 2)).sum, ws) := by
  induction ws generalizing fuel with
  | nil => simp [runList]
  | cons w ws ih =>
      simp only [List.map_cons, List.sum_cons] at hfuel ⊢
      cases fuel with
      | zero => omega
      | succ fl' =>
          have hw : w.length + 1 ≤ fl' := by omega
          have hq : OracleProg.oracleQuery.run A w fl' =
              some ⟨[A w], fl' - (w.length + 1), [w]⟩ := by
            simp only [OracleProg.run, hw, ↓reduceIte]
          have hrem : (ws.map (fun w => w.length + 2)).sum ≤ fl' - (w.length + 1) := by omega
          unfold runList
          dsimp only
          rw [hq]
          dsimp only
          rw [ih (fl' - (w.length + 1)) hrem]
          simp only [Option.some.injEq, Prod.mk.injEq, List.singleton_append, true_and, and_true]
          omega

/-- Exact correctness of `cnfEvalProg` on any input `pairWord w σ` with a concrete linear fuel
bound `40 * ((pairWord w σ).length + 1)`. -/
theorem cnfEvalProg_correct (A : Oracle) (w σ : Word) :
    ∃ r : RunOut,
      cnfEvalProg.run A (pairWord w σ) (40 * ((pairWord w σ).length + 1)) = some r ∧
      r.output = [match decodeOracleCNF w with
                  | some φ => φ.isWellFormed && φ.evalWord A σ
                  | none => false] := by
  let inp := pairWord w σ
  let fuel := 40 * (inp.length + 1)
  have hlinp : w.length ≤ inp.length := by
    simp only [inp, pairWord_length]; omega
  let qs : List Word :=
    match decodeOracleCNF w with
    | some φ => φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ))
    | none => []
  have hqs_sum : (qs.map (fun q => 2 * q.length + 2)).sum ≤ 2 * w.length := by
    cases hd : decodeOracleCNF w with
    | none => simp [qs, hd]
    | some φ =>
        have hb := (decodeOracleCNF_size_bounds hd).2
        have hmap : qs.map (fun q => 2 * q.length + 2) =
            φ.guards.map (fun g => 2 * g.query.length + 2) := by
          simp only [qs, hd, List.map_map]
          apply List.map_congr_left
          intro g _
          simp
        rw [hmap]
        exact hb
  have hqs_len : (encodeWordList qs).length ≤ 2 * w.length + 1 := by
    rw [encodeWordList_length]; omega
  have hqs_cost : (qs.map (fun q => q.length + 2)).sum ≤ 2 * w.length := by
    have haux : ∀ l : List Word,
        (l.map (fun q => q.length + 2)).sum ≤ (l.map (fun q => 2 * q.length + 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihas => simp only [List.map_cons, List.sum_cons]; omega
    exact le_trans (haux qs) hqs_sum
  have hans_len : (encodeWordList (qs.map (fun q => [A q]))).length ≤ 4 * w.length + 1 := by
    rw [encodeWordList_length, List.map_map]
    have haux : ∀ l : List Word,
        (l.map ((fun u => 2 * u.length + 2) ∘ fun q => [A q])).sum ≤
          2 * (l.map (fun q => 2 * q.length + 2)).sum := by
      intro l
      induction l with
      | nil => simp
      | cons a as ihas =>
          simp only [List.map_cons, List.sum_cons, Function.comp_apply, List.length_singleton]
          omega
    have h1 : (qs.map ((fun u => 2 * u.length + 2) ∘ fun q => [A q])).sum ≤ 4 * w.length :=
      le_trans (haux qs) (by omega)
    exact Nat.succ_le_succ h1 |> fun hh => by simpa [Nat.add_comm] using hh
  have hextr : evalPrim .cnfExtractGuardQueriesOp inp = encodeWordList qs := by
    simp only [evalPrim, inp, unpairWord_pairWord, qs]
    cases decodeOracleCNF w <;> rfl
  have hpc1 : primCost .idOp inp ≤ fuel := by
    simp only [primCost, evalPrim, fuel]; omega
  have hpc2 : primCost .cnfExtractGuardQueriesOp inp ≤ fuel - primCost .idOp inp := by
    unfold primCost
    rw [hextr]
    simp only [evalPrim, fuel]
    omega
  let rem2 := fuel - primCost .idOp inp - primCost .cnfExtractGuardQueriesOp inp
  have hrem2_ge : 20 * (inp.length + 1) ≤ rem2 := by
    dsimp only [rem2]
    unfold primCost
    rw [hextr]
    simp only [evalPrim, fuel]
    omega
  have hmap_ok : (OracleProg.mapList .oracleQuery).run A (encodeWordList qs) rem2 =
      some ⟨encodeWordList (qs.map (fun q => [A q])),
        rem2 - ((encodeWordList qs).length + 1) - (qs.map (fun q => q.length + 2)).sum -
          ((encodeWordList (qs.map (fun q => [A q]))).length + 1), qs⟩ := by
    unfold OracleProg.run
    rw [decodeWordList_encodeWordList]
    have hov : (encodeWordList qs).length + 1 ≤ rem2 := by omega
    simp only [hov, ↓reduceIte]
    have hrl := runList_oracleQuery A qs (rem2 - ((encodeWordList qs).length + 1)) (by omega)
    rw [hrl]; dsimp only
    have henc : (encodeWordList (qs.map (fun q => [A q]))).length + 1 ≤
        rem2 - ((encodeWordList qs).length + 1) - (qs.map (fun q => q.length + 2)).sum := by omega
    simp only [henc, ↓reduceIte]
  let ansEnc := encodeWordList (qs.map (fun q => [A q]))
  have hansEnc_len : ansEnc.length ≤ 4 * w.length + 1 := hans_len
  let rem3 := rem2 - ((encodeWordList qs).length + 1) - (qs.map (fun q => q.length + 2)).sum -
    (ansEnc.length + 1)
  have hrem3_ge : 10 * (inp.length + 1) ≤ rem3 := by
    dsimp only [rem3]; omega
  let pairOut := pairWord inp ansEnc
  have hpair_len : pairOut.length ≤ 2 * inp.length + 1 + (4 * w.length + 1) := by
    simp only [pairOut, pairWord_length]; omega
  have hpair_cost : pairOut.length + 1 ≤ rem3 := by omega
  let rem4 := rem3 - (pairOut.length + 1)
  have hrem4_ge : pairOut.length + 2 ≤ rem4 := by
    dsimp only [rem4]; omega
  have hfin_eq : evalPrim .cnfFinishEvalOp pairOut =
      [match decodeOracleCNF w with
       | some φ => φ.isWellFormed && φ.evalWord A σ
       | none => false] := by
    simp only [evalPrim, pairOut, inp, ansEnc, unpairWord_pairWord, decodeWordList_encodeWordList]
    cases hd : decodeOracleCNF w with
    | none => rfl
    | some φ =>
        dsimp only
        congr 1
        unfold OracleCNF.evalWord
        rw [Bool.and_assoc]
        congr 2
        have hqs_eq : qs = φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ)) := by
          simp [qs, hd]
        rw [hqs_eq]
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        constructor
        · intro hall g hg
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg
          have hmem : (φ.guards[i], i) ∈ φ.guards.zipIdx := by
            rw [List.mem_iff_getElem]
            exact ⟨i, by simp [hi], by simp⟩
          have hgi := hall (φ.guards[i], i) hmem
          dsimp only at hgi
          unfold OracleGuard.evalWord
          have hlen_m : i < ((φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ))).map
              (fun q => [A q])).length := by simp [hi]
          have hget : ((φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ))).map
              (fun q => [A q])).getD i [] = [A ((φ.guards[i]).query.map (fun qb => qb.evalWord σ))] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_m]
            simp
          rw [hget] at hgi
          simpa using hgi
        · intro hall p hp
          obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hp
          simp only [List.length_zipIdx] at hi
          simp only [List.getElem_zipIdx, Nat.zero_add]
          have hgi := hall (φ.guards[i]'hi) (List.getElem_mem hi)
          unfold OracleGuard.evalWord at hgi
          have hlen_m : i < ((φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ))).map
              (fun q => [A q])).length := by simp [hi]
          have hget : ((φ.guards.map (fun g => g.query.map (fun qb => qb.evalWord σ))).map
              (fun q => [A q])).getD i [] = [A ((φ.guards[i]'hi).query.map (fun qb => qb.evalWord σ))] := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen_m]
            simp
          rw [hget]
          simpa using hgi
  have hfin_cost : primCost .cnfFinishEvalOp pairOut ≤ rem4 := by
    unfold primCost
    rw [hfin_eq]
    simp only [List.length_singleton]
    omega
  have hstep1 := OracleProg.run_prim .idOp A inp fuel hpc1
  have hstep2a := OracleProg.run_prim .cnfExtractGuardQueriesOp A inp (fuel - primCost .idOp inp) hpc2
  rw [hextr] at hstep2a
  have hstep2 := OracleProg.run_seq hstep2a hmap_ok
  have hstep3 := OracleProg.run_pair hstep1 hstep2 hpair_cost
  have hstep4 := OracleProg.run_prim .cnfFinishEvalOp A pairOut rem4 hfin_cost
  have hfull := OracleProg.run_seq hstep3 hstep4
  exact ⟨_, hfull, hfin_eq⟩

/-- For every oracle `A`, `SAT_Oracle A` belongs to `NP^A`. -/
theorem sat_oracle_inNP (A : Oracle) : InNPOracle A (SAT_Oracle A) := by
  refine ⟨cnfEvalProg, 200, 1, 1, 1, fun x => ?_⟩
  constructor
  · intro hsat
    unfold SAT_Oracle at hsat
    cases hd : decodeOracleCNF x with
    | none => rw [hd] at hsat; cases hsat
    | some φ =>
        rw [hd] at hsat
        simp only [Bool.and_eq_true] at hsat
        obtain ⟨hwf, hsb⟩ := hsat
        have hsat' := (OracleCNF.satBool_eq_true_iff A φ).mp hsb
        rcases hsat' with ⟨σ, hσ⟩
        let w := assignToWord σ
        have hnv : φ.numVars ≤ x.length := decodeOracleCNF_numVars_le hd
        have hwlen : w.length ≤ 1 * (x.length + 1) ^ 1 := by
          simp only [w, assignToWord_length, Nat.one_mul, pow_one]; omega
        obtain ⟨r, hrun, hout⟩ := cnfEvalProg_correct A x w
        have hfuel_le : 40 * ((pairWord x w).length + 1) ≤ 200 * (x.length + 1) ^ 1 := by
          simp only [pairWord_length, pow_one, w, assignToWord_length]; omega
        obtain ⟨r', hrun', hout', _⟩ := OracleProg.run_fuel_mono hfuel_le hrun
        refine ⟨w, hwlen, r', hrun', ?_⟩
        rw [hout', hout, hd]
        simpa [OracleCNF.eval, w, hwf] using hσ
  · rintro ⟨w, _, r, hrun, hout⟩
    obtain ⟨r₀, hrun₀, hout₀⟩ := cnfEvalProg_correct A x w
    have heq_out : r.output = r₀.output := by
      by_cases hle : 40 * ((pairWord x w).length + 1) ≤ 200 * (x.length + 1) ^ 1
      · obtain ⟨r', hrun', hro, _⟩ := OracleProg.run_fuel_mono hle hrun₀
        rw [hrun] at hrun'; simp only [Option.some.injEq] at hrun'; subst hrun'; exact hro
      · have hge : 200 * (x.length + 1) ^ 1 ≤ 40 * ((pairWord x w).length + 1) := by
          simp only [pow_one] at hle ⊢; omega
        obtain ⟨r', hrun', hro, _⟩ := OracleProg.run_fuel_mono hge hrun
        rw [hrun₀] at hrun'; simp only [Option.some.injEq] at hrun'; subst hrun'; exact hro.symm
    rw [hout] at heq_out
    rw [hout₀] at heq_out
    simp only [List.cons.injEq, and_true] at heq_out
    unfold SAT_Oracle
    cases hd : decodeOracleCNF x with
    | none => rw [hd] at heq_out; cases heq_out
    | some φ =>
        rw [hd] at heq_out
        have htrue : (φ.isWellFormed && φ.evalWord A w) = true := heq_out.symm
        simp only [Bool.and_eq_true] at htrue
        simp only [htrue.1, Bool.true_and, OracleCNF.satBool_eq_true_iff]
        refine ⟨wordToAssign φ.numVars w, ?_⟩
        rw [OracleCNF.eval_wordToAssign A φ htrue.1 w]
        exact htrue.2

/-! ## Section 5: Constructive Polynomial-Time Sauer–Shelah Enumeration -/

/-- Exact Sauer–Shelah combinatorial upper bound `∑_{j < k} C(M, j)`. -/
def sauerBound (M k : Nat) : Nat :=
  ∑ j ∈ Finset.range k, Nat.choose M j

/-- Pascal recurrence for `sauerBound`: `sauerBound (M + 1) (k + 1) = sauerBound M (k + 1) + sauerBound M k`. -/
theorem sauerBound_succ_succ (M k : Nat) :
    sauerBound (M + 1) (k + 1) = sauerBound M (k + 1) + sauerBound M k := by
  unfold sauerBound
  rw [Finset.sum_range_succ']
  have h1 : ∑ j ∈ Finset.range k, Nat.choose (M + 1) (j + 1) =
      ∑ j ∈ Finset.range k, (Nat.choose M j + Nat.choose M (j + 1)) := by
    apply Finset.sum_congr rfl
    intro j _
    exact Nat.choose_succ_succ M j
  rw [h1, Finset.sum_add_distrib]
  have h2 : ∑ j ∈ Finset.range (k + 1), Nat.choose M j =
      (∑ j ∈ Finset.range k, Nat.choose M (j + 1)) + Nat.choose M 0 := by
    rw [Finset.sum_range_succ']
  rw [h2]
  simp only [Nat.choose_zero_right]
  omega

/-- Polynomial upper bound: for every `k ≥ 1`, `sauerBound M k ≤ (M + 1) ^ (k - 1)`. -/
theorem sauerBound_le_pow (M : Nat) : ∀ k ≥ 1, sauerBound M k ≤ (M + 1) ^ (k - 1) := by
  induction M with
  | zero =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          unfold sauerBound
          rw [Finset.sum_range_succ']
          have hzero : ∑ j ∈ Finset.range k', Nat.choose 0 (j + 1) = 0 := by
            apply Finset.sum_eq_zero
            intro j _
            simp
          rw [hzero]
          simp
  | succ M ih =>
      intro k hk
      cases k with
      | zero => omega
      | succ k' =>
          cases k' with
          | zero =>
              unfold sauerBound
              simp
          | succ k'' =>
              rw [sauerBound_succ_succ]
              have h1 := ih (k'' + 2) (by omega)
              have h2 := ih (k'' + 1) (by omega)
              simp only [Nat.add_sub_cancel] at h1 h2 ⊢
              calc sauerBound M (k'' + 2) + sauerBound M (k'' + 1)
                  ≤ (M + 1) ^ (k'' + 1) + (M + 1) ^ k'' := Nat.add_le_add h1 h2
                _ = (M + 1) ^ k'' * (M + 2) := by rw [pow_succ]; ring
                _ ≤ (M + 2) ^ k'' * (M + 2) :=
                    Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
                _ = (M + 2) ^ (k'' + 1) := by rw [pow_succ]

/-- Exact characterization of `sauerEnum M k excl`: a vector `v` appears in `sauerEnum M k excl`
iff `isConsistentVec M k excl v = true`. -/
theorem mem_sauerEnum_iff (M k : Nat) (excl : List Nat → Word)
    (hexcl : ∀ idx, idx.length = k → (excl idx).length = k) (v : Word) :
    v ∈ sauerEnum M k excl ↔ isConsistentVec M k excl v = true := by
  induction M generalizing k excl v with
  | zero =>
      cases k with
      | zero =>
          have h0 : excl [] = [] := List.eq_nil_of_length_eq_zero (hexcl [] rfl)
          simp [sauerEnum, isConsistentVec, increasingTuples, h0]
      | succ k' =>
          simp only [sauerEnum, List.mem_singleton, isConsistentVec, increasingTuples,
            List.all_nil, Bool.and_true, decide_eq_true_eq, List.length_eq_zero_iff]
  | succ M ih =>
      cases k with
      | zero =>
          have h0 : excl [] = [] := List.eq_nil_of_length_eq_zero (hexcl [] rfl)
          simp [sauerEnum, isConsistentVec, increasingTuples, h0]
      | succ k' =>
          simp only [sauerEnum, List.mem_flatMap, List.mem_append]
          constructor
          · rintro ⟨u, hu, hbranch⟩
            have hu_cons := (ih (k' + 1) excl hexcl u).mp hu
            simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq,
              List.all_eq_true] at hu_cons
            have hstep : ∃ b : Bool, v = u ++ [b] ∧ consistentWithLast M k' excl u b = true := by
              rcases hbranch with h0 | h1
              · split at h0
                · rename_i hc; simp only [List.mem_singleton] at h0; exact ⟨false, h0, hc⟩
                · cases h0
              · split at h1
                · rename_i hc; simp only [List.mem_singleton] at h1; exact ⟨true, h1, hc⟩
                · cases h1
            rcases hstep with ⟨b, rfl, hlast⟩
            simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq,
              List.length_append, List.length_singleton, hu_cons.1, true_and,
              increasingTuples, List.all_append, List.all_map, List.all_eq_true]
            constructor
            · intro idx hidx
              have hlt := mem_increasingTuples_lt hidx
              have hmap : idx.map (fun i => (u ++ [b]).getD i false) =
                  idx.map (fun i => u.getD i false) := by
                apply List.map_congr_left
                intro i hi
                have him := hlt i hi
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
              rw [hmap]
              exact hu_cons.2 idx hidx
            · intro idx hidx
              simp only [Function.comp_apply, List.map_append, List.map_singleton,
                decide_eq_true_eq]
              have hlt := mem_increasingTuples_lt hidx
              have hmap : idx.map (fun i => (u ++ [b]).getD i false) =
                  idx.map (fun i => u.getD i false) := by
                apply List.map_congr_left
                intro i hi
                have him := hlt i hi
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
              have hgetM : (u ++ [b]).getD M false = b := by
                simp [List.getD_eq_getElem?_getD, hu_cons.1]
              rw [hmap, hgetM]
              simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq] at hlast
              exact hlast idx hidx
          · intro hcons
            simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq,
              increasingTuples, List.all_append, List.all_map, List.all_eq_true] at hcons
            have hlen : v.length = M + 1 := hcons.1
            let u := v.take M
            let b := v.getD M false
            have hu_len : u.length = M := by simp [u, hlen]
            have hv_eq : v = u ++ [b] := by
              apply List.ext_getElem
              · simp [hlen, hu_len]
              · intro i hi₁ hi₂
                by_cases him : i < M
                · rw [List.getElem_append_left (by omega)]
                  simp [u]
                · have hiM : i = M := by omega
                  subst hiM
                  rw [List.getElem_append_right (by omega)]
                  simp [hu_len, b, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi₁]
            have hu_cons : isConsistentVec M (k' + 1) excl u = true := by
              simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq, hu_len, true_and,
                List.all_eq_true]
              intro idx hidx
              have hlt := mem_increasingTuples_lt hidx
              have hmap : idx.map (fun i => u.getD i false) =
                  idx.map (fun i => v.getD i false) := by
                apply List.map_congr_left
                intro i hi
                have him := hlt i hi
                rw [hv_eq]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
              rw [hmap]
              exact hcons.2.1 idx hidx
            have hlast : consistentWithLast M k' excl u b = true := by
              simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq]
              intro idx hidx
              have h2 := hcons.2.2 idx hidx
              simp only [Function.comp_apply, List.map_append, List.map_singleton,
                decide_eq_true_eq] at h2
              have hlt := mem_increasingTuples_lt hidx
              have hmap : idx.map (fun i => u.getD i false) =
                  idx.map (fun i => v.getD i false) := by
                apply List.map_congr_left
                intro i hi
                have him := hlt i hi
                rw [hv_eq]
                simp only [List.getD_eq_getElem?_getD]
                rw [List.getElem?_append_left (by omega)]
              rw [hmap]
              exact h2
            refine ⟨u, (ih (k' + 1) excl hexcl u).mpr hu_cons, ?_⟩
            cases hb : b
            · rw [hb] at hlast hv_eq
              exact Or.inl (by simp [hlast, hv_eq])
            · rw [hb] at hlast hv_eq
              exact Or.inr (by simp [hlast, hv_eq])

/-- Every vector produced by `sauerEnum M k excl` has exact length `M`. -/
theorem mem_sauerEnum_length (M k : Nat) (excl : List Nat → Word) {v : Word}
    (hv : v ∈ sauerEnum M k excl) : v.length = M := by
  induction M generalizing k excl v with
  | zero =>
      cases k with
      | zero => simp [sauerEnum] at hv
      | succ k' => simp [sauerEnum] at hv; subst hv; rfl
  | succ M ih =>
      cases k with
      | zero => simp [sauerEnum] at hv
      | succ k' =>
          simp only [sauerEnum, List.mem_flatMap, List.mem_append] at hv
          rcases hv with ⟨u, hu, h0 | h1⟩
          · split at h0
            · simp only [List.mem_singleton] at h0; subst h0; simp [ih (k' + 1) excl hu]
            · cases h0
          · split at h1
            · simp only [List.mem_singleton] at h1; subst h1; simp [ih (k' + 1) excl hu]
            · cases h1

/-- `sauerEnum M k excl` contains no duplicate vectors. -/
theorem sauerEnum_nodup (M k : Nat) (excl : List Nat → Word) :
    (sauerEnum M k excl).Nodup := by
  induction M generalizing k excl with
  | zero =>
      cases k <;> simp [sauerEnum]
  | succ M ih =>
      cases k with
      | zero => simp [sauerEnum]
      | succ k' =>
          unfold sauerEnum
          rw [List.nodup_flatMap]
          refine ⟨?_, ?_⟩
          · intro u _
            rw [List.nodup_append]
            refine ⟨by split <;> simp, by split <;> simp, ?_⟩
            intro a ha b hb hab
            split at ha
            · split at hb
              · simp only [List.mem_singleton] at ha hb
                subst ha; subst hb
                have := List.append_inj_right' hab rfl
                cases this
              · cases hb
            · cases ha
          · apply List.Pairwise.imp_of_mem _ (ih (k' + 1) excl)
            intro u₁ u₂ hu₁ hu₂ hne v hv₁ hv₂
            have htake : ∀ u ∈ sauerEnum M (k' + 1) excl,
                v ∈ (if consistentWithLast M k' excl u false then [u ++ [false]] else []) ++
                  (if consistentWithLast M k' excl u true then [u ++ [true]] else []) →
                v.take M = u := by
              intro u hu hv
              have hlen : u.length = M := mem_sauerEnum_length M (k' + 1) excl hu
              simp only [List.mem_append] at hv
              rcases hv with h0 | h1
              · split at h0
                · simp only [List.mem_singleton] at h0
                  subst h0; simp [List.take_append_of_le_length (le_of_eq hlen.symm), hlen]
                · cases h0
              · split at h1
                · simp only [List.mem_singleton] at h1
                  subst h1; simp [List.take_append_of_le_length (le_of_eq hlen.symm), hlen]
                · cases h1
            have h1 := htake u₁ hu₁ hv₁
            have h2 := htake u₂ hu₂ hv₂
            exact hne (h1.symm.trans h2)

/-- **Constructive Sauer–Shelah Cardinality Bound (`sauerEnum_length_le`):**
For every `M`, `k`, and exclusion table `excl` assigning a length-`k` pattern to every length-`k`
index tuple, `sauerEnum M k excl` outputs at most `∑_{j < k} C(M, j)` vectors. -/
theorem sauerEnum_length_le (M k : Nat) (excl : List Nat → Word)
    (hexcl : ∀ idx, idx.length = k → (excl idx).length = k) :
    (sauerEnum M k excl).length ≤ sauerBound M k := by
  induction M generalizing k excl with
  | zero =>
      cases k with
      | zero => simp [sauerEnum, sauerBound]
      | succ k' =>
          simp only [sauerEnum, List.length_singleton, sauerBound]
          rw [Finset.sum_range_succ']
          simp
  | succ M ih =>
      cases k with
      | zero => simp [sauerEnum, sauerBound]
      | succ k' =>
          rw [sauerBound_succ_succ]
          let excl' : List Nat → Word := fun idx => (excl (idx ++ [M])).take k'
          have hexcl' : ∀ idx, idx.length = k' → (excl' idx).length = k' := by
            intro idx hidx
            have hl : (excl (idx ++ [M])).length = k' + 1 := hexcl (idx ++ [M]) (by simp [hidx])
            simp [excl', hl]
          let prev := sauerEnum M (k' + 1) excl
          let both := prev.filter (fun u =>
            consistentWithLast M k' excl u false && consistentWithLast M k' excl u true)
          have hstep_len : (sauerEnum (M + 1) (k' + 1) excl).length ≤ prev.length + both.length := by
            have haux : ∀ l : List Word,
                (l.flatMap (fun u =>
                  (if consistentWithLast M k' excl u false then [u ++ [false]] else []) ++
                  (if consistentWithLast M k' excl u true then [u ++ [true]] else []))).length ≤
                l.length + (l.filter (fun u =>
                  consistentWithLast M k' excl u false &&
                    consistentWithLast M k' excl u true)).length := by
              intro l
              induction l with
              | nil => simp
              | cons u ls ihls =>
                  simp only [List.flatMap_cons, List.length_append, List.length_cons,
                    List.filter_cons]
                  cases h0 : consistentWithLast M k' excl u false <;>
                    cases h1 : consistentWithLast M k' excl u true <;>
                    simp only [↓reduceIte, Bool.false_and, Bool.true_and,
                      Bool.false_eq_true, List.length_cons, List.length_nil] <;> omega
            exact haux prev
          have hboth_sub : ∀ u ∈ both, u ∈ sauerEnum M k' excl' := by
            intro u hu
            simp only [both, List.mem_filter, Bool.and_eq_true] at hu
            obtain ⟨hu_prev, h0, h1⟩ := hu
            have hu_len : u.length = M := mem_sauerEnum_length M (k' + 1) excl hu_prev
            rw [mem_sauerEnum_iff M k' excl' hexcl']
            simp only [isConsistentVec, Bool.and_eq_true, decide_eq_true_eq, hu_len, true_and,
              List.all_eq_true]
            intro idx hidx heq
            have hidx_len := mem_increasingTuples_length hidx
            have hex_len : (excl (idx ++ [M])).length = k' + 1 :=
              hexcl (idx ++ [M]) (by simp [hidx_len])
            simp only [consistentWithLast, List.all_eq_true, decide_eq_true_eq] at h0 h1
            have hne0 := h0 idx hidx
            have hne1 := h1 idx hidx
            let lastBit := (excl (idx ++ [M])).getD k' false
            have hsplit : excl (idx ++ [M]) = excl' idx ++ [lastBit] := by
              apply List.ext_getElem
              · simp [excl', hex_len]
              · intro i hi₁ hi₂
                by_cases hik : i < k'
                · rw [List.getElem_append_left (by simp [excl', hex_len]; omega)]
                  simp [excl']
                · have hi_eq : i = k' := by omega
                  subst hi_eq
                  rw [List.getElem_append_right (by simp [excl', hex_len])]
                  simp [excl', hex_len, lastBit, List.getD_eq_getElem?_getD]
            cases hlb : lastBit
            · exact hne0 (by rw [heq, hsplit, hlb])
            · exact hne1 (by rw [heq, hsplit, hlb])
          have hboth_nodup : both.Nodup := (sauerEnum_nodup M (k' + 1) excl).filter _
          have hboth_le : both.length ≤ (sauerEnum M k' excl').length := by
            have hcard : both.toFinset.card ≤ (sauerEnum M k' excl').toFinset.card :=
              Finset.card_le_card (fun u hu =>
                List.mem_toFinset.mpr (hboth_sub u (List.mem_toFinset.mp hu)))
            rw [List.toFinset_card_of_nodup hboth_nodup] at hcard
            exact le_trans hcard (List.toFinset_card_le _)
          have ih1 : prev.length ≤ sauerBound M (k' + 1) := ih (k' + 1) excl hexcl
          have ih2 := ih k' excl' hexcl'
          omega

/-- **Constructive Polynomial-Time Sauer–Shelah Theorem (`bft97_constructive_sauer_shelah_enum`):**
Given any `k`-exclusion table `excl` on `M` coordinates (`k ≥ 1`, every excluded pattern has
length `k`), `sauerEnum M k excl` computes the exact duplicate-free list of all `excl`-consistent
`M`-bit truth vectors, of size at most `sauerBound M k ≤ (M + 1) ^ (k - 1)`. -/
theorem bft97_constructive_sauer_shelah_enum (M k : Nat) (hk : 1 ≤ k)
    (excl : List Nat → Word) (hexcl : ∀ idx, idx.length = k → (excl idx).length = k) :
    (∀ v, v ∈ sauerEnum M k excl ↔ isConsistentVec M k excl v = true) ∧
    (sauerEnum M k excl).Nodup ∧
    (sauerEnum M k excl).length ≤ sauerBound M k ∧
    (sauerEnum M k excl).length ≤ (M + 1) ^ (k - 1) := by
  have hlen := sauerEnum_length_le M k excl hexcl
  exact ⟨mem_sauerEnum_iff M k excl hexcl, sauerEnum_nodup M k excl, hlen,
    le_trans hlen (sauerBound_le_pow M k hk)⟩

/-! ## Section 6: Base Relativizing Forward Implications (`H1 → H2 → H3`) -/

/-- Every language in `P^A` is `P^A`-selective (`selector(x, y) := if L x then x else y`). -/
theorem bft97_inP_implies_inPSelective (A : Oracle) (L : Word → Bool) :
    InPOracle A L → InPSelectiveOracle A L := by
  rintro ⟨P, c, k, hP⟩
  let Sel : OracleProg :=
    .ite (.seq (.prim .fstOp) P) (.prim .fstOp) (.prim .sndOp)
  refine ⟨Sel, c + 10, k + 2, fun x y => ?_⟩
  let inp := pairWord x y
  let fuel := (c + 10) * (inp.length + 1) ^ (k + 2)
  have hx_le : x.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hy_le : y.length ≤ inp.length := by simp only [inp, pairWord_length]; omega
  have hpow : (x.length + 1) ^ k ≤ (inp.length + 1) ^ (k + 2) :=
    le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlin : inp.length + 1 ≤ (inp.length + 1) ^ (k + 2) :=
    le_trans (by simp) (Nat.pow_le_pow_right (by omega) (show 1 ≤ k + 2 by omega))
  obtain ⟨rP, hrunP, houtP⟩ := hP x
  have hfst_eq : evalPrim .fstOp inp = x := by simp [evalPrim, inp]
  have hsnd_eq : evalPrim .sndOp inp = y := by simp [evalPrim, inp]
  have hpc_fst : primCost .fstOp inp ≤ 2 * (inp.length + 1) := by
    unfold primCost; rw [hfst_eq]; omega
  have hpc_snd : primCost .sndOp inp ≤ 2 * (inp.length + 1) := by
    unfold primCost; rw [hsnd_eq]; omega
  have hfuel_big : c * (x.length + 1) ^ k + 6 * (inp.length + 1) ≤ fuel := by
    have hc1 : c * (x.length + 1) ^ k ≤ c * (inp.length + 1) ^ (k + 2) :=
      Nat.mul_le_mul_left c hpow
    have hc2 : 6 * (inp.length + 1) ≤ 10 * (inp.length + 1) ^ (k + 2) := by
      have := Nat.mul_le_mul_left 6 hlin
      omega
    have hadd : (c + 10) * (inp.length + 1) ^ (k + 2) =
        c * (inp.length + 1) ^ (k + 2) + 10 * (inp.length + 1) ^ (k + 2) := by ring
    dsimp only [fuel]; omega
  have h1 : primCost .fstOp inp ≤ fuel := by omega
  let rem1 := fuel - primCost .fstOp inp
  have hrunP' := P.run_fuel_add A x (c * (x.length + 1) ^ k)
    (rem1 - c * (x.length + 1) ^ k) rP hrunP
  rw [show c * (x.length + 1) ^ k + (rem1 - c * (x.length + 1) ^ k) = rem1 by
    dsimp only [rem1]; omega] at hrunP'
  let remP' := rP.remFuel + (rem1 - c * (x.length + 1) ^ k)
  have hremP' : 2 * (inp.length + 1) ≤ remP' := by dsimp only [remP', rem1]; omega
  have hstep1 := OracleProg.run_prim .fstOp A inp fuel h1
  rw [hfst_eq] at hstep1
  have hcond := OracleProg.run_seq hstep1 hrunP'
  cases hLx : L x
  · have hbr : primCost .sndOp inp ≤ remP' := by omega
    have hstep_br := OracleProg.run_prim .sndOp A inp remP' hbr
    rw [hsnd_eq] at hstep_br
    have hfull := OracleProg.run_ite_false (t := .prim .fstOp) hcond (by simp [houtP, hLx]) hstep_br
    refine ⟨_, hfull, Or.inr rfl, ?_⟩
    rintro (h | h)
    · cases h
    · exact h
  · have hbr : primCost .fstOp inp ≤ remP' := by omega
    have hstep_br := OracleProg.run_prim .fstOp A inp remP' hbr
    rw [hfst_eq] at hstep_br
    have hfull := OracleProg.run_ite_true (f := .prim .sndOp) hcond (by simp [houtP, hLx]) hstep_br
    exact ⟨_, hfull, Or.inl rfl, fun _ => hLx⟩

/-- Truth-table reducibility `≤_{tt}^{P,A}` is reflexive for every oracle `A` and language `L`. -/
theorem bft97_reducesTT_refl (A : Oracle) (L : Word → Bool) :
    ReducesTTOracle A L L := by
  refine ⟨.prim .singletonListOp, .seq (.prim .sndOp) (.prim .headBitOp), 10, 2, fun x => ?_⟩
  have hlin1 : x.length + 1 ≤ (x.length + 1) ^ 2 := by nlinarith
  have hc1 : primCost .singletonListOp x ≤ 10 * (x.length + 1) ^ 2 := by
    simp only [primCost, evalPrim, encodeWordList_length, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    nlinarith
  have hstep1 := OracleProg.run_prim .singletonListOp A x (10 * (x.length + 1) ^ 2) hc1
  refine ⟨_, hstep1, ?_⟩
  simp only [evalPrim, decodeWordList_encodeWordList, List.map_cons, List.map_nil]
  have heval : ∀ v : Word, v.length = 1 →
      ∃ r₂ : RunOut, (OracleProg.seq (.prim .sndOp) (.prim .headBitOp)).run A (pairWord x v)
        (10 * ((pairWord x v).length + 1) ^ 2) = some r₂ ∧ r₂.output = [v.headD false] := by
    intro v hv
    let p := pairWord x v
    have hlin2 : p.length + 1 ≤ (p.length + 1) ^ 2 := by nlinarith
    have hc2a : primCost .sndOp p ≤ 2 * (p.length + 1) := by
      simp only [primCost, evalPrim, p, unpairWord_pairWord, pairWord_length]; omega
    have hc2b : primCost .headBitOp v ≤ 3 := by
      simp only [primCost, evalPrim, List.length_singleton]; omega
    have hstep2a := OracleProg.run_prim .sndOp A p (10 * (p.length + 1) ^ 2) (by omega)
    have hsnd : evalPrim .sndOp p = v := by simp [evalPrim, p]
    rw [hsnd] at hstep2a
    have hstep2b := OracleProg.run_prim .headBitOp A v
      (10 * (p.length + 1) ^ 2 - primCost .sndOp p) (by omega)
    exact ⟨_, OracleProg.run_seq hstep2a hstep2b, rfl⟩
  exact ⟨fun v hv => let ⟨r₂, hr, _⟩ := heval v (by simpa using hv); ⟨r₂, hr⟩,
    heval [L x] rfl⟩

/-- **Relativizing Implication `H1^A → H2^A` (`bft97_H1_implies_H2`):**
If `P^A = NP^A`, then `SAT^A` is truth-table reducible to a `P^A`-selective set. -/
theorem bft97_H1_implies_H2 (A : Oracle) : H1Oracle A → H2Oracle A := by
  intro h1
  have hSatP : InPOracle A (SAT_Oracle A) := h1 (SAT_Oracle A) (sat_oracle_inNP A)
  exact ⟨SAT_Oracle A, bft97_inP_implies_inPSelective A (SAT_Oracle A) hSatP,
    bft97_reducesTT_refl A (SAT_Oracle A)⟩

/-- Every `P^A`-selective set is `2`-membership-comparable (`P^A-sel ⊆ P^A-mc(2)`): if the
selector outputs `x`, then `[false, true]` is impossible; if it outputs `y`, `[true, false]` is
impossible. -/
theorem bft97_inPSelective_implies_inPMc2 (A : Oracle) (S : Word → Bool) :
    InPSelectiveOracle A S → InPMcConstOracle A 2 S := by
  rintro ⟨Sel, c, k, hSel⟩
  let G : OracleProg :=
    .seq (.prim .list2ToPairOp)
      (.ite (.seq (.pair Sel (.prim .fstOp)) (.prim .eqPairOp))
        (.prim (.constOp [false, true]))
        (.prim (.constOp [true, false])))
  refine ⟨G, 20 * (c + 1), k + 2, fun xs hxs => ?_⟩
  rcases xs with _ | ⟨x, _ | ⟨y, _ | _⟩⟩ <;> simp at hxs
  let inp := encodeWordList [x, y]
  let pr := pairWord x y
  let fuel := 20 * (c + 1) * (inp.length + 1) ^ (k + 2)
  have hpr_le : pr.length ≤ inp.length := by
    simp only [pr, inp, pairWord_length, encodeWordList_length, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  have hx_le : x.length ≤ inp.length := by simp only [pr, pairWord_length] at hpr_le; omega
  have hy_le : y.length ≤ inp.length := by simp only [pr, pairWord_length] at hpr_le; omega
  have hpow : (pr.length + 1) ^ k ≤ (inp.length + 1) ^ (k + 2) :=
    le_trans (Nat.pow_le_pow_left (by omega) k) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlin : inp.length + 1 ≤ (inp.length + 1) ^ (k + 2) :=
    le_trans (by simp) (Nat.pow_le_pow_right (by omega) (show 1 ≤ k + 2 by omega))
  have hfuel_big : c * (pr.length + 1) ^ k + 15 * (inp.length + 1) ≤ fuel := by
    have h1 : c * (pr.length + 1) ^ k ≤ c * (inp.length + 1) ^ (k + 2) :=
      Nat.mul_le_mul_left c hpow
    have h2 : 15 * (inp.length + 1) ≤ 15 * (inp.length + 1) ^ (k + 2) :=
      Nat.mul_le_mul_left 15 hlin
    have h3 : (c + 15) * (inp.length + 1) ^ (k + 2) ≤
        20 * (c + 1) * (inp.length + 1) ^ (k + 2) :=
      Nat.mul_le_mul_right _ (by omega)
    have hadd : (c + 15) * (inp.length + 1) ^ (k + 2) =
        c * (inp.length + 1) ^ (k + 2) + 15 * (inp.length + 1) ^ (k + 2) := by ring
    dsimp only [fuel]; omega
  obtain ⟨rS, hrunS, hmemS, hselS⟩ := hSel x y
  have hlist2 : evalPrim .list2ToPairOp inp = pr := by
    simp [evalPrim, inp, pr]
  have hpc0 : primCost .list2ToPairOp inp ≤ 2 * (inp.length + 1) := by
    unfold primCost; rw [hlist2]; omega
  have h0 : primCost .list2ToPairOp inp ≤ fuel := by omega
  let rem1 := fuel - primCost .list2ToPairOp inp
  have hrem1_ge : c * (pr.length + 1) ^ k + 12 * (inp.length + 1) ≤ rem1 := by
    dsimp only [rem1]; omega
  have hrunS' := Sel.run_fuel_add A pr (c * (pr.length + 1) ^ k)
    (rem1 - c * (pr.length + 1) ^ k) rS hrunS
  rw [show c * (pr.length + 1) ^ k + (rem1 - c * (pr.length + 1) ^ k) = rem1 by omega] at hrunS'
  have hout_le : rS.output.length ≤ inp.length := by
    rcases hmemS with h | h <;> rw [h] <;> omega
  let rem2 := rS.remFuel + (rem1 - c * (pr.length + 1) ^ k)
  have hrem2_ge : 12 * (inp.length + 1) ≤ rem2 := by dsimp only [rem2]; omega
  have hfst_pr : evalPrim .fstOp pr = x := by simp [evalPrim, pr]
  have hpc_fst : primCost .fstOp pr ≤ 2 * (inp.length + 1) := by
    unfold primCost; rw [hfst_pr]; omega
  have hfst_ok : primCost .fstOp pr ≤ rem2 := by omega
  let rem3 := rem2 - primCost .fstOp pr
  have hpair_ok : (pairWord rS.output x).length + 1 ≤ rem3 := by
    simp only [pairWord_length, rem3]; omega
  let rem4 := rem3 - ((pairWord rS.output x).length + 1)
  have heq_pr : evalPrim .eqPairOp (pairWord rS.output x) = [decide (rS.output = x)] := by
    simp [evalPrim]
  have heq_ok : primCost .eqPairOp (pairWord rS.output x) ≤ rem4 := by
    unfold primCost; rw [heq_pr]
    simp only [pairWord_length, List.length_singleton, rem4, rem3]
    omega
  let rem5 := rem4 - primCost .eqPairOp (pairWord rS.output x)
  have hrem5_ge : 2 * (inp.length + 1) + 4 ≤ rem5 := by
    have hpl : (pairWord rS.output x).length ≤ 3 * inp.length + 1 := by
      simp only [pairWord_length]; omega
    have hpe : primCost .eqPairOp (pairWord rS.output x) ≤ 3 * inp.length + 3 := by
      unfold primCost; rw [heq_pr]; simp only [List.length_singleton]; omega
    dsimp only [rem5, rem4, rem3]; omega
  have hstep0 := OracleProg.run_prim .list2ToPairOp A inp fuel h0
  rw [hlist2] at hstep0
  have hstep_fst := OracleProg.run_prim .fstOp A pr rem2 hfst_ok
  rw [hfst_pr] at hstep_fst
  have hstep_pair := OracleProg.run_pair hrunS' hstep_fst hpair_ok
  have hstep_eq := OracleProg.run_prim .eqPairOp A (pairWord rS.output x) rem4 heq_ok
  rw [heq_pr] at hstep_eq
  have hstep_cond := OracleProg.run_seq hstep_pair hstep_eq
  by_cases hrx : rS.output = x
  · have hc1 : primCost (.constOp [false, true]) pr ≤ rem5 := by
      simp only [primCost, evalPrim, List.length_cons, List.length_nil]; omega
    have hstep_br := OracleProg.run_prim (.constOp [false, true]) A pr rem5 hc1
    have hstep_ite := OracleProg.run_ite_true (f := .prim (.constOp [true, false]))
      hstep_cond (by simp [hrx]) hstep_br
    refine ⟨_, OracleProg.run_seq hstep0 hstep_ite, rfl, fun hbad => ?_⟩
    simp only [evalPrim, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbad
    have htrue := hselS (Or.inr hbad.2.symm)
    rw [hrx, hbad.1.symm] at htrue
    cases htrue
  · have hry : rS.output = y := hmemS.resolve_left hrx
    have hc2 : primCost (.constOp [true, false]) pr ≤ rem5 := by
      simp only [primCost, evalPrim, List.length_cons, List.length_nil]; omega
    have hstep_br := OracleProg.run_prim (.constOp [true, false]) A pr rem5 hc2
    have hstep_ite := OracleProg.run_ite_false (t := .prim (.constOp [false, true]))
      hstep_cond (by simp [hrx]) hstep_br
    refine ⟨_, OracleProg.run_seq hstep0 hstep_ite, rfl, fun hbad => ?_⟩
    simp only [evalPrim, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hbad
    have htrue := hselS (Or.inl hbad.1.symm)
    rw [hry, hbad.2.symm] at htrue
    cases htrue

/-- **Relativizing Implication `H2^A → H3^A` (`bft97_H2_implies_H3`):**
If `SAT^A ≤_{tt}^{P,A} P^A-sel`, then `SAT^A ≤_{tt}^{P,A} P^A-mc(2)` (witnessing `k = 2 ≥ 2`). -/
theorem bft97_H2_implies_H3 (A : Oracle) : H2Oracle A → H3Oracle A := by
  rintro ⟨S, hSel, hTT⟩
  exact ⟨2, le_rfl, S, bft97_inPSelective_implies_inPMc2 A S hSel, hTT⟩

end PNP.BFT97SixHypothesesAndSauerCore
