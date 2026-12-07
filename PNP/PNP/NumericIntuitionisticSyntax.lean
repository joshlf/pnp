import Foundation.FirstOrder.Syntax.Classical.PrimrecCoding
import Foundation.FirstOrder.Syntax.Intuitionistic.Formula

/-!
# Primitive Recursive Coding of Intuitionistic Arithmetic Formulas

This module defines a Gödel numbering (`toNat`) and total scoped decoder
(`ofNat`) for intuitionistic first-order arithmetic formulas
`Semiformulaᵢ ℒₒᵣ ξ n`, together with `Encodable` and `Primcodable` instances
and a primitive recursive well-formedness predicate (`wellformed`).

## Encoding Layout

- Lists of natural numbers are encoded by `listCode`: `[] ↦ 0` and
  `x :: xs ↦ Nat.pair x (listCode xs) + 1`, matching `Nat.natToList`.
- Formula nodes are encoded by `node tag fields = Nat.pair tag (listCode fields) + 1`
  with tags:
  - `0`: `⊥` (`[]`)
  - `1`: atomic relation (`[sym, lhs, rhs]`, where `sym = 0` for `=` and `1` for `<`)
  - `2`: conjunction `[A, B]`
  - `3`: disjunction `[A, B]`
  - `4`: implication `[A, B]`
  - `5`: universal quantification `[A]` (increments de Bruijn bound `n` to `n + 1`)
  - `6`: existential quantification `[A]` (increments de Bruijn bound `n` to `n + 1`)
- Terms reuse Foundation's scoped `Semiterm ℒₒᵣ ξ n` encoding and decoder.

## Scope

This module provides syntax coding and primitive recursive parsing/constructors
only; formula rewriting, axioms, and derivation validation live in downstream
`Numeric*` modules.
-/
namespace PNP.NumericIntuitionisticSyntax
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder

variable {ξ : Type*} [Encodable ξ]

/-- Encodes a list of natural numbers via Cantor pairing: `[] ↦ 0` and
`x :: xs ↦ Nat.pair x (listCode xs) + 1`, left-inverse to `Nat.natToList`. -/
def listCode : List Nat → Nat
  | [] => 0
  | x :: xs => Nat.pair x (listCode xs) + 1

/-- Decoding a `listCode`-encoded list with `Nat.natToList` recovers the
original list exactly. -/
@[simp] theorem natToList_listCode (l : List Nat) : Nat.natToList (listCode l) = l := by
  induction l with
  | nil => simp [listCode, Nat.natToList]
  | cons x xs ih => simp [listCode, Nat.natToList, ih]

/-- Encodes a tagged AST node as `Nat.pair tag (listCode fields) + 1`, reserving
`0` for decode failure / empty codes. -/
def node (tag : Nat) (fields : List Nat) : Nat := Nat.pair tag (listCode fields) + 1

/-- Extracts the decoded field list from an already-decremented node code `d`
(i.e. `e - 1` for a nonzero node code `e`). -/
def fields (d : Nat) : List Nat := Nat.natToList d.unpair.2

/-- Returns the `i`-th field of decremented node code `d`, defaulting to `0` if
`i` is out of bounds. -/
def arg (d i : Nat) : Nat := (fields d).getD i 0

/-- Every element of `Nat.natToList e` is strictly smaller than `e`. -/
theorem mem_natToList_lt (e a : Nat) (h : a ∈ Nat.natToList e) : a < e := by
  induction e using Nat.strong_induction_on with
  | h e ih =>
    cases e with
    | zero => simp [Nat.natToList] at h
    | succ e =>
      simp only [Nat.natToList, List.mem_cons] at h
      rcases h with rfl | h
      · exact Nat.lt_succ_of_le (Nat.unpair_left_le e)
      · exact lt_trans (ih e.unpair.2 (Nat.lt_succ_of_le (Nat.unpair_right_le e)) h)
          (Nat.lt_succ_of_le (Nat.unpair_right_le e))

/-- Every field `arg d i` of a decremented node code `d` is bounded by `d`,
making `arg d i < d + 1` available as a structural termination measure. -/
theorem arg_le (d i : Nat) : arg d i ≤ d := by
  unfold arg fields
  cases h : getElem? (Nat.natToList d.unpair.2) i with
  | none => simp [List.getD, h]
  | some a =>
    have ha := mem_natToList_lt d.unpair.2 a (List.mem_of_getElem? h)
    simp only [List.getD, h, Option.getD_some]
    exact le_trans (Nat.le_of_lt ha) (Nat.unpair_right_le d)

/-- Gödel encoder for intuitionistic arithmetic formulas `Semiformulaᵢ ℒₒᵣ ξ n`
at de Bruijn scope bound `n`, with arbitrary encodable free-variable type `ξ`. -/
def toNat : {n : Nat} → Semiformulaᵢ ℒₒᵣ ξ n → Nat
  | _, .falsum => node 0 []
  | _, .rel .eq v => node 1 [0, encode (v 0), encode (v 1)]
  | _, .rel .lt v => node 1 [1, encode (v 0), encode (v 1)]
  | _, .and A B => node 2 [toNat A, toNat B]
  | _, .or A B => node 3 [toNat A, toNat B]
  | _, .imp A B => node 4 [toNat A, toNat B]
  | _, .all A => node 5 [toNat A]
  | _, .exs A => node 6 [toNat A]

/-- Scope-checked decoder inverse to `toNat`. Rejects `0`, unknown tags, wrong
field arities, unknown relation symbols, and ill-scoped subterms or
subformulas. -/
def ofNat : (n : Nat) → Nat → Option (Semiformulaᵢ ℒₒᵣ ξ n)
  | _, 0 => none
  | n, d + 1 =>
    have _h0 : arg d 0 < d + 1 := Nat.lt_succ_of_le (arg_le d 0)
    have _h1 : arg d 1 < d + 1 := Nat.lt_succ_of_le (arg_le d 1)
    match d.unpair.1 with
    | 0 => if (fields d).length = 0 then some .falsum else none
    | 1 => if (fields d).length = 3 then do
        let t ← (decode (arg d 1) : Option (Semiterm ℒₒᵣ ξ n))
        let u ← (decode (arg d 2) : Option (Semiterm ℒₒᵣ ξ n))
        match arg d 0 with
        | 0 => return .rel .eq ![t,u]
        | 1 => return .rel .lt ![t,u]
        | _ => none
      else none
    | 2 => if (fields d).length = 2 then do
        let A ← ofNat n (arg d 0)
        let B ← ofNat n (arg d 1)
        return .and A B
      else none
    | 3 => if (fields d).length = 2 then do
        let A ← ofNat n (arg d 0)
        let B ← ofNat n (arg d 1)
        return .or A B
      else none
    | 4 => if (fields d).length = 2 then do
        let A ← ofNat n (arg d 0)
        let B ← ofNat n (arg d 1)
        return .imp A B
      else none
    | 5 => if (fields d).length = 1 then do
        let A ← ofNat (n+1) (arg d 0)
        return .all A
      else none
    | 6 => if (fields d).length = 1 then do
        let A ← ofNat (n+1) (arg d 0)
        return .exs A
      else none
    | _ => none

/-- Round-trip soundness: decoding `toNat A` at scope `n` recovers `some A`. -/
@[simp] theorem ofNat_toNat {n : Nat} (A : Semiformulaᵢ ℒₒᵣ ξ n) :
    ofNat n (toNat A) = some A := by
  induction A with
  | falsum => simp [toNat, node, ofNat, fields, listCode, Nat.natToList]
  | rel r v =>
    cases r <;>
      simp [toNat, node, ofNat, fields, arg, ← Matrix.fun_eq_vec_two v]
  | and A B ihA ihB => simp [toNat, node, ofNat, fields, arg, ihA, ihB]
  | or A B ihA ihB => simp [toNat, node, ofNat, fields, arg, ihA, ihB]
  | imp A B ihA ihB => simp [toNat, node, ofNat, fields, arg, ihA, ihB]
  | all A ih => simp [toNat, node, ofNat, fields, arg, ih]
  | exs A ih => simp [toNat, node, ofNat, fields, arg, ih]

/-- `Encodable` instance on `Semiformulaᵢ ℒₒᵣ ξ n` backed by `toNat` and
`ofNat n`. -/
instance encodable {n : Nat} : Encodable (Semiformulaᵢ ℒₒᵣ ξ n) where
  encode := toNat
  decode := ofNat n
  encodek := ofNat_toNat

/-- Simplification lemma identifying `Encodable.encode` with `toNat`. -/
@[simp] theorem encode_eq_toNat {n : Nat} (A : Semiformulaᵢ ℒₒᵣ ξ n) : encode A = toNat A := rfl

/-- `listCode` is primitive recursive. -/
@[primrec] theorem primrec_listCode : Primrec listCode := by
  have h : Primrec fun l : List Nat =>
      l.foldr (fun x y => Nat.pair x y + 1) 0 :=
    Primrec.list_foldr (β := Nat) (σ := Nat)
      (f := id) (g := fun _ => 0)
      (h := fun (_ : List Nat) (xy : Nat × Nat) => Nat.pair xy.1 xy.2 + 1)
      Primrec.id (Primrec.const _) (by primrec)
  refine h.of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listCode, ih]

/-- `node` is primitive recursive in both tag and field list. -/
@[primrec] theorem primrec_node : Primrec₂ node := by
  unfold node
  primrec

/-- `fields` is primitive recursive. -/
@[primrec] theorem primrec_fields : Primrec fields := by
  unfold fields
  primrec

/-- `arg` is primitive recursive in both node code and field index. -/
@[primrec] theorem primrec_arg : Primrec₂ arg := by
  unfold arg
  primrec

variable {ζ : Type*} [Primcodable ζ]


/-- Encoded result of parsing `e` as a formula at scope `n`: `0` encodes `none`
(parse failure), and `encode A + 1` encodes `some A` (canonical formula code). -/
def normalized (n e : Nat) : Nat := encode (ofNat (ξ := ζ) n e)

/-- Encoded result of decoding `e` as a `Semiterm ℒₒᵣ ζ n`: `0` on failure and
`encode t + 1` on success. -/
def termEntry (n e : Nat) : Nat := encode (decode e : Option (Semiterm ℒₒᵣ ζ n))

/-- `termEntry` is jointly primitive recursive in scope bound `n` and term code
`e`, via Foundation's `Semiterm.encode_ofNat_primrec`. -/
@[primrec] theorem primrec_termEntry : Primrec₂ (termEntry (ζ := ζ)) :=
  Semiterm.encode_ofNat_primrec

/-- Lists the `(scope, subcode)` recursive subproblems needed by `ofNat` on
`b = (n, e)`. Quantifier nodes (tags `5` and `6`) increment the scope bound to
`n + 1`. -/
def subArgs (b : Nat × Nat) : List (Nat × Nat) :=
  if b.2 = 0 then [] else
    let d := b.2 - 1
    if d.unpair.1 = 2 ∨ d.unpair.1 = 3 ∨ d.unpair.1 = 4 then
      [(b.1, arg d 0), (b.1, arg d 1)]
    else if d.unpair.1 = 5 ∨ d.unpair.1 = 6 then [(b.1 + 1, arg d 0)]
    else []

/-- Every recursive subproblem `(n', e') ∈ subArgs (n, e)` has strictly smaller
formula code `e' < e`, justifying well-founded omega-recursion. -/
theorem subArgs_ord (b : Nat × Nat) : ∀ c ∈ subArgs b, c.2 < b.2 := by
  rcases b with ⟨n, e⟩
  cases e with
  | zero => simp [subArgs]
  | succ d =>
    simp only [subArgs, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    split
    · intro c hc
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl
      · exact Nat.lt_succ_of_le (arg_le d 0)
      · exact Nat.lt_succ_of_le (arg_le d 1)
    · split
      · intro c hc
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
        subst c
        exact Nat.lt_succ_of_le (arg_le d 0)
      · simp

/-- Single-step arithmetic reconstruction for decremented node code `d`, given
the list `vs` of already-normalized child entries. Enforces the exact tag,
arity, relation-symbol, and term-decoding checks of `ofNat`. -/
def stepBody (n d : Nat) (vs : List Nat) : Nat :=
  if d.unpair.1 = 0 then
    if (fields d).length = 0 then node 0 [] + 1 else 0
  else if d.unpair.1 = 1 then
    if (fields d).length = 3 ∧ arg d 0 < 2 ∧
        termEntry (ζ := ζ) n (arg d 1) ≠ 0 ∧ termEntry (ζ := ζ) n (arg d 2) ≠ 0 then
      node 1 [arg d 0, termEntry (ζ := ζ) n (arg d 1) - 1,
        termEntry (ζ := ζ) n (arg d 2) - 1] + 1
    else 0
  else if d.unpair.1 = 2 ∨ d.unpair.1 = 3 ∨ d.unpair.1 = 4 then
    if (fields d).length = 2 ∧ vs.getD 0 0 ≠ 0 ∧ vs.getD 1 0 ≠ 0 then
      node d.unpair.1 [vs.getD 0 0 - 1, vs.getD 1 0 - 1] + 1
    else 0
  else if d.unpair.1 = 5 ∨ d.unpair.1 = 6 then
    if (fields d).length = 1 ∧ vs.getD 0 0 ≠ 0 then
      node d.unpair.1 [vs.getD 0 0 - 1] + 1
    else 0
  else 0

/-- Wrapper around `stepBody` that maps `e = 0` to `0` and `e = d + 1` to
`stepBody n d vs`. -/
def step (n e : Nat) (vs : List Nat) : Nat :=
  if e = 0 then 0 else stepBody (ζ := ζ) n (e - 1) vs

/-- Applying `step n e` to the normalized results of `subArgs (n, e)` computes
`normalized n e`. -/
theorem step_correct (n e : Nat) :
    step (ζ := ζ) n e
      ((subArgs (n,e)).map (fun b => normalized (ζ := ζ) b.1 b.2)) =
      normalized (ζ := ζ) n e := by
  cases e with
  | zero => simp [step, normalized, ofNat]
  | succ d =>
    match ht : d.unpair.1 with
    | 0 =>
      by_cases hl : (fields d).length = 0 <;>
        simp [step, stepBody, ht, hl, normalized, ofNat, toNat]
    | 1 =>
      by_cases hl : (fields d).length = 3
      · cases hT : (decode (arg d 1) : Option (Semiterm ℒₒᵣ ζ n)) with
        | none => simp [step, stepBody, ht, hl, normalized, ofNat, termEntry, hT]
        | some t =>
          cases hU : (decode (arg d 2) : Option (Semiterm ℒₒᵣ ζ n)) with
          | none => simp [step, stepBody, ht, hl, normalized, ofNat, termEntry, hT, hU]
          | some u =>
            match hr : arg d 0 with
            | 0 => simp [step, stepBody, ht, hl, normalized, ofNat, termEntry, hT, hU, hr, toNat]
            | 1 => simp [step, stepBody, ht, hl, normalized, ofNat, termEntry, hT, hU, hr, toNat]
            | k+2 => simp [step, stepBody, ht, hl, normalized, ofNat, termEntry, hT, hU, hr]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | 2 =>
      by_cases hl : (fields d).length = 2
      · cases hA : ofNat (ξ := ζ) n (arg d 0) <;>
          cases hB : ofNat (ξ := ζ) n (arg d 1) <;>
          simp [step, stepBody, ht, hl, normalized, ofNat, subArgs, hA, hB, toNat]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | 3 =>
      by_cases hl : (fields d).length = 2
      · cases hA : ofNat (ξ := ζ) n (arg d 0) <;>
          cases hB : ofNat (ξ := ζ) n (arg d 1) <;>
          simp [step, stepBody, ht, hl, normalized, ofNat, subArgs, hA, hB, toNat]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | 4 =>
      by_cases hl : (fields d).length = 2
      · cases hA : ofNat (ξ := ζ) n (arg d 0) <;>
          cases hB : ofNat (ξ := ζ) n (arg d 1) <;>
          simp [step, stepBody, ht, hl, normalized, ofNat, subArgs, hA, hB, toNat]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | 5 =>
      by_cases hl : (fields d).length = 1
      · cases hA : ofNat (ξ := ζ) (n+1) (arg d 0) <;>
          simp [step, stepBody, ht, hl, normalized, ofNat, subArgs, hA, toNat]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | 6 =>
      by_cases hl : (fields d).length = 1
      · cases hA : ofNat (ξ := ζ) (n+1) (arg d 0) <;>
          simp [step, stepBody, ht, hl, normalized, ofNat, subArgs, hA, toNat]
      · simp [step, stepBody, ht, hl, normalized, ofNat]
    | k+7 => simp [step, stepBody, ht, normalized, ofNat]

/-- `subArgs` is primitive recursive. -/
@[primrec] theorem primrec_subArgs : Primrec subArgs := by
  unfold subArgs
  primrec

/-- `step` is primitive recursive in `(n, e)` and the list of child results. -/
@[primrec] theorem primrec_step :
    Primrec fun q : (Nat × Nat) × List Nat => step (ζ := ζ) q.1.1 q.1.2 q.2 := by
  unfold step stepBody
  primrec

/-- `normalized` is jointly primitive recursive in both the de Bruijn scope
bound `n` and the candidate formula code `e`. -/
theorem primrec_normalized : Primrec₂ (normalized (ζ := ζ)) :=
  Primrec.nat_omega_rec' (fun b : Nat × Nat => normalized (ζ := ζ) b.1 b.2)
    (m := fun b => b.2) (l := subArgs)
    (g := fun b vs => some (step (ζ := ζ) b.1 b.2 vs))
    Primrec.snd primrec_subArgs (Primrec.option_some.comp primrec_step)
    subArgs_ord (fun b => congrArg some (step_correct b.1 b.2))

/-- `Primcodable` instance on `Semiformulaᵢ ℒₒᵣ ζ n`, obtained by fixing `n` in
`primrec_normalized`. -/
instance primcodable {n : Nat} : Primcodable (Semiformulaᵢ ℒₒᵣ ζ n) where
  toEncodable := encodable
  prim := Primrec.nat_iff.mp <| (primrec_normalized (ζ := ζ)).comp (Primrec.const n) Primrec.id

/-- Total Boolean predicate deciding whether `e` decodes to a well-formed
`Semiformulaᵢ ℒₒᵣ ζ n` (including free-variable and term-scope checks). -/
def wellformed (n e : Nat) : Bool := decide (normalized (ζ := ζ) n e ≠ 0)

/-- `wellformed n e = true` holds if and only if `ofNat n e` succeeds. -/
theorem wellformed_iff (n e : Nat) : wellformed (ζ := ζ) n e = true ↔
    ∃ A : Semiformulaᵢ ℒₒᵣ ζ n, ofNat n e = some A := by
  unfold wellformed normalized
  cases h : ofNat (ξ := ζ) n e <;> simp

/-- `wellformed` is jointly primitive recursive in scope bound `n` and code `e`. -/
theorem primrec_wellformed : Primrec₂ (wellformed (ζ := ζ)) := by
  unfold wellformed
  exact ((Primrec.eq.comp (primrec_normalized (ζ := ζ)) (Primrec.const 0)).not).decide

/-- Typed formula decoding `ofNat n` is primitive recursive for every fixed
de Bruijn scope `n`. -/
theorem primrec_ofNat (n : Nat) : Primrec (ofNat (ξ := ζ) n) := Primrec.decode

/-- Conjunction (`Semiformulaᵢ.and`) is primitive recursive at every fixed
scope `n`. -/
@[primrec] theorem primrec_and {n : Nat} :
    Primrec₂ (Semiformulaᵢ.and : Semiformulaᵢ ℒₒᵣ ζ n → _ → _) := by
  apply Primrec₂.encode_iff.mp
  change Primrec fun p : Semiformulaᵢ ℒₒᵣ ζ n × Semiformulaᵢ ℒₒᵣ ζ n =>
    node 2 [encode p.1, encode p.2]
  primrec

/-- Disjunction (`Semiformulaᵢ.or`) is primitive recursive at every fixed
scope `n`. -/
@[primrec] theorem primrec_or {n : Nat} :
    Primrec₂ (Semiformulaᵢ.or : Semiformulaᵢ ℒₒᵣ ζ n → _ → _) := by
  apply Primrec₂.encode_iff.mp
  change Primrec fun p : Semiformulaᵢ ℒₒᵣ ζ n × Semiformulaᵢ ℒₒᵣ ζ n =>
    node 3 [encode p.1, encode p.2]
  primrec

/-- Implication (`Semiformulaᵢ.imp`) is primitive recursive at every fixed
scope `n`. -/
@[primrec] theorem primrec_imp {n : Nat} :
    Primrec₂ (Semiformulaᵢ.imp : Semiformulaᵢ ℒₒᵣ ζ n → _ → _) := by
  apply Primrec₂.encode_iff.mp
  change Primrec fun p : Semiformulaᵢ ℒₒᵣ ζ n × Semiformulaᵢ ℒₒᵣ ζ n =>
    node 4 [encode p.1, encode p.2]
  primrec

/-- Universal quantification (`Semiformulaᵢ.all`) is primitive recursive at
every fixed scope `n`. -/
@[primrec] theorem primrec_all {n : Nat} :
    Primrec (Semiformulaᵢ.all : Semiformulaᵢ ℒₒᵣ ζ (n+1) → _) := by
  apply Primrec.encode_iff.mp
  change Primrec fun A : Semiformulaᵢ ℒₒᵣ ζ (n+1) => node 5 [encode A]
  primrec

/-- Existential quantification (`Semiformulaᵢ.exs`) is primitive recursive at
every fixed scope `n`. -/
@[primrec] theorem primrec_exs {n : Nat} :
    Primrec (Semiformulaᵢ.exs : Semiformulaᵢ ℒₒᵣ ζ (n+1) → _) := by
  apply Primrec.encode_iff.mp
  change Primrec fun A : Semiformulaᵢ ℒₒᵣ ζ (n+1) => node 6 [encode A]
  primrec

end PNP.NumericIntuitionisticSyntax
