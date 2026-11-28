import PNP.NumericFormulaOperations
import PNP.NumericFormulaTemplates
import PNP.NumericAnnotatedChecker
import Mathlib.Tactic.IntervalCases

/-!
# Primitive Recursive Expansion of Heyting Arithmetic Axiom Tags

This module computes the canonical intuitionistic formula codes (in the
encoding of `PNP.NumericIntuitionisticSyntax`) for every axiom tag accepted by
`PNP.AnnotatedHeytingChecker`:

- All 26 base equality, congruence, and order/arithmetic axioms (`baseTags`,
  `baseEntries`, `baseEntry`), indexed in the exact order of
  `NumericAnnotatedChecker.decodeBase`.
- Parameterized Heyting induction schemas `∀¹* boundedSuccInd A`
  (`inductionBodyCode`, `inductionCode`, `inductionEntry`), built using
  primitive recursive substitution vectors `zeroVector` and `successorVector`
  and iterated universal closure `closeCode`.

## Main Results

- `formula_encode_emb`: embedding a closed intuitionistic semisentence
  (`Empty → Nat`) leaves its Gödel code unchanged.
- `axiomEntry_primrec` and `axiomEntry_eq`: decoding and expanding any raw
  axiom tag `q` is primitive recursive and agrees exactly with
  `NumericAnnotatedChecker.decodeAxiom q` mapped through `AxiomTag.formula`.
- `axiomCodes_primrec` and `axiomCodes_correct`: list-level expansion preserves
  the order and multiplicities of parsed axiom contexts.
-/
namespace PNP.NumericFormulaAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open NumericIntuitionisticSyntax NumericFormulaOperations StandardRoot

/-- Embedding a closed arithmetic term (`Empty → Nat`) leaves its Gödel code
unchanged. -/
theorem term_encode_emb {n : Nat} (t : ClosedSemiterm ℒₒᵣ n) :
    encode (Rew.emb t : Semiterm ℒₒᵣ Nat n)=encode t := by
  induction t with
  | bvar i => rfl
  | fvar x => exact x.elim
  | func g v ih =>
    simp only [Rew.func, Semiterm.encode_eq_toNat, Semiterm.toNat, Function.comp_apply]
    congr 4
    apply congrArg Matrix.vecToNat
    funext i
    exact ih i

/-- Embedding a closed intuitionistic semisentence (`Empty → Nat`) leaves its
Gödel code unchanged at every binder depth `n`. -/
theorem formula_encode_emb {n : Nat} (A : Semisentenceᵢ ℒₒᵣ n) :
    encode (Rewriting.emb A : Semiformulaᵢ ℒₒᵣ Nat n)=encode A := by
  change NumericIntuitionisticSyntax.toNat (Rewriting.emb A : Semiformulaᵢ ℒₒᵣ Nat n)=NumericIntuitionisticSyntax.toNat A
  induction A using Semiformulaᵢ.rec' with
  | hFalsum => rfl
  | hRel r v =>
    cases r <;> simp [Rewriting.emb, Semiformulaᵢ.rew_rel, NumericIntuitionisticSyntax.toNat]
  | hAnd A B ihA ihB => simp [NumericIntuitionisticSyntax.toNat, ihA, ihB]
  | hOr A B ihA ihB => simp [NumericIntuitionisticSyntax.toNat, ihA, ihB]
  | hImp A B ihA ihB => simp [NumericIntuitionisticSyntax.toNat, ihA, ihB]
  | hAll A ih => simp [Rewriting.emb, NumericIntuitionisticSyntax.toNat, ih]
  | hExs A ih => simp [Rewriting.emb, NumericIntuitionisticSyntax.toNat, ih]

/-- `Rewriting.emb` from `Semisentenceᵢ ℒₒᵣ n` to `Semiformulaᵢ ℒₒᵣ Nat n` is
primitive recursive (acting as the identity on codes). -/
@[primrec] theorem primrec_emb {n : Nat} :
    Primrec (Rewriting.emb : Semisentenceᵢ ℒₒᵣ n → Semiformulaᵢ ℒₒᵣ Nat n) := by
  apply Primrec.encode_iff.mp
  exact Primrec.encode.of_eq fun A => (formula_encode_emb A).symm

/-- Wraps formula code `e` in `n` nested universal quantifiers (`node 5`),
matching Foundation's universal closure `∀¹*`. -/
def closeCode (n e : Nat) : Nat := (fun a => node 5 [a])^[n] e

/-- `closeCode` is jointly primitive recursive in quantifier count `n` and body
code `e`. -/
@[primrec] theorem closeCode_primrec : Primrec₂ closeCode := by
  unfold closeCode
  apply Primrec.nat_iterate <;> primrec

/-- `closeCode n (encode A)` equals `encode (∀¹* A)` for every formula `A` with
`n` bound variables. -/
theorem closeCode_encode {ξ : Type*} [Encodable ξ] {n : Nat}
    (A : Semiformulaᵢ ℒₒᵣ ξ n) : closeCode n (encode A)=encode (∀¹* A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allClosure_succ, ← ih]
    change (fun a => node 5 [a])^[n+1] (NumericIntuitionisticSyntax.toNat A) =
      (fun a => node 5 [a])^[n] (node 5 [NumericIntuitionisticSyntax.toNat A])
    exact Function.iterate_succ_apply _ _ _

/-- Substitution vector `[encode 0, #0, ..., #(n - 1)]` encoding `atZero n` for
the base case of `n`-parameter induction. -/
def zeroVector (n : Nat) : List Nat :=
  encode (‘0’ : SyntacticTerm ℒₒᵣ) :: identityBounds n

/-- Substitution vector `[encode (#0 + 1), #1, ..., #n]` encoding
`atSuccessor n` for the induction step of `n`-parameter induction. -/
def successorVector (n : Nat) : List Nat :=
  encode (‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1) ::
    (List.range n).map (fun i => NumericTermOperations.boundCode (i+1))

/-- `zeroVector` is primitive recursive. -/
@[primrec] theorem zeroVector_primrec : Primrec zeroVector := by unfold zeroVector; primrec

/-- `successorVector` is primitive recursive. -/
@[primrec] theorem successorVector_primrec : Primrec successorVector := by unfold successorVector; primrec

/-- `zeroVector n` equals the list of encoded terms of `atZero n`. -/
theorem zeroVector_eq (n : Nat) : zeroVector n=List.ofFn (fun i => encode (atZero n i)) := by
  rw [List.ofFn_succ]
  simp only [zeroVector, atZero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Semiterm.encode_eq_toNat, Semiterm.toNat]
  congr 1
  unfold identityBounds
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

/-- `successorVector n` equals the list of encoded terms of `atSuccessor n`. -/
theorem successorVector_eq (n : Nat) :
    successorVector n=List.ofFn (fun i => encode (atSuccessor n i)) := by
  rw [List.ofFn_succ]
  simp only [successorVector, atSuccessor, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Semiterm.encode_eq_toNat, Semiterm.toNat]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

/-- Builds the unclosed induction formula code
`A[0] → (∀ x, A[x] → A[x + 1]) → ∀ x, A[x]` from parameter count `n` and
matrix code `e`. -/
def inductionBodyCode (n e : Nat) : Nat :=
  node 4 [substCode (zeroVector n) e,
    node 4 [node 5 [node 4 [e, substCode (successorVector n) e]], node 5 [e]]]

/-- Builds the universally closed induction sentence code
`∀¹* (inductionBodyCode n e)`. -/
def inductionCode (n e : Nat) : Nat := closeCode n (inductionBodyCode n e)

/-- `inductionBodyCode` is primitive recursive. -/
@[primrec] theorem inductionBodyCode_primrec : Primrec₂ inductionBodyCode := by
  unfold inductionBodyCode
  simp only [node, listCode]
  primrec

/-- `inductionCode` is primitive recursive. -/
@[primrec] theorem inductionCode_primrec : Primrec₂ inductionCode := by unfold inductionCode; primrec

/-- `inductionBodyCode n (encode A)` equals `encode (boundedSuccInd A)` for
every closed induction matrix `A : Semisentenceᵢ ℒₒᵣ (n + 1)`. -/
theorem inductionBodyCode_encode {n : Nat} (A : Semisentenceᵢ ℒₒᵣ (n+1)) :
    inductionBodyCode n (encode A)=encode (boundedSuccInd A) := by
  have hz := substCode_encode (fun i => (Rew.emb (atZero n i) : Semiterm ℒₒᵣ Nat n))
    (Rewriting.emb A : Semiformulaᵢ ℒₒᵣ Nat (n+1))
  have hs := substCode_encode (fun i => (Rew.emb (atSuccessor n i) : Semiterm ℒₒᵣ Nat (n+1)))
    (Rewriting.emb A : Semiformulaᵢ ℒₒᵣ Nat (n+1))
  simp only [formula_encode_emb, term_encode_emb, ← Rewriting.emb_subst_eq_subst_emb] at hz hs
  simp only [← zeroVector_eq, ← successorVector_eq] at hz hs
  change node 4 [substCode (zeroVector n) (encode A),
      node 4 [node 5 [node 4 [encode A, substCode (successorVector n) (encode A)]], node 5 [encode A]]] = _
  rw [hz,hs]
  rfl

/-- `inductionCode n (encode A)` equals `encode (∀¹* boundedSuccInd A)`. -/
theorem inductionCode_encode {n : Nat} (A : Semisentenceᵢ ℒₒᵣ (n+1)) :
    inductionCode n (encode A)=encode (∀¹* boundedSuccInd A) := by
  rw [inductionCode, inductionBodyCode_encode, closeCode_encode]

open AnnotatedHeytingChecker NumericAnnotatedChecker

/-- Complete 26-element list of base equality, congruence, and arithmetic axiom
tags in the exact index order of `NumericAnnotatedChecker.decodeBase`. -/
def baseTags : List BaseTag := [.eqRefl, .eqSymm, .eqTrans,
  .funcExt .zero, .funcExt .one, .funcExt .add, .funcExt .mul,
  .relExt .eq, .relExt .lt, .addZero, .addAssoc, .addComm, .addEqOfLt,
  .zeroLe, .zeroLtOne, .oneLeOfZeroLt, .addLtAdd, .mulZero, .mulOne,
  .mulAssoc, .mulComm, .mulLtMul, .distr, .ltIrrefl, .ltTrans, .ltTri]

/-- Precomputed table of `encode (some (AxiomTag.formula (.base b)))` for all
26 base tags. -/
def baseEntries : List Nat := baseTags.map fun b => encode (some (AxiomTag.formula (.base b)))

/-- Looks up the encoded axiom sentence (plus `1`) for base tag code `q`,
returning `0` when `q ≥ 26`. -/
def baseEntry (q : Nat) : Nat := baseEntries.getD q 0

/-- `baseEntry` is primitive recursive. -/
@[primrec] theorem baseEntry_primrec : Primrec baseEntry :=
  (Primrec.list_getD 0).comp (Primrec.const baseEntries) Primrec.id

/-- `baseEntry q` agrees with decoding base tag `q` and expanding it via
`AxiomTag.formula`. -/
theorem baseEntry_eq (q : Nat) :
    baseEntry q=encode ((decodeBase q).map fun b => AxiomTag.formula (.base b)) := by
  by_cases h : q<26
  · interval_cases q <;> rfl
  · have hq : 26≤q := by omega
    have hl : baseEntries.length=26 := rfl
    rw [baseEntry, List.getD, List.getElem?_eq_none_iff.mpr (by omega)]
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hq
    rw [Nat.add_comm 26 k]
    rfl

/-- Scope-checked numerical expansion of an induction axiom tag `(n, a)`:
parses `a` as a closed formula at scope `n + 1` (`ζ = Empty`), returning `0` on
parse failure and `inductionCode n (z - 1) + 1` on success. -/
def inductionEntry (n a : Nat) : Nat :=
  let z := normalized (ζ := Empty) (n+1) a
  if z=0 then 0 else inductionCode n (z-1)+1

/-- `inductionEntry` is primitive recursive. -/
@[primrec] theorem inductionEntry_primrec : Primrec₂ inductionEntry := by
  have hn := primrec_normalized (ζ := Empty)
  unfold inductionEntry
  primrec

/-- `inductionEntry n a` computes the encoded `Option` obtained by decoding `a`
as a `Semisentenceᵢ ℒₒᵣ (n + 1)` and forming `∀¹* boundedSuccInd A`. -/
theorem inductionEntry_eq (n a : Nat) : inductionEntry n a=
    encode ((ofNat (ξ := Empty) (n+1) a).map (fun A => ∀¹* boundedSuccInd A)) := by
  cases ha : ofNat (ξ := Empty) (n+1) a with
  | none => simp [inductionEntry,normalized,ha]
  | some A =>
    simp [inductionEntry,normalized,ha]
    exact inductionCode_encode A

/-- Expands a raw axiom-tag code `q` into its canonical intuitionistic axiom
sentence code plus `1`, returning `0` on any malformed tag, arity, or scope. -/
def axiomEntry (q : Nat) : Nat :=
  if q=0 then 0 else
    let d := q-1
    if d.unpair.1=0 then
      if (fields d).length=1 then baseEntry (arg d 0) else 0
    else if d.unpair.1=1 then
      if (fields d).length=2 then
        inductionEntry (arg d 0) (arg d 1)
      else 0
    else 0

/-- `axiomEntry` is primitive recursive. -/
@[primrec] theorem axiomEntry_primrec : Primrec axiomEntry := by
  unfold axiomEntry
  primrec

/-- `axiomEntry q` agrees with `decodeAxiom q` mapped through `AxiomTag.formula`
on every raw code `q`. -/
theorem axiomEntry_eq (q : Nat) :
    axiomEntry q=encode ((decodeAxiom q).map AxiomTag.formula) := by
  cases q with
  | zero => simp [axiomEntry,decodeAxiom]
  | succ d =>
    simp only [axiomEntry, decodeAxiom, Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    generalize ht : d.unpair.1=t
    generalize hl : fields d=l
    simp only [arg, hl]
    cases t with
    | zero =>
      cases l with
      | nil => simp
      | cons b l =>
        cases l with
        | nil => simp [baseEntry_eq, Option.map_map, Function.comp_def]
        | cons b' l => cases l <;> simp
    | succ t =>
      cases t with
      | zero =>
        cases l with
        | nil => simp
        | cons n l =>
          cases l with
          | nil => simp
          | cons a l =>
            cases l with
            | nil =>
              simp [inductionEntry_eq, Option.map_map, Function.comp_def, AxiomTag.formula]
            | cons b l => simp
      | succ t => simp

/-- When `decodeAxiom q = some a`, `axiomEntry q` equals the embedded formula
code `encode (Rewriting.emb a.formula : Propositionᵢ ℒₒᵣ) + 1`. -/
theorem axiomEntry_correct {q : Nat} {a : AxiomTag} (h : decodeAxiom q=some a) :
    axiomEntry q=encode (Rewriting.emb a.formula : Propositionᵢ ℒₒᵣ)+1 := by
  rw [axiomEntry_eq,h,formula_encode_emb]
  rfl

/-- Expands a list of raw axiom-tag codes into their corresponding intuitionistic
formula codes (subtracting the `+ 1` success offset), preserving order and
multiplicities. -/
def axiomCodes (l : List Nat) : List Nat := l.map fun q => axiomEntry q-1

/-- `axiomCodes` is primitive recursive. -/
@[primrec] theorem axiomCodes_primrec : Primrec axiomCodes :=
  Primrec.list_map Primrec.id (Primrec.to₂
    ((Primrec.nat_sub.comp axiomEntry_primrec (Primrec.const 1)).comp Primrec.snd))

/-- Whenever `parseList decodeAxiom l = some as`, `axiomCodes l` matches
mapping each axiom tag in `as` to its embedded formula code. -/
theorem axiomCodes_correct {l : List Nat} {as : List AxiomTag}
    (h : parseList decodeAxiom l=some as) :
    axiomCodes l=as.map (fun a => encode (Rewriting.emb a.formula : Propositionᵢ ℒₒᵣ)) := by
  induction l generalizing as with
  | nil => simp only [parseList, Option.some.injEq] at h; subst as; rfl
  | cons q l ih =>
    cases hq : decodeAxiom q with
    | none => simp [parseList,hq] at h
    | some a =>
      cases hl : parseList decodeAxiom l with
      | none => simp [parseList,hq,hl] at h
      | some rest =>
        have he : as=a::rest := by simpa [parseList,hq,hl] using h.symm
        subst as
        simp only [axiomCodes,List.map_cons]
        rw [axiomEntry_correct hq,Nat.add_sub_cancel]
        exact congrArg (encode (Rewriting.emb a.formula : Propositionᵢ ℒₒᵣ) :: ·) (ih hl)

end PNP.NumericFormulaAxioms
