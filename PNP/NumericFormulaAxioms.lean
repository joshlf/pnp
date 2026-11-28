import PNP.NumericFormulaOperations
import PNP.NumericFormulaTemplates
import PNP.NumericAnnotatedChecker
import Mathlib.Tactic.IntervalCases

/-! Exact numerical expansion of the axiom tags consumed by the existing
Heyting checker. All operations preserve its literal formulas and closure order. -/
namespace PNP.NumericFormulaAxioms
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open NumericIntuitionisticSyntax NumericFormulaOperations StandardRoot

/-- Embedding a term without free variables preserves its numerical code. -/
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

/-- A sentence's Empty-to-Nat embedding changes no code, even under binders. -/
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

@[primrec] theorem primrec_emb {n : Nat} :
    Primrec (Rewriting.emb : Semisentenceᵢ ℒₒᵣ n → Semiformulaᵢ ℒₒᵣ Nat n) := by
  apply Primrec.encode_iff.mp
  exact Primrec.encode.of_eq fun A => (formula_encode_emb A).symm

/-- Exactly n copies of the universal constructor, in Foundation's closure order. -/
def closeCode (n e : Nat) : Nat := (fun a => node 5 [a])^[n] e

@[primrec] theorem closeCode_primrec : Primrec₂ closeCode := by
  unfold closeCode
  apply Primrec.nat_iterate <;> primrec

theorem closeCode_encode {ξ : Type*} [Encodable ξ] {n : Nat}
    (A : Semiformulaᵢ ℒₒᵣ ξ n) : closeCode n (encode A)=encode (∀¹* A) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [allClosure_succ, ← ih]
    change (fun a => node 5 [a])^[n+1] (NumericIntuitionisticSyntax.toNat A) =
      (fun a => node 5 [a])^[n] (node 5 [NumericIntuitionisticSyntax.toNat A])
    exact Function.iterate_succ_apply _ _ _

/-- Closed-term substitution vectors, using the exact codes of `atZero` and
`atSuccessor`. The formula traversal works on their unchanged embedded codes. -/
def zeroVector (n : Nat) : List Nat :=
  encode (‘0’ : SyntacticTerm ℒₒᵣ) :: identityBounds n

def successorVector (n : Nat) : List Nat :=
  encode (‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1) ::
    (List.range n).map (fun i => NumericTermOperations.boundCode (i+1))

@[primrec] theorem zeroVector_primrec : Primrec zeroVector := by unfold zeroVector; primrec
@[primrec] theorem successorVector_primrec : Primrec successorVector := by unfold successorVector; primrec

theorem zeroVector_eq (n : Nat) : zeroVector n=List.ofFn (fun i => encode (atZero n i)) := by
  rw [List.ofFn_succ]
  simp only [zeroVector, atZero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Semiterm.encode_eq_toNat, Semiterm.toNat]
  congr 1
  unfold identityBounds
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

theorem successorVector_eq (n : Nat) :
    successorVector n=List.ofFn (fun i => encode (atSuccessor n i)) := by
  rw [List.ofFn_succ]
  simp only [successorVector, atSuccessor, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Semiterm.encode_eq_toNat, Semiterm.toNat]
  congr 1
  rw [← List.map_coe_finRange_eq_range, List.map_map, List.ofFn_eq_map]
  rfl

def inductionBodyCode (n e : Nat) : Nat :=
  node 4 [substCode (zeroVector n) e,
    node 4 [node 5 [node 4 [e, substCode (successorVector n) e]], node 5 [e]]]

def inductionCode (n e : Nat) : Nat := closeCode n (inductionBodyCode n e)

@[primrec] theorem inductionBodyCode_primrec : Primrec₂ inductionBodyCode := by
  unfold inductionBodyCode
  simp only [node, listCode]
  primrec
@[primrec] theorem inductionCode_primrec : Primrec₂ inductionCode := by unfold inductionCode; primrec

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

theorem inductionCode_encode {n : Nat} (A : Semisentenceᵢ ℒₒᵣ (n+1)) :
    inductionCode n (encode A)=encode (∀¹* boundedSuccInd A) := by
  rw [inductionCode, inductionBodyCode_encode, closeCode_encode]

open AnnotatedHeytingChecker NumericAnnotatedChecker

/-- The complete, fixed list of arithmetic base tags in the parser's order. -/
def baseTags : List BaseTag := [.eqRefl, .eqSymm, .eqTrans,
  .funcExt .zero, .funcExt .one, .funcExt .add, .funcExt .mul,
  .relExt .eq, .relExt .lt, .addZero, .addAssoc, .addComm, .addEqOfLt,
  .zeroLe, .zeroLtOne, .oneLeOfZeroLt, .addLtAdd, .mulZero, .mulOne,
  .mulAssoc, .mulComm, .mulLtMul, .distr, .ltIrrefl, .ltTrans, .ltTri]

def baseEntries : List Nat := baseTags.map fun b => encode (some (AxiomTag.formula (.base b)))
def baseEntry (q : Nat) : Nat := baseEntries.getD q 0

@[primrec] theorem baseEntry_primrec : Primrec baseEntry :=
  (Primrec.list_getD 0).comp (Primrec.const baseEntries) Primrec.id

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

/-- Parsed induction body expansion retains failure zero. -/
def inductionEntry (n a : Nat) : Nat :=
  let z := normalized (ζ := Empty) (n+1) a
  if z=0 then 0 else inductionCode n (z-1)+1

@[primrec] theorem inductionEntry_primrec : Primrec₂ inductionEntry := by
  have hn := primrec_normalized (ζ := Empty)
  unfold inductionEntry
  primrec

theorem inductionEntry_eq (n a : Nat) : inductionEntry n a=
    encode ((ofNat (ξ := Empty) (n+1) a).map (fun A => ∀¹* boundedSuccInd A)) := by
  cases ha : ofNat (ξ := Empty) (n+1) a with
  | none => simp [inductionEntry,normalized,ha]
  | some A =>
    simp [inductionEntry,normalized,ha]
    exact inductionCode_encode A

/-- Canonical decoded axiom formula plus one, or zero for every failed tag parse.
In particular, arbitrary induction scopes retain their existing Empty decoder. -/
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

@[primrec] theorem axiomEntry_primrec : Primrec axiomEntry := by
  unfold axiomEntry
  primrec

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

/-- Parsed tag expansion is unchanged after the checker embeds each sentence. -/
theorem axiomEntry_correct {q : Nat} {a : AxiomTag} (h : decodeAxiom q=some a) :
    axiomEntry q=encode (Rewriting.emb a.formula : Propositionᵢ ℒₒᵣ)+1 := by
  rw [axiomEntry_eq,h,formula_encode_emb]
  rfl

/-- List expansion retains the original axiom order and all multiplicities. -/
def axiomCodes (l : List Nat) : List Nat := l.map fun q => axiomEntry q-1
@[primrec] theorem axiomCodes_primrec : Primrec axiomCodes :=
  Primrec.list_map Primrec.id (Primrec.to₂
    ((Primrec.nat_sub.comp axiomEntry_primrec (Primrec.const 1)).comp Primrec.snd))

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
