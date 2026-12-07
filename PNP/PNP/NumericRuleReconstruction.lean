import PNP.NumericCheckerComputability
import PNP.NumericFormulaOperations

/-!
# Primitive Recursive Reconstruction of All 18 LJ Sequent Rules

This module builds a primitive recursive numerical evaluator (`reconstruct`) that
takes a raw rule code `q : Nat`, validates its syntax via `ruleOk q`, and
computes the raw premise list and conclusion judgment (`RawData`) for each of
the 18 intuitionistic sequent calculus (`LJ`) rules of `PNP.AnnotatedLJChecker`.

## Representation Strategy

Because `LJ.Sequent ℒₒᵣ` is a `Multiset (Propositionᵢ ℒₒᵣ)`, a computable
validator cannot canonically select a list representative of an arbitrary
multiset. Instead, this module works on list-backed `RawJudgment := List Nat × Option Nat`
and proves exact agreement with typed `Judgment ℒₒᵣ` and `Rule ℒₒᵣ` in the
common multiset quotient `CodedJudgment := Multiset Nat × Option Nat`:
- `normalizeJudgment_rep`: raw judgment parsing agrees with `decodeJudgment`
  modulo `rawRep` / `typedRep`.
- `judgmentEq_iff`: primitive recursive multiset-aware equality `judgmentEq`
  decides typed judgment equality.
- `reconstruct_rep`: `reconstruct q` agrees with `decodeRule q` on premises and
  conclusion across all 18 rule tags and all malformed inputs.
-/
namespace PNP.NumericRuleReconstruction
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax NumericAnnotatedChecker NumericCheckerComputability
open NumericFormulaOperations AnnotatedLJChecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local primrec] Primrec.nat_natToList

/-- List-backed numerical representation `(contextCodes, optionalHeadCode)` of
an LJ sequent judgment. -/
abbrev RawJudgment := List Nat × Option Nat

/-- Numerical rule instance `(premises, conclusion)` in list-backed judgment
form. -/
abbrev RawData := List RawJudgment × RawJudgment

/-- Multiset-quotiented coded judgment `(contextMultiset, optionalHeadCode)`
used to equate list-backed numerical judgments with typed `Judgment ℒₒᵣ`. -/
abbrev CodedJudgment := Multiset Nat × Option Nat

/-- Quotients a list-backed `RawJudgment` into its `CodedJudgment` by coercing
the antecedent list to a `Multiset Nat`. -/
def rawRep (j : RawJudgment) : CodedJudgment := ((j.1 : Multiset Nat),j.2)

/-- Maps a typed `Judgment ℒₒᵣ` into `CodedJudgment` by encoding every
antecedent formula and optional succedent formula with `toNat`. -/
def typedRep (j : Judgment ℒₒᵣ) : CodedJudgment := (j.1.map NumericIntuitionisticSyntax.toNat,j.2.map NumericIntuitionisticSyntax.toNat)

/-- Relation stating that list-backed `RawJudgment` `j` represents typed
`Judgment` `k` (same antecedent multiset of codes and same coded succedent). -/
def Represents (j : RawJudgment) (k : Judgment ℒₒᵣ) : Prop := rawRep j=typedRep k

/-- Lifts `rawRep` to a rule's `(premises, conclusion)` pair. -/
def dataRep (d : RawData) : List CodedJudgment × CodedJudgment :=
  (d.1.map rawRep,rawRep d.2)

/-- Maps a typed `Rule ℒₒᵣ` to its `(premises, conclusion)` pair in
`CodedJudgment` form. -/
def typedData (r : Rule ℒₒᵣ) : List CodedJudgment × CodedJudgment :=
  (r.premises.map typedRep,typedRep r.conclusion)

/-- `typedRep` is injective, because `toNat` is injective on formulas. -/
theorem typedRep_injective : Function.Injective typedRep := by
  intro a b h
  apply Prod.ext
  · exact Multiset.map_injective (show Function.Injective
      (NumericIntuitionisticSyntax.toNat : Propositionᵢ ℒₒᵣ → Nat) from Encodable.encode_injective) (congrArg Prod.fst h)
  · exact Option.map_injective Encodable.encode_injective (congrArg Prod.snd h)

/-- Canonical formula code of `q` at scope `n` (returning `0` on parse failure;
called only under parser-success guards). -/
def normFormula (n q : Nat) : Nat := normalized (ζ := Nat) n q - 1

/-- Canonicalized list of antecedent formula codes parsed from `q` (defaulting
to `[]` on parse failure; called only under parser-success guards). -/
def normContext (q : Nat) : List Nat := (normalizedContext q).getD []

/-- Canonicalized optional succedent formula code parsed from `q` (defaulting
to `none` on parse failure; called only under parser-success guards). -/
def normHead (q : Nat) : Option Nat := ((decodeHead q).map (Option.map NumericIntuitionisticSyntax.toNat)).getD none

/-- Canonicalized code of a `SyntacticTerm ℒₒᵣ` parsed from `q` (defaulting to
`0` on parse failure; called only under parser-success guards). -/
def normTerm (q : Nat) : Nat := ((decode q : Option (SyntacticTerm ℒₒᵣ)).map encode).getD 0

/-- `normFormula` is primitive recursive. -/
@[primrec] theorem normFormula_primrec : Primrec₂ normFormula := by
  unfold normFormula
  have h := primrec_normalized (ζ := Nat)
  primrec

/-- `normContext` is primitive recursive. -/
@[primrec] theorem normContext_primrec : Primrec normContext :=
  Primrec.option_getD.comp primrec_normalizedContext (Primrec.const [])

/-- `normHead` is primitive recursive. -/
@[primrec] theorem normHead_primrec : Primrec normHead := by
  have he : Primrec (NumericIntuitionisticSyntax.toNat : Propositionᵢ ℒₒᵣ → Nat) := Primrec.encode
  exact Primrec.option_getD.comp
    ((Primrec.option_map₁ (Primrec.option_map₁ he)).comp primrec_decodeHead) (Primrec.const none)

/-- `normTerm` is primitive recursive. -/
@[primrec] theorem normTerm_primrec : Primrec normTerm := by unfold normTerm; primrec

/-- When `ofNat n q = some A`, `normFormula n q` equals `toNat A`. -/
theorem normFormula_eq {n q : Nat} {A : Semipropositionᵢ ℒₒᵣ n}
    (h : ofNat n q=some A) : normFormula n q=NumericIntuitionisticSyntax.toNat A := by
  simp [normFormula, normalized, h]

/-- When `decodeContext q = some Γ`, coercing `normContext q` to a multiset
equals `Γ.map toNat`. -/
theorem normContext_eq {q : Nat} {Γ : LJ.Sequent ℒₒᵣ} (h : decodeContext q=some Γ) :
    (normContext q : Multiset Nat)=Γ.map NumericIntuitionisticSyntax.toNat := by
  rw [decodeContext_eq] at h
  cases hp : parseContext q with
  | none => simp [hp] at h
  | some l =>
    have he := Option.some.inj (by simpa [hp] using h)
    subst Γ
    simp [normContext, normalizedContext, hp]

/-- When `decodeHead q = some Ξ`, `normHead q` equals `Ξ.map toNat`. -/
theorem normHead_eq {q : Nat} {Ξ : LJ.Head ℒₒᵣ} (h : decodeHead q=some Ξ) :
    normHead q=Ξ.map NumericIntuitionisticSyntax.toNat := by simp [normHead,h]

/-- When `decode q = some t`, `normTerm q` equals `encode t`. -/
theorem normTerm_eq {q : Nat} {t : SyntacticTerm ℒₒᵣ}
    (h : decode q=some t) : normTerm q=encode t := by simp [normTerm,h]

/-- Decides equality of two `RawJudgment`s up to antecedent multiset equality
(`contextEq`) and exact succedent equality. -/
def judgmentEq (a b : RawJudgment) : Bool :=
  contextEq a.1 b.1 && decide (a.2=b.2)

/-- `judgmentEq` is primitive recursive. -/
@[primrec] theorem judgmentEq_primrec : Primrec₂ judgmentEq := by
  exact Primrec.and.comp
    (primrec_contextEq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide)

/-- For raw judgments representing typed judgments `j` and `k`,
`judgmentEq a b = true` holds iff `j = k`. -/
theorem judgmentEq_iff {a b : RawJudgment} {j k : Judgment ℒₒᵣ}
    (ha : Represents a j) (hb : Represents b k) : judgmentEq a b=true ↔ j=k := by
  have he : judgmentEq a b=true ↔ rawRep a=rawRep b := by
    simp [judgmentEq,contextEq_iff,rawRep,Prod.mk.injEq]
  rw [he,ha,hb]
  exact typedRep_injective.eq_iff

/-- Parses a raw judgment code `q` into a canonicalized `Option RawJudgment`,
returning `none` whenever `judgmentOk q` is false. -/
def normalizeJudgment (q : Nat) : Option RawJudgment :=
  if judgmentOk q then
    some (normContext ((Nat.natToList q).getD 0 0),normHead ((Nat.natToList q).getD 1 0))
  else none

/-- `normalizeJudgment` is primitive recursive. -/
@[primrec] theorem normalizeJudgment_primrec : Primrec normalizeJudgment := by
  unfold normalizeJudgment
  have hj := primrec_judgmentOk
  primrec

/-- `normalizeJudgment q` matches `decodeJudgment q` on every raw code `q`
after mapping into `CodedJudgment`. -/
theorem normalizeJudgment_rep (q : Nat) :
    (normalizeJudgment q).map rawRep=(decodeJudgment q).map typedRep := by
  unfold normalizeJudgment
  rw [judgmentOk_eq]
  unfold decodeJudgment
  generalize hl : Nat.natToList q=l
  rcases l with _|⟨a,l⟩
  · rfl
  rcases l with _|⟨b,l⟩
  · rfl
  rcases l with _|⟨c,l⟩
  · cases ha : decodeContext a <;> cases hb : decodeHead b <;> simp [ha,hb]
    simp [rawRep,typedRep,normContext_eq ha,normHead_eq hb]
  · rfl

/-- Increments every free variable in closed-scope formula code `e` by `1`
(`Rewriting.shift`). -/
def shiftFormula (e : Nat) : Nat := shiftCode 0 1 e

/-- Shifts every formula code in antecedent list `Γ` by `1` (`Γ⁺`). -/
def shiftContext (Γ : List Nat) : List Nat := Γ.map shiftFormula

/-- Shifts the optional succedent formula code `Ξ` by `1` (`Ξ.shift`). -/
def shiftHead (Ξ : Option Nat) : Option Nat := Ξ.map shiftFormula

/-- Opens bound variable `#0` to fresh free variable `&0` and shifts existing
free variables by `1` (`Rewriting.free` at scope `1`). -/
def openFormula (e : Nat) : Nat := openCode 0 e

/-- Substitutes term code `t` for bound variable `#0` in formula code `e`
(`A/[t]`). -/
def substFormula (t e : Nat) : Nat := substCode [t] e

/-- `shiftFormula` is primitive recursive. -/
@[primrec] theorem shiftFormula_primrec : Primrec shiftFormula :=
  shiftCode_primrec.comp ((Primrec.const 0).pair ((Primrec.const 1).pair Primrec.id))

/-- `shiftContext` is primitive recursive. -/
@[primrec] theorem shiftContext_primrec : Primrec shiftContext :=
  Primrec.list_map Primrec.id (shiftFormula_primrec.comp Primrec.snd).to₂

/-- `shiftHead` is primitive recursive. -/
@[primrec] theorem shiftHead_primrec : Primrec shiftHead := Primrec.option_map₁ shiftFormula_primrec

/-- `openFormula` is primitive recursive. -/
@[primrec] theorem openFormula_primrec : Primrec openFormula := openCode_primrec.comp (Primrec.const 0) Primrec.id

/-- `substFormula` is primitive recursive. -/
@[primrec] theorem substFormula_primrec : Primrec₂ substFormula := by unfold substFormula; primrec

/-- `shiftFormula` commutes with `toNat` for `Rewriting.shift`. -/
@[simp] theorem shiftFormula_encode (A : Propositionᵢ ℒₒᵣ) :
    shiftFormula (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (Rewriting.shift A) := by
  simpa [shiftFormula, Rewriting.shift, Rew.shift, Rew.rewriteMap, Rew.rewrite, Rew.map]
    using shiftCode_encode 1 A

/-- `openFormula` commutes with `toNat` for `Rewriting.free`. -/
@[simp] theorem openFormula_encode (A : Semipropositionᵢ ℒₒᵣ 1) :
    openFormula (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (Rewriting.free A) := openCode_encode A

/-- `substFormula` commutes with `toNat` for single-variable substitution
`A/[t]`. -/
@[simp] theorem substFormula_encode (t : SyntacticTerm ℒₒᵣ) (A : Semipropositionᵢ ℒₒᵣ 1) :
    substFormula (encode t) (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (A/[t]) := by
  simpa [substFormula] using substCode_encode ![t] A

/-- Shifting `normContext q` produces the coded multiset of `Γ⁺` whenever
`decodeContext q = some Γ`. -/
theorem shiftContext_eq {q : Nat} {Γ : LJ.Sequent ℒₒᵣ} (h : decodeContext q=some Γ) :
    (shiftContext (normContext q) : Multiset Nat)=(Γ⁺).map NumericIntuitionisticSyntax.toNat := by
  change Multiset.map shiftFormula (normContext q : Multiset Nat)=_
  rw [normContext_eq h]
  simp only [Rewriting.shifts,Multiset.map_map]
  congr 1
  funext A
  exact shiftFormula_encode A

/-- Shifting `normHead q` produces `Ξ.shift.map toNat` whenever
`decodeHead q = some Ξ`. -/
theorem shiftHead_eq {q : Nat} {Ξ : LJ.Head ℒₒᵣ} (h : decodeHead q=some Ξ) :
    shiftHead (normHead q)=Ξ.shift.map NumericIntuitionisticSyntax.toNat := by
  rw [normHead_eq h]
  simp [shiftHead,LJ.Head.shift,Option.map_map,Function.comp_def]

/-- Assembles the list-backed `(premises, conclusion)` pair for LJ rule tag
`0..17` from its decoded field list `l`. Intended to be called only after
`ruleOk` has verified tag, arity, and subcomponent parsing. -/
def body (tag : Nat) (l : List Nat) : RawData :=
  let a := l.getD 0 0
  let b := l.getD 1 0
  let c := l.getD 2 0
  let d := l.getD 3 0
  let e := l.getD 4 0
  if tag=0 then ([],([normFormula 0 a],some (normFormula 0 a))) else
  if tag=1 then
    ([(normContext a,some (normFormula 0 c)),(normContext b++[normFormula 0 c],normHead d)],
      (normContext a++normContext b,normHead d)) else
  if tag=2 then
    ([(normContext a++[normFormula 0 b,normFormula 0 b],normHead c)],
      (normContext a++[normFormula 0 b],normHead c)) else
  if tag=3 then ([(normContext a,normHead c)],(normContext a++[normFormula 0 b],normHead c)) else
  if tag=4 then ([(normContext a,none)],(normContext a,some (normFormula 0 b))) else
  if tag=5 then ([],([],some (node 4 [node 0 [],node 0 []]))) else
  if tag=6 then ([],([node 0 []],none)) else
  if tag=7 then ([(normContext a++[normFormula 0 b],some (normFormula 0 c))],
    (normContext a,some (node 4 [normFormula 0 b,normFormula 0 c]))) else
  if tag=8 then
    ([(normContext a,some (normFormula 0 c)),(normContext b++[normFormula 0 d],normHead e)],
      (normContext a++normContext b++[node 4 [normFormula 0 c,normFormula 0 d]],normHead e)) else
  if tag=9 then ([(normContext a,some (normFormula 0 b)),(normContext a,some (normFormula 0 c))],
    (normContext a,some (node 2 [normFormula 0 b,normFormula 0 c]))) else
  if tag=10 then ([(normContext a++[normFormula 0 b,normFormula 0 c],normHead d)],
    (normContext a++[node 2 [normFormula 0 b,normFormula 0 c]],normHead d)) else
  if tag=11 then ([(normContext a,some (normFormula 0 b))],
    (normContext a,some (node 3 [normFormula 0 b,normFormula 0 c]))) else
  if tag=12 then ([(normContext a,some (normFormula 0 c))],
    (normContext a,some (node 3 [normFormula 0 b,normFormula 0 c]))) else
  if tag=13 then ([(normContext a++[normFormula 0 b],normHead d),(normContext a++[normFormula 0 c],normHead d)],
    (normContext a++[node 3 [normFormula 0 b,normFormula 0 c]],normHead d)) else
  if tag=14 then ([(shiftContext (normContext a),some (openFormula (normFormula 1 b)))],
    (normContext a,some (node 5 [normFormula 1 b]))) else
  if tag=15 then ([(normContext a++[substFormula (normTerm c) (normFormula 1 b)],normHead d)],
    (normContext a++[node 5 [normFormula 1 b]],normHead d)) else
  if tag=16 then ([(normContext a,some (substFormula (normTerm c) (normFormula 1 b)))],
    (normContext a,some (node 6 [normFormula 1 b]))) else
  if tag=17 then ([(shiftContext (normContext a)++[openFormula (normFormula 1 b)],shiftHead (normHead c))],
    (normContext a++[node 6 [normFormula 1 b]],normHead c)) else ([],([],none))

/-- `body` is primitive recursive in rule tag and field list. -/
@[primrec] theorem body_primrec : Primrec₂ body := by
  unfold body
  repeat' first | apply Primrec.ite | primrec

/-- Guarded numerical rule reconstructor: validates `q` with `ruleOk q` and
returns `some (body tag fields)` on success or `none` on malformed input. -/
def reconstruct (q : Nat) : Option RawData :=
  if ruleOk q then some (body (q-1).unpair.1 (fields (q-1))) else none

/-- `reconstruct` is primitive recursive. -/
@[primrec] theorem reconstruct_primrec : Primrec reconstruct := by
  unfold reconstruct
  have hr := primrec_ruleOk
  primrec

/-- `reconstruct q` succeeds if and only if `decodeRule q` succeeds. -/
theorem reconstruct_isSome (q : Nat) : (reconstruct q).isSome=(decodeRule q).isSome := by
  rw [←ruleOk_eq]
  cases h : ruleOk q <;> simp [reconstruct,h]

set_option linter.unusedSimpArgs false in
/-- Whenever `decodeRule q = some r`, the numerical premises and conclusion
assembled by `body` agree with `typedData r` after multiset quotienting. -/
theorem body_rep (q : Nat) (r : Rule ℒₒᵣ) (h : decodeRule q=some r) :
    dataRep (body (q-1).unpair.1 (fields (q-1)))=typedData r := by
  unfold decodeRule at h
  split at h
  next => simp at h
  next =>
    split at h
    next ht hl =>
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normFormula_eq hA]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normContext_eq hD, normFormula_eq hA, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA]
    next ht hl =>
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat]
    next ht hl =>
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨D, hD, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normContext_eq hD, normFormula_eq hA, normFormula_eq hB, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨B, hB, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normFormula_eq hB, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, shiftContext_eq hG]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normTerm_eq hT, normHead_eq hH]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨T, hT, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normTerm_eq hT]
    next ht hl =>
      obtain ⟨G, hG, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨A, hA, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨H, hH, h⟩ := Option.bind_eq_some_iff.mp h
      cases Option.some.inj h
      simp [←Multiset.coe_add, ←Multiset.cons_coe, add_assoc, body, ht, hl, dataRep, rawRep, typedData, typedRep, Rule.premises, Rule.conclusion, NumericIntuitionisticSyntax.toNat, normContext_eq hG, normFormula_eq hA, normHead_eq hH, shiftContext_eq hG, shiftHead, LJ.Head.shift, Option.map_map, Function.comp_def]
    next => simp at h

/-- Complete raw-code correspondence across all 18 rules and malformed inputs:
`(reconstruct q).map dataRep = (decodeRule q).map typedData`. -/
theorem reconstruct_rep (q : Nat) :
    (reconstruct q).map dataRep=(decodeRule q).map typedData := by
  unfold reconstruct
  rw [ruleOk_eq]
  cases hd : decodeRule q with
  | none => simp
  | some r => simpa using body_rep q r hd

end PNP.NumericRuleReconstruction
