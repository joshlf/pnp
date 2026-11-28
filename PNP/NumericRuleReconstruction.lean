import PNP.NumericCheckerComputability
import PNP.NumericFormulaOperations

/-! Numerical reconstruction of the original eighteen LJ rules. Contexts remain
lists, formulas are canonical numerical codes, and an empty head remains `none`.
No computation chooses a representative of a multiset. -/
namespace PNP.NumericRuleReconstruction
open FFL FFL.FirstOrder Encodable
open scoped FFL.FirstOrder
open NumericIntuitionisticSyntax NumericAnnotatedChecker NumericCheckerComputability
open NumericFormulaOperations AnnotatedLJChecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
attribute [local primrec] Primrec.nat_natToList

abbrev RawJudgment := List Nat × Option Nat
abbrev RawData := List RawJudgment × RawJudgment
abbrev CodedJudgment := Multiset Nat × Option Nat

def rawRep (j : RawJudgment) : CodedJudgment := ((j.1 : Multiset Nat),j.2)
def typedRep (j : Judgment ℒₒᵣ) : CodedJudgment := (j.1.map NumericIntuitionisticSyntax.toNat,j.2.map NumericIntuitionisticSyntax.toNat)
def Represents (j : RawJudgment) (k : Judgment ℒₒᵣ) : Prop := rawRep j=typedRep k

def dataRep (d : RawData) : List CodedJudgment × CodedJudgment :=
  (d.1.map rawRep,rawRep d.2)
def typedData (r : Rule ℒₒᵣ) : List CodedJudgment × CodedJudgment :=
  (r.premises.map typedRep,typedRep r.conclusion)

theorem typedRep_injective : Function.Injective typedRep := by
  intro a b h
  apply Prod.ext
  · exact Multiset.map_injective (show Function.Injective
      (NumericIntuitionisticSyntax.toNat : Propositionᵢ ℒₒᵣ → Nat) from Encodable.encode_injective) (congrArg Prod.fst h)
  · exact Option.map_injective Encodable.encode_injective (congrArg Prod.snd h)

/-- These defaults are used only underneath exact parser-success guards. -/
def normFormula (n q : Nat) : Nat := normalized (ζ := Nat) n q - 1
def normContext (q : Nat) : List Nat := (normalizedContext q).getD []
def normHead (q : Nat) : Option Nat := ((decodeHead q).map (Option.map NumericIntuitionisticSyntax.toNat)).getD none
def normTerm (q : Nat) : Nat := ((decode q : Option (SyntacticTerm ℒₒᵣ)).map encode).getD 0

@[primrec] theorem normFormula_primrec : Primrec₂ normFormula := by
  unfold normFormula
  have h := primrec_normalized (ζ := Nat)
  primrec
@[primrec] theorem normContext_primrec : Primrec normContext :=
  Primrec.option_getD.comp primrec_normalizedContext (Primrec.const [])
@[primrec] theorem normHead_primrec : Primrec normHead := by
  have he : Primrec (NumericIntuitionisticSyntax.toNat : Propositionᵢ ℒₒᵣ → Nat) := Primrec.encode
  exact Primrec.option_getD.comp
    ((Primrec.option_map₁ (Primrec.option_map₁ he)).comp primrec_decodeHead) (Primrec.const none)
@[primrec] theorem normTerm_primrec : Primrec normTerm := by unfold normTerm; primrec

theorem normFormula_eq {n q : Nat} {A : Semipropositionᵢ ℒₒᵣ n}
    (h : ofNat n q=some A) : normFormula n q=NumericIntuitionisticSyntax.toNat A := by
  simp [normFormula, normalized, h]
theorem normContext_eq {q : Nat} {Γ : LJ.Sequent ℒₒᵣ} (h : decodeContext q=some Γ) :
    (normContext q : Multiset Nat)=Γ.map NumericIntuitionisticSyntax.toNat := by
  rw [decodeContext_eq] at h
  cases hp : parseContext q with
  | none => simp [hp] at h
  | some l =>
    have he := Option.some.inj (by simpa [hp] using h)
    subst Γ
    simp [normContext, normalizedContext, hp]
theorem normHead_eq {q : Nat} {Ξ : LJ.Head ℒₒᵣ} (h : decodeHead q=some Ξ) :
    normHead q=Ξ.map NumericIntuitionisticSyntax.toNat := by simp [normHead,h]
theorem normTerm_eq {q : Nat} {t : SyntacticTerm ℒₒᵣ}
    (h : decode q=some t) : normTerm q=encode t := by simp [normTerm,h]

def judgmentEq (a b : RawJudgment) : Bool :=
  contextEq a.1 b.1 && decide (a.2=b.2)
@[primrec] theorem judgmentEq_primrec : Primrec₂ judgmentEq := by
  exact Primrec.and.comp
    (primrec_contextEq.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    ((Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).decide)

theorem judgmentEq_iff {a b : RawJudgment} {j k : Judgment ℒₒᵣ}
    (ha : Represents a j) (hb : Represents b k) : judgmentEq a b=true ↔ j=k := by
  have he : judgmentEq a b=true ↔ rawRep a=rawRep b := by
    simp [judgmentEq,contextEq_iff,rawRep,Prod.mk.injEq]
  rw [he,ha,hb]
  exact typedRep_injective.eq_iff

def normalizeJudgment (q : Nat) : Option RawJudgment :=
  if judgmentOk q then
    some (normContext ((Nat.natToList q).getD 0 0),normHead ((Nat.natToList q).getD 1 0))
  else none
@[primrec] theorem normalizeJudgment_primrec : Primrec normalizeJudgment := by
  unfold normalizeJudgment
  have hj := primrec_judgmentOk
  primrec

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

/-- Explicit numerical forms of the three rewriting operations used by LJ. -/
def shiftFormula (e : Nat) : Nat := shiftCode 0 1 e
def shiftContext (Γ : List Nat) : List Nat := Γ.map shiftFormula
def shiftHead (Ξ : Option Nat) : Option Nat := Ξ.map shiftFormula
def openFormula (e : Nat) : Nat := openCode 0 e
def substFormula (t e : Nat) : Nat := substCode [t] e

@[primrec] theorem shiftFormula_primrec : Primrec shiftFormula :=
  shiftCode_primrec.comp ((Primrec.const 0).pair ((Primrec.const 1).pair Primrec.id))
@[primrec] theorem shiftContext_primrec : Primrec shiftContext :=
  Primrec.list_map Primrec.id (shiftFormula_primrec.comp Primrec.snd).to₂
@[primrec] theorem shiftHead_primrec : Primrec shiftHead := Primrec.option_map₁ shiftFormula_primrec
@[primrec] theorem openFormula_primrec : Primrec openFormula := openCode_primrec.comp (Primrec.const 0) Primrec.id
@[primrec] theorem substFormula_primrec : Primrec₂ substFormula := by unfold substFormula; primrec

@[simp] theorem shiftFormula_encode (A : Propositionᵢ ℒₒᵣ) :
    shiftFormula (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (Rewriting.shift A) := by
  simpa [shiftFormula, Rewriting.shift, Rew.shift, Rew.rewriteMap, Rew.rewrite, Rew.map]
    using shiftCode_encode 1 A
@[simp] theorem openFormula_encode (A : Semipropositionᵢ ℒₒᵣ 1) :
    openFormula (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (Rewriting.free A) := openCode_encode A
@[simp] theorem substFormula_encode (t : SyntacticTerm ℒₒᵣ) (A : Semipropositionᵢ ℒₒᵣ 1) :
    substFormula (encode t) (NumericIntuitionisticSyntax.toNat A)=NumericIntuitionisticSyntax.toNat (A/[t]) := by
  simpa [substFormula] using substCode_encode ![t] A

theorem shiftContext_eq {q : Nat} {Γ : LJ.Sequent ℒₒᵣ} (h : decodeContext q=some Γ) :
    (shiftContext (normContext q) : Multiset Nat)=(Γ⁺).map NumericIntuitionisticSyntax.toNat := by
  change Multiset.map shiftFormula (normContext q : Multiset Nat)=_
  rw [normContext_eq h]
  simp only [Rewriting.shifts,Multiset.map_map]
  congr 1
  funext A
  exact shiftFormula_encode A

theorem shiftHead_eq {q : Nat} {Ξ : LJ.Head ℒₒᵣ} (h : decodeHead q=some Ξ) :
    shiftHead (normHead q)=Ξ.shift.map NumericIntuitionisticSyntax.toNat := by
  rw [normHead_eq h]
  simp [shiftHead,LJ.Head.shift,Option.map_map,Function.comp_def]

/-- Only successful original-rule parses may enter this assembler. -/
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

@[primrec] theorem body_primrec : Primrec₂ body := by
  unfold body
  repeat' first | apply Primrec.ite | primrec

def reconstruct (q : Nat) : Option RawData :=
  if ruleOk q then some (body (q-1).unpair.1 (fields (q-1))) else none

@[primrec] theorem reconstruct_primrec : Primrec reconstruct := by
  unfold reconstruct
  have hr := primrec_ruleOk
  primrec

theorem reconstruct_isSome (q : Nat) : (reconstruct q).isSome=(decodeRule q).isSome := by
  rw [←ruleOk_eq]
  cases h : ruleOk q <;> simp [reconstruct,h]

set_option linter.unusedSimpArgs false in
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

/-- All-raw correspondence, including malformed tags, fields and scopes. -/
theorem reconstruct_rep (q : Nat) :
    (reconstruct q).map dataRep=(decodeRule q).map typedData := by
  unfold reconstruct
  rw [ruleOk_eq]
  cases hd : decodeRule q with
  | none => simp
  | some r => simpa using body_rep q r hd

end PNP.NumericRuleReconstruction
