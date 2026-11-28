import PNP.NumericAnnotatedChecker
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.IntervalCases

/-! Numerical context operations and parser support for the existing annotated
checker. Full validation, using these parser and context operations together
with numerical rewriting and axiom expansion, is proved PR in `NumericValidation`. -/
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace PNP.NumericCheckerComputability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.NumericIntuitionisticSyntax PNP.NumericAnnotatedChecker
attribute [local primrec] Primrec.nat_natToList

/-- Parsed contexts retain their original list representation; no multiset
representative is selected by this computation. -/
def parseContext (q : Nat) : Option (List (Propositionᵢ ℒₒᵣ)) :=
  parseList (ofNat (ξ := Nat) 0) (Nat.natToList q)

theorem primrec_parseContext : Primrec parseContext :=
  (primrec_parseList (primrec_ofNat 0)).comp Primrec.nat_natToList

theorem decodeContext_eq (q : Nat) :
    decodeContext q = (parseContext q).map (fun l : List (Propositionᵢ ℒₒᵣ) => (l : Multiset (Propositionᵢ ℒₒᵣ))) := by
  unfold decodeContext parseContext
  cases parseList (ofNat (ξ := Nat) 0) (Nat.natToList q) <;> rfl

/-- Count by a primitive recursive list fold. -/
def occurrences (a : Nat) (l : List Nat) : Nat :=
  l.foldr (fun b n => if a=b then n+1 else n) 0

@[primrec] theorem primrec_occurrences : Primrec₂ occurrences :=
  Primrec.list_foldr (β := Nat) (σ := Nat)
    (f := fun al : Nat × List Nat => al.2) (g := fun _ => 0)
    (h := fun al (bn : Nat × Nat) => if al.1=bn.1 then bn.2+1 else bn.2)
    Primrec.snd (Primrec.const _) (by primrec)

theorem occurrences_eq_count (a : Nat) (l : List Nat) : occurrences a l=l.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      change (if a=b then occurrences a l+1 else occurrences a l) = _
      rw [ih]
      by_cases h : a=b
      · subst b; simp
      · simp [h, Ne.symm h]

/-- Equality of contexts uses multiplicity, so it respects exchange while
preserving contraction multiplicity. -/
def contextEq (l r : List Nat) : Bool :=
  (l++r).foldr (fun a b => decide (occurrences a l=occurrences a r) && b) true

@[primrec] theorem primrec_contextEq : Primrec₂ contextEq :=
  Primrec.list_foldr (β := Nat) (σ := Bool)
    (f := fun lr : List Nat × List Nat => lr.1++lr.2) (g := fun _ => true)
    (h := fun lr (ab : Nat × Bool) =>
      decide (occurrences ab.1 lr.1=occurrences ab.1 lr.2) && ab.2)
    (by primrec) (Primrec.const _) (Primrec.to₂ (Primrec.and.comp
      ((Primrec.eq.comp (primrec_occurrences.comp (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp Primrec.fst))
        (primrec_occurrences.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).decide)
      (Primrec.snd.comp Primrec.snd)))

private theorem fold_and_iff (f : Nat → Bool) (l : List Nat) :
    l.foldr (fun a b => f a && b) true = true ↔ ∀ a∈l, f a=true := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem contextEq_iff (l r : List Nat) :
    contextEq l r=true ↔ (l : Multiset Nat)=(r : Multiset Nat) := by
  rw [contextEq, fold_and_iff, Multiset.ext]
  simp only [decide_eq_true_eq, occurrences_eq_count, Multiset.coe_count]
  constructor
  · intro h a
    by_cases ha : a∈l++r
    · exact h a ha
    · have hl : a∉l := fun h' => ha (List.mem_append_left r h')
      have hr : a∉r := fun h' => ha (List.mem_append_right l h')
      simp [List.count_eq_zero.mpr hl, List.count_eq_zero.mpr hr]
  · intro h a _
    exact h a

/-- A context decoder followed by canonical formula coding is primitive
recursive, and rejects every failed formula parse. -/
def normalizedContext (q : Nat) : Option (List Nat) :=
  (parseContext q).map (List.map toNat)

theorem primrec_normalizedContext : Primrec normalizedContext := by
  unfold normalizedContext
  exact Primrec.option_map₁ (Primrec.list_map Primrec.id (Primrec.to₂ (Primrec.encode.comp Primrec.snd))) |>.comp primrec_parseContext

/-- Comparison on raw context codes has a separate failure result: two
malformed contexts do not compare equal. -/
def rawContextEq (q r : Nat) : Bool :=
  match normalizedContext q, normalizedContext r with
  | some l, some k => contextEq l k
  | _, _ => false

theorem primrec_rawContextEq : Primrec₂ rawContextEq := by
  have h : Primrec fun qr : Nat × Nat =>
      (Option.casesOn (normalizedContext qr.1) false (fun l =>
        Option.casesOn (normalizedContext qr.2) false (contextEq l)) : Bool) :=
    Primrec.option_casesOn (primrec_normalizedContext.comp Primrec.fst) (Primrec.const false)
      (Primrec.to₂ (Primrec.option_casesOn
        (primrec_normalizedContext.comp (Primrec.snd.comp Primrec.fst)) (Primrec.const false)
        (Primrec.to₂ (primrec_contextEq.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))))
  exact h.of_eq (fun qr => by
    unfold rawContextEq
    cases normalizedContext qr.1 <;> cases normalizedContext qr.2 <;> rfl)

theorem rawContextEq_iff (q r : Nat) : rawContextEq q r=true ↔
    ∃ Γ, decodeContext q=some Γ ∧ decodeContext r=some Γ := by
  unfold rawContextEq normalizedContext
  rw [decodeContext_eq, decodeContext_eq]
  cases hq : parseContext q with
  | none => simp
  | some l =>
    cases hr : parseContext r with
    | none => simp
    | some k =>
      simp only [Option.map_some, contextEq_iff, Option.some.injEq, exists_eq_left']
      change (Multiset.map NumericIntuitionisticSyntax.toNat (l : Multiset (Propositionᵢ ℒₒᵣ)) = Multiset.map NumericIntuitionisticSyntax.toNat (k : Multiset (Propositionᵢ ℒₒᵣ))) ↔ _
      exact (Multiset.map_injective (show Function.Injective
        (NumericIntuitionisticSyntax.toNat : Propositionᵢ ℒₒᵣ → Nat) from Encodable.encode_injective)).eq_iff.trans eq_comm

/-- Parser-success tests expose no proof object and preserve every rejection. -/
def formulaOk (n e : Nat) : Bool := wellformed (ζ := Nat) n e
@[primrec] theorem primrec_formulaOk : Primrec₂ formulaOk := primrec_wellformed
@[simp] theorem formulaOk_eq (n e : Nat) : formulaOk n e=(ofNat (ξ := Nat) n e).isSome := by
  unfold formulaOk wellformed normalized
  cases ofNat (ξ := Nat) n e <;> simp

def contextOk (q : Nat) : Bool := (parseContext q).isSome
@[primrec] theorem primrec_contextOk : Primrec contextOk :=
  Primrec.option_isSome.comp primrec_parseContext
@[simp] theorem contextOk_eq (q : Nat) : contextOk q=(decodeContext q).isSome := by
  rw [decodeContext_eq]
  simp [contextOk]

@[local primrec] theorem primrec_contextOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => contextOk (f a)) := primrec_contextOk.comp hf

def headOk (q : Nat) : Bool := (decodeHead q).isSome
@[primrec] theorem primrec_headOk : Primrec headOk :=
  Primrec.option_isSome.comp primrec_decodeHead

@[local primrec] theorem primrec_headOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => headOk (f a)) := primrec_headOk.comp hf

def termOk (q : Nat) : Bool := (decode q : Option (SyntacticTerm ℒₒᵣ)).isSome
@[primrec] theorem primrec_termOk : Primrec termOk := Primrec.option_isSome.comp Primrec.decode

private theorem isSome_bind₁ {α β : Type*} (x : Option α) (f : α → β) :
    (x.bind fun a => some (f a)).isSome=x.isSome := by cases x <;> rfl
private theorem isSome_bind₂ {α β γ : Type*} (x : Option α) (y : Option β) (f : α → β → γ) :
    (x.bind fun a => y.bind fun b => some (f a b)).isSome= (x.isSome && y.isSome) := by
  cases x <;> cases y <;> rfl
private theorem isSome_bind₃ {α β γ δ : Type*} (x : Option α) (y : Option β) (z : Option γ) (f : α → β → γ → δ) :
    (x.bind fun a => y.bind fun b => z.bind fun c => some (f a b c)).isSome=
      ((x.isSome && y.isSome) && z.isSome) := by cases x <;> cases y <;> cases z <;> rfl
private theorem isSome_bind₄ {α β γ δ ε : Type*} (w : Option α) (x : Option β) (y : Option γ) (z : Option δ) (f : α → β → γ → δ → ε) :
    (w.bind fun a => x.bind fun b => y.bind fun c => z.bind fun d => some (f a b c d)).isSome=
      (((w.isSome && x.isSome) && y.isSome) && z.isSome) := by cases w <;> cases x <;> cases y <;> cases z <;> rfl
private theorem isSome_bind₅ {α β γ δ ε ζ : Type*} (v : Option α) (w : Option β) (x : Option γ) (y : Option δ) (z : Option ε) (f : α → β → γ → δ → ε → ζ) :
    (v.bind fun a => w.bind fun b => x.bind fun c => y.bind fun d => z.bind fun e => some (f a b c d e)).isSome=
      ((((v.isSome && w.isSome) && x.isSome) && y.isSome) && z.isSome) := by
  cases v <;> cases w <;> cases x <;> cases y <;> cases z <;> rfl

/-- Exact finite field/scope conditions for all eighteen existing LJ rules. -/
def ruleOk (q : Nat) : Bool :=
  let t := (q-1).unpair.1
  let l := fields (q-1)
  let a := l.getD 0 0
  let b := l.getD 1 0
  let c := l.getD 2 0
  let d := l.getD 3 0
  let e := l.getD 4 0
  if q=0 then false else
    if t=0 then decide (l.length=1 ∧ formulaOk 0 a=true) else
    if t=1 then decide (l.length=4 ∧ contextOk a=true ∧ contextOk b=true ∧ formulaOk 0 c=true ∧ headOk d=true) else
    if t=2 ∨ t=3 then decide (l.length=3 ∧ contextOk a=true ∧ formulaOk 0 b=true ∧ headOk c=true) else
    if t=4 then decide (l.length=2 ∧ contextOk a=true ∧ formulaOk 0 b=true) else
    if t=5 ∨ t=6 then decide (l.length=0) else
    if t=7 ∨ t=9 ∨ t=11 ∨ t=12 then decide (l.length=3 ∧ contextOk a=true ∧ formulaOk 0 b=true ∧ formulaOk 0 c=true) else
    if t=8 then decide (l.length=5 ∧ contextOk a=true ∧ contextOk b=true ∧ formulaOk 0 c=true ∧ formulaOk 0 d=true ∧ headOk e=true) else
    if t=10 ∨ t=13 then decide (l.length=4 ∧ contextOk a=true ∧ formulaOk 0 b=true ∧ formulaOk 0 c=true ∧ headOk d=true) else
    if t=14 then decide (l.length=2 ∧ contextOk a=true ∧ formulaOk 1 b=true) else
    if t=15 then decide (l.length=4 ∧ contextOk a=true ∧ formulaOk 1 b=true ∧ termOk c=true ∧ headOk d=true) else
    if t=16 then decide (l.length=3 ∧ contextOk a=true ∧ formulaOk 1 b=true ∧ termOk c=true) else
    if t=17 then decide (l.length=3 ∧ contextOk a=true ∧ formulaOk 1 b=true ∧ headOk c=true) else
    false

@[primrec] theorem primrec_ruleOk : Primrec ruleOk := by
  unfold ruleOk
  repeat' first | apply Primrec.ite | exact Primrec.const _ | primrec

@[local primrec] theorem primrec_ruleOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => ruleOk (f a)) := primrec_ruleOk.comp hf


/-- The numerical test agrees with the existing typed parser on every raw code,
including malformed tags, fields, and scopes. -/
theorem ruleOk_eq (q : Nat) : ruleOk q=(decodeRule q).isSome := by
  cases q with
  | zero => simp [ruleOk, decodeRule]
  | succ q =>
    simp only [ruleOk, decodeRule, Nat.add_sub_cancel, Nat.add_one_ne_zero,
      ite_false]
    generalize ht : q.unpair.1=t
    generalize hl : fields q=l
    by_cases htag : t<18
    · interval_cases t
      all_goals
        rcases l with _ | ⟨a,l⟩
        · simp [headOk, termOk]
        rcases l with _ | ⟨b,l⟩
        · simp [headOk, termOk, isSome_bind₁]
        rcases l with _ | ⟨c,l⟩
        · simp [headOk, termOk, isSome_bind₂]
        rcases l with _ | ⟨d,l⟩
        · simp [headOk, termOk, isSome_bind₃, Bool.and_assoc]
        rcases l with _ | ⟨e,l⟩
        · simp [headOk, termOk, isSome_bind₄, Bool.and_assoc]
        rcases l with _ | ⟨f,l⟩
        · simp [headOk, termOk, isSome_bind₅, Bool.and_assoc]
        · simp [headOk, termOk]
    · have ht' : ∃ k, t=k+18 := by exact ⟨t-18, by omega⟩
      obtain ⟨k,rfl⟩ := ht'
      simp


def judgmentOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=2 ∧ contextOk (l.getD 0 0)=true ∧ headOk (l.getD 1 0)=true)
@[primrec] theorem primrec_judgmentOk : Primrec judgmentOk := by unfold judgmentOk; apply PrimrecPred.decide; primrec

@[local primrec] theorem primrec_judgmentOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => judgmentOk (f a)) := primrec_judgmentOk.comp hf

theorem judgmentOk_eq (q : Nat) : judgmentOk q=(decodeJudgment q).isSome := by
  unfold judgmentOk decodeJudgment
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩ <;> simp [headOk, isSome_bind₂]

def nodeOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=3 ∧ judgmentOk (l.getD 0 0)=true ∧ ruleOk (l.getD 1 0)=true)
@[primrec] theorem primrec_nodeOk : Primrec nodeOk := by unfold nodeOk; apply PrimrecPred.decide; primrec

theorem nodeOk_eq (q : Nat) : nodeOk q=(decodeNode q).isSome := by
  unfold nodeOk decodeNode
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩
  · simp
  rcases l with _ | ⟨d,l⟩ <;> simp [judgmentOk_eq, ruleOk_eq, isSome_bind₂]

def sentenceOk (n e : Nat) : Bool := wellformed (ζ := Empty) n e
@[primrec] theorem primrec_sentenceOk : Primrec₂ sentenceOk := primrec_wellformed
@[simp] theorem sentenceOk_eq (n e : Nat) : sentenceOk n e=(ofNat (ξ := Empty) n e).isSome := by
  unfold sentenceOk wellformed normalized
  cases ofNat (ξ := Empty) n e <;> simp

def baseOk (q : Nat) : Bool := decide (q<26)
@[primrec] theorem primrec_baseOk : Primrec baseOk := by unfold baseOk; apply PrimrecPred.decide; primrec

theorem baseOk_eq (q : Nat) : baseOk q=(decodeBase q).isSome := by
  by_cases h : q<26
  · interval_cases q <;> rfl
  · obtain ⟨k,rfl⟩ : ∃k,q=k+26 := ⟨q-26,by omega⟩
    simp [baseOk,decodeBase]

def axiomOk (q : Nat) : Bool :=
  let t := (q-1).unpair.1
  let l := fields (q-1)
  if q=0 then false else
    if t=0 then decide (l.length=1 ∧ baseOk (l.getD 0 0)=true) else
    if t=1 then decide (l.length=2 ∧ sentenceOk (l.getD 0 0+1) (l.getD 1 0)=true) else false
@[primrec] theorem primrec_axiomOk : Primrec axiomOk := by
  unfold axiomOk
  repeat' first | apply Primrec.ite | exact Primrec.const _ | apply PrimrecPred.decide | primrec

theorem axiomOk_eq (q : Nat) : axiomOk q=(decodeAxiom q).isSome := by
  cases q with
  | zero => simp [axiomOk,decodeAxiom]
  | succ q =>
    simp only [axiomOk,decodeAxiom,Nat.add_sub_cancel,Nat.add_one_ne_zero,ite_false]
    generalize q.unpair.1=t
    generalize fields q=l
    rcases t with _ | ⟨_ | t⟩
    · rcases l with _ | ⟨a,l⟩
      · simp
      rcases l with _ | ⟨b,l⟩ <;> simp [baseOk_eq]
    · rcases l with _ | ⟨a,l⟩
      · simp
      rcases l with _ | ⟨b,l⟩
      · simp
      rcases l with _ | ⟨c,l⟩ <;> simp
    · simp

/-- Finite conjunction over parser results, without constructing typed rules. -/
def allOk (f : Nat → Bool) (l : List Nat) : Bool :=
  l.foldr (fun q b => f q && b) true

theorem primrec_allOk {f : Nat → Bool} (hf : Primrec f) : Primrec (allOk f) :=
  Primrec.list_foldr (β := Nat) (σ := Bool) Primrec.id (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))

@[local primrec] theorem primrec_allOk_comp {α : Type*} [Primcodable α]
    {f : Nat → Bool} {l : α → List Nat} (hf : Primrec f) (hl : Primrec l) :
    Primrec (fun a => allOk f (l a)) := (primrec_allOk hf).comp hl

theorem allOk_parseList {α : Type*} (f : Nat → Option α) (l : List Nat) :
    allOk (fun q => (f q).isSome) l=(parseList f l).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [allOk,List.foldr_cons] at *
    rw [ih]
    cases ha : f a <;> cases hl : parseList f l <;> simp [parseList, ha, hl]

def certificateOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=5 ∧ l.getD 0 0<2 ∧
    (decode (l.getD 1 0) : Option (ArithmeticSemisentence 1)).isSome=true ∧
    allOk axiomOk (Nat.natToList (l.getD 2 0))=true ∧
    allOk nodeOk (Nat.natToList (l.getD 3 0))=true)

@[primrec] theorem primrec_certificateOk : Primrec certificateOk := by
  have ha := primrec_allOk primrec_axiomOk
  have hn := primrec_allOk primrec_nodeOk
  have hm : Primrec fun q : Nat => (decode q : Option (ArithmeticSemisentence 1)).isSome :=
    Primrec.option_isSome.comp Primrec.decode
  unfold certificateOk
  apply PrimrecPred.decide
  primrec

private theorem modeOk_eq (m : Nat) : decide (m<2)=(decodeMode m).isSome := by
  rcases m with _ | ⟨_ | m⟩ <;> simp [decodeMode]

theorem certificateOk_eq (q : Nat) : certificateOk q=(decodeCertificate q).isSome := by
  unfold certificateOk decodeCertificate
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩
  · simp
  rcases l with _ | ⟨d,l⟩
  · simp
  rcases l with _ | ⟨e,l⟩
  · simp
  rcases l with _ | ⟨f,l⟩
  · have ha : axiomOk=(fun q => (decodeAxiom q).isSome) := funext axiomOk_eq
    have hn : nodeOk=(fun q => (decodeNode q).isSome) := funext nodeOk_eq
    simp [ha,hn,allOk_parseList,isSome_bind₄,←modeOk_eq,Bool.and_assoc]
  · simp

/-- The classical matrix decoder's canonical numerical result. -/
def parsedMatrixCode (a : Nat) : Nat :=
  ((decode a : Option (ArithmeticSemisentence 1)).map encode).getD 0
@[primrec] theorem primrec_parsedMatrixCode : Primrec parsedMatrixCode := by
  unfold parsedMatrixCode
  primrec

@[local primrec] theorem primrec_parsedMatrixCode_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => parsedMatrixCode (f a)) := primrec_parsedMatrixCode.comp hf

/-- Header projection still rejects the entire malformed certificate, matching
`matrixCode`; it is not merely an unchecked access to the second field. -/
def matrixCodeRaw (q : Nat) : Nat :=
  if certificateOk q then parsedMatrixCode ((Nat.natToList q).getD 1 0) else 0
@[primrec] theorem primrec_matrixCodeRaw : Primrec matrixCodeRaw := by
  unfold matrixCodeRaw
  primrec

def modeRaw (q : Nat) : Nat :=
  if certificateOk q then (Nat.natToList q).getD 0 0 else 0
@[primrec] theorem primrec_modeRaw : Primrec modeRaw := by
  unfold modeRaw
  primrec

theorem matrixCodeRaw_eq (q : Nat) : matrixCodeRaw q=matrixCode q := by
  unfold matrixCodeRaw matrixCode
  rw [certificateOk_eq]
  unfold decodeCertificate
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩
  · simp
  rcases l with _ | ⟨d,l⟩
  · simp
  rcases l with _ | ⟨e,l⟩
  · simp
  rcases l with _ | ⟨f,l⟩
  · cases hm : decodeMode a <;>
      cases hb : (decode b : Option (ArithmeticSemisentence 1)) <;>
      cases hc : parseList decodeAxiom (Nat.natToList c) <;>
      cases hd : parseList decodeNode (Nat.natToList d) <;>
      simp [hm,hb,hc,hd,parsedMatrixCode]
  · simp

theorem modeRaw_eq (q : Nat) : modeRaw q=mode q := by
  unfold modeRaw mode
  rw [certificateOk_eq]
  unfold decodeCertificate
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩
  · simp
  rcases l with _ | ⟨d,l⟩
  · simp
  rcases l with _ | ⟨e,l⟩
  · simp
  rcases l with _ | ⟨f,l⟩
  · rcases a with _ | ⟨_ | a⟩ <;>
      cases hb : (decode b : Option (ArithmeticSemisentence 1)) <;>
      cases hc : parseList decodeAxiom (Nat.natToList c) <;>
      cases hd : parseList decodeNode (Nat.natToList d) <;>
      simp [decodeMode,hb,hc,hd,modeCode]
  · simp

/-- These are the original functions on all raw inputs, with the original
malformed-certificate defaults. -/
theorem primrec_matrixCode : Primrec matrixCode :=
  primrec_matrixCodeRaw.of_eq matrixCodeRaw_eq

theorem primrec_mode : Primrec mode := primrec_modeRaw.of_eq modeRaw_eq

theorem computable_matrixCode : Computable matrixCode := primrec_matrixCode.to_comp

theorem computable_mode : Computable mode := primrec_mode.to_comp

end PNP.NumericCheckerComputability
