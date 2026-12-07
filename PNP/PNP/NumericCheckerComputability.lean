import PNP.NumericAnnotatedChecker
import Mathlib.Data.Multiset.Count
import Mathlib.Tactic.IntervalCases

/-!
# Primitive Recursive Context Equality and Syntactic Validity Predicates

This module supplies the primitive recursive building blocks needed to validate
raw `Nat` certificate encodings without constructing multisets or picking
arbitrary multiset representatives:

1. **List-backed context parsing & multiset equality**:
   - `parseContext` and `normalizedContext` parse antecedent contexts as lists
     of scope-0 formulas and canonical formula codes.
   - `occurrences`, `contextEq`, and `rawContextEq` decide multiset equality on
     formula-code lists by comparing element multiplicities (`contextEq_iff`,
     `rawContextEq_iff`), respecting exchange while preserving contraction
     multiplicity.
2. **Syntactic well-formedness predicates**:
   - `formulaOk`, `contextOk`, `headOk`, `termOk`, `ruleOk`, `judgmentOk`,
     `nodeOk`, `sentenceOk`, `baseOk`, `axiomOk`, `allOk`, and `certificateOk`
     are proved primitive recursive and shown equal to `(decode* q).isSome` on
     every raw `Nat` code.
3. **Header projections**:
   - `matrixCodeRaw` and `modeRaw` establish `primrec_matrixCode` and
     `primrec_mode` (and hence `computable_matrixCode` and `computable_mode`)
     for the exact header projections of `PNP.NumericAnnotatedChecker`.

Full proof-DAG validation using these primitives is proved primitive recursive
in `PNP.NumericValidation`.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
namespace PNP.NumericCheckerComputability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.NumericIntuitionisticSyntax PNP.NumericAnnotatedChecker
attribute [local primrec] Primrec.nat_natToList

/-- Parses a raw context code `q` into `Option (List (Propositionᵢ ℒₒᵣ))`,
retaining the original list order rather than quotienting to a `Multiset`. -/
def parseContext (q : Nat) : Option (List (Propositionᵢ ℒₒᵣ)) :=
  parseList (ofNat (ξ := Nat) 0) (Nat.natToList q)

/-- `parseContext` is primitive recursive. -/
theorem primrec_parseContext : Primrec parseContext :=
  (primrec_parseList (primrec_ofNat 0)).comp Primrec.nat_natToList

/-- `decodeContext q` equals `parseContext q` mapped through list-to-multiset
coercion. -/
theorem decodeContext_eq (q : Nat) :
    decodeContext q = (parseContext q).map (fun l : List (Propositionᵢ ℒₒᵣ) => (l : Multiset (Propositionᵢ ℒₒᵣ))) := by
  unfold decodeContext parseContext
  cases parseList (ofNat (ξ := Nat) 0) (Nat.natToList q) <;> rfl

/-- Counts occurrences of `a` in `l` via a primitive recursive right fold. -/
def occurrences (a : Nat) (l : List Nat) : Nat :=
  l.foldr (fun b n => if a=b then n+1 else n) 0

/-- `occurrences` is primitive recursive. -/
@[primrec] theorem primrec_occurrences : Primrec₂ occurrences :=
  Primrec.list_foldr (β := Nat) (σ := Nat)
    (f := fun al : Nat × List Nat => al.2) (g := fun _ => 0)
    (h := fun al (bn : Nat × Nat) => if al.1=bn.1 then bn.2+1 else bn.2)
    Primrec.snd (Primrec.const _) (by primrec)

/-- `occurrences a l` agrees with `List.count a l`. -/
theorem occurrences_eq_count (a : Nat) (l : List Nat) : occurrences a l=l.count a := by
  induction l with
  | nil => rfl
  | cons b l ih =>
      change (if a=b then occurrences a l+1 else occurrences a l) = _
      rw [ih]
      by_cases h : a=b
      · subst b; simp
      · simp [h, Ne.symm h]

/-- Decides whether two formula-code lists `l` and `r` represent the same
multiset by checking `occurrences a l = occurrences a r` for every `a ∈ l ++ r`. -/
def contextEq (l r : List Nat) : Bool :=
  (l++r).foldr (fun a b => decide (occurrences a l=occurrences a r) && b) true

/-- `contextEq` is primitive recursive. -/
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

/-- `contextEq l r = true` holds if and only if `l` and `r` coerce to the same
`Multiset Nat`. -/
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

/-- Parses raw context code `q` and re-encodes each parsed formula to its
canonical code, returning `none` if any entry fails to parse. -/
def normalizedContext (q : Nat) : Option (List Nat) :=
  (parseContext q).map (List.map toNat)

/-- `normalizedContext` is primitive recursive. -/
theorem primrec_normalizedContext : Primrec normalizedContext := by
  unfold normalizedContext
  exact Primrec.option_map₁ (Primrec.list_map Primrec.id (Primrec.to₂ (Primrec.encode.comp Primrec.snd))) |>.comp primrec_parseContext

/-- Tests whether raw context codes `q` and `r` both parse as valid contexts
and represent the same multiset (two malformed codes return `false`). -/
def rawContextEq (q r : Nat) : Bool :=
  match normalizedContext q, normalizedContext r with
  | some l, some k => contextEq l k
  | _, _ => false

/-- `rawContextEq` is primitive recursive. -/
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

/-- `rawContextEq q r = true` holds iff `decodeContext q` and `decodeContext r`
both succeed and return the same `LJ.Sequent ℒₒᵣ`. -/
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

/-- Boolean predicate deciding whether `e` parses as a `Semipropositionᵢ ℒₒᵣ n`. -/
def formulaOk (n e : Nat) : Bool := wellformed (ζ := Nat) n e

/-- `formulaOk` is primitive recursive. -/
@[primrec] theorem primrec_formulaOk : Primrec₂ formulaOk := primrec_wellformed

/-- `formulaOk n e` equals `(ofNat (ξ := Nat) n e).isSome`. -/
@[simp] theorem formulaOk_eq (n e : Nat) : formulaOk n e=(ofNat (ξ := Nat) n e).isSome := by
  unfold formulaOk wellformed normalized
  cases ofNat (ξ := Nat) n e <;> simp

/-- Boolean predicate deciding whether `q` parses as an antecedent context. -/
def contextOk (q : Nat) : Bool := (parseContext q).isSome

/-- `contextOk` is primitive recursive. -/
@[primrec] theorem primrec_contextOk : Primrec contextOk :=
  Primrec.option_isSome.comp primrec_parseContext

/-- `contextOk q` equals `(decodeContext q).isSome`. -/
@[simp] theorem contextOk_eq (q : Nat) : contextOk q=(decodeContext q).isSome := by
  rw [decodeContext_eq]
  simp [contextOk]

/-- Composition helper registering `contextOk ∘ f` for the local `primrec`
tactic. -/
@[local primrec] theorem primrec_contextOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => contextOk (f a)) := primrec_contextOk.comp hf

/-- Boolean predicate deciding whether `q` parses as a succedent `LJ.Head ℒₒᵣ`. -/
def headOk (q : Nat) : Bool := (decodeHead q).isSome

/-- `headOk` is primitive recursive. -/
@[primrec] theorem primrec_headOk : Primrec headOk :=
  Primrec.option_isSome.comp primrec_decodeHead

/-- Composition helper registering `headOk ∘ f` for the local `primrec` tactic. -/
@[local primrec] theorem primrec_headOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => headOk (f a)) := primrec_headOk.comp hf

/-- Boolean predicate deciding whether `q` parses as a `SyntacticTerm ℒₒᵣ`. -/
def termOk (q : Nat) : Bool := (decode q : Option (SyntacticTerm ℒₒᵣ)).isSome

/-- `termOk` is primitive recursive. -/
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

/-- Boolean predicate checking the exact tag (`0..17`), field count, and
component scopes for all 18 LJ rules of `decodeRule`. -/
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

/-- `ruleOk` is primitive recursive. -/
@[primrec] theorem primrec_ruleOk : Primrec ruleOk := by
  unfold ruleOk
  repeat' first | apply Primrec.ite | exact Primrec.const _ | primrec

/-- Composition helper registering `ruleOk ∘ f` for the local `primrec` tactic. -/
@[local primrec] theorem primrec_ruleOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => ruleOk (f a)) := primrec_ruleOk.comp hf


/-- `ruleOk q` equals `(decodeRule q).isSome` on every raw `Nat` code `q`. -/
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


/-- Boolean predicate deciding whether `q` parses as a 2-element
`Judgment ℒₒᵣ` code `[context, head]`. -/
def judgmentOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=2 ∧ contextOk (l.getD 0 0)=true ∧ headOk (l.getD 1 0)=true)

/-- `judgmentOk` is primitive recursive. -/
@[primrec] theorem primrec_judgmentOk : Primrec judgmentOk := by unfold judgmentOk; apply PrimrecPred.decide; primrec

/-- Composition helper registering `judgmentOk ∘ f` for the local `primrec`
tactic. -/
@[local primrec] theorem primrec_judgmentOk_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => judgmentOk (f a)) := primrec_judgmentOk.comp hf

/-- `judgmentOk q` equals `(decodeJudgment q).isSome`. -/
theorem judgmentOk_eq (q : Nat) : judgmentOk q=(decodeJudgment q).isSome := by
  unfold judgmentOk decodeJudgment
  generalize Nat.natToList q=l
  rcases l with _ | ⟨a,l⟩
  · simp
  rcases l with _ | ⟨b,l⟩
  · simp
  rcases l with _ | ⟨c,l⟩ <;> simp [headOk, isSome_bind₂]

/-- Boolean predicate deciding whether `q` parses as a 3-element proof node
`[claim, rule, refs]`. -/
def nodeOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=3 ∧ judgmentOk (l.getD 0 0)=true ∧ ruleOk (l.getD 1 0)=true)

/-- `nodeOk` is primitive recursive. -/
@[primrec] theorem primrec_nodeOk : Primrec nodeOk := by unfold nodeOk; apply PrimrecPred.decide; primrec

/-- `nodeOk q` equals `(decodeNode q).isSome`. -/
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

/-- Boolean predicate deciding whether `e` parses as a closed intuitionistic
semisentence (`Semisentenceᵢ ℒₒᵣ n`, with `ζ = Empty`). -/
def sentenceOk (n e : Nat) : Bool := wellformed (ζ := Empty) n e

/-- `sentenceOk` is primitive recursive. -/
@[primrec] theorem primrec_sentenceOk : Primrec₂ sentenceOk := primrec_wellformed

/-- `sentenceOk n e` equals `(ofNat (ξ := Empty) n e).isSome`. -/
@[simp] theorem sentenceOk_eq (n e : Nat) : sentenceOk n e=(ofNat (ξ := Empty) n e).isSome := by
  unfold sentenceOk wellformed normalized
  cases ofNat (ξ := Empty) n e <;> simp

/-- Boolean predicate deciding whether `q` is a valid base axiom tag index
(`q < 26`). -/
def baseOk (q : Nat) : Bool := decide (q<26)

/-- `baseOk` is primitive recursive. -/
@[primrec] theorem primrec_baseOk : Primrec baseOk := by unfold baseOk; apply PrimrecPred.decide; primrec

/-- `baseOk q` equals `(decodeBase q).isSome`. -/
theorem baseOk_eq (q : Nat) : baseOk q=(decodeBase q).isSome := by
  by_cases h : q<26
  · interval_cases q <;> rfl
  · obtain ⟨k,rfl⟩ : ∃k,q=k+26 := ⟨q-26,by omega⟩
    simp [baseOk,decodeBase]

/-- Boolean predicate deciding whether `q` parses as a valid `AxiomTag`
(either a base axiom tag `0` or an induction tag `1` with closed scope `n + 1`). -/
def axiomOk (q : Nat) : Bool :=
  let t := (q-1).unpair.1
  let l := fields (q-1)
  if q=0 then false else
    if t=0 then decide (l.length=1 ∧ baseOk (l.getD 0 0)=true) else
    if t=1 then decide (l.length=2 ∧ sentenceOk (l.getD 0 0+1) (l.getD 1 0)=true) else false

/-- `axiomOk` is primitive recursive. -/
@[primrec] theorem primrec_axiomOk : Primrec axiomOk := by
  unfold axiomOk
  repeat' first | apply Primrec.ite | exact Primrec.const _ | apply PrimrecPred.decide | primrec

/-- `axiomOk q` equals `(decodeAxiom q).isSome`. -/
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

/-- Tests whether Boolean predicate `f` holds for every element of `l` via a
primitive recursive right fold. -/
def allOk (f : Nat → Bool) (l : List Nat) : Bool :=
  l.foldr (fun q b => f q && b) true

/-- `allOk f` is primitive recursive whenever `f` is primitive recursive. -/
theorem primrec_allOk {f : Nat → Bool} (hf : Primrec f) : Primrec (allOk f) :=
  Primrec.list_foldr (β := Nat) (σ := Bool) Primrec.id (Primrec.const true)
    (Primrec.to₂ (Primrec.and.comp (hf.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)))

/-- Composition helper registering `fun a => allOk f (l a)` for the local
`primrec` tactic. -/
@[local primrec] theorem primrec_allOk_comp {α : Type*} [Primcodable α]
    {f : Nat → Bool} {l : α → List Nat} (hf : Primrec f) (hl : Primrec l) :
    Primrec (fun a => allOk f (l a)) := (primrec_allOk hf).comp hl

/-- `allOk (fun q => (f q).isSome) l` equals `(parseList f l).isSome`. -/
theorem allOk_parseList {α : Type*} (f : Nat → Option α) (l : List Nat) :
    allOk (fun q => (f q).isSome) l=(parseList f l).isSome := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [allOk,List.foldr_cons] at *
    rw [ih]
    cases ha : f a <;> cases hl : parseList f l <;> simp [parseList, ha, hl]

/-- Boolean predicate deciding whether `q` parses as a 5-field certificate
`[mode, matrix, axioms, nodes, resultIndex]` with valid mode, classical matrix,
axiom tags, and proof nodes. -/
def certificateOk (q : Nat) : Bool :=
  let l := Nat.natToList q
  decide (l.length=5 ∧ l.getD 0 0<2 ∧
    (decode (l.getD 1 0) : Option (ArithmeticSemisentence 1)).isSome=true ∧
    allOk axiomOk (Nat.natToList (l.getD 2 0))=true ∧
    allOk nodeOk (Nat.natToList (l.getD 3 0))=true)

/-- `certificateOk` is primitive recursive. -/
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

/-- `certificateOk q` equals `(decodeCertificate q).isSome` on every raw code `q`. -/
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

/-- Decodes `a` as a classical `ArithmeticSemisentence 1` and returns its
canonical code, defaulting to `0` on parse failure. -/
def parsedMatrixCode (a : Nat) : Nat :=
  ((decode a : Option (ArithmeticSemisentence 1)).map encode).getD 0

/-- `parsedMatrixCode` is primitive recursive. -/
@[primrec] theorem primrec_parsedMatrixCode : Primrec parsedMatrixCode := by
  unfold parsedMatrixCode
  primrec

/-- Composition helper registering `parsedMatrixCode ∘ f` for the local
`primrec` tactic. -/
@[local primrec] theorem primrec_parsedMatrixCode_comp {α : Type*} [Primcodable α] {f : α → Nat}
    (hf : Primrec f) : Primrec (fun a => parsedMatrixCode (f a)) := primrec_parsedMatrixCode.comp hf

/-- Primitive recursive implementation of `matrixCode`: returns the canonical
code of field `1` when `certificateOk q` holds, and `0` on any malformed
certificate. -/
def matrixCodeRaw (q : Nat) : Nat :=
  if certificateOk q then parsedMatrixCode ((Nat.natToList q).getD 1 0) else 0

/-- `matrixCodeRaw` is primitive recursive. -/
@[primrec] theorem primrec_matrixCodeRaw : Primrec matrixCodeRaw := by
  unfold matrixCodeRaw
  primrec

/-- Primitive recursive implementation of `mode`: returns field `0` when
`certificateOk q` holds, and `0` on any malformed certificate. -/
def modeRaw (q : Nat) : Nat :=
  if certificateOk q then (Nat.natToList q).getD 0 0 else 0

/-- `modeRaw` is primitive recursive. -/
@[primrec] theorem primrec_modeRaw : Primrec modeRaw := by
  unfold modeRaw
  primrec

/-- `matrixCodeRaw` agrees pointwise with `NumericAnnotatedChecker.matrixCode`. -/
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

/-- `modeRaw` agrees pointwise with `NumericAnnotatedChecker.mode`. -/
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

/-- `NumericAnnotatedChecker.matrixCode` is primitive recursive on all raw `Nat`
inputs. -/
theorem primrec_matrixCode : Primrec matrixCode :=
  primrec_matrixCodeRaw.of_eq matrixCodeRaw_eq

/-- `NumericAnnotatedChecker.mode` is primitive recursive on all raw `Nat`
inputs. -/
theorem primrec_mode : Primrec mode := primrec_modeRaw.of_eq modeRaw_eq

/-- `NumericAnnotatedChecker.matrixCode` is computable. -/
theorem computable_matrixCode : Computable matrixCode := primrec_matrixCode.to_comp

/-- `NumericAnnotatedChecker.mode` is computable. -/
theorem computable_mode : Computable mode := primrec_mode.to_comp

end PNP.NumericCheckerComputability
