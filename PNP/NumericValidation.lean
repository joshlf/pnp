import PNP.NumericRuleReconstruction
import PNP.NumericFormulaAxioms
import PNP.NumericFormulaTemplates

/-!
# Primitive Recursive Completeness of the Numerical Certificate Validator

This module assembles the parser checks (`PNP.NumericCheckerComputability`),
formula-template translator (`PNP.NumericFormulaTemplates`), axiom expander
(`PNP.NumericFormulaAxioms`), and 18-rule reconstructor
(`PNP.NumericRuleReconstruction`) into a purely numerical, primitive recursive
certificate validator `validRaw : Nat → Bool`, and proves it pointwise equal to
`PNP.NumericAnnotatedChecker.valid`.

## How Validation Works

1. `parseNode` decodes each proof-DAG node code into a `RawNode` (claim,
   reconstructed rule premises/conclusion, and premise-reference index list).
2. `nodeValid` verifies that the node's claim matches the rule's conclusion and
   that each reference index points to an earlier checked claim matching the
   corresponding premise, using multiset-aware judgment equality (`judgmentEq`,
   `optionEq`, `listEq`).
3. `run` folds `advance` across the certificate's node list, building the
   checked-claim prefix without ever choosing canonical representatives of
   multisets.
4. `validRaw` checks `certificateOk q`, runs the node fold, and verifies that
   the claim at `resultRaw q` equals `goalRaw q` (expanded axioms as antecedent,
   mode-specific `targetCode` as succedent).

## Main Results

- `validRaw_eq`: `validRaw q = NumericAnnotatedChecker.valid q` for every `q`.
- `primrec_valid` and `computable_valid`: `NumericAnnotatedChecker.valid` is
  primitive recursive (and hence computable) on all raw `Nat` inputs.
-/
namespace PNP.NumericValidation
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open NumericIntuitionisticSyntax NumericAnnotatedChecker NumericCheckerComputability
open NumericRuleReconstruction AnnotatedLJChecker
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
attribute [local primrec] Primrec.nat_natToList

/-- Lifts multiset-aware judgment equality `judgmentEq` to `Option RawJudgment`. -/
def optionEq (a b : Option RawJudgment) : Bool :=
  match a,b with
  | none,none => true
  | some j,some k => judgmentEq j k
  | _,_ => false

/-- `optionEq` is primitive recursive. -/
@[primrec] theorem optionEq_primrec : Primrec₂ optionEq := by
  have h : Primrec fun p : Option RawJudgment × Option RawJudgment =>
      (Option.casesOn p.1 (Option.casesOn p.2 true (fun _ => false))
        (fun a => Option.casesOn p.2 false (judgmentEq a)) : Bool) := by primrec
  exact h.of_eq (fun p => by cases p.1 <;> cases p.2 <;> rfl)

/-- `optionEq a b = true` holds iff `a` and `b` represent the same
`Option CodedJudgment`. -/
theorem optionEq_iff (a b : Option RawJudgment) :
    optionEq a b=true ↔ a.map rawRep=b.map rawRep := by
  cases a <;> cases b <;> simp [optionEq,judgmentEq,contextEq_iff,rawRep,Prod.mk.injEq]

/-- Decides pointwise `optionEq` equality on two lists of optional raw
judgments. -/
def listEq (a b : List (Option RawJudgment)) : Bool :=
  decide (a.length=b.length ∧
    ∀ i<a.length, optionEq (a.getD i none) (b.getD i none)=true)

/-- `listEq` is primitive recursive. -/
@[primrec] theorem listEq_primrec : Primrec₂ listEq := by
  have h : PrimrecRel fun i (p : List (Option RawJudgment) × List (Option RawJudgment)) =>
      optionEq (p.1.getD i none) (p.2.getD i none)=true := by primrec
  have hh : PrimrecPred fun p : List (Option RawJudgment) × List (Option RawJudgment) =>
      ∀ i<p.1.length, optionEq (p.1.getD i none) (p.2.getD i none)=true :=
    (h.forall_mem_list.comp (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst)) Primrec.id).of_eq (by simp)
  apply PrimrecPred.decide
  exact (Primrec.eq.comp (Primrec.list_length.comp Primrec.fst)
    (Primrec.list_length.comp Primrec.snd)).and
    hh

/-- `listEq a b = true` holds iff mapping `Option.map rawRep` over `a` and `b`
produces equal lists. -/
theorem listEq_iff (a b : List (Option RawJudgment)) :
    listEq a b=true ↔ a.map (Option.map rawRep)=b.map (Option.map rawRep) := by
  simp only [listEq,decide_eq_true_eq]
  constructor
  · rintro ⟨hlen,h⟩
    apply List.ext_getElem (by simpa using hlen)
    intro i ha hb
    have hi : i<a.length := by simpa using ha
    have hj : i<b.length := by simpa [←hlen] using hi
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using (optionEq_iff _ _).mp (h i hi)
  · intro he
    have hlen : a.length=b.length := by simpa using congrArg List.length he
    refine ⟨hlen,fun i hi => (optionEq_iff _ _).mpr ?_⟩
    have hj : i<b.length := by omega
    have hv := congrArg (fun l : List (Option CodedJudgment) => l[i]?) he
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      List.getElem?_eq_getElem hj] using hv

/-- Numerical representation `(claim, ruleData, premiseRefs)` of a single proof
DAG node. -/
abbrev RawNode := RawJudgment × RawData × List Nat

/-- Common multiset-quotiented node representation shared between numerical
(`rawNodeRep`) and typed (`typedNodeRep`) validation proofs. -/
abbrev NodeRep := CodedJudgment × (List CodedJudgment × CodedJudgment) × List Nat

/-- Quotients a `RawNode` into its `NodeRep`. -/
def rawNodeRep (n : RawNode) : NodeRep := (rawRep n.1,dataRep n.2.1,n.2.2)

/-- Maps a typed `AnnotatedLJChecker.Node ℒₒᵣ` into `NodeRep`. -/
def typedNodeRep (n : AnnotatedLJChecker.Node ℒₒᵣ) : NodeRep :=
  (typedRep n.claim,typedData n.rule,n.references)

/-- Parses a raw proof-node code `q` as a 3-element list `[claim, rule, refs]`
into `Option RawNode`, normalizing the claim and reconstructing the rule. -/
def parseNode (q : Nat) : Option RawNode :=
  let l := Nat.natToList q
  if l.length=3 then
    (normalizeJudgment (l.getD 0 0)).bind fun j =>
      (reconstruct (l.getD 1 0)).map fun r => (j,r,Nat.natToList (l.getD 2 0))
  else none

/-- `parseNode` is primitive recursive. -/
@[primrec] theorem parseNode_primrec : Primrec parseNode := by
  unfold parseNode
  primrec

/-- Checks one proof node `n` against the already-validated prefix `known`:
the node's claim must match its rule's conclusion, and its premise references
must resolve in `known` to judgments matching the rule's premises. -/
def nodeValid (known : List RawJudgment) (n : RawNode) : Bool :=
  judgmentEq n.1 n.2.1.2 &&
    listEq (n.2.2.map (fun i => known[i]?)) (n.2.1.1.map some)

/-- `nodeValid` is primitive recursive. -/
@[primrec] theorem nodeValid_primrec : Primrec₂ nodeValid := by
  have hc : Primrec fun p : List RawJudgment × RawNode =>
      judgmentEq p.2.1 p.2.2.1.2 := judgmentEq_primrec.comp (by primrec) (by primrec)
  have hr : Primrec fun p : List RawJudgment × RawNode =>
      p.2.2.2.map (fun i => p.1[i]?) := Primrec.list_map (by primrec) (by primrec)
  have hp : Primrec fun p : List RawJudgment × RawNode =>
      p.2.2.1.1.map some := Primrec.list_map (by primrec) (by primrec)
  exact Primrec.and.comp hc (listEq_primrec.comp hr hp)

/-- Advances the checked-claim prefix by parsing node code `q`, validating it
against `known`, and appending its claim on success (or short-circuiting to
`none`). -/
def advance (known : Option (List RawJudgment)) (q : Nat) : Option (List RawJudgment) :=
  known.bind fun ks => (parseNode q).bind fun n =>
    if nodeValid ks n then some (ks++[n.1]) else none

/-- `advance` is primitive recursive. -/
@[primrec] theorem advance_primrec : Primrec₂ advance := by
  unfold advance
  primrec

/-- Validates an entire list of raw node codes left-to-right from initial state
`known`. -/
def run (nodes : List Nat) (known : Option (List RawJudgment)) : Option (List RawJudgment) :=
  nodes.foldl advance known

/-- `run` is primitive recursive. -/
@[primrec] theorem run_primrec : Primrec₂ run :=
  Primrec.list_foldl Primrec.fst Primrec.snd
    (Primrec.to₂ (advance_primrec.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))

/-- Proof-only specification of single-node validation directly on
`CodedJudgment` / `NodeRep` values, bridging `nodeValid` and `validNode`. -/
def representedValid (known : List CodedJudgment) (n : NodeRep) : Bool :=
  decide (n.1=n.2.1.2 ∧ n.2.2.map (fun i => known[i]?)=n.2.1.1.map some)

/-- `nodeValid` agrees with `representedValid` on multiset-quotiented
representations. -/
theorem nodeValid_rep (ks : List RawJudgment) (n : RawNode) :
    nodeValid ks n=representedValid (ks.map rawRep) (rawNodeRep n) := by
  apply Bool.eq_iff_iff.mpr
  simp only [nodeValid,Bool.and_eq_true,judgmentEq,contextEq_iff,
    decide_eq_true_eq,listEq_iff,representedValid,rawNodeRep,dataRep,rawRep,Prod.mk.injEq]
  simp only [List.map_map,List.getElem?_map,Function.comp_def,Option.map_some]

/-- Typed `AnnotatedLJChecker.validNode` agrees with `representedValid` on
encoded representations. -/
theorem typedValid_rep (ks : List (Judgment ℒₒᵣ)) (n : AnnotatedLJChecker.Node ℒₒᵣ) :
    validNode ks n=representedValid (ks.map typedRep) (typedNodeRep n) := by
  have hi : Function.Injective (List.map (Option.map typedRep)) :=
    List.map_injective_iff.mpr (Option.map_injective typedRep_injective)
  apply Bool.eq_iff_iff.mpr
  simp only [validNode,representedValid,decide_eq_true_eq]
  change (n.claim=n.rule.conclusion ∧ _) ↔ (typedRep n.claim=typedRep n.rule.conclusion ∧ _)
  rw [typedRep_injective.eq_iff]
  constructor
  · rintro ⟨hc,hr⟩
    refine ⟨hc,?_⟩
    have he := congrArg (List.map (Option.map typedRep)) hr
    simpa [typedNodeRep,typedData,List.map_map,Function.comp_def,List.getElem?_map] using he
  · rintro ⟨hc,hr⟩
    refine ⟨hc,hi ?_⟩
    simpa [typedNodeRep,typedData,List.map_map,Function.comp_def,List.getElem?_map] using hr

/-- When `ks` and `n` represent `ts` and `t`, numerical `nodeValid` and typed
`validNode` return the exact same Boolean. -/
theorem nodeValid_correct {ks : List RawJudgment} {ts : List (Judgment ℒₒᵣ)}
    {n : RawNode} {t : AnnotatedLJChecker.Node ℒₒᵣ}
    (hk : ks.map rawRep=ts.map typedRep) (hn : rawNodeRep n=typedNodeRep t) :
    nodeValid ks n=validNode ts t := by rw [nodeValid_rep,hk,hn,←typedValid_rep]

/-- `parseNode q` matches `decodeNode q` on every raw code `q` after mapping
into `NodeRep`. -/
theorem parseNode_rep (q : Nat) :
    (parseNode q).map rawNodeRep=(decodeNode q).map typedNodeRep := by
  unfold parseNode decodeNode
  generalize hl : Nat.natToList q=l
  rcases l with _|⟨a,l⟩
  · rfl
  rcases l with _|⟨b,l⟩
  · rfl
  rcases l with _|⟨c,l⟩
  · rfl
  rcases l with _|⟨d,l⟩
  · have ha := normalizeJudgment_rep a
    have hb := reconstruct_rep b
    cases hna : normalizeJudgment a <;> cases hda : decodeJudgment a <;>
      simp only [hna,hda,Option.map_none,Option.map_some,Option.some.injEq] at ha
    · simp [hna,hda]
    · contradiction
    · contradiction
    · cases hnb : reconstruct b <;> cases hdb : decodeRule b <;>
        simp only [hnb,hdb,Option.map_none,Option.map_some,Option.some.injEq] at hb
      · simp [hna,hda,hnb,hdb]
      · contradiction
      · contradiction
      · simp [hna,hda,hnb,hdb,rawNodeRep,typedNodeRep,ha,hb]
  · rfl

/-- Typed counterpart of `advance` decoding each raw node code with `decodeNode`
and checking it via `validNode`. -/
def typedAdvance (known : Option (List (Judgment ℒₒᵣ))) (q : Nat) :
    Option (List (Judgment ℒₒᵣ)) :=
  known.bind fun ks => (decodeNode q).bind fun n =>
    if validNode ks n then some (ks++[n.claim]) else none

/-- Single-step lockstep correspondence between numerical `advance` and
`typedAdvance`. -/
theorem advance_rep {ks : Option (List RawJudgment)} {ts : Option (List (Judgment ℒₒᵣ))}
    (hk : ks.map (List.map rawRep)=ts.map (List.map typedRep)) (q : Nat) :
    (advance ks q).map (List.map rawRep)=
      (typedAdvance ts q).map (List.map typedRep) := by
  cases ks <;> cases ts <;> simp only [Option.map_none,Option.map_some,Option.some.injEq] at hk
  · rfl
  · contradiction
  · contradiction
  · have hn := parseNode_rep q
    cases hp : parseNode q <;> cases ht : decodeNode q <;>
      simp only [hp,ht,Option.map_none,Option.map_some,Option.some.injEq] at hn
    · simp [advance,typedAdvance,hp,ht]
    · contradiction
    · contradiction
    · rw [advance,typedAdvance]
      simp only [Option.bind_some,hp,ht,Option.bind_some]
      rw [nodeValid_correct hk hn]
      split
      · simp only [Option.map_some,Option.some.injEq,List.map_append,List.map_cons,List.map_nil]
        exact congrArg₂ List.append hk (congrArg (fun x : NodeRep => [x.1]) hn)
      · rfl

/-- Multi-step lockstep correspondence between `run` and folding `typedAdvance`. -/
theorem run_rep {ks : Option (List RawJudgment)} {ts : Option (List (Judgment ℒₒᵣ))}
    (hk : ks.map (List.map rawRep)=ts.map (List.map typedRep)) (qs : List Nat) :
    (run qs ks).map (List.map rawRep)=
      (qs.foldl typedAdvance ts).map (List.map typedRep) := by
  induction qs generalizing ks ts with
  | nil => exact hk
  | cons q qs ih => exact ih (advance_rep hk q)

/-- Folding `typedAdvance` starting from `none` remains `none`. -/
@[simp] theorem typedRun_none (qs : List Nat) : qs.foldl typedAdvance none=none := by
  induction qs with
  | nil => rfl
  | cons q qs ih => exact ih

/-- Folding `typedAdvance` over raw node codes `qs` is equivalent to parsing
`qs` with `parseList decodeNode` and running `AnnotatedLJChecker.checkFrom`. -/
theorem typedRun_eq (qs : List Nat) (ks : List (Judgment ℒₒᵣ)) :
    qs.foldl typedAdvance (some ks)=
      (parseList decodeNode qs).bind (fun ns => checkFrom ns ks) := by
  induction qs generalizing ks with
  | nil => rfl
  | cons q qs ih =>
    cases hn : decodeNode q with
    | none => simp [List.foldl_cons,typedAdvance,hn,parseList]
    | some n =>
      simp only [List.foldl_cons,typedAdvance,Option.bind_some,hn,parseList]
      cases hv : validNode ks n with
      | false =>
        simp only [Bool.false_eq_true,ite_false,typedRun_none]
        cases parseList decodeNode qs <;> simp [checkFrom,hv]
      | true =>
        simp only [ite_true]
        rw [ih]
        cases parseList decodeNode qs <;> simp [checkFrom,hv]

open NumericFormulaAxioms NumericFormulaTemplates AnnotatedHeytingChecker

/-- Assembles the expected goal `RawJudgment` for certificate code `q`:
antecedent from `axiomCodes` of field `2`, succedent from `targetCode (mode q) (matrixCode q) - 1`. -/
def goalRaw (q : Nat) : RawJudgment :=
  (axiomCodes (Nat.natToList ((Nat.natToList q).getD 2 0)),
    some (targetCode (mode q) (matrixCode q)-1))

/-- `goalRaw` is primitive recursive. -/
@[primrec] theorem goalRaw_primrec : Primrec goalRaw := by
  have hm := primrec_mode
  have ha := primrec_matrixCode
  unfold goalRaw
  primrec

/-- Extracts field `4` (the claimed result node index) of a raw certificate
code `q`. -/
def resultRaw (q : Nat) : Nat := (Nat.natToList q).getD 4 0

/-- Extracts and decodes field `3` (the list of proof-DAG node codes) of a raw
certificate code `q`. -/
def nodesRaw (q : Nat) : List Nat := Nat.natToList ((Nat.natToList q).getD 3 0)

/-- `resultRaw` is primitive recursive. -/
@[primrec] theorem resultRaw_primrec : Primrec resultRaw := by unfold resultRaw; primrec

/-- `nodesRaw` is primitive recursive. -/
@[primrec] theorem nodesRaw_primrec : Primrec nodesRaw := by unfold nodesRaw; primrec

/-- Purely numerical, primitive recursive certificate validator: checks
`certificateOk q`, runs the proof DAG, and tests whether `ks[resultRaw q]?`
matches `goalRaw q`. -/
def validRaw (q : Nat) : Bool :=
  if certificateOk q then
    ((run (nodesRaw q) (some [])).map fun ks =>
      optionEq ks[resultRaw q]? (some (goalRaw q))).getD false
  else false

/-- `validRaw` is primitive recursive. -/
@[primrec] theorem validRaw_primrec : Primrec validRaw := by
  unfold validRaw
  primrec

/-- Unpacks a successful `decodeCertificate q = some c` into the exact five
list elements of `Nat.natToList q` and their decoded fields. -/
theorem decoded_fields {q : Nat} {c : Certificate} (hc : decodeCertificate q=some c) :
    ∃ m a ax ns, Nat.natToList q=[m,a,ax,ns,c.resultIndex] ∧
      decodeMode m=some c.mode ∧ (decode a : Option (ArithmeticSemisentence 1))=some c.matrix ∧
      parseList decodeAxiom (Nat.natToList ax)=some c.axioms ∧
      parseList decodeNode (Nat.natToList ns)=some c.nodes := by
  unfold decodeCertificate at hc
  generalize hl : Nat.natToList q=l at hc
  rcases l with _|⟨m,l⟩
  · simp at hc
  rcases l with _|⟨a,l⟩
  · simp at hc
  rcases l with _|⟨ax,l⟩
  · simp at hc
  rcases l with _|⟨ns,l⟩
  · simp at hc
  rcases l with _|⟨r,l⟩
  · simp at hc
  rcases l with _|⟨extra,l⟩
  · cases hm : decodeMode m <;> cases ha : (decode a : Option (ArithmeticSemisentence 1)) <;>
      cases hx : parseList decodeAxiom (Nat.natToList ax) <;>
      cases hn : parseList decodeNode (Nat.natToList ns) <;> simp [hm,ha,hx,hn] at hc
    subst c
    exact ⟨m,a,ax,ns,rfl,hm,ha,hx,hn⟩
  · simp at hc

/-- Whenever `decodeCertificate q = some c`, `goalRaw q` represents
`AnnotatedHeytingChecker.goal c`. -/
theorem goalRaw_rep {q : Nat} {c : Certificate} (hc : decodeCertificate q=some c) :
    rawRep (goalRaw q)=typedRep (goal c) := by
  obtain ⟨m,a,ax,ns,hl,_,_,hx,_⟩ := decoded_fields hc
  have ht := targetCode_correct c
  have htarget : targetCode (mode q) (matrixCode q)-1=
      encode (Rewriting.emb (conclusion c) : Propositionᵢ ℒₒᵣ) := by
    rw [mode,matrixCode,hc]
    rw [ht]
    change encode (conclusion c)+1-1=encode (Rewriting.emb (conclusion c) : Propositionᵢ ℒₒᵣ)
    rw [Nat.add_sub_cancel]
    exact (formula_encode_emb (conclusion c)).symm
  change ((axiomCodes (Nat.natToList ((Nat.natToList q).getD 2 0)) : Multiset Nat),
    some (targetCode (mode q) (matrixCode q)-1))= _
  rw [htarget,hl]
  simp only [List.getD_cons_succ,List.getD_cons_zero,axiomCodes_correct hx]
  simp [typedRep,goal,context,List.map_map,Function.comp_def]

/-- Pointwise equality between the purely numerical validator `validRaw` and
`NumericAnnotatedChecker.valid` on every raw code `q : Nat`. -/
theorem validRaw_eq (q : Nat) : validRaw q=NumericAnnotatedChecker.valid q := by
  cases hc : decodeCertificate q with
  | none => simp [validRaw,certificateOk_eq,hc,NumericAnnotatedChecker.valid]
  | some c =>
    obtain ⟨m,a,ax,ns,hl,_,_,_,hn⟩ := decoded_fields hc
    have hr := run_rep (ks := some []) (ts := some []) rfl (nodesRaw q)
    rw [typedRun_eq] at hr
    have hnodes : nodesRaw q=Nat.natToList ns := by simp [nodesRaw,hl]
    rw [hnodes,hn] at hr
    simp only [Option.bind_some] at hr
    have hg := goalRaw_rep hc
    have hi : Function.Injective (Option.map typedRep) := Option.map_injective typedRep_injective
    simp only [validRaw,certificateOk_eq,hc,Option.isSome_some,ite_true,NumericAnnotatedChecker.valid]
    rw [hnodes]
    cases hk : run (Nat.natToList ns) (some []) <;>
      cases ht : checkFrom c.nodes [] <;>
      simp only [hk,ht,Option.map_none,Option.map_some,Option.some.injEq] at hr
    · simp [hk,AnnotatedHeytingChecker.valid,AnnotatedLJChecker.valid,ht]
    · contradiction
    · contradiction
    · simp only [hk,Option.map_some,Option.getD_some]
      apply Bool.eq_iff_iff.mpr
      rw [optionEq_iff]
      simp only [AnnotatedHeytingChecker.valid,AnnotatedLJChecker.valid,ht,decide_eq_true_eq]
      have hidx : resultRaw q=c.resultIndex := by simp [resultRaw,hl]
      rw [hidx,Option.map_some,hg,←List.getElem?_map,hr,List.getElem?_map]
      exact ⟨fun h => hi (by simpa using h),fun h => by simp [h]⟩

/-- `NumericAnnotatedChecker.valid` is primitive recursive on all raw `Nat`
inputs across all 18 LJ rules and both certificate header modes. -/
theorem primrec_valid : Primrec NumericAnnotatedChecker.valid :=
  validRaw_primrec.of_eq validRaw_eq

/-- `NumericAnnotatedChecker.valid` is computable (corollary of
`primrec_valid`). -/
theorem computable_valid : Computable NumericAnnotatedChecker.valid := primrec_valid.to_comp

end PNP.NumericValidation
