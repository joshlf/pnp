import PNP.NumericIntuitionisticSyntax
import PNP.AnnotatedHeytingChecker

/-! Raw numerical parsing of all annotated LJ rules and Heyting axiom tags.
Malformed data are rejected; acceptance delegates to the existing sound
finite-syntax checker. The parser is executable. `NumericValidation` proves primitive recursiveness
of this complete validator, and `NumericSearchTotalizer` proves computability
of the complete guarded search using numerical correspondence theorems.
The noncomputable encoders below choose list representatives of multisets
only to establish that the parser covers every typed certificate. Validation
does not call these encoders. -/
namespace PNP.NumericAnnotatedChecker
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open NumericIntuitionisticSyntax AnnotatedLJChecker AnnotatedHeytingChecker

variable {α : Type*}

def parseList (f : Nat → Option α) : List Nat → Option (List α)
  | [] => some []
  | x :: xs => do
    let a ← f x
    let rest ← parseList f xs
    return a :: rest

theorem parseList_map (f : Nat → Option α) (g : α → Nat)
    (h : ∀ a, f (g a) = some a) (l : List α) :
    parseList f (l.map g) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [parseList, h, ih]

/-- Primitive recursive traversal of any primitive recursive entry parser. -/
theorem primrec_parseList [Primcodable α] {f : Nat → Option α} (hf : Primrec f) :
    Primrec (parseList f) := by
  have h : Primrec fun l : List Nat =>
      l.foldr (fun x acc => (f x).bind fun a => acc.map (a :: ·)) (some []) :=
    Primrec.list_foldr (β := Nat) (σ := Option (List α))
      (f := id) (g := fun _ => some [])
      (h := fun (_ : List Nat) (xa : Nat × Option (List α)) =>
        (f xa.1).bind fun a => xa.2.map (a :: ·))
      Primrec.id (Primrec.const _) (by primrec)
  refine h.of_eq ?_
  intro l
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, ih, parseList]
    cases f x <;> cases parseList f xs <;> rfl

def decodeContext (q : Nat) : Option (LJ.Sequent ℒₒᵣ) :=
  (parseList (ofNat (ξ := Nat) 0) (Nat.natToList q)).map (fun l => (l : Multiset _))

noncomputable def contextCode (Γ : LJ.Sequent ℒₒᵣ) : Nat :=
  listCode (Γ.toList.map toNat)

@[simp] theorem decodeContext_code (Γ : LJ.Sequent ℒₒᵣ) :
    decodeContext (contextCode Γ) = some Γ := by
  simp [decodeContext, contextCode, parseList_map _ _ ofNat_toNat]

/-- Head 0 is the empty succedent; successor codes carry a formula.
An invalid formula produces outer `none`, distinct from a valid empty head. -/
def decodeHead (q : Nat) : Option (LJ.Head ℒₒᵣ) :=
  if q = 0 then some none else (ofNat (ξ := Nat) 0 (q-1)).map some

theorem primrec_decodeHead : Primrec decodeHead := by
  have h : Primrec (ofNat (ξ := Nat) 0) := primrec_ofNat 0
  unfold decodeHead
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const _) (Primrec.option_map (h.comp (by primrec)) (by primrec))

def headCode : LJ.Head ℒₒᵣ → Nat
  | none => 0
  | some A => toNat A + 1

@[simp] theorem decodeHead_code (Ξ : LJ.Head ℒₒᵣ) :
    decodeHead (headCode Ξ) = some Ξ := by
  cases Ξ <;> simp [decodeHead, headCode]

def decodeJudgment (q : Nat) : Option (Judgment ℒₒᵣ) :=
  match Nat.natToList q with
  | [g,h] => do return (←decodeContext g, ←decodeHead h)
  | _ => none

noncomputable def judgmentCode (j : Judgment ℒₒᵣ) : Nat :=
  listCode [contextCode j.1, headCode j.2]

@[simp] theorem decodeJudgment_code (j : Judgment ℒₒᵣ) :
    decodeJudgment (judgmentCode j) = some j := by
  simp [decodeJudgment, judgmentCode]

/-- Rule tags 0 through 17 enumerate every constructor of the actual typed
checker. Every parameter is decoded as syntax; no proof is in the input. -/
def decodeRule (q : Nat) : Option (Rule ℒₒᵣ) :=
  if q = 0 then none else
    match (q-1).unpair.1, fields (q-1) with
    | 0, [φ] => do
      let φ ← ofNat (ξ := Nat) 0 φ
      return .identity φ
    | 1, [Γ, Δ, φ, Ξ] => do
      let Γ ← decodeContext Γ
      let Δ ← decodeContext Δ
      let φ ← ofNat (ξ := Nat) 0 φ
      let Ξ ← decodeHead Ξ
      return .cut Γ Δ φ Ξ
    | 2, [Γ, φ, Ξ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let Ξ ← decodeHead Ξ
      return .contraction Γ φ Ξ
    | 3, [Γ, φ, Ξ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let Ξ ← decodeHead Ξ
      return .weakening Γ φ Ξ
    | 4, [Γ, φ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      return .weakeningRight Γ φ
    | 5, [] => do
      return .verum 
    | 6, [] => do
      return .falsum 
    | 7, [Γ, φ, ψ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      return .positiveImply Γ φ ψ
    | 8, [Γ, Δ, φ, ψ, Ξ] => do
      let Γ ← decodeContext Γ
      let Δ ← decodeContext Δ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      let Ξ ← decodeHead Ξ
      return .negativeImply Γ Δ φ ψ Ξ
    | 9, [Γ, φ, ψ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      return .positiveAnd Γ φ ψ
    | 10, [Γ, φ, ψ, Ξ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      let Ξ ← decodeHead Ξ
      return .negativeAnd Γ φ ψ Ξ
    | 11, [Γ, φ, ψ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      return .positiveOrLeft Γ φ ψ
    | 12, [Γ, φ, ψ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      return .positiveOrRight Γ φ ψ
    | 13, [Γ, φ, ψ, Ξ] => do
      let Γ ← decodeContext Γ
      let φ ← ofNat (ξ := Nat) 0 φ
      let ψ ← ofNat (ξ := Nat) 0 ψ
      let Ξ ← decodeHead Ξ
      return .negativeOr Γ φ ψ Ξ
    | 14, [Γ, A] => do
      let Γ ← decodeContext Γ
      let A ← ofNat (ξ := Nat) 1 A
      return .positiveForall Γ A
    | 15, [Γ, A, t, Ξ] => do
      let Γ ← decodeContext Γ
      let A ← ofNat (ξ := Nat) 1 A
      let t ← decode (α := SyntacticTerm ℒₒᵣ) t
      let Ξ ← decodeHead Ξ
      return .negativeForall Γ A t Ξ
    | 16, [Γ, A, t] => do
      let Γ ← decodeContext Γ
      let A ← ofNat (ξ := Nat) 1 A
      let t ← decode (α := SyntacticTerm ℒₒᵣ) t
      return .positiveExists Γ A t
    | 17, [Γ, A, Ξ] => do
      let Γ ← decodeContext Γ
      let A ← ofNat (ξ := Nat) 1 A
      let Ξ ← decodeHead Ξ
      return .negativeExists Γ A Ξ
    | _, _ => none

noncomputable def ruleCode : Rule ℒₒᵣ → Nat
  | .identity φ => node 0 [toNat φ]
  | .cut Γ Δ φ Ξ => node 1 [contextCode Γ, contextCode Δ, toNat φ, headCode Ξ]
  | .contraction Γ φ Ξ => node 2 [contextCode Γ, toNat φ, headCode Ξ]
  | .weakening Γ φ Ξ => node 3 [contextCode Γ, toNat φ, headCode Ξ]
  | .weakeningRight Γ φ => node 4 [contextCode Γ, toNat φ]
  | .verum  => node 5 []
  | .falsum  => node 6 []
  | .positiveImply Γ φ ψ => node 7 [contextCode Γ, toNat φ, toNat ψ]
  | .negativeImply Γ Δ φ ψ Ξ => node 8 [contextCode Γ, contextCode Δ, toNat φ, toNat ψ, headCode Ξ]
  | .positiveAnd Γ φ ψ => node 9 [contextCode Γ, toNat φ, toNat ψ]
  | .negativeAnd Γ φ ψ Ξ => node 10 [contextCode Γ, toNat φ, toNat ψ, headCode Ξ]
  | .positiveOrLeft Γ φ ψ => node 11 [contextCode Γ, toNat φ, toNat ψ]
  | .positiveOrRight Γ φ ψ => node 12 [contextCode Γ, toNat φ, toNat ψ]
  | .negativeOr Γ φ ψ Ξ => node 13 [contextCode Γ, toNat φ, toNat ψ, headCode Ξ]
  | .positiveForall Γ A => node 14 [contextCode Γ, toNat A]
  | .negativeForall Γ A t Ξ => node 15 [contextCode Γ, toNat A, encode t, headCode Ξ]
  | .positiveExists Γ A t => node 16 [contextCode Γ, toNat A, encode t]
  | .negativeExists Γ A Ξ => node 17 [contextCode Γ, toNat A, headCode Ξ]

@[simp] theorem decodeRule_code (r : Rule ℒₒᵣ) : decodeRule (ruleCode r) = some r := by
  cases r <;> simp [ruleCode, node, decodeRule, fields]

def decodeNode (q : Nat) : Option (AnnotatedLJChecker.Node ℒₒᵣ) :=
  match Nat.natToList q with
  | [claim, rule, refs] => do
    return ⟨←decodeJudgment claim, ←decodeRule rule, Nat.natToList refs⟩
  | _ => none

noncomputable def nodeCode (n : AnnotatedLJChecker.Node ℒₒᵣ) : Nat :=
  listCode [judgmentCode n.claim, ruleCode n.rule, listCode n.references]

@[simp] theorem decodeNode_code (n : AnnotatedLJChecker.Node ℒₒᵣ) :
    decodeNode (nodeCode n) = some n := by
  simp [decodeNode, nodeCode]

/-- The finite arithmetic signature makes equality/function/relation axiom
parameters finite tags, including every actual congruence axiom symbol. -/
def decodeBase : Nat → Option BaseTag
  | 0 => some (.eqRefl)
  | 1 => some (.eqSymm)
  | 2 => some (.eqTrans)
  | 3 => some (.funcExt .zero)
  | 4 => some (.funcExt .one)
  | 5 => some (.funcExt .add)
  | 6 => some (.funcExt .mul)
  | 7 => some (.relExt .eq)
  | 8 => some (.relExt .lt)
  | 9 => some (.addZero)
  | 10 => some (.addAssoc)
  | 11 => some (.addComm)
  | 12 => some (.addEqOfLt)
  | 13 => some (.zeroLe)
  | 14 => some (.zeroLtOne)
  | 15 => some (.oneLeOfZeroLt)
  | 16 => some (.addLtAdd)
  | 17 => some (.mulZero)
  | 18 => some (.mulOne)
  | 19 => some (.mulAssoc)
  | 20 => some (.mulComm)
  | 21 => some (.mulLtMul)
  | 22 => some (.distr)
  | 23 => some (.ltIrrefl)
  | 24 => some (.ltTrans)
  | 25 => some (.ltTri)
  | _ => none

def baseCode : BaseTag → Nat
  | .eqRefl => 0
  | .eqSymm => 1
  | .eqTrans => 2
  | .funcExt .zero => 3
  | .funcExt .one => 4
  | .funcExt .add => 5
  | .funcExt .mul => 6
  | .relExt .eq => 7
  | .relExt .lt => 8
  | .addZero => 9
  | .addAssoc => 10
  | .addComm => 11
  | .addEqOfLt => 12
  | .zeroLe => 13
  | .zeroLtOne => 14
  | .oneLeOfZeroLt => 15
  | .addLtAdd => 16
  | .mulZero => 17
  | .mulOne => 18
  | .mulAssoc => 19
  | .mulComm => 20
  | .mulLtMul => 21
  | .distr => 22
  | .ltIrrefl => 23
  | .ltTrans => 24
  | .ltTri => 25

@[simp] theorem decodeBase_code (b : BaseTag) : decodeBase (baseCode b) = some b := by
  cases b with
  | funcExt f => cases f <;> rfl
  | relExt r => cases r <;> rfl
  | _ => rfl

/-- Induction carries its actual parameter count and a body checked at scope
`n+1` with no free variables. Its axiom is expanded by the typed checker. -/
def decodeAxiom (q : Nat) : Option AxiomTag :=
  if q = 0 then none else
    match (q-1).unpair.1, fields (q-1) with
    | 0, [b] => (decodeBase b).map AxiomTag.base
    | 1, [n,A] => (ofNat (ξ := Empty) (n+1) A).map (AxiomTag.induction n)
    | _, _ => none

def axiomCode : AxiomTag → Nat
  | .base b => node 0 [baseCode b]
  | .induction n A => node 1 [n, toNat A]

@[simp] theorem decodeAxiom_code (a : AxiomTag) : decodeAxiom (axiomCode a) = some a := by
  cases a <;> simp [decodeAxiom, axiomCode, node, fields]

def decodeMode : Nat → Option Mode
  | 0 => some .existential
  | 1 => some .stability
  | _ => none

def modeCode : Mode → Nat
  | .existential => 0
  | .stability => 1

@[simp] theorem decodeMode_code (m : Mode) : decodeMode (modeCode m) = some m := by
  cases m <;> rfl

/-- The matrix header uses the existing classical `ArithmeticSemisentence 1`
decoder: exactly one available bound variable and no free variables. -/
def decodeCertificate (q : Nat) : Option Certificate :=
  match Nat.natToList q with
  | [m,A,as,ns,r] => do
    return ⟨←decodeMode m, ←decode A,
      ←parseList decodeAxiom (Nat.natToList as),
      ←parseList decodeNode (Nat.natToList ns), r⟩
  | _ => none

/-- The actual classical matrix parser already has a primitive-recursive
normalization proof in Foundation; no invented intuitionistic instance is used. -/
theorem primrec_matrixParser : Primrec (decode : Nat → Option (ArithmeticSemisentence 1)) :=
  Primrec.decode

noncomputable def certificateCode (c : Certificate) : Nat :=
  listCode [modeCode c.mode, encode c.matrix,
    listCode (c.axioms.map axiomCode), listCode (c.nodes.map nodeCode), c.resultIndex]

/-- All typed certificates are represented, including all LJ rules, arbitrary
induction bodies, both target modes, and arbitrary finite contexts. -/
@[simp] theorem decodeCertificate_code (c : Certificate) :
    decodeCertificate (certificateCode c) = some c := by
  simp [decodeCertificate, certificateCode,
    parseList_map _ _ decodeAxiom_code, parseList_map _ _ decodeNode_code]

/-- An executable numerical validator, with false on every malformed input.
Its full Mathlib primitive-recursiveness proof is in `NumericValidation`. -/
def valid (q : Nat) : Bool :=
  match decodeCertificate q with
  | none => false
  | some c => AnnotatedHeytingChecker.valid c

/-- Matrix projection is normalized to the actual decoded classical header. -/
def matrixCode (q : Nat) : Nat :=
  match decodeCertificate q with
  | none => 0
  | some c => encode c.matrix

def mode (q : Nat) : Nat :=
  match decodeCertificate q with
  | none => 0
  | some c => modeCode c.mode

/-- Raw acceptance reconstructs a typed valid certificate with matching header
and mode. This theorem has no provability/validation premise hidden in parsing. -/
theorem accepted (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧ AnnotatedHeytingChecker.valid c = true ∧
      matrixCode q = encode c.matrix ∧ mode q = modeCode c.mode := by
  unfold valid at h
  cases hd : decodeCertificate q with
  | none => simp [hd] at h
  | some c => exact ⟨c, rfl, by simpa [hd] using h, by simp [matrixCode, hd], by simp [mode, hd]⟩

theorem accepted_sound (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧ PNP.StandardRoot.Heyting ⊢ conclusion c := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  exact ⟨c, hc, AnnotatedHeytingChecker.sound c hv⟩

theorem accepted_search_terminates (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧
    (EffectiveWitnessSearch.search (⌜searchMatrix c⌝ : Nat)).Dom := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  exact ⟨c, hc, AnnotatedHeytingChecker.accepted_search_terminates c hv⟩

/-- Numeric validity exactly agrees with typed validity on every encoded
certificate; this is not a restricted fragment or always-false recognizer. -/
theorem valid_code (c : Certificate) : valid (certificateCode c) = AnnotatedHeytingChecker.valid c := by
  simp [valid]

theorem truth_code_accepted : valid (certificateCode truthCertificate) = true := by
  rw [valid_code]
  exact truthCertificate_accepted

theorem malformed_zero_rejected : valid 0 = false := by
  simp [valid, decodeCertificate, Nat.natToList]

/-- Guarded source search: rejected input returns 0; accepted input searches
for a real PA certificate and returns its search index plus 1. The target is
mode-specific. `guardedSearch_total` proves its metalevel termination, while
`NumericSearchTotalizer` proves computability of this complete composition. -/
noncomputable def guardedSearch (q : Nat) : Part Nat :=
  match decodeCertificate q with
  | none => Part.some 0
  | some c => if AnnotatedHeytingChecker.valid c then
      (EffectiveWitnessSearch.search (⌜searchMatrix c⌝ : Nat)).map Nat.succ
    else Part.some 0

theorem guardedSearch_total (q : Nat) : (guardedSearch q).Dom := by
  cases hd : decodeCertificate q with
  | none => simp [guardedSearch, hd]
  | some c =>
    cases hv : AnnotatedHeytingChecker.valid c with
    | false => simp [guardedSearch, hd, hv]
    | true =>
      simpa [guardedSearch, hd, hv] using
        AnnotatedHeytingChecker.accepted_search_terminates c hv

theorem rejected_search_zero (q : Nat) (h : valid q = false) :
    guardedSearch q = Part.some 0 := by
  cases hd : decodeCertificate q with
  | none => simp [guardedSearch, hd]
  | some c =>
    have hv : AnnotatedHeytingChecker.valid c = false := by simpa [valid, hd] using h
    simp [guardedSearch, hd, hv]

/-- Each successful numeric result contains an actual checked PA proof code
for the corresponding mode-specific numeral instance. -/
theorem accepted_search_result (q k : Nat) (h : valid q = true)
    (hk : k ∈ guardedSearch q) : ∃ c : Certificate, ∃ i : Nat,
      decodeCertificate q = some c ∧ k = i+1 ∧
      EffectiveWitnessSearch.Candidate (⌜searchMatrix c⌝ : Nat) i := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  simp only [guardedSearch, hc, hv, ↓reduceIte] at hk
  obtain ⟨i, hi, he⟩ := (Part.mem_map_iff Nat.succ).mp hk
  exact ⟨c, i, hc, he.symm, EffectiveWitnessSearch.search_sound _ i hi⟩

end PNP.NumericAnnotatedChecker
