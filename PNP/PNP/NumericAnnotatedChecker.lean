import PNP.NumericIntuitionisticSyntax
import PNP.AnnotatedHeytingChecker

/-!
# Numerical Codec, Validator, and Guarded Witness Search for Heyting Certificates

This module defines the raw `Nat`-level wire format for annotated Heyting
arithmetic proof certificates (`PNP.AnnotatedHeytingChecker.Certificate`), its
total executable validator (`valid : Nat → Bool`), and the guarded PA witness
search (`guardedSearch : Nat → Part Nat`).

## Wire Format

- **Contexts (`decodeContext`)**: `Nat.natToList q` of scope-0 intuitionistic
  formula codes, coerced to a `Multiset`.
- **Heads (`decodeHead`)**: `0` for an empty succedent (`some none`), or
  `toNat A + 1` for a single formula (`some (some A)`).
- **Judgments (`decodeJudgment`)**: 2-element list `[context, head]`.
- **Rules (`decodeRule`)**: tagged nodes `0..17` enumerating all 18
  constructors of `AnnotatedLJChecker.Rule ℒₒᵣ`.
- **Proof nodes (`decodeNode`)**: 3-element list `[claim, rule, refs]`.
- **Axiom tags (`decodeAxiom`)**: tag `0` with one base index `0..25`
  (`decodeBase`), or tag `1` with `[paramCount, closedBodyCode]`.
- **Certificates (`decodeCertificate`)**: 5-element list
  `[mode, matrix, axioms, nodes, resultIndex]`, where `mode ∈ {0, 1}` selects
  `.existential` or `.stability` and `matrix` is a classical
  `ArithmeticSemisentence 1`.

## Computability & Noncomputable Encoders

The noncomputable encoders (`contextCode`, `judgmentCode`, `ruleCode`,
`nodeCode`, `certificateCode`) use `Multiset.toList` solely to prove surjectivity
of the decoders (`decodeCertificate_code`); `valid` never invokes them.
Primitive recursiveness of `valid` is proved in `PNP.NumericValidation`, and
computability of `guardedSearch` is proved in `PNP.NumericSearchTotalizer`.
-/
namespace PNP.NumericAnnotatedChecker
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic Encodable
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open NumericIntuitionisticSyntax AnnotatedLJChecker AnnotatedHeytingChecker

variable {α : Type*}

/-- Monadic left-to-right list parser that applies `f` to every element of a
`List Nat` and fails with `none` if any element fails to parse. -/
def parseList (f : Nat → Option α) : List Nat → Option (List α)
  | [] => some []
  | x :: xs => do
    let a ← f x
    let rest ← parseList f xs
    return a :: rest

/-- Round-trip lemma: if `f` is a left inverse to `g`, then `parseList f`
inverts `List.map g`. -/
theorem parseList_map (f : Nat → Option α) (g : α → Nat)
    (h : ∀ a, f (g a) = some a) (l : List α) :
    parseList f (l.map g) = some l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [parseList, h, ih]

/-- `parseList f` is primitive recursive whenever the element parser `f` is
primitive recursive. -/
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

/-- Decodes a raw `Nat` into an antecedent multiset `LJ.Sequent ℒₒᵣ` by
parsing `Nat.natToList q` as scope-0 intuitionistic formulas. -/
def decodeContext (q : Nat) : Option (LJ.Sequent ℒₒᵣ) :=
  (parseList (ofNat (ξ := Nat) 0) (Nat.natToList q)).map (fun l => (l : Multiset _))

/-- Noncomputable right-inverse encoder for `decodeContext` choosing an
arbitrary list representative of `Γ` (used only in completeness proofs). -/
noncomputable def contextCode (Γ : LJ.Sequent ℒₒᵣ) : Nat :=
  listCode (Γ.toList.map toNat)

/-- Decoding `contextCode Γ` recovers `some Γ`. -/
@[simp] theorem decodeContext_code (Γ : LJ.Sequent ℒₒᵣ) :
    decodeContext (contextCode Γ) = some Γ := by
  simp [decodeContext, contextCode, parseList_map _ _ ofNat_toNat]

/-- Decodes a succedent `LJ.Head ℒₒᵣ`: `0` decodes to the empty succedent
(`some none`), while `d + 1` decodes `d` as a scope-0 formula, returning outer
`none` on parse failure. -/
def decodeHead (q : Nat) : Option (LJ.Head ℒₒᵣ) :=
  if q = 0 then some none else (ofNat (ξ := Nat) 0 (q-1)).map some

/-- `decodeHead` is primitive recursive. -/
theorem primrec_decodeHead : Primrec decodeHead := by
  have h : Primrec (ofNat (ξ := Nat) 0) := primrec_ofNat 0
  unfold decodeHead
  exact Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const 0))
    (Primrec.const _) (Primrec.option_map (h.comp (by primrec)) (by primrec))

/-- Encodes an `LJ.Head ℒₒᵣ`: `none ↦ 0` and `some A ↦ toNat A + 1`. -/
def headCode : LJ.Head ℒₒᵣ → Nat
  | none => 0
  | some A => toNat A + 1

/-- Decoding `headCode Ξ` recovers `some Ξ`. -/
@[simp] theorem decodeHead_code (Ξ : LJ.Head ℒₒᵣ) :
    decodeHead (headCode Ξ) = some Ξ := by
  cases Ξ <;> simp [decodeHead, headCode]

/-- Decodes a 2-element list `[context, head]` into a `Judgment ℒₒᵣ`. -/
def decodeJudgment (q : Nat) : Option (Judgment ℒₒᵣ) :=
  match Nat.natToList q with
  | [g,h] => do return (←decodeContext g, ←decodeHead h)
  | _ => none

/-- Noncomputable right-inverse encoder for `decodeJudgment`. -/
noncomputable def judgmentCode (j : Judgment ℒₒᵣ) : Nat :=
  listCode [contextCode j.1, headCode j.2]

/-- Decoding `judgmentCode j` recovers `some j`. -/
@[simp] theorem decodeJudgment_code (j : Judgment ℒₒᵣ) :
    decodeJudgment (judgmentCode j) = some j := by
  simp [decodeJudgment, judgmentCode]

/-- Decodes a tagged node code into one of the 18 constructors of
`AnnotatedLJChecker.Rule ℒₒᵣ` (tags `0..17`). Rejects `0`, unknown tags, wrong
field counts, and ill-scoped formula/term parameters. -/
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

/-- Noncomputable right-inverse encoder for `decodeRule` across all 18 LJ rules. -/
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

/-- Decoding `ruleCode r` recovers `some r`. -/
@[simp] theorem decodeRule_code (r : Rule ℒₒᵣ) : decodeRule (ruleCode r) = some r := by
  cases r <;> simp [ruleCode, node, decodeRule, fields]

/-- Decodes a 3-element list `[claim, rule, refs]` into an
`AnnotatedLJChecker.Node ℒₒᵣ`. -/
def decodeNode (q : Nat) : Option (AnnotatedLJChecker.Node ℒₒᵣ) :=
  match Nat.natToList q with
  | [claim, rule, refs] => do
    return ⟨←decodeJudgment claim, ←decodeRule rule, Nat.natToList refs⟩
  | _ => none

/-- Noncomputable right-inverse encoder for `decodeNode`. -/
noncomputable def nodeCode (n : AnnotatedLJChecker.Node ℒₒᵣ) : Nat :=
  listCode [judgmentCode n.claim, ruleCode n.rule, listCode n.references]

/-- Decoding `nodeCode n` recovers `some n`. -/
@[simp] theorem decodeNode_code (n : AnnotatedLJChecker.Node ℒₒᵣ) :
    decodeNode (nodeCode n) = some n := by
  simp [decodeNode, nodeCode]

/-- Decodes indices `0..25` into the 26 finite equality, function/relation
congruence, and arithmetic base axiom tags of `BaseTag`, returning `none` for
indices `≥ 26`. -/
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

/-- Encodes each `BaseTag` into its unique index in `0..25`. -/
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

/-- Decoding `baseCode b` recovers `some b`. -/
@[simp] theorem decodeBase_code (b : BaseTag) : decodeBase (baseCode b) = some b := by
  cases b with
  | funcExt f => cases f <;> rfl
  | relExt r => cases r <;> rfl
  | _ => rfl

/-- Decodes a raw axiom tag: tag `0` carries a `BaseTag` index, and tag `1`
carries `[n, A]` where `A` must parse as a closed intuitionistic formula at
scope `n + 1` (`ξ = Empty`). -/
def decodeAxiom (q : Nat) : Option AxiomTag :=
  if q = 0 then none else
    match (q-1).unpair.1, fields (q-1) with
    | 0, [b] => (decodeBase b).map AxiomTag.base
    | 1, [n,A] => (ofNat (ξ := Empty) (n+1) A).map (AxiomTag.induction n)
    | _, _ => none

/-- Encodes an `AxiomTag` as a tagged node (`0` for base axioms, `1` for
parameterized induction schemas). -/
def axiomCode : AxiomTag → Nat
  | .base b => node 0 [baseCode b]
  | .induction n A => node 1 [n, toNat A]

/-- Decoding `axiomCode a` recovers `some a`. -/
@[simp] theorem decodeAxiom_code (a : AxiomTag) : decodeAxiom (axiomCode a) = some a := by
  cases a <;> simp [decodeAxiom, axiomCode, node, fields]

/-- Decodes a certificate mode code: `0 ↦ .existential`, `1 ↦ .stability`. -/
def decodeMode : Nat → Option Mode
  | 0 => some .existential
  | 1 => some .stability
  | _ => none

/-- Encodes a certificate `Mode`: `.existential ↦ 0`, `.stability ↦ 1`. -/
def modeCode : Mode → Nat
  | .existential => 0
  | .stability => 1

/-- Decoding `modeCode m` recovers `some m`. -/
@[simp] theorem decodeMode_code (m : Mode) : decodeMode (modeCode m) = some m := by
  cases m <;> rfl

/-- Decodes a raw `Nat` into an `AnnotatedHeytingChecker.Certificate` from the
5-element list `[mode, matrix, axioms, nodes, resultIndex]`. The matrix is
decoded as a classical `ArithmeticSemisentence 1` (one bound variable, no free
variables). -/
def decodeCertificate (q : Nat) : Option Certificate :=
  match Nat.natToList q with
  | [m,A,as,ns,r] => do
    return ⟨←decodeMode m, ←decode A,
      ←parseList decodeAxiom (Nat.natToList as),
      ←parseList decodeNode (Nat.natToList ns), r⟩
  | _ => none

/-- Decoding classical `ArithmeticSemisentence 1` headers is primitive recursive
via Foundation's `Primcodable` instance. -/
theorem primrec_matrixParser : Primrec (decode : Nat → Option (ArithmeticSemisentence 1)) :=
  Primrec.decode

/-- Noncomputable right-inverse encoder covering every typed `Certificate`. -/
noncomputable def certificateCode (c : Certificate) : Nat :=
  listCode [modeCode c.mode, encode c.matrix,
    listCode (c.axioms.map axiomCode), listCode (c.nodes.map nodeCode), c.resultIndex]

/-- Every typed `Certificate` round-trips through `certificateCode` and
`decodeCertificate`. -/
@[simp] theorem decodeCertificate_code (c : Certificate) :
    decodeCertificate (certificateCode c) = some c := by
  simp [decodeCertificate, certificateCode,
    parseList_map _ _ decodeAxiom_code, parseList_map _ _ decodeNode_code]

/-- Total numerical validator for raw Heyting proof certificates: rejects every
malformed input with `false` and delegates parsed certificates to
`AnnotatedHeytingChecker.valid`. Proved primitive recursive in
`PNP.NumericValidation`. -/
def valid (q : Nat) : Bool :=
  match decodeCertificate q with
  | none => false
  | some c => AnnotatedHeytingChecker.valid c

/-- Canonical encoded classical matrix of a parsed certificate `q`, or `0` if
`decodeCertificate q = none`. -/
def matrixCode (q : Nat) : Nat :=
  match decodeCertificate q with
  | none => 0
  | some c => encode c.matrix

/-- Mode code (`0` or `1`) of a parsed certificate `q`, or `0` if
`decodeCertificate q = none`. -/
def mode (q : Nat) : Nat :=
  match decodeCertificate q with
  | none => 0
  | some c => modeCode c.mode

/-- Acceptance by `valid q` yields the parsed valid `Certificate` together with
its projected `matrixCode` and `mode`. -/
theorem accepted (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧ AnnotatedHeytingChecker.valid c = true ∧
      matrixCode q = encode c.matrix ∧ mode q = modeCode c.mode := by
  unfold valid at h
  cases hd : decodeCertificate q with
  | none => simp [hd] at h
  | some c => exact ⟨c, rfl, by simpa [hd] using h, by simp [matrixCode, hd], by simp [mode, hd]⟩

/-- Soundness: every numerically accepted certificate yields a Heyting
arithmetic derivation of `conclusion c`. -/
theorem accepted_sound (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧ PNP.StandardRoot.Heyting ⊢ conclusion c := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  exact ⟨c, hc, AnnotatedHeytingChecker.sound c hv⟩

/-- For every numerically accepted certificate `q`, the unbounded PA witness
search `EffectiveWitnessSearch.search (⌜searchMatrix c⌝)` terminates. -/
theorem accepted_search_terminates (q : Nat) (h : valid q = true) : ∃ c : Certificate,
    decodeCertificate q = some c ∧
    (EffectiveWitnessSearch.search (⌜searchMatrix c⌝ : Nat)).Dom := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  exact ⟨c, hc, AnnotatedHeytingChecker.accepted_search_terminates c hv⟩

/-- On every encoded certificate `certificateCode c`, `valid` agrees with
`AnnotatedHeytingChecker.valid c`. -/
theorem valid_code (c : Certificate) : valid (certificateCode c) = AnnotatedHeytingChecker.valid c := by
  simp [valid]

/-- Sanity witness: the encoded `truthCertificate` is accepted by `valid`. -/
theorem truth_code_accepted : valid (certificateCode truthCertificate) = true := by
  rw [valid_code]
  exact truthCertificate_accepted

/-- Sanity check: raw code `0` (empty list) is rejected by `valid`. -/
theorem malformed_zero_rejected : valid 0 = false := by
  simp [valid, decodeCertificate, Nat.natToList]

/-- Guarded PA witness search on raw certificate codes: returns `Part.some 0`
on malformed or rejected inputs, and runs
`EffectiveWitnessSearch.search (⌜searchMatrix c⌝)` (offset by `+ 1`) on
accepted certificates. Metatheoretic totality is proved by `guardedSearch_total`;
computability is proved in `PNP.NumericSearchTotalizer`. -/
noncomputable def guardedSearch (q : Nat) : Part Nat :=
  match decodeCertificate q with
  | none => Part.some 0
  | some c => if AnnotatedHeytingChecker.valid c then
      (EffectiveWitnessSearch.search (⌜searchMatrix c⌝ : Nat)).map Nat.succ
    else Part.some 0

/-- `guardedSearch q` terminates on every raw input `q : Nat`. -/
theorem guardedSearch_total (q : Nat) : (guardedSearch q).Dom := by
  cases hd : decodeCertificate q with
  | none => simp [guardedSearch, hd]
  | some c =>
    cases hv : AnnotatedHeytingChecker.valid c with
    | false => simp [guardedSearch, hd, hv]
    | true =>
      simpa [guardedSearch, hd, hv] using
        AnnotatedHeytingChecker.accepted_search_terminates c hv

/-- Whenever `valid q = false`, `guardedSearch q` returns `Part.some 0`. -/
theorem rejected_search_zero (q : Nat) (h : valid q = false) :
    guardedSearch q = Part.some 0 := by
  cases hd : decodeCertificate q with
  | none => simp [guardedSearch, hd]
  | some c =>
    have hv : AnnotatedHeytingChecker.valid c = false := by simpa [valid, hd] using h
    simp [guardedSearch, hd, hv]

/-- Every output `k ∈ guardedSearch q` of an accepted certificate has the form
`i + 1` where `i` satisfies `EffectiveWitnessSearch.Candidate ⌜searchMatrix c⌝ i`. -/
theorem accepted_search_result (q k : Nat) (h : valid q = true)
    (hk : k ∈ guardedSearch q) : ∃ c : Certificate, ∃ i : Nat,
      decodeCertificate q = some c ∧ k = i+1 ∧
      EffectiveWitnessSearch.Candidate (⌜searchMatrix c⌝ : Nat) i := by
  obtain ⟨c, hc, hv, _, _⟩ := accepted q h
  simp only [guardedSearch, hc, hv, ↓reduceIte] at hk
  obtain ⟨i, hi, he⟩ := (Part.mem_map_iff Nat.succ).mp hk
  exact ⟨c, i, hc, he.symm, EffectiveWitnessSearch.search_sound _ i hi⟩

end PNP.NumericAnnotatedChecker
