import PNP.AnnotatedLJChecker
import PNP.EffectiveWitnessSearch

/-! Annotated finite Heyting proof validation with explicit arithmetic matrix
headers and genuine axiom tags. The checker consumes no supplied derivations
or provability witnesses. The numerical encoding and its full primitive-recursive validator are developed
separately in `NumericAnnotatedChecker` and `NumericValidation`. -/
namespace PNP.AnnotatedHeytingChecker
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot
open Rewriting LawfulSyntacticRewriting

/-- Each base tag reconstructs the concrete axiom. Congruence tags carry only
an actual language symbol and its arity, never an axiom-membership proof. -/
inductive BaseTag where
  | eqRefl | eqSymm | eqTrans
  | funcExt {k : Nat} (f : (ℒₒᵣ).Func k)
  | relExt {k : Nat} (r : (ℒₒᵣ).Rel k)
  | addZero
  | addAssoc
  | addComm
  | addEqOfLt
  | zeroLe
  | zeroLtOne
  | oneLeOfZeroLt
  | addLtAdd
  | mulZero
  | mulOne
  | mulAssoc
  | mulComm
  | mulLtMul
  | distr
  | ltIrrefl
  | ltTrans
  | ltTri

namespace BaseTag

def formula : BaseTag → ArithmeticSentence
  | .eqRefl => Theory.Eq.refl ℒₒᵣ
  | .eqSymm => Theory.Eq.symm ℒₒᵣ
  | .eqTrans => Theory.Eq.trans ℒₒᵣ
  | .funcExt f => Theory.Eq.funcExt f
  | .relExt r => Theory.Eq.relExt r
  | .addZero => PeanoMinus.Axiom.addZero
  | .addAssoc => PeanoMinus.Axiom.addAssoc
  | .addComm => PeanoMinus.Axiom.addComm
  | .addEqOfLt => PeanoMinus.Axiom.addEqOfLt
  | .zeroLe => PeanoMinus.Axiom.zeroLe
  | .zeroLtOne => PeanoMinus.Axiom.zeroLtOne
  | .oneLeOfZeroLt => PeanoMinus.Axiom.oneLeOfZeroLt
  | .addLtAdd => PeanoMinus.Axiom.addLtAdd
  | .mulZero => PeanoMinus.Axiom.mulZero
  | .mulOne => PeanoMinus.Axiom.mulOne
  | .mulAssoc => PeanoMinus.Axiom.mulAssoc
  | .mulComm => PeanoMinus.Axiom.mulComm
  | .mulLtMul => PeanoMinus.Axiom.mulLtMul
  | .distr => PeanoMinus.Axiom.distr
  | .ltIrrefl => PeanoMinus.Axiom.ltIrrefl
  | .ltTrans => PeanoMinus.Axiom.ltTrans
  | .ltTri => PeanoMinus.Axiom.ltTri

theorem member (tag : BaseTag) : tag.formula ∈ PeanoMinus := by
  cases tag with
  | eqRefl => exact PeanoMinus.equal _ Theory.eqAxiom.refl
  | eqSymm => exact PeanoMinus.equal _ Theory.eqAxiom.symm
  | eqTrans => exact PeanoMinus.equal _ Theory.eqAxiom.trans
  | funcExt f => exact PeanoMinus.equal _ (Theory.eqAxiom.funcExt f)
  | relExt r => exact PeanoMinus.equal _ (Theory.eqAxiom.relExt r)
  | addZero => exact PeanoMinus.addZero
  | addAssoc => exact PeanoMinus.addAssoc
  | addComm => exact PeanoMinus.addComm
  | addEqOfLt => exact PeanoMinus.addEqOfLt
  | zeroLe => exact PeanoMinus.zeroLe
  | zeroLtOne => exact PeanoMinus.zeroLtOne
  | oneLeOfZeroLt => exact PeanoMinus.oneLeOfZeroLt
  | addLtAdd => exact PeanoMinus.addLtAdd
  | mulZero => exact PeanoMinus.mulZero
  | mulOne => exact PeanoMinus.mulOne
  | mulAssoc => exact PeanoMinus.mulAssoc
  | mulComm => exact PeanoMinus.mulComm
  | mulLtMul => exact PeanoMinus.mulLtMul
  | distr => exact PeanoMinus.distr
  | ltIrrefl => exact PeanoMinus.ltIrrefl
  | ltTrans => exact PeanoMinus.ltTrans
  | ltTri => exact PeanoMinus.ltTri

end BaseTag

/-- The induction body and its bounded-parameter count are explicit syntax. -/
inductive AxiomTag where
  | base (tag : BaseTag)
  | induction (n : Nat) (body : Semisentenceᵢ ℒₒᵣ (n+1))

namespace AxiomTag

def formula : AxiomTag → Sentenceᵢ ℒₒᵣ
  | .base tag => intuitionisticReading tag.formula
  | .induction _ body => ∀¹* boundedSuccInd body

theorem member (tag : AxiomTag) : tag.formula ∈ Heyting := by
  cases tag with
  | base tag => exact Or.inl ⟨tag.formula, tag.member, rfl⟩
  | induction n body => exact Or.inr ⟨n, body, rfl⟩

end AxiomTag

inductive Mode where
  | existential
  | stability
  deriving DecidableEq

/-- Matrix typing guarantees one available bound variable and no free variables.
The root formula is reconstructed from this header, not reverse-parsed. -/
structure Certificate where
  mode : Mode
  matrix : ArithmeticSemisentence 1
  axioms : List AxiomTag
  nodes : List (AnnotatedLJChecker.Node ℒₒᵣ)
  resultIndex : Nat

def conclusion (c : Certificate) : Sentenceᵢ ℒₒᵣ :=
  match c.mode with
  | .existential => ∃¹ c.matrixᴺ
  | .stability => ∼∼(∃¹ c.matrixᴺ) 🡒 ∃¹ c.matrixᴺ

def context (c : Certificate) : Multiset (Sentenceᵢ ℒₒᵣ) :=
  ↑(c.axioms.map AxiomTag.formula)

def goal (c : Certificate) : AnnotatedLJChecker.Judgment ℒₒᵣ :=
  ((context c).map Rewriting.emb, some (Rewriting.emb (conclusion c)))

def valid (c : Certificate) : Bool :=
  AnnotatedLJChecker.valid c.nodes c.resultIndex (goal c)

/-- Acceptance reconstructs actual Heyting provability, not just validity in
a model. No theorem-specific proof premise is part of the certificate. -/
theorem sound (c : Certificate) (hv : valid c = true) : Heyting ⊢ conclusion c := by
  obtain ⟨d⟩ := AnnotatedLJChecker.valid_sound c.nodes c.resultIndex (goal c) hv
  refine ⟨⟨context c, ?_, d⟩⟩
  intro A hA
  obtain ⟨tag, _, he⟩ := List.mem_map.mp (show A ∈ c.axioms.map AxiomTag.formula from hA)
  subst A
  exact tag.member

/-- The target PA search matrix is determined by the same explicit mode. -/
def searchMatrix (c : Certificate) : ArithmeticSemisentence 1 :=
  match c.mode with
  | .existential => c.matrix
  | .stability => EffectiveWitnessSearch.conditionalMatrix c.matrix

/-- The existing actual PA proof search terminates on every accepted typed
certificate in either mode. A total numeric extractor still requires the
numeric parser and computability theorem, absent from this module. -/
theorem accepted_search_terminates (c : Certificate) (hv : valid c = true) :
    (EffectiveWitnessSearch.search (⌜searchMatrix c⌝ : Nat)).Dom := by
  have hs := sound c hv
  cases hm : c.mode with
  | existential =>
      simp only [searchMatrix, hm]
      apply (EffectiveWitnessSearch.search_domain_iff_heyting c.matrix).mpr
      simpa [conclusion, hm] using hs
  | stability =>
      simp only [searchMatrix, hm]
      apply (EffectiveWitnessSearch.conditional_search_domain_iff_stability c.matrix).mpr
      simpa [conclusion, hm] using hs

/-- A concrete accepted two-node existential proof: verum followed by the
actual existential-introduction rule with the closed zero witness. -/
def truthCertificate : Certificate :=
  let r₀ : AnnotatedLJChecker.Rule ℒₒᵣ := .verum
  let r₁ : AnnotatedLJChecker.Rule ℒₒᵣ := .positiveExists 0
    (Rewriting.emb ((⊤ : ArithmeticSemisentence 1)ᴺ)) (‘0’ : SyntacticTerm ℒₒᵣ)
  { mode := .existential
    matrix := ⊤
    axioms := []
    nodes := [⟨r₀.conclusion, r₀, []⟩, ⟨r₁.conclusion, r₁, [0]⟩]
    resultIndex := 1 }

theorem truthCertificate_accepted : valid truthCertificate = true := by
  simp [valid, truthCertificate, AnnotatedLJChecker.valid, AnnotatedLJChecker.checkFrom,
    AnnotatedLJChecker.validNode, AnnotatedLJChecker.Rule.conclusion,
    AnnotatedLJChecker.Rule.premises, goal, context, conclusion,
    Semiformulaᵢ.verum_def, Semiformulaᵢ.neg_def]

/-- Referencing the first node itself is rejected: every premise reference
must address the already checked prefix. -/
theorem self_reference_rejected :
    let r : AnnotatedLJChecker.Rule ℒₒᵣ := .positiveAnd 0 ⊤ ⊤
    AnnotatedLJChecker.validNode [] ⟨r.conclusion, r, [0,0]⟩ = false := by
  simp [AnnotatedLJChecker.validNode, AnnotatedLJChecker.Rule.premises]

end PNP.AnnotatedHeytingChecker
