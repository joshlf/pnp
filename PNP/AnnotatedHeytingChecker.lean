import PNP.AnnotatedLJChecker
import PNP.EffectiveWitnessSearch

/-!
# Annotated Heyting Arithmetic Proof Checker (`PNP.AnnotatedHeytingChecker`)

This module layers an explicit Heyting arithmetic (`HA`) axiom checker on top of
`PNP.AnnotatedLJChecker`. A `Certificate` specifies:
- a `mode` selecting either an existential goal `∃¹ c.matrixᴺ` or its
  double-negation stability schema `∼∼(∃¹ c.matrixᴺ) 🡒 ∃¹ c.matrixᴺ`,
- a single-variable arithmetic `matrix`,
- a list of syntactic `AxiomTag`s (base `PeanoMinus` / equality axioms or
  bounded successor-induction instances), and
- a topologically ordered list of `AnnotatedLJChecker.Node`s with a designated
  `resultIndex`.

No derivations or provability witnesses appear inside certificates: `valid` is a
Boolean checker over finite syntax, `sound` lifts acceptance to formal
provability `Heyting ⊢ conclusion c`, and `accepted_search_terminates` shows
that `EffectiveWitnessSearch.search` terminates on the corresponding PA search
matrix.

**Scope boundary:** This module defines only the typed finite-syntax checker.
Numerical Gödel encoding of certificates and the primitive-recursive total
validator are developed separately in `NumericAnnotatedChecker` and
`NumericValidation`.
-/
namespace PNP.AnnotatedHeytingChecker
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot
open Rewriting LawfulSyntacticRewriting

/-- Syntactic tags for the equality axioms of `ℒₒᵣ` and the base axioms of
`PeanoMinus`. Congruence tags carry only an actual language symbol and its
arity, never an axiom-membership proof. -/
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

/-- Reconstructs the concrete first-order arithmetic sentence named by a
`BaseTag`. -/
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

/-- Every sentence reconstructed by `BaseTag.formula` belongs to `PeanoMinus`. -/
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

/-- Syntactic tags for axioms of Heyting arithmetic (`Heyting`): either a base
`PeanoMinus` axiom read intuitionistically, or the universal closure of a
successor-induction instance whose body and parameter count `n` are given
explicitly as syntax. -/
inductive AxiomTag where
  | base (tag : BaseTag)
  | induction (n : Nat) (body : Semisentenceᵢ ℒₒᵣ (n+1))

namespace AxiomTag

/-- Reconstructs the intuitionistic `ℒₒᵣ`-sentence denoted by an `AxiomTag`. -/
def formula : AxiomTag → Sentenceᵢ ℒₒᵣ
  | .base tag => intuitionisticReading tag.formula
  | .induction _ body => ∀¹* boundedSuccInd body

/-- Every sentence reconstructed by `AxiomTag.formula` is an axiom of
`Heyting`. -/
theorem member (tag : AxiomTag) : tag.formula ∈ Heyting := by
  cases tag with
  | base tag => exact Or.inl ⟨tag.formula, tag.member, rfl⟩
  | induction n body => exact Or.inr ⟨n, body, rfl⟩

end AxiomTag

/-- Target goal shape for a Heyting certificate: either direct existential
provability (`existential`) or double-negation stability (`stability`). -/
inductive Mode where
  | existential
  | stability
  deriving DecidableEq

/-- A self-contained, syntax-only certificate for a Heyting arithmetic proof.
Typing `matrix` as `ArithmeticSemisentence 1` guarantees one bound variable and
no free variables; the target conclusion is reconstructed from `(mode, matrix)`
rather than reverse-parsed from the derivation nodes. -/
structure Certificate where
  mode : Mode
  matrix : ArithmeticSemisentence 1
  axioms : List AxiomTag
  nodes : List (AnnotatedLJChecker.Node ℒₒᵣ)
  resultIndex : Nat

/-- The intuitionistic target sentence reconstructed from a certificate's
`mode` and `matrix`: `∃¹ c.matrixᴺ` in existential mode, or
`∼∼(∃¹ c.matrixᴺ) 🡒 ∃¹ c.matrixᴺ` in stability mode. -/
def conclusion (c : Certificate) : Sentenceᵢ ℒₒᵣ :=
  match c.mode with
  | .existential => ∃¹ c.matrixᴺ
  | .stability => ∼∼(∃¹ c.matrixᴺ) 🡒 ∃¹ c.matrixᴺ

/-- The finite multiset of `Heyting` axioms declared in the certificate header. -/
def context (c : Certificate) : Multiset (Sentenceᵢ ℒₒᵣ) :=
  ↑(c.axioms.map AxiomTag.formula)

/-- The `LJ` sequent judgment that node `c.resultIndex` must establish: the
embedded certificate axioms on the left and the embedded target `conclusion` on
the right. -/
def goal (c : Certificate) : AnnotatedLJChecker.Judgment ℒₒᵣ :=
  ((context c).map Rewriting.emb, some (Rewriting.emb (conclusion c)))

/-- Decidable Boolean check that `c.nodes` is a valid topologically ordered `LJ`
derivation whose entry at `c.resultIndex` equals `goal c`. -/
def valid (c : Certificate) : Bool :=
  AnnotatedLJChecker.valid c.nodes c.resultIndex (goal c)

/-- Soundness of the Heyting certificate checker: acceptance (`valid c = true`)
reconstructs formal provability `Heyting ⊢ conclusion c` from the declared
axiom tags and checked `LJ` derivation, without taking any proof premise inside
the certificate. -/
theorem sound (c : Certificate) (hv : valid c = true) : Heyting ⊢ conclusion c := by
  obtain ⟨d⟩ := AnnotatedLJChecker.valid_sound c.nodes c.resultIndex (goal c) hv
  refine ⟨⟨context c, ?_, d⟩⟩
  intro A hA
  obtain ⟨tag, _, he⟩ := List.mem_map.mp (show A ∈ c.axioms.map AxiomTag.formula from hA)
  subst A
  exact tag.member

/-- The PA witness-search matrix corresponding to `c.mode`: `c.matrix` directly
in existential mode, or `EffectiveWitnessSearch.conditionalMatrix c.matrix` in
stability mode. -/
def searchMatrix (c : Certificate) : ArithmeticSemisentence 1 :=
  match c.mode with
  | .existential => c.matrix
  | .stability => EffectiveWitnessSearch.conditionalMatrix c.matrix

/-- On every accepted typed certificate (in either mode), the PA witness search
`EffectiveWitnessSearch.search` terminates on the Gödel code of `searchMatrix c`.
A total numeric witness extractor additionally requires the numeric parser and
computability theorem, which lie outside this module. -/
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

/-- A concrete two-node existential certificate for `∃ x, ⊤`: node `0` derives
`⊤` by `.verum`, and node `1` introduces the existential with closed witness
term `0`. -/
def truthCertificate : Certificate :=
  let r₀ : AnnotatedLJChecker.Rule ℒₒᵣ := .verum
  let r₁ : AnnotatedLJChecker.Rule ℒₒᵣ := .positiveExists 0
    (Rewriting.emb ((⊤ : ArithmeticSemisentence 1)ᴺ)) (‘0’ : SyntacticTerm ℒₒᵣ)
  { mode := .existential
    matrix := ⊤
    axioms := []
    nodes := [⟨r₀.conclusion, r₀, []⟩, ⟨r₁.conclusion, r₁, [0]⟩]
    resultIndex := 1 }

/-- Sanity check: `truthCertificate` is accepted by `valid`. -/
theorem truthCertificate_accepted : valid truthCertificate = true := by
  simp [valid, truthCertificate, AnnotatedLJChecker.valid, AnnotatedLJChecker.checkFrom,
    AnnotatedLJChecker.validNode, AnnotatedLJChecker.Rule.conclusion,
    AnnotatedLJChecker.Rule.premises, goal, context, conclusion,
    Semiformulaᵢ.verum_def, Semiformulaᵢ.neg_def]

/-- Sanity check: referencing the current (unchecked) node index `0` in an empty
prefix is rejected, confirming that premise indices can only point strictly
backward into already-validated nodes. -/
theorem self_reference_rejected :
    let r : AnnotatedLJChecker.Rule ℒₒᵣ := .positiveAnd 0 ⊤ ⊤
    AnnotatedLJChecker.validNode [] ⟨r.conclusion, r, [0,0]⟩ = false := by
  simp [AnnotatedLJChecker.validNode, AnnotatedLJChecker.Rule.premises]

end PNP.AnnotatedHeytingChecker
