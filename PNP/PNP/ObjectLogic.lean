import Foundation.FirstOrder.LJ.GoedelGentzen

/-!
Object-language proof operations used by the thread's stability arguments.
All conclusions below are statements about Foundation's actual finite LJ
proof objects. `Theoryᵢ L` is NOT a predicate on Lean propositions. This
module does not identify an arbitrary theory with Heyting arithmetic.
-/

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ

variable {L : Language} [L.DecidableEq]

/-- Modus ponens, retaining the actual finite lists of used axioms. -/
def mp {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (di : T.Proof (p 🡒 q)) (dp : T.Proof p) : T.Proof q := by
  refine ⟨di.axioms + dp.axioms, ?_, ?_⟩
  · intro r hr
    rcases Multiset.mem_add.mp hr with hr | hr
    · exact di.axioms_mem r hr
    · exact dp.axioms_mem r hr
  · let Γ : LJ.Sequent L := (di.axioms + dp.axioms).map Rewriting.emb
    have tΓ : Γ.Traversal := by
      exact (di.derivation.traversal.add dp.derivation.traversal).cast (by simp [Γ])
    have hi : Γ ⊢ᴸᴶ¹ ((p 🡒 q : Sentenceᵢ L) : Propositionᵢ L) :=
      di.derivation.contra tΓ (by intro r hr; simp [Γ, hr])
    have hp : Γ ⊢ᴸᴶ¹ (p : Propositionᵢ L) :=
      dp.derivation.contra tΓ (by intro r hr; simp [Γ, hr])
    exact LJ.Derivation.modusPonens (hi.cast (heq := rfl)) hp

/-- A theorem remains derivable under an extra object-language antecedent. -/
def implyOfProof {T : Theoryᵢ L} {p q : Sentenceᵢ L}
    (dq : T.Proof q) : T.Proof (p 🡒 q) :=
  ⟨dq.axioms, dq.axioms_mem,
    LJ.Derivation.positiveImply (dq.derivation.weakening (φ := (p : Propositionᵢ L)))⟩

/-- Double-negation introduction is a transformation of LJ derivations. -/
def doubleNegationIntro {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (d : T.Proof p) : T.Proof (∼∼p) :=
  ⟨d.axioms, d.axioms_mem, LJ.Derivation.dni d.derivation⟩

/-- A refutation yields stability by intuitionistic explosion. -/
def stabilityOfRefutation {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (d : T.Proof (∼p)) : T.Proof (∼∼p 🡒 p) := by
  refine ⟨d.axioms, d.axioms_mem, ?_⟩
  apply LJ.Derivation.positiveImply
  exact (LJ.Derivation.negativeNeg d.derivation).weakeningRight.cast
    (heq := rfl)

/-- R03's logical core: once double-negation is proved, stability is
    equivalent to a proof of the original sentence. -/
theorem stability_iff_provable {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (hnn : Nonempty (T.Proof (∼∼p))) :
    Nonempty (T.Proof (∼∼p 🡒 p)) ↔ Nonempty (T.Proof p) := by
  constructor
  · rintro ⟨hs⟩
    rcases hnn with ⟨hd⟩
    exact ⟨mp hs hd⟩
  · rintro ⟨hp⟩
    exact ⟨implyOfProof hp⟩

/-- No object proof of stability exists if double negation is provable
    but the original sentence is not. Applies to O07 once its arithmetic
    hypotheses have actually been constructed. -/
theorem not_stable {T : Theoryᵢ L} {p : Sentenceᵢ L}
    (hnn : Nonempty (T.Proof (∼∼p)))
    (hn : ¬ Nonempty (T.Proof p)) :
    ¬ Nonempty (T.Proof (∼∼p 🡒 p)) :=
  fun hs => hn ((stability_iff_provable hnn).mp hs)

/-- Pure first-order negative translation with an explicit sequent of
    hypotheses. The translated target is syntax, never Lean's `¬¬`. -/
def translateSequent {Γ : LK.Sequent L} {p : Proposition L}
    (d : ⊢ᴸᴷ¹ Γ + ⦃p⦄) : (∼Γ)ᴺ ⊢ᴸᴶ¹ pᴺ :=
  LJ.Derivation.cutOne (LK.Derivation.deductNeg (LK.Derivation.gödelGentzen d))
    (LJ.Derivation.negDoubleNegation' p).1

/-- Negative formulas are stable inside LJ, as proof objects. -/
def negativeStable (p : Propositionᵢ L) (h : p.IsNegative) :
    (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (∼∼p 🡒 p : Propositionᵢ L) :=
  LJ.Derivation.positiveImply
    ((LJ.Derivation.dneOfNegative h).cast (by simp))

end PNP.ObjectLogic

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

variable {L : Language} [L.DecidableEq]

/-- An actual object-language finite disjunction (empty case is false). -/
def disjunction : List (Propositionᵢ L) → Propositionᵢ L
  | [] => ⊥
  | p :: ps => p ⋎ disjunction ps

/-- Case analysis consumes ONE proof of an object-language disjunction.
It does not assume a meta-level disjunction of individual proofs. This is the
logical half of I.7; constructing the branch derivations with verified
polynomial machine costs is a separate obligation. -/
def finiteCases {Γ : LJ.Sequent L} (tΓ : Γ.Traversal) (r : Propositionᵢ L)
    (ps : List (Propositionᵢ L))
    (branches : ∀ p, p ∈ ps → Γ + ⦃p⦄ ⊢ᴸᴶ¹ r) :
    Γ + ⦃disjunction ps⦄ ⊢ᴸᴶ¹ r := by
  induction ps with
  | nil =>
      exact LJ.Derivation.contra LJ.Derivation.falsum.weakeningRight
        (tΓ.succ ⊥) (by simp [disjunction])
  | cons p ps ih =>
      exact LJ.Derivation.negativeOr
        (branches p (by simp))
        (ih (fun q hq => branches q (by simp [hq])))

/-- A single disjunction proof and valid per-branch derivations yield the
combined conclusion, with no witness-selection principle. -/
def eliminateFiniteDisjunction {Γ : LJ.Sequent L} (r : Propositionᵢ L)
    (ps : List (Propositionᵢ L))
    (d : Γ ⊢ᴸᴶ¹ disjunction ps)
    (branches : ∀ p, p ∈ ps → Γ + ⦃p⦄ ⊢ᴸᴶ¹ r) : Γ ⊢ᴸᴶ¹ r := by
  have dc : Γ + Γ ⊢ᴸᴶ¹ r :=
    LJ.Derivation.cut d (finiteCases d.traversal r ps branches)
  exact dc.contra d.traversal (by intro p hp; simpa using hp)

end PNP.ObjectLogic

namespace PNP.ObjectLogic
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder

/-- Classical counterpart of finite case analysis. The premise is one
object-language disjunction, with a proof of the combined target under each
disjunct. Thus no classical disjunction property is smuggled into I.7. -/
theorem classicalFiniteImplication {L : Language} (T : Theory L)
    (ps : List (Sentence L)) (r : Sentence L)
    (branches : ∀ p, p ∈ ps → T ⊢ p 🡒 r) : T ⊢ ps.disj 🡒 r := by
  induction ps with
  | nil => exact Entailment.efq
  | cons p ps ih =>
    exact Entailment.CA_of_C_of_C (branches p (by simp))
      (ih (fun q hq => branches q (by simp [hq])))

/-- This works in PA when T is PA. The still-missing algorithmic bridge is
the construction of the arithmetic branch proofs for the combined solver. -/
theorem classicalFiniteCases {L : Language} (T : Theory L)
    (ps : List (Sentence L)) (r : Sentence L)
    (d : T ⊢ ps.disj)
    (branches : ∀ p, p ∈ ps → T ⊢ p 🡒 r) : T ⊢ r :=
  Entailment.mdp (classicalFiniteImplication T ps r branches) d

end PNP.ObjectLogic
