import Foundation.FirstOrder.LJ.Basic

/-! A sound checker for topologically annotated finite LJ derivations.
Certificates contain syntax, rule tags, and earlier-node indices, never proofs.
Every premise and conclusion is reconstructed by the actual LJ context and
rewriting operations. This is the typed finite-syntax checker. `NumericAnnotatedChecker` and
`NumericValidation` supply its parser and whole-validator computability proof. -/
namespace PNP.AnnotatedLJChecker
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ
open Rewriting LawfulSyntacticRewriting

variable {L : Language}
abbrev Judgment (L : Language) := LJ.Sequent L × LJ.Head L
abbrev Holds (j : Judgment L) := Nonempty (LJ.Derivation j.1 j.2)

/-- Rule parameters are syntax alone. General identity is the checked derived
eta rule; all other constructors match Foundation's LJ constructors. -/
inductive Rule (L : Language) where
  | identity (φ : Propositionᵢ L)
  | cut (Γ Δ : LJ.Sequent L) (φ : Propositionᵢ L) (Ξ : LJ.Head L)
  | contraction (Γ : LJ.Sequent L) (φ : Propositionᵢ L) (Ξ : LJ.Head L)
  | weakening (Γ : LJ.Sequent L) (φ : Propositionᵢ L) (Ξ : LJ.Head L)
  | weakeningRight (Γ : LJ.Sequent L) (φ : Propositionᵢ L)
  | verum
  | falsum
  | positiveImply (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L)
  | negativeImply (Γ Δ : LJ.Sequent L) (φ ψ : Propositionᵢ L) (Ξ : LJ.Head L)
  | positiveAnd (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L)
  | negativeAnd (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L) (Ξ : LJ.Head L)
  | positiveOrLeft (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L)
  | positiveOrRight (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L)
  | negativeOr (Γ : LJ.Sequent L) (φ ψ : Propositionᵢ L) (Ξ : LJ.Head L)
  | positiveForall (Γ : LJ.Sequent L) (φ : Semipropositionᵢ L 1)
  | negativeForall (Γ : LJ.Sequent L) (φ : Semipropositionᵢ L 1)
      (t : SyntacticTerm L) (Ξ : LJ.Head L)
  | positiveExists (Γ : LJ.Sequent L) (φ : Semipropositionᵢ L 1) (t : SyntacticTerm L)
  | negativeExists (Γ : LJ.Sequent L) (φ : Semipropositionᵢ L 1) (Ξ : LJ.Head L)

namespace Rule

def premises : Rule L → List (Judgment L)
  | .identity _ => []
  | .cut Γ Δ φ Ξ => [(Γ, some φ), (Δ + {φ}, Ξ)]
  | .contraction Γ φ Ξ => [(Γ + {φ, φ}, Ξ)]
  | .weakening Γ _ Ξ => [(Γ, Ξ)]
  | .weakeningRight Γ _ => [(Γ, none)]
  | .verum => []
  | .falsum => []
  | .positiveImply Γ φ ψ => [(Γ + {φ}, some ψ)]
  | .negativeImply Γ Δ φ ψ Ξ => [(Γ, some φ), (Δ + {ψ}, Ξ)]
  | .positiveAnd Γ φ ψ => [(Γ, some φ), (Γ, some ψ)]
  | .negativeAnd Γ φ ψ Ξ => [(Γ + {φ, ψ}, Ξ)]
  | .positiveOrLeft Γ φ _ => [(Γ, some φ)]
  | .positiveOrRight Γ _ ψ => [(Γ, some ψ)]
  | .negativeOr Γ φ ψ Ξ => [(Γ + {φ}, Ξ), (Γ + {ψ}, Ξ)]
  | .positiveForall Γ φ => [(Γ⁺, some (Rewriting.free φ))]
  | .negativeForall Γ φ t Ξ => [(Γ + {φ/[t]}, Ξ)]
  | .positiveExists Γ φ t => [(Γ, some (φ/[t]))]
  | .negativeExists Γ φ Ξ => [(Γ⁺ + {Rewriting.free φ}, Ξ.shift)]

def conclusion : Rule L → Judgment L
  | .identity φ => ({φ}, some φ)
  | .cut Γ Δ _ Ξ => (Γ + Δ, Ξ)
  | .contraction Γ φ Ξ => (Γ + {φ}, Ξ)
  | .weakening Γ φ Ξ => (Γ + {φ}, Ξ)
  | .weakeningRight Γ φ => (Γ, some φ)
  | .verum => (0, some ⊤)
  | .falsum => ({⊥}, none)
  | .positiveImply Γ φ ψ => (Γ, some (φ 🡒 ψ))
  | .negativeImply Γ Δ φ ψ Ξ => (Γ + Δ + {φ 🡒 ψ}, Ξ)
  | .positiveAnd Γ φ ψ => (Γ, some (φ ⋏ ψ))
  | .negativeAnd Γ φ ψ Ξ => (Γ + {φ ⋏ ψ}, Ξ)
  | .positiveOrLeft Γ φ ψ => (Γ, some (φ ⋎ ψ))
  | .positiveOrRight Γ φ ψ => (Γ, some (φ ⋎ ψ))
  | .negativeOr Γ φ ψ Ξ => (Γ + {φ ⋎ ψ}, Ξ)
  | .positiveForall Γ φ => (Γ, some (∀¹ φ))
  | .negativeForall Γ φ _ Ξ => (Γ + {∀¹ φ}, Ξ)
  | .positiveExists Γ φ _ => (Γ, some (∃¹ φ))
  | .negativeExists Γ φ Ξ => (Γ + {∃¹ φ}, Ξ)

theorem sound (r : Rule L) (h : ∀ j ∈ r.premises, Holds j) : Holds r.conclusion := by
  cases r with
  | identity φ => exact ⟨LJ.Derivation.eta φ⟩
  | cut Γ Δ φ Ξ =>
      obtain ⟨d⟩ := h (Γ, some φ) (by simp [premises])
      obtain ⟨e⟩ := h (Δ+{φ}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.cut d e⟩
  | contraction Γ φ Ξ =>
      obtain ⟨d⟩ := h (Γ+{φ,φ}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.contraction d⟩
  | weakening Γ φ Ξ =>
      obtain ⟨d⟩ := h (Γ, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.weakening d⟩
  | weakeningRight Γ φ =>
      obtain ⟨d⟩ := h (Γ, none) (by simp [premises])
      exact ⟨LJ.Derivation.weakeningRight d⟩
  | verum => exact ⟨LJ.Derivation.verum⟩
  | falsum => exact ⟨LJ.Derivation.falsum⟩
  | positiveImply Γ φ ψ =>
      obtain ⟨d⟩ := h (Γ+{φ}, some ψ) (by simp [premises])
      exact ⟨LJ.Derivation.positiveImply d⟩
  | negativeImply Γ Δ φ ψ Ξ =>
      obtain ⟨d⟩ := h (Γ, some φ) (by simp [premises])
      obtain ⟨e⟩ := h (Δ+{ψ}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.negativeImply d e⟩
  | positiveAnd Γ φ ψ =>
      obtain ⟨d⟩ := h (Γ, some φ) (by simp [premises])
      obtain ⟨e⟩ := h (Γ, some ψ) (by simp [premises])
      exact ⟨LJ.Derivation.positiveAnd d e⟩
  | negativeAnd Γ φ ψ Ξ =>
      obtain ⟨d⟩ := h (Γ+{φ,ψ}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.negativeAnd d⟩
  | positiveOrLeft Γ φ ψ =>
      obtain ⟨d⟩ := h (Γ, some φ) (by simp [premises])
      exact ⟨LJ.Derivation.positiveOrLeft d⟩
  | positiveOrRight Γ φ ψ =>
      obtain ⟨d⟩ := h (Γ, some ψ) (by simp [premises])
      exact ⟨LJ.Derivation.positiveOrRight d⟩
  | negativeOr Γ φ ψ Ξ =>
      obtain ⟨d⟩ := h (Γ+{φ}, Ξ) (by simp [premises])
      obtain ⟨e⟩ := h (Γ+{ψ}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.negativeOr d e⟩
  | positiveForall Γ φ =>
      obtain ⟨d⟩ := h (Γ⁺, some (Rewriting.free φ)) (by simp [premises])
      exact ⟨LJ.Derivation.positiveForall d⟩
  | negativeForall Γ φ t Ξ =>
      obtain ⟨d⟩ := h (Γ+{φ/[t]}, Ξ) (by simp [premises])
      exact ⟨LJ.Derivation.negativeForall d⟩
  | positiveExists Γ φ t =>
      obtain ⟨d⟩ := h (Γ, some (φ/[t])) (by simp [premises])
      exact ⟨LJ.Derivation.positiveExists d⟩
  | negativeExists Γ φ Ξ =>
      obtain ⟨d⟩ := h (Γ⁺+{Rewriting.free φ}, Ξ.shift) (by simp [premises])
      exact ⟨LJ.Derivation.negativeExists d⟩
end Rule

structure Node (L : Language) where
  claim : Judgment L
  rule : Rule L
  references : List Nat

variable [L.DecidableEq]

def validNode (known : List (Judgment L)) (node : Node L) : Bool :=
  decide (node.claim = node.rule.conclusion ∧
    node.references.map (fun i => known[i]?) = node.rule.premises.map some)

theorem validNode_sound (known : List (Judgment L)) (node : Node L)
    (hk : ∀ j ∈ known, Holds j) (hn : validNode known node = true) : Holds node.claim := by
  obtain ⟨hc, hr⟩ := of_decide_eq_true hn
  rw [hc]
  apply node.rule.sound
  intro j hj
  have hm : some j ∈ node.references.map (fun i => known[i]?) := by
    rw [hr]
    exact List.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  exact hk j (List.mem_of_getElem? he)

/-- Earlier-node references are checked against the current prefix only. -/
def checkFrom : List (Node L) → List (Judgment L) → Option (List (Judgment L))
  | [], known => some known
  | node :: nodes, known =>
      if validNode known node then checkFrom nodes (known ++ [node.claim]) else none

theorem checkFrom_sound (nodes : List (Node L)) (known result : List (Judgment L))
    (hk : ∀ j ∈ known, Holds j) (hc : checkFrom nodes known = some result) :
    ∀ j ∈ result, Holds j := by
  induction nodes generalizing known with
  | nil =>
      have he : known=result := Option.some.inj hc
      simpa [←he] using hk
  | cons node nodes ih =>
      simp only [checkFrom] at hc
      split at hc
      next hv =>
        apply ih (known ++ [node.claim]) ?_ hc
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact hk j hj
        · have he : j=node.claim := by simpa using hj
          subst j
          exact validNode_sound known node hk hv
      next => simp at hc

/-- Final claim checking is also ordinary decidable syntax comparison. -/
def valid (nodes : List (Node L)) (resultIndex : Nat) (goal : Judgment L) : Bool :=
  match checkFrom nodes [] with
  | none => false
  | some known => decide (known[resultIndex]? = some goal)

theorem valid_sound (nodes : List (Node L)) (resultIndex : Nat) (goal : Judgment L)
    (hv : valid nodes resultIndex goal = true) : Holds goal := by
  unfold valid at hv
  cases hc : checkFrom nodes [] with
  | none => simp [hc] at hv
  | some known =>
      have he : known[resultIndex]? = some goal := by simpa [hc] using hv
      exact checkFrom_sound nodes [] known (by simp) hc goal (List.mem_of_getElem? he)

end PNP.AnnotatedLJChecker
