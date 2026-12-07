import Foundation.FirstOrder.LJ.Basic

/-!
# Topologically Annotated Intuitionistic Sequent Checker (`PNP.AnnotatedLJChecker`)

This module defines a sound Boolean checker (`valid`) for finite, topologically
ordered derivations in Foundation's first-order intuitionistic sequent calculus
`LJ`.

A derivation is represented as a list of `Node`s, each carrying only finite
syntax: a claimed sequent `Judgment`, a syntactic `Rule` tag with its formula/
term/context parameters, and a list of `Nat` indices referencing earlier nodes.
No proof objects are stored in the input. `checkFrom` scans the list from left
to right, checking each node against the prefix of already-accepted judgments
(`validNode`) and reconstructing premises and conclusions with `LJ`'s own
context and rewriting operations. `valid_sound` proves that acceptance yields
`Nonempty (LJ.Derivation goal.1 goal.2)`.

**Scope boundary:** This is the typed finite-syntax checker. Its numerical
encoding, parser, and whole-validator computability proof live in
`NumericAnnotatedChecker` and `NumericValidation`.
-/
namespace PNP.AnnotatedLJChecker
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open FFL.FirstOrder.LJ
open Rewriting LawfulSyntacticRewriting

variable {L : Language}

/-- A sequent judgment `(Γ, Ξ)` in intuitionistic `LJ`: a multiset antecedent
`Γ` and an optional succedent formula `Ξ`. -/
abbrev Judgment (L : Language) := LJ.Sequent L × LJ.Head L

/-- Existence of a formal `LJ` derivation for judgment `j`. -/
abbrev Holds (j : Judgment L) := Nonempty (LJ.Derivation j.1 j.2)

/-- Syntactic rule tags for intuitionistic `LJ`. Every parameter is pure
syntax (sequents, formulas, terms). `identity` corresponds to the derived
general eta rule (`LJ.Derivation.eta`); every other constructor mirrors the
corresponding primitive constructor of `LJ.Derivation`. -/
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

/-- Reconstructs the ordered list of premise judgments required by `Rule`. -/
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

/-- Reconstructs the conclusion judgment produced by `Rule`. -/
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

/-- Single-step rule soundness: if every premise judgment of `r` is derivable
in `LJ`, then `r.conclusion` is derivable in `LJ`. -/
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

/-- One step of a linearized, DAG-structured `LJ` proof: its asserted `claim`,
the justifying `rule`, and the list of indices (`references`) locating each
required premise among previously validated nodes. -/
structure Node (L : Language) where
  claim : Judgment L
  rule : Rule L
  references : List Nat

variable [L.DecidableEq]

/-- Decidably checks a single `node` against the already-validated prefix
`known`: `node.claim` must match `node.rule.conclusion`, and looking up each
index in `node.references` inside `known` must recover `node.rule.premises` in
order (so out-of-range or forward references fail). -/
def validNode (known : List (Judgment L)) (node : Node L) : Bool :=
  decide (node.claim = node.rule.conclusion ∧
    node.references.map (fun i => known[i]?) = node.rule.premises.map some)

/-- If every judgment in `known` is derivable in `LJ` and `validNode known node`
returns `true`, then `node.claim` is derivable in `LJ`. -/
theorem validNode_sound (known : List (Judgment L)) (node : Node L)
    (hk : ∀ j ∈ known, Holds j) (hn : validNode known node = true) : Holds node.claim := by
  obtain ⟨hc, hr⟩ := of_decide_eq_true hn
  rw [hc]
  apply node.rule.sound
  intro j hj
  -- Every premise `some j` appears in the mapped lookup list, hence equals
  -- `known[i]?` for some in-bounds index `i`.
  have hm : some j ∈ node.references.map (fun i => known[i]?) := by
    rw [hr]
    exact List.mem_map.mpr ⟨j, hj, rfl⟩
  obtain ⟨i, _, he⟩ := List.mem_map.mp hm
  exact hk j (List.mem_of_getElem? he)

/-- Validates a list of nodes left to right, appending each accepted node's
claim to `known`. Checking against `known` enforces acyclicity: every premise
reference must point to an earlier node. Returns `none` on the first invalid
node. -/
def checkFrom : List (Node L) → List (Judgment L) → Option (List (Judgment L))
  | [], known => some known
  | node :: nodes, known =>
      if validNode known node then checkFrom nodes (known ++ [node.claim]) else none

/-- Inductive soundness of `checkFrom`: starting from a prefix `known` of
derivable judgments, every judgment in the returned list `result` is derivable
in `LJ`. -/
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

/-- Top-level decidable validity check: validates all `nodes` from an empty
prefix and verifies that the validated judgment at `resultIndex` equals `goal`
by ordinary decidable syntax equality. -/
def valid (nodes : List (Node L)) (resultIndex : Nat) (goal : Judgment L) : Bool :=
  match checkFrom nodes [] with
  | none => false
  | some known => decide (known[resultIndex]? = some goal)

/-- Soundness of `valid`: if `valid nodes resultIndex goal = true`, then `goal`
has a formal `LJ` derivation. -/
theorem valid_sound (nodes : List (Node L)) (resultIndex : Nat) (goal : Judgment L)
    (hv : valid nodes resultIndex goal = true) : Holds goal := by
  unfold valid at hv
  cases hc : checkFrom nodes [] with
  | none => simp [hc] at hv
  | some known =>
      have he : known[resultIndex]? = some goal := by simpa [hc] using hv
      exact checkFrom_sound nodes [] known (by simp) hc goal (List.mem_of_getElem? he)

end PNP.AnnotatedLJChecker
