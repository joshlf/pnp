import Std

/-!
# What a no-counterexample guarantee does and does not assert

A concrete one-query controller verifies the distinction following equation
(5) in the source thread. This is NOT a formalization of Kreisel's theorem:
no PA proof transformer or System T interpretation is claimed here.
-/
namespace PNP.Challenge

/-- Zero is globally correct. Candidate one fails exactly at input zero. -/
def check (w x : Nat) : Bool := (w == 0) || (x != 0)

/-- An executable controller making one query, at candidate one. -/
def controller (g : Nat → Nat) : Nat := if g 1 = 0 then 0 else 1

/-- Every total challenger loses its selected test. -/
theorem defeats_every_challenger (g : Nat → Nat) :
    check (controller g) (g (controller g)) = true := by
  by_cases h : g 1 = 0
  · simp [controller, h, check]
  · simp [controller, h, check]

/-- The output against a challenger need not be globally correct. -/
theorem challenged_success_is_not_global :
    ∃ g : Nat → Nat,
      check (controller g) (g (controller g)) = true ∧
      check (controller g) 0 = false := by
  refine ⟨fun _ => 1, defeats_every_challenger _, ?_⟩
  decide

/-- A globally correct candidate prevents a total counterexample selector
from satisfying its specification. Totality alone is insufficient: the
selector must actually provide a failed check for EVERY candidate. -/
theorem no_total_counterexample_selector :
    ¬ ∃ g : Nat → Nat, ∀ w, check w (g w) = false := by
  rintro ⟨g, h⟩
  have hz := h 0
  simp [check] at hz

/-- The same obstruction for an arbitrary specification. -/
theorem certificate_excludes_total_refuter (R : Nat → Nat → Prop)
    (certificate : ∃ w, ∀ x, R w x) :
    ¬ ∃ g : Nat → Nat, ∀ w, ¬ R w (g w) := by
  rintro ⟨g, hg⟩
  obtain ⟨w, hw⟩ := certificate
  exact hg w (hw (g w))

end PNP.Challenge
