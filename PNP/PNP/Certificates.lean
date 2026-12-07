import PNP.ObjectLogic

/-!
# Dependency-explicit certificate consequences

The statements here operate on Foundation's object-level intuitionistic
sentences and proof objects. The numerical existence and PA/HA conservation
hypotheses are deliberately explicit: this file does not prove them, and
must never be counted as completing I.2, I.3, I.4, or R01 for arithmetic.
-/
namespace PNP.Certificates
open FFL FFL.FirstOrder
open scoped FFL.FirstOrder
open PNP.ObjectLogic

variable {L : Language}

/-- Provability in a fixed actual intuitionistic first-order theory. -/
def Prov (T : Theoryᵢ L) (p : Sentenceᵢ L) : Prop := Nonempty (T.Proof p)

/-- The dependency graph of I.4: extraction, inclusion in the classical
system, fixed-certificate conservation, and existential introduction. The
parameter `P` is an arbitrary predicate on encoded sentences, not a PA
proof predicate until explicitly instantiated. Its arguments are never Lean `Prop`.
For PA/HA these four premises require separate arithmetic proofs. -/
theorem certificate_iff
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (existence : Prov H E → ∃ w, Prov H (C w))
    (inclusion : ∀ w, Prov H (C w) → P (C w))
    (conservation : ∀ w, P (C w) → Prov H (C w))
    (introduction : ∀ w, Prov H (C w) → Prov H E) :
    Prov H E ↔ ∃ w, P (C w) := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := existence h
    exact ⟨w, inclusion w hw⟩
  · rintro ⟨w, hw⟩
    exact introduction w (conservation w hw)

/-- The weaker dichotomy is classical META-level reasoning. -/
theorem certificate_dichotomy
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (introCertificate : (∃ w, P (C w)) → Prov H E) :
    Prov H E ∨ ∀ w, ¬ P (C w) := by
  classical
  by_cases h : ∃ w, P (C w)
  · exact Or.inl (introCertificate h)
  · exact Or.inr (fun w hw => h ⟨w, hw⟩)

/-- Given a numerical extraction rule and inclusion into PA, lack of every
named certificate rules out a constructive existential proof. -/
theorem no_existential_proof
    (H : Theoryᵢ L) (P : Sentenceᵢ L → Prop)
    (E : Sentenceᵢ L) (C : Nat → Sentenceᵢ L)
    (existence : Prov H E → ∃ w, Prov H (C w))
    (inclusion : ∀ w, Prov H (C w) → P (C w))
    (none : ∀ w, ¬ P (C w)) : ¬ Prov H E := by
  intro h
  obtain ⟨w, hw⟩ := existence h
  exact none w (inclusion w hw)

/-- A negative answer to Q1 also yields a negative answer to Q2 once the
negative-translation conclusion has been provided. -/
theorem no_stability_from_no_certificate [L.DecidableEq]
    (H : Theoryᵢ L) (E : Sentenceᵢ L)
    (negativeTranslation : Prov H (∼∼E))
    (noProof : ¬ Prov H E) : ¬ Prov H (∼∼E 🡒 E) :=
  PNP.ObjectLogic.not_stable negativeTranslation noProof

end PNP.Certificates
