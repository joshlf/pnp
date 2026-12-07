/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.StandardRoot
import PNP.HeytingKleeneSlash
import PNP.HANegativeTranslation
import PNP.BoundedTranslation
import PNP.Pi2AdviceVsSigma2Uniform

/-!
# Textbook Intuitionistic Heyting Arithmetic and Metamathematical Equivalence

`PNP.StandardRoot.Heyting` axiomatizes Heyting arithmetic by applying
`intuitionisticReading` to the classical negation-normal-form theory `PeanoMinus`
and adjoining closed parameterized induction sentences. Because classical
implication `φ 🡒 ψ` in negation normal form abbreviates `∼φ ⋎ ψ`, that
presentation converts implicational base axioms into intuitionistic disjunctions
and relies on `intuitionisticReading` in its definition.

This module defines Heyting arithmetic directly in native intuitionistic
first-order syntax (`Semiformulaᵢ ℒₒᵣ`) over Foundation's sequent calculus `LJ`,
with genuine intuitionistic implications `🡒` and no reference to
`intuitionisticReading` or `classicalReading` in the theory definition:

1. **Intuitionistic Logic Combinators & Syntactic `LJ → LK`:** Explicit `LJ`
   combinators (`ljEta`, `ljId`..`ljEfq`), a local `Entailment.Int` instance on
   `OpenTheory L`, finite-multiset theory translation via `Quot.ind`, and a
   strictly choice-free (`[propext, Quot.sound]`) syntactic `LJ → LK`
   embedding (`ljToLK`).
2. **Native `TextbookHA`:** Pairs native intuitionistic equality axioms
   (`TextbookEq`) and native intuitionistic ordered-semiring axioms
   (`TextbookPeanoMinus`) with the full intuitionistic induction schema
   (`TextbookInductionScheme`) closed via pure `Nat`-recursive free-variable
   bounds (`termFvSup`, `fvSupᵢ`, `univClᵢ`). The entire `TextbookHA` definition
   is strictly choice-free (`[propext, Quot.sound]`).
3. **Constructive Atomic Decidability & Three-Way Equivalence:** Derives
   atomic decidability (`s = t ⋎ ∼(s = t)`, `s < t ⋎ ∼(s < t)`) inside
   `TextbookHA` from trichotomy, irreflexivity, transitivity, and congruence,
   and proves bidirectional provability equivalence across `TextbookHA`,
   `OpenHeyting`, and `StandardRoot.Heyting`.
4. **Equality Transport, Classical Embedding, and Friedman $\Pi_2^0$-Conservativity:**
   Proves equality substitution (`tha_substitute_eq`), syntactic classical
   embedding (`TextbookHA → Peano`), Gödel–Gentzen negative translation
   (`Peano → TextbookHA`), Friedman $A$-translation, native $\Delta_0$ (`Boundedᵢ`)
   and classical `Bounded` Markov's rule, and uniform $\Pi_2^0$-conservativity of
   `Peano` over `TextbookHA`.
5. **Kleene/Aczel Slash, Disjunction Property, and Numerical Existence:**
   Proves closed-term numeral evaluation and atomic completeness directly in
   `TextbookHA`, defines strictly choice-free (`[propext, Quot.sound]`)
   Kleene/Aczel slash realizability (`SlashTHA`, `GlueTHA`) over `TextbookHA`,
   and establishes consistency, the Disjunction Property (DP), and the Numerical
   Existence Property (ED) for `TextbookHA`, `OpenHeyting`, and
   `StandardRoot.Heyting`.

## Axiom Transparency Note

`TextbookHA`, `TextbookInductionScheme`, `univClᵢ`, `fvSupᵢ`, `termFvSup`,
`Boundedᵢ`, `ljToLK`, `SlashTHA`, and `GlueTHA` depend only on
`[propext, Quot.sound]` (zero `Classical.choice`). Theorems routed through
upstream `LJ.Derivation` / `OpenTheory` helpers (whose `Multiset` casts invoke
Mathlib's `Multiset.instAddCancelCommMonoid`), `OpenHeyting` (whose imported
`univCloseᵢ` uses `Finset.max`), or `pi2WitnessSearch_total_of_pa` inherit
`Classical.choice` from those upstream library definitions rather than from
non-constructive proof steps in this module.
-/

namespace PNP.TextbookHAEquivalence

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open FFL.FirstOrder.LJ LJ.Derivation
open PNP.StandardRoot PNP.LJPropositional PNP.HeytingKleeneSlash
open PNP.BoundedTranslation PNP.Pi2AdviceVsSigma2Uniform

/- Choice-free `AddCommMonoid` on `Multiset α` avoiding `Multiset.instAddCancelCommMonoid`'s
classical cancellation proof (`Multiset.add_right_inj`). -/
local instance (priority := high) choiceFreeMultisetAddCommMonoid (α : Type*) :
    AddCommMonoid (Multiset α) where
  add_assoc := Multiset.add_assoc
  zero_add := Multiset.zero_add
  add_zero := Multiset.add_zero
  add_comm := Multiset.add_comm
  nsmul := nsmulRec

/-! ## 1. Intuitionistic Proof Combinators and Theory Translation -/

section ChoiceFreeLJ

variable {L : Language} [L.DecidableEq]

/-- Identity derivation `⦃φ⦄ ⊢ᴸᴶ¹ φ` built directly from `LJ.Derivation` rules. -/
def ljEta : (φ : Propositionᵢ L) → ⦃φ⦄ ⊢ᴸᴶ¹ φ
  | .rel R v => identity R v
  | ⊥ => falsum.weakeningRight
  | φ ⋏ ψ => positiveAnd
      (cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ) <|
        ((ljEta φ).weakening (φ := ψ)).cast (Multiset.zero_add _).symm rfl)
        (Multiset.zero_add _) rfl)
      (cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := ψ) <|
        ((ljEta ψ).weakening (φ := φ)).cast
          (by rw [Multiset.zero_add, Multiset.add_comm]) rfl)
        (Multiset.zero_add _) rfl)
  | φ ⋎ ψ => cast (negativeOr (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ ⋎ ψ)
      (cast (positiveOrLeft (ψ := ψ) (ljEta φ)) (Multiset.zero_add _).symm rfl)
      (cast (positiveOrRight (φ := φ) (ljEta ψ)) (Multiset.zero_add _).symm rfl))
      (Multiset.zero_add _) rfl
  | φ 🡒 ψ => positiveImply <|
      cast (negativeImply (φ := φ) (ψ := ψ) (Γ := ⦃φ⦄) (Δ := 0) (Ξ := ψ)
        (ljEta φ) (cast (ljEta ψ) (Multiset.zero_add _).symm rfl))
        (by rw [Multiset.add_zero, Multiset.add_comm]) rfl
  | ∀¹ φ => positiveForall (Γ := ⦃∀¹ φ⦄) <|
      cast (negativeForall (Γ := 0) (Ξ := Rewriting.free φ) (φ := Rewriting.shift φ) (t := &0) <|
        cast (ljEta (Rewriting.free φ)) (by rw [Multiset.zero_add]; simp) rfl)
        (by simp [Rewriting.shifts, Rewriting.shift]) rfl
  | ∃¹ φ => negativeExists (Γ := 0) (Ξ := ∃¹ φ) <|
      cast (positiveExists (Γ := ⦃Rewriting.free φ⦄) (φ := Rewriting.shift φ) (t := &0) <|
        cast (ljEta (Rewriting.free φ)) rfl (by simp))
        (by simp only [Rewriting.shifts, Multiset.map_zero, Multiset.zero_add])
        (by simp [LJ.Head.shift, Rewriting.shift])
  termination_by φ => φ.complexity

/-- Direct `LJ` derivation of `φ 🡒 φ`. -/
def ljId (φ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (φ 🡒 φ) :=
  positiveImply ((ljEta φ).cast (by simp only [zero_add]) rfl)

/-- Direct `LJ` derivation of `φ 🡒 ψ 🡒 φ`. -/
def ljImplyK (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (φ 🡒 ψ 🡒 φ) :=
  positiveImply (positiveImply (((ljEta φ).weakening (φ := ψ)).cast (by simp only [zero_add]) rfl))

/-- Direct `LJ` derivation of `(φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 φ 🡒 χ`. -/
def ljImplyS (φ ψ χ : Propositionᵢ L) :
    (0 : LJ.Sequent L) ⊢ᴸᴶ¹ ((φ 🡒 ψ 🡒 χ) 🡒 (φ 🡒 ψ) 🡒 φ 🡒 χ) := by
  have d1 : (⦃φ⦄ + ⦃φ 🡒 ψ⦄ : LJ.Sequent L) ⊢ᴸᴶ¹ ψ :=
    (negativeImply (φ := φ) (ψ := ψ) (Γ := ⦃φ⦄) (Δ := 0) (Ξ := ψ)
      (ljEta φ) ((ljEta ψ).cast (by simp only [zero_add]) rfl)).cast
      (by simp only [add_zero]) rfl
  have d2 : ((⦃φ⦄ + ⦃φ 🡒 ψ⦄) + ⦃ψ 🡒 χ⦄ : LJ.Sequent L) ⊢ᴸᴶ¹ χ :=
    (negativeImply (φ := ψ) (ψ := χ) (Γ := ⦃φ⦄ + ⦃φ 🡒 ψ⦄) (Δ := 0) (Ξ := χ)
      d1 ((ljEta χ).cast (by simp only [zero_add]) rfl)).cast (by simp only [add_zero]) rfl
  have d3 : ((⦃φ 🡒 ψ⦄ + ⦃φ 🡒 ψ 🡒 χ⦄) + (⦃φ⦄ + ⦃φ⦄) : LJ.Sequent L) ⊢ᴸᴶ¹ χ := by
    have := negativeImply (φ := φ) (ψ := ψ 🡒 χ) (Γ := ⦃φ⦄) (Δ := ⦃φ⦄ + ⦃φ 🡒 ψ⦄) (Ξ := χ)
      (ljEta φ) d2
    exact this.cast (by ac_rfl) rfl
  have d4 : (((0 : LJ.Sequent L) + ⦃φ 🡒 ψ 🡒 χ⦄) + ⦃φ 🡒 ψ⦄) + ⦃φ⦄ ⊢ᴸᴶ¹ χ :=
    (contraction (φ := φ) d3).cast (by simp only [zero_add]; ac_rfl) rfl
  exact positiveImply (positiveImply (positiveImply d4))

/-- Direct `LJ` derivation of `φ ⋏ ψ 🡒 φ`. -/
def ljAnd₁ (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ ((φ ⋏ ψ) 🡒 φ) :=
  positiveImply <| cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := φ)
    (((ljEta φ).weakening (φ := ψ)).cast (by simp only [zero_add]) rfl))
    (by simp only [zero_add]) rfl

/-- Direct `LJ` derivation of `φ ⋏ ψ 🡒 ψ`. -/
def ljAnd₂ (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ ((φ ⋏ ψ) 🡒 ψ) :=
  positiveImply <| cast (negativeAnd (Γ := 0) (φ := φ) (ψ := ψ) (Ξ := ψ)
    (((ljEta ψ).weakening (φ := φ)).cast (by simp; ac_rfl) rfl))
    (by simp) rfl

/-- Direct `LJ` derivation of `φ 🡒 ψ 🡒 φ ⋏ ψ`. -/
def ljAnd₃ (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (φ 🡒 ψ 🡒 (φ ⋏ ψ)) := by
  refine positiveImply (positiveImply (positiveAnd ?_ ?_))
  · exact ((ljEta φ).weakening (φ := ψ)).cast (by simp) rfl
  · exact ((ljEta ψ).weakening (φ := φ)).cast (by simp; ac_rfl) rfl

/-- Direct `LJ` derivation of `φ 🡒 φ ⋎ ψ`. -/
def ljOr₁ (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (φ 🡒 (φ ⋎ ψ)) :=
  positiveImply (positiveOrLeft ((ljEta φ).cast (by simp) rfl))

/-- Direct `LJ` derivation of `ψ 🡒 φ ⋎ ψ`. -/
def ljOr₂ (φ ψ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ (ψ 🡒 (φ ⋎ ψ)) :=
  positiveImply (positiveOrRight ((ljEta ψ).cast (by simp) rfl))

/-- Direct `LJ` derivation of `(φ 🡒 χ) 🡒 (ψ 🡒 χ) 🡒 (φ ⋎ ψ) 🡒 χ`. -/
def ljOr₃ (φ ψ χ : Propositionᵢ L) :
    (0 : LJ.Sequent L) ⊢ᴸᴶ¹ ((φ 🡒 χ) 🡒 (ψ 🡒 χ) 🡒 (φ ⋎ ψ) 🡒 χ) := by
  refine positiveImply (positiveImply (positiveImply (negativeOr ?_ ?_)))
  · have d1 := negativeImply (φ := φ) (ψ := χ) (Γ := ⦃φ⦄) (Δ := 0) (Ξ := χ)
      (ljEta φ) ((ljEta χ).cast (by simp) rfl)
    exact (d1.weakening (φ := ψ 🡒 χ)).cast (by simp; ac_rfl) rfl
  · have d2 := negativeImply (φ := ψ) (ψ := χ) (Γ := ⦃ψ⦄) (Δ := 0) (Ξ := χ)
      (ljEta ψ) ((ljEta χ).cast (by simp) rfl)
    exact (d2.weakening (φ := φ 🡒 χ)).cast (by simp; ac_rfl) rfl

/-- Direct `LJ` derivation of `⊥ 🡒 φ`. -/
def ljEfq (φ : Propositionᵢ L) : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ ((⊥ : Propositionᵢ L) 🡒 φ) :=
  positiveImply (φ := (⊥ : Propositionᵢ L)) (ψ := φ)
    (((LJ.Derivation.falsum (L := L)).weakeningRight (φ := φ)).cast (by simp only [zero_add]) rfl)

section OpenTheoryCombinators

variable {T : OpenTheory L} {A B C D : Propositionᵢ L}

/-- Modus ponens in an `OpenTheory`. -/
theorem otMp (hi : T ⊢ A 🡒 B) (ha : T ⊢ A) : T ⊢ B := OpenTheory.mp hi ha

omit [L.DecidableEq] in
/-- Lifting of a pure `LJ` derivation into an `OpenTheory`. -/
theorem otPure (d : (0 : LJ.Sequent L) ⊢ᴸᴶ¹ some A) : T ⊢ A := OpenTheory.ofPure ⟨d⟩

/-- Weakening of an `OpenTheory` theorem under an extra antecedent. -/
theorem otWeaken (h : T ⊢ B) : T ⊢ A 🡒 B := otMp (otPure (ljImplyK B A)) h

/-- Transitivity of implication in an `OpenTheory`. -/
theorem otTrans (h1 : T ⊢ A 🡒 B) (h2 : T ⊢ B 🡒 C) : T ⊢ A 🡒 C :=
  otMp (otMp (otPure (ljImplyS A B C)) (otWeaken h2)) h1

/-- Right disjunction introduction in an `OpenTheory`. -/
theorem otOrRight (h : T ⊢ B) : T ⊢ A ⋎ B := otMp (otPure (ljOr₂ A B)) h

/-- Disjunction elimination in an `OpenTheory`. -/
theorem otOrElim (h1 : T ⊢ A 🡒 C) (h2 : T ⊢ B 🡒 C) : T ⊢ (A ⋎ B) 🡒 C :=
  otMp (otMp (otPure (ljOr₃ A B C)) h1) h2

/-- Biconditional introduction in an `OpenTheory`. -/
theorem otIffIntro (h1 : T ⊢ A 🡒 B) (h2 : T ⊢ B 🡒 A) : T ⊢ A 🡘 B :=
  otMp (otMp (otPure (ljAnd₃ (A 🡒 B) (B 🡒 A))) h1) h2

/-- Deduction rule for `OpenTheory`: if `T ⊢ A 🡒 B` and `T ⊢ A 🡒 C` then `T ⊢ A 🡒 B ⋏ C`. -/
theorem otImpAnd (h1 : T ⊢ A 🡒 B) (h2 : T ⊢ A 🡒 C) : T ⊢ A 🡒 (B ⋏ C) :=
  otMp (otMp (otPure (ljImplyS A B (B ⋏ C))) (otTrans h2 (otPure (by
    refine positiveImply (positiveImply (positiveAnd ?_ ?_))
    · exact ((ljEta B).weakening (φ := C)).cast (by simp; ac_rfl) rfl
    · exact ((ljEta C).weakening (φ := B)).cast (by simp) rfl)))) h1

/-- Two-premise implication composition in an `OpenTheory`:
from `T ⊢ B 🡒 C 🡒 D`, `T ⊢ A 🡒 B`, and `T ⊢ A 🡒 C`, derive `T ⊢ A 🡒 D`. -/
theorem otUnder2 (hr : T ⊢ B 🡒 C 🡒 D) (ha : T ⊢ A 🡒 B) (hb : T ⊢ A 🡒 C) : T ⊢ A 🡒 D :=
  otMp (otMp (otPure (ljImplyS A C D)) (otTrans ha hr)) hb

/-- Contraposition in an `OpenTheory`. -/
theorem otContrapose (h : T ⊢ A 🡒 B) : T ⊢ ∼B 🡒 ∼A := by
  have d1 : (⦃A⦄ + ⦃A 🡒 B⦄ : LJ.Sequent L) ⊢ᴸᴶ¹ B :=
    (negativeImply (φ := A) (ψ := B) (Γ := ⦃A⦄) (Δ := 0) (Ξ := B)
      (ljEta A) ((ljEta B).cast (by simp) rfl)).cast (by simp) rfl
  have d2 := negativeImply (φ := B) (ψ := (⊥ : Propositionᵢ L)) (Γ := ⦃A⦄ + ⦃A 🡒 B⦄) (Δ := 0)
    (Ξ := (⊥ : Propositionᵢ L)) d1 (((LJ.Derivation.falsum (L := L)).weakeningRight (φ := ⊥)).cast
      (by simp) rfl)
  exact otMp (otPure (positiveImply (positiveImply (positiveNeg (d2.cast
    (by simp [Semiformulaᵢ.neg_def]; ac_rfl) rfl))))) h

private theorem openTheory_of_closed_multiset {T : Theoryᵢ L}
    (M : Multiset (Sentenceᵢ L)) (ψ : Propositionᵢ L)
    (d : M.map Rewriting.emb ⊢ᴸᴶ¹ some ψ)
    (hM : ∀ C ∈ M, (⟨T⟩ : OpenTheory L) ⊢ (C : Propositionᵢ L)) :
    (⟨T⟩ : OpenTheory L) ⊢ ψ := by
  have hlist : ∀ (axs : List (Sentenceᵢ L)) (θ : Propositionᵢ L),
      ((axs : Multiset (Sentenceᵢ L)).map Rewriting.emb ⊢ᴸᴶ¹ some θ) →
      (∀ C ∈ axs, (⟨T⟩ : OpenTheory L) ⊢ (C : Propositionᵢ L)) →
      (⟨T⟩ : OpenTheory L) ⊢ θ := by
    intro axs
    induction axs with
    | nil => intro θ dr _; exact ⟨⟨0, by simp, dr.cast (by simp)⟩⟩
    | cons C axs ih =>
        intro θ dr hC
        have di : (axs : Multiset (Sentenceᵢ L)).map Rewriting.emb ⊢ᴸᴶ¹
            some ((C : Propositionᵢ L) 🡒 θ) :=
          positiveImply (φ := (C : Propositionᵢ L)) (ψ := θ)
            (dr.cast (by simp only [Multiset.map_coe, List.map_cons]; rw [add_comm]; rfl))
        exact otMp (ih ((C : Propositionᵢ L) 🡒 θ) di fun D hD => hC D (List.mem_cons_of_mem C hD))
          (hC C List.mem_cons_self)
  induction M using Quot.ind with
  | mk axs => exact hlist axs ψ d hM

/-- Transfers open-formula provability between intuitionistic theories when every source
axiom is provable in the target theory. -/
theorem openTheory_provable_of_axioms {S T : Theoryᵢ L} {φ : Propositionᵢ L}
    (hax : ∀ B ∈ S, T ⊢ B) (h : (⟨S⟩ : OpenTheory L) ⊢ φ) : (⟨T⟩ : OpenTheory L) ⊢ φ := by
  obtain ⟨d⟩ := h
  exact openTheory_of_closed_multiset d.axioms φ d.derivation fun C hC =>
    OpenTheory.ofTheory (T := ⟨T⟩) (hax C (d.axioms_mem C hC))

/-- Transfers sentence-level provability between intuitionistic theories via `Quot.ind`
on the finite axiom multiset. -/
theorem theory_provable_of_axioms {S T : Theoryᵢ L} {A : Sentenceᵢ L}
    (hax : ∀ B ∈ S, T ⊢ B) (h : S ⊢ A) : T ⊢ A :=
  OpenTheory.toTheory (T := ⟨T⟩) (openTheory_provable_of_axioms hax (OpenTheory.ofTheory (T := ⟨S⟩) h))

end OpenTheoryCombinators

/-- Convert an optional `LJ` succedent head to an `LK` sequent via `classicalReading`. -/
def headToLK : LJ.Head L → LK.Sequent L
  | none => 0
  | some φ => ⦃classicalReading φ⦄

omit [L.DecidableEq] in
private theorem lkWeakenMultiset {Γ : LK.Sequent L} (M : LK.Sequent L)
    (h : Nonempty (⊢ᴸᴷ¹ Γ)) : Nonempty (⊢ᴸᴷ¹ (Γ + M)) := by
  have hlist : ∀ l : List (Proposition L), Nonempty (⊢ᴸᴷ¹ (Γ + (l : Multiset (Proposition L)))) := by
    intro l
    induction l with
    | nil => exact h.map fun d => d.cast (by simp)
    | cons φ l ih =>
        obtain ⟨d⟩ := ih
        exact ⟨(LK.Derivation.weakening (φ := φ) d).cast (by
          rw [← Multiset.cons_coe, ← Multiset.singleton_add, add_assoc]
          congr 1; exact add_comm _ _)⟩
  induction M using Quot.ind with
  | mk l => exact hlist l

omit [L.DecidableEq] in
/-- Direct syntactic translation of an `LJ` derivation into a one-sided `LK` derivation
under `classicalReading`. Choice-free (`[propext, Quot.sound]`). -/
theorem ljToLK {Γ : LJ.Sequent L} {Ξ : LJ.Head L} :
    (Γ ⊢ᴸᴶ¹ Ξ) → Nonempty (⊢ᴸᴷ¹ (∼(Γ.map classicalReading)) + headToLK Ξ)
  | .identity r v =>
      ⟨(LK.Derivation.identity r v).cast (by simp [headToLK, classicalReading, add_comm])⟩
  | .cut (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) dφ d => by
      obtain ⟨h1⟩ := ljToLK dφ; obtain ⟨h2⟩ := ljToLK d
      have h1' : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading φ⦄ := h1.cast (by simp [headToLK])
      have h2' : ⊢ᴸᴷ¹ (∼(Δ.map classicalReading) + headToLK Ξ) + ⦃∼classicalReading φ⦄ :=
        h2.cast (by simp; ac_rfl)
      exact ⟨(LK.Derivation.cut h1' h2').cast (by simp; ac_rfl)⟩
  | .contraction (Γ := Γ) (Ξ := Ξ) (φ := φ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ) +
          ⦃∼classicalReading φ, ∼classicalReading φ⦄ := hd.cast (by simp; ac_rfl)
      exact ⟨(LK.Derivation.contraction h).cast (by simp; ac_rfl)⟩
  | .weakening (Γ := Γ) (Ξ := Ξ) (φ := φ) d => by
      obtain ⟨hd⟩ := ljToLK d
      exact ⟨(LK.Derivation.weakening (φ := ∼classicalReading φ) hd).cast (by simp; ac_rfl)⟩
  | .weakeningRight (Γ := Γ) (φ := φ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) := hd.cast (by simp [headToLK])
      exact ⟨(LK.Derivation.weakening (φ := classicalReading φ) h).cast (by simp [headToLK])⟩
  | .verum =>
      ⟨(LK.Derivation.or (Γ := 0) (φ := ⊤) (ψ := ⊥)
        ((LK.Derivation.weakening (φ := ⊥) LK.Derivation.verum).cast (by simp))).cast
        (by simp [headToLK, classicalReading, Semiformula.imp_eq])⟩
  | .falsum =>
      ⟨LK.Derivation.verum.cast (by simp [headToLK, classicalReading])⟩
  | .positiveImply (Γ := Γ) (φ := φ) (ψ := ψ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃∼classicalReading φ, classicalReading ψ⦄ :=
        hd.cast (by simp [headToLK, add_assoc])
      exact ⟨(LK.Derivation.or h).cast (by simp [headToLK, classicalReading, Semiformula.imp_eq])⟩
  | .negativeImply (Γ := Γ) (Δ := Δ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ => by
      obtain ⟨h1⟩ := lkWeakenMultiset (∼(Δ.map classicalReading) + headToLK Ξ) (ljToLK dφ)
      obtain ⟨h2⟩ := lkWeakenMultiset (∼(Γ.map classicalReading)) (ljToLK dψ)
      have h1' : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + ∼(Δ.map classicalReading) + headToLK Ξ) +
          ⦃classicalReading φ⦄ := h1.cast (by simp [headToLK]; ac_rfl)
      have h2' : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + ∼(Δ.map classicalReading) + headToLK Ξ) +
          ⦃∼classicalReading ψ⦄ := h2.cast (by simp; ac_rfl)
      exact ⟨(LK.Derivation.and h1' h2').cast (by simp [classicalReading, Semiformula.imp_eq]; ac_rfl)⟩
  | .positiveAnd (Γ := Γ) (φ := φ) (ψ := ψ) dφ dψ => by
      obtain ⟨h1⟩ := ljToLK dφ; obtain ⟨h2⟩ := ljToLK dψ
      have h1' : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading φ⦄ := h1.cast (by simp [headToLK])
      have h2' : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading ψ⦄ := h2.cast (by simp [headToLK])
      exact ⟨(LK.Derivation.and h1' h2').cast (by simp [headToLK, classicalReading])⟩
  | .negativeAnd (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ) +
          ⦃∼classicalReading φ, ∼classicalReading ψ⦄ := hd.cast (by simp; ac_rfl)
      exact ⟨(LK.Derivation.or h).cast (by simp [classicalReading]; ac_rfl)⟩
  | .positiveOrLeft (Γ := Γ) (φ := φ) (ψ := ψ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h0 : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading φ⦄ := hd.cast (by simp [headToLK])
      have h : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading φ, classicalReading ψ⦄ :=
        (LK.Derivation.weakening (φ := classicalReading ψ) h0).cast (by simp [add_assoc])
      exact ⟨(LK.Derivation.or h).cast (by simp [headToLK, classicalReading])⟩
  | .positiveOrRight (Γ := Γ) (φ := φ) (ψ := ψ) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h0 : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading ψ⦄ := hd.cast (by simp [headToLK])
      have h : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃classicalReading φ, classicalReading ψ⦄ :=
        (LK.Derivation.weakening (φ := classicalReading φ) h0).cast (by simp [add_comm, add_left_comm])
      exact ⟨(LK.Derivation.or h).cast (by simp [headToLK, classicalReading])⟩
  | .negativeOr (Γ := Γ) (Ξ := Ξ) (φ := φ) (ψ := ψ) dφ dψ => by
      obtain ⟨hφ⟩ := ljToLK dφ; obtain ⟨hψ⟩ := ljToLK dψ
      have h1 : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ) + ⦃∼classicalReading φ⦄ := hφ.cast (by simp; ac_rfl)
      have h2 : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ) + ⦃∼classicalReading ψ⦄ := hψ.cast (by simp; ac_rfl)
      exact ⟨(LK.Derivation.and h1 h2).cast (by simp [classicalReading]; ac_rfl)⟩
  | .positiveForall (Γ := Γ) (φ := φ) d => by
      obtain ⟨h⟩ := ljToLK d
      have h' : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading))⁺ + ⦃(classicalReading φ).free⦄ :=
        h.cast (by
          simp [headToLK, Rewriting.shifts, Multiset.map_map, classicalReading_rew,
            Rewriting.free, Rewriting.shift, Multiset.map_tilde_comm])
      exact ⟨(LK.Derivation.all h').cast (by simp [headToLK, classicalReading])⟩
  | .negativeForall (Γ := Γ) (Ξ := Ξ) (φ := φ) (t := t) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ) + ⦃(∼classicalReading φ)/[t]⦄ :=
        hd.cast (by simp [classicalReading_rew, Rewriting.subst]; ac_rfl)
      exact ⟨(LK.Derivation.exs (φ := ∼classicalReading φ) (t := t) h).cast
        (by simp [classicalReading]; ac_rfl)⟩
  | .positiveExists (Γ := Γ) (φ := φ) (t := t) d => by
      obtain ⟨hd⟩ := ljToLK d
      have h : ⊢ᴸᴷ¹ ∼(Γ.map classicalReading) + ⦃(classicalReading φ)/[t]⦄ :=
        hd.cast (by simp [headToLK, classicalReading_rew, Rewriting.subst])
      exact ⟨(LK.Derivation.exs (φ := classicalReading φ) (t := t) h).cast
        (by simp [headToLK, classicalReading])⟩
  | .negativeExists (Γ := Γ) (Ξ := Ξ) (φ := φ) d => by
      obtain ⟨h⟩ := ljToLK d
      have hΞ : headToLK Ξ.shift = (headToLK Ξ)⁺ := by
        cases Ξ with
        | none => simp [headToLK, Rewriting.shifts]
        | some ψ => simp [headToLK, LJ.Head.shift, Rewriting.shifts, classicalReading_rew, Rewriting.shift]
      have h' : ⊢ᴸᴷ¹ (∼(Γ.map classicalReading) + headToLK Ξ)⁺ + ⦃(∼classicalReading φ).free⦄ :=
        h.cast (by
          simp [hΞ, Rewriting.shifts, Multiset.map_map, classicalReading_rew,
            Rewriting.free, Rewriting.shift, Multiset.map_tilde_comm, add_comm, add_left_comm])
      exact ⟨(LK.Derivation.all h').cast (by simp [classicalReading]; ac_rfl)⟩

omit [L.DecidableEq] in
/-- Syntactic embedding of an intuitionistic theory into a classical theory
whose theorems include the classical reading of every source axiom. -/
theorem classical_provable_of_intuitionistic {S : Theoryᵢ L} {U : Theory L} {A : Sentenceᵢ L}
    (hax : ∀ B ∈ S, U ⊢ classicalReading B) (h : S ⊢ A) : U ⊢ classicalReading A := by
  obtain ⟨d⟩ := h
  obtain ⟨hlk⟩ := ljToLK d.derivation
  have hT : (classicalReading '' S) ⊢ classicalReading A := by
    refine ⟨⟨d.axioms.map classicalReading, ?_, ?_⟩⟩
    · intro ψ hψ
      obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hψ
      exact ⟨B, d.axioms_mem B hB, rfl⟩
    · exact hlk.cast (by
        simp [headToLK, Multiset.map_map, classicalReading_rew,
          Rewriting.emb, Multiset.map_tilde_comm, add_comm])
  have hcut : (classicalReading '' S) ⪯ U :=
    Entailment.WeakerThan.ofAxm! fun {ψ} hψ => by
      rcases hψ with ⟨B, hB, rfl⟩
      exact hax B hB
  exact hcut.pbl hT

end ChoiceFreeLJ

/- Choice-free `Entailment.Int` instance on `OpenTheory L` built from explicit `LJ.Derivation`
rules without `abel`, overriding `OpenTheory.int` locally across this module so propositional
steps never pull in `Classical.choice`. -/
local instance (priority := high) choiceFreeOpenTheoryInt {L : Language} [L.DecidableEq]
    (T : OpenTheory L) : Entailment.Int T where
  mdp := OpenTheory.mp
  neg_equiv := fun {φ} => otPure <| positiveAnd
    (positiveImply (φ := ∼φ) (ψ := φ 🡒 ⊥)
      ((ljEta (φ 🡒 ⊥)).cast (by simp only [Semiformulaᵢ.neg_def, zero_add]) rfl))
    (positiveImply (φ := φ 🡒 ⊥) (ψ := ∼φ)
      ((ljEta (φ 🡒 ⊥)).cast (by simp only [zero_add]) (by simp only [Semiformulaᵢ.neg_def])))
  verum := otPure LJ.Derivation.verum
  implyK := fun {φ ψ} => otPure (ljImplyK φ ψ)
  implyS := fun {φ ψ χ} => otPure (ljImplyS φ ψ χ)
  and₁ := fun {φ ψ} => otPure (ljAnd₁ φ ψ)
  and₂ := fun {φ ψ} => otPure (ljAnd₂ φ ψ)
  and₃ := fun {φ ψ} => otPure (ljAnd₃ φ ψ)
  or₁ := fun {φ ψ} => otPure (ljOr₁ φ ψ)
  or₂ := fun {φ ψ} => otPure (ljOr₂ φ ψ)
  or₃ := fun {φ ψ χ} => otPure (ljOr₃ φ ψ χ)
  efq := fun {φ} => otPure (ljEfq φ)

private theorem N_elim {L : Language} [L.DecidableEq] {T : OpenTheory L}
    {Γ : List (Propositionᵢ L)} {φ : Propositionᵢ L}
    (hn : Γ ⊢[T] ∼φ) (h : Γ ⊢[T] φ) : Γ ⊢[T] ⊥ :=
  Entailment.mdp (Entailment.mdp (Entailment.C_of_E_mp Entailment.neg_equiv) hn) h

private theorem otOrNegToImp {T : OpenTheory ℒₒᵣ}
    (φ ψ : Propositionᵢ ℒₒᵣ) : T ⊢ (∼φ ⋎ ψ) 🡒 (φ 🡒 ψ) := by
  open Entailment in
  exact CA_of_C_of_C (FiniteContext.deduct' <| FiniteContext.deduct <|
    efq ⨀ N_elim (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))) implyK

private theorem otDecImpToOrNeg {T : OpenTheory ℒₒᵣ}
    (φ ψ : Propositionᵢ ℒₒᵣ) : T ⊢ (φ ⋎ ∼φ) 🡒 (φ 🡒 ψ) 🡒 (∼φ ⋎ ψ) := by
  open Entailment in
  exact CA_of_C_of_C (FiniteContext.deduct' <| FiniteContext.deduct <|
    A_intro_right <| mdp (FiniteContext.by_axm (.head _)) (FiniteContext.by_axm (.tail _ (.head _))))
    (C_trans or₁ implyK)

private theorem otOrNeg2ToAndImp {T : OpenTheory ℒₒᵣ}
    (φ ψ χ : Propositionᵢ ℒₒᵣ) : T ⊢ ((∼φ ⋎ ∼ψ) ⋎ χ) 🡒 (φ ⋏ ψ) 🡒 χ := by
  open Entailment in
  exact CA_of_C_of_C (CA_of_C_of_C
    (FiniteContext.deduct' <| FiniteContext.deduct <|
      efq ⨀ N_elim (FiniteContext.by_axm (.tail _ (.head _))) (K_left (FiniteContext.by_axm (.head _))))
    (FiniteContext.deduct' <| FiniteContext.deduct <|
      efq ⨀ N_elim (FiniteContext.by_axm (.tail _ (.head _))) (K_right (FiniteContext.by_axm (.head _))))) implyK

private theorem otConjExtToImp2 {T : OpenTheory ℒₒᵣ}
    (φ ψ χ : Propositionᵢ ℒₒᵣ) : T ⊢ ((∼φ ⋎ (∼ψ ⋎ ⊥)) ⋎ χ) 🡒 φ 🡒 ψ 🡒 χ := by
  open Entailment in
  exact CA_of_C_of_C (CA_of_C_of_C
    (FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <|
      efq ⨀ N_elim (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.tail _ (.head _))))
    (CA_of_C_of_C
      (FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <|
        efq ⨀ N_elim (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
      (C_trans efq (C_trans implyK implyK)))) (C_trans implyK implyK)

private theorem otDecAndImpToOrNeg2 {T : OpenTheory ℒₒᵣ}
    (φ ψ χ : Propositionᵢ ℒₒᵣ) : T ⊢ (φ ⋎ ∼φ) 🡒 (ψ ⋎ ∼ψ) 🡒 ((φ ⋏ ψ) 🡒 χ) 🡒 ((∼φ ⋎ ∼ψ) ⋎ χ) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_right <| mdp (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))
          (K_intro (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))))
        (FiniteContext.deduct <| A_intro_left <| A_intro_right (FiniteContext.by_axm (.head _)))
        (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))))
      (FiniteContext.deduct <| A_intro_left <| A_intro_left (FiniteContext.by_axm (.head _)))
      (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))

private theorem otDecImp2ToConjExt {T : OpenTheory ℒₒᵣ}
    (φ ψ χ : Propositionᵢ ℒₒᵣ) : T ⊢ (φ ⋎ ∼φ) 🡒 (ψ ⋎ ∼ψ) 🡒 (φ 🡒 ψ 🡒 χ) 🡒 ((∼φ ⋎ (∼ψ ⋎ ⊥)) ⋎ χ) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_right <| mdp (mdp (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))
          (FiniteContext.by_axm (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
        (FiniteContext.deduct <| A_intro_left <| A_intro_right <| A_intro_left (FiniteContext.by_axm (.head _)))
        (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))))
      (FiniteContext.deduct <| A_intro_left <| A_intro_left (FiniteContext.by_axm (.head _)))
      (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))

/-! ## 2. Native Intuitionistic Syntax and `TextbookHA` -/

section TextbookHADefinition

/-- Native intuitionistic equality atom `s = t` in `ℒₒᵣ`. -/
abbrev eqForm {ξ : Type*} {n : Nat} (s t : Semiterm ℒₒᵣ ξ n) : Semiformulaᵢ ℒₒᵣ ξ n :=
  .rel Language.ORing.Rel.eq ![s, t]

/-- Native intuitionistic strict order atom `s < t` in `ℒₒᵣ`. -/
abbrev ltForm {ξ : Type*} {n : Nat} (s t : Semiterm ℒₒᵣ ξ n) : Semiformulaᵢ ℒₒᵣ ξ n :=
  .rel Language.ORing.Rel.lt ![s, t]

/-- Native intuitionistic weak order `s ≤ t`, defined as `s = t ⋎ s < t`. -/
abbrev leForm {ξ : Type*} {n : Nat} (s t : Semiterm ℒₒᵣ ξ n) : Semiformulaᵢ ℒₒᵣ ξ n :=
  eqForm s t ⋎ ltForm s t

/-- Maximum of a finite tuple of natural numbers (or `0` when `k = 0`). -/
def finMax {k : Nat} (f : Fin k → Nat) : Nat :=
  Fin.foldl k (fun acc i => max acc (f i)) 0

/-- Strict upper bound on the free-variable indices occurring in an open term, computed
directly by structural recursion on `Nat` without `Finset.max` or `Classical.choice`. -/
def termFvSup {L : Language} {n : Nat} : Semiterm L Nat n → Nat
  | #_ => 0
  | &x => x + 1
  | .func _ v => finMax fun i => termFvSup (v i)

/-- Strict upper bound on the free-variable indices occurring in an open intuitionistic
formula, computed directly on `Nat` without `Finset.max` or `Classical.choice`. -/
def fvSupᵢ {L : Language} : {n : Nat} → Semipropositionᵢ L n → Nat
  | _, .falsum => 0
  | _, .rel _ v => finMax fun i => termFvSup (v i)
  | _, .and φ ψ => max (fvSupᵢ φ) (fvSupᵢ ψ)
  | _, .or φ ψ => max (fvSupᵢ φ) (fvSupᵢ ψ)
  | _, .imp φ ψ => max (fvSupᵢ φ) (fvSupᵢ ψ)
  | _, .all φ => fvSupᵢ φ
  | _, .exs φ => fvSupᵢ φ

/-- Rewriting that binds free variables `&0, …, &(k - 1)` to bound variables `#0, …, #(k - 1)`
in `ℒₒᵣ`, closing an open formula into a `k`-variable semisentence. -/
def closeRewᵢ (k : Nat) : Rew ℒₒᵣ Nat 0 Empty (0 + k) :=
  Rew.bind Fin.elim0 fun x => if h : x < k then #(Fin.natAdd 0 ⟨x, h⟩) else ‘0’

/-- Native intuitionistic universal closure of an open arithmetic proposition, defined
entirely within `Semiformulaᵢ ℒₒᵣ` without `classicalReading`. -/
def univClᵢ (P : Propositionᵢ ℒₒᵣ) : Sentenceᵢ ℒₒᵣ :=
  ∀¹* (closeRewᵢ (fvSupᵢ P) ▹ P)

/-- Native intuitionistic successor induction formula for an arbitrary one-variable open
formula `φ` (which may contain arbitrary free parameters). -/
def succIndᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) : Propositionᵢ ℒₒᵣ :=
  φ/[‘0’] 🡒 (∀¹ (φ 🡒 (φ ⇜ ![‘#0 + 1’]))) 🡒 ∀¹ φ

/-! ### Native Intuitionistic Equality Axioms (`TextbookEq`) -/
namespace TextbookEq.Axiom

/-- Reflexivity of equality: `∀ x, x = x`. -/
abbrev eqRefl : Sentenceᵢ ℒₒᵣ := ∀¹ (eqForm #0 #0)

/-- Symmetry of equality: `∀ x y, x = y 🡒 y = x`. -/
abbrev eqSymm : Sentenceᵢ ℒₒᵣ := ∀¹ (∀¹ (eqForm #1 #0 🡒 eqForm #0 #1))

/-- Transitivity of equality: `∀ x y z, x = y 🡒 y = z 🡒 x = z`. -/
abbrev eqTrans : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (eqForm #2 #1 🡒 eqForm #1 #0 🡒 eqForm #2 #0)))

/-- Congruence of addition: `∀ x₁ x₂ y₁ y₂, x₁ = y₁ 🡒 x₂ = y₂ 🡒 x₁ + x₂ = y₁ + y₂`. -/
abbrev addCongr : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒 eqForm ‘#3 + #2’ ‘#1 + #0’))))

/-- Congruence of multiplication: `∀ x₁ x₂ y₁ y₂, x₁ = y₁ 🡒 x₂ = y₂ 🡒 x₁ * x₂ = y₁ * y₂`. -/
abbrev mulCongr : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒 eqForm ‘#3 * #2’ ‘#1 * #0’))))

/-- Congruence of equality: `∀ x₁ x₂ y₁ y₂, x₁ = y₁ 🡒 x₂ = y₂ 🡒 x₁ = x₂ 🡒 y₁ = y₂`. -/
abbrev eqCongr : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒 eqForm #3 #2 🡒 eqForm #1 #0))))

/-- Congruence of strict order: `∀ x₁ x₂ y₁ y₂, x₁ = y₁ 🡒 x₂ = y₂ 🡒 x₁ < x₂ 🡒 y₁ < y₂`. -/
abbrev ltCongr : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒 ltForm #3 #2 🡒 ltForm #1 #0))))

end TextbookEq.Axiom

/-- The seven native intuitionistic equality axioms for `ℒₒᵣ`. -/
inductive TextbookEq : Theoryᵢ ℒₒᵣ
  | refl : TextbookEq TextbookEq.Axiom.eqRefl
  | symm : TextbookEq TextbookEq.Axiom.eqSymm
  | trans : TextbookEq TextbookEq.Axiom.eqTrans
  | addCongr : TextbookEq TextbookEq.Axiom.addCongr
  | mulCongr : TextbookEq TextbookEq.Axiom.mulCongr
  | eqCongr : TextbookEq TextbookEq.Axiom.eqCongr
  | ltCongr : TextbookEq TextbookEq.Axiom.ltCongr

/-! ### Native Intuitionistic `PeanoMinus` Axioms (`TextbookPeanoMinus`) -/
namespace TextbookPeanoMinus.Axiom

/-- Additive identity: `∀ x, x + 0 = x`. -/
abbrev addZero : Sentenceᵢ ℒₒᵣ := ∀¹ (eqForm ‘#0 + 0’ #0)

/-- Associativity of addition: `∀ x y z, (x + y) + z = x + (y + z)`. -/
abbrev addAssoc : Sentenceᵢ ℒₒᵣ := ∀¹ (∀¹ (∀¹ (eqForm ‘(#2 + #1) + #0’ ‘#2 + (#1 + #0)’)))

/-- Commutativity of addition: `∀ x y, x + y = y + x`. -/
abbrev addComm : Sentenceᵢ ℒₒᵣ := ∀¹ (∀¹ (eqForm ‘#1 + #0’ ‘#0 + #1’))

/-- Bounded subtraction from strict order: `∀ x y, x < y 🡒 ∃ z, z < y + 1 ⋏ x + z = y`. -/
abbrev addEqOfLt : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (ltForm #1 #0 🡒 ∃¹ (ltForm #0 ‘#1 + 1’ ⋏ eqForm ‘#2 + #0’ #1)))

/-- Zero is the least element: `∀ x, 0 = x ⋎ 0 < x`. -/
abbrev zeroLe : Sentenceᵢ ℒₒᵣ := ∀¹ (leForm ‘0’ #0)

/-- Zero is strictly less than one: `0 < 1`. -/
abbrev zeroLtOne : Sentenceᵢ ℒₒᵣ := ltForm ‘0’ ‘1’

/-- Discreteness at zero: `∀ x, 0 < x 🡒 (1 = x ⋎ 1 < x)`. -/
abbrev oneLeOfZeroLt : Sentenceᵢ ℒₒᵣ := ∀¹ (ltForm ‘0’ #0 🡒 leForm ‘1’ #0)

/-- Strict order compatibility with addition: `∀ x y z, x < y 🡒 x + z < y + z`. -/
abbrev addLtAdd : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (ltForm #2 #1 🡒 ltForm ‘#2 + #0’ ‘#1 + #0’)))

/-- Multiplicative zero: `∀ x, x * 0 = 0`. -/
abbrev mulZero : Sentenceᵢ ℒₒᵣ := ∀¹ (eqForm ‘#0 * 0’ ‘0’)

/-- Multiplicative identity: `∀ x, x * 1 = x`. -/
abbrev mulOne : Sentenceᵢ ℒₒᵣ := ∀¹ (eqForm ‘#0 * 1’ #0)

/-- Associativity of multiplication: `∀ x y z, (x * y) * z = x * (y * z)`. -/
abbrev mulAssoc : Sentenceᵢ ℒₒᵣ := ∀¹ (∀¹ (∀¹ (eqForm ‘(#2 * #1) * #0’ ‘#2 * (#1 * #0)’)))

/-- Commutativity of multiplication: `∀ x y, x * y = y * x`. -/
abbrev mulComm : Sentenceᵢ ℒₒᵣ := ∀¹ (∀¹ (eqForm ‘#1 * #0’ ‘#0 * #1’))

/-- Strict order compatibility with positive multiplication:
`∀ x y z, (x < y ⋏ 0 < z) 🡒 x * z < y * z`. -/
abbrev mulLtMul : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ ((ltForm #2 #1 ⋏ ltForm ‘0’ #0) 🡒 ltForm ‘#2 * #0’ ‘#1 * #0’)))

/-- Left distributivity: `∀ x y z, x * (y + z) = x * y + x * z`. -/
abbrev distr : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ (eqForm ‘#2 * (#1 + #0)’ ‘#2 * #1 + #2 * #0’)))

/-- Irreflexivity of strict order: `∀ x, ∼(x < x)`. -/
abbrev ltIrrefl : Sentenceᵢ ℒₒᵣ := ∀¹ (∼ltForm #0 #0)

/-- Transitivity of strict order: `∀ x y z, (x < y ⋏ y < z) 🡒 x < z`. -/
abbrev ltTrans : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (∀¹ ((ltForm #2 #1 ⋏ ltForm #1 #0) 🡒 ltForm #2 #0)))

/-- Trichotomy of strict order: `∀ x y, x < y ⋎ x = y ⋎ y < x`. -/
abbrev ltTri : Sentenceᵢ ℒₒᵣ :=
  ∀¹ (∀¹ (ltForm #1 #0 ⋎ (eqForm #1 #0 ⋎ ltForm #0 #1)))

end TextbookPeanoMinus.Axiom

/-- Native intuitionistic `PeanoMinus` base theory over `ℒₒᵣ`, combining `TextbookEq`
with the 17 ordered-semiring axioms written directly in `Semiformulaᵢ ℒₒᵣ`. -/
inductive TextbookPeanoMinus : Theoryᵢ ℒₒᵣ
  | equal {φ : Sentenceᵢ ℒₒᵣ} : TextbookEq φ → TextbookPeanoMinus φ
  | addZero : TextbookPeanoMinus TextbookPeanoMinus.Axiom.addZero
  | addAssoc : TextbookPeanoMinus TextbookPeanoMinus.Axiom.addAssoc
  | addComm : TextbookPeanoMinus TextbookPeanoMinus.Axiom.addComm
  | addEqOfLt : TextbookPeanoMinus TextbookPeanoMinus.Axiom.addEqOfLt
  | zeroLe : TextbookPeanoMinus TextbookPeanoMinus.Axiom.zeroLe
  | zeroLtOne : TextbookPeanoMinus TextbookPeanoMinus.Axiom.zeroLtOne
  | oneLeOfZeroLt : TextbookPeanoMinus TextbookPeanoMinus.Axiom.oneLeOfZeroLt
  | addLtAdd : TextbookPeanoMinus TextbookPeanoMinus.Axiom.addLtAdd
  | mulZero : TextbookPeanoMinus TextbookPeanoMinus.Axiom.mulZero
  | mulOne : TextbookPeanoMinus TextbookPeanoMinus.Axiom.mulOne
  | mulAssoc : TextbookPeanoMinus TextbookPeanoMinus.Axiom.mulAssoc
  | mulComm : TextbookPeanoMinus TextbookPeanoMinus.Axiom.mulComm
  | mulLtMul : TextbookPeanoMinus TextbookPeanoMinus.Axiom.mulLtMul
  | distr : TextbookPeanoMinus TextbookPeanoMinus.Axiom.distr
  | ltIrrefl : TextbookPeanoMinus TextbookPeanoMinus.Axiom.ltIrrefl
  | ltTrans : TextbookPeanoMinus TextbookPeanoMinus.Axiom.ltTrans
  | ltTri : TextbookPeanoMinus TextbookPeanoMinus.Axiom.ltTri

/-- Full intuitionistic induction schema on open arithmetic formulas, universally closed
over all free parameters via `univClᵢ`. -/
def TextbookInductionScheme : Theoryᵢ ℒₒᵣ :=
  { ψ | ∃ φ : Semipropositionᵢ ℒₒᵣ 1, ψ = univClᵢ (succIndᵢ φ) }

/-- Textbook intuitionistic Heyting Arithmetic (`TextbookHA`) directly over Foundation's
`LJ` calculus: native intuitionistic `PeanoMinus` axioms (`TextbookPeanoMinus`, with
genuine implications `🡒`) together with the full intuitionistic induction schema
(`TextbookInductionScheme`). Contains no `intuitionisticReading` or `classicalReading`. -/
def TextbookHA : Theoryᵢ ℒₒᵣ := TextbookPeanoMinus ∪ TextbookInductionScheme

/-- Open-formula entailment wrapper for `TextbookHA`. -/
abbrev OpenTextbookHA : OpenTheory ℒₒᵣ := ⟨TextbookHA⟩

private abbrev THA : OpenTheory ℒₒᵣ := OpenTextbookHA

end TextbookHADefinition

/-! ## 3. Constructive Atomic Decidability and `TextbookHA ↔ OpenHeyting ↔ Heyting` -/

section TextbookEquivalence

private lemma fin_foldl_max_le {k : Nat} (f : Fin k → Nat) (a : Nat) :
    a ≤ Fin.foldl k (fun acc i => max acc (f i)) a ∧
      ∀ i : Fin k, f i ≤ Fin.foldl k (fun acc i => max acc (f i)) a := by
  induction k generalizing a with
  | zero => exact ⟨le_rfl, fun i => i.elim0⟩
  | succ k ih =>
      rw [Fin.foldl_succ]
      obtain ⟨h1, h2⟩ := ih (fun i => f i.succ) (max a (f 0))
      exact ⟨le_trans (le_max_left _ _) h1, fun i => Fin.cases (le_trans (le_max_right _ _) h1) h2 i⟩

private lemma rew_eq_on_lt_termFvSup {L : Language} {ξ : Type*} {n m : Nat}
    {ω₁ ω₂ : Rew L Nat n ξ m} (t : Semiterm L Nat n)
    (hb : ∀ i : Fin n, ω₁ #i = ω₂ #i) (hf : ∀ x < termFvSup t, ω₁ &x = ω₂ &x) :
    ω₁ t = ω₂ t := by
  induction t with
  | bvar i => exact hb i
  | fvar x => exact hf x (Nat.lt_succ_self x)
  | func f v ih =>
      simp only [Rew.func]; congr 1; funext i
      exact ih i fun x hx => hf x (lt_of_lt_of_le hx ((fin_foldl_max_le (fun j => termFvSup (v j)) 0).2 i))

private lemma rew_eq_on_lt_fvSupᵢ {L : Language} {ξ : Type*} {n m : Nat}
    {ω₁ ω₂ : Rew L Nat n ξ m} (φ : Semipropositionᵢ L n)
    (hb : ∀ i : Fin n, ω₁ #i = ω₂ #i) (hf : ∀ x < fvSupᵢ φ, ω₁ &x = ω₂ &x) :
    ω₁ ▹ φ = ω₂ ▹ φ := by
  induction φ using Semiformulaᵢ.rec' generalizing m with
  | hFalsum => rfl
  | hRel r v =>
      simp only [Semiformulaᵢ.rew_rel]; congr 1; funext i
      exact rew_eq_on_lt_termFvSup (v i) hb fun x hx =>
        hf x (lt_of_lt_of_le hx ((fin_foldl_max_le (fun j => termFvSup (v j)) 0).2 i))
  | hAnd _ _ ih₁ ih₂ =>
      simp only [LogicalConnective.HomClass.map_and]; congr 1
      · exact ih₁ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_left _ _))
      · exact ih₂ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_right _ _))
  | hOr _ _ ih₁ ih₂ =>
      simp only [LogicalConnective.HomClass.map_or]; congr 1
      · exact ih₁ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_left _ _))
      · exact ih₂ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_right _ _))
  | hImp _ _ ih₁ ih₂ =>
      simp only [LogicalConnective.HomClass.map_imply]; congr 1
      · exact ih₁ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_left _ _))
      · exact ih₂ hb fun x hx => hf x (lt_of_lt_of_le hx (le_max_right _ _))
  | hAll _ ih =>
      simp only [Rewriting.app_all]; congr 1
      exact ih (fun i => Fin.cases rfl (fun j => by simp [Rew.q, hb j]) i)
        (fun x hx => by simp [Rew.q_fvar, hf x hx])
  | hExs _ ih =>
      simp only [Rewriting.app_exs]; congr 1
      exact ih (fun i => Fin.cases rfl (fun j => by simp [Rew.q, hb j]) i)
        (fun x hx => by simp [Rew.q_fvar, hf x hx])

private def finsetSup (s : Finset Nat) : Nat := s.max.recBotCoe 0 Nat.succ

private lemma finsetSup_union (s t : Finset Nat) :
    finsetSup (s ∪ t) = max (finsetSup s) (finsetSup t) := by
  simp only [finsetSup, Finset.max_union]
  cases hs : s.max <;> cases ht : t.max
  · rfl
  · simp
  · simp
  · rw [← WithBot.coe_max]; change max _ _ + 1 = max (_ + 1) (_ + 1); omega

private lemma finsetSup_biUnion_fin {k : Nat} (f : Fin k → Finset Nat) :
    finsetSup (Finset.biUnion Finset.univ f) = finMax fun i => finsetSup (f i) := by
  have hgen : ∀ (m : Nat) (g : Fin m → Finset Nat) (a : Nat),
      max a (finsetSup (Finset.biUnion Finset.univ g)) =
        Fin.foldl m (fun acc i => max acc (finsetSup (g i))) a := by
    intro m; induction m with
    | zero => intro g a; simp [finsetSup]
    | succ m ih =>
        intro g a
        have hunion : (Finset.univ : Finset (Fin (m + 1))).biUnion g =
            g 0 ∪ Finset.univ.biUnion (fun i : Fin m => g i.succ) := by
          ext x; simp [Fin.exists_fin_succ]
        rw [Fin.foldl_succ, ← ih (fun i => g i.succ) (max a (finsetSup (g 0))),
          hunion, finsetSup_union, max_assoc]
  simpa [finMax] using hgen k f 0

private lemma termFvSup_eq_finsetSup {L : Language} {n : Nat} (t : Semiterm L Nat n) :
    termFvSup t = finsetSup t.freeVariables := by
  induction t with
  | bvar _ => simp [termFvSup, finsetSup]
  | fvar _ => simp [termFvSup, finsetSup]
  | func f v ih =>
      simp only [termFvSup, Semiterm.freeVariables_func, finsetSup_biUnion_fin, ih]

/-- Native intuitionistic free-variable upper bound agrees with `classicalReading`'s `fvSup`. -/
theorem fvSupᵢ_eq_classical {L : Language} {n : Nat} (φ : Semipropositionᵢ L n) :
    fvSupᵢ φ = (classicalReading φ).fvSup := by
  change fvSupᵢ φ = finsetSup (classicalReading φ).freeVariables
  induction φ using Semiformulaᵢ.rec' with
  | hFalsum => simp [fvSupᵢ, classicalReading, finsetSup]
  | hRel r v =>
      simp only [fvSupᵢ, classicalReading, Semiformula.freeVariables_rel, finsetSup_biUnion_fin,
        termFvSup_eq_finsetSup]
  | hAnd _ _ ih₁ ih₂ => simp [fvSupᵢ, classicalReading, finsetSup_union, ih₁, ih₂]
  | hOr _ _ ih₁ ih₂ => simp [fvSupᵢ, classicalReading, finsetSup_union, ih₁, ih₂]
  | hImp _ _ ih₁ ih₂ =>
      simp [fvSupᵢ, classicalReading, Semiformula.imp_eq, finsetSup_union, ih₁, ih₂]
  | hAll _ ih => simpa [fvSupᵢ, classicalReading] using ih
  | hExs _ ih => simpa [fvSupᵢ, classicalReading] using ih

/-- Native universal closure `univClᵢ` coincides definitionally with `univCloseᵢ`. -/
theorem univClᵢ_eq_univCloseᵢ (P : Propositionᵢ ℒₒᵣ) :
    univClᵢ P = univCloseᵢ P := by
  unfold univClᵢ univCloseᵢ
  rw [fvSupᵢ_eq_classical P]
  rfl

private lemma emb_univClᵢ (P : Propositionᵢ ℒₒᵣ) :
    (univClᵢ P : Propositionᵢ ℒₒᵣ) = ∀¹* (Rew.fixitr 0 (fvSupᵢ P) ▹ P) := by
  change Rewriting.emb (∀¹* (closeRewᵢ (fvSupᵢ P) ▹ P)) = ∀¹* (Rew.fixitr 0 (fvSupᵢ P) ▹ P)
  rw [Rewriting.emb_allClosure]; refine congrArg (∀¹* ·) ?_
  unfold Rewriting.emb; rw [← TransitiveRewriting.comp_app]
  apply rew_eq_on_lt_fvSupᵢ
  · intro i; exact i.elim0
  · intro x hx; simp [closeRewᵢ, Rew.comp_app, Rew.fixitr_fvar, hx]

/-- `classicalReading` maps native `univClᵢ` to Foundation's classical `Semiformula.univCl`. -/
theorem classicalReading_univClᵢ (P : Propositionᵢ ℒₒᵣ) :
    classicalReading (univClᵢ P) = (classicalReading P).univCl := by
  apply (Semiformula.coe_inj _ _).mp
  rw [Semiformula.coe_univCl_eq_univCl']
  change Rewriting.emb (classicalReading (univClᵢ P)) =
    ∀¹* (Rew.fixitr 0 (classicalReading P).fvSup ▹ classicalReading P)
  rw [← classicalReading_rew, emb_univClᵢ, fvSupᵢ_eq_classical, classicalReading_allClosure,
    classicalReading_rew]

private theorem thaByAxm {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ TextbookHA) :
    OpenTextbookHA ⊢ (A : Propositionᵢ ℒₒᵣ) :=
  OpenTheory.byAxiom (T := OpenTextbookHA) hA

private theorem thaSpec1 {φ : Semisentenceᵢ ℒₒᵣ 1} (h : (∀¹ φ : Sentenceᵢ ℒₒᵣ) ∈ TextbookHA)
    (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 1)/[t] := by
  have h1 : OpenTextbookHA ⊢ ∀¹ (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 1) := by
    simpa [Rewriting.app_all, Rew.q_emb] using thaByAxm h
  exact OpenTheory.specialize h1 t

private theorem thaSpec2 {φ : Semisentenceᵢ ℒₒᵣ 2}
    (h : (∀¹ (∀¹ φ) : Sentenceᵢ ℒₒᵣ) ∈ TextbookHA) (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 2) ⇜ ![t, s]) := by
  have h0 : OpenTextbookHA ⊢ ∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 2) := by
    simpa [allClosure_succ, Rewriting.app_all, Rew.q_emb] using thaByAxm h
  exact OpenTheory.specializeClosure h0 ![t, s]

private theorem thaSpec3 {φ : Semisentenceᵢ ℒₒᵣ 3}
    (h : (∀¹ (∀¹ (∀¹ φ)) : Sentenceᵢ ℒₒᵣ) ∈ TextbookHA) (r s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 3) ⇜ ![t, s, r]) := by
  have h0 : OpenTextbookHA ⊢ ∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 3) := by
    simpa [allClosure_succ, Rewriting.app_all, Rew.q_emb] using thaByAxm h
  exact OpenTheory.specializeClosure h0 ![t, s, r]

private theorem thaSpec4 {φ : Semisentenceᵢ ℒₒᵣ 4}
    (h : (∀¹ (∀¹ (∀¹ (∀¹ φ))) : Sentenceᵢ ℒₒᵣ) ∈ TextbookHA)
    (a b c d : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 4) ⇜ ![d, c, b, a]) := by
  have h0 : OpenTextbookHA ⊢ ∀¹* (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 4) := by
    simpa [allClosure_succ, Rewriting.app_all, Rew.q_emb] using thaByAxm h
  exact OpenTheory.specializeClosure h0 ![d, c, b, a]

/-- Reflexivity of equality in `OpenTextbookHA`. -/
theorem tha_eq_refl (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ eqForm t t := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec1 (Or.inl (TextbookPeanoMinus.equal TextbookEq.refl)) t

/-- Symmetry of equality in `OpenTextbookHA`. -/
theorem tha_eq_symm (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm s t 🡒 eqForm t s := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec2 (Or.inl (TextbookPeanoMinus.equal TextbookEq.symm)) s t

/-- Transitivity of equality in `OpenTextbookHA`. -/
theorem tha_eq_trans (r s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm r s 🡒 eqForm s t 🡒 eqForm r t := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec3 (Or.inl (TextbookPeanoMinus.equal TextbookEq.trans)) r s t

/-- Addition congruence in `OpenTextbookHA`. -/
theorem tha_add_congr (a b c d : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm a c 🡒 eqForm b d 🡒 eqForm ‘!!a + !!b’ ‘!!c + !!d’ := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec4 (Or.inl (TextbookPeanoMinus.equal TextbookEq.addCongr)) a b c d

/-- Multiplication congruence in `OpenTextbookHA`. -/
theorem tha_mul_congr (a b c d : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm a c 🡒 eqForm b d 🡒 eqForm ‘!!a * !!b’ ‘!!c * !!d’ := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec4 (Or.inl (TextbookPeanoMinus.equal TextbookEq.mulCongr)) a b c d

/-- Equality congruence in `OpenTextbookHA`. -/
theorem tha_eq_congr (a b c d : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm a c 🡒 eqForm b d 🡒 eqForm a b 🡒 eqForm c d := by
  simpa [eqForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec4 (Or.inl (TextbookPeanoMinus.equal TextbookEq.eqCongr)) a b c d

/-- Strict order congruence in `OpenTextbookHA`. -/
theorem tha_lt_congr (a b c d : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm a c 🡒 eqForm b d 🡒 ltForm a b 🡒 ltForm c d := by
  simpa [eqForm, ltForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec4 (Or.inl (TextbookPeanoMinus.equal TextbookEq.ltCongr)) a b c d

/-- Irreflexivity of `<` in `OpenTextbookHA`. -/
theorem tha_lt_irrefl (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ ∼ltForm t t := by
  simpa [ltForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec1 (Or.inl TextbookPeanoMinus.ltIrrefl) t

/-- Transitivity of `<` in `OpenTextbookHA`. -/
theorem tha_lt_trans (r s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ (ltForm r s ⋏ ltForm s t) 🡒 ltForm r t := by
  simpa [ltForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec3 (Or.inl TextbookPeanoMinus.ltTrans) r s t

/-- Trichotomy of `<` and `=` in `OpenTextbookHA`. -/
theorem tha_lt_tri (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm s t ⋎ (eqForm s t ⋎ ltForm t s) := by
  simpa [eqForm, ltForm, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two] using
    thaSpec2 (Or.inl TextbookPeanoMinus.ltTri) s t

/-- Strict inequality implies non-equality in `OpenTextbookHA` (`s < t 🡒 ∼(s = t)`). -/
theorem tha_ne_of_lt (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm s t 🡒 ∼eqForm s t := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    N_elim (FiniteContext.of (tha_lt_irrefl s)) <|
      mdp (mdp (mdp (FiniteContext.of (tha_lt_congr s t s s)) (FiniteContext.of (tha_eq_refl s)))
        (mdp (FiniteContext.of (tha_eq_symm s t)) (FiniteContext.by_axm (.head _))))
        (FiniteContext.by_axm (.tail _ (.head _)))

/-- Constructive decidability of equality in `OpenTextbookHA` (`s = t ⋎ ∼(s = t)`),
derived purely from trichotomy, irreflexivity, and equality congruence. -/
theorem tha_eq_decidable (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm s t ⋎ ∼eqForm s t := by
  have hlt : OpenTextbookHA ⊢ ltForm s t 🡒 (eqForm s t ⋎ ∼eqForm s t) :=
    otTrans (tha_ne_of_lt s t) (otPure (ljOr₂ _ _))
  have heq : OpenTextbookHA ⊢ eqForm s t 🡒 (eqForm s t ⋎ ∼eqForm s t) :=
    otPure (ljOr₁ _ _)
  have hgt : OpenTextbookHA ⊢ ltForm t s 🡒 (eqForm s t ⋎ ∼eqForm s t) :=
    otTrans (otTrans (tha_ne_of_lt t s) (otContrapose (tha_eq_symm s t))) (otPure (ljOr₂ _ _))
  exact otMp (otOrElim hlt (otOrElim heq hgt)) (tha_lt_tri s t)

/-- Constructive decidability of strict order in `OpenTextbookHA` (`s < t ⋎ ∼(s < t)`),
derived purely from trichotomy, irreflexivity, transitivity, and order congruence. -/
theorem tha_lt_decidable (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm s t ⋎ ∼ltForm s t := by
  open Entailment in
  refine of_C_of_C_of_A or₁ (CA_of_C_of_C ?_ ?_) (tha_lt_tri s t)
  · exact FiniteContext.deduct' <| A_intro_right <| FiniteContext.deduct <|
      N_elim (FiniteContext.of (tha_lt_irrefl s)) <|
        mdp (mdp (mdp (FiniteContext.of (tha_lt_congr s t s s)) (FiniteContext.of (tha_eq_refl s)))
          (mdp (FiniteContext.of (tha_eq_symm s t)) (FiniteContext.by_axm (.tail _ (.head _)))))
          (FiniteContext.by_axm (.head _))
  · exact FiniteContext.deduct' <| A_intro_right <| FiniteContext.deduct <|
      N_elim (FiniteContext.of (tha_lt_irrefl t)) <|
        mdp (FiniteContext.of (tha_lt_trans t s t))
          (K_intro (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _)))

private lemma op_eq_eq : (Language.Eq.eq : (ℒₒᵣ).Rel 2) = Language.ORing.Rel.eq := rfl
private lemma op_lt_eq : (Language.LT.lt : (ℒₒᵣ).Rel 2) = Language.ORing.Rel.lt := rfl
private lemma zero_func_eq {ξ : Type*} {n : Nat} :
    (Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.zero ![] : Semiterm ℒₒᵣ ξ n) = ‘0’ := by
  change Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.zero ![] =
    Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.zero _
  congr 1; funext i; exact i.elim0
private lemma one_func_eq {ξ : Type*} {n : Nat} :
    (Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.one ![] : Semiterm ℒₒᵣ ξ n) = ‘1’ := by
  change Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.one ![] =
    Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.one _
  congr 1; funext i; exact i.elim0

private lemma rew_rel2 {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (r : (ℒₒᵣ).Rel 2) (s t : Semiterm ℒₒᵣ ξ₁ n₁) :
    ω ▹ Semiformulaᵢ.rel r ![s, t] = Semiformulaᵢ.rel r ![ω s, ω t] := by
  simp only [Semiformulaᵢ.rew_rel, Semiformulaᵢ.rel.injEq, heq_eq_eq, true_and]
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact k.elim0

private lemma rew_eqForm {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (s t : Semiterm ℒₒᵣ ξ₁ n₁) : ω ▹ eqForm s t = eqForm (ω s) (ω t) :=
  rew_rel2 ω Language.ORing.Rel.eq s t

private lemma rew_ltForm {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (s t : Semiterm ℒₒᵣ ξ₁ n₁) : ω ▹ ltForm s t = ltForm (ω s) (ω t) :=
  rew_rel2 ω Language.ORing.Rel.lt s t

private lemma rew_leForm {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (s t : Semiterm ℒₒᵣ ξ₁ n₁) : ω ▹ leForm s t = leForm (ω s) (ω t) := by
  simp only [leForm, LogicalConnective.HomClass.map_or, rew_eqForm, rew_ltForm]

private lemma allClosure_cast_eq {m₁ m₂ : Nat} (h : m₁ = m₂) (E : Semipropositionᵢ ℒₒᵣ m₁) :
    ∀¹* (Rew.cast h ▹ E) = ∀¹* E := by subst h; simp

private theorem otCloseN {T : OpenTheory ℒₒᵣ} {n : Nat} {φ : Semisentenceᵢ ℒₒᵣ n}
    (h : T ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ n) ⇜ fun i : Fin n => &i.val)) :
    T.theory ⊢ ∀¹* φ := by
  have hcl := OpenTheory.close h n
  have heq : ∀¹* (Rew.fixitr 0 n ▹ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ n) ⇜
      fun i : Fin n => &i.val)) = ((∀¹* φ : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
    rw [← allClosure_cast_eq (Nat.zero_add n)]
    change ∀¹* (Rew.cast (Nat.zero_add n) ▹ (Rew.fixitr 0 n ▹
      ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ n) ⇜ fun i : Fin n => &i.val))) =
      Rewriting.emb (∀¹* φ)
    rw [Rewriting.emb_allClosure]; refine congrArg (∀¹* ·) ?_
    unfold Rewriting.emb Rewriting.subst
    rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
    exact Rewriting.smul_ext' (by ext i; simp [Rew.comp_app, Rew.fixitr_fvar]; exact Empty.elim i)
  rw [heq] at hcl
  exact OpenTheory.toTheory (T := T) hcl

private theorem otClose1 {T : OpenTheory ℒₒᵣ} {φ : Semisentenceᵢ ℒₒᵣ 1}
    (h : T ⊢ (Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 1)/[&0]) : T.theory ⊢ ∀¹ φ := by
  refine otCloseN (n := 1) (φ := φ) (by
    convert h using 2; funext i; rcases i with ⟨_ | _, hi⟩; rfl; omega)

private theorem otClose2 {T : OpenTheory ℒₒᵣ} {φ : Semisentenceᵢ ℒₒᵣ 2}
    (h : T ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 2) ⇜ ![&0, &1])) :
    T.theory ⊢ ∀¹ (∀¹ φ) := by
  refine otCloseN (n := 2) (φ := φ) (by
    convert h using 2; funext i; rcases i with ⟨_ | _ | _, hi⟩; rfl; rfl; omega)

private theorem otClose3 {T : OpenTheory ℒₒᵣ} {φ : Semisentenceᵢ ℒₒᵣ 3}
    (h : T ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 3) ⇜ ![&0, &1, &2])) :
    T.theory ⊢ ∀¹ (∀¹ (∀¹ φ)) := by
  refine otCloseN (n := 3) (φ := φ) (by
    convert h using 2; funext i; rcases i with ⟨_ | _ | _ | _, hi⟩; rfl; rfl; rfl; omega)

private theorem otClose4 {T : OpenTheory ℒₒᵣ} {φ : Semisentenceᵢ ℒₒᵣ 4}
    (h : T ⊢ ((Rewriting.emb φ : Semipropositionᵢ ℒₒᵣ 4) ⇜ ![&0, &1, &2, &3])) :
    T.theory ⊢ ∀¹ (∀¹ (∀¹ (∀¹ φ))) := by
  refine otCloseN (n := 4) (φ := φ) (by
    convert h using 2; funext i; rcases i with ⟨_ | _ | _ | _ | _, hi⟩; rfl; rfl; rfl; rfl; omega)

private lemma subst2_q_1 (t₀ t₁ : SyntacticTerm ℒₒᵣ) :
    (Rew.subst ![t₀, t₁]).q (#1 : Semiterm ℒₒᵣ Nat 3) = Rew.bShift t₀ := rfl

private lemma subst2_q_2 (t₀ t₁ : SyntacticTerm ℒₒᵣ) :
    (Rew.subst ![t₀, t₁]).q (#2 : Semiterm ℒₒᵣ Nat 3) = Rew.bShift t₁ := rfl

private lemma fin2_vec_eq {α : Type*} {f g : Fin 2 → α} (h0 : f 0 = g 0) (h1 : f 1 = g 1) :
    f = g := by
  funext i
  cases i using Fin.cases with
  | zero => exact h0
  | succ j => cases j using Fin.cases with | zero => exact h1 | succ k => exact k.elim0

/-- Every `PeanoMinus` axiom's faithful intuitionistic reading is provable in `TextbookHA`. -/
theorem textbookHA_proves_peanoMinus_reading {A : ArithmeticSentence} (hA : A ∈ PeanoMinus) :
    TextbookHA ⊢ intuitionisticReading A := by
  cases hA with
  | equal _ heq =>
      cases heq with
      | refl =>
          exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl (TextbookPeanoMinus.equal TextbookEq.refl)))
      | symm =>
          refine otClose2 (T := OpenTextbookHA) (φ := ∼eqForm #1 #0 ⋎ eqForm #0 #1) ?_
          simpa [Rewriting.subst, rew_eqForm] using
            otMp (otMp (otDecImpToOrNeg _ _) (tha_eq_decidable &1 &0)) (tha_eq_symm &1 &0)
      | trans =>
          refine otClose3 (T := OpenTextbookHA) (φ := ∼eqForm #2 #1 ⋎ (∼eqForm #1 #0 ⋎ eqForm #2 #0)) ?_
          have h1 : OpenTextbookHA ⊢ eqForm &2 &1 🡒 (∼eqForm &1 &0 ⋎ eqForm &2 &0) :=
            otTrans (tha_eq_trans &2 &1 &0) (otMp (otDecImpToOrNeg _ _) (tha_eq_decidable &1 &0))
          simpa [Rewriting.subst, rew_eqForm] using
            otMp (otMp (otDecImpToOrNeg _ _) (tha_eq_decidable &2 &1)) h1
      | funcExt f =>
          cases f with
          | zero | one =>
              exact OpenTheory.toTheory (T := OpenTextbookHA) (by
                first
                | simpa [Theory.Eq.funcExt, intuitionisticReading, Matrix.conj, eqForm,
                    Semiformula.Operator.eq_def, Semiformula.neg, Matrix.empty_eq,
                    Rewriting.emb, rew_rel2, op_eq_eq, zero_func_eq] using
                    (otOrRight (A := (⊥ : Propositionᵢ ℒₒᵣ)) (tha_eq_refl ‘0’))
                | simpa [Theory.Eq.funcExt, intuitionisticReading, Matrix.conj, eqForm,
                    Semiformula.Operator.eq_def, Semiformula.neg, Matrix.empty_eq,
                    Rewriting.emb, rew_rel2, op_eq_eq, one_func_eq] using
                    (otOrRight (A := (⊥ : Propositionᵢ ℒₒᵣ)) (tha_eq_refl ‘1’)))
          | add | mul =>
              have hbinFunc (f : Language.ORing.Func 2)
                  (hcongr : OpenTextbookHA ⊢ eqForm &0 &2 🡒 eqForm &1 &3 🡒
                    eqForm (Semiterm.func f ![&0, &1]) (Semiterm.func f ![&2, &3])) :
                  TextbookHA ⊢ intuitionisticReading (Theory.Eq.funcExt f) := by
                have h := otMp (otMp (otMp (otDecImp2ToConjExt _ _ _)
                  (tha_eq_decidable &0 &2)) (tha_eq_decidable &1 &3)) hcongr
                have hc := otClose4 (T := OpenTextbookHA)
                  (φ := ((∼eqForm #0 #2 ⋎ (∼eqForm #1 #3 ⋎ ⊥)) ⋎
                    eqForm (Semiterm.func f ![#0, #1]) (Semiterm.func f ![#2, #3]))) (by
                  simpa [Rewriting.subst, rew_eqForm, Rew.func, Matrix.fun_eq_vec_two] using h)
                have htarget : intuitionisticReading (Theory.Eq.funcExt f) =
                    ∀¹ (∀¹ (∀¹ (∀¹ (((∼eqForm #0 #2 ⋎ (∼eqForm #1 #3 ⋎ ⊥)) ⋎
                      eqForm (Semiterm.func f ![#0, #1]) (Semiterm.func f ![#2, #3])) :
                        Semisentenceᵢ ℒₒᵣ 4)))) := by
                  simp only [Theory.Eq.funcExt, PNP.TranslationErasure.reading_allClosure, allClosure_succ]
                  simp [intuitionisticReading, Matrix.conj, Matrix.vecTail,
                    Semiformula.Operator.eq_def, Semiformula.neg, Fin.addCast, eqForm, op_eq_eq]
                  exact ⟨fin2_vec_eq rfl rfl, fin2_vec_eq rfl rfl⟩
                rwa [htarget]
              first
              | exact hbinFunc Language.ORing.Func.add (tha_add_congr &0 &1 &2 &3)
              | exact hbinFunc Language.ORing.Func.mul (tha_mul_congr &0 &1 &2 &3)
      | relExt r =>
          have hbinRel (r : Language.ORing.Rel 2)
              (hdec : OpenTextbookHA ⊢
                Semiformulaᵢ.rel r ![&0, &1] ⋎ ∼Semiformulaᵢ.rel r ![&0, &1])
              (hcongr : OpenTextbookHA ⊢ eqForm &0 &2 🡒 eqForm &1 &3 🡒
                Semiformulaᵢ.rel r ![&0, &1] 🡒 Semiformulaᵢ.rel r ![&2, &3]) :
              TextbookHA ⊢ intuitionisticReading (Theory.Eq.relExt r) := by
            have h1 : OpenTextbookHA ⊢ eqForm &0 &2 🡒 eqForm &1 &3 🡒
                (∼Semiformulaᵢ.rel r ![&0, &1] ⋎ Semiformulaᵢ.rel r ![&2, &3]) := by
              open Entailment in
              exact FiniteContext.deduct' <| FiniteContext.deduct <|
                mdp (mdp (FiniteContext.of (otDecImpToOrNeg _ _)) (FiniteContext.of hdec))
                  (mdp (mdp (FiniteContext.of hcongr)
                    (FiniteContext.by_axm (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
            have h := otMp (otMp (otMp (otDecImp2ToConjExt _ _ _)
              (tha_eq_decidable &0 &2)) (tha_eq_decidable &1 &3)) h1
            have hc := otClose4 (T := OpenTextbookHA)
              (φ := ((∼eqForm #0 #2 ⋎ (∼eqForm #1 #3 ⋎ ⊥)) ⋎
                (∼Semiformulaᵢ.rel r ![#0, #1] ⋎ Semiformulaᵢ.rel r ![#2, #3]))) (by
              simpa [Rewriting.subst, rew_eqForm, rew_rel2] using h)
            have htarget : intuitionisticReading (Theory.Eq.relExt r) =
                ∀¹ (∀¹ (∀¹ (∀¹ (((∼eqForm #0 #2 ⋎ (∼eqForm #1 #3 ⋎ ⊥)) ⋎
                  (∼Semiformulaᵢ.rel r ![#0, #1] ⋎ Semiformulaᵢ.rel r ![#2, #3])) :
                    Semisentenceᵢ ℒₒᵣ 4)))) := by
              simp only [Theory.Eq.relExt, PNP.TranslationErasure.reading_allClosure, allClosure_succ]
              simp [intuitionisticReading, Matrix.conj, Matrix.vecTail,
                Semiformula.Operator.eq_def, Semiformula.neg, Fin.addCast, eqForm, op_eq_eq]
              exact ⟨congrArg (fun v => ∼Semiformulaᵢ.rel (L := ℒₒᵣ) r v)
                  (fin2_vec_eq rfl rfl), fin2_vec_eq rfl rfl⟩
            rwa [htarget]
          cases r with
          | eq => exact hbinRel .eq (tha_eq_decidable &0 &1) (tha_eq_congr &0 &1 &2 &3)
          | lt => exact hbinRel .lt (tha_lt_decidable &0 &1) (tha_lt_congr &0 &1 &2 &3)
  | addZero => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.addZero))
  | addAssoc => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.addAssoc))
  | addComm => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.addComm))
  | addEqOfLt =>
      have hc := otClose2 (T := OpenTextbookHA)
        (φ := ∼ltForm #1 #0 ⋎ (∃¹ (ltForm #0 ‘#1 + 1’ ⋏ eqForm ‘#2 + #0’ #1))) (by
        simpa [Rewriting.subst, rew_ltForm, rew_eqForm, subst2_q_1, subst2_q_2] using
          otMp (otMp (otDecImpToOrNeg _ _) (tha_lt_decidable &1 &0))
            (by simpa [Rewriting.subst, rew_ltForm, rew_eqForm, subst2_q_1, subst2_q_2] using
              thaSpec2 (Or.inl TextbookPeanoMinus.addEqOfLt) &1 &0))
      simpa [intuitionisticReading, Semiformula.bexsLTSucc, Semiformula.bexsLT, bexs,
        Semiformula.Operator.lt_def, Semiformula.Operator.eq_def, Semiformula.neg,
        ltForm, eqForm, op_lt_eq, op_eq_eq] using hc
  | zeroLe => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.zeroLe))
  | zeroLtOne => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.zeroLtOne))
  | oneLeOfZeroLt =>
      have hc := otClose1 (T := OpenTextbookHA) (φ := ∼ltForm ‘0’ #0 ⋎ leForm ‘1’ #0) (by
        simpa [Rewriting.subst, rew_ltForm, rew_leForm] using
          otMp (otMp (otDecImpToOrNeg _ _) (tha_lt_decidable ‘0’ &0))
            (by simpa [Rewriting.subst, rew_ltForm, rew_leForm] using
              thaSpec1 (Or.inl TextbookPeanoMinus.oneLeOfZeroLt) &0))
      simpa [intuitionisticReading, Semiformula.Operator.le_def, Semiformula.Operator.lt_def,
        Semiformula.neg, ltForm, leForm, eqForm, op_lt_eq, op_eq_eq] using hc
  | addLtAdd =>
      have hc := otClose3 (T := OpenTextbookHA) (φ := ∼ltForm #2 #1 ⋎ ltForm ‘#2 + #0’ ‘#1 + #0’) (by
        simpa [Rewriting.subst, rew_ltForm] using
          otMp (otMp (otDecImpToOrNeg _ _) (tha_lt_decidable &2 &1))
            (by simpa [Rewriting.subst, rew_ltForm] using thaSpec3 (Or.inl TextbookPeanoMinus.addLtAdd) &2 &1 &0))
      simpa [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg, ltForm, op_lt_eq] using hc
  | mulZero => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.mulZero))
  | mulOne => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.mulOne))
  | mulAssoc => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.mulAssoc))
  | mulComm => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.mulComm))
  | mulLtMul =>
      have hc := otClose3 (T := OpenTextbookHA)
        (φ := (∼ltForm #2 #1 ⋎ ∼ltForm ‘0’ #0) ⋎ ltForm ‘#2 * #0’ ‘#1 * #0’) (by
        simpa [Rewriting.subst, rew_ltForm] using
          otMp (otMp (otMp (otDecAndImpToOrNeg2 _ _ _) (tha_lt_decidable &2 &1)) (tha_lt_decidable ‘0’ &0))
            (by simpa [Rewriting.subst, rew_ltForm] using thaSpec3 (Or.inl TextbookPeanoMinus.mulLtMul) &2 &1 &0))
      simpa [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg, ltForm, op_lt_eq] using hc
  | distr => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.distr))
  | ltIrrefl => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.ltIrrefl))
  | ltTrans =>
      have hc := otClose3 (T := OpenTextbookHA) (φ := (∼ltForm #2 #1 ⋎ ∼ltForm #1 #0) ⋎ ltForm #2 #0) (by
        simpa [Rewriting.subst, rew_ltForm] using
          otMp (otMp (otMp (otDecAndImpToOrNeg2 _ _ _) (tha_lt_decidable &2 &1)) (tha_lt_decidable &1 &0))
            (by simpa [Rewriting.subst, rew_ltForm] using thaSpec3 (Or.inl TextbookPeanoMinus.ltTrans) &2 &1 &0))
      simpa [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg, ltForm, op_lt_eq] using hc
  | ltTri => exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inl TextbookPeanoMinus.ltTri))

/-- Every axiom of `OpenHeyting` is provable in `TextbookHA`. -/
theorem textbookHA_proves_openHeyting_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ OpenHeyting) :
    TextbookHA ⊢ A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨φ, rfl⟩
  · exact textbookHA_proves_peanoMinus_reading hB
  · rw [← univClᵢ_eq_univCloseᵢ]
    exact OpenTheory.toTheory (T := OpenTextbookHA) (thaByAxm (Or.inr ⟨φ, rfl⟩))

/-- Every axiom of `TextbookPeanoMinus` is provable from `intuitionisticReading '' PeanoMinus`
via pure `LJ` elimination of negation-normal-form disjunctions into implications. -/
theorem peanoMinusReading_proves_textbookPeanoMinus {T : Theoryᵢ ℒₒᵣ}
    (hbase : ∀ B ∈ PeanoMinus, intuitionisticReading B ∈ T)
    {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ TextbookPeanoMinus) : T ⊢ A := by
  let OT : OpenTheory ℒₒᵣ := ⟨T⟩
  have hax : ∀ {B : ArithmeticSentence}, B ∈ PeanoMinus →
      OT ⊢ Rewriting.emb (intuitionisticReading B) :=
    fun hB => OpenTheory.byAxiom (T := OT) (hbase _ hB)
  cases hA with
  | equal heq =>
      cases heq with
      | refl => exact OpenTheory.toTheory (T := OT) (hax (PeanoMinus.equal _ .refl))
      | symm =>
          have hs := OpenTheory.specializeClosure
            (by simpa [Theory.Eq.symm, intuitionisticReading, allClosure_succ,
              Rewriting.app_all, Rew.q_emb] using hax (PeanoMinus.equal _ .symm)) ![&0, &1]
          simp [intuitionisticReading, Semiformula.Operator.eq_def, Semiformula.neg,
            Rewriting.subst, rew_rel2, op_eq_eq] at hs
          exact otClose2 (T := OT) (φ := eqForm #1 #0 🡒 eqForm #0 #1) (by
            simpa [Rewriting.subst, rew_eqForm] using otMp (otOrNegToImp _ _) hs)
      | trans =>
          have hs := OpenTheory.specializeClosure
            (by simpa [Theory.Eq.trans, intuitionisticReading, allClosure_succ,
              Rewriting.app_all, Rew.q_emb] using hax (PeanoMinus.equal _ .trans)) ![&0, &1, &2]
          simp [intuitionisticReading, Semiformula.Operator.eq_def, Semiformula.neg,
            Rewriting.subst, rew_rel2, op_eq_eq] at hs
          exact otClose3 (T := OT) (φ := eqForm #2 #1 🡒 eqForm #1 #0 🡒 eqForm #2 #0) (by
            simpa [Rewriting.subst, rew_eqForm] using
              otTrans (otMp (otOrNegToImp _ _) hs) (otOrNegToImp _ _))
      | addCongr | mulCongr =>
          have hfunc (f : Language.ORing.Func 2) :
              T ⊢ ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒
                eqForm (Semiterm.func f ![#3, #2]) (Semiterm.func f ![#1, #0]))))) := by
            have he := hax (PeanoMinus.equal _ (.funcExt f))
            simp only [Theory.Eq.funcExt, PNP.TranslationErasure.reading_allClosure, Rewriting.emb_allClosure] at he
            have hs := OpenTheory.specializeClosure he ![&3, &2, &1, &0]
            simp [intuitionisticReading, Matrix.conj, Matrix.vecTail, Semiformula.Operator.eq_def,
              Semiformula.neg, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two, op_eq_eq] at hs
            simp [Fin.addCast] at hs
            exact otClose4 (T := OT)
              (φ := eqForm #3 #1 🡒 eqForm #2 #0 🡒
                eqForm (Semiterm.func f ![#3, #2]) (Semiterm.func f ![#1, #0])) (by
              simpa [Rewriting.subst, rew_eqForm, eqForm, Rew.func,
                Matrix.comp_vecCons, Matrix.empty_eq] using
                otMp (otConjExtToImp2 _ _ _) hs)
          first | exact hfunc Language.ORing.Func.add | exact hfunc Language.ORing.Func.mul
      | eqCongr | ltCongr =>
          have hrel (r : Language.ORing.Rel 2) :
              T ⊢ ∀¹ (∀¹ (∀¹ (∀¹ (eqForm #3 #1 🡒 eqForm #2 #0 🡒
                Semiformulaᵢ.rel r ![#3, #2] 🡒 Semiformulaᵢ.rel r ![#1, #0])))) := by
            have he := hax (PeanoMinus.equal _ (.relExt r))
            simp only [Theory.Eq.relExt, PNP.TranslationErasure.reading_allClosure, Rewriting.emb_allClosure] at he
            have hs := OpenTheory.specializeClosure he ![&3, &2, &1, &0]
            simp [intuitionisticReading, Matrix.conj, Matrix.vecTail, Semiformula.Operator.eq_def,
              Semiformula.neg, Rewriting.subst, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two, op_eq_eq] at hs
            simp [Fin.addCast] at hs
            have h1 := otMp (otConjExtToImp2 _ _ _) hs
            have h2 : OT ⊢ eqForm &3 &1 🡒 eqForm &2 &0 🡒
                Semiformulaᵢ.rel r ![&3, &2] 🡒 Semiformulaᵢ.rel r ![&1, &0] := by
              open Entailment in
              exact FiniteContext.deduct' <| FiniteContext.deduct <| mdp (FiniteContext.of (otOrNegToImp _ _))
                (mdp (mdp (FiniteContext.of h1) (FiniteContext.by_axm (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
            exact otClose4 (T := OT)
              (φ := eqForm #3 #1 🡒 eqForm #2 #0 🡒
                Semiformulaᵢ.rel r ![#3, #2] 🡒 Semiformulaᵢ.rel r ![#1, #0]) (by
              simpa [Rewriting.subst, rew_eqForm, rew_rel2] using h2)
          first | exact hrel Language.ORing.Rel.eq | exact hrel Language.ORing.Rel.lt
  | addZero => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.addZero)
  | addAssoc => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.addAssoc)
  | addComm => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.addComm)
  | addEqOfLt =>
      have hs := OpenTheory.specializeClosure
        (by simpa [PeanoMinus.Axiom.addEqOfLt, intuitionisticReading, allClosure_succ,
          Rewriting.app_all, Rew.q_emb] using hax PeanoMinus.addEqOfLt) ![&0, &1]
      simp [intuitionisticReading, Semiformula.bexsLTSucc, Semiformula.bexsLT, bexs,
        Semiformula.Operator.lt_def, Semiformula.Operator.eq_def, Semiformula.neg,
        Rewriting.subst, rew_rel2, op_lt_eq, op_eq_eq, subst2_q_1, subst2_q_2] at hs
      exact otClose2 (T := OT) (φ := ltForm #1 #0 🡒 ∃¹ (ltForm #0 ‘#1 + 1’ ⋏ eqForm ‘#2 + #0’ #1)) (by
        simpa [Rewriting.subst, rew_ltForm, rew_eqForm, subst2_q_1, subst2_q_2] using otMp (otOrNegToImp _ _) hs)
  | zeroLe => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.zeroLe)
  | zeroLtOne => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.zeroLtOne)
  | oneLeOfZeroLt =>
      have hs := OpenTheory.specialize
        (by simpa [PeanoMinus.Axiom.oneLeOfZeroLt, intuitionisticReading,
          Rewriting.app_all, Rew.q_emb] using hax PeanoMinus.oneLeOfZeroLt) &0
      simp [intuitionisticReading, Semiformula.Operator.le_def, Semiformula.Operator.lt_def,
        Semiformula.neg, Rewriting.subst, rew_rel2, op_lt_eq, op_eq_eq] at hs
      exact otClose1 (T := OT) (φ := ltForm ‘0’ #0 🡒 leForm ‘1’ #0) (by
        simpa [Rewriting.subst, rew_ltForm, rew_leForm] using otMp (otOrNegToImp _ _) hs)
  | addLtAdd =>
      have hs := OpenTheory.specializeClosure
        (by simpa [PeanoMinus.Axiom.addLtAdd, intuitionisticReading, allClosure_succ,
          Rewriting.app_all, Rew.q_emb] using hax PeanoMinus.addLtAdd) ![&0, &1, &2]
      simp [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg,
        Rewriting.subst, rew_rel2, op_lt_eq] at hs
      exact otClose3 (T := OT) (φ := ltForm #2 #1 🡒 ltForm ‘#2 + #0’ ‘#1 + #0’) (by
        simpa [Rewriting.subst, rew_ltForm] using otMp (otOrNegToImp _ _) hs)
  | mulZero => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.mulZero)
  | mulOne => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.mulOne)
  | mulAssoc => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.mulAssoc)
  | mulComm => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.mulComm)
  | mulLtMul =>
      have hs := OpenTheory.specializeClosure
        (by simpa [PeanoMinus.Axiom.mulLtMul, intuitionisticReading, allClosure_succ,
          Rewriting.app_all, Rew.q_emb] using hax PeanoMinus.mulLtMul) ![&0, &1, &2]
      simp [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg,
        Rewriting.subst, rew_rel2, op_lt_eq] at hs
      exact otClose3 (T := OT) (φ := (ltForm #2 #1 ⋏ ltForm ‘0’ #0) 🡒 ltForm ‘#2 * #0’ ‘#1 * #0’) (by
        simpa [Rewriting.subst, rew_ltForm] using otMp (otOrNeg2ToAndImp _ _ _) hs)
  | distr => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.distr)
  | ltIrrefl => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.ltIrrefl)
  | ltTrans =>
      have hs := OpenTheory.specializeClosure
        (by simpa [PeanoMinus.Axiom.ltTrans, intuitionisticReading, allClosure_succ,
          Rewriting.app_all, Rew.q_emb] using hax PeanoMinus.ltTrans) ![&0, &1, &2]
      simp [intuitionisticReading, Semiformula.Operator.lt_def, Semiformula.neg,
        Rewriting.subst, rew_rel2, op_lt_eq] at hs
      exact otClose3 (T := OT) (φ := (ltForm #2 #1 ⋏ ltForm #1 #0) 🡒 ltForm #2 #0) (by
        simpa [Rewriting.subst, rew_ltForm] using otMp (otOrNeg2ToAndImp _ _ _) hs)
  | ltTri => exact OpenTheory.toTheory (T := OT) (hax PeanoMinus.ltTri)

private lemma closeRewᵢ_succIndᵢ (k : Nat) (φ : Semipropositionᵢ ℒₒᵣ 1) :
    closeRewᵢ k ▹ succIndᵢ φ = boundedSuccInd ((closeRewᵢ k).q ▹ φ) := by
  have h0 : (Rew.subst (atZero (0 + k))).comp (closeRewᵢ k).q = (closeRewᵢ k).comp (Rew.subst ![‘0’]) := by
    ext i
    · cases Fin.eq_zero i; simp [Rew.comp_app, atZero]
    · simp only [Rew.comp_app, Rew.q_fvar, closeRewᵢ, Rew.bind_fvar]; split_ifs with h <;> simp [atZero, h]
  have hs : (Rew.subst (atSuccessor (0 + k))).comp (closeRewᵢ k).q = (closeRewᵢ k).q.comp (Rew.subst ![‘#0 + 1’]) := by
    ext i
    · cases Fin.eq_zero i; simp [Rew.comp_app, atSuccessor]
    · simp only [Rew.comp_app, Rew.q_fvar, closeRewᵢ, Rew.bind_fvar]; split_ifs with h <;> simp [atSuccessor, h]
  simp only [succIndᵢ, boundedSuccInd, LogicalConnective.HomClass.map_imply, Rewriting.app_all]
  congr 1
  · simpa [Rewriting.subst, ← TransitiveRewriting.comp_app] using congrArg (· ▹ φ) h0.symm
  · congr 3; simpa [Rewriting.subst, ← TransitiveRewriting.comp_app] using congrArg (· ▹ φ) hs.symm

/-- Every open-parameter intuitionistic induction instance `succIndᵢ φ` is provable in `OpenTextbookHA`. -/
theorem textbookHA_open_induction (φ : Semipropositionᵢ ℒₒᵣ 1) :
    OpenTextbookHA ⊢ succIndᵢ φ := by
  let P := succIndᵢ φ; let k := fvSupᵢ P
  have ho : OpenTextbookHA ⊢ ∀¹* (Rew.fixitr 0 k ▹ P) := by
    have hcl : OpenTextbookHA ⊢ (univClᵢ P : Propositionᵢ ℒₒᵣ) := thaByAxm (Or.inr ⟨φ, rfl⟩)
    rwa [emb_univClᵢ] at hcl
  have hspec := OpenTheory.specializeClosure ho fun j : Fin (0 + k) => (&j.val : SyntacticTerm ℒₒᵣ)
  have hP : (Rew.fixitr 0 k ▹ P) ⇜ (fun j : Fin (0 + k) => (&j.val : SyntacticTerm ℒₒᵣ)) = P := by
    unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
    conv_rhs => rw [← ReflectiveRewriting.id_app (φ := P)]
    exact rew_eq_on_lt_fvSupᵢ P (fun i => i.elim0) fun x hx => by
      simp [Rew.comp_app, Rew.fixitr_fvar, show x < k from hx]
  rwa [hP] at hspec

/-- Every axiom of `TextbookHA` is directly provable in `StandardRoot.Heyting`. -/
theorem heyting_proves_textbookHA_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ TextbookHA) :
    Heyting ⊢ A := by
  rcases hA with hbase | ⟨φ, rfl⟩
  · exact peanoMinusReading_proves_textbookPeanoMinus (fun B hB => Or.inl ⟨B, hB, rfl⟩) hbase
  · exact OpenTheory.toTheory (T := ⟨Heyting⟩) (OpenTheory.byAxiom (T := ⟨Heyting⟩) (Or.inr
      ⟨0 + fvSupᵢ (succIndᵢ φ), (closeRewᵢ (fvSupᵢ (succIndᵢ φ))).q ▹ φ,
       by simp only [univClᵢ, closeRewᵢ_succIndᵢ]⟩))

/-- Every axiom of `StandardRoot.Heyting` is directly provable in `TextbookHA`. -/
theorem textbookHA_proves_heyting_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) :
    TextbookHA ⊢ A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨n, D, rfl⟩
  · exact textbookHA_proves_peanoMinus_reading hB
  · let ts : Fin n → SyntacticTerm ℒₒᵣ := fun i => &i.val
    let φ : Semipropositionᵢ ℒₒᵣ 1 :=
      (Rewriting.emb D : Semipropositionᵢ ℒₒᵣ (n + 1)) ⇜ (#0 :> Rew.bShift ∘ ts)
    have hspec := textbookHA_open_induction φ
    change OpenTextbookHA ⊢ PNP.ArithmeticTranslation.succIndI φ at hspec
    rw [← PNP.HANegativeTranslation.instantiateInduction D ts] at hspec
    have hcl := OpenTheory.close hspec n
    have hD : ∀¹* (Rew.fixitr 0 n ▹ ((Rewriting.emb (boundedSuccInd D) : Semipropositionᵢ ℒₒᵣ n) ⇜ ts)) =
        ((∀¹* boundedSuccInd D : Sentenceᵢ ℒₒᵣ) : Propositionᵢ ℒₒᵣ) := by
      rw [← allClosure_cast_eq (Nat.zero_add n)]
      change ∀¹* (Rew.cast (Nat.zero_add n) ▹ (Rew.fixitr 0 n ▹
        ((Rewriting.emb (boundedSuccInd D) : Semipropositionᵢ ℒₒᵣ n) ⇜ ts))) =
        Rewriting.emb (∀¹* boundedSuccInd D)
      rw [Rewriting.emb_allClosure]; refine congrArg (∀¹* ·) ?_; unfold Rewriting.emb Rewriting.subst
      rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
      exact Rewriting.smul_ext' (by ext i; simp [ts, Rew.comp_app, Rew.fixitr_fvar]; exact Empty.elim i)
    rw [hD] at hcl
    exact OpenTheory.toTheory (T := OpenTextbookHA) hcl

/-- Every axiom of `TextbookHA` is provable in `OpenHeyting`. -/
theorem openHeyting_proves_textbookHA_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ TextbookHA) :
    OpenHeyting ⊢ A := by
  rcases hA with hbase | ⟨φ, rfl⟩
  · exact peanoMinusReading_proves_textbookPeanoMinus (fun B hB => Or.inl ⟨B, hB, rfl⟩) hbase
  · rw [univClᵢ_eq_univCloseᵢ]
    exact OpenTheory.toTheory (T := ⟨OpenHeyting⟩) (OpenTheory.byAxiom (T := ⟨OpenHeyting⟩) (Or.inr ⟨φ, rfl⟩))

/-- Sentence-level provability equivalence between `TextbookHA` and `OpenHeyting`. -/
theorem textbookHA_iff_openHeyting (A : Sentenceᵢ ℒₒᵣ) :
    (TextbookHA ⊢ A) ↔ (OpenHeyting ⊢ A) :=
  ⟨theory_provable_of_axioms fun _ h => openHeyting_proves_textbookHA_axiom h,
   theory_provable_of_axioms fun _ h => textbookHA_proves_openHeyting_axiom h⟩

/-- Direct sentence-level provability equivalence between `TextbookHA` and
`StandardRoot.Heyting`. -/
theorem textbookHA_iff_heyting (A : Sentenceᵢ ℒₒᵣ) :
    (TextbookHA ⊢ A) ↔ (Heyting ⊢ A) :=
  ⟨theory_provable_of_axioms fun _ h => heyting_proves_textbookHA_axiom h,
   theory_provable_of_axioms fun _ h => textbookHA_proves_heyting_axiom h⟩

/-- Sentence-level provability equivalence between `OpenHeyting` and `StandardRoot.Heyting`. -/
theorem openHeyting_iff_heyting (A : Sentenceᵢ ℒₒᵣ) :
    (OpenHeyting ⊢ A) ↔ (Heyting ⊢ A) :=
  (textbookHA_iff_openHeyting A).symm.trans (textbookHA_iff_heyting A)

/-- Open-formula provability equivalence between `OpenTextbookHA` and `OpenInduction.H`. -/
theorem openTextbookHA_iff_openHeyting (φ : Propositionᵢ ℒₒᵣ) :
    (OpenTextbookHA ⊢ φ) ↔ (PNP.OpenInduction.H ⊢ φ) :=
  ⟨openTheory_provable_of_axioms fun _ h => heyting_proves_textbookHA_axiom h,
   openTheory_provable_of_axioms fun _ h => textbookHA_proves_heyting_axiom h⟩

end TextbookEquivalence

/-! ## 4. Equality Transport, Classical Embedding, and Friedman $\Pi_2^0$-Conservativity -/

section EqualityAndClassical

/-- `OpenTextbookHA` additive identity: `t + 0 = t`. -/
theorem tha_add_zero (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ eqForm ‘!!t + 0’ t := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec1 (Or.inl TextbookPeanoMinus.addZero) t

/-- `OpenTextbookHA` associativity of addition. -/
theorem tha_add_assoc (r s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm ‘(!!r + !!s) + !!t’ ‘!!r + (!!s + !!t)’ := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec3 (Or.inl TextbookPeanoMinus.addAssoc) r s t

/-- `OpenTextbookHA` commutativity of addition. -/
theorem tha_add_comm (s t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ eqForm ‘!!s + !!t’ ‘!!t + !!s’ := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec2 (Or.inl TextbookPeanoMinus.addComm) s t

/-- `OpenTextbookHA` zero-least axiom: `0 = t ⋎ 0 < t`. -/
theorem tha_zero_le (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ leForm ‘0’ t := by
  simpa [Rewriting.subst, rew_leForm] using thaSpec1 (Or.inl TextbookPeanoMinus.zeroLe) t

/-- `OpenTextbookHA` strict inequality `0 < 1`. -/
theorem tha_zero_lt_one : OpenTextbookHA ⊢ ltForm ‘0’ ‘1’ := by
  simpa [Rewriting.emb, rew_ltForm] using thaByAxm (Or.inl TextbookPeanoMinus.zeroLtOne)

/-- `OpenTextbookHA` discreteness at zero: `0 < t 🡒 (1 = t ⋎ 1 < t)`. -/
theorem tha_one_le_of_zero_lt (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ ltForm ‘0’ t 🡒 leForm ‘1’ t := by
  simpa [Rewriting.subst, rew_ltForm, rew_leForm] using thaSpec1 (Or.inl TextbookPeanoMinus.oneLeOfZeroLt) t

/-- `OpenTextbookHA` monotonicity of addition: `r < s 🡒 r + t < s + t`. -/
theorem tha_add_lt_add (r s t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ ltForm r s 🡒 ltForm ‘!!r + !!t’ ‘!!s + !!t’ := by
  simpa [Rewriting.subst, rew_ltForm] using thaSpec3 (Or.inl TextbookPeanoMinus.addLtAdd) r s t

/-- `OpenTextbookHA` multiplicative zero: `t * 0 = 0`. -/
theorem tha_mul_zero (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ eqForm ‘!!t * 0’ ‘0’ := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec1 (Or.inl TextbookPeanoMinus.mulZero) t

/-- `OpenTextbookHA` multiplicative identity: `t * 1 = t`. -/
theorem tha_mul_one (t : SyntacticTerm ℒₒᵣ) : OpenTextbookHA ⊢ eqForm ‘!!t * 1’ t := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec1 (Or.inl TextbookPeanoMinus.mulOne) t

/-- `OpenTextbookHA` left distributivity: `r * (s + t) = r * s + r * t`. -/
theorem tha_distr (r s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm ‘!!r * (!!s + !!t)’ ‘!!r * !!s + !!r * !!t’ := by
  simpa [Rewriting.subst, rew_eqForm] using thaSpec3 (Or.inl TextbookPeanoMinus.distr) r s t

/-- `OpenTextbookHA` bounded subtraction from strict order. -/
theorem tha_add_eq_of_lt (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm s t 🡒
      ∃¹ (ltForm #0 ‘!!(Rew.bShift t) + 1’ ⋏ eqForm ‘!!(Rew.bShift s) + #0’ (Rew.bShift t)) := by
  have h := thaSpec2 (Or.inl TextbookPeanoMinus.addEqOfLt) s t
  have hq1 : (Rew.subst ![t, s]).q (#1 : Semiterm ℒₒᵣ Nat 3) = Rew.bShift t := rfl
  have hq2 : (Rew.subst ![t, s]).q (#2 : Semiterm ℒₒᵣ Nat 3) = Rew.bShift s := rfl
  simpa [Rewriting.subst, rew_ltForm, rew_eqForm, hq1, hq2] using h

/-- Simultaneous term congruence in `OpenTextbookHA` from `TextbookEq`. -/
theorem tha_term_transport {ξ : Type*} {n : Nat} (t : Semiterm ℒₒᵣ ξ n)
    (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ)
    (hb : ∀ i, OpenTextbookHA ⊢ P 🡒 eqForm (σ #i) (τ #i))
    (hf : ∀ i, OpenTextbookHA ⊢ P 🡒 eqForm (σ &i) (τ &i)) :
    OpenTextbookHA ⊢ P 🡒 eqForm (σ t) (τ t) := by
  induction t with
  | bvar i => exact hb i
  | fvar i => exact hf i
  | @func k f v ih =>
      cases f with
      | zero =>
          simpa [Rew.func, Matrix.empty_eq, eqForm] using
            otWeaken (A := P) (tha_eq_refl (Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.zero ![]))
      | one =>
          simpa [Rew.func, Matrix.empty_eq, eqForm] using
            otWeaken (A := P) (tha_eq_refl (Semiterm.func (L := ℒₒᵣ) Language.ORing.Func.one ![]))
      | add | mul =>
          simp only [Rew.func]
          rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
          first
          | exact otUnder2 (tha_add_congr _ _ _ _) (ih 0) (ih 1)
          | exact otUnder2 (tha_mul_congr _ _ _ _) (ih 0) (ih 1)

private theorem tha_and_congr_under {P A A' B B' : Propositionᵢ ℒₒᵣ}
    (hA : THA ⊢ P 🡒 (A 🡘 A')) (hB : THA ⊢ P 🡒 (B 🡘 B')) :
    THA ⊢ P 🡒 ((A ⋏ B) 🡘 (A' ⋏ B')) := by
  open Entailment in
  exact FiniteContext.deduct' <| E_intro
    (CKK_of_C_of_C (C_of_E_mp (mdp (FiniteContext.of hA) FiniteContext.id)) (C_of_E_mp (mdp (FiniteContext.of hB) FiniteContext.id)))
    (CKK_of_C_of_C (C_of_E_mpr (mdp (FiniteContext.of hA) FiniteContext.id)) (C_of_E_mpr (mdp (FiniteContext.of hB) FiniteContext.id)))

private theorem tha_or_congr_under {P A A' B B' : Propositionᵢ ℒₒᵣ}
    (hA : THA ⊢ P 🡒 (A 🡘 A')) (hB : THA ⊢ P 🡒 (B 🡘 B')) :
    THA ⊢ P 🡒 ((A ⋎ B) 🡘 (A' ⋎ B')) := by
  open Entailment in
  exact FiniteContext.deduct' <| E_intro
    (CAA_of_C_of_C (C_of_E_mp (mdp (FiniteContext.of hA) FiniteContext.id)) (C_of_E_mp (mdp (FiniteContext.of hB) FiniteContext.id)))
    (CAA_of_C_of_C (C_of_E_mpr (mdp (FiniteContext.of hA) FiniteContext.id)) (C_of_E_mpr (mdp (FiniteContext.of hB) FiniteContext.id)))

private theorem tha_imp_congr_under {P A A' B B' : Propositionᵢ ℒₒᵣ}
    (hA : THA ⊢ P 🡒 (A 🡘 A')) (hB : THA ⊢ P 🡒 (B 🡘 B')) :
    THA ⊢ P 🡒 ((A 🡒 B) 🡘 (A' 🡒 B')) := by
  open Entailment in
  exact FiniteContext.deduct' <| E_intro
    (FiniteContext.deduct <| FiniteContext.deduct <|
      mdp (C_of_E_mp (mdp (FiniteContext.of hB) (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
        (mdp (FiniteContext.by_axm (.tail _ (.head _)))
          (mdp (C_of_E_mpr (mdp (FiniteContext.of hA) (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
            (FiniteContext.by_axm (.head _)))))
    (FiniteContext.deduct <| FiniteContext.deduct <|
      mdp (C_of_E_mpr (mdp (FiniteContext.of hB) (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
        (mdp (FiniteContext.by_axm (.tail _ (.head _)))
          (mdp (C_of_E_mp (mdp (FiniteContext.of hA) (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
            (FiniteContext.by_axm (.head _)))))

private theorem tha_rel_iff_congr (r : Language.ORing.Rel 2) (s t u v : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm s u 🡒 eqForm t v 🡒
      (Semiformulaᵢ.rel (L := ℒₒᵣ) r ![s, t] 🡘 Semiformulaᵢ.rel (L := ℒₒᵣ) r ![u, v]) := by
  have hfwd : THA ⊢ eqForm s u 🡒 eqForm t v 🡒
      Semiformulaᵢ.rel (L := ℒₒᵣ) r ![s, t] 🡒 Semiformulaᵢ.rel (L := ℒₒᵣ) r ![u, v] := by
    cases r with | eq => exact tha_eq_congr s t u v | lt => exact tha_lt_congr s t u v
  have hbwd : THA ⊢ eqForm u s 🡒 eqForm v t 🡒
      Semiformulaᵢ.rel (L := ℒₒᵣ) r ![u, v] 🡒 Semiformulaᵢ.rel (L := ℒₒᵣ) r ![s, t] := by
    cases r with | eq => exact tha_eq_congr u v s t | lt => exact tha_lt_congr u v s t
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <| E_intro
    (mdp (mdp (FiniteContext.of hfwd) (FiniteContext.by_axm (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
    (mdp (mdp (FiniteContext.of hbwd) (mdp (FiniteContext.of (tha_eq_symm s u)) (FiniteContext.by_axm (.tail _ (.head _)))))
      (mdp (FiniteContext.of (tha_eq_symm t v)) (FiniteContext.by_axm (.head _))))

/-- Structural equality transport for arbitrary intuitionistic formulas in
`OpenTextbookHA`, derived directly from `TextbookEq`. -/
theorem tha_formula_transport {ξ : Type*} {n : Nat} (A : Semiformulaᵢ ℒₒᵣ ξ n) :
    ∀ (σ τ : Rew ℒₒᵣ ξ n Nat 0) (P : Propositionᵢ ℒₒᵣ),
      (∀ i, OpenTextbookHA ⊢ P 🡒 eqForm (σ #i) (τ #i)) →
      (∀ i, OpenTextbookHA ⊢ P 🡒 eqForm (σ &i) (τ &i)) →
      OpenTextbookHA ⊢ P 🡒 ((σ ▹ A) 🡘 (τ ▹ A)) := by
  induction A using Semiformulaᵢ.rec' with
  | hFalsum =>
      intro _ _ P _ _
      simp only [LogicalConnective.HomClass.map_bot]
      exact otWeaken (otIffIntro (otPure (ljId ⊥)) (otPure (ljId ⊥)))
  | hRel r v =>
      intro σ τ P hb hf
      cases r with
      | eq | lt =>
          simp only [Semiformulaᵢ.rew_rel_eq_comp]
          rw [Matrix.fun_eq_vec_two (σ ∘ v), Matrix.fun_eq_vec_two (τ ∘ v)]
          exact otUnder2 (tha_rel_iff_congr _ _ _ _ _)
            (tha_term_transport (v 0) σ τ P hb hf) (tha_term_transport (v 1) σ τ P hb hf)
  | hAnd A B ihA ihB =>
      intro σ τ P hb hf
      exact tha_and_congr_under (ihA σ τ P hb hf) (ihB σ τ P hb hf)
  | hOr A B ihA ihB =>
      intro σ τ P hb hf
      exact tha_or_congr_under (ihA σ τ P hb hf) (ihB σ τ P hb hf)
  | hImp A B ihA ihB =>
      intro σ τ P hb hf
      exact tha_imp_congr_under (ihA σ τ P hb hf) (ihB σ τ P hb hf)
  | hAll _ ih =>
      intro σ τ P hb hf
      have hi := ih (Rew.free.comp σ.q) (Rew.free.comp τ.q) (Rewriting.shift P)
        (fun i => by cases i using Fin.cases with
          | zero => simpa [Rew.comp_app, eqForm] using otWeaken (A := Rewriting.shift P) (tha_eq_refl &0)
          | succ i => simpa [Rew.comp_app, rew_eqForm] using OpenTheory.shift (hb i))
        (fun i => by simpa [Rew.comp_app, rew_eqForm] using OpenTheory.shift (hf i))
      simp only [TransitiveRewriting.comp_app] at hi
      exact otImpAnd (OpenTheory.allImpUnder (otTrans hi (otPure (ljAnd₁ _ _))))
        (OpenTheory.allImpUnder (otTrans hi (otPure (ljAnd₂ _ _))))
  | hExs _ ih =>
      intro σ τ P hb hf
      have hi := ih (Rew.free.comp σ.q) (Rew.free.comp τ.q) (Rewriting.shift P)
        (fun i => by cases i using Fin.cases with
          | zero => simpa [Rew.comp_app, eqForm] using otWeaken (A := Rewriting.shift P) (tha_eq_refl &0)
          | succ i => simpa [Rew.comp_app, rew_eqForm] using OpenTheory.shift (hb i))
        (fun i => by simpa [Rew.comp_app, rew_eqForm] using OpenTheory.shift (hf i))
      simp only [TransitiveRewriting.comp_app] at hi
      exact otImpAnd (OpenTheory.existsImpUnder (otTrans hi (otPure (ljAnd₁ _ _))))
        (OpenTheory.existsImpUnder (otTrans hi (otPure (ljAnd₂ _ _))))

/-- Capture-avoiding equality substitution in `OpenTextbookHA`. -/
theorem tha_substitute_eq (A : Semipropositionᵢ ℒₒᵣ 1) (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm s t 🡒 (A/[s] 🡘 A/[t]) := by
  apply tha_formula_transport A (Rew.subst ![s]) (Rew.subst ![t]) (eqForm s t)
  · intro i
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact otPure (ljId _)
  · intro i
    simpa [eqForm] using otWeaken (A := eqForm s t) (tha_eq_refl &i)

private def lkAndImp {L : Language} {A₁ A₂ B₁ B₂ : Proposition L}
    (d1 : ⊢ᴸᴷ¹ ⦃∼A₁, B₁⦄) (d2 : ⊢ᴸᴷ¹ ⦃∼A₂, B₂⦄) :
    ⊢ᴸᴷ¹ ⦃∼(A₁ ⋏ A₂), B₁ ⋏ B₂⦄ :=
  (LK.Derivation.or (Γ := ⦃B₁ ⋏ B₂⦄) (φ := ∼A₁) (ψ := ∼A₂)
    (LK.Derivation.and (Γ := ⦃∼A₁, ∼A₂⦄) (φ := B₁) (ψ := B₂)
      ((LK.Derivation.weakening (φ := ∼A₂) d1).cast (by ac_rfl))
      ((LK.Derivation.weakening (φ := ∼A₁) d2).cast (by ac_rfl)) |>.cast (by ac_rfl))).cast
    (by simp [add_comm])

private def lkOrImp {L : Language} {A₁ A₂ B₁ B₂ : Proposition L}
    (d1 : ⊢ᴸᴷ¹ ⦃∼A₁, B₁⦄) (d2 : ⊢ᴸᴷ¹ ⦃∼A₂, B₂⦄) :
    ⊢ᴸᴷ¹ ⦃∼(A₁ ⋎ A₂), B₁ ⋎ B₂⦄ :=
  (LK.Derivation.or (Γ := ⦃∼A₁ ⋏ ∼A₂⦄) (φ := B₁) (ψ := B₂)
    (LK.Derivation.and (Γ := ⦃B₁, B₂⦄) (φ := ∼A₁) (ψ := ∼A₂)
      ((LK.Derivation.weakening (φ := B₂) d1).cast (by ac_rfl))
      ((LK.Derivation.weakening (φ := B₁) d2).cast (by ac_rfl)) |>.cast (by ac_rfl))).cast
    (by simp)

private def lkAllImp {L : Language} (A B : Semiproposition L 1)
    (d : ⊢ᴸᴷ¹ ⦃∼A.free, B.free⦄) : ⊢ᴸᴷ¹ ⦃∼(∀¹ A), ∀¹ B⦄ :=
  (LK.Derivation.all (Γ := ⦃∃¹ ∼A⦄) (φ := B)
    (LK.Derivation.exs (Γ := ⦃B.free⦄) (φ := ∼Rewriting.shift A) (t := &0)
      (d.cast (by simp [Rewriting.free, Semiformula.free]; ac_rfl)) |>.cast
      (by simp [Rewriting.shifts]; ac_rfl))).cast (by simp)

private def lkExsImp {L : Language} (A B : Semiproposition L 1)
    (d : ⊢ᴸᴷ¹ ⦃∼A.free, B.free⦄) : ⊢ᴸᴷ¹ ⦃∼(∃¹ A), ∃¹ B⦄ :=
  (LK.Derivation.all (Γ := ⦃∃¹ B⦄) (φ := ∼A)
    (LK.Derivation.exs (Γ := ⦃(∼A).free⦄) (φ := Rewriting.shift B) (t := &0)
      (d.cast (by simp [Rewriting.free, Semiformula.free])) |>.cast
      (by simp [Rewriting.shifts]; ac_rfl))).cast (by simp; ac_rfl)

/-- Syntactic `LK` equivalence between any classical formula `B` and
`classicalReading (intuitionisticReading B)`. -/
def lkReadingEquiv {L : Language} [L.DecidableEq] :
    (B : Proposition L) →
      (⊢ᴸᴷ¹ ⦃∼B, classicalReading (intuitionisticReading B)⦄) ×
      (⊢ᴸᴷ¹ ⦃∼classicalReading (intuitionisticReading B), B⦄)
  | .rel r v =>
      ⟨(LK.Derivation.identity r v).cast (by simp [intuitionisticReading, classicalReading, add_comm]),
       (LK.Derivation.identity r v).cast (by simp [intuitionisticReading, classicalReading, add_comm])⟩
  | .nrel r v =>
      ⟨(LK.Derivation.or (Γ := ⦃.rel r v⦄) (φ := .nrel r v) (ψ := ⊥)
          ((LK.Derivation.weakening (φ := ⊥) (LK.Derivation.identity r v)).cast (by ac_rfl))).cast
          (by simp [intuitionisticReading, classicalReading, Semiformulaᵢ.neg_def, Semiformula.imp_eq]),
       (LK.Derivation.and (Γ := ⦃.nrel r v⦄) (φ := .rel r v) (ψ := ⊤)
          ((LK.Derivation.identity r v).cast (by ac_rfl))
          ((LK.Derivation.weakening (φ := .nrel r v) LK.Derivation.verum).cast (by ac_rfl))).cast
          (by simp [intuitionisticReading, classicalReading, Semiformulaᵢ.neg_def, Semiformula.imp_eq]; ac_rfl)⟩
  | ⊤ =>
      ⟨(LK.Derivation.or (Γ := ⦃⊥⦄) (φ := ⊤) (ψ := ⊥)
          ((LK.Derivation.weakening (φ := ⊥)
            (LK.Derivation.weakening (φ := ⊥) LK.Derivation.verum)).cast (by ac_rfl))).cast
          (by simp [intuitionisticReading, classicalReading, Semiformulaᵢ.verum_def, Semiformula.imp_eq]),
       (LK.Derivation.weakening (φ := ⊥ ⋏ ⊤) LK.Derivation.verum).cast
          (by simp [intuitionisticReading, classicalReading, Semiformulaᵢ.verum_def, Semiformula.imp_eq]; ac_rfl)⟩
  | ⊥ =>
      ⟨(LK.Derivation.weakening (φ := ⊥) LK.Derivation.verum).cast
          (by simp [intuitionisticReading, classicalReading]),
       (LK.Derivation.weakening (φ := ⊥) LK.Derivation.verum).cast
          (by simp [intuitionisticReading, classicalReading])⟩
  | B₁ ⋏ B₂ =>
      let e1 := lkReadingEquiv B₁; let e2 := lkReadingEquiv B₂
      ⟨(lkAndImp e1.1 e2.1).cast (by simp [intuitionisticReading, classicalReading]),
       (lkAndImp e1.2 e2.2).cast (by simp [intuitionisticReading, classicalReading])⟩
  | B₁ ⋎ B₂ =>
      let e1 := lkReadingEquiv B₁; let e2 := lkReadingEquiv B₂
      ⟨(lkOrImp e1.1 e2.1).cast (by simp [intuitionisticReading, classicalReading]),
       (lkOrImp e1.2 e2.2).cast (by simp [intuitionisticReading, classicalReading])⟩
  | ∀¹ B₁ =>
      let e := lkReadingEquiv (Rewriting.free B₁)
      have hfree : classicalReading (intuitionisticReading (Rewriting.free B₁)) =
          (classicalReading (intuitionisticReading B₁)).free := by
        simp [PNP.ReadingTranslation.reading_rew, classicalReading_rew, Rewriting.free]
      ⟨(lkAllImp B₁ (classicalReading (intuitionisticReading B₁))
          (e.1.cast (by simp [hfree, Rewriting.free, Semiformula.free]))).cast
          (by simp [intuitionisticReading, classicalReading]),
       (lkAllImp (classicalReading (intuitionisticReading B₁)) B₁
          (e.2.cast (by simp [hfree, Rewriting.free, Semiformula.free]))).cast
          (by simp [intuitionisticReading, classicalReading])⟩
  | ∃¹ B₁ =>
      let e := lkReadingEquiv (Rewriting.free B₁)
      have hfree : classicalReading (intuitionisticReading (Rewriting.free B₁)) =
          (classicalReading (intuitionisticReading B₁)).free := by
        simp [PNP.ReadingTranslation.reading_rew, classicalReading_rew, Rewriting.free]
      ⟨(lkExsImp B₁ (classicalReading (intuitionisticReading B₁))
          (e.1.cast (by simp [hfree, Rewriting.free, Semiformula.free]))).cast
          (by simp [intuitionisticReading, classicalReading]),
       (lkExsImp (classicalReading (intuitionisticReading B₁)) B₁
          (e.2.cast (by simp [hfree, Rewriting.free, Semiformula.free]))).cast
          (by simp [intuitionisticReading, classicalReading])⟩
termination_by B => B.complexity
decreasing_by
  all_goals simp [Rewriting.free]

/-- Classical provability equivalence between `A` and
`classicalReading (intuitionisticReading A)` in any classical theory `T`. -/
theorem classical_reading_iff {L : Language} [L.DecidableEq]
    (T : Theory L) (A : Sentence L) :
    (T ⊢ classicalReading (intuitionisticReading A)) ↔ (T ⊢ A) := by
  have he := lkReadingEquiv (Rewriting.emb A : Proposition L)
  have hcr : classicalReading (intuitionisticReading (Rewriting.emb A : Proposition L)) =
      (Rewriting.emb (classicalReading (intuitionisticReading A)) : Proposition L) := by
    simp [PNP.ReadingTranslation.reading_rew, classicalReading_rew]
  rw [hcr] at he
  have h1 : T ⊢ (A 🡒 classicalReading (intuitionisticReading A)) := by
    refine ⟨⟨0, by simp, ?_⟩⟩
    exact (LK.Derivation.or (Γ := 0) (φ := ∼(Rewriting.emb A : Proposition L))
      (ψ := (Rewriting.emb (classicalReading (intuitionisticReading A)) : Proposition L))
      (he.1.cast (by rw [Multiset.zero_add]))).cast (by simp [Semiformula.imp_eq])
  have h2 : T ⊢ (classicalReading (intuitionisticReading A) 🡒 A) := by
    refine ⟨⟨0, by simp, ?_⟩⟩
    exact (LK.Derivation.or (Γ := 0)
      (φ := ∼(Rewriting.emb (classicalReading (intuitionisticReading A)) : Proposition L))
      (ψ := (Rewriting.emb A : Proposition L))
      (he.2.cast (by rw [Multiset.zero_add]))).cast (by simp [Semiformula.imp_eq])
  exact ⟨fun h => Entailment.mdp h2 h, fun h => Entailment.mdp h1 h⟩

/-- Every axiom of `TextbookHA` has its classical reading provable in `Peano`. -/
theorem pa_proves_textbookHA_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ TextbookHA) :
    Peano ⊢ classicalReading A := by
  rcases hA with hbase | ⟨φ, rfl⟩
  · have hpm : (intuitionisticReading '' PeanoMinus) ⊢ A :=
      peanoMinusReading_proves_textbookPeanoMinus
        (T := intuitionisticReading '' PeanoMinus) (fun B hB => ⟨B, hB, rfl⟩) hbase
    refine classical_provable_of_intuitionistic (S := intuitionisticReading '' PeanoMinus) ?_ hpm
    rintro _ ⟨B, hB, rfl⟩
    exact (classical_reading_iff Peano B).mpr (Entailment.by_axm (Or.inl hB))
  · rw [classicalReading_univClᵢ]
    have hsucc : classicalReading (succIndᵢ φ) = Arithmetic.succInd (classicalReading φ) := by
      simp [succIndᵢ, Arithmetic.succInd, classicalReading, classicalReading_rew, Rewriting.subst]
    rw [hsucc]
    exact Entailment.by_axm (Or.inr ⟨classicalReading φ, trivial, rfl⟩)

/-- Syntactic embedding of `TextbookHA` into classical `Peano` via `classicalReading`. -/
theorem textbookHA_to_pa {A : Sentenceᵢ ℒₒᵣ} (h : TextbookHA ⊢ A) :
    Peano ⊢ classicalReading A :=
  classical_provable_of_intuitionistic (fun _ hA => pa_proves_textbookHA_axiom hA) h

/-- Gödel–Gentzen negative translation from classical `Peano` into `TextbookHA`. -/
theorem pa_to_textbookHA {A : ArithmeticSentence} (h : Peano ⊢ A) :
    TextbookHA ⊢ Aᴺ := by
  obtain ⟨d⟩ := h
  have hd : Peano.doubleNegation ⊢ Aᴺ := ⟨PNP.NegativeTranslation.translateTheory d⟩
  refine theory_provable_of_axioms ?_ hd
  rintro _ ⟨B, hB, rfl⟩
  apply (textbookHA_iff_heyting _).mpr
  rcases hB with hpm | ⟨φ, _, rfl⟩
  · exact ⟨PNP.HANegativeTranslation.baseTranslation hpm⟩
  · exact ⟨PNP.HANegativeTranslation.inductionTranslationProof φ⟩

end EqualityAndClassical

section FriedmanAndConservativity

/-- Friedman monotonicity for `intuitionisticReading` in `OpenTextbookHA`. -/
theorem tha_reading_imp_friedman {ξ : Type*} {n : Nat} (B : Semiformula ℒₒᵣ ξ n) :
    ∀ (ω : Rew ℒₒᵣ ξ n Nat 0) (A : Propositionᵢ ℒₒᵣ),
      OpenTextbookHA ⊢ intuitionisticReading (ω ▹ B) 🡒 friedman A (intuitionisticReading (ω ▹ B)) := by
  induction B using Semiformula.rec' with
  | hrel _ _ =>
      intro ω A
      simp only [Semiformula.rew_rel, intuitionisticReading, friedman_rel]
      exact otPure (ljOr₁ _ _)
  | hnrel _ _ =>
      intro ω A
      open Entailment in
      simp only [Semiformula.rew_nrel, intuitionisticReading, friedman_neg₀, friedman_rel]
      change THA ⊢ ∼_ 🡒 ((_ ⋎ A) 🡒 A)
      exact FiniteContext.deduct' <| FiniteContext.deduct <|
        of_C_of_C_of_A
          (FiniteContext.deduct <| efq ⨀ (N_elim
            (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.head _))))
          (FiniteContext.deduct <| FiniteContext.by_axm (.head _))
          (FiniteContext.by_axm (.head _))
  | hverum =>
      intro ω A
      simp only [LogicalConnective.HomClass.map_top, intuitionisticReading,
        Semiformulaᵢ.verum_def, friedman_imp, friedman_falsum]
      exact otWeaken (otPure (ljId A))
  | hfalsum =>
      intro ω A
      simp only [LogicalConnective.HomClass.map_bot, intuitionisticReading, friedman_falsum]
      exact otPure (ljEfq A)
  | hand _ _ ih₁ ih₂ =>
      intro ω A
      have h1 := ih₁ ω A; have h2 := ih₂ ω A
      exact otImpAnd (otTrans (otPure (ljAnd₁ _ _)) h1) (otTrans (otPure (ljAnd₂ _ _)) h2)
  | hor _ _ ih₁ ih₂ =>
      intro ω A
      exact otOrElim (otTrans (ih₁ ω A) (otPure (ljOr₁ _ _)))
        (otTrans (ih₂ ω A) (otPure (ljOr₂ _ _)))
  | hall B₁ ih =>
      intro ω A
      have hb : OpenTextbookHA ⊢ Rewriting.free (intuitionisticReading (ω.q ▹ B₁)) 🡒
          Rewriting.free (friedman A (intuitionisticReading (ω.q ▹ B₁))) := by
        simpa only [TransitiveRewriting.comp_app, ← PNP.ReadingTranslation.reading_rew,
          friedman_free] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      simpa only [Rewriting.app_all, intuitionisticReading, friedman_all] using OpenTheory.allImp hb
  | hexs B₁ ih =>
      intro ω A
      have hb : OpenTextbookHA ⊢ Rewriting.free (intuitionisticReading (ω.q ▹ B₁)) 🡒
          Rewriting.free (friedman A (intuitionisticReading (ω.q ▹ B₁))) := by
        simpa only [TransitiveRewriting.comp_app, ← PNP.ReadingTranslation.reading_rew,
          friedman_free] using ih (Rew.free.comp ω.q) (Rewriting.shift A)
      simpa only [Rewriting.app_exs, intuitionisticReading, friedman_exs] using OpenTheory.existsImp hb

private theorem tha_closeBoundParameters {n : Nat} (φ : Semipropositionᵢ ℒₒᵣ n)
    (h : ∀ ω : Rew ℒₒᵣ Nat n Nat 0, OpenTextbookHA ⊢ ω ▹ φ) : OpenTextbookHA ⊢ ∀¹* φ := by
  induction n with
  | zero => simpa using h Rew.id
  | succ n ih =>
      rw [allClosure_succ]
      exact ih (∀¹ φ) fun ω => OpenTheory.generalize (by
        have hx := h (Rew.free.comp ω.q)
        simp only [TransitiveRewriting.comp_app] at hx
        exact hx)

private lemma friedman_allClosure_eq {n : Nat} (A : Propositionᵢ ℒₒᵣ) (φ : Semipropositionᵢ ℒₒᵣ n) :
    friedman A (∀¹* φ) = ∀¹* (friedman A φ) := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [allClosure_succ, friedman_all] using ih (∀¹ φ)

private lemma friedman_list_elim (A : Propositionᵢ ℒₒᵣ) :
    ∀ (M : List (Propositionᵢ ℒₒᵣ)) (ψ : Propositionᵢ ℒₒᵣ),
      ((M : Multiset (Propositionᵢ ℒₒᵣ)) ⊢ᴸᴶ¹ some ψ) →
      (∀ C ∈ M, OpenTextbookHA ⊢ C) → OpenTextbookHA ⊢ ψ
  | [], ψ, dm, _ => ⟨⟨0, by simp, dm.cast (by simp) rfl⟩⟩
  | C :: M, ψ, dm, hM => by
      have hseq : (C :: M : List (Propositionᵢ ℒₒᵣ)) = (M : Multiset (Propositionᵢ ℒₒᵣ)) + ⦃C⦄ := by
        change (C ::ₘ (M : Multiset (Propositionᵢ ℒₒᵣ))) = (M : Multiset (Propositionᵢ ℒₒᵣ)) + ⦃C⦄
        rw [← Multiset.singleton_add, add_comm]; rfl
      exact otMp (friedman_list_elim A M (C 🡒 ψ) (positiveImply (dm.cast hseq rfl))
        fun D hD => hM D (List.mem_cons_of_mem C hD)) (hM C List.mem_cons_self)

private lemma friedman_multiset_elim (A : Propositionᵢ ℒₒᵣ) (M : Multiset (Propositionᵢ ℒₒᵣ))
    (ψ : Propositionᵢ ℒₒᵣ) (dm : M ⊢ᴸᴶ¹ some ψ) (hM : ∀ C ∈ M, OpenTextbookHA ⊢ C) :
    OpenTextbookHA ⊢ ψ := by
  induction M using Quot.ind with
  | mk l => exact friedman_list_elim A l ψ dm hM

/-- Preservation of every `Heyting` axiom under Friedman's $A$-translation
inside `OpenTextbookHA`. -/
theorem tha_friedman_heyting_axiom {C : Sentenceᵢ ℒₒᵣ} (hC : C ∈ Heyting) (A : Propositionᵢ ℒₒᵣ) :
    OpenTextbookHA ⊢ friedman A (C : Propositionᵢ ℒₒᵣ) := by
  rcases hC with ⟨B, hB, rfl⟩ | ⟨n, B, rfl⟩
  · have hax : OpenTextbookHA ⊢ intuitionisticReading (Rew.emb ▹ B) := by
      simpa only [PNP.ReadingTranslation.reading_rew] using
        OpenTheory.ofTheory (T := OpenTextbookHA) (textbookHA_proves_peanoMinus_reading hB)
    simpa only [PNP.ReadingTranslation.reading_rew] using
      otMp (tha_reading_imp_friedman B Rew.emb A) hax
  · rw [Rewriting.emb_allClosure, friedman_allClosure_eq]
    apply tha_closeBoundParameters
    intro ω
    have hbody : friedman A (Rewriting.emb (boundedSuccInd B) : Semipropositionᵢ ℒₒᵣ n) =
        ((friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atZero n)) 🡒
          ((∀¹ (friedman A (Rewriting.emb B) 🡒
            (friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atSuccessor n)))) 🡒
            ∀¹ (friedman A (Rewriting.emb B)))) := by
      simp only [boundedSuccInd, LogicalConnective.HomClass.map_imply, Rewriting.app_all, Rew.q_emb,
        Rewriting.emb_subst_eq_subst_emb, friedman_imp, friedman_all, friedman_substs]
      rfl
    have hrew : ω ▹ ((friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atZero n)) 🡒
        ((∀¹ (friedman A (Rewriting.emb B) 🡒
          (friedman A (Rewriting.emb B) ⇜ (Rew.emb ∘ atSuccessor n)))) 🡒
          ∀¹ (friedman A (Rewriting.emb B)))) =
        succIndᵢ (ω.q ▹ friedman A (Rewriting.emb B)) := by
      have h1 : (Rew.subst ![‘#0 + 1’]).comp (Rew.bShift : Rew ℒₒᵣ Nat 0 Nat 1) = Rew.bShift := by
        ext j; exact j.elim0; simp [Rew.comp_app]
      simp only [succIndᵢ, LogicalConnective.HomClass.map_imply, Rewriting.app_all,
        Rewriting.subst, ← TransitiveRewriting.comp_app]
      congr 1
      · apply Rewriting.smul_ext'; ext i
        · cases i using Fin.cases <;> simp [Rew.comp_app, atZero]
        · simp [Rew.comp_app]
      · congr 3; apply Rewriting.smul_ext'; ext i
        · cases i using Fin.cases with
          | zero => simp [Rew.comp_app, atSuccessor]
          | succ i =>
              simpa [Rew.comp_app, atSuccessor] using
                (congrArg (fun r : Rew ℒₒᵣ Nat 0 Nat 1 => r (ω #i)) h1).symm
        · simpa [Rew.comp_app] using (congrArg (fun r : Rew ℒₒᵣ Nat 0 Nat 1 => r (ω &i)) h1).symm
    rw [hbody, hrew]
    exact textbookHA_open_induction _

/-- Friedman $A$-translation theorem directly on `OpenTextbookHA`:
if `OpenTextbookHA ⊢ φ`, then `OpenTextbookHA ⊢ friedman A φ` for every formula `A`. -/
theorem friedman_textbookHA {φ : Propositionᵢ ℒₒᵣ} (h : OpenTextbookHA ⊢ φ)
    (A : Propositionᵢ ℒₒᵣ) : OpenTextbookHA ⊢ friedman A φ := by
  have hh : PNP.OpenInduction.H ⊢ φ := (openTextbookHA_iff_openHeyting φ).mp h
  obtain ⟨d⟩ := hh
  refine friedman_multiset_elim A _ _ (friedman_lj d.derivation A) fun C hC => ?_
  obtain ⟨D, hD, rfl⟩ := Multiset.mem_map.mp hC
  obtain ⟨B, hB, rfl⟩ := Multiset.mem_map.mp hD
  exact tha_friedman_heyting_axiom (d.axioms_mem B hB) A

/-- Native intuitionistic $\Delta_0$ (bounded) formulas directly over `Semiformulaᵢ ℒₒᵣ`,
without referring to classical syntax or `intuitionisticReading`. -/
inductive Boundedᵢ {ξ : Type*} : {n : Nat} → Semiformulaᵢ ℒₒᵣ ξ n → Prop
  | falsum {n : Nat} : Boundedᵢ (⊥ : Semiformulaᵢ ℒₒᵣ ξ n)
  | rel {n k : Nat} (r : (ℒₒᵣ).Rel k) (v : Fin k → Semiterm ℒₒᵣ ξ n) : Boundedᵢ (.rel r v)
  | and {n : Nat} {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} : Boundedᵢ φ → Boundedᵢ ψ → Boundedᵢ (φ ⋏ ψ)
  | or {n : Nat} {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} : Boundedᵢ φ → Boundedᵢ ψ → Boundedᵢ (φ ⋎ ψ)
  | imp {n : Nat} {φ ψ : Semiformulaᵢ ℒₒᵣ ξ n} : Boundedᵢ φ → Boundedᵢ ψ → Boundedᵢ (φ 🡒 ψ)
  | ball {n : Nat} {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} {t : Semiterm ℒₒᵣ ξ n} :
      Boundedᵢ φ → Boundedᵢ (∀¹ (ltForm #0 (Rew.bShift t) 🡒 φ))
  | bex {n : Nat} {φ : Semiformulaᵢ ℒₒᵣ ξ (n + 1)} {t : Semiterm ℒₒᵣ ξ n} :
      Boundedᵢ φ → Boundedᵢ (∃¹ (ltForm #0 (Rew.bShift t) ⋏ φ))

private lemma rew_q_bShift {ξ₁ ξ₂ : Type*} {n₁ n₂ : Nat} (ω : Rew ℒₒᵣ ξ₁ n₁ ξ₂ n₂)
    (t : Semiterm ℒₒᵣ ξ₁ n₁) : ω.q (Rew.bShift t) = Rew.bShift (ω t) := by
  change (ω.q.comp Rew.bShift) t = (Rew.bShift.comp ω) t
  rw [Rew.q_comp_bShift]

/-- `Boundedᵢ` is preserved under arbitrary term rewritings. -/
theorem Boundedᵢ.rew {ξ ζ : Type*} {n m : Nat} {φ : Semiformulaᵢ ℒₒᵣ ξ n}
    (h : Boundedᵢ φ) (ω : Rew ℒₒᵣ ξ n ζ m) : Boundedᵢ (ω ▹ φ) := by
  induction h generalizing m with
  | falsum => exact .falsum
  | rel r v => simpa [Semiformulaᵢ.rew_rel] using Boundedᵢ.rel r (fun i => ω (v i))
  | and _ _ ih₁ ih₂ => exact .and (ih₁ ω) (ih₂ ω)
  | or _ _ ih₁ ih₂ => exact .or (ih₁ ω) (ih₂ ω)
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ ω) (ih₂ ω)
  | @ball n φ t _ ih =>
      simpa [Rewriting.app_all, LogicalConnective.HomClass.map_imply, rew_ltForm, rew_q_bShift] using
        Boundedᵢ.ball (t := ω t) (ih ω.q)
  | @bex n φ t _ ih =>
      simpa [Rewriting.app_exs, LogicalConnective.HomClass.map_and, rew_ltForm, rew_q_bShift] using
        Boundedᵢ.bex (t := ω t) (ih ω.q)

/-- Native intuitionistic bounded universal quantifier `∀ x < t, φ(x)`. -/
abbrev ballᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∀¹ (ltForm #0 (Rew.bShift t) 🡒 φ)

/-- Native intuitionistic bounded existential quantifier `∃ x < t, φ(x)`. -/
abbrev bexᵢ (φ : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∃¹ (ltForm #0 (Rew.bShift t) ⋏ φ)

private theorem tha_not_lt_zero (t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ∼ltForm t ‘0’ := by
  open Entailment in
  change THA ⊢ ∼ltForm t ‘0’
  refine of_C_of_C_of_A ?_ ?_ (tha_zero_le t : THA ⊢ _)
  · exact FiniteContext.deduct' <| FiniteContext.deduct <|
      N_elim (FiniteContext.of (tha_lt_irrefl ‘0’ : THA ⊢ _)) <|
        mdp (mdp (mdp (FiniteContext.of (tha_lt_congr t ‘0’ ‘0’ ‘0’ : THA ⊢ _))
          (mdp (FiniteContext.of (tha_eq_symm ‘0’ t : THA ⊢ _))
            (FiniteContext.by_axm (.tail _ (.head _)))))
          (FiniteContext.of (tha_eq_refl ‘0’ : THA ⊢ _)))
          (FiniteContext.by_axm (.head _))
  · exact FiniteContext.deduct' <| FiniteContext.deduct <|
      N_elim (FiniteContext.of (tha_lt_irrefl ‘0’ : THA ⊢ _)) <|
        mdp (FiniteContext.of (tha_lt_trans ‘0’ t ‘0’ : THA ⊢ _))
          (K_intro (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _)))

private theorem tha_lt_succ_self (t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm t ‘!!t + 1’ := by
  have h1 : OpenTextbookHA ⊢ ltForm ‘0 + !!t’ ‘1 + !!t’ :=
    otMp (tha_add_lt_add ‘0’ ‘1’ t) tha_zero_lt_one
  have h2 : OpenTextbookHA ⊢ eqForm ‘0 + !!t’ t :=
    otMp (otMp (tha_eq_trans ‘0 + !!t’ ‘!!t + 0’ t) (tha_add_comm ‘0’ t)) (tha_add_zero t)
  exact otMp (otMp (otMp (tha_lt_congr ‘0 + !!t’ ‘1 + !!t’ t ‘!!t + 1’) h2) (tha_add_comm ‘1’ t)) h1

/-- Constructive characterization of `s < t + 1` as `s < t ⋎ s = t` in `OpenTextbookHA`. -/
theorem tha_lt_succ_iff (s t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ltForm s ‘!!t + 1’ 🡘 (ltForm s t ⋎ eqForm s t) := by
  open Entailment in
  change THA ⊢ ltForm s ‘!!t + 1’ 🡘 (ltForm s t ⋎ eqForm s t)
  refine E_intro ?_ ?_
  · have hlt : THA ⊢ ltForm s t 🡒 ltForm s ‘!!t + 1’ 🡒 (ltForm s t ⋎ eqForm s t) := C_trans or₁ implyK
    have heq : THA ⊢ eqForm s t 🡒 ltForm s ‘!!t + 1’ 🡒 (ltForm s t ⋎ eqForm s t) := C_trans or₂ implyK
    have hgt : THA ⊢ ltForm t s 🡒 ltForm s ‘!!t + 1’ 🡒 (ltForm s t ⋎ eqForm s t) := by
      let t' := Rew.shift t; let s' := Rew.shift s
      have hbody : THA ⊢
          (ltForm &0 ‘!!s' + 1’ ⋏ eqForm ‘!!t' + &0’ s') 🡒
          (ltForm t' s' 🡒 ltForm s' ‘!!t' + 1’ 🡒 (ltForm s' t' ⋎ eqForm s' t')) := by
        apply FiniteContext.deduct'; apply FiniteContext.deduct; apply FiniteContext.deduct
        refine of_C_of_C_of_A ?_ ?_ (FiniteContext.of (tha_zero_le &0 : THA ⊢ leForm ‘0’ &0))
        · apply FiniteContext.deduct
          exact efq ⨀ (N_elim (mdp (FiniteContext.of (tha_ne_of_lt t' s' : THA ⊢ _))
            (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))))
            (mdp (mdp (FiniteContext.of (tha_eq_trans t' ‘!!t' + &0’ s' : THA ⊢ _))
              (mdp (mdp (FiniteContext.of (tha_eq_trans t' ‘!!t' + 0’ ‘!!t' + &0’ : THA ⊢ _))
                (mdp (FiniteContext.of (tha_eq_symm ‘!!t' + 0’ t' : THA ⊢ _))
                  (FiniteContext.of (tha_add_zero t' : THA ⊢ _))))
                (mdp (mdp (FiniteContext.of (tha_add_congr t' ‘0’ t' &0 : THA ⊢ _))
                  (FiniteContext.of (tha_eq_refl t' : THA ⊢ _))) (FiniteContext.by_axm (.head _)))))
              (K_right (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.head _))))))))
        · apply FiniteContext.deduct
          refine of_C_of_C_of_A ?_ ?_
            (mdp (FiniteContext.of (tha_one_le_of_zero_lt &0 : THA ⊢ _)) (FiniteContext.by_axm (.head _)))
          · apply FiniteContext.deduct
            exact efq ⨀ (N_elim (mdp (FiniteContext.of (tha_ne_of_lt s' ‘!!t' + 1’ : THA ⊢ _))
              (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))))
              (mdp (FiniteContext.of (tha_eq_symm ‘!!t' + 1’ s' : THA ⊢ _))
                (mdp (mdp (FiniteContext.of (tha_eq_trans ‘!!t' + 1’ ‘!!t' + &0’ s' : THA ⊢ _))
                  (mdp (mdp (FiniteContext.of (tha_add_congr t' ‘1’ t' &0 : THA ⊢ _))
                    (FiniteContext.of (tha_eq_refl t' : THA ⊢ _))) (FiniteContext.by_axm (.head _))))
                  (K_right (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))))
          · apply FiniteContext.deduct
            exact efq ⨀ (N_elim (FiniteContext.of (tha_lt_irrefl s' : THA ⊢ _))
              (mdp (FiniteContext.of (tha_lt_trans s' ‘!!t' + 1’ s' : THA ⊢ _))
                (K_intro (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))
                  (mdp (mdp (mdp (FiniteContext.of (tha_lt_congr ‘1 + !!t'’ ‘&0 + !!t'’ ‘!!t' + 1’ s' : THA ⊢ _))
                    (FiniteContext.of (tha_add_comm ‘1’ t' : THA ⊢ _)))
                    (mdp (mdp (FiniteContext.of (tha_eq_trans ‘&0 + !!t'’ ‘!!t' + &0’ s' : THA ⊢ _))
                      (FiniteContext.of (tha_add_comm &0 t' : THA ⊢ _)))
                      (K_right (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))))
                    (mdp (FiniteContext.of (tha_add_lt_add ‘1’ &0 t' : THA ⊢ _)) (FiniteContext.by_axm (.head _)))))))
      have hex_elim : OpenTextbookHA ⊢
          (∃¹ (ltForm #0 ‘!!(Rew.bShift s) + 1’ ⋏ eqForm ‘!!(Rew.bShift t) + #0’ (Rew.bShift s))) 🡒
          (ltForm t s 🡒 ltForm s ‘!!t + 1’ 🡒 (ltForm s t ⋎ eqForm s t)) :=
        OpenTheory.existsElim (by
          simpa [t', s', Rewriting.free, Rewriting.shift, rew_ltForm, rew_eqForm] using hbody)
      exact FiniteContext.deduct' <| mdp (mdp (FiniteContext.of (hex_elim : THA ⊢ _))
        (mdp (FiniteContext.of (tha_add_eq_of_lt t s : THA ⊢ _)) FiniteContext.id)) FiniteContext.id
    exact FiniteContext.deduct' <| mdp (mdp (FiniteContext.of (CA_of_C_of_C hlt (CA_of_C_of_C heq hgt)))
      (FiniteContext.of (tha_lt_tri s t : THA ⊢ _))) FiniteContext.id
  · refine CA_of_C_of_C ?_ ?_
    · exact FiniteContext.deduct' <| mdp (FiniteContext.of (tha_lt_trans s t ‘!!t + 1’ : THA ⊢ _))
        (K_intro FiniteContext.id (FiniteContext.of (tha_lt_succ_self t : THA ⊢ _)))
    · exact FiniteContext.deduct' <|
        mdp (mdp (mdp (FiniteContext.of (tha_lt_congr t ‘!!t + 1’ s ‘!!t + 1’ : THA ⊢ _))
          (mdp (FiniteContext.of (tha_eq_symm s t : THA ⊢ _)) FiniteContext.id))
          (FiniteContext.of (tha_eq_refl ‘!!t + 1’ : THA ⊢ _)))
          (FiniteContext.of (tha_lt_succ_self t : THA ⊢ _))

private lemma free_lt_bShift (u : SyntacticTerm ℒₒᵣ) :
    Rewriting.free (ltForm #0 (Rew.bShift u)) = ltForm (&0) (Rew.shift u) := by simp [Rewriting.free]

private lemma shift_subst_zero_eq_free (P : Semipropositionᵢ ℒₒᵣ 1) :
    (Rewriting.shift P)/[(&0 : SyntacticTerm ℒₒᵣ)] = Rewriting.free P := by
  unfold Rewriting.subst Rewriting.shift Rewriting.free; rw [← TransitiveRewriting.comp_app]
  apply Rewriting.smul_ext'; ext i
  · cases Fin.eq_zero i; simp
  · simp [Rew.comp_app, Rew.shift, Rew.free]

private lemma shift_subst_shift_eq_shift (P : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    (Rewriting.shift P)/[Rew.shift t] = Rewriting.shift (P/[t]) := by
  unfold Rewriting.subst Rewriting.shift; rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
  apply Rewriting.smul_ext'; ext i
  · cases Fin.eq_zero i; simp [Rew.comp_app]
  · simp [Rew.comp_app]

private lemma shift_succ_term (t : SyntacticTerm ℒₒᵣ) :
    Rew.shift (‘!!t + 1’ : SyntacticTerm ℒₒᵣ) = ‘!!(Rew.shift t) + 1’ := by simp

private theorem tha_ball_zero (P : Semipropositionᵢ ℒₒᵣ 1) : OpenTextbookHA ⊢ ballᵢ P ‘0’ := by
  open Entailment in
  apply OpenTheory.generalize
  change THA ⊢ Rewriting.free (ltForm #0 (Rew.bShift ‘0’) 🡒 P)
  rw [LogicalConnective.HomClass.map_imply, free_lt_bShift]
  have h0 : Rew.shift (‘0’ : SyntacticTerm ℒₒᵣ) = ‘0’ := by simp
  rw [h0]
  exact FiniteContext.deduct' <| efq ⨀ (N_elim (FiniteContext.of (tha_not_lt_zero &0 : THA ⊢ _)) FiniteContext.id)

private theorem tha_bex_zero (P : Semipropositionᵢ ℒₒᵣ 1) : OpenTextbookHA ⊢ ∼bexᵢ P ‘0’ := by
  open Entailment in
  change OpenTextbookHA ⊢ bexᵢ P ‘0’ 🡒 ⊥; apply OpenTheory.existsElim
  change THA ⊢ Rewriting.free (ltForm #0 (Rew.bShift ‘0’) ⋏ P) 🡒 Rewriting.shift ⊥
  rw [LogicalConnective.HomClass.map_and, free_lt_bShift, LogicalConnective.HomClass.map_bot]
  have h0 : Rew.shift (‘0’ : SyntacticTerm ℒₒᵣ) = ‘0’ := by simp
  rw [h0]
  exact FiniteContext.deduct' <| N_elim (FiniteContext.of (tha_not_lt_zero &0 : THA ⊢ _)) (K_left FiniteContext.id)

private theorem tha_ball_succ (P : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ballᵢ P ‘!!t + 1’ 🡘 (ballᵢ P t ⋏ P/[t]) := by
  open Entailment in
  change THA ⊢ ballᵢ P ‘!!t + 1’ 🡘 (ballᵢ P t ⋏ P/[t])
  refine E_intro ?_ ?_
  · have h1 : OpenTextbookHA ⊢ ballᵢ P ‘!!t + 1’ 🡒 ballᵢ P t := by
      apply OpenTheory.forallUnder
      change THA ⊢ Rewriting.shift (ballᵢ P ‘!!t + 1’) 🡒 Rewriting.free (ltForm #0 (Rew.bShift t) 🡒 P)
      rw [LogicalConnective.HomClass.map_imply, free_lt_bShift]
      have hspec : THA ⊢ Rewriting.shift (ballᵢ P ‘!!t + 1’) 🡒
          (ltForm &0 ‘!!(Rew.shift t) + 1’ 🡒 Rewriting.free P) := by
        simpa [ballᵢ, Rewriting.shift, LogicalConnective.HomClass.map_imply, rew_ltForm,
          shift_subst_zero_eq_free] using OpenTheory.forallSpecialize (T := OpenTextbookHA)
          (ltForm #0 (Rew.bShift ‘!!(Rew.shift t) + 1’) 🡒 Rewriting.shift P) &0
      exact FiniteContext.deduct' <| FiniteContext.deduct <|
        mdp (mdp (FiniteContext.of hspec) (FiniteContext.by_axm (.tail _ (.head _))))
          (mdp (FiniteContext.of (C_of_E_mpr (tha_lt_succ_iff &0 (Rew.shift t) : THA ⊢ _)))
            (A_intro_left (FiniteContext.by_axm (.head _))))
    have h2 : THA ⊢ ballᵢ P ‘!!t + 1’ 🡒 P/[t] := by
      have hs : THA ⊢ ballᵢ P ‘!!t + 1’ 🡒 (ltForm t ‘!!t + 1’ 🡒 P/[t]) := by
        simpa [ballᵢ, Rewriting.subst, rew_ltForm] using
          OpenTheory.forallSpecialize (T := OpenTextbookHA) (ltForm #0 (Rew.bShift ‘!!t + 1’) 🡒 P) t
      exact FiniteContext.deduct' <|
        mdp (mdp (FiniteContext.of hs) FiniteContext.id) (FiniteContext.of (tha_lt_succ_self t : THA ⊢ _))
    exact CK_of_C_of_C h1 h2
  · apply OpenTheory.forallUnder
    change THA ⊢ Rewriting.shift (ballᵢ P t ⋏ P/[t]) 🡒 Rewriting.free (ltForm #0 (Rew.bShift ‘!!t + 1’) 🡒 P)
    rw [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_imply, free_lt_bShift, shift_succ_term]
    have hspec : THA ⊢ Rewriting.shift (ballᵢ P t) 🡒 (ltForm &0 (Rew.shift t) 🡒 Rewriting.free P) := by
      simpa [ballᵢ, Rewriting.shift, LogicalConnective.HomClass.map_imply, rew_ltForm,
        shift_subst_zero_eq_free] using OpenTheory.forallSpecialize (T := OpenTextbookHA)
        (ltForm #0 (Rew.bShift (Rew.shift t)) 🡒 Rewriting.shift P) &0
    have heq : THA ⊢ eqForm &0 (Rew.shift t) 🡒 (Rewriting.free P 🡘 Rewriting.shift (P/[t])) := by
      simpa [shift_subst_zero_eq_free, shift_subst_shift_eq_shift] using
        tha_substitute_eq (Rewriting.shift P) &0 (Rew.shift t)
    apply FiniteContext.deduct'; apply FiniteContext.deduct
    refine of_C_of_C_of_A
      (FiniteContext.deduct <| mdp (mdp (FiniteContext.of hspec)
        (K_left (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))))) (FiniteContext.by_axm (.head _)))
      (FiniteContext.deduct <| mdp (C_of_E_mpr (mdp (FiniteContext.of heq) (FiniteContext.by_axm (.head _))))
        (K_right (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
      (mdp (FiniteContext.of (C_of_E_mp (tha_lt_succ_iff &0 (Rew.shift t) : THA ⊢ _))) (FiniteContext.by_axm (.head _)))

private theorem tha_bex_succ (P : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ bexᵢ P ‘!!t + 1’ 🡘 (bexᵢ P t ⋎ P/[t]) := by
  open Entailment in
  change THA ⊢ bexᵢ P ‘!!t + 1’ 🡘 (bexᵢ P t ⋎ P/[t])
  refine E_intro ?_ ?_
  · apply OpenTheory.existsElim
    change THA ⊢ Rewriting.free (ltForm #0 (Rew.bShift ‘!!t + 1’) ⋏ P) 🡒 Rewriting.shift (bexᵢ P t ⋎ P/[t])
    rw [LogicalConnective.HomClass.map_and, free_lt_bShift, LogicalConnective.HomClass.map_or, shift_succ_term]
    have hexI : THA ⊢ (ltForm &0 (Rew.shift t) ⋏ Rewriting.free P) 🡒 Rewriting.shift (bexᵢ P t) := by
      simpa [bexᵢ, Rewriting.shift, LogicalConnective.HomClass.map_and, rew_ltForm,
        shift_subst_zero_eq_free] using OpenTheory.existsIntro (T := OpenTextbookHA)
        (ltForm #0 (Rew.bShift (Rew.shift t)) ⋏ Rewriting.shift P) &0
    have heq : THA ⊢ eqForm &0 (Rew.shift t) 🡒 (Rewriting.free P 🡘 Rewriting.shift (P/[t])) := by
      simpa [shift_subst_zero_eq_free, shift_subst_shift_eq_shift] using
        tha_substitute_eq (Rewriting.shift P) &0 (Rew.shift t)
    apply FiniteContext.deduct'
    refine of_C_of_C_of_A
      (FiniteContext.deduct <| A_intro_left <| mdp (FiniteContext.of hexI)
        (K_intro (FiniteContext.by_axm (.head _)) (K_right (FiniteContext.by_axm (.tail _ (.head _))))))
      (FiniteContext.deduct <| A_intro_right <| mdp (C_of_E_mp (mdp (FiniteContext.of heq) (FiniteContext.by_axm (.head _))))
        (K_right (FiniteContext.by_axm (.tail _ (.head _)))))
      (mdp (FiniteContext.of (C_of_E_mp (tha_lt_succ_iff &0 (Rew.shift t) : THA ⊢ _))) (K_left FiniteContext.id))
  · refine CA_of_C_of_C ?_ ?_
    · apply OpenTheory.existsImp
      change THA ⊢ Rewriting.free (ltForm #0 (Rew.bShift t) ⋏ P) 🡒 Rewriting.free (ltForm #0 (Rew.bShift ‘!!t + 1’) ⋏ P)
      rw [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_and, free_lt_bShift, free_lt_bShift, shift_succ_term]
      exact FiniteContext.deduct' <| K_intro
        (mdp (FiniteContext.of (C_of_E_mpr (tha_lt_succ_iff &0 (Rew.shift t) : THA ⊢ _)))
          (A_intro_left (K_left FiniteContext.id))) (K_right FiniteContext.id)
    · have hexI : THA ⊢ (ltForm t ‘!!t + 1’ ⋏ P/[t]) 🡒 bexᵢ P ‘!!t + 1’ := by
        simpa [bexᵢ, Rewriting.subst, rew_ltForm] using
          OpenTheory.existsIntro (T := OpenTextbookHA) (ltForm #0 (Rew.bShift ‘!!t + 1’) ⋏ P) t
      exact FiniteContext.deduct' <|
        mdp (FiniteContext.of hexI) (K_intro (FiniteContext.of (tha_lt_succ_self t : THA ⊢ _)) FiniteContext.id)

private def ballLiftᵢ (P : Semipropositionᵢ ℒₒᵣ 1) : Semipropositionᵢ ℒₒᵣ 1 :=
  ∀¹ (ltForm #0 #1 🡒 (Rew.bind ![#0] Semiterm.fvar ▹ P))

private def bexLiftᵢ (P : Semipropositionᵢ ℒₒᵣ 1) : Semipropositionᵢ ℒₒᵣ 1 :=
  ∃¹ (ltForm #0 #1 ⋏ (Rew.bind ![#0] Semiterm.fvar ▹ P))

private lemma rew_q_bind0 (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x, ω &x = ω₀ &x) :
    ω.q.comp (Rew.bind ![#0] Semiterm.fvar) = ω₀.q ∧ ω.q #1 = Rew.bShift (ω #0) := by
  refine ⟨?_, ?_⟩
  · ext i
    · cases Fin.eq_zero i; simp [Rew.comp_app]
    · simp [Rew.comp_app, hω]
  · change ω.q #(Fin.succ (0 : Fin 1)) = _; simp [Rew.q]

private lemma rew_ballLiftᵢ (P : Semipropositionᵢ ℒₒᵣ 1) (ω : Rew ℒₒᵣ Nat 1 Nat 0)
    (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x, ω &x = ω₀ &x) :
    ω ▹ ballLiftᵢ P = ballᵢ (ω₀.q ▹ P) (ω #0) := by
  obtain ⟨hq, h1⟩ := rew_q_bind0 ω ω₀ hω
  simp [ballLiftᵢ, ballᵢ, ← TransitiveRewriting.comp_app, hq, h1]

private lemma rew_bexLiftᵢ (P : Semipropositionᵢ ℒₒᵣ 1) (ω : Rew ℒₒᵣ Nat 1 Nat 0)
    (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x, ω &x = ω₀ &x) :
    ω ▹ bexLiftᵢ P = bexᵢ (ω₀.q ▹ P) (ω #0) := by
  obtain ⟨hq, h1⟩ := rew_q_bind0 ω ω₀ hω
  simp [bexLiftᵢ, bexᵢ, ← TransitiveRewriting.comp_app, hq, h1]

private lemma rew_bLift1_eq (A : Propositionᵢ ℒₒᵣ) (ω : Rew ℒₒᵣ Nat 1 Nat 0)
    (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0) (hω : ∀ x, ω &x = ω₀ &x) :
    ω ▹ (bLift 1 ▹ A) = ω₀ ▹ A := by
  rw [← TransitiveRewriting.comp_app]; apply Rewriting.smul_ext'
  ext i; exact i.elim0; simp [bLift, Rew.comp_app, hω]

private lemma bShift_comp_bLift0 :
    (Rew.bShift : Rew ℒₒᵣ Nat 0 Nat 1).comp (bLift 0) = bLift 1 := by
  ext i; exact i.elim0; simp [bLift]

private lemma shift_q_eq_shift :
    (Rew.shift : Rew ℒₒᵣ Nat 0 Nat 0).q = (Rew.shift : Rew ℒₒᵣ Nat 1 Nat 1) := by
  ext i
  · have := Fin.eq_zero i; subst this; simp
  · simp

private theorem tha_or_distrib_or (P Q A : Propositionᵢ ℒₒᵣ) :
    THA ⊢ ((P ⋎ A) ⋎ (Q ⋎ A)) 🡒 ((P ⋎ Q) ⋎ A) := by
  open Entailment in
  exact CA_of_C_of_C (CA_of_C_of_C (C_trans or₁ or₁) or₂) (CA_of_C_of_C (C_trans or₂ or₁) or₂)

private theorem tha_or_distrib_and (P Q A : Propositionᵢ ℒₒᵣ) :
    THA ⊢ ((P ⋎ A) ⋏ (Q ⋎ A)) 🡒 ((P ⋏ Q) ⋎ A) := by
  open Entailment in
  exact CK_of_CC <| CA_of_C_of_C (FiniteContext.deduct' <| CA_of_C_of_C (C_trans (and₃ ⨀ FiniteContext.id) or₁) or₂)
    (C_trans or₂ implyK)

private theorem tha_dec_and (P Q : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P ⋎ ∼P) 🡒 (Q ⋎ ∼Q) 🡒 ((P ⋏ Q) ⋎ ∼(P ⋏ Q)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_left <|
          K_intro (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _)))
        (FiniteContext.deduct <| A_intro_right <| FiniteContext.deduct <|
          N_elim (FiniteContext.by_axm (.tail _ (.head _))) (K_right (FiniteContext.by_axm (.head _))))
        (FiniteContext.by_axm (.tail _ (.head _))))
      (FiniteContext.deduct <| A_intro_right <| FiniteContext.deduct <|
        N_elim (FiniteContext.by_axm (.tail _ (.head _))) (K_left (FiniteContext.by_axm (.head _))))
      (FiniteContext.by_axm (.tail _ (.head _)))

private theorem tha_dec_or (P Q : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P ⋎ ∼P) 🡒 (Q ⋎ ∼Q) 🡒 ((P ⋎ Q) ⋎ ∼(P ⋎ Q)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| A_intro_left <| A_intro_left (FiniteContext.by_axm (.head _)))
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_left <| A_intro_right (FiniteContext.by_axm (.head _)))
        (FiniteContext.deduct <| A_intro_right <| FiniteContext.deduct <|
          of_C_of_C_of_A
            (FiniteContext.deduct <| N_elim
              (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.head _))))) (FiniteContext.by_axm (.head _)))
            (FiniteContext.deduct <| N_elim
              (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.head _)))
            (FiniteContext.by_axm (.head _)))
        (FiniteContext.by_axm (.tail _ (.head _))))
      (FiniteContext.by_axm (.tail _ (.head _)))

private theorem tha_dec_imp (P Q : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P ⋎ ∼P) 🡒 (Q ⋎ ∼Q) 🡒 ((P 🡒 Q) ⋎ ∼(P 🡒 Q)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_left <| FiniteContext.deduct <| FiniteContext.by_axm (.tail _ (.head _)))
        (FiniteContext.deduct <| A_intro_right <| FiniteContext.deduct <|
          N_elim (FiniteContext.by_axm (.tail _ (.head _)))
            (mdp (FiniteContext.by_axm (.head _)) (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))))
        (FiniteContext.by_axm (.tail _ (.head _))))
      (FiniteContext.deduct <| A_intro_left <| FiniteContext.deduct <|
        efq ⨀ (N_elim (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))))
      (FiniteContext.by_axm (.tail _ (.head _)))

private theorem tha_dec_congr (P Q : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P 🡘 Q) 🡒 (Q ⋎ ∼Q) 🡒 (P ⋎ ∼P) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    of_C_of_C_of_A
      (FiniteContext.deduct <| A_intro_left <|
        mdp (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))) (FiniteContext.by_axm (.head _)))
      (FiniteContext.deduct <| A_intro_right <| FiniteContext.deduct <|
        N_elim (FiniteContext.by_axm (.tail _ (.head _)))
          (mdp (C_of_E_mp (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.head _)))))) (FiniteContext.by_axm (.head _))))
      (FiniteContext.by_axm (.head _))

/-- Finite-search decidability of bounded quantifiers in `OpenTextbookHA`. -/
theorem tha_bounded_quantifier_decidable (P : Semipropositionᵢ ℒₒᵣ 1) (u : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ (∀¹ (P ⋎ ∼P)) 🡒
      ((ballᵢ P u ⋎ ∼ballᵢ P u) ⋏ (bexᵢ P u ⋎ ∼bexᵢ P u)) := by
  open Entailment in
  let I : Semipropositionᵢ ℒₒᵣ 1 :=
    (ballLiftᵢ P ⋎ ∼ballLiftᵢ P) ⋏ (bexLiftᵢ P ⋎ ∼bexLiftᵢ P)
  have hrew : ∀ (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0), (∀ x, ω &x = ω₀ &x) →
      ω ▹ I = ((ballᵢ (ω₀.q ▹ P) (ω #0) ⋎ ∼ballᵢ (ω₀.q ▹ P) (ω #0)) ⋏
        (bexᵢ (ω₀.q ▹ P) (ω #0) ⋎ ∼bexᵢ (ω₀.q ▹ P) (ω #0))) := fun ω ω₀ hω => by
    simp [I, LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_or,
      LogicalConnective.HomClass.map_neg, rew_ballLiftᵢ P ω ω₀ hω, rew_bexLiftᵢ P ω ω₀ hω]
  have hsubst : ∀ v : SyntacticTerm ℒₒᵣ,
      I/[v] = ((ballᵢ P v ⋎ ∼ballᵢ P v) ⋏ (bexᵢ P v ⋎ ∼bexᵢ P v)) := fun v => by
    simpa [Rewriting.subst] using hrew (Rew.subst ![v]) Rew.id (fun _ => rfl)
  have hbase : THA ⊢ (∀¹ (P ⋎ ∼P)) 🡒 I/[‘0’] := by
    rw [hsubst]
    exact C_of_conseq (K_intro (A_intro_left (tha_ball_zero P : THA ⊢ _))
      (A_intro_right (tha_bex_zero P : THA ⊢ _)))
  have hstep : OpenTextbookHA ⊢ (∀¹ (P ⋎ ∼P)) 🡒 ∀¹ (I 🡒 (I ⇜ ![‘#0 + 1’])) := by
    apply OpenTheory.forallUnder
    let Q := Rewriting.shift P
    have hfreeI : Rewriting.free I = ((ballᵢ Q &0 ⋎ ∼ballᵢ Q &0) ⋏ (bexᵢ Q &0 ⋎ ∼bexᵢ Q &0)) := by
      simpa [Q, Rewriting.free, Rewriting.shift, shift_q_eq_shift] using hrew Rew.free Rew.shift (fun _ => rfl)
    have hstepI : Rewriting.free (I ⇜ ![‘#0 + 1’]) =
        ((ballᵢ Q ‘&0 + 1’ ⋎ ∼ballᵢ Q ‘&0 + 1’) ⋏ (bexᵢ Q ‘&0 + 1’ ⋎ ∼bexᵢ Q ‘&0 + 1’)) := by
      rw [Rewriting.free, Rewriting.subst, ← TransitiveRewriting.comp_app,
        hrew _ Rew.shift (fun _ => by simp [Rew.comp_app])]
      simp [Q, Rewriting.shift, Rew.comp_app]
    change THA ⊢ Rewriting.shift (∀¹ (P ⋎ ∼P)) 🡒 (Rewriting.free I 🡒 Rewriting.free (I ⇜ ![‘#0 + 1’]))
    rw [hfreeI, hstepI]
    have hspec : THA ⊢ Rewriting.shift (∀¹ (P ⋎ ∼P)) 🡒 (Q/[&0] ⋎ ∼Q/[&0]) := by
      simpa [Q, Rewriting.shift, Rewriting.app_all, LogicalConnective.HomClass.map_or,
        LogicalConnective.HomClass.map_neg] using OpenTheory.forallSpecialize (T := OpenTextbookHA) (Q ⋎ ∼Q) &0
    apply FiniteContext.deduct'; apply FiniteContext.deduct
    exact K_intro
      (mdp (mdp (FiniteContext.of (tha_dec_congr _ _)) (FiniteContext.of (tha_ball_succ Q &0 : THA ⊢ _)))
        (mdp (mdp (FiniteContext.of (tha_dec_and _ _)) (K_left (FiniteContext.by_axm (.head _))))
          (mdp (FiniteContext.of hspec) (FiniteContext.by_axm (.tail _ (.head _))))))
      (mdp (mdp (FiniteContext.of (tha_dec_congr _ _)) (FiniteContext.of (tha_bex_succ Q &0 : THA ⊢ _)))
        (mdp (mdp (FiniteContext.of (tha_dec_or _ _)) (K_right (FiniteContext.by_axm (.head _))))
          (mdp (FiniteContext.of hspec) (FiniteContext.by_axm (.tail _ (.head _))))))
  change THA ⊢ (∀¹ (P ⋎ ∼P)) 🡒 ((ballᵢ P u ⋎ ∼ballᵢ P u) ⋏ (bexᵢ P u ⋎ ∼bexᵢ P u))
  rw [← hsubst u]
  exact FiniteContext.deduct' <| mdp (FiniteContext.of (OpenTheory.forallSpecialize I u : THA ⊢ _))
    (mdp (mdp (FiniteContext.of (textbookHA_open_induction I : THA ⊢ _)) (mdp (FiniteContext.of hbase) FiniteContext.id))
      (mdp (FiniteContext.of (hstep : THA ⊢ _)) FiniteContext.id))

/-- Bounded-universal disjunction pull in `OpenTextbookHA`:
`∀ x < u, (P x ⋎ A)` entails `(∀ x < u, P x) ⋎ A`. -/
theorem tha_ball_or_pull (P : Semipropositionᵢ ℒₒᵣ 1) (A : Propositionᵢ ℒₒᵣ)
    (u : SyntacticTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ ballᵢ (P ⋎ (bLift 1 ▹ A)) u 🡒 (ballᵢ P u ⋎ A) := by
  open Entailment in
  let I : Semipropositionᵢ ℒₒᵣ 1 :=
    ballLiftᵢ (P ⋎ (bLift 1 ▹ A)) 🡒 (ballLiftᵢ P ⋎ (bLift 1 ▹ A))
  have hrew : ∀ (ω : Rew ℒₒᵣ Nat 1 Nat 0) (ω₀ : Rew ℒₒᵣ Nat 0 Nat 0), (∀ x, ω &x = ω₀ &x) →
      ω ▹ I = (ballᵢ ((ω₀.q ▹ P) ⋎ (bLift 1 ▹ (ω₀ ▹ A))) (ω #0) 🡒 (ballᵢ (ω₀.q ▹ P) (ω #0) ⋎ (ω₀ ▹ A))) := by
    intro ω ω₀ hω
    have hq_b : ω₀.q ▹ (bLift 1 ▹ A) = bLift 1 ▹ (ω₀ ▹ A) := by
      rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app]
      apply Rewriting.smul_ext'; ext i; exact i.elim0
      change Rew.bShift (ω₀ &i) = bLift 1 (ω₀ &i); rw [← bShift_comp_bLift0, bLift_zero]; rfl
    simp [I, rew_ballLiftᵢ _ ω ω₀ hω, rew_bLift1_eq A ω ω₀ hω, hq_b]
  have hsubst : ∀ v : SyntacticTerm ℒₒᵣ,
      I/[v] = (ballᵢ (P ⋎ (bLift 1 ▹ A)) v 🡒 (ballᵢ P v ⋎ A)) := fun v => by
    simpa [Rewriting.subst] using hrew (Rew.subst ![v]) Rew.id (fun _ => rfl)
  have hb : THA ⊢ I/[‘0’] := by rw [hsubst]; exact C_of_conseq (A_intro_left (tha_ball_zero P : THA ⊢ _))
  have hs : OpenTextbookHA ⊢ ∀¹ (I 🡒 (I ⇜ ![‘#0 + 1’])) := by
    apply OpenTheory.generalize
    let Q := Rewriting.shift P; let B := Rewriting.shift A
    have hfreeI : Rewriting.free I = (ballᵢ (Q ⋎ (bLift 1 ▹ B)) &0 🡒 (ballᵢ Q &0 ⋎ B)) := by
      simpa [Q, B, Rewriting.free, Rewriting.shift, shift_q_eq_shift] using hrew Rew.free Rew.shift (fun _ => rfl)
    have hstepI : Rewriting.free (I ⇜ ![‘#0 + 1’]) =
        (ballᵢ (Q ⋎ (bLift 1 ▹ B)) ‘&0 + 1’ 🡒 (ballᵢ Q ‘&0 + 1’ ⋎ B)) := by
      have hρ := hrew (Rew.free.comp (Rew.subst ![(‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1)])) Rew.shift
        (fun _ => by simp [Rew.comp_app])
      have hρ0 : (Rew.free.comp (Rew.subst ![(‘#0 + 1’ : Semiterm ℒₒᵣ Nat 1)])) #0 = ‘&0 + 1’ := by simp [Rew.comp_app]
      rw [Rewriting.free, Rewriting.subst, ← TransitiveRewriting.comp_app, hρ, hρ0]; simp [Q, B, Rewriting.shift]
    change THA ⊢ Rewriting.free (I 🡒 (I ⇜ ![‘#0 + 1’]))
    rw [LogicalConnective.HomClass.map_imply, hfreeI, hstepI]
    have hbB : (bLift 1 ▹ B)/[(&0 : SyntacticTerm ℒₒᵣ)] = B := by
      simpa [Rewriting.subst] using rew_bLift1_eq B (Rew.subst ![&0]) Rew.id (fun _ => rfl)
    apply FiniteContext.deduct'; apply FiniteContext.deduct
    have hboth : [ballᵢ (Q ⋎ (bLift 1 ▹ B)) ‘&0 + 1’,
        ballᵢ (Q ⋎ (bLift 1 ▹ B)) &0 🡒 (ballᵢ Q &0 ⋎ B)] ⊢[THA] ballᵢ (Q ⋎ (bLift 1 ▹ B)) &0 ⋏ (Q/[&0] ⋎ B) := by
      simpa [LogicalConnective.HomClass.map_or, hbB] using
        mdp (FiniteContext.of (C_of_E_mp (tha_ball_succ (Q ⋎ (bLift 1 ▹ B)) &0 : THA ⊢ _)))
          (FiniteContext.by_axm (.head _))
    exact mdp (FiniteContext.of (CAA_of_C_left (C_of_E_mpr (tha_ball_succ Q &0 : THA ⊢ _)))) <|
      mdp (FiniteContext.of (tha_or_distrib_and _ _ _))
        (K_intro (mdp (FiniteContext.by_axm (.tail _ (.head _))) (K_left hboth)) (K_right hboth))
  simpa only [hsubst] using OpenTheory.specialize (T := OpenTextbookHA)
    (otMp (otMp (textbookHA_open_induction I) hb) hs) u

private theorem tha_dec_dne (P : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P ⋎ ∼P) 🡒 (∼∼P 🡘 P) := by
  open Entailment in
  exact FiniteContext.deduct' <| E_intro
    (FiniteContext.deduct <| of_C_of_C_of_A
      (FiniteContext.deduct <| FiniteContext.by_axm (.head _))
      (FiniteContext.deduct <| efq ⨀ (N_elim (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))))
      (FiniteContext.by_axm (.tail _ (.head _))))
    dni

private theorem tha_or_erasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (R ⋎ ∼R) 🡒 (S ⋎ ∼S) 🡒 (P 🡘 R) 🡒 (Q 🡘 S) 🡒 (∼(∼P ⋏ ∼Q) 🡘 (R ⋎ S)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <| FiniteContext.deduct <| E_intro
    (FiniteContext.deduct <| of_C_of_C_of_A
      (FiniteContext.deduct <| A_intro_left (FiniteContext.by_axm (.head _)))
      (FiniteContext.deduct <| of_C_of_C_of_A
        (FiniteContext.deduct <| A_intro_right (FiniteContext.by_axm (.head _)))
        (FiniteContext.deduct <| efq ⨀ (N_elim (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) <| K_intro
          (FiniteContext.deduct <| N_elim (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))
            (mdp (C_of_E_mp (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.tail _ (.head _))))))))
              (FiniteContext.by_axm (.head _))))
          (FiniteContext.deduct <| N_elim (FiniteContext.by_axm (.tail _ (.head _)))
            (mdp (C_of_E_mp (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
              (FiniteContext.by_axm (.head _))))))
        (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
      (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (FiniteContext.deduct <| FiniteContext.deduct <| of_C_of_C_of_A
      (FiniteContext.deduct <| N_elim (K_left (FiniteContext.by_axm (.tail _ (.head _))))
        (mdp (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          (FiniteContext.by_axm (.head _))))
      (FiniteContext.deduct <| N_elim (K_right (FiniteContext.by_axm (.tail _ (.head _))))
        (mdp (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.head _))))))
          (FiniteContext.by_axm (.head _))))
      (FiniteContext.by_axm (.tail _ (.head _))))

private theorem tha_imp_erasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (R ⋎ ∼R) 🡒 (S ⋎ ∼S) 🡒 (P 🡘 R) 🡒 (Q 🡘 S) 🡒 (∼(∼∼P ⋏ ∼Q) 🡘 (R 🡒 S)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <| FiniteContext.deduct <| FiniteContext.deduct <| E_intro
    (FiniteContext.deduct <| FiniteContext.deduct <| of_C_of_C_of_A
      (FiniteContext.deduct <| FiniteContext.by_axm (.head _))
      (FiniteContext.deduct <| efq ⨀ (N_elim (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) <| K_intro
        (dni ⨀ mdp (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
          (FiniteContext.by_axm (.tail _ (.head _))))
        (FiniteContext.deduct <| N_elim (FiniteContext.by_axm (.tail _ (.head _)))
          (mdp (C_of_E_mp (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
            (FiniteContext.by_axm (.head _))))))
      (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
    (FiniteContext.deduct <| FiniteContext.deduct <|
      N_elim (K_left (FiniteContext.by_axm (.head _))) <| FiniteContext.deduct <|
        N_elim (K_right (FiniteContext.by_axm (.tail _ (.head _))))
          (mdp (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.head _))))))
            (mdp (FiniteContext.by_axm (.tail _ (.tail _ (.head _))))
              (mdp (C_of_E_mp (FiniteContext.by_axm (.tail _ (.tail _ (.tail _ (.tail _ (.head _)))))))
                (FiniteContext.by_axm (.head _))))))

private theorem tha_and_erasure (P Q R S : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P 🡘 R) 🡒 (Q 🡘 S) 🡒 ((P ⋏ Q) 🡘 (R ⋏ S)) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    E_intro
      (CKK_of_C_of_C (C_of_E_mp (FiniteContext.by_axm (.tail _ (.head _)))) (C_of_E_mp (FiniteContext.by_axm (.head _))))
      (CKK_of_C_of_C (C_of_E_mpr (FiniteContext.by_axm (.tail _ (.head _)))) (C_of_E_mpr (FiniteContext.by_axm (.head _))))

private theorem tha_exists_finish (P Q : Propositionᵢ ℒₒᵣ) :
    THA ⊢ (P 🡘 Q) 🡒 (Q ⋎ ∼Q) 🡒 (∼∼P 🡘 Q) := by
  open Entailment in
  exact FiniteContext.deduct' <| FiniteContext.deduct <|
    E_trans (ENN_of_E (ENN_of_E (FiniteContext.by_axm (.tail _ (.head _)))))
      (mdp (FiniteContext.of (tha_dec_dne Q)) (FiniteContext.by_axm (.head _)))

private theorem tha_from_inter {P Q : Propositionᵢ ℒₒᵣ}
    (h : LJ.Derivation.InterDerivation ℒₒᵣ P Q) : THA ⊢ P 🡘 Q :=
  otPure <| positiveAnd (positiveImply (h.1.cast (by simp))) (positiveImply (h.2.cast (by simp)))

/-- Simultaneous decidability, negative-translation erasure, Friedman upward
preservation, and Friedman downward elimination for all native intuitionistic `Boundedᵢ`
formulas in `OpenTextbookHA`. -/
theorem tha_boundedI_properties {ξ : Type*} {n : Nat} {φ : Semiformulaᵢ ℒₒᵣ ξ n}
    (hφ : Boundedᵢ φ) :
    ∀ ω : Rew ℒₒᵣ ξ n Nat 0,
      (OpenTextbookHA ⊢ (ω ▹ φ) ⋎ ∼(ω ▹ φ)) ∧
      (OpenTextbookHA ⊢ (classicalReading (ω ▹ φ))ᴺ 🡘 (ω ▹ φ)) ∧
      (∀ A : Propositionᵢ ℒₒᵣ, OpenTextbookHA ⊢ (ω ▹ φ) 🡒 friedman A (ω ▹ φ)) ∧
      (∀ A : Propositionᵢ ℒₒᵣ, OpenTextbookHA ⊢ friedman A (ω ▹ φ) 🡒 ((ω ▹ φ) ⋎ A)) := by
  open Entailment in
  induction hφ with
  | falsum =>
      intro ω
      simp only [LogicalConnective.HomClass.map_bot, classicalReading, Semiformula.doubleNegation_falsum,
        friedman_falsum]
      refine ⟨otOrRight (otPure (ljId ⊥)), otIffIntro (otPure (ljId ⊥)) (otPure (ljId ⊥)),
        fun A => otPure (ljEfq A), fun A => otPure (ljOr₂ ⊥ A)⟩
  | rel r v =>
      intro ω
      have hdec : THA ⊢ Semiformulaᵢ.rel (L := ℒₒᵣ) r (ω ∘ v) ⋎ ∼Semiformulaᵢ.rel (L := ℒₒᵣ) r (ω ∘ v) := by
        cases r with
        | eq => simpa only [eqForm, ← Matrix.fun_eq_vec_two (ω ∘ v)] using tha_eq_decidable ((ω ∘ v) 0) ((ω ∘ v) 1)
        | lt => simpa only [ltForm, ← Matrix.fun_eq_vec_two (ω ∘ v)] using tha_lt_decidable ((ω ∘ v) 0) ((ω ∘ v) 1)
      have herase : THA ⊢ (classicalReading (ω ▹ Semiformulaᵢ.rel r v))ᴺ 🡘 (ω ▹ Semiformulaᵢ.rel r v) := by
        simpa only [Semiformulaᵢ.rew_rel_eq_comp, classicalReading, Semiformula.doubleNegation_rel] using
          mdp (tha_dec_dne _) hdec
      refine ⟨by simpa only [Semiformulaᵢ.rew_rel_eq_comp] using hdec,
        herase,
        fun A => by simpa only [Semiformulaᵢ.rew_rel_eq_comp, friedman_rel] using (or₁ : THA ⊢ _),
        fun A => by simpa only [Semiformulaᵢ.rew_rel_eq_comp, friedman_rel] using (C_id : THA ⊢ _)⟩
  | and _ _ ih₁ ih₂ =>
      intro ω
      obtain ⟨hd₁, he₁, hup₁, hdn₁⟩ := ih₁ ω
      obtain ⟨hd₂, he₂, hup₂, hdn₂⟩ := ih₂ ω
      refine ⟨mdp (mdp (tha_dec_and _ _) (hd₁ : THA ⊢ _)) (hd₂ : THA ⊢ _),
        by simpa only [LogicalConnective.HomClass.map_and, classicalReading, Semiformula.doubleNegation_and] using
          mdp (mdp (tha_and_erasure _ _ _ _) (he₁ : THA ⊢ _)) (he₂ : THA ⊢ _),
        fun A => CKK_of_C_of_C (hup₁ A : THA ⊢ _) (hup₂ A : THA ⊢ _),
        fun A => C_trans (CKK_of_C_of_C (hdn₁ A : THA ⊢ _) (hdn₂ A : THA ⊢ _)) (tha_or_distrib_and _ _ _)⟩
  | or _ _ ih₁ ih₂ =>
      intro ω
      obtain ⟨hd₁, he₁, hup₁, hdn₁⟩ := ih₁ ω
      obtain ⟨hd₂, he₂, hup₂, hdn₂⟩ := ih₂ ω
      refine ⟨mdp (mdp (tha_dec_or _ _) (hd₁ : THA ⊢ _)) (hd₂ : THA ⊢ _),
        by simpa only [LogicalConnective.HomClass.map_or, classicalReading, Semiformula.doubleNegation_or] using
          mdp (mdp (mdp (mdp (tha_or_erasure _ _ _ _) (hd₁ : THA ⊢ _)) (hd₂ : THA ⊢ _)) (he₁ : THA ⊢ _)) (he₂ : THA ⊢ _),
        fun A => CAA_of_C_of_C (hup₁ A : THA ⊢ _) (hup₂ A : THA ⊢ _),
        fun A => C_trans (CAA_of_C_of_C (hdn₁ A : THA ⊢ _) (hdn₂ A : THA ⊢ _)) (tha_or_distrib_or _ _ _)⟩
  | @imp _ φ₁ φ₂ _ _ ih₁ ih₂ =>
      intro ω
      obtain ⟨hd₁, he₁, hup₁, hdn₁⟩ := ih₁ ω
      obtain ⟨hd₂, he₂, hup₂, hdn₂⟩ := ih₂ ω
      refine ⟨mdp (mdp (tha_dec_imp _ _) (hd₁ : THA ⊢ _)) (hd₂ : THA ⊢ _), ?_, ?_, ?_⟩
      · have hneg1 : THA ⊢ ∼(classicalReading (ω ▹ φ₁))ᴺ 🡘 (∼classicalReading (ω ▹ φ₁))ᴺ :=
          tha_from_inter (LJ.Derivation.negDoubleNegation (classicalReading (ω ▹ φ₁)))
        have hne : THA ⊢ (classicalReading (ω ▹ (φ₁ 🡒 φ₂)))ᴺ 🡘
            ∼(∼∼(classicalReading (ω ▹ φ₁))ᴺ ⋏ ∼(classicalReading (ω ▹ φ₂))ᴺ) := by
          simp only [LogicalConnective.HomClass.map_imply, classicalReading,
            Semiformula.doubleNegation_imply]
          exact ENN_of_E (tha_and_erasure _ _ _ _ ⨀ ENN_of_E (E_symm hneg1) ⨀ E_id)
        exact E_trans hne <| mdp (mdp (mdp (mdp (tha_imp_erasure _ _ _ _) (hd₁ : THA ⊢ _)) (hd₂ : THA ⊢ _))
          (he₁ : THA ⊢ _)) (he₂ : THA ⊢ _)
      · intro A
        have hefq : THA ⊢ A 🡒 friedman A (ω ▹ φ₂) :=
          otPure (positiveImply ((efqFriedman A (ω ▹ φ₂)).cast (by simp)))
        exact FiniteContext.deduct' <| FiniteContext.deduct <|
          of_C_of_C_of_A
            (FiniteContext.deduct <| mdp (FiniteContext.of (hup₂ A : THA ⊢ _))
              (mdp (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.head _))))
            (FiniteContext.deduct <| mdp (FiniteContext.of hefq) (FiniteContext.by_axm (.head _)))
            (mdp (FiniteContext.of (hdn₁ A : THA ⊢ _)) (FiniteContext.by_axm (.head _)))
      · intro A
        exact FiniteContext.deduct' <|
          of_C_of_C_of_A
            (FiniteContext.deduct <| of_C_of_C_of_A
              (FiniteContext.deduct <| A_intro_left <| FiniteContext.deduct <| FiniteContext.by_axm (.tail _ (.head _)))
              (FiniteContext.deduct <| A_intro_right (FiniteContext.by_axm (.head _)))
              (mdp (FiniteContext.of (hdn₂ A : THA ⊢ _))
                (mdp (FiniteContext.by_axm (.tail _ (.head _)))
                  (mdp (FiniteContext.of (hup₁ A : THA ⊢ _)) (FiniteContext.by_axm (.head _))))))
            (FiniteContext.deduct <| A_intro_left <| FiniteContext.deduct <|
              efq ⨀ (N_elim (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))))
            (FiniteContext.of (hd₁ : THA ⊢ _))
  | @ball n φ t _ ih =>
      intro ω
      let P : Semipropositionᵢ ℒₒᵣ 1 := ω.q ▹ φ; let u : SyntacticTerm ℒₒᵣ := ω t
      have hform : ω ▹ (∀¹ (ltForm #0 (Rew.bShift t) 🡒 φ)) = ballᵢ P u := by
        simp [P, u, ballᵢ, Rewriting.app_all, LogicalConnective.HomClass.map_imply]
      rw [hform]
      obtain ⟨hdP, heP, hupP, hdnP⟩ := ih (Rew.free.comp ω.q)
      have hdP' : OpenTextbookHA ⊢ Rewriting.free P ⋎ ∼Rewriting.free P := by
        simpa only [P, TransitiveRewriting.comp_app] using hdP
      have heP' : THA ⊢ Rewriting.free (classicalReading P)ᴺ 🡘 Rewriting.free P := by
        simpa only [P, TransitiveRewriting.comp_app, classicalReading_rew,
          ← Semiformula.rew_doubleNegation] using heP
      have hdec : THA ⊢ ballᵢ P u ⋎ ∼ballᵢ P u :=
        K_left (mdp (tha_bounded_quantifier_decidable P u : THA ⊢ _)
          (OpenTheory.generalize (by simpa using hdP') : THA ⊢ _))
      have herase : THA ⊢ (classicalReading (ballᵢ P u))ᴺ 🡘 ballᵢ P u := by
        have hbody : THA ⊢ Rewriting.free (classicalReading (ltForm #0 (Rew.bShift u) 🡒 P))ᴺ 🡘
            Rewriting.free (ltForm #0 (Rew.bShift u) 🡒 P) := by
          simpa [classicalReading, classicalReading_rew, Semiformula.rew_doubleNegation,
            Semiformula.doubleNegation_imply, Semiformula.doubleNegation_rel,
            Rewriting.free, Rewriting.shift, rew_ltForm] using
            mdp (mdp (mdp (mdp (tha_imp_erasure _ _ _ _) (tha_lt_decidable &0 (Rew.shift u)))
              (hdP' : THA ⊢ _)) E_id) heP'
        simpa [ballᵢ, classicalReading, Semiformula.doubleNegation_all] using
          E_intro (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mp hbody))
            (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mpr hbody))
      refine ⟨hdec, herase, fun A => ?_, fun A => ?_⟩
      · have hefq : THA ⊢ Rewriting.shift A 🡒 friedman (Rewriting.shift A) (Rewriting.free P) :=
          otPure (positiveImply ((efqFriedman (Rewriting.shift A) (Rewriting.free P)).cast (by simp)))
        have hupP' : THA ⊢ Rewriting.free P 🡒 friedman (Rewriting.shift A) (Rewriting.free P) := by
          simpa only [P, TransitiveRewriting.comp_app] using hupP (Rewriting.shift A)
        simpa only [ballᵢ, friedman_all] using OpenTheory.allImp (T := OpenTextbookHA) (by
          rw [friedman_free, LogicalConnective.HomClass.map_imply, friedman_imp, free_lt_bShift, friedman_rel]
          exact FiniteContext.deduct' <| FiniteContext.deduct <| of_C_of_C_of_A
            (FiniteContext.deduct <| mdp (FiniteContext.of hupP')
              (mdp (FiniteContext.by_axm (.tail _ (.tail _ (.head _)))) (FiniteContext.by_axm (.head _))))
            (FiniteContext.deduct <| mdp (FiniteContext.of hefq) (FiniteContext.by_axm (.head _)))
            (FiniteContext.by_axm (.head _)))
      · have hdnP' : THA ⊢ friedman (Rewriting.shift A) (Rewriting.free P) 🡒
            (Rewriting.free P ⋎ Rewriting.shift A) := by
          simpa only [P, TransitiveRewriting.comp_app] using hdnP (Rewriting.shift A)
        have hstep : THA ⊢ Rewriting.free (friedman A (ltForm #0 (Rew.bShift u) 🡒 P)) 🡒
            Rewriting.free (ltForm #0 (Rew.bShift u) 🡒 (P ⋎ (bLift 1 ▹ A))) := by
          rw [friedman_free, LogicalConnective.HomClass.map_imply, LogicalConnective.HomClass.map_imply,
            LogicalConnective.HomClass.map_or, free_lt_bShift,
            rew_bLift1_eq A Rew.free Rew.shift (fun _ => rfl), friedman_imp, friedman_rel]
          exact FiniteContext.deduct' <| FiniteContext.deduct <| mdp (FiniteContext.of hdnP')
            (mdp (FiniteContext.by_axm (.tail _ (.head _))) (A_intro_left (FiniteContext.by_axm (.head _))))
        simpa only [ballᵢ, friedman_all] using
          C_trans (OpenTheory.allImp (T := OpenTextbookHA) hstep : THA ⊢ _) (tha_ball_or_pull P A u : THA ⊢ _)
  | @bex n φ t _ ih =>
      intro ω
      let P : Semipropositionᵢ ℒₒᵣ 1 := ω.q ▹ φ; let u : SyntacticTerm ℒₒᵣ := ω t
      have hform : ω ▹ (∃¹ (ltForm #0 (Rew.bShift t) ⋏ φ)) = bexᵢ P u := by
        simp [P, u, bexᵢ, Rewriting.app_exs, LogicalConnective.HomClass.map_and]
      rw [hform]
      obtain ⟨hdP, heP, hupP, hdnP⟩ := ih (Rew.free.comp ω.q)
      have hdP' : OpenTextbookHA ⊢ Rewriting.free P ⋎ ∼Rewriting.free P := by
        simpa only [P, TransitiveRewriting.comp_app] using hdP
      have heP' : THA ⊢ Rewriting.free (classicalReading P)ᴺ 🡘 Rewriting.free P := by
        simpa only [P, TransitiveRewriting.comp_app, classicalReading_rew,
          ← Semiformula.rew_doubleNegation] using heP
      have hdec : THA ⊢ bexᵢ P u ⋎ ∼bexᵢ P u :=
        K_right (mdp (tha_bounded_quantifier_decidable P u : THA ⊢ _)
          (OpenTheory.generalize (by simpa using hdP') : THA ⊢ _))
      have herase : THA ⊢ (classicalReading (bexᵢ P u))ᴺ 🡘 bexᵢ P u := by
        have hbody : THA ⊢ Rewriting.free (classicalReading (ltForm #0 (Rew.bShift u) ⋏ P))ᴺ 🡘
            Rewriting.free (ltForm #0 (Rew.bShift u) ⋏ P) := by
          simpa [classicalReading, classicalReading_rew, Semiformula.rew_doubleNegation,
            Semiformula.doubleNegation_and, Semiformula.doubleNegation_rel,
            Rewriting.free, Rewriting.shift, rew_ltForm] using
            mdp (mdp (tha_and_erasure _ _ _ _)
              (mdp (tha_dec_dne _) (tha_lt_decidable &0 (Rew.shift u)))) heP'
        have hexEquiv : THA ⊢ (∃¹ (classicalReading (ltForm #0 (Rew.bShift u) ⋏ P))ᴺ) 🡘 bexᵢ P u :=
          E_intro (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mp hbody))
            (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mpr hbody))
        have hneg := tha_from_inter (PNP.NegativeTranslation.negForallNegIffDoubleNegExists
          (classicalReading (ltForm #0 (Rew.bShift u) ⋏ P))ᴺ)
        simpa [bexᵢ, classicalReading, Semiformula.doubleNegation_ex] using
          E_trans hneg (mdp (mdp (tha_exists_finish _ _) hexEquiv) hdec)
      refine ⟨hdec, herase, fun A => ?_, fun A => ?_⟩
      · have hupP' : THA ⊢ Rewriting.free P 🡒 friedman (Rewriting.shift A) (Rewriting.free P) := by
          simpa only [P, TransitiveRewriting.comp_app] using hupP (Rewriting.shift A)
        simpa only [bexᵢ, friedman_exs] using OpenTheory.existsImp (T := OpenTextbookHA) (by
          rw [friedman_free, LogicalConnective.HomClass.map_and, friedman_and, free_lt_bShift, friedman_rel]
          exact CKK_of_C_of_C or₁ hupP')
      · have hdnP' : THA ⊢ friedman (Rewriting.shift A) (Rewriting.free P) 🡒
            (Rewriting.free P ⋎ Rewriting.shift A) := by
          simpa only [P, TransitiveRewriting.comp_app] using hdnP (Rewriting.shift A)
        have hbi : THA ⊢ (ltForm &0 (Rew.shift u) ⋏ Rewriting.free P) 🡒 Rewriting.shift (bexᵢ P u) := by
          simpa [bexᵢ, Rewriting.shift, LogicalConnective.HomClass.map_and, rew_ltForm,
            shift_subst_zero_eq_free] using OpenTheory.existsIntro (T := OpenTextbookHA)
            (ltForm #0 (Rew.bShift (Rew.shift u)) ⋏ Rewriting.shift P) &0
        simpa only [bexᵢ, friedman_exs] using OpenTheory.existsElim (T := OpenTextbookHA) (by
          rw [friedman_free, LogicalConnective.HomClass.map_and, friedman_and, free_lt_bShift,
            friedman_rel, LogicalConnective.HomClass.map_or]
          exact C_trans (C_trans (CKK_of_C_of_C C_id hdnP') (tha_or_distrib_and _ _ _)) (CAA_of_C_left hbi))

private lemma subst0_q_emb_eq :
    ((Rew.subst ![(&0 : SyntacticTerm ℒₒᵣ)]).q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) =
      Rew.free.q.comp Rew.emb := by
  ext i
  · cases i using Fin.cases with
    | zero => simp [Rew.comp_app]
    | succ j => cases j using Fin.cases with | zero => rfl | succ k => exact k.elim0
  · exact Empty.elim i

private lemma tha_friedman_markov_ex {n : Nat} {φ : Semisentenceᵢ ℒₒᵣ (n + 1)} (hφ : Boundedᵢ φ)
    (ω₀ : Rew ℒₒᵣ Empty (n + 1) Nat 1) (hnnA : OpenTextbookHA ⊢ ∼∼(∃¹ (ω₀ ▹ φ))) :
    OpenTextbookHA ⊢ ∃¹ (ω₀ ▹ φ) := by
  open Entailment in
  let φ₀ : Semipropositionᵢ ℒₒᵣ 1 := ω₀ ▹ φ
  let A : Propositionᵢ ℒₒᵣ := ∃¹ φ₀
  have hfrA : THA ⊢ (friedman A A 🡒 A) 🡒 A := by
    simpa only [friedman_neg₀] using friedman_textbookHA hnnA A
  have hAA : THA ⊢ friedman A A 🡒 A := OpenTheory.existsElim (T := OpenTextbookHA) <| by
    have hb : THA ⊢ Rewriting.free (friedman A φ₀) 🡒 (Rewriting.free φ₀ ⋎ Rewriting.shift A) := by
      rw [friedman_free]
      simpa only [φ₀, TransitiveRewriting.comp_app] using
        (tha_boundedI_properties hφ (Rew.free.comp ω₀)).2.2.2 (Rewriting.shift A)
    exact C_trans hb (CA_of_C_of_C (by
      simpa [A, Rewriting.shift] using OpenTheory.existsIntro (T := OpenTextbookHA) (Rewriting.shift φ₀) &0) C_id)
  exact mdp hfrA hAA

/-- Uniform $\Pi_2^0$ Markov's rule on native intuitionistic `Boundedᵢ` predicates
in `TextbookHA` (no `intuitionisticReading` in statement or proof). -/
theorem textbookHA_markov_rule_boundedI_uniform (φ : Semisentenceᵢ ℒₒᵣ 2) (hφ : Boundedᵢ φ) :
    (TextbookHA ⊢ ∀¹ (∼∼(∃¹ φ))) ↔ (TextbookHA ⊢ ∀¹ (∃¹ φ)) := by
  open Entailment in
  constructor
  · intro hnn
    let ω₀ : Rew ℒₒᵣ Empty 2 Nat 1 := Rew.free.q.comp Rew.emb
    have hall : OpenTextbookHA ⊢ ∀¹ (Rewriting.emb (∼∼(∃¹ φ)) : Semipropositionᵢ ℒₒᵣ 1) := by
      simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := OpenTextbookHA) hnn
    have hnnA : OpenTextbookHA ⊢ ∼∼(∃¹ (ω₀ ▹ φ)) := by
      simpa only [ω₀, LogicalConnective.HomClass.map_neg, Rewriting.subst, Rewriting.emb,
        Rewriting.app_exs, ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_emb_eq] using
        OpenTheory.specialize hall (&0)
    have hAeq : (∃¹ (ω₀ ▹ φ) : Propositionᵢ ℒₒᵣ) = Rewriting.free (Rewriting.emb (∃¹ φ)) := by
      simp [ω₀, Rewriting.free, Rewriting.emb, ← TransitiveRewriting.comp_app]
    exact OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize (T := OpenTextbookHA)
        (hAeq ▸ tha_friedman_markov_ex hφ ω₀ hnnA))
  · intro h
    have hall : OpenTextbookHA ⊢ ∀¹ (Rewriting.emb (∃¹ φ) : Semipropositionᵢ ℒₒᵣ 1) := by
      simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := OpenTextbookHA) h
    have ho : THA ⊢ Rewriting.free (Rewriting.emb (∃¹ φ)) := by
      simpa only [Rewriting.subst, Rewriting.free, Rewriting.emb, Rewriting.app_exs,
        ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_emb_eq] using
        OpenTheory.specialize hall (&0)
    exact OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [Rewriting.app_all, Rew.q_emb, LogicalConnective.HomClass.map_neg] using
        OpenTheory.generalize (T := OpenTextbookHA) (mdp dni ho : OpenTextbookHA ⊢ _))

/-- Sentence-level $\Sigma_1^0$ Markov's rule on native intuitionistic `Boundedᵢ`
predicates in `TextbookHA`: `TextbookHA ⊢ ∼∼(∃¹ φ)` iff `TextbookHA ⊢ ∃¹ φ`. -/
theorem textbookHA_markov_rule_boundedI (φ : Semisentenceᵢ ℒₒᵣ 1) (hφ : Boundedᵢ φ) :
    (TextbookHA ⊢ ∼∼(∃¹ φ)) ↔ (TextbookHA ⊢ ∃¹ φ) := by
  open Entailment in
  constructor
  · intro hnn
    have hnnA : OpenTextbookHA ⊢ ∼∼(∃¹ (Rew.emb ▹ φ)) := by
      simpa only [LogicalConnective.HomClass.map_neg, Rewriting.app_exs, Rew.q_emb] using
        OpenTheory.ofTheory (T := OpenTextbookHA) hnn
    exact OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [Rewriting.app_exs, Rew.q_emb] using tha_friedman_markov_ex hφ Rew.emb hnnA)
  · intro h
    exact OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [LogicalConnective.HomClass.map_neg] using
        (mdp dni (OpenTheory.ofTheory (T := OpenTextbookHA) h : THA ⊢ _) : OpenTextbookHA ⊢ _))

/-- Uniform $\Pi_2^0$-conservativity of `Peano` over `TextbookHA` directly for
native intuitionistic `Boundedᵢ` formulas: `Peano ⊢ classicalReading (∀¹ (∃¹ φ))` iff
`TextbookHA ⊢ ∀¹ (∃¹ φ)`. -/
theorem textbookHA_pi2_conservativity_native (φ : Semisentenceᵢ ℒₒᵣ 2) (hφ : Boundedᵢ φ) :
    (Peano ⊢ classicalReading (∀¹ (∃¹ φ))) ↔ (TextbookHA ⊢ ∀¹ (∃¹ φ)) := by
  open Entailment in
  constructor
  · intro hpa
    let ω₀ : Rew ℒₒᵣ Empty 2 Nat 1 := Rew.free.q.comp Rew.emb
    let φ₀ : Semipropositionᵢ ℒₒᵣ 1 := ω₀ ▹ φ
    have hnn_all : THA ⊢ ∀¹ (Rewriting.emb (classicalReading (∃¹ φ))ᴺ : Semipropositionᵢ ℒₒᵣ 1) := by
      simpa only [classicalReading, Semiformula.doubleNegation_all, Rewriting.app_all, Rew.q_emb] using
        OpenTheory.ofTheory (T := OpenTextbookHA) (pa_to_textbookHA hpa)
    have hspec : THA ⊢ (classicalReading (∃¹ φ₀))ᴺ := by
      simpa only [φ₀, ω₀, classicalReading, classicalReading_rew, Semiformula.emb_doubleNegation,
        Semiformula.subst_doubleNegation, Rewriting.subst, Rewriting.app_exs,
        ← TransitiveRewriting.comp_app, Rew.q_emb, subst0_q_emb_eq] using
        OpenTheory.specialize (T := OpenTextbookHA) hnn_all &0
    have hneg_ex : THA ⊢ (classicalReading (∃¹ φ₀))ᴺ 🡒 ∼∼(∃¹ (classicalReading φ₀)ᴺ) := by
      simpa only [classicalReading] using
        otPure (positiveImply ((PNP.NegativeTranslation.negForallNegIffDoubleNegExists
          (classicalReading φ₀)ᴺ).1.cast (by simp) rfl))
    have herase : THA ⊢ Rewriting.free (classicalReading φ₀)ᴺ 🡘 Rewriting.free φ₀ := by
      simpa only [φ₀, TransitiveRewriting.comp_app, classicalReading_rew,
        ← Semiformula.rew_doubleNegation] using
        (tha_boundedI_properties hφ (Rew.free.comp ω₀)).2.1
    have hnn_ex : THA ⊢ ∼∼(∃¹ φ₀) :=
      mdp (C_of_E_mp <| ENN_of_E <| ENN_of_E <|
        E_intro (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mp herase))
          (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mpr herase)))
        (mdp hneg_ex hspec)
    have hnn_cl : TextbookHA ⊢ ∀¹ (∼∼(∃¹ φ)) := OpenTheory.toTheory (T := OpenTextbookHA) (by
      have hAeq : (∼∼(∃¹ φ₀) : Propositionᵢ ℒₒᵣ) = Rewriting.free (Rewriting.emb (∼∼(∃¹ φ))) := by
        simp [φ₀, ω₀, Rewriting.free, Rewriting.emb, ← TransitiveRewriting.comp_app]
      simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.generalize (T := OpenTextbookHA) (hAeq ▸ hnn_ex))
    exact (textbookHA_markov_rule_boundedI_uniform φ hφ).mp hnn_cl
  · intro htha
    exact textbookHA_to_pa htha

private lemma intuitionisticReading_open_boundedI {ξ : Type*} {n : Nat}
    {A : Semiformula ℒₒᵣ ξ n} (hA : A.Open) : Boundedᵢ (intuitionisticReading A) := by
  induction A using Semiformula.rec' with
  | hrel r v => exact .rel r v
  | hnrel r v => exact .imp (.rel r v) .falsum
  | hverum => exact .imp .falsum .falsum
  | hfalsum => exact .falsum
  | hand A₁ A₂ ih₁ ih₂ =>
      have h' : A₁.Open ∧ A₂.Open := by simpa using hA
      exact .and (ih₁ h'.1) (ih₂ h'.2)
  | hor A₁ A₂ ih₁ ih₂ =>
      have h' : A₁.Open ∧ A₂.Open := by simpa using hA
      exact .or (ih₁ h'.1) (ih₂ h'.2)
  | hall => simp at hA
  | hexs => simp at hA

/-- Every classical `Bounded` formula admits an `OpenTextbookHA`-equivalent native intuitionistic
`Boundedᵢ` formula (replacing NNF bounded universal guards `∼(#0 < t) ⋎ A` with genuine
implications `#0 < t 🡒 A`). -/
theorem exists_boundedI_of_bounded {ξ : Type*} {n : Nat} {A : Semiformula ℒₒᵣ ξ n} (hA : Bounded A) :
    ∃ φ : Semiformulaᵢ ℒₒᵣ ξ n, Boundedᵢ φ ∧
      ∀ ω : Rew ℒₒᵣ ξ n Nat 0, THA ⊢ (ω ▹ φ) 🡘 intuitionisticReading (ω ▹ A) := by
  open Entailment in
  induction hA with
  | matrix h =>
      refine ⟨intuitionisticReading _, intuitionisticReading_open_boundedI h, fun ω => ?_⟩
      rw [← PNP.ReadingTranslation.reading_rew]
      exact E_id
  | and _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨φ₁, h₁, he₁⟩
      rcases ih₂ with ⟨φ₂, h₂, he₂⟩
      refine ⟨φ₁ ⋏ φ₂, .and h₁ h₂, fun ω => ?_⟩
      exact tha_and_erasure _ _ _ _ ⨀ he₁ ω ⨀ he₂ ω
  | or _ _ ih₁ ih₂ =>
      rcases ih₁ with ⟨φ₁, h₁, he₁⟩
      rcases ih₂ with ⟨φ₂, h₂, he₂⟩
      refine ⟨φ₁ ⋎ φ₂, .or h₁ h₂, fun ω => ?_⟩
      exact E_intro (CAA_of_C_of_C (C_of_E_mp (he₁ ω)) (C_of_E_mp (he₂ ω)))
        (CAA_of_C_of_C (C_of_E_mpr (he₁ ω)) (C_of_E_mpr (he₂ ω)))
  | @ball n A t _ ih =>
      rcases ih with ⟨φ, hφ, he⟩
      refine ⟨∀¹ (ltForm #0 (Rew.bShift t) 🡒 φ), .ball hφ, fun ω => ?_⟩
      have hi : THA ⊢ Rewriting.free (ω.q ▹ φ) 🡘 Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app, ← PNP.ReadingTranslation.reading_rew] using he (Rew.free.comp ω.q)
      have hguard : THA ⊢ (ltForm &0 (Rew.shift (ω t)) 🡒 Rewriting.free (ω.q ▹ φ)) 🡘
          (∼ltForm &0 (Rew.shift (ω t)) ⋎ Rewriting.free (intuitionisticReading (ω.q ▹ A))) :=
        E_intro
          (C_trans (FiniteContext.deduct' <| FiniteContext.deduct <| mdp (FiniteContext.of (C_of_E_mp hi))
            (mdp (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _))))
            (mdp (otDecImpToOrNeg _ _) (tha_lt_decidable &0 (Rew.shift (ω t)))))
          (C_trans (otOrNegToImp _ _) (FiniteContext.deduct' <| FiniteContext.deduct <|
            mdp (FiniteContext.of (C_of_E_mpr hi))
              (mdp (FiniteContext.by_axm (.tail _ (.head _))) (FiniteContext.by_axm (.head _)))))
      simpa [Semiformula.ballLT, Semiformula.ball_eq, Semiformula.imp_eq, intuitionisticReading,
        Semiformula.Operator.lt_def, ltForm, op_lt_eq, Rewriting.app_all,
        LogicalConnective.HomClass.map_imply, rew_q_bShift] using
        E_intro (OpenTheory.allImp (T := OpenTextbookHA) (by
            simpa [Rewriting.free, Rewriting.shift, rew_ltForm] using (C_of_E_mp hguard : OpenTextbookHA ⊢ _)))
          (OpenTheory.allImp (T := OpenTextbookHA) (by
            simpa [Rewriting.free, Rewriting.shift, rew_ltForm] using (C_of_E_mpr hguard : OpenTextbookHA ⊢ _)))
  | @bex n A t _ ih =>
      rcases ih with ⟨φ, hφ, he⟩
      refine ⟨∃¹ (ltForm #0 (Rew.bShift t) ⋏ φ), .bex hφ, fun ω => ?_⟩
      have hi : THA ⊢ Rewriting.free (ω.q ▹ φ) 🡘 Rewriting.free (intuitionisticReading (ω.q ▹ A)) := by
        simpa only [TransitiveRewriting.comp_app, ← PNP.ReadingTranslation.reading_rew] using he (Rew.free.comp ω.q)
      have hstep : THA ⊢ Rewriting.free (ltForm #0 (Rew.bShift (ω t)) ⋏ (ω.q ▹ φ)) 🡘
          Rewriting.free (ltForm #0 (Rew.bShift (ω t)) ⋏ intuitionisticReading (ω.q ▹ A)) := by
        rw [LogicalConnective.HomClass.map_and, LogicalConnective.HomClass.map_and, free_lt_bShift]
        exact tha_and_erasure _ _ _ _ ⨀ E_id ⨀ hi
      simpa [Semiformula.bexsLT, bexs, intuitionisticReading, Semiformula.Operator.lt_def,
        ltForm, op_lt_eq, Rewriting.app_exs, LogicalConnective.HomClass.map_and, rew_q_bShift] using
        E_intro (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mp hstep))
          (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mpr hstep))

private lemma tha_pi2_ex_equiv {R : ArithmeticSemisentence 2} {φ : Semisentenceᵢ ℒₒᵣ 2}
    (heq : ∀ ω : Rew ℒₒᵣ Empty 2 Nat 0, THA ⊢ (ω ▹ φ) 🡘 intuitionisticReading (ω ▹ R)) :
    THA ⊢ Rewriting.free (Rewriting.emb (∃¹ φ)) 🡘
      Rewriting.free (Rewriting.emb (∃¹ intuitionisticReading R)) := by
  open Entailment in
  have hbody : THA ⊢ Rewriting.free ((Rew.free.q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) ▹ φ) 🡘
      Rewriting.free ((Rew.free.q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) ▹ intuitionisticReading R) := by
    simpa only [TransitiveRewriting.comp_app, ← PNP.ReadingTranslation.reading_rew] using
      heq (Rew.free.comp (Rew.free.q.comp Rew.emb))
  have h1 : THA ⊢ (∃¹ ((Rew.free.q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) ▹ φ)) 🡘
      (∃¹ ((Rew.free.q.comp Rew.emb : Rew ℒₒᵣ Empty 2 Nat 1) ▹ intuitionisticReading R)) :=
    E_intro (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mp hbody))
      (OpenTheory.existsImp (T := OpenTextbookHA) (C_of_E_mpr hbody))
  simpa only [Rewriting.free, Rewriting.emb, Rewriting.app_exs, ← TransitiveRewriting.comp_app, Rew.q_emb] using h1

private lemma tha_iff_of_sentence_equiv {A B : Sentenceᵢ ℒₒᵣ} (hEq : TextbookHA ⊢ A 🡘 B) :
    (TextbookHA ⊢ A) ↔ (TextbookHA ⊢ B) := by
  open Entailment in
  have hE : THA ⊢ Rewriting.emb A 🡘 Rewriting.emb B := by
    have h0 : THA ⊢ Rewriting.emb (A 🡘 B) := OpenTheory.ofTheory (T := OpenTextbookHA) hEq
    simpa only [LogicalConnective.HomClass.map_iff] using h0
  exact ⟨fun h => OpenTheory.toTheory (T := OpenTextbookHA)
      (mdp (C_of_E_mp hE) (OpenTheory.ofTheory (T := OpenTextbookHA) h : THA ⊢ _)),
    fun h => OpenTheory.toTheory (T := OpenTextbookHA)
      (mdp (C_of_E_mpr hE) (OpenTheory.ofTheory (T := OpenTextbookHA) h : THA ⊢ _))⟩

private lemma tha_pi2_all_equiv {R : ArithmeticSemisentence 2} {φ : Semisentenceᵢ ℒₒᵣ 2}
    (heq : ∀ ω : Rew ℒₒᵣ Empty 2 Nat 0, THA ⊢ (ω ▹ φ) 🡘 intuitionisticReading (ω ▹ R)) :
    (TextbookHA ⊢ (∀¹ (∃¹ φ)) 🡘 (∀¹ (∃¹ intuitionisticReading R))) ∧
    (TextbookHA ⊢ (∀¹ (∼∼(∃¹ φ))) 🡘 (∀¹ (∼∼(∃¹ intuitionisticReading R)))) := by
  open Entailment in
  have heq_ex := tha_pi2_ex_equiv heq
  have hnn := ENN_of_E (ENN_of_E heq_ex)
  exact ⟨OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [LogicalConnective.HomClass.map_iff, Rewriting.app_all, Rew.q_emb] using
        E_intro (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mp heq_ex))
          (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mpr heq_ex))),
    OpenTheory.toTheory (T := OpenTextbookHA) (by
      simpa only [LogicalConnective.HomClass.map_iff, LogicalConnective.HomClass.map_neg,
        Rewriting.app_all, Rew.q_emb] using
        E_intro (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mp hnn))
          (OpenTheory.allImp (T := OpenTextbookHA) (C_of_E_mpr hnn)))⟩

/-- Uniform $\Pi_2^0$ Markov's rule on `TextbookHA` for classical `Bounded`
($\Delta_0$) predicates. -/
theorem textbookHA_pi2_markov_rule (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (TextbookHA ⊢ ∀¹ (∼∼(∃¹ intuitionisticReading R))) ↔
    (TextbookHA ⊢ ∀¹ (∃¹ intuitionisticReading R)) := by
  rcases exists_boundedI_of_bounded hR with ⟨φ, hφ, heq⟩
  obtain ⟨hEqAll, hEqNN⟩ := tha_pi2_all_equiv heq
  exact (tha_iff_of_sentence_equiv hEqNN).symm.trans
    ((textbookHA_markov_rule_boundedI_uniform φ hφ).trans (tha_iff_of_sentence_equiv hEqAll))

/-- Uniform Friedman–Dragalin $\Pi_2^0$-conservativity of `Peano` over
`TextbookHA`: for every `Bounded` ($\Delta_0$) formula `R : ArithmeticSemisentence 2`,
`Peano ⊢ ∀¹ (∃¹ R)` iff `TextbookHA ⊢ ∀¹ (∃¹ intuitionisticReading R)`. -/
theorem textbookHA_pi2_conservativity (R : ArithmeticSemisentence 2) (hR : Bounded R) :
    (Peano ⊢ ∀¹ (∃¹ R)) ↔ (TextbookHA ⊢ ∀¹ (∃¹ intuitionisticReading R)) := by
  open Entailment in
  rcases exists_boundedI_of_bounded hR with ⟨φ, hφ, heq⟩
  obtain ⟨hEqAll, _⟩ := tha_pi2_all_equiv heq
  have hEqPA : Peano ⊢ classicalReading (∀¹ (∃¹ φ)) 🡘
      classicalReading (∀¹ (∃¹ intuitionisticReading R)) := by
    have hpa := textbookHA_to_pa hEqAll
    simpa only [LogicalConnective.iff, classicalReading] using hpa
  have hiffPA : (Peano ⊢ ∀¹ (∃¹ R)) ↔ (Peano ⊢ classicalReading (∀¹ (∃¹ φ))) :=
    (classical_reading_iff Peano (∀¹ (∃¹ R))).symm.trans
      ⟨fun h => mdp (C_of_E_mpr hEqPA) h, fun h => mdp (C_of_E_mp hEqPA) h⟩
  exact hiffPA.trans
    ((textbookHA_pi2_conservativity_native φ hφ).trans (tha_iff_of_sentence_equiv hEqAll))

/-- Markov's rule and uniform $\Pi_2^0$-conservativity for any primitive-recursive predicate
`rBool : Nat → Nat → Bool` represented by a `Bounded` ($\Delta_0$) arithmetic formula `R`:
`TextbookHA` proves `∀¹ (∼∼∃¹ Rᵢ)` iff it proves `∀¹ (∃¹ Rᵢ)`, iff `Peano ⊢ ∀¹ (∃¹ R)`,
in which case unbounded recursive witness search `pi2WitnessSearch rBool` is total and
produces `TextbookHA`-provable witnesses. -/
theorem textbookHA_primrec_markov_and_conservativity
    (R : ArithmeticSemisentence 2) (hR : Bounded R)
    (rBool : Nat → Nat → Bool)
    (hrep : ∀ n c : Nat, rBool n c = true ↔ R.Evalb (M := Nat) ![c, n]) :
    ((TextbookHA ⊢ ∀¹ (∼∼(∃¹ intuitionisticReading R))) ↔
      (TextbookHA ⊢ ∀¹ (∃¹ intuitionisticReading R))) ∧
    ((Peano ⊢ ∀¹ (∃¹ R)) ↔ (TextbookHA ⊢ ∀¹ (∃¹ intuitionisticReading R))) ∧
    ((TextbookHA ⊢ ∀¹ (∼∼(∃¹ intuitionisticReading R))) →
      ∀ n : Nat, (pi2WitnessSearch rBool n).Dom ∧
        ∀ c : Nat, c ∈ pi2WitnessSearch rBool n →
          rBool n c = true ∧
          (TextbookHA ⊢ intuitionisticReading (R/[(↑c : ClosedTerm ℒₒᵣ), (↑n : ClosedTerm ℒₒᵣ)]))) := by
  have hm := textbookHA_pi2_markov_rule R hR
  have hc := textbookHA_pi2_conservativity R hR
  refine ⟨hm, hc, fun hnn n => ?_⟩
  have hpa : Peano ⊢ ∀¹ (∃¹ R) := hc.mpr (hm.mp hnn)
  obtain ⟨hdom, hspec⟩ := pi2WitnessSearch_total_of_pa R hR rBool hrep hpa n
  exact ⟨hdom, fun c hmem =>
    let ⟨htrue, _, _, hhey⟩ := hspec c hmem
    ⟨htrue, (textbookHA_iff_heyting _).mpr hhey⟩⟩

end FriedmanAndConservativity

/-! ## 5. Kleene/Aczel Slash, Disjunction Property, and Numerical Existence -/

section SlashRealizability

private lemma numeral_zero_eq : ((↑(0 : Nat) : SyntacticTerm ℒₒᵣ)) = ‘0’ := rfl
private lemma numeral_one_eq : ((↑(1 : Nat) : SyntacticTerm ℒₒᵣ)) = ‘1’ := rfl
private lemma numeral_add_two_eq (n : Nat) :
    ((↑(n + 2) : SyntacticTerm ℒₒᵣ)) = ‘!!(↑(n + 1) : SyntacticTerm ℒₒᵣ) + 1’ := by
  change (Semiterm.Operator.numeral ℒₒᵣ (n + 2)).operator ![] = _
  rw [Semiterm.Operator.numeral_add_two]
  simp only [Semiterm.Operator.operator_comp]
  exact congrArg (Semiterm.Operator.Add.add.operator) (fin2_vec_eq rfl rfl)

private theorem tha_eq_tr {r s t : SyntacticTerm ℒₒᵣ}
    (h1 : OpenTextbookHA ⊢ eqForm r s) (h2 : OpenTextbookHA ⊢ eqForm s t) :
    OpenTextbookHA ⊢ eqForm r t :=
  otMp (otMp (tha_eq_trans r s t) h1) h2

private theorem tha_numeral_succ (n : Nat) :
    OpenTextbookHA ⊢ eqForm ‘!!(↑n : SyntacticTerm ℒₒᵣ) + 1’ (↑(n + 1) : SyntacticTerm ℒₒᵣ) := by
  cases n with
  | zero =>
      rw [numeral_zero_eq, numeral_one_eq]
      exact tha_eq_tr (tha_add_comm ‘0’ ‘1’) (tha_add_zero ‘1’)
  | succ k =>
      rw [numeral_add_two_eq]
      exact tha_eq_refl _

/-- Numeral addition evaluation in `OpenTextbookHA`. -/
theorem tha_numeral_add (m n : Nat) :
    OpenTextbookHA ⊢ eqForm ‘!!(↑m : SyntacticTerm ℒₒᵣ) + !!(↑n : SyntacticTerm ℒₒᵣ)’
      (↑(m + n) : SyntacticTerm ℒₒᵣ) := by
  induction n with
  | zero => simpa [numeral_zero_eq] using tha_add_zero (↑m : SyntacticTerm ℒₒᵣ)
  | succ k ih =>
      refine tha_eq_tr (otMp (otMp (tha_add_congr _ _ _ _) (tha_eq_refl _))
          (otMp (tha_eq_symm _ _) (tha_numeral_succ k))) ?_
      refine tha_eq_tr (otMp (tha_eq_symm _ _) (tha_add_assoc (↑m) (↑k) ‘1’)) ?_
      exact tha_eq_tr (otMp (otMp (tha_add_congr _ _ _ _) ih) (tha_eq_refl ‘1’)) (tha_numeral_succ (m + k))

/-- Numeral multiplication evaluation in `OpenTextbookHA`. -/
theorem tha_numeral_mul (m n : Nat) :
    OpenTextbookHA ⊢ eqForm ‘!!(↑m : SyntacticTerm ℒₒᵣ) * !!(↑n : SyntacticTerm ℒₒᵣ)’
      (↑(m * n) : SyntacticTerm ℒₒᵣ) := by
  induction n with
  | zero => simpa [numeral_zero_eq] using tha_mul_zero (↑m : SyntacticTerm ℒₒᵣ)
  | succ k ih =>
      refine tha_eq_tr (otMp (otMp (tha_mul_congr _ _ _ _) (tha_eq_refl _))
          (otMp (tha_eq_symm _ _) (tha_numeral_succ k))) ?_
      refine tha_eq_tr (tha_distr (↑m : SyntacticTerm ℒₒᵣ) (↑k : SyntacticTerm ℒₒᵣ) ‘1’) ?_
      simpa [Nat.mul_succ] using tha_eq_tr
        (otMp (otMp (tha_add_congr _ _ _ _) ih) (tha_mul_one (↑m))) (tha_numeral_add (m * k) m)

private lemma emb_comp_vec2 (v : Fin 2 → ClosedTerm ℒₒᵣ) :
    ((Rew.emb : Rew ℒₒᵣ Empty 0 Nat 0) ∘ v) = ![Rew.emb (v 0), Rew.emb (v 1)] :=
  Matrix.fun_eq_vec_two _

/-- Every closed `ℒₒᵣ` term is provably equal in `OpenTextbookHA` to its standard numeral. -/
theorem tha_closedTerm_eq_numeral (t : ClosedTerm ℒₒᵣ) :
    OpenTextbookHA ⊢ eqForm (Rew.emb t) (↑(closedEval t) : SyntacticTerm ℒₒᵣ) := by
  induction t with
  | bvar i => exact i.elim0
  | fvar i => exact i.elim
  | @func k f v ih =>
      cases f with
      | zero =>
          change OpenTextbookHA ⊢ eqForm (Rew.emb (Semiterm.func Language.ORing.Func.zero v)) ‘0’
          simpa [Rew.func, Matrix.empty_eq, zero_func_eq] using tha_eq_refl ‘0’
      | one =>
          change OpenTextbookHA ⊢ eqForm (Rew.emb (Semiterm.func Language.ORing.Func.one v)) ‘1’
          simpa [Rew.func, Matrix.empty_eq, one_func_eq] using tha_eq_refl ‘1’
      | add =>
          rw [Rew.func, emb_comp_vec2]
          exact tha_eq_tr (otMp (otMp (tha_add_congr _ _ _ _) (ih 0)) (ih 1))
            (tha_numeral_add (closedEval (v 0)) (closedEval (v 1)))
      | mul =>
          rw [Rew.func, emb_comp_vec2]
          exact tha_eq_tr (otMp (otMp (tha_mul_congr _ _ _ _) (ih 0)) (ih 1))
            (tha_numeral_mul (closedEval (v 0)) (closedEval (v 1)))

/-- Numeral strict-order completeness in `OpenTextbookHA`. -/
theorem tha_numeral_lt_of_lt {m n : Nat} (h : m < n) :
    OpenTextbookHA ⊢ ltForm (↑m : SyntacticTerm ℒₒᵣ) (↑n : SyntacticTerm ℒₒᵣ) := by
  induction n with
  | zero => omega
  | succ k ih =>
      have hstep : OpenTextbookHA ⊢ ltForm (↑k : SyntacticTerm ℒₒᵣ) (↑(k + 1) : SyntacticTerm ℒₒᵣ) :=
        otMp (otMp (otMp (tha_lt_congr _ _ _ _) (tha_eq_refl _)) (tha_numeral_succ k))
          (tha_lt_succ_self (↑k : SyntacticTerm ℒₒᵣ))
      rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
      · exact otMp (tha_lt_trans _ _ _) (Entailment.K_intro (ih hlt) hstep)
      · exact hstep

/-- Atomic completeness of `TextbookHA` for true closed `ℒₒᵣ` atoms. -/
theorem tha_atom_of_nat_truth {k : Nat} {r : (ℒₒᵣ).Rel k} {ts : Fin k → ClosedTerm ℒₒᵣ}
    (ht : Truth (V := Nat) ![] Empty.elim (.rel r ts)) : TextbookHA ⊢ .rel r ts := by
  apply OpenTheory.toTheory (T := OpenTextbookHA)
  cases r with
  | eq =>
      have hv : closedEval (ts 0) = closedEval (ts 1) := ht
      have h1 := tha_closedTerm_eq_numeral (ts 0); rw [hv] at h1
      simpa [eqForm, Semiformulaᵢ.rew_rel_eq_comp, emb_comp_vec2] using
        tha_eq_tr h1 (otMp (tha_eq_symm _ _) (tha_closedTerm_eq_numeral (ts 1)))
  | lt =>
      have hv : closedEval (ts 0) < closedEval (ts 1) := ht
      simpa [ltForm, Semiformulaᵢ.rew_rel_eq_comp, emb_comp_vec2] using
        otMp (otMp (otMp (tha_lt_congr _ _ _ _)
          (otMp (tha_eq_symm _ _) (tha_closedTerm_eq_numeral (ts 0))))
          (otMp (tha_eq_symm _ _) (tha_closedTerm_eq_numeral (ts 1)))) (tha_numeral_lt_of_lt hv)

/-- Negated-atomic completeness of `TextbookHA` for false closed `ℒₒᵣ` atoms. -/
theorem tha_neg_atom_of_nat_false {k : Nat} {r : (ℒₒᵣ).Rel k} {ts : Fin k → ClosedTerm ℒₒᵣ}
    (hf : ¬ Truth (V := Nat) ![] Empty.elim (.rel r ts)) : TextbookHA ⊢ ∼(.rel r ts) := by
  open Entailment in
  apply OpenTheory.toTheory (T := OpenTextbookHA)
  cases r with
  | eq =>
      have hne : closedEval (ts 0) ≠ closedEval (ts 1) := hf
      have hgoal : THA ⊢ ∼eqForm (Rew.emb (ts 0)) (Rew.emb (ts 1)) := by
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · exact mdp (tha_ne_of_lt _ _) (by
            simpa [ltForm, rew_rel2] using OpenTheory.ofTheory (T := OpenTextbookHA)
              (tha_atom_of_nat_truth (r := Language.ORing.Rel.lt) (ts := ![ts 0, ts 1]) hlt))
        · exact otMp (otContrapose (tha_eq_symm _ _)) (mdp (tha_ne_of_lt _ _) (by
            simpa [ltForm, rew_rel2] using OpenTheory.ofTheory (T := OpenTextbookHA)
              (tha_atom_of_nat_truth (r := Language.ORing.Rel.lt) (ts := ![ts 1, ts 0]) hgt)))
      simpa [eqForm, LogicalConnective.HomClass.map_neg, Semiformulaᵢ.rew_rel_eq_comp, emb_comp_vec2] using hgoal
  | lt =>
      have hnl : ¬ closedEval (ts 0) < closedEval (ts 1) := hf
      have hgoal : THA ⊢ ∼ltForm (Rew.emb (ts 0)) (Rew.emb (ts 1)) := by
        rcases Nat.eq_or_lt_of_le (Nat.not_lt.mp hnl) with heq | hgt
        · have h' : THA ⊢ eqForm (Rew.emb (ts 0)) (Rew.emb (ts 1)) := by
            simpa [eqForm, rew_rel2] using OpenTheory.ofTheory (T := OpenTextbookHA)
              (tha_atom_of_nat_truth (r := Language.ORing.Rel.eq) (ts := ![ts 0, ts 1]) heq.symm)
          exact FiniteContext.deduct' <| N_elim (FiniteContext.of (tha_lt_irrefl (Rew.emb (ts 0)))) <|
            mdp (mdp (mdp (FiniteContext.of (tha_lt_congr _ _ _ _)) (FiniteContext.of (tha_eq_refl _)))
              (FiniteContext.of (mdp (tha_eq_symm _ _) h'))) FiniteContext.id
        · have h' : THA ⊢ ltForm (Rew.emb (ts 1)) (Rew.emb (ts 0)) := by
            simpa [ltForm, rew_rel2] using OpenTheory.ofTheory (T := OpenTextbookHA)
              (tha_atom_of_nat_truth (r := Language.ORing.Rel.lt) (ts := ![ts 1, ts 0]) hgt)
          exact FiniteContext.deduct' <| N_elim (FiniteContext.of (tha_lt_irrefl (Rew.emb (ts 1)))) <|
            mdp (FiniteContext.of (tha_lt_trans _ _ _)) (K_intro (FiniteContext.of h') FiniteContext.id)
      simpa [ltForm, LogicalConnective.HomClass.map_neg, Semiformulaᵢ.rew_rel_eq_comp, emb_comp_vec2] using hgoal

private lemma emb_substs_eq_tha {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k) (u : Fin k → ClosedTerm ℒₒᵣ) :
    (Rew.embSubsts (fun i => (Rew.emb (u i) : SyntacticTerm ℒₒᵣ))) ▹ B = Rewriting.emb (B ⇜ u) := by
  unfold Rewriting.emb Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  exact Rewriting.smul_ext' (by ext x; simp [Rew.comp_app]; exact Empty.elim x)

/-- Provability equivalence under value-preserving closed-term substitutions in `TextbookHA`. -/
theorem tha_substs_iff {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (u v : Fin k → ClosedTerm ℒₒᵣ) (huv : ∀ i, closedEval (u i) = closedEval (v i)) :
    (TextbookHA ⊢ B ⇜ u) ↔ (TextbookHA ⊢ B ⇜ v) := by
  open Entailment in
  let σ : Rew ℒₒᵣ Empty k Nat 0 := Rew.embSubsts fun i => Rew.emb (u i)
  let τ : Rew ℒₒᵣ Empty k Nat 0 := Rew.embSubsts fun i => Rew.emb (v i)
  have ht : THA ⊢ (⊤ : Propositionᵢ ℒₒᵣ) 🡒 ((σ ▹ B) 🡘 (τ ▹ B)) := by
    apply tha_formula_transport B σ τ ⊤
    · intro i
      have h1 := tha_closedTerm_eq_numeral (u i)
      have h2 := otMp (tha_eq_symm _ _) (tha_closedTerm_eq_numeral (v i))
      rw [huv i] at h1
      exact otWeaken (otMp (otMp (tha_eq_trans _ _ _) h1) h2)
    · exact fun i => i.elim
  have hiff : THA ⊢ Rewriting.emb (B ⇜ u) 🡘 Rewriting.emb (B ⇜ v) := by
    have h0 := mdp ht verum
    rwa [emb_substs_eq_tha B u, emb_substs_eq_tha B v] at h0
  exact ⟨fun h => OpenTheory.toTheory (T := OpenTextbookHA)
      (mdp (C_of_E_mp hiff) (OpenTheory.ofTheory (T := OpenTextbookHA) h)),
    fun h => OpenTheory.toTheory (T := OpenTextbookHA)
      (mdp (C_of_E_mpr hiff) (OpenTheory.ofTheory (T := OpenTextbookHA) h))⟩

/-- Choice-free direct truth of a closed `ℒₒᵣ` atomic relation in `Nat` (without
invoking `Semiformula.Eval`). -/
def natRelTruth {k : Nat} : (ℒₒᵣ).Rel k → (Fin k → ClosedTerm ℒₒᵣ) → Prop
  | .eq, ts => closedEval (ts 0) = closedEval (ts 1)
  | .lt, ts => closedEval (ts 0) < closedEval (ts 1)

private lemma natRelTruth_iff_truth {k : Nat} (r : (ℒₒᵣ).Rel k) (ts : Fin k → ClosedTerm ℒₒᵣ) :
    natRelTruth r ts ↔ Truth (V := Nat) ![] Empty.elim (.rel r ts) := by
  cases r <;> rfl

/-- Kleene/Aczel slash realizability defined directly over `TextbookHA` on closed
intuitionistic arithmetic sentences `Sentenceᵢ ℒₒᵣ` (strictly choice-free `[propext, Quot.sound]`). -/
def SlashTHA : Sentenceᵢ ℒₒᵣ → Prop
  | .falsum => False
  | .rel r ts => natRelTruth r ts
  | .and A B => ((TextbookHA ⊢ A) ∧ SlashTHA A) ∧ ((TextbookHA ⊢ B) ∧ SlashTHA B)
  | .or A B => ((TextbookHA ⊢ A) ∧ SlashTHA A) ∨ ((TextbookHA ⊢ B) ∧ SlashTHA B)
  | .imp A B => ((TextbookHA ⊢ A) ∧ SlashTHA A) → ((TextbookHA ⊢ B) ∧ SlashTHA B)
  | .all A => ∀ n : Nat, (TextbookHA ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)]) ∧ SlashTHA (A/[(↑n : ClosedTerm ℒₒᵣ)])
  | .exs A => ∃ n : Nat, (TextbookHA ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)]) ∧ SlashTHA (A/[(↑n : ClosedTerm ℒₒᵣ)])
termination_by A => A.complexity
decreasing_by
  all_goals
    simp only [Semiformulaᵢ.complexity_and', Semiformulaᵢ.complexity_or', Semiformulaᵢ.complexity_imp',
      Semiformulaᵢ.complexity_all', Semiformulaᵢ.complexity_exs', Rewriting.subst, Semiformulaᵢ.complexity_rew]
    omega

/-- Glued realizability combining `TextbookHA` provability with `SlashTHA`
(strictly choice-free `[propext, Quot.sound]`). -/
def GlueTHA (A : Sentenceᵢ ℒₒᵣ) : Prop := (TextbookHA ⊢ A) ∧ SlashTHA A

private lemma slashTHA_falsum : SlashTHA (⊥ : Sentenceᵢ ℒₒᵣ) ↔ False := by conv_lhs => unfold SlashTHA
private lemma slashTHA_rel {k : Nat} (r : (ℒₒᵣ).Rel k) (ts : Fin k → ClosedTerm ℒₒᵣ) :
    SlashTHA (.rel r ts) ↔ natRelTruth r ts := by conv_lhs => unfold SlashTHA
private lemma slashTHA_and (A B : Sentenceᵢ ℒₒᵣ) : SlashTHA (A ⋏ B) ↔ GlueTHA A ∧ GlueTHA B := by
  (conv_lhs => unfold SlashTHA); rfl
private lemma slashTHA_or (A B : Sentenceᵢ ℒₒᵣ) : SlashTHA (A ⋎ B) ↔ GlueTHA A ∨ GlueTHA B := by
  (conv_lhs => unfold SlashTHA); rfl
private lemma slashTHA_imp (A B : Sentenceᵢ ℒₒᵣ) : SlashTHA (A 🡒 B) ↔ (GlueTHA A → GlueTHA B) := by
  (conv_lhs => unfold SlashTHA); rfl
private lemma slashTHA_all (A : Semisentenceᵢ ℒₒᵣ 1) :
    SlashTHA (∀¹ A) ↔ ∀ n : Nat, GlueTHA (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  (conv_lhs => unfold SlashTHA); rfl
private lemma slashTHA_exs (A : Semisentenceᵢ ℒₒᵣ 1) :
    SlashTHA (∃¹ A) ↔ ∃ n : Nat, GlueTHA (A/[(↑n : ClosedTerm ℒₒᵣ)]) := by
  (conv_lhs => unfold SlashTHA); rfl

private lemma subst_q_closed_tha {k : Nat} (B : Semisentenceᵢ ℒₒᵣ (k + 1))
    (u : Fin k → ClosedTerm ℒₒᵣ) (t : ClosedTerm ℒₒᵣ) :
    (((Rew.subst u).q ▹ B)/[t]) = B ⇜ (t :> u) := by
  unfold Rewriting.subst; rw [← TransitiveRewriting.comp_app]
  exact Rewriting.smul_ext' (by ext x; (cases x using Fin.cases <;> simp [Rew.comp_app]); exact Empty.elim x)

private theorem slashTHA_substs_congr {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k) :
    ∀ (u v : Fin k → ClosedTerm ℒₒᵣ),
      (∀ i, closedEval (u i) = closedEval (v i)) → (SlashTHA (B ⇜ u) ↔ SlashTHA (B ⇜ v)) := by
  induction B using Semiformulaᵢ.rec' with
  | hFalsum => intro _ _ _; rfl
  | hRel r ts =>
      intro u v huv
      have hv : (fun j => (u j).val (M := Nat) ![] Empty.elim) =
          fun j => (v j).val (M := Nat) ![] Empty.elim := funext huv
      simp only [Rewriting.subst, Semiformulaᵢ.rew_rel, slashTHA_rel, natRelTruth_iff_truth]
      rw [← Semiformulaᵢ.rew_rel, ← Rewriting.subst, ← Semiformulaᵢ.rew_rel,
        ← Rewriting.subst, truth_substs, truth_substs, hv]
  | hAnd B₁ B₂ ih₁ ih₂ =>
      intro u v huv
      simp only [LogicalConnective.HomClass.map_and, slashTHA_and, GlueTHA]
      exact and_congr (and_congr (tha_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (tha_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hOr B₁ B₂ ih₁ ih₂ =>
      intro u v huv
      simp only [LogicalConnective.HomClass.map_or, slashTHA_or, GlueTHA]
      exact or_congr (and_congr (tha_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (tha_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hImp B₁ B₂ ih₁ ih₂ =>
      intro u v huv
      simp only [LogicalConnective.HomClass.map_imply, slashTHA_imp, GlueTHA]
      exact imp_congr (and_congr (tha_substs_iff B₁ u v huv) (ih₁ u v huv))
        (and_congr (tha_substs_iff B₂ u v huv) (ih₂ u v huv))
  | hAll B₁ ih =>
      intro u v huv
      simp only [Rewriting.app_all, slashTHA_all, subst_q_closed_tha, GlueTHA]
      refine forall_congr' fun n => ?_
      have huv' : ∀ i, closedEval (((↑n : ClosedTerm ℒₒᵣ) :> u) i) =
          closedEval (((↑n : ClosedTerm ℒₒᵣ) :> v) i) := Fin.cases rfl huv
      exact and_congr (tha_substs_iff B₁ _ _ huv') (ih _ _ huv')
  | hExs B₁ ih =>
      intro u v huv
      simp only [Rewriting.app_exs, slashTHA_exs, subst_q_closed_tha, GlueTHA]
      refine exists_congr fun n => ?_
      have huv' : ∀ i, closedEval (((↑n : ClosedTerm ℒₒᵣ) :> u) i) =
          closedEval (((↑n : ClosedTerm ℒₒᵣ) :> v) i) := Fin.cases rfl huv
      exact and_congr (tha_substs_iff B₁ _ _ huv') (ih _ _ huv')

private theorem glueTHA_substs_congr {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (u v : Fin k → ClosedTerm ℒₒᵣ) (huv : ∀ i, closedEval (u i) = closedEval (v i)) :
    GlueTHA (B ⇜ u) ↔ GlueTHA (B ⇜ v) :=
  and_congr (tha_substs_iff B u v huv) (slashTHA_substs_congr B u v huv)

private theorem glueTHA_subst_closedEval (A : Semisentenceᵢ ℒₒᵣ 1) (t : ClosedTerm ℒₒᵣ) :
    GlueTHA (A/[t]) ↔ GlueTHA (A/[(↑(closedEval t) : ClosedTerm ℒₒᵣ)]) :=
  glueTHA_substs_congr A ![t] ![(↑(closedEval t) : ClosedTerm ℒₒᵣ)] fun i => by
    rcases Subsingleton.elim i 0 with rfl; simp

private theorem tha_of_derivation {Γ : LJ.Sequent ℒₒᵣ} {B : Propositionᵢ ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ some B) (σ : Nat → Nat) (hΓ : ∀ C ∈ Γ, TextbookHA ⊢ (envRew σ ▹ C)) :
    TextbookHA ⊢ (envRew σ ▹ B) := by
  let f : Nat → SyntacticTerm ℒₒᵣ := fun x => Rew.emb (envRew σ &x)
  have hf : Rew.rewrite f = (Rew.emb : Rew ℒₒᵣ Empty 0 Nat 0).comp (envRew σ) := by
    ext i; exact i.elim0; rfl
  have happ : ∀ C : Propositionᵢ ℒₒᵣ, Rew.rewrite f ▹ C = Rewriting.emb (envRew σ ▹ C) :=
    fun C => by rw [hf, TransitiveRewriting.comp_app]
  have dr : (Γ.map (envRew σ ▹ ·)).map Rewriting.emb ⊢ᴸᴶ¹ (Rewriting.emb (envRew σ ▹ B) : Propositionᵢ ℒₒᵣ) :=
    (d.rewrite f).cast (by simp [Multiset.map_map, happ]) (by simp [LJ.Head.rewrite, happ])
  exact OpenTheory.toTheory (T := OpenTextbookHA) <|
    openTheory_of_closed_multiset (T := TextbookHA) _ _ dr fun A hA => by
      obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hA
      exact OpenTheory.ofTheory (T := OpenTextbookHA) (hΓ C hC)

private def GlueHeadTHA (σ : Nat → Nat) : LJ.Head ℒₒᵣ → Prop
  | none => False
  | some A => GlueTHA (envRew σ ▹ A)

/-- Fundamental soundness of `LJ` with respect to `GlueTHA`. -/
theorem tha_lj_slash_sound {Γ : LJ.Sequent ℒₒᵣ} {Ξ : LJ.Head ℒₒᵣ}
    (d : Γ ⊢ᴸᴶ¹ Ξ) (σ : Nat → Nat) (hΓ : ∀ C ∈ Γ, GlueTHA (envRew σ ▹ C)) :
    GlueHeadTHA σ Ξ := by
  have add_mem : ∀ {Δ : LJ.Sequent ℒₒᵣ} {φ : Propositionᵢ ℒₒᵣ} {τ : Nat → Nat},
      (∀ C ∈ Δ, GlueTHA (envRew τ ▹ C)) → GlueTHA (envRew τ ▹ φ) →
      ∀ C ∈ Δ + ⦃φ⦄, GlueTHA (envRew τ ▹ C) := fun hΔ hφ C hC =>
    (Multiset.mem_add.mp hC).elim (hΔ C) fun hc => Multiset.mem_singleton.mp hc ▸ hφ
  have shift_mem : ∀ {Δ : LJ.Sequent ℒₒᵣ} {τ : Nat → Nat} {n : Nat},
      (∀ C ∈ Δ, GlueTHA (envRew τ ▹ C)) →
      ∀ C ∈ Δ.map Rewriting.shift, GlueTHA (envRew (n :>ₙ τ) ▹ C) := fun hΔ _ hA =>
    (Multiset.mem_map.mp hA).elim fun B hB => hB.2 ▸ (envRew_shift _ _ B).symm ▸ hΔ B hB.1
  have split_mem : ∀ {Δ : LJ.Sequent ℒₒᵣ} {φ : Propositionᵢ ℒₒᵣ} {τ : Nat → Nat},
      (∀ C ∈ Δ + ⦃φ⦄, GlueTHA (envRew τ ▹ C)) →
      (∀ C ∈ Δ, GlueTHA (envRew τ ▹ C)) ∧ GlueTHA (envRew τ ▹ φ) := fun h =>
    ⟨fun C hC => h C (Multiset.mem_add.mpr (Or.inl hC)),
     h _ (Multiset.mem_add.mpr (Or.inr (Multiset.mem_singleton_self _)))⟩
  induction d generalizing σ with
  | identity => exact hΓ _ (by simp)
  | cut _ _ ihA ih =>
      exact ih σ (add_mem (Multiset.forall_mem_add.mp hΓ).2 (ihA σ (Multiset.forall_mem_add.mp hΓ).1))
  | contraction _ ih =>
      exact ih σ (by rw [← add_assoc]; exact add_mem hΓ (split_mem hΓ).2)
  | weakening _ ih => exact ih σ (split_mem hΓ).1
  | weakeningRight _ ih => exact (ih σ hΓ).elim
  | verum =>
      exact ⟨tha_of_derivation .verum σ fun C hC => (hΓ C hC).1,
        by simp [Semiformulaᵢ.verum_def, slashTHA_imp, slashTHA_falsum, GlueTHA]⟩
  | falsum => exact (slashTHA_falsum.mp (hΓ ⊥ (by simp)).2).elim
  | positiveImply d ih =>
      exact ⟨tha_of_derivation (.positiveImply d) σ fun C hC => (hΓ C hC).1, by
        simpa only [LogicalConnective.HomClass.map_imply, slashTHA_imp, GlueHeadTHA] using
          fun hA => ih σ (add_mem hΓ hA)⟩
  | negativeImply _ _ ihA ihB =>
      have h := split_mem hΓ; have h12 := Multiset.forall_mem_add.mp h.1
      have hi' := h.2.2; simp only [LogicalConnective.HomClass.map_imply, slashTHA_imp] at hi'
      exact ihB σ (add_mem h12.2 (hi' (ihA σ h12.1)))
  | positiveAnd dA dB ihA ihB =>
      exact ⟨tha_of_derivation (.positiveAnd dA dB) σ fun C hC => (hΓ C hC).1, by
        simpa only [LogicalConnective.HomClass.map_and, slashTHA_and, GlueHeadTHA] using
          And.intro (ihA σ hΓ) (ihB σ hΓ)⟩
  | negativeAnd _ ih =>
      have h := split_mem hΓ; have hab := h.2.2
      simp only [LogicalConnective.HomClass.map_and, slashTHA_and] at hab
      exact ih σ (by rw [← add_assoc]; exact add_mem (add_mem h.1 hab.1) hab.2)
  | positiveOrLeft d ih =>
      exact ⟨tha_of_derivation (.positiveOrLeft d) σ fun C hC => (hΓ C hC).1, by
        simpa only [LogicalConnective.HomClass.map_or, slashTHA_or, GlueHeadTHA] using Or.inl (ih σ hΓ)⟩
  | positiveOrRight d ih =>
      exact ⟨tha_of_derivation (.positiveOrRight d) σ fun C hC => (hΓ C hC).1, by
        simpa only [LogicalConnective.HomClass.map_or, slashTHA_or, GlueHeadTHA] using Or.inr (ih σ hΓ)⟩
  | negativeOr _ _ ihA ihB =>
      have h := split_mem hΓ; have ho := h.2.2
      simp only [LogicalConnective.HomClass.map_or, slashTHA_or] at ho
      exact ho.elim (fun hA => ihA σ (add_mem h.1 hA)) (fun hB => ihB σ (add_mem h.1 hB))
  | positiveForall d ih =>
      refine ⟨tha_of_derivation (.positiveForall d) σ fun C hC => (hΓ C hC).1, ?_⟩
      simp only [Rewriting.app_all, slashTHA_all]; intro n
      simpa only [GlueHeadTHA, envRew_free] using ih (n :>ₙ σ) (shift_mem hΓ)
  | negativeForall _ ih =>
      have h := split_mem hΓ; have hall' := h.2.2
      simp only [Rewriting.app_all, slashTHA_all] at hall'
      exact ih σ (add_mem h.1 (by rw [envRew_subst]; exact (glueTHA_subst_closedEval _ _).mpr (hall' _)))
  | positiveExists d ih =>
      refine ⟨tha_of_derivation (.positiveExists d) σ fun C hC => (hΓ C hC).1, ?_⟩
      simp only [Rewriting.app_exs, slashTHA_exs]
      exact ⟨closedEval (envRew σ _),
        (glueTHA_subst_closedEval _ _).mp (by simpa only [GlueHeadTHA, envRew_subst] using ih σ hΓ)⟩
  | @negativeExists _ Ξ A _ ih =>
      have h := split_mem hΓ; have he := h.2.2
      simp only [Rewriting.app_exs, slashTHA_exs] at he
      rcases he with ⟨n, hn⟩
      have hd := ih (n :>ₙ σ) (add_mem (shift_mem h.1) ((envRew_free σ n A).symm ▸ hn))
      cases Ξ with
      | none => exact hd
      | some B => simpa only [LJ.Head.shift, Option.map_some, GlueHeadTHA, envRew_shift] using hd

private abbrev numSubTHA {k : Nat} (bv : Fin k → Nat) : Fin k → ClosedTerm ℒₒᵣ :=
  fun i => (↑(bv i) : ClosedTerm ℒₒᵣ)

private lemma numSubTHA_val {k : Nat} (bv : Fin k → Nat) :
    (fun i => (numSubTHA bv i).val (M := Nat) ![] Empty.elim) = bv :=
  funext fun i => closedEval_numeral (bv i)

private lemma numSubTHA_cons {k : Nat} (m : Nat) (bv : Fin k → Nat) :
    ((↑m : ClosedTerm ℒₒᵣ) :> numSubTHA bv) = numSubTHA (m :> bv) :=
  funext fun i => by cases i using Fin.cases <;> rfl

private lemma subst_numSubTHA_zero (B : Sentenceᵢ ℒₒᵣ) : B ⇜ numSubTHA ![] = B := by
  unfold Rewriting.subst
  have hid : Rew.subst (numSubTHA ![]) = (Rew.id : Rew ℒₒᵣ Empty 0 Empty 0) := by
    ext x; exact x.elim0; exact Empty.elim x
  rw [hid, ReflectiveRewriting.id_app]

private theorem tha_glue_existentialMatrix {k : Nat} (A : ArithmeticSemisentence k)
    (bv : Fin k → Nat) (hA : existentialMatrix A = true)
    (ht : A.Eval (M := Nat) bv Empty.elim) :
    GlueTHA ((intuitionisticReading A) ⇜ numSubTHA bv) := by
  open Entailment in
  induction A using Semiformula.rec' with
  | hrel r ts =>
      have ht' : Truth (V := Nat) ![] Empty.elim ((.rel r ts) ⇜ numSubTHA bv) := by
        rwa [truth_substs, numSubTHA_val]
      exact ⟨tha_atom_of_nat_truth ht',
        by simpa only [intuitionisticReading, Rewriting.subst, Semiformulaᵢ.rew_rel, slashTHA_rel,
          natRelTruth_iff_truth] using ht'⟩
  | hnrel r ts =>
      have hf : ¬ Truth (V := Nat) ![] Empty.elim ((.rel r ts) ⇜ numSubTHA bv) := by
        rwa [truth_substs, numSubTHA_val]
      refine ⟨by simpa only [intuitionisticReading, LogicalConnective.HomClass.map_neg,
          Rewriting.subst, Semiformulaᵢ.rew_rel_eq_comp] using tha_neg_atom_of_nat_false hf, ?_⟩
      simp only [intuitionisticReading, Semiformulaᵢ.neg_def, LogicalConnective.HomClass.map_imply,
        LogicalConnective.HomClass.map_bot, slashTHA_imp]
      intro hrel
      exact (hf (by simpa only [Rewriting.subst, Semiformulaᵢ.rew_rel, slashTHA_rel,
        natRelTruth_iff_truth] using hrel.2)).elim
  | hverum =>
      exact ⟨OpenTheory.toTheory (T := OpenTextbookHA) (verum : THA ⊢ ⊤),
        by simp [intuitionisticReading, Semiformulaᵢ.verum_def, slashTHA_imp, slashTHA_falsum, GlueTHA]⟩
  | hfalsum => exact ht.elim
  | hand A B ihA ihB =>
      have hab := Bool.and_eq_true_iff.mp hA
      have gA := ihA bv hab.1 ht.1; have gB := ihB bv hab.2 ht.2
      simp only [intuitionisticReading, LogicalConnective.HomClass.map_and]
      exact ⟨OpenTheory.toTheory (T := OpenTextbookHA)
          (K_intro (OpenTheory.ofTheory (T := OpenTextbookHA) gA.1) (OpenTheory.ofTheory (T := OpenTextbookHA) gB.1)),
        (slashTHA_and _ _).mpr ⟨gA, gB⟩⟩
  | hor A B ihA ihB =>
      have hab := Bool.and_eq_true_iff.mp hA
      simp only [intuitionisticReading, LogicalConnective.HomClass.map_or]
      exact ht.elim
        (fun htA => let gA := ihA bv hab.1 htA
          ⟨OpenTheory.toTheory (T := OpenTextbookHA) (A_intro_left (OpenTheory.ofTheory (T := OpenTextbookHA) gA.1)),
           (slashTHA_or _ _).mpr (Or.inl gA)⟩)
        (fun htB => let gB := ihB bv hab.2 htB
          ⟨OpenTheory.toTheory (T := OpenTextbookHA) (A_intro_right (OpenTheory.ofTheory (T := OpenTextbookHA) gB.1)),
           (slashTHA_or _ _).mpr (Or.inr gB)⟩)
  | hall => simp [existentialMatrix] at hA
  | hexs A ih =>
      exact (Semiformula.eval_ex.mp ht).elim fun m hm => by
        have gm := ih (m :> bv) hA hm; rw [← numSubTHA_cons, ← subst_q_closed_tha] at gm
        simp only [intuitionisticReading, Rewriting.app_exs]
        have ho : THA ⊢ (Rewriting.emb ((Rew.subst (numSubTHA bv)).q ▹ intuitionisticReading A))/[Rew.emb (↑m : ClosedTerm ℒₒᵣ)] := by
          simpa only [Rewriting.emb_subst_eq_subst_coe₁] using OpenTheory.ofTheory (T := OpenTextbookHA) gm.1
        have he := mdp (OpenTheory.existsIntro _ (Rew.emb (↑m : ClosedTerm ℒₒᵣ))) ho
        exact ⟨OpenTheory.toTheory (T := OpenTextbookHA) (by simpa only [Rewriting.app_exs, Rew.q_emb] using he),
          (slashTHA_exs _).mpr ⟨m, gm⟩⟩

private theorem tha_glue_universalExistential {k : Nat} (A : ArithmeticSemisentence k)
    (bv : Fin k → Nat) (hA : universalExistential A = true)
    (ht : A.Eval (M := Nat) bv Empty.elim)
    (hp : TextbookHA ⊢ ((intuitionisticReading A) ⇜ numSubTHA bv)) :
    GlueTHA ((intuitionisticReading A) ⇜ numSubTHA bv) := by
  induction A using Semiformula.rec' with
  | hall A ih =>
      refine ⟨hp, ?_⟩
      simp only [intuitionisticReading, Rewriting.app_all] at hp ⊢
      rw [slashTHA_all]; intro m; rw [subst_q_closed_tha, numSubTHA_cons]
      apply ih (m :> bv) hA (Semiformula.eval_all.mp ht m)
      have ho : THA ⊢ ∀¹ (Rewriting.emb ((Rew.subst (numSubTHA bv)).q ▹ intuitionisticReading A)) := by
        simpa only [Rewriting.app_all, Rew.q_emb] using OpenTheory.ofTheory (T := OpenTextbookHA) hp
      have hm : TextbookHA ⊢ (((Rew.subst (numSubTHA bv)).q ▹ intuitionisticReading A)/[(↑m : ClosedTerm ℒₒᵣ)]) :=
        OpenTheory.toTheory (T := OpenTextbookHA) (by
          simpa only [← Rewriting.emb_subst_eq_subst_coe₁] using
            OpenTheory.specialize ho (Rew.emb (↑m : ClosedTerm ℒₒᵣ)))
      rwa [subst_q_closed_tha, numSubTHA_cons] at hm
  | hrel | hnrel | hverum | hfalsum | hand | hor | hexs =>
      exact tha_glue_existentialMatrix _ bv hA ht

private theorem tha_specClosure {k : Nat} {B : Semisentenceᵢ ℒₒᵣ k}
    (hp : TextbookHA ⊢ ∀¹* B) (ts : Fin k → ClosedTerm ℒₒᵣ) : TextbookHA ⊢ B ⇜ ts := by
  have ho : THA ⊢ ∀¹* (Rewriting.emb B) := by
    simpa only [Rewriting.emb_allClosure] using OpenTheory.ofTheory (T := OpenTextbookHA) hp
  exact OpenTheory.toTheory (T := OpenTextbookHA) (by
    simpa only [← Rewriting.emb_subst_eq_subst_emb] using
      OpenTheory.specializeClosure ho fun i => Rew.emb (ts i))

private theorem tha_glue_allClosure {k : Nat} (B : Semisentenceᵢ ℒₒᵣ k)
    (hp : TextbookHA ⊢ ∀¹* B) (hB : ∀ bv : Fin k → Nat, SlashTHA (B ⇜ numSubTHA bv)) :
    GlueTHA (∀¹* B) := by
  induction k with
  | zero => exact ⟨hp, by have hs := hB ![]; rwa [subst_numSubTHA_zero] at hs⟩
  | succ k ih =>
      have hp' : TextbookHA ⊢ ∀¹* (∀¹ B) := by rwa [← allClosure_succ]
      rw [allClosure_succ]; refine ih (∀¹ B) hp' fun bv => ?_
      simp only [Rewriting.app_all, slashTHA_all]; intro m; rw [subst_q_closed_tha, numSubTHA_cons]
      exact ⟨tha_specClosure hp (numSubTHA (m :> bv)), hB (m :> bv)⟩

private theorem tha_slash_boundedSuccInd {k : Nat} (A : Semisentenceᵢ ℒₒᵣ (k + 1)) (bv : Fin k → Nat) :
    SlashTHA ((boundedSuccInd A) ⇜ numSubTHA bv) := by
  have hall : TextbookHA ⊢ ∀¹* boundedSuccInd A :=
    (textbookHA_iff_heyting _).mpr (OpenTheory.toTheory (T := PNP.OpenInduction.H)
      (OpenTheory.byAxiom (T := PNP.OpenInduction.H) (Or.inr ⟨k, A, rfl⟩)))
  have hp : TextbookHA ⊢ (boundedSuccInd A) ⇜ numSubTHA bv := tha_specClosure hall (numSubTHA bv)
  let A₀ : Sentenceᵢ ℒₒᵣ := (A ⇜ atZero k) ⇜ numSubTHA bv
  let S : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst (numSubTHA bv)).q ▹ (A 🡒 (A ⇜ atSuccessor k))
  let A₁ : Semisentenceᵢ ℒₒᵣ 1 := (Rew.subst (numSubTHA bv)).q ▹ A
  change SlashTHA (A₀ 🡒 ((∀¹ S) 🡒 ∀¹ A₁))
  change TextbookHA ⊢ A₀ 🡒 ((∀¹ S) 🡒 ∀¹ A₁) at hp
  rw [slashTHA_imp]; intro hZero
  have hp₁ : TextbookHA ⊢ (∀¹ S) 🡒 ∀¹ A₁ := by
    rcases hp with ⟨d1⟩; rcases hZero.1 with ⟨d2⟩; exact ⟨PNP.ObjectLogic.mp d1 d2⟩
  refine ⟨hp₁, ?_⟩; rw [slashTHA_imp]; intro hStep
  have hp₂ : TextbookHA ⊢ ∀¹ A₁ := by
    rcases hp₁ with ⟨d1⟩; rcases hStep.1 with ⟨d2⟩; exact ⟨PNP.ObjectLogic.mp d1 d2⟩
  refine ⟨hp₂, ?_⟩; rw [slashTHA_all]; intro m
  induction m with
  | zero =>
      have hz : A₀ = A ⇜ (Rew.subst (numSubTHA bv) ∘ atZero k) := by
        simp only [A₀, Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
      have hg := (glueTHA_substs_congr A (Rew.subst (numSubTHA bv) ∘ atZero k) (numSubTHA (0 :> bv)) fun j => by
        cases j using Fin.cases <;> simp [atZero, closedEval]).mp (hz ▸ hZero)
      simpa only [A₁, subst_q_closed_tha, numSubTHA_cons] using hg
  | succ m ih =>
      have hsm' : GlueTHA (A₁/[(↑m : ClosedTerm ℒₒᵣ)]) →
          GlueTHA (((Rew.subst (numSubTHA bv)).q ▹ (A ⇜ atSuccessor k))/[(↑m : ClosedTerm ℒₒᵣ)]) := by
        simpa only [S, LogicalConnective.HomClass.map_imply, slashTHA_imp] using
          ((slashTHA_all S).mp hStep.2 m).2
      let u_m := Rew.subst ((↑m : ClosedTerm ℒₒᵣ) :> numSubTHA bv) ∘ atSuccessor k
      have hnext_eq : (((Rew.subst (numSubTHA bv)).q ▹ (A ⇜ atSuccessor k))/[(↑m : ClosedTerm ℒₒᵣ)]) = A ⇜ u_m := by
        rw [subst_q_closed_tha]
        simp only [u_m, Rewriting.subst, ← TransitiveRewriting.comp_app, Rew.subst_comp_subst]
      have hg := (glueTHA_substs_congr A u_m (numSubTHA ((m + 1) :> bv)) fun j => by
        cases j using Fin.cases <;> simp [u_m, atSuccessor, closedEval]).mp (hnext_eq ▸ hsm' ih)
      simpa only [A₁, subst_q_closed_tha, numSubTHA_cons] using hg

private theorem tha_glue_heyting_axiom {A : Sentenceᵢ ℒₒᵣ} (hA : A ∈ Heyting) : GlueTHA A := by
  rcases hA with ⟨B, hB, rfl⟩ | ⟨k, B, rfl⟩
  · have hp : TextbookHA ⊢ intuitionisticReading B := textbookHA_proves_peanoMinus_reading hB
    have ht : B.Eval (M := Nat) ![] Empty.elim := by
      simpa [models_iff] using Theory.models (T := PeanoMinus) Nat hB
    have hg := tha_glue_universalExistential B ![] (peanoMinus_universalExistential hB) ht
      (by rwa [subst_numSubTHA_zero])
    rwa [subst_numSubTHA_zero] at hg
  · exact tha_glue_allClosure (boundedSuccInd B)
      ((textbookHA_iff_heyting _).mpr (OpenTheory.toTheory (T := PNP.OpenInduction.H)
        (OpenTheory.byAxiom (T := PNP.OpenInduction.H) (Or.inr ⟨k, B, rfl⟩))))
      (tha_slash_boundedSuccInd B)

/-- Kleene/Aczel glued realizability for every closed theorem of `TextbookHA`. -/
theorem textbookHA_glue {A : Sentenceᵢ ℒₒᵣ} (h : TextbookHA ⊢ A) : GlueTHA A := by
  obtain ⟨d⟩ := (textbookHA_iff_heyting A).mp h
  have hd := tha_lj_slash_sound d.derivation (fun _ => 0) fun B hB => by
    obtain ⟨C, hC, rfl⟩ := Multiset.mem_map.mp hB
    simpa only [envRew_emb] using tha_glue_heyting_axiom (d.axioms_mem C hC)
  simpa only [GlueHeadTHA, envRew_emb] using hd

/-- Constructive consistency (`⊬ ⊥`) of `TextbookHA` via `SlashTHA`. -/
theorem textbookHA_consistent : TextbookHA ⊬ ⊥ :=
  fun h => slashTHA_falsum.mp (textbookHA_glue h).2

/-- Disjunction Property (DP) directly for `TextbookHA`:
every provable closed disjunction `TextbookHA ⊢ A ⋎ B` yields `TextbookHA ⊢ A` or `TextbookHA ⊢ B`. -/
theorem textbookHA_disjunction_property (A B : Sentenceᵢ ℒₒᵣ) (h : TextbookHA ⊢ A ⋎ B) :
    (TextbookHA ⊢ A) ∨ (TextbookHA ⊢ B) :=
  ((slashTHA_or A B).mp (textbookHA_glue h).2).elim (fun hA => Or.inl hA.1) (fun hB => Or.inr hB.1)

/-- Numerical Existence Property (ED) directly for `TextbookHA`:
every provable closed existential `TextbookHA ⊢ ∃¹ A` yields `n : Nat` with `TextbookHA ⊢ A/[↑n]`. -/
theorem textbookHA_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1) (h : TextbookHA ⊢ ∃¹ A) :
    ∃ n : Nat, TextbookHA ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] :=
  ((slashTHA_exs A).mp (textbookHA_glue h).2).elim fun n hn => ⟨n, hn.1⟩

/-- Disjunction Property transferred to `OpenHeyting`. -/
theorem openHeyting_disjunction_property (A B : Sentenceᵢ ℒₒᵣ)
    (h : OpenHeyting ⊢ A ⋎ B) : (OpenHeyting ⊢ A) ∨ (OpenHeyting ⊢ B) :=
  (textbookHA_disjunction_property A B ((textbookHA_iff_openHeyting _).mpr h)).imp
    (textbookHA_iff_openHeyting A).mp (textbookHA_iff_openHeyting B).mp

/-- Numerical Existence Property transferred to `OpenHeyting`. -/
theorem openHeyting_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : OpenHeyting ⊢ ∃¹ A) : ∃ n : Nat, OpenHeyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] :=
  (textbookHA_numerical_existence A ((textbookHA_iff_openHeyting _).mpr h)).elim fun n hn =>
    ⟨n, (textbookHA_iff_openHeyting _).mp hn⟩

/-- Disjunction Property transferred to `StandardRoot.Heyting`. -/
theorem heyting_disjunction_property (A B : Sentenceᵢ ℒₒᵣ)
    (h : Heyting ⊢ A ⋎ B) : (Heyting ⊢ A) ∨ (Heyting ⊢ B) :=
  (textbookHA_disjunction_property A B ((textbookHA_iff_heyting _).mpr h)).imp
    (textbookHA_iff_heyting A).mp (textbookHA_iff_heyting B).mp

/-- Numerical Existence Property transferred to `StandardRoot.Heyting`. -/
theorem heyting_numerical_existence (A : Semisentenceᵢ ℒₒᵣ 1)
    (h : Heyting ⊢ ∃¹ A) : ∃ n : Nat, Heyting ⊢ A/[(↑n : ClosedTerm ℒₒᵣ)] :=
  (textbookHA_numerical_existence A ((textbookHA_iff_heyting _).mpr h)).elim fun n hn =>
    ⟨n, (textbookHA_iff_heyting _).mp hn⟩

end SlashRealizability

end PNP.TextbookHAEquivalence
