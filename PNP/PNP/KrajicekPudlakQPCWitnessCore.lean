/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.QuantifiedFregeGEquiv

/-!
# Krajíček–Pudlák Quantified Propositional Calculi: Rank Calculus and Simulation Order

This module is the first of four modules on Jan Krajíček and Pavel Pudlák, *Quantified
propositional calculi and fragments of bounded arithmetic*, Zeitschrift für mathematische Logik und
Grundlagen der Mathematik **36**(1):29–46 (1990), `doi:10.1002/malq.19900360106`.

The syntax of quantified propositional formulas (`QForm`), the alternation classes `Σ^q_i` /
`Π^q_i` (`IsSigmaQ`, `IsPiQ`), the tree-like calculi `G_i^*` (`GStarProof`), the DAG calculi `G_i`
(`GDAGProof`) and full `G` (`FullGProof`), their soundness, and the polynomial equivalences
`G_0 ≡_p Frege` and `G_1^* ≡_p EF` are already available in `PNP.QuantifiedFregeGCore`,
`PNP.QuantifiedFregeG0AndG1Star`, and `PNP.QuantifiedFregeGEquiv`. This module does not reprove any
of them. It adds three layers that the later modules need:

1. **Quantifier-alternation rank calculus.** Public unfolding equations for the syntactic ranks
   `hasSigmaRank` / `hasPiRank` on every connective, and closure of the "oracle class"
   `Σ^q_o ∪ Π^q_o` (`isSigOrPi o`) under subformulas and under instantiation of a quantifier by a
   quantifier-free formula (`isSigOrPi_neg`, `isSigOrPi_and`, `isSigOrPi_imp`,
   `isSigOrPi_openQ_ex`, `isSigOrPi_openQ_all`, ...).
2. **Strict (prenex) `Σ^q_{o+1}` formulas.** Existential blocks `exBlock k ψ` over a `Π^q_o`
   matrix, with local closure (`lcQ_exBlock`) and instantiation (`openQ_exBlock`) equations. These are
   the formulas for which the witnessing theorem of `PNP.KrajicekPudlakGiWitnessingTheorem` extracts
   witnesses.
3. **The polynomial simulation order of the `G` hierarchy.** An abstract interface `QPCSystem` for
   sound quantified propositional sequent calculi with a size measure, the relation
   `PSimOn C Q P` ("`Q` polynomially simulates `P` on sequents in `C`"), its reflexivity and
   transitivity, and instances for `G_i^*`, `G_i`, and `G`. From the published simulations we derive
   the chain `G_i^* ≤_p G_i ≤_p G_{i+1}^*` with rank monotonicity (`g_hierarchy_chain`) and the
   collapse lemma `g_level_collapse`: if `G_i^*` polynomially simulates `G_{i+1}^*` on a class of
   `Σ^q_i ∪ Π^q_i` sequents, then `G_i^*`, `G_i`, and `G_{i+1}^*` are polynomially equivalent there.

Everything here is proved unconditionally from the published definitions.
-/

set_option autoImplicit false

namespace PNP.KrajicekPudlakQPC

open PNP.QuantifiedFregeG
open PNP.FiniteSearch
open PNP.BoundedDepthFregeAndInterpolation hiding Word
open PNP.ExtendedFregeTFNPWitnessing

/-! ## Section 1: Unfolding Equations for the Syntactic Alternation Ranks -/

/-- At rank `0`, the syntactic `Σ` rank is quantifier-freeness. -/
theorem hasSigmaRank_zero (φ : QForm) : hasSigmaRank 0 φ = noQuant φ := rfl

/-- At rank `0`, the syntactic `Π` rank is quantifier-freeness. -/
theorem hasPiRank_zero (φ : QForm) : hasPiRank 0 φ = noQuant φ := rfl

/-- Negation swaps the syntactic `Σ` rank into the `Π` rank. -/
theorem hasSigmaRank_neg (i : Nat) (φ : QForm) : hasSigmaRank i (.neg φ) = hasPiRank i φ := by
  cases i <;> rfl

/-- Negation swaps the syntactic `Π` rank into the `Σ` rank. -/
theorem hasPiRank_neg (i : Nat) (φ : QForm) : hasPiRank i (.neg φ) = hasSigmaRank i φ := by
  cases i <;> rfl

/-- The syntactic `Σ` rank of a conjunction is the conjunction of the ranks. -/
theorem hasSigmaRank_and (i : Nat) (φ ψ : QForm) :
    hasSigmaRank i (.and φ ψ) = (hasSigmaRank i φ && hasSigmaRank i ψ) := by
  cases i <;> rfl

/-- The syntactic `Π` rank of a conjunction is the conjunction of the ranks. -/
theorem hasPiRank_and (i : Nat) (φ ψ : QForm) :
    hasPiRank i (.and φ ψ) = (hasPiRank i φ && hasPiRank i ψ) := by
  cases i <;> rfl

/-- The syntactic `Σ` rank of a disjunction is the conjunction of the ranks. -/
theorem hasSigmaRank_or (i : Nat) (φ ψ : QForm) :
    hasSigmaRank i (.or φ ψ) = (hasSigmaRank i φ && hasSigmaRank i ψ) := by
  cases i <;> rfl

/-- The syntactic `Π` rank of a disjunction is the conjunction of the ranks. -/
theorem hasPiRank_or (i : Nat) (φ ψ : QForm) :
    hasPiRank i (.or φ ψ) = (hasPiRank i φ && hasPiRank i ψ) := by
  cases i <;> rfl

/-- An implication is `Σ` of rank `i` iff its antecedent is `Π` and its consequent is `Σ`. -/
theorem hasSigmaRank_imp (i : Nat) (φ ψ : QForm) :
    hasSigmaRank i (.imp φ ψ) = (hasPiRank i φ && hasSigmaRank i ψ) := by
  cases i <;> rfl

/-- An implication is `Π` of rank `i` iff its antecedent is `Σ` and its consequent is `Π`. -/
theorem hasPiRank_imp (i : Nat) (φ ψ : QForm) :
    hasPiRank i (.imp φ ψ) = (hasSigmaRank i φ && hasPiRank i ψ) := by
  cases i <;> rfl

/-- An existential quantifier is absorbed by a positive `Σ` rank. -/
theorem hasSigmaRank_succ_ex (j : Nat) (A : QForm) :
    hasSigmaRank (j + 1) (.ex A) = hasSigmaRank (j + 1) A := rfl

/-- An existential formula has `Π` rank `j + 1` iff it has `Σ` rank `j`. -/
theorem hasPiRank_succ_ex (j : Nat) (A : QForm) :
    hasPiRank (j + 1) (.ex A) = hasSigmaRank j (.ex A) := rfl

/-- A universal formula has `Σ` rank `j + 1` iff it has `Π` rank `j`. -/
theorem hasSigmaRank_succ_all (j : Nat) (A : QForm) :
    hasSigmaRank (j + 1) (.all A) = hasPiRank j (.all A) := rfl

/-- A universal quantifier is absorbed by a positive `Π` rank. -/
theorem hasPiRank_succ_all (j : Nat) (A : QForm) :
    hasPiRank (j + 1) (.all A) = hasPiRank (j + 1) A := rfl

/-- Existential formulas never have rank `0`. -/
theorem hasPiRank_zero_ex (A : QForm) : hasPiRank 0 (.ex A) = false := rfl

/-- Universal formulas never have rank `0`. -/
theorem hasSigmaRank_zero_all (A : QForm) : hasSigmaRank 0 (.all A) = false := rfl

/-! ## Section 2: Closure of the Oracle Class `Σ^q_o ∪ Π^q_o` -/

/-- Boolean constant as a quantifier-free formula (`true ↦ ⊤`, `false ↦ ⊥`). -/
def boolQ (b : Bool) : QForm :=
  if b then .top else .bot

/-- Boolean constants are quantifier-free. -/
theorem isQFree_boolQ (b : Bool) : IsQFree (boolQ b) = true := by
  cases b <;> rfl

/-- Boolean constants evaluate to themselves. -/
theorem qEval_boolQ (ρ : Nat → Bool) (b : Bool) : qEval ρ (boolQ b) = b := by
  cases b <;> rfl

/-- Free variables are quantifier-free. -/
theorem isQFree_fvar (v : Nat) : IsQFree (.fvar v) = true := rfl

private theorem and4 (a b c d : Bool) : ((a && b) && (c && d)) = ((a && c) && (b && d)) := by
  cases a <;> cases b <;> cases c <;> cases d <;> rfl

/-- `Σ^q_i` membership of a conjunction splits into its conjuncts. -/
theorem isSigmaQ_and (i : Nat) (φ ψ : QForm) :
    IsSigmaQ i (.and φ ψ) = (IsSigmaQ i φ && IsSigmaQ i ψ) := by
  simp only [IsSigmaQ, hasSigmaRank_and, lcQ]; exact and4 _ _ _ _

/-- `Π^q_i` membership of a conjunction splits into its conjuncts. -/
theorem isPiQ_and (i : Nat) (φ ψ : QForm) :
    IsPiQ i (.and φ ψ) = (IsPiQ i φ && IsPiQ i ψ) := by
  simp only [IsPiQ, hasPiRank_and, lcQ]; exact and4 _ _ _ _

/-- `Σ^q_i` membership of a disjunction splits into its disjuncts. -/
theorem isSigmaQ_or (i : Nat) (φ ψ : QForm) :
    IsSigmaQ i (.or φ ψ) = (IsSigmaQ i φ && IsSigmaQ i ψ) := by
  simp only [IsSigmaQ, hasSigmaRank_or, lcQ]; exact and4 _ _ _ _

/-- `Π^q_i` membership of a disjunction splits into its disjuncts. -/
theorem isPiQ_or (i : Nat) (φ ψ : QForm) :
    IsPiQ i (.or φ ψ) = (IsPiQ i φ && IsPiQ i ψ) := by
  simp only [IsPiQ, hasPiRank_or, lcQ]; exact and4 _ _ _ _

/-- `Σ^q_i` membership of an implication: `Π^q_i` antecedent and `Σ^q_i` consequent. -/
theorem isSigmaQ_imp (i : Nat) (φ ψ : QForm) :
    IsSigmaQ i (.imp φ ψ) = (IsPiQ i φ && IsSigmaQ i ψ) := by
  simp only [IsSigmaQ, IsPiQ, hasSigmaRank_imp, lcQ]; exact and4 _ _ _ _

/-- `Π^q_i` membership of an implication: `Σ^q_i` antecedent and `Π^q_i` consequent. -/
theorem isPiQ_imp (i : Nat) (φ ψ : QForm) :
    IsPiQ i (.imp φ ψ) = (IsSigmaQ i φ && IsPiQ i ψ) := by
  simp only [IsSigmaQ, IsPiQ, hasPiRank_imp, lcQ]; exact and4 _ _ _ _

/-- The oracle class `Σ^q_o ∪ Π^q_o` is invariant under negation. -/
theorem isSigOrPi_neg (o : Nat) (φ : QForm) : isSigOrPi o (.neg φ) = isSigOrPi o φ := by
  simp only [isSigOrPi, isSigmaQ_neg, isPiQ_neg, Bool.or_comm]

/-- Both conjuncts of an oracle-class conjunction are in the oracle class. -/
theorem isSigOrPi_and {o : Nat} {φ ψ : QForm} (h : isSigOrPi o (.and φ ψ) = true) :
    isSigOrPi o φ = true ∧ isSigOrPi o ψ = true := by
  simp only [isSigOrPi, isSigmaQ_and, isPiQ_and, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Both disjuncts of an oracle-class disjunction are in the oracle class. -/
theorem isSigOrPi_or {o : Nat} {φ ψ : QForm} (h : isSigOrPi o (.or φ ψ) = true) :
    isSigOrPi o φ = true ∧ isSigOrPi o ψ = true := by
  simp only [isSigOrPi, isSigmaQ_or, isPiQ_or, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inl h1, Or.inl h2⟩
  · exact ⟨Or.inr h1, Or.inr h2⟩

/-- Antecedent and consequent of an oracle-class implication are in the oracle class. -/
theorem isSigOrPi_imp {o : Nat} {φ ψ : QForm} (h : isSigOrPi o (.imp φ ψ) = true) :
    isSigOrPi o φ = true ∧ isSigOrPi o ψ = true := by
  simp only [isSigOrPi, isSigmaQ_imp, isPiQ_imp, Bool.or_eq_true, Bool.and_eq_true] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨Or.inr h1, Or.inl h2⟩
  · exact ⟨Or.inl h1, Or.inr h2⟩

/-- An existential formula in `Π^q_o` already lies in `Σ^q_o`. -/
theorem isSigmaQ_of_isPiQ_ex {o : Nat} {A : QForm} (h : IsPiQ o (.ex A) = true) :
    IsSigmaQ o (.ex A) = true := by
  cases o with
  | zero => simp only [IsPiQ, hasPiRank_zero_ex, Bool.false_and, Bool.false_eq_true] at h
  | succ j =>
      have h' : IsSigmaQ j (.ex A) = true := by
        simpa only [IsPiQ, IsSigmaQ, hasPiRank_succ_ex] using h
      exact isSigmaQ_mono (Nat.le_succ j) _ h'

/-- A universal formula in `Σ^q_o` already lies in `Π^q_o`. -/
theorem isPiQ_of_isSigmaQ_all {o : Nat} {A : QForm} (h : IsSigmaQ o (.all A) = true) :
    IsPiQ o (.all A) = true := by
  cases o with
  | zero => simp only [IsSigmaQ, hasSigmaRank_zero_all, Bool.false_and, Bool.false_eq_true] at h
  | succ j =>
      have h' : IsPiQ j (.all A) = true := by
        simpa only [IsPiQ, IsSigmaQ, hasSigmaRank_succ_all] using h
      exact isPiQ_mono (Nat.le_succ j) _ h'

/-- Instantiating an oracle-class existential formula by a quantifier-free formula stays in the
oracle class. -/
theorem isSigOrPi_openQ_ex {o : Nat} {A B : QForm} (h : isSigOrPi o (.ex A) = true)
    (hB : IsQFree B = true) : isSigOrPi o (openQ 0 B A) = true := by
  have hS : IsSigmaQ o (.ex A) = true := by
    simp only [isSigOrPi, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · exact isSigmaQ_of_isPiQ_ex h
  simp only [isSigOrPi, isSigmaQ_openQ_ex hS hB, Bool.true_or]

/-- Instantiating an oracle-class universal formula by a quantifier-free formula stays in the
oracle class. -/
theorem isSigOrPi_openQ_all {o : Nat} {A B : QForm} (h : isSigOrPi o (.all A) = true)
    (hB : IsQFree B = true) : isSigOrPi o (openQ 0 B A) = true := by
  have hP : IsPiQ o (.all A) = true := by
    simp only [isSigOrPi, Bool.or_eq_true] at h
    rcases h with h | h
    · exact isPiQ_of_isSigmaQ_all h
    · exact h
  simp only [isSigOrPi, isPiQ_openQ_all hP hB, Bool.or_true]

/-- Quantifier-free formulas lie in every oracle class. -/
theorem isSigOrPi_of_isQFree (o : Nat) {φ : QForm} (h : IsQFree φ = true) :
    isSigOrPi o φ = true := by
  simp only [isSigOrPi, isSigmaQ_of_isQFree o h, Bool.true_or]

/-- Every `Σ^q_o` cut formula lies in the oracle class `Σ^q_o ∪ Π^q_o`. -/
theorem isSigOrPi_of_isSigmaQ {o : Nat} {φ : QForm} (h : IsSigmaQ o φ = true) :
    isSigOrPi o φ = true := by
  simp only [isSigOrPi, h, Bool.true_or]

/-- Body of a locally closed existential formula is locally closed at depth `1`. -/
theorem lcQ_ex_body {A : QForm} (h : lcQ 0 (.ex A) = true) : lcQ 1 A = true := h

/-- Body of a locally closed universal formula is locally closed at depth `1`. -/
theorem lcQ_all_body {A : QForm} (h : lcQ 0 (.all A) = true) : lcQ 1 A = true := h

/-! ## Section 3: Strict `Σ^q_{o+1}` Formulas (Existential Blocks over a `Π^q_o` Matrix) -/

/-- The existential block `∃ y_1 … ∃ y_k ψ` in locally nameless form. -/
def exBlock : Nat → QForm → QForm
  | 0, ψ => ψ
  | k + 1, ψ => .ex (exBlock k ψ)

/-- Local closure of an existential block shifts the binder depth by the block length. -/
theorem lcQ_exBlock : ∀ (k d : Nat) (ψ : QForm), lcQ d (exBlock k ψ) = lcQ (d + k) ψ
  | 0, _, _ => rfl
  | k + 1, d, ψ => by
      show lcQ (d + 1) (exBlock k ψ) = _
      rw [lcQ_exBlock k (d + 1) ψ, Nat.add_assoc, Nat.add_comm 1 k]

/-- Opening an existential block passes under its binders. -/
theorem openQ_exBlock (B : QForm) :
    ∀ (k j : Nat) (ψ : QForm), openQ j B (exBlock k ψ) = exBlock k (openQ (j + k) B ψ)
  | 0, _, _ => rfl
  | k + 1, j, ψ => by
      show QForm.ex (openQ (j + 1) B (exBlock k ψ)) = QForm.ex (exBlock k (openQ (j + (k + 1)) B ψ))
      rw [openQ_exBlock B k (j + 1) ψ, Nat.add_assoc, Nat.add_comm 1 k]

/-- Size of an existential block. -/
theorem qSize_exBlock : ∀ (k : Nat) (ψ : QForm), qSize (exBlock k ψ) = qSize ψ + k
  | 0, _ => rfl
  | k + 1, ψ => by
      show qSize (exBlock k ψ) + 1 = _
      rw [qSize_exBlock k ψ, Nat.add_assoc]

/-- Strict (prenex) `Σ^q_{o+1}` formulas: an existential block over a matrix of syntactic
`Π^q_o` rank whose bound variables are exactly the block variables. -/
def IsStrictSigmaQ (o : Nat) (φ : QForm) : Prop :=
  ∃ (k : Nat) (ψ : QForm), φ = exBlock k ψ ∧ hasPiRank o ψ = true ∧ lcQ k ψ = true

/-- Every `Π^q_o` formula is a strict `Σ^q_{o+1}` formula with an empty block. -/
theorem isStrictSigmaQ_of_isPiQ {o : Nat} {ψ : QForm} (h : IsPiQ o ψ = true) :
    IsStrictSigmaQ o ψ := by
  simp only [IsPiQ, Bool.and_eq_true] at h
  exact ⟨0, ψ, rfl, h.1, h.2⟩

/-- Strict formulas are locally closed. -/
theorem lcQ_of_isStrictSigmaQ {o : Nat} {φ : QForm} (h : IsStrictSigmaQ o φ) : lcQ 0 φ = true := by
  obtain ⟨k, ψ, rfl, _, hlc⟩ := h
  rw [lcQ_exBlock, Nat.zero_add]; exact hlc

/-- Instantiating the outermost variable of a strict `Σ^q_{o+1}` formula by a quantifier-free
formula yields a strict `Σ^q_{o+1}` formula with a shorter block. -/
theorem isStrictSigmaQ_openQ {o : Nat} {A B : QForm} (h : IsStrictSigmaQ o (.ex A))
    (hB : IsQFree B = true) : IsStrictSigmaQ o (openQ 0 B A) := by
  obtain ⟨k, ψ, hk, hpi, hlc⟩ := h
  cases k with
  | zero =>
      have hψ : ψ = .ex A := hk.symm
      subst hψ
      have hpi' : hasPiRank o (.ex A) = true := hpi
      cases o with
      | zero => simp only [hasPiRank_zero_ex, Bool.false_eq_true] at hpi'
      | succ j =>
      have hS : hasSigmaRank j (.ex A) = true := by rwa [hasPiRank_succ_ex] at hpi'
      have hlcA : lcQ 0 (QForm.ex A) = true := hlc
      have hSig : IsSigmaQ j (.ex A) = true := by simp only [IsSigmaQ, hS, hlcA, Bool.and_self]
      have hPi := isSigmaQ_to_isPiQ_succ _ (isSigmaQ_openQ_ex hSig hB)
      exact isStrictSigmaQ_of_isPiQ hPi
  | succ k =>
      simp only [exBlock, QForm.ex.injEq] at hk
      subst hk
      simp only [IsQFree, Bool.and_eq_true] at hB
      refine ⟨k, openQ k B ψ, ?_, (hasRank_openQ hB.1 o k ψ).2 hpi, lcQ_openQ hB.2 k ψ hlc⟩
      rw [openQ_exBlock, Nat.zero_add]

/-- A locally closed formula of syntactic `Π^q_o` rank (a strict `Σ^q_{o+1}` formula with an
empty block) lies in the oracle class `Σ^q_o ∪ Π^q_o`. -/
theorem isSigOrPi_of_isStrictSigmaQ_zero {o : Nat} {ψ : QForm} (hpi : hasPiRank o ψ = true)
    (hlc : lcQ 0 ψ = true) : isSigOrPi o ψ = true := by
  simp only [isSigOrPi, IsPiQ, hpi, hlc, Bool.and_self, Bool.or_true]

/-! ## Section 4: Abstract Quantified Propositional Proof Systems and Polynomial Simulation -/

/-- A sound quantified propositional sequent calculus with a size measure on proofs. Soundness is
required for sequents of locally closed formulas. -/
structure QPCSystem where
  -- Proofs of the sequent `Γ ⊢ Δ`.
  Proof : List QForm → List QForm → Type
  -- Size of a proof.
  size : {Γ Δ : List QForm} → Proof Γ Δ → Nat
  -- Every proof of a sequent of locally closed formulas proves a valid sequent.
  sound : ∀ {Γ Δ : List QForm}, Proof Γ Δ →
    (∀ γ ∈ Γ, lcQ 0 γ = true) → (∀ δ ∈ Δ, lcQ 0 δ = true) → SeqValid Γ Δ

/-- `Q` polynomially simulates `P` on the sequents satisfying `C`: every `P`-proof of such a
sequent is translated into a `Q`-proof of the same sequent of size at most `c · (s + 1)^k`. -/
def PSimOn (C : List QForm → List QForm → Prop) (Q P : QPCSystem) : Prop :=
  ∃ c k : Nat, ∀ (Γ Δ : List QForm), C Γ Δ → ∀ π : P.Proof Γ Δ,
    ∃ π' : Q.Proof Γ Δ, Q.size π' ≤ c * (P.size π + 1) ^ k

/-- Polynomial equivalence on the sequents satisfying `C`. -/
def PEquivOn (C : List QForm → List QForm → Prop) (Q P : QPCSystem) : Prop :=
  PSimOn C Q P ∧ PSimOn C P Q

/-- Polynomial simulation is reflexive. -/
theorem pSimOn_refl (C : List QForm → List QForm → Prop) (P : QPCSystem) : PSimOn C P P :=
  ⟨1, 1, fun _ _ _ π => ⟨π, by simp only [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩⟩

/-- Restricting the sequent class preserves polynomial simulation. -/
theorem pSimOn_mono {C D : List QForm → List QForm → Prop} (hCD : ∀ Γ Δ, D Γ Δ → C Γ Δ)
    {Q P : QPCSystem} (h : PSimOn C Q P) : PSimOn D Q P := by
  obtain ⟨c, k, h⟩ := h
  exact ⟨c, k, fun Γ Δ hD π => h Γ Δ (hCD Γ Δ hD) π⟩

private theorem poly_comp_bound (c₁ k₁ c₂ k₂ s t u : Nat) (ht : t ≤ c₂ * (s + 1) ^ k₂)
    (hu : u ≤ c₁ * (t + 1) ^ k₁) :
    u ≤ (c₁ * (c₂ + 1) ^ k₁) * (s + 1) ^ (k₂ * k₁) := by
  have h1 : t + 1 ≤ (c₂ + 1) * (s + 1) ^ k₂ := by
    have hpos : 1 ≤ (s + 1) ^ k₂ := Nat.one_le_pow _ _ (Nat.succ_pos s)
    calc t + 1 ≤ c₂ * (s + 1) ^ k₂ + (s + 1) ^ k₂ := Nat.add_le_add ht hpos
      _ = (c₂ + 1) * (s + 1) ^ k₂ := by rw [Nat.add_mul, Nat.one_mul]
  calc u ≤ c₁ * (t + 1) ^ k₁ := hu
    _ ≤ c₁ * ((c₂ + 1) * (s + 1) ^ k₂) ^ k₁ :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h1 _)
    _ = (c₁ * (c₂ + 1) ^ k₁) * (s + 1) ^ (k₂ * k₁) := by
        rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_assoc]

/-- Polynomial simulation is transitive. -/
theorem pSimOn_trans {C : List QForm → List QForm → Prop} {R Q P : QPCSystem}
    (h₁ : PSimOn C R Q) (h₂ : PSimOn C Q P) : PSimOn C R P := by
  obtain ⟨c₁, k₁, h₁⟩ := h₁
  obtain ⟨c₂, k₂, h₂⟩ := h₂
  refine ⟨c₁ * (c₂ + 1) ^ k₁, k₂ * k₁, fun Γ Δ hC π => ?_⟩
  obtain ⟨π', hπ'⟩ := h₂ Γ Δ hC π
  obtain ⟨π'', hπ''⟩ := h₁ Γ Δ hC π'
  exact ⟨π'', poly_comp_bound c₁ k₁ c₂ k₂ _ _ _ hπ' hπ''⟩

/-- Polynomial equivalence is symmetric. -/
theorem pEquivOn_symm {C : List QForm → List QForm → Prop} {Q P : QPCSystem}
    (h : PEquivOn C Q P) : PEquivOn C P Q :=
  ⟨h.2, h.1⟩

/-- Polynomial equivalence is transitive. -/
theorem pEquivOn_trans {C : List QForm → List QForm → Prop} {R Q P : QPCSystem}
    (h₁ : PEquivOn C R Q) (h₂ : PEquivOn C Q P) : PEquivOn C R P :=
  ⟨pSimOn_trans h₁.1 h₂.1, pSimOn_trans h₂.2 h₁.2⟩

/-- A polynomial simulation transports superpolynomial lower bounds: if every `Q`-proof of the
sequents in a family is large, then so is every `P`-proof, up to the simulation polynomial. -/
theorem pSimOn_transfers_lower_bounds {C : List QForm → List QForm → Prop} {Q P : QPCSystem}
    (h : PSimOn C Q P) : ∃ c k : Nat, ∀ (Γ Δ : List QForm), C Γ Δ → ∀ L : Nat,
      (∀ π' : Q.Proof Γ Δ, L < Q.size π') → ∀ π : P.Proof Γ Δ, L < c * (P.size π + 1) ^ k := by
  obtain ⟨c, k, h⟩ := h
  refine ⟨c, k, fun Γ Δ hC L hL π => ?_⟩
  obtain ⟨π', hπ'⟩ := h Γ Δ hC π
  exact Nat.lt_of_lt_of_le (hL π') hπ'

/-! ## Section 5: The Systems `G_i^*`, `G_i`, `G` as Instances -/

/-- Tree-like `G_i^*` as a `QPCSystem` with size `gStarSize`. -/
def gStarSys (i : Nat) : QPCSystem where
  Proof := GStarProof i
  size := gStarSize
  sound := fun π hΓ hΔ => gStarProof_sound π hΓ hΔ

/-- DAG `G_i` as a `QPCSystem` with size `gDagSize`. -/
def gDagSys (i : Nat) : QPCSystem where
  Proof := GDAGProof i
  size := gDagSize
  sound := fun π _ _ => gDagProof_sound π

/-- Full `G` (unrestricted cut) as a `QPCSystem` with size `gDagSize`. -/
def fullGSys : QPCSystem where
  Proof := FullGProof
  size := gDagSize
  sound := fun π _ _ => gDagProof_sound π

/-- The class of all sequents. -/
def AllSeq : List QForm → List QForm → Prop := fun _ _ => True

/-- The class of sequents of `Σ^q_i ∪ Π^q_i` formulas, on which DAG `G_i` operates. -/
def RankSeq (i : Nat) : List QForm → List QForm → Prop :=
  fun Γ Δ => allSigOrPi i Γ = true ∧ allSigOrPi i Δ = true

/-- `G_j^*` simulates `G_i^*` for `i ≤ j` with identical proof size. -/
theorem gStar_rank_sim {i j : Nat} (hij : i ≤ j) : PSimOn AllSeq (gStarSys j) (gStarSys i) :=
  ⟨1, 1, fun Γ Δ _ (π : GStarProof i Γ Δ) => ⟨gStarMonoRank hij π, by
    show gStarSize (gStarMonoRank hij π) ≤ 1 * (gStarSize π + 1) ^ 1
    rw [gStar_mono_rank]; simp only [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩⟩

/-- `G_j` simulates `G_i` for `i ≤ j` with identical proof size. -/
theorem gDag_rank_sim {i j : Nat} (hij : i ≤ j) : PSimOn AllSeq (gDagSys j) (gDagSys i) :=
  ⟨1, 1, fun Γ Δ _ (π : GDAGProof i Γ Δ) => ⟨gDagMonoRank hij π, by
    show gDagSize (gDagMonoRank hij π) ≤ 1 * (gDagSize π + 1) ^ 1
    rw [gDag_mono_rank]; simp only [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩⟩

/-- DAG `G_i` simulates tree-like `G_i^*` on `Σ^q_i ∪ Π^q_i` sequents with identical size. -/
theorem gDag_sim_gStar (i : Nat) : PSimOn (RankSeq i) (gDagSys i) (gStarSys i) :=
  ⟨1, 1, fun Γ Δ hC (π : GStarProof i Γ Δ) => ⟨gStarToGDag π hC.1 hC.2, by
    show gDagSize (gStarToGDag π hC.1 hC.2) ≤ 1 * (gStarSize π + 1) ^ 1
    rw [(gStar_to_gDag_size π hC.1 hC.2).1]
    simp only [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩⟩

/-- Tree-like `G_{i+1}^*` simulates DAG `G_i` with a quartic blow-up. -/
theorem gStarSucc_sim_gDag (i : Nat) : PSimOn AllSeq (gStarSys (i + 1)) (gDagSys i) :=
  ⟨17300, 4, fun Γ Δ _ (π : GDAGProof i Γ Δ) => ⟨gDagToNextGStar π, gDag_to_next_gStar_size π⟩⟩

/-- Full `G` simulates every `G_i` with identical size. -/
theorem fullG_sim_gDag (i : Nat) : PSimOn AllSeq fullGSys (gDagSys i) :=
  ⟨1, 1, fun Γ Δ _ (π : GDAGProof i Γ Δ) => ⟨gDagToFullG π, by
    show gDagSize (gDagToFullG π) ≤ 1 * (gDagSize π + 1) ^ 1
    rw [gDag_to_fullG]; simp only [Nat.pow_one, Nat.one_mul]; exact Nat.le_succ _⟩⟩

/-- **The polynomial simulation chain of the Krajíček–Pudlák hierarchy.** On `Σ^q_i ∪ Π^q_i`
sequents, `G_i^* ≤_p G_i ≤_p G_{i+1}^* ≤_p G_{i+1} ≤_p G`, and each family is monotone in the
rank. -/
theorem g_hierarchy_chain (i : Nat) :
    PSimOn (RankSeq i) (gDagSys i) (gStarSys i) ∧
    PSimOn AllSeq (gStarSys (i + 1)) (gDagSys i) ∧
    PSimOn (RankSeq i) (gStarSys (i + 1)) (gStarSys i) ∧
    PSimOn (RankSeq i) (gDagSys (i + 1)) (gDagSys i) ∧
    PSimOn (RankSeq i) fullGSys (gStarSys i) ∧
    PSimOn AllSeq fullGSys (gDagSys i) :=
  ⟨gDag_sim_gStar i, gStarSucc_sim_gDag i,
    pSimOn_trans (pSimOn_mono (fun _ _ _ => trivial) (gStarSucc_sim_gDag i)) (gDag_sim_gStar i),
    pSimOn_mono (fun _ _ _ => trivial) (gDag_rank_sim (Nat.le_succ i)),
    pSimOn_trans (pSimOn_mono (fun _ _ _ => trivial) (fullG_sim_gDag i)) (gDag_sim_gStar i),
    fullG_sim_gDag i⟩

/-- **Level collapse.** If `G_i^*` polynomially simulates `G_{i+1}^*` on a class `C` of
`Σ^q_i ∪ Π^q_i` sequents, then `G_i^*`, `G_i`, and `G_{i+1}^*` are pairwise polynomially
equivalent on `C`. -/
theorem g_level_collapse {i : Nat} {C : List QForm → List QForm → Prop}
    (hC : ∀ Γ Δ, C Γ Δ → RankSeq i Γ Δ) (h : PSimOn C (gStarSys i) (gStarSys (i + 1))) :
    PEquivOn C (gStarSys i) (gDagSys i) ∧ PEquivOn C (gDagSys i) (gStarSys (i + 1)) ∧
    PEquivOn C (gStarSys i) (gStarSys (i + 1)) := by
  have h1 : PSimOn C (gDagSys i) (gStarSys i) := pSimOn_mono hC (gDag_sim_gStar i)
  have h2 : PSimOn C (gStarSys (i + 1)) (gDagSys i) :=
    pSimOn_mono (fun _ _ _ => trivial) (gStarSucc_sim_gDag i)
  have h3 : PSimOn C (gStarSys i) (gDagSys i) := pSimOn_trans h h2
  have h4 : PSimOn C (gDagSys i) (gStarSys (i + 1)) := pSimOn_trans h1 h
  exact ⟨⟨h3, h1⟩, ⟨h4, h2⟩, ⟨h, pSimOn_trans h2 h1⟩⟩

/-- Every system in the hierarchy proves only valid sequents of locally closed formulas. -/
theorem g_hierarchy_sound (i : Nat) {Γ Δ : List QForm} (hΓ : ∀ γ ∈ Γ, lcQ 0 γ = true)
    (hΔ : ∀ δ ∈ Δ, lcQ 0 δ = true) :
    (GStarProof i Γ Δ → SeqValid Γ Δ) ∧ (GDAGProof i Γ Δ → SeqValid Γ Δ) ∧
    (FullGProof Γ Δ → SeqValid Γ Δ) :=
  ⟨fun π => (gStarSys i).sound π hΓ hΔ, fun π => (gDagSys i).sound π hΓ hΔ,
    fun π => fullGSys.sound π hΓ hΔ⟩

/-! ## Section 6: Links to Frege and Extended Frege -/

/-- **Bottom of the hierarchy (published results, re-exported).** `G_0` is polynomially
equivalent to Frege and `G_1^*` is polynomially equivalent to Extended Frege; this statement
packages `g0_p_equiv_ef_frege` and `g1Star_p_equiv_ef` for use alongside the chain above. -/
theorem kp_bottom_levels_frege_ef :
    (∀ (n : Nat) {Γ Δ : List QForm} (π : GDAGProof 0 Γ Δ),
      ∃ d : PNP.ExtendedFregeTFNPWitnessing.EFDeriv ([] : List (FregeFormula n))
          (qToFrege n (seqToForm Γ Δ)),
        d.extCount = 0 ∧ d.size ≤ 5 * g0SchemaMax * gDagSize π + g0SchemaMax) ∧
    (∀ {n : Nat} {hyps : List (FregeFormula n)} {goal : FregeFormula n}
      (d : PNP.ExtendedFregeTFNPWitnessing.EFDeriv hyps goal),
      ∃ p : GStarProof 1 (hyps.map fregeToQForm) [fregeToQForm goal],
        gStarStepCount p ≤ 14 * d.size + 1) ∧
    (∀ (n : Nat) {Γ Δ : List QForm}, allSigOrPi 0 Γ = true → allSigOrPi 0 Δ = true →
      ∀ (π : GStarProof 1 Γ Δ),
      ∃ d : PNP.ExtendedFregeTFNPWitnessing.EFDeriv ([] : List (FregeFormula n))
          (qToFrege n (seqToForm Γ Δ)),
        d.size ≤ (33 * g1SchemaMax + 1) * gStarSize π) :=
  ⟨g0_p_equiv_ef_frege.2.2.1, g1Star_p_equiv_ef.1, g1Star_p_equiv_ef.2.2.1⟩

end PNP.KrajicekPudlakQPC
