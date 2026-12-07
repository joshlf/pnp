import PNP.EqualityTransport

/-!
# Bounded-Quantifier Proof Rules in Open Heyting Arithmetic (`PNP.BoundedErasure`)

This module establishes the primitive order and bounded-quantifier proof rules
inside the open-parameter Heyting theory `H` that drive `PNP.BoundedDecidability`
and `PNP.BoundedTranslation`:

1. **Order-atom axioms (`not_lt_zero`, `lt_successor_self`, `lt_successor_split`,
   `guard_equiv`):** Proves `¬(s < 0)`, `s < s + 1`, the successor split
   `s < t + 1 ↔ s < t ∨ s = t` (transferred from quantifier-free `Peano`
   provability via `qfSchema`), and equivalence of guarded disjunction
   `¬(s < t) ∨ P` with implication `s < t → P`.
2. **Bounded-quantifier definitions and recursion (`ball`, `bex`, `bex_zero`,
   `ball_zero`, `bex_successor`, `ball_successor`):** Defines implication-based
   `ball A t := ∀ x < t, A(x)` and `bex A t := ∃ x < t, A(x)`, proves base cases
   at `0`, and splits both quantifiers at `t + 1` using `EqualityTransport`
   without assuming decidability of the matrix `A`.

All equalities distinguish syntactic term rewriting (`Rew`) from object-level
arithmetic equality (`eqI`).
-/
set_option maxHeartbeats 2000000
namespace PNP.BoundedErasure
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure PNP.EqualityTransport

/-! ## Order Atoms and Rewrite Laws -/

/-- Object-language strict-order atomic formula `s < t` in intuitionistic
arithmetic syntax. -/
abbrev ltI {ξ : Type*} {n : Nat} (s t : Semiterm ℒₒᵣ ξ n) : Semiformulaᵢ ℒₒᵣ ξ n :=
  .rel Language.ORing.Rel.lt ![s,t]

/-- Rewriting commutes with object-level equality atoms `eqI`. -/
@[simp] theorem rew_eqI {ξ ζ : Type*} {n m : Nat} (ω : Rew ℒₒᵣ ξ n ζ m)
    (s t : Semiterm ℒₒᵣ ξ n) : ω ▹ eqI s t = eqI (ω s) (ω t) := by
  simp [eqI, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]

/-- Rewriting commutes with object-level strict-order atoms `ltI`. -/
@[simp] theorem rew_ltI {ξ ζ : Type*} {n m : Nat} (ω : Rew ℒₒᵣ ξ n ζ m)
    (s t : Semiterm ℒₒᵣ ξ n) : ω ▹ ltI s t = ltI (ω s) (ω t) := by
  simp [ltI, Semiformulaᵢ.rew_rel, Matrix.fun_eq_vec_two]

/-- Implication-based bounded universal `∀ x, x < t → A(x)`. Deliberately kept
distinct from the faithful NNF reading `∀ x, ¬(x < t) ∨ A(x)` until aligned via
`guard_equiv` and `BoundedTranslation.ball_alignment`. -/
def ball (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∀¹ (ltI #0 (Rew.bShift t) 🡒 A)

/-- Bounded existential `∃ x, x < t ∧ A(x)` in intuitionistic arithmetic syntax. -/
def bex (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  ∃¹ (ltI #0 (Rew.bShift t) ⋏ A)

/-- `H` proves that no term is strictly less than `0`. -/
theorem not_lt_zero (s : SyntacticTerm ℒₒᵣ) : H ⊢ ∼ltI s ‘0’ := by
  let A : ArithmeticSemisentence 1 := “¬#0 < 0”
  have hp : Peano ⊢ ∀¹* A := by
    apply complete.{0} Peano _
    intro V _ _
    simp [A, models_iff]
  have hi := qfSchema A (by simp [A]) hp ![s]
  simp [A, intuitionisticReading, Semiformula.Operator.lt_def, Rewriting.subst] at hi
  exact hi

/-- `H` proves `s < s + 1` for every term `s`. -/
theorem lt_successor_self (s : SyntacticTerm ℒₒᵣ) : H ⊢ ltI s ‘!!s + 1’ := by
  let A : ArithmeticSemisentence 1 := “#0 < #0 + 1”
  have hp : Peano ⊢ ∀¹* A := by
    apply complete.{0} Peano _
    intro V _ _
    simp [A, models_iff]
  have hi := qfSchema A (by simp [A]) hp ![s]
  simp [A, intuitionisticReading, Semiformula.Operator.lt_def, Rewriting.subst] at hi
  exact hi

private theorem nnfIff (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ ((∼P ⋎ Q) ⋏ (∼Q ⋎ P)) 🡒 (P 🡘 Q) := by
  apply OpenTheory.ofPure
  int_prover

/-- `H` proves the successor order decomposition `s < t + 1 ↔ s < t ∨ s = t`,
transferred from its quantifier-free `Peano` theorem via `qfSchema`. -/
theorem lt_successor_split (s t : SyntacticTerm ℒₒᵣ) :
    H ⊢ ltI s ‘!!t + 1’ 🡘 (ltI s t ⋎ eqI s t) := by
  let A : ArithmeticSemisentence 2 := “#0 < #1 + 1 ↔ (#0 < #1 ∨ #0 = #1)”
  have hp : Peano ⊢ ∀¹* A := by
    apply complete.{0} Peano _
    intro V _ _
    simpa [A, models_iff] using
      (fun bv : Fin 2 → V => (Arithmetic.lt_succ_iff_le (x := bv 0) (y := bv 1)).trans le_iff_lt_or_eq)
  have hi := qfSchema A (by simp [A]) hp ![s,t]
  simp [A, intuitionisticReading, Semiformula.Operator.lt_def,
    Semiformula.Operator.eq_def, Rewriting.subst, Semiformula.neg] at hi
  have core : H ⊢
      ((∼ltI s ‘!!t + 1’ ⋎ (ltI s t ⋎ eqI s t)) ⋏
        ((∼ltI s t ⋏ ∼eqI s t) ⋎ ltI s ‘!!t + 1’)) 🡒
        (ltI s ‘!!t + 1’ 🡘 (ltI s t ⋎ eqI s t)) := by
    apply OpenTheory.ofPure
    int_prover 2048
  exact Entailment.mdp core hi

/-- Guarded NNF disjunction `¬(s < t) ∨ P` and implication `s < t → P` are
provably equivalent in `H` using decidability of the atomic relation `s < t`. -/
theorem guard_equiv (s t : SyntacticTerm ℒₒᵣ) (P : Propositionᵢ ℒₒᵣ) :
    H ⊢ (∼ltI s t ⋎ P) 🡘 (ltI s t 🡒 P) := by
  have hd := atom_decidable Language.ORing.Rel.lt s t
  have core : H ⊢ (ltI s t ⋎ ∼ltI s t) 🡒
      ((∼ltI s t ⋎ P) 🡘 (ltI s t 🡒 P)) := by
    apply OpenTheory.ofPure
    int_prover
  exact Entailment.mdp core hd


/-! ## Shift Lemmas and Base/Successor Quantifier Rules -/

/-- Free-variable `shift` commutes with bound-variable `bShift` on terms. -/
@[simp] theorem shift_bshift (t : SyntacticTerm ℒₒᵣ) :
    Rew.shift (Rew.bShift t) = Rew.bShift (Rew.shift t) := by
  simpa only [Rew.q_shift] using
    (Rew.shift : Rew ℒₒᵣ Nat 0 Nat 0).q_comp_bShift_app t

/-- Free-variable `shift` distributes over single-term substitution `A/[t]`. -/
@[simp] theorem shift_subst (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    (Rewriting.shift A)/[Rew.shift t] = Rewriting.shift (A/[t]) := by
  simp only [Rewriting.subst, ← TransitiveRewriting.comp_app]
  apply Rewriting.smul_ext'
  ext i
  · have hi : i = 0 := Subsingleton.elim _ _
    subst i
    simp [Rew.comp_app]
  · simp [Rew.comp_app]

/-- Free-variable `shift` distributes over `ball A t`. -/
@[simp] theorem shift_ball (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (ball A t) = ball (Rewriting.shift A) (Rew.shift t) := by
  simp [ball, Rew.q_shift]

/-- Free-variable `shift` distributes over `bex A t`. -/
@[simp] theorem shift_bex (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    Rewriting.shift (bex A t) = bex (Rewriting.shift A) (Rew.shift t) := by
  simp [bex, Rew.q_shift]

/-- Empty bounded existential `(∃ x < 0, A(x)) ↔ ⊥`, valid for any matrix `A`. -/
theorem bex_zero (A : Semipropositionᵢ ℒₒᵣ 1) : H ⊢ bex A ‘0’ 🡘 ⊥ := by
  have hz := not_lt_zero (&0)
  have core : H ⊢ ∼ltI (&0) ‘0’ 🡒
      ((ltI (&0) ‘0’ ⋏ Rewriting.free A) 🡒 ⊥) := by
    apply OpenTheory.ofPure
    int_prover
  have hi := Entailment.mdp core hz
  have he : H ⊢ bex A ‘0’ 🡒 ⊥ := by
    apply OpenTheory.existsElim
    simpa [bex, Rewriting.subst] using hi
  exact Entailment.E_intro he Entailment.efq

/-- Empty bounded universal `(∀ x < 0, A(x)) ↔ ⊤`, valid for any matrix `A`. -/
theorem ball_zero (A : Semipropositionᵢ ℒₒᵣ 1) : H ⊢ ball A ‘0’ 🡘 ⊤ := by
  have hz := not_lt_zero (&0)
  have core : H ⊢ ∼ltI (&0) ‘0’ 🡒 (ltI (&0) ‘0’ 🡒 Rewriting.free A) := by
    apply OpenTheory.ofPure
    int_prover
  have hi := Entailment.mdp core hz
  have hu : H ⊢ ball A ‘0’ := by
    apply OpenTheory.generalize
    simpa [ball, Rewriting.subst] using hi
  have hb : H ⊢ ⊤ 🡒 ball A ‘0’ := Entailment.C_of_conseq hu
  exact Entailment.E_intro (Entailment.C_of_conseq Entailment.verum) hb


/-- Introduction rule for `bex A t` from a witness term `s` satisfying
`s < t ∧ A(s)`. -/
theorem bex_intro (A : Semipropositionᵢ ℒₒᵣ 1) (t s : SyntacticTerm ℒₒᵣ) :
    H ⊢ (ltI s t ⋏ A/[s]) 🡒 bex A t := by
  have h := OpenTheory.existsIntro (T := H) (ltI #0 (Rew.bShift t) ⋏ A) s
  simpa [bex, Rewriting.subst] using h

/-- Specialization rule for `ball A t` at a term `s`: `(∀ x < t, A(x)) → s < t → A(s)`. -/
theorem ball_specialize (A : Semipropositionᵢ ℒₒᵣ 1) (t s : SyntacticTerm ℒₒᵣ) :
    H ⊢ ball A t 🡒 (ltI s t 🡒 A/[s]) := by
  have h := OpenTheory.forallSpecialize (T := H) (ltI #0 (Rew.bShift t) 🡒 A) s
  simpa [ball, Rewriting.subst] using h


private theorem exForward (L L₀ E X Y V : Propositionᵢ ℒₒᵣ) :
    H ⊢ (L 🡒 L₀ ⋎ E) 🡒 (E 🡒 X 🡒 Y) 🡒 ((L₀ ⋏ X) 🡒 V) 🡒
      ((L ⋏ X) 🡒 (V ⋎ Y)) := by
  open Entailment FiniteContext in
    apply deduct'
    apply deduct
    apply deduct
    apply deduct
    let Γ : List (Propositionᵢ ℒₒᵣ) :=
      [L ⋏ X, (L₀ ⋏ X) 🡒 V, E 🡒 X 🡒 Y, L 🡒 L₀ ⋎ E]
    change Γ ⊢[H] V ⋎ Y
    have hsplit : Γ ⊢[H] L 🡒 L₀ ⋎ E := FiniteContext.by_axm (by simp [Γ])
    have hd : Γ ⊢[H] L₀ ⋎ E := mdp hsplit
      (K_left (FiniteContext.by_axm (by simp [Γ]) : Γ ⊢[H] L ⋏ X))
    have h₀ : Γ ⊢[H] L₀ 🡒 V ⋎ Y := by
      apply deduct
      have hx : (L₀ :: Γ) ⊢[H] X := K_right (FiniteContext.by_axm (by simp [Γ]) : (L₀ :: Γ) ⊢[H] L ⋏ X)
      have hi : (L₀ :: Γ) ⊢[H] (L₀ ⋏ X) 🡒 V := FiniteContext.by_axm (by simp [Γ])
      have hl : (L₀ :: Γ) ⊢[H] L₀ := FiniteContext.by_axm (by simp)
      exact A_intro_left (mdp hi (K_intro hl hx))
    have he : Γ ⊢[H] E 🡒 V ⋎ Y := by
      apply deduct
      have hx : (E :: Γ) ⊢[H] X := K_right (FiniteContext.by_axm (by simp [Γ]) : (E :: Γ) ⊢[H] L ⋏ X)
      have hi : (E :: Γ) ⊢[H] E 🡒 X 🡒 Y := FiniteContext.by_axm (by simp [Γ])
      have he : (E :: Γ) ⊢[H] E := FiniteContext.by_axm (by simp)
      exact A_intro_right (mdp (mdp hi he) hx)
    exact mdp (CA_of_C_of_C h₀ he) hd

private theorem restrictEx (L₀ L X : Propositionᵢ ℒₒᵣ) :
    H ⊢ (L₀ 🡒 L) 🡒 ((L₀ ⋏ X) 🡒 (L ⋏ X)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem endpointEx (L X V : Propositionᵢ ℒₒᵣ) :
    H ⊢ L 🡒 ((L ⋏ X) 🡒 V) 🡒 (X 🡒 V) := by
  apply OpenTheory.ofPure
  int_prover

/-- Successor splitting law for bounded existentials:
`(∃ x < t + 1, A(x)) ↔ (∃ x < t, A(x)) ∨ A(t)`, holding for any matrix `A`
without decidability hypotheses. -/
theorem bex_successor (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ bex A ‘!!t + 1’ 🡘 (bex A t ⋎ A/[t]) := by
  have hs := lt_successor_split (&0) (Rew.shift t)
  have heq : H ⊢ eqI (&0) (Rew.shift t) 🡒
      (Rewriting.free A 🡘 Rewriting.shift (A/[t])) := by
    simpa using substitute_eq (Rewriting.shift A) (&0) (Rew.shift t)
  have hin : H ⊢ (ltI (&0) (Rew.shift t) ⋏ Rewriting.free A) 🡒
      bex (Rewriting.shift A) (Rew.shift t) := by
    simpa using bex_intro (Rewriting.shift A) (Rew.shift t) (&0)
  have hfLocal := Entailment.mdp (Entailment.mdp
    (Entailment.mdp (exForward _ _ _ _ _ _) (Entailment.C_of_E_mp hs)) (Entailment.C_trans heq Entailment.and₁)) hin
  have hf : H ⊢ bex A ‘!!t + 1’ 🡒 (bex A t ⋎ A/[t]) := by
    apply OpenTheory.existsElim
    simpa [bex] using hfLocal
  have hsub : H ⊢ ltI (&0) (Rew.shift t) 🡒 ltI (&0) ‘!!(Rew.shift t) + 1’ :=
    Entailment.C_trans Entailment.or₁ (Entailment.C_of_E_mpr hs)
  have hlocal := Entailment.mdp (restrictEx _ _ (Rewriting.free A)) hsub
  have hinc : H ⊢ bex A t 🡒 bex A ‘!!t + 1’ := by
    apply OpenTheory.existsImp
    simpa [bex] using hlocal
  have hlast := Entailment.mdp
    (Entailment.mdp (endpointEx _ _ _) (lt_successor_self t)) (bex_intro A ‘!!t + 1’ t)
  exact Entailment.E_intro hf (Entailment.CA_of_C_of_C hinc hlast)

private theorem restrictAll (L₀ L X : Propositionᵢ ℒₒᵣ) :
    H ⊢ (L₀ 🡒 L) 🡒 ((L 🡒 X) 🡒 (L₀ 🡒 X)) := by
  apply OpenTheory.ofPure
  int_prover

private theorem allBackward (L L₀ E X Y U : Propositionᵢ ℒₒᵣ) :
    H ⊢ (L 🡒 L₀ ⋎ E) 🡒 (U 🡒 L₀ 🡒 X) 🡒 (E 🡒 Y 🡒 X) 🡒
      ((U ⋏ Y) 🡒 L 🡒 X) := by
  open Entailment FiniteContext in
    apply deduct'
    apply deduct
    apply deduct
    apply deduct
    apply deduct
    let Γ : List (Propositionᵢ ℒₒᵣ) :=
      [L, U ⋏ Y, E 🡒 Y 🡒 X, U 🡒 L₀ 🡒 X, L 🡒 L₀ ⋎ E]
    change Γ ⊢[H] X
    have hsplit : Γ ⊢[H] L 🡒 L₀ ⋎ E := FiniteContext.by_axm (by simp [Γ])
    have hl : Γ ⊢[H] L := FiniteContext.by_axm (by simp [Γ])
    have hd : Γ ⊢[H] L₀ ⋎ E := mdp hsplit hl
    have h₀ : Γ ⊢[H] L₀ 🡒 X := by
      apply deduct
      have hu : (L₀ :: Γ) ⊢[H] U := K_left (FiniteContext.by_axm (by simp [Γ]) : (L₀ :: Γ) ⊢[H] U ⋏ Y)
      have hi : (L₀ :: Γ) ⊢[H] U 🡒 L₀ 🡒 X := FiniteContext.by_axm (by simp [Γ])
      have hl : (L₀ :: Γ) ⊢[H] L₀ := FiniteContext.by_axm (by simp)
      exact mdp (mdp hi hu) hl
    have he : Γ ⊢[H] E 🡒 X := by
      apply deduct
      have hy : (E :: Γ) ⊢[H] Y := K_right (FiniteContext.by_axm (by simp [Γ]) : (E :: Γ) ⊢[H] U ⋏ Y)
      have hi : (E :: Γ) ⊢[H] E 🡒 Y 🡒 X := FiniteContext.by_axm (by simp [Γ])
      have he : (E :: Γ) ⊢[H] E := FiniteContext.by_axm (by simp)
      exact mdp (mdp hi he) hy
    exact mdp (CA_of_C_of_C h₀ he) hd

/-- Successor splitting law for bounded universals:
`(∀ x < t + 1, A(x)) ↔ (∀ x < t, A(x)) ∧ A(t)`, using `substitute_eq` to
transport the endpoint case `x = t` in the reverse implication. -/
theorem ball_successor (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ ball A ‘!!t + 1’ 🡘 (ball A t ⋏ A/[t]) := by
  have hs := lt_successor_split (&0) (Rew.shift t)
  have hsub : H ⊢ ltI (&0) (Rew.shift t) 🡒 ltI (&0) ‘!!(Rew.shift t) + 1’ :=
    Entailment.C_trans Entailment.or₁ (Entailment.C_of_E_mpr hs)
  have hlocal := Entailment.mdp (restrictAll _ _ (Rewriting.free A)) hsub
  have hres : H ⊢ ball A ‘!!t + 1’ 🡒 ball A t := by
    apply OpenTheory.allImp
    simpa [ball] using hlocal
  have hlast : H ⊢ ball A ‘!!t + 1’ 🡒 A/[t] :=
    Entailment.mdp₁ (ball_specialize A ‘!!t + 1’ t)
      (Entailment.C_of_conseq (lt_successor_self t))
  have heq : H ⊢ eqI (&0) (Rew.shift t) 🡒
      (Rewriting.free A 🡘 Rewriting.shift (A/[t])) := by
    simpa using substitute_eq (Rewriting.shift A) (&0) (Rew.shift t)
  have hu : H ⊢ ball (Rewriting.shift A) (Rew.shift t) 🡒
      ltI (&0) (Rew.shift t) 🡒 Rewriting.free A := by
    simpa using ball_specialize (Rewriting.shift A) (Rew.shift t) (&0)
  have hbLocal := Entailment.mdp (Entailment.mdp
    (Entailment.mdp (allBackward _ _ _ _ _ _) (Entailment.C_of_E_mp hs)) hu) (Entailment.C_trans heq Entailment.and₂)
  have hb : H ⊢ (ball A t ⋏ A/[t]) 🡒 ball A ‘!!t + 1’ := by
    apply OpenTheory.forallUnder
    simpa [ball] using hbLocal
  exact Entailment.E_intro (Entailment.CK_of_C_of_C hres hlast) hb

end PNP.BoundedErasure
