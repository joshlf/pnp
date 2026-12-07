import PNP.BoundedErasure
import PNP.OpenInduction

/-!
# Uniform bounded-quantifier decidability in Heyting arithmetic

This module proves `bounded_decidable`: inside the intuitionistic first-order
arithmetic theory `H`, universal decidability of a one-variable matrix `A`
(`∀¹ (A ⋎ ∼A)`) entails decidability of both bounded quantifiers `ball A t` and
`bex A t` for any term `t`.

The induction formula (`accumulator A`) keeps `∀¹ (A ⋎ ∼A)` as an explicit
hypothesis and shifts all free parameters of `A` above variable `&0` before
binding `&0` as the induction variable. Induction therefore varies only the
upper bound while holding every parameter of `A` fixed.
-/
set_option maxHeartbeats 2000000
namespace PNP.BoundedDecidability
open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic
open scoped FFL.FirstOrder FFL.FirstOrder.Arithmetic
open PNP.StandardRoot PNP.LJPropositional PNP.TranslationErasure PNP.BoundedErasure

/-- Intuitionistic decidability (excluded middle instance) `A ⋎ ∼A` for an
arithmetic semiproposition `A`. -/
abbrev decI {n : Nat} (A : Semipropositionᵢ ℒₒᵣ n) := A ⋎ ∼A

/-- Target implication at upper bound `t`: if `A` is universally decidable,
then both the bounded universal formula `ball A t` and the bounded existential
formula `bex A t` are decidable. -/
def claim (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) : Propositionᵢ ℒₒᵣ :=
  (∀¹ decI A) 🡒 (decI (ball A t) ⋏ decI (bex A t))

/-- One-variable induction formula obtained by shifting every free parameter of
`A` out of slot `&0`, stating `claim (Rewriting.shift A) (&0)`, and binding
`&0` with `Rew.fix`. Consequently, substituting a term `t` replaces only the
upper bound and never captures or alters parameters of `A`. -/
def accumulator (A : Semipropositionᵢ ℒₒᵣ 1) : Semipropositionᵢ ℒₒᵣ 1 :=
  Rew.fix ▹ claim (Rewriting.shift A) (&0)

/-- Rewriting a closed-bound formula `ball A t` distributes over the matrix
(via `ω.q`) and the bound term `t`. -/
@[simp] theorem rew_ball (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ)
    (ω : Rew ℒₒᵣ Nat 0 Nat 0) :
    ω ▹ ball A t = ball (ω.q ▹ A) (ω t) := by
  simp [BoundedErasure.ball, ω.q_comp_bShift_app]

/-- Rewriting `bex A t` distributes over the matrix (via `ω.q`) and the bound
term `t`. -/
@[simp] theorem rew_bex (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ)
    (ω : Rew ℒₒᵣ Nat 0 Nat 0) :
    ω ▹ bex A t = bex (ω.q ▹ A) (ω t) := by
  simp [bex, ω.q_comp_bShift_app]

/-- Rewriting `claim A t` distributes over the matrix (via `ω.q`) and the bound
term `t`. -/
@[simp] theorem rew_claim (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ)
    (ω : Rew ℒₒᵣ Nat 0 Nat 0) :
    ω ▹ claim A t = claim (ω.q ▹ A) (ω t) := by
  simp [claim, decI]

/-- Opening the bound variable of `accumulator A` recovers
`claim (Rewriting.shift A) (&0)`. -/
@[simp] theorem accumulator_free (A : Semipropositionᵢ ℒₒᵣ 1) :
    Rewriting.free (accumulator A) = claim (Rewriting.shift A) (&0) := by
  simp [accumulator, Rewriting.free, ← TransitiveRewriting.comp_app]

/-- Substituting any term `t` into `accumulator A` restores the unshifted
matrix `A` and installs `t` as the bound, yielding `claim A t`. -/
@[simp] theorem accumulator_subst (A : Semipropositionᵢ ℒₒᵣ 1)
    (t : SyntacticTerm ℒₒᵣ) : (accumulator A)/[t] = claim A t := by
  unfold accumulator Rewriting.subst
  rw [← TransitiveRewriting.comp_app, rew_claim]
  have hq : ((Rew.subst ![t]).comp Rew.fix).q.comp Rew.shift =
      (Rew.id : Rew ℒₒᵣ Nat 1 Nat 1) := by
    ext i
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      simp [Rew.comp_app]
    · simp [Rew.comp_app]
  simp only [Rewriting.shift, ← TransitiveRewriting.comp_app, hq,
    ReflectiveRewriting.id_app]
  simp [Rew.comp_app]

/-- Opening the successor-substituted formula `(accumulator A) ⇜ ![‘#0 + 1’]`
yields `claim (Rewriting.shift A) ‘&0 + 1’`, aligning the inductive step with
`accumulator_free`. -/
@[simp] theorem accumulator_step_free (A : Semipropositionᵢ ℒₒᵣ 1) :
    Rewriting.free ((accumulator A) ⇜ ![‘#0 + 1’]) =
      claim (Rewriting.shift A) ‘&0 + 1’ := by
  unfold accumulator Rewriting.subst Rewriting.free
  rw [← TransitiveRewriting.comp_app, ← TransitiveRewriting.comp_app, rew_claim]
  have hq : ((Rew.free.comp (Rew.subst ![‘#0 + 1’])).comp Rew.fix).q.comp Rew.shift =
      (Rew.shift : Rew ℒₒᵣ Nat 1 Nat 1) := by
    ext i
    · have hi : i = 0 := Fin.eq_zero i
      subst i
      simp [Rew.comp_app]
    · simp [Rew.comp_app]
  simp only [Rewriting.shift, ← TransitiveRewriting.comp_app, hq]
  simp [Rew.comp_app]

private theorem dec_equiv (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ (P 🡘 Q) 🡒 (decI Q 🡒 decI P) := by
  apply OpenTheory.ofPure
  simp only [decI]
  int_prover

private theorem dec_and (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ decI P 🡒 decI Q 🡒 decI (P ⋏ Q) := by
  apply OpenTheory.ofPure
  simp only [decI]
  int_prover

private theorem dec_or (P Q : Propositionᵢ ℒₒᵣ) :
    H ⊢ decI P 🡒 decI Q 🡒 decI (P ⋎ Q) := by
  apply OpenTheory.ofPure
  simp only [decI]
  int_prover

private theorem base (A : Semipropositionᵢ ℒₒᵣ 1) : H ⊢ claim A ‘0’ := by
  have dt : H ⊢ decI (⊤ : Propositionᵢ ℒₒᵣ) := Entailment.A_intro_left Entailment.verum
  have df : H ⊢ decI (⊥ : Propositionᵢ ℒₒᵣ) := by
    apply OpenTheory.ofPure
    simp only [decI]
    int_prover
  have ha := Entailment.mdp (Entailment.mdp (dec_equiv _ _) (ball_zero A)) dt
  have he := Entailment.mdp (Entailment.mdp (dec_equiv _ _) (bex_zero A)) df
  exact Entailment.C_of_conseq (Entailment.K_intro ha he)

private theorem step (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ claim A t 🡒 claim A ‘!!t + 1’ := by
  have da : H ⊢ (∀¹ decI A) 🡒 decI (A/[t]) := by
    simpa [decI] using OpenTheory.forallSpecialize (T := H) (decI A) t
  have hu := Entailment.mdp (dec_equiv _ _) (ball_successor A t)
  have he := Entailment.mdp (dec_equiv _ _) (bex_successor A t)
  open Entailment FiniteContext in
    apply deduct'
    apply deduct
    let D := ∀¹ decI A
    let U := decI (ball A t)
    let E := decI (bex A t)
    let Γ : List (Propositionᵢ ℒₒᵣ) := [D, D 🡒 U ⋏ E]
    change Γ ⊢[H] decI (ball A ‘!!t + 1’) ⋏ decI (bex A ‘!!t + 1’)
    have hd : Γ ⊢[H] D := FiniteContext.by_axm (by simp [Γ])
    have hs : Γ ⊢[H] U ⋏ E := mdp (FiniteContext.by_axm (by simp [Γ])) hd
    have hx : Γ ⊢[H] decI (A/[t]) := mdp (FiniteContext.of da) hd
    have hdu : Γ ⊢[H] decI (ball A t ⋏ A/[t]) :=
      mdp (mdp (FiniteContext.of (dec_and _ _)) (K_left hs)) hx
    have hde : Γ ⊢[H] decI (bex A t ⋎ A/[t]) :=
      mdp (mdp (FiniteContext.of (dec_or _ _)) (K_right hs)) hx
    exact K_intro (mdp (FiniteContext.of hu) hdu) (mdp (FiniteContext.of he) hde)

/-- Uniform bounded-search decidability in Heyting arithmetic `H`: proved by
parameterized open induction on `accumulator A`, keeping every free parameter
of `A` fixed while inducting on the upper bound up to `t`. -/
theorem bounded_decidable (A : Semipropositionᵢ ℒₒᵣ 1) (t : SyntacticTerm ℒₒᵣ) :
    H ⊢ (∀¹ (A ⋎ ∼A)) 🡒
      ((ball A t ⋎ ∼ball A t) ⋏ (bex A t ⋎ ∼bex A t)) := by
  have hb : H ⊢ (accumulator A)/[‘0’] := by simpa using base A
  have hs : H ⊢ ∀¹ ((accumulator A) 🡒 ((accumulator A) ⇜ ![‘#0 + 1’])) := by
    apply OpenTheory.generalize
    simpa using step (Rewriting.shift A) (&0)
  have hind := PNP.OpenInduction.open_induction (accumulator A)
  have hall := Entailment.mdp (Entailment.mdp hind hb) hs
  simpa [claim, decI] using OpenTheory.specialize hall t

end PNP.BoundedDecidability
