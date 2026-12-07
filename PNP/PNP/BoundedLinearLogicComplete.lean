/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicFPEquiv
import PNP.BoundedLinearLogicNorm

/-!
# Completeness of Bounded Linear Logic for Polynomial Time (`PNP.BoundedLinearLogicComplete`)

This module proves that every polynomial-time `BinaryMachine` word function is computable in
second-order Bounded Linear Logic (`FP ⊆ BLL2`), the completeness half of the
Girard–Scedrov–Scott (1992, *Bounded linear logic: a modular approach to polynomial-time
computability*, Theoretical Computer Science 97(1), 1–66) characterization.

## Proof Route

Rather than re-compiling `BinaryMachine` transition tables into `BLL2` proof terms from scratch,
completeness is obtained from a structural embedding of Lafont's Soft Linear Logic:

1. **Soft derivations are bounded derivations (`sll_hasType_embeds`,
   `PNP.BoundedLinearLogicNorm`):** every `SLL2` derivation is a `BLL2` derivation of the same
   proof term at the uniform linear storage capacity `c(n) = n + R + 1`, where `R` bounds the
   multiplexing ranks of the program and `n` is the input-length resource variable.
2. **Soft-typed terms have no structural redexes (`bllStructStep_not_softTyped`):** contraction
   and digging redexes are ill-typed in `SLL2`, so on soft-typed terms `BLLStep` coincides with
   Lafont's `SLLStep` (`bllStep_of_softTyped`, `bllSteps_of_softTyped`) and `BLL2` normal forms
   coincide with soft normal forms.
3. **`SLL2 ⊆ BLL2` (`inSLLComputable_implies_inBLLComputable`):** every `InSLLComputable`
   function is `InBLLComputable`, by the same closed program.
4. **`FP ⊆ BLL2` (`bmPolyTimeFn_implies_bllComputable`):** composition with Lafont's published
   completeness theorem `bmPolyTimeFn_to_inSLLComputable`.

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic
open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Soft-Typed Terms Have No Structural Redexes -/

/-- Every element of a soft-typed list of proof terms is soft-typed. -/
private theorem hasTypeList_position {e : SLLTerm} (post : List SLLTerm) :
    ∀ (pre : List SLLTerm) {Γ : LinCtx} {As : List SLLTy},
      HasTypeList Γ (pre ++ e :: post) As → ∃ Γ' A, HasType Γ' e A
  | [], _, _, h => by
      cases h with
      | cons _ he _ => exact ⟨_, _, he⟩
  | _ :: pre, _, _, h => by
      cases h with
      | cons _ _ hrest => exact hasTypeList_position post pre hrest

/-- **Soft-Typed Terms Have No Structural Redexes:** contraction, digging, and head-merging
redexes are ill-typed in `SLL2`, so no structural step applies to a soft-typed proof term. -/
theorem bllStructStep_not_softTyped {t t' : BLLTerm} (hs : BLLStructStep t t') :
    ∀ {Γ : LinCtx} {A : SLLTy}, HasType Γ t A → False := by
  induction hs with
  | root hr =>
      intro Γ A ht
      cases hr with
      | contrBox _ =>
          cases ht with
          | forallE S hu => cases hu
      | digBox _ =>
          cases ht with
          | forallE S hu => cases hu
      | mergeContr _ _ _ =>
          cases ht with
          | forallE S hu => cases hu
      | mergeDig _ _ _ =>
          cases ht with
          | forallE S hu => cases hu
  | stepLetUnitL _ ih =>
      intro Γ A ht
      cases ht with
      | unitE _ h1 _ => exact ih h1
  | stepLetUnitR _ ih =>
      intro Γ A ht
      cases ht with
      | unitE _ _ h2 => exact ih h2
  | stepLam _ ih =>
      intro Γ A ht
      cases ht with
      | lolliI h1 => exact ih h1
  | stepAppL _ ih =>
      intro Γ A ht
      cases ht with
      | lolliE _ h1 _ => exact ih h1
  | stepAppR _ ih =>
      intro Γ A ht
      cases ht with
      | lolliE _ _ h2 => exact ih h2
  | stepPairL _ ih =>
      intro Γ A ht
      cases ht with
      | tensorI _ h1 _ => exact ih h1
  | stepPairR _ ih =>
      intro Γ A ht
      cases ht with
      | tensorI _ _ h2 => exact ih h2
  | stepLetPairL _ ih =>
      intro Γ A ht
      cases ht with
      | tensorE _ h1 _ => exact ih h1
  | stepLetPairR _ ih =>
      intro Γ A ht
      cases ht with
      | tensorE _ _ h2 => exact ih h2
  | stepInl _ ih =>
      intro Γ A ht
      cases ht with
      | oplusIL h1 => exact ih h1
  | stepInr _ ih =>
      intro Γ A ht
      cases ht with
      | oplusIR h1 => exact ih h1
  | stepCaseEnv _ ih =>
      intro Γ A ht
      cases ht with
      | oplusE _ _ henv _ _ =>
          obtain ⟨_, _, he⟩ := hasTypeList_position _ _ henv
          exact ih he
  | stepCaseScrut _ ih =>
      intro Γ A ht
      cases ht with
      | oplusE _ h0 _ _ _ => exact ih h0
  | stepCaseL _ ih =>
      intro Γ A ht
      cases ht with
      | oplusE _ _ _ hu₁ _ => exact ih hu₁
  | stepCaseR _ ih =>
      intro Γ A ht
      cases ht with
      | oplusE _ _ _ _ hu₂ => exact ih hu₂
  | stepTLam _ ih =>
      intro Γ A ht
      cases ht with
      | forallI h1 => exact ih h1
  | stepTApp _ ih =>
      intro Γ A ht
      cases ht with
      | forallE S h1 => exact ih h1
  | stepPromoteArgs _ ih =>
      intro Γ A ht
      cases ht with
      | softProm hargs _ =>
          obtain ⟨_, _, he⟩ := hasTypeList_position _ _ hargs
          exact ih he
  | stepPromoteBody _ ih =>
      intro Γ A ht
      cases ht with
      | softProm _ hv => exact ih hv
  | stepBangScrut _ ih =>
      intro Γ A ht
      cases ht with
      | multiplex _ _ hz _ => exact ih hz
  | stepBangBody _ ih =>
      intro Γ A ht
      cases ht with
      | multiplex _ _ _ hu => exact ih hu

/-- On soft-typed terms, every `BLLStep` is one of Lafont's `SLLStep`s. -/
theorem bllStep_of_softTyped {Γ : LinCtx} {t t' : BLLTerm} {A : SLLTy} (ht : HasType Γ t A)
    (hs : BLLStep t t') : SLLStep t t' := by
  rcases hs.soft_or_struct with h | h
  · exact h.toSLLStep
  · exact (bllStructStep_not_softTyped h ht).elim

/-- On soft-typed terms, every `BLL2` reduction sequence is a soft reduction sequence. -/
theorem bllSteps_of_softTyped {t t' : BLLTerm} {n : Nat} (hs : BLLSteps t n t') :
    ∀ {Γ : LinCtx} {A : SLLTy}, HasType Γ t A → SLLSteps t n t' := by
  induction hs with
  | refl _ =>
      intro Γ A _
      exact .refl _
  | step h1 _ ih =>
      intro Γ A ht
      have hstep := bllStep_of_softTyped ht h1
      exact .step hstep (ih (sllStep_preserves_typing.1 hstep ht))

/-- Every `BLL2` normal form is a soft normal form. -/
theorem bllNormal_isNormal {t : BLLTerm} (hn : BLLNormal t) : IsNormal t :=
  fun t' hs => hn t' (sllStep_toBLLStep hs)

/-! ## Section 2: `SLL2 ⊆ BLL2` and `FP ⊆ BLL2` -/

/-- **`SLL2 ⊆ BLL2` (`inSLLComputable_implies_inBLLComputable`):** every word function
computable in Lafont's Soft Linear Logic is computable in Bounded Linear Logic by the same
closed proof term, typed at the uniform linear storage capacity `n + R + 1`, where `R` is the
maximal multiplexing rank of the program and `n` is the input-length resource variable. -/
theorem inSLLComputable_implies_inBLLComputable (F : SLLWord → SLLWord)
    (hF : InSLLComputable F) : InBLLComputable F := by
  obtain ⟨d_in, d_out, P, hP, hval⟩ := hF
  let c : ResPoly := ResPoly.var 0 + ResPoly.const (maxRank P + 1)
  have hc₁ : ResPolyLe 1 c := by
    intro ρ
    simp only [c, ResPoly.eval_add, ResPoly.eval_var, ResPoly.eval_const, ResPoly.eval_one]
    omega
  have hcn : ResPolyLe (ResPoly.var 0) c := by
    intro ρ
    simp only [c, ResPoly.eval_add, ResPoly.eval_var, ResPoly.eval_const]
    omega
  have hcR : ResPolyLe (ResPoly.const (maxRank P)) c := by
    intro ρ
    simp only [c, ResPoly.eval_add, ResPoly.eval_var, ResPoly.eval_const]
    omega
  have hP' := (sll_hasType_embeds hc₁ hcR).1 hP (Nat.le_refl _)
  have hty : softTy c (.lolli (SoftLinearLogic.iterBang d_in WordSLL) (WordSLLAt d_out)) =
      .lolli (iterBang c d_in (WordBLL c)) (WordBLLAt d_out c) := by
    simp only [softTy, softTy_iterBang, softTy_wordSLL, softTy_wordSLLAt]
  rw [hty] at hP'
  refine ⟨d_in, d_out, c, c, P, softWeight c P, hc₁, hcn, hP', fun w nf hred hnf => ?_⟩
  have ht0 : HasType [] (.app P (promoteWordSLL d_in w)) (WordSLLAt d_out) :=
    .lolliE .nil hP (promoteWordSLL_hasType d_in w)
  obtain ⟨n, hs⟩ := hred
  have hs' := bllSteps_of_softTyped hs ht0
  have heq := sllNormalize_eq_of_steps ht0 hs' (bllNormal_isNormal hnf)
  rw [← heq]
  exact hval w

/-- **Completeness (`bmPolyTimeFn_implies_bllComputable`, `FP ⊆ BLL2`):** every polynomial-time
`BinaryMachine` word function is computable by a closed second-order Bounded Linear Logic proof
term. -/
theorem bmPolyTimeFn_implies_bllComputable (F : SLLWord → SLLWord) (hF : BMPolyTimeFn F) :
    InBLLComputable F :=
  inSLLComputable_implies_inBLLComputable F (bmPolyTimeFn_to_inSLLComputable F hF)

end PNP.BoundedLinearLogic
