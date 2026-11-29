/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicNorm

/-!
# Confluence of Bounded Linear Logic Cut-Elimination (`PNP.BoundedLinearLogicConfluence`)

This module proves local confluence, Church–Rosser confluence, and unique normal forms for
cut-elimination `BLLStep` of second-order Bounded Linear Logic (`BLL2`, Girard, Scedrov, and
Scott 1992) on well-typed proof terms.

## Main Components

1. **Multi-Step Reduction Algebra (`BLLReducesTo`, `BLLJoin`):**
   Reflexivity, transitivity, and congruence of `BLLReducesTo` under arbitrary step-compatible
   term contexts (`bllReducesTo_congr`) and list contexts (`BLLListCtx`), and the joinability
   relation `BLLJoin`.
2. **Stability under Renaming and Substitution:**
   `BLLStep` commutes with parallel substitution (`bllStep_subst`) and renaming
   (`bllStep_rename`), and substitution is monotone in the substituted terms
   (`bllReducesTo_subst_pointwise`).
3. **Typability of Subterms (`BLLTypedAt`):**
   The context-length-indexed typability predicate `BLLTypedAt n t` is closed under immediate
   subterms and under `BLLStep`, and yields the linearity and closedness side conditions of
   every root contraction.
4. **Critical Pairs (`bllJoin_root_step`):**
   Every root contraction (the nine soft contractions shared with `SLLStep` and the four
   structural contractions `contrBox`, `digBox`, `mergeContr`, `mergeDig`) is joinable with
   every other step out of the same term.
5. **Local Confluence (`bllStep_local_confluent`):**
   The diamond completion of any two steps out of a well-typed term, by induction on the
   congruence closure `CongStep`.
6. **Confluence and Unique Normal Forms (`bllStep_confluent`, `bllStep_unique_nf`):**
   Newman's lemma combining `bllStep_local_confluent` with the strictly decreasing potential
   `bllStep_potential_lt`, yielding Church–Rosser confluence and uniqueness of `BLLNormal` forms.
-/

set_option autoImplicit false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic

/-! ## Section 1: Multi-Step Reduction Algebra -/

/-- Reflexivity of multi-step reduction. -/
theorem bllReducesTo_refl (t : BLLTerm) : BLLReducesTo t t :=
  ⟨0, .refl t⟩

/-- A single `BLLStep` is a multi-step reduction. -/
theorem bllReducesTo_of_step {t t' : BLLTerm} (h : BLLStep t t') : BLLReducesTo t t' :=
  ⟨1, bllSteps_single h⟩

/-- Transitivity of multi-step reduction. -/
theorem bllReducesTo_trans {t₁ t₂ t₃ : BLLTerm} (h₁ : BLLReducesTo t₁ t₂)
    (h₂ : BLLReducesTo t₂ t₃) : BLLReducesTo t₁ t₃ := by
  obtain ⟨m, hm⟩ := h₁
  obtain ⟨n, hn⟩ := h₂
  exact ⟨m + n, bllSteps_trans hm hn⟩

/-- Multi-step congruence: a term context `f` mapping steps to steps maps reductions to
reductions. -/
theorem bllReducesTo_congr (f : BLLTerm → BLLTerm)
    (hf : ∀ {a b : BLLTerm}, BLLStep a b → BLLStep (f a) (f b)) {t t' : BLLTerm}
    (h : BLLReducesTo t t') : BLLReducesTo (f t) (f t') := by
  obtain ⟨n, hn⟩ := h
  induction hn with
  | refl _ =>
      exact bllReducesTo_refl _
  | step hs _ ih =>
      exact bllReducesTo_trans (bllReducesTo_of_step (hf hs)) ih

/-- Joinability `BLLJoin t₁ t₂`: the terms `t₁` and `t₂` reduce to a common term. -/
def BLLJoin (t₁ t₂ : BLLTerm) : Prop :=
  ∃ t₃, BLLReducesTo t₁ t₃ ∧ BLLReducesTo t₂ t₃

/-- Joinability is reflexive. -/
theorem bllJoin_refl (t : BLLTerm) : BLLJoin t t :=
  ⟨t, bllReducesTo_refl t, bllReducesTo_refl t⟩

/-- Joinability is symmetric. -/
theorem BLLJoin.symm {t₁ t₂ : BLLTerm} (h : BLLJoin t₁ t₂) : BLLJoin t₂ t₁ := by
  obtain ⟨t₃, h₁, h₂⟩ := h
  exact ⟨t₃, h₂, h₁⟩

/-- Two terms stepping to a common term in one step each are joinable. -/
theorem bllJoin_of_steps {t₁ t₂ t₃ : BLLTerm} (h₁ : BLLStep t₁ t₃) (h₂ : BLLStep t₂ t₃) :
    BLLJoin t₁ t₂ :=
  ⟨t₃, bllReducesTo_of_step h₁, bllReducesTo_of_step h₂⟩

/-- Joinability is preserved by every step-compatible term context. -/
theorem BLLJoin.congr (f : BLLTerm → BLLTerm)
    (hf : ∀ {a b : BLLTerm}, BLLStep a b → BLLStep (f a) (f b)) {t₁ t₂ : BLLTerm}
    (h : BLLJoin t₁ t₂) : BLLJoin (f t₁) (f t₂) := by
  obtain ⟨t₃, h₁, h₂⟩ := h
  exact ⟨f t₃, bllReducesTo_congr f hf h₁, bllReducesTo_congr f hf h₂⟩

/-- A list context `F` is step-compatible when rewriting a single element of its argument list
by a `BLLStep` is a `BLLStep`. -/
def BLLListCtx (F : List BLLTerm → BLLTerm) : Prop :=
  ∀ (pre post : List BLLTerm) {a b : BLLTerm},
    BLLStep a b → BLLStep (F (pre ++ a :: post)) (F (pre ++ b :: post))

/-- The shared environment of a `caseSum` is a step-compatible list context. -/
theorem bllListCtx_caseEnv (t u₁ u₂ : BLLTerm) :
    BLLListCtx (fun env => .caseSum env t u₁ u₂) :=
  fun _ _ _ _ h => .stepCaseEnv h

/-- The argument list of a `promote` is a step-compatible list context. -/
theorem bllListCtx_promote (v : BLLTerm) : BLLListCtx (fun args => .promote args v) :=
  fun _ _ _ _ h => .stepPromoteArgs h

/-- Two decompositions of one list around a distinguished element either coincide or address
two distinct positions, one strictly before the other. -/
theorem list_position_cases {α : Type} :
    ∀ {pre post pre' post' : List α} {e e' : α}, pre ++ e :: post = pre' ++ e' :: post' →
      (pre = pre' ∧ e = e' ∧ post = post') ∨
      (∃ mid, pre' = pre ++ e :: mid ∧ post = mid ++ e' :: post') ∨
      (∃ mid, pre = pre' ++ e' :: mid ∧ post' = mid ++ e :: post)
  | [], _, [], _, _, _, h => by
      injection h with h₁ h₂
      exact .inl ⟨rfl, h₁, h₂⟩
  | [], _, _ :: pre', _, _, _, h => by
      injection h with h₁ h₂
      subst h₁
      exact .inr (.inl ⟨pre', rfl, h₂⟩)
  | _ :: pre, _, [], _, _, _, h => by
      injection h with h₁ h₂
      subst h₁
      exact .inr (.inr ⟨pre, rfl, h₂.symm⟩)
  | _ :: pre, _, _ :: pre', _, _, _, h => by
      injection h with h₁ h₂
      subst h₁
      rcases list_position_cases h₂ with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · exact .inl ⟨rfl, rfl, rfl⟩
      · exact .inr (.inl ⟨mid, rfl, rfl⟩)
      · exact .inr (.inr ⟨mid, rfl, rfl⟩)

/-- Diamond completion for two steps inside one step-compatible list context: steps at distinct
positions commute, and steps at the same position are joined by the supplied element-level
completion `hsame`. -/
theorem bllListCtx_join {F : List BLLTerm → BLLTerm} (hF : BLLListCtx F)
    {pre post pre' post' : List BLLTerm} {e e₁ e' e₂ : BLLTerm}
    (hl : pre ++ e :: post = pre' ++ e' :: post')
    (h₁ : BLLStep e e₁) (h₂ : BLLStep e' e₂)
    (hsame : ∀ {x : BLLTerm}, BLLStep e x → BLLJoin e₁ x) :
    BLLJoin (F (pre ++ e₁ :: post)) (F (pre' ++ e₂ :: post')) := by
  rcases list_position_cases hl with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
  · exact (hsame h₂).congr (fun x => F (pre ++ x :: post)) (fun hs => hF pre post hs)
  · have hleft := hF (pre ++ e₁ :: mid) post' h₂
    have hright := hF pre (mid ++ e₂ :: post') h₁
    simp only [List.append_assoc, List.cons_append] at hleft
    simp only [List.append_assoc, List.cons_append]
    exact bllJoin_of_steps hleft hright
  · have hleft := hF pre' (mid ++ e₁ :: post) h₂
    have hright := hF (pre' ++ e₂ :: mid) post h₁
    simp only [List.append_assoc, List.cons_append] at hright
    simp only [List.append_assoc, List.cons_append]
    exact bllJoin_of_steps hleft hright

/-! ## Section 2: Stability of `BLLStep` under Renaming and Substitution -/

/-- `substList` distributes over list concatenation. -/
theorem substList_append (σ : Nat → BLLTerm) :
    ∀ xs ys : List BLLTerm, substList σ (xs ++ ys) = substList σ xs ++ substList σ ys
  | [], _ => rfl
  | x :: xs, ys => by
      simp only [List.cons_append, substList, substList_append σ xs ys]

/-- Head merging commutes with parallel substitution: the merged box body is sealed. -/
theorem subst_mergeHead (σ : Nat → BLLTerm) (bs : List BLLTerm) (w : BLLTerm)
    (rest : List BLLTerm) (v : BLLTerm) :
    subst σ (mergeHead bs w rest v) = mergeHead (substList σ bs) w (substList σ rest) v := by
  simp only [mergeHead, subst, substList_append, substList_length]

/-- Structural root contractions are stable under parallel substitution. -/
theorem bllStructRoot_subst {t t' : BLLTerm} (h : BLLStructRoot t t') (σ : Nat → BLLTerm) :
    BLLStructRoot (subst σ t) (subst σ t') := by
  cases h with
  | contrBox hc =>
      exact .contrBox hc
  | digBox hc =>
      exact .digBox hc
  | @mergeContr bs rest w v hw hv h0 =>
      show BLLStructRoot (bllContr (.promote (.promote (substList σ bs) w :: substList σ rest) v))
        (bllContr (subst σ (mergeHead bs w rest v)))
      rw [subst_mergeHead]
      exact .mergeContr (by simpa using hw) (by simpa using hv) h0
  | @mergeDig bs rest w v hw hv h0 =>
      show BLLStructRoot (bllDig (.promote (.promote (substList σ bs) w :: substList σ rest) v))
        (bllDig (subst σ (mergeHead bs w rest v)))
      rw [subst_mergeHead]
      exact .mergeDig (by simpa using hw) (by simpa using hv) h0

/-- Structural steps are stable under parallel substitution. -/
theorem bllStructStep_subst {t t' : BLLTerm} (h : BLLStructStep t t') :
    ∀ σ : Nat → BLLTerm, BLLStructStep (subst σ t) (subst σ t') := by
  induction h with
  | root hr =>
      intro σ
      exact .root (bllStructRoot_subst hr σ)
  | stepLetUnitL _ ih =>
      intro σ
      exact .stepLetUnitL (ih σ)
  | stepLetUnitR _ ih =>
      intro σ
      exact .stepLetUnitR (ih σ)
  | stepLam _ ih =>
      intro σ
      exact .stepLam (ih _)
  | stepAppL _ ih =>
      intro σ
      exact .stepAppL (ih σ)
  | stepAppR _ ih =>
      intro σ
      exact .stepAppR (ih σ)
  | stepPairL _ ih =>
      intro σ
      exact .stepPairL (ih σ)
  | stepPairR _ ih =>
      intro σ
      exact .stepPairR (ih σ)
  | stepLetPairL _ ih =>
      intro σ
      exact .stepLetPairL (ih σ)
  | stepLetPairR _ ih =>
      intro σ
      exact .stepLetPairR (ih _)
  | stepInl _ ih =>
      intro σ
      exact .stepInl (ih σ)
  | stepInr _ ih =>
      intro σ
      exact .stepInr (ih σ)
  | stepCaseEnv _ ih =>
      intro σ
      simp only [subst, substList_append, substList]
      exact .stepCaseEnv (ih σ)
  | stepCaseScrut _ ih =>
      intro σ
      exact .stepCaseScrut (ih σ)
  | stepCaseL hs _ =>
      intro σ
      exact .stepCaseL hs
  | stepCaseR hs _ =>
      intro σ
      exact .stepCaseR hs
  | stepTLam _ ih =>
      intro σ
      exact .stepTLam (ih σ)
  | stepTApp _ ih =>
      intro σ
      exact .stepTApp (ih σ)
  | stepPromoteArgs _ ih =>
      intro σ
      simp only [subst, substList_append, substList]
      exact .stepPromoteArgs (ih σ)
  | stepPromoteBody hs _ =>
      intro σ
      exact .stepPromoteBody hs
  | stepBangScrut _ ih =>
      intro σ
      exact .stepBangScrut (ih σ)
  | stepBangBody _ ih =>
      intro σ
      exact .stepBangBody (ih _)

/-- `BLLStep` is stable under parallel substitution. -/
theorem bllStep_subst {t t' : BLLTerm} (h : BLLStep t t') (σ : Nat → BLLTerm) :
    BLLStep (subst σ t) (subst σ t') := by
  rcases BLLStep.soft_or_struct h with hs | hs
  · exact sllStep_toBLLStep (sllStep_subst.1 (BLLSoftStep.toSLLStep hs) σ)
  · exact BLLStructStep.toBLLStep (bllStructStep_subst hs σ)

/-- `BLLStep` is stable under renaming. -/
theorem bllStep_rename {t t' : BLLTerm} (h : BLLStep t t') (ρ : Nat → Nat) :
    BLLStep (rename ρ t) (rename ρ t') := by
  rw [rename_eq_subst.1 t ρ, rename_eq_subst.1 t' ρ]
  exact bllStep_subst h _

/-- Multi-step reduction is stable under renaming. -/
theorem bllReducesTo_rename {t t' : BLLTerm} (h : BLLReducesTo t t') (ρ : Nat → Nat) :
    BLLReducesTo (rename ρ t) (rename ρ t') :=
  bllReducesTo_congr (rename ρ) (fun hs => bllStep_rename hs ρ) h

/-- Lifting two pointwise-reducing substitutions across `k` binders preserves pointwise
reduction. -/
theorem bllReducesTo_liftSubst (k : Nat) {σ₁ σ₂ : Nat → BLLTerm}
    (h : ∀ x, BLLReducesTo (σ₁ x) (σ₂ x)) (x : Nat) :
    BLLReducesTo (liftSubst k σ₁ x) (liftSubst k σ₂ x) := by
  by_cases hx : x < k
  · simp only [liftSubst, hx, ↓reduceIte]
    exact bllReducesTo_refl _
  · simp only [liftSubst, hx, ↓reduceIte]
    exact bllReducesTo_rename (h (x - k)) _

/-- Parallel substitution is monotone in the substituted terms: pointwise reductions
`σ₁ x →* σ₂ x` lift to `subst σ₁ t →* subst σ₂ t`, and to every substituted list placed in a
step-compatible list context. -/
theorem bllReducesTo_subst_pointwise :
    (∀ (t : BLLTerm) {σ₁ σ₂ : Nat → BLLTerm}, (∀ x, BLLReducesTo (σ₁ x) (σ₂ x)) →
      BLLReducesTo (subst σ₁ t) (subst σ₂ t)) ∧
    (∀ (ts : List BLLTerm) {σ₁ σ₂ : Nat → BLLTerm}, (∀ x, BLLReducesTo (σ₁ x) (σ₂ x)) →
      ∀ (F : List BLLTerm → BLLTerm), BLLListCtx F → ∀ pre : List BLLTerm,
        BLLReducesTo (F (pre ++ substList σ₁ ts)) (F (pre ++ substList σ₂ ts))) := by
  apply SLLTerm.inductWithList
  · intro x σ₁ σ₂ h
    exact h x
  · intro σ₁ σ₂ _
    exact bllReducesTo_refl _
  · intro s u ihs ihu σ₁ σ₂ h
    exact bllReducesTo_trans
      (bllReducesTo_congr (fun x => .letUnit x (subst σ₁ u)) (fun hs => .stepLetUnitL hs) (ihs h))
      (bllReducesTo_congr (fun x => .letUnit (subst σ₂ s) x) (fun hs => .stepLetUnitR hs) (ihu h))
  · intro u ihu σ₁ σ₂ h
    exact bllReducesTo_congr (fun x => .lam x) (fun hs => .stepLam hs)
      (ihu (bllReducesTo_liftSubst 1 h))
  · intro u v ihu ihv σ₁ σ₂ h
    exact bllReducesTo_trans
      (bllReducesTo_congr (fun x => .app x (subst σ₁ v)) (fun hs => .stepAppL hs) (ihu h))
      (bllReducesTo_congr (fun x => .app (subst σ₂ u) x) (fun hs => .stepAppR hs) (ihv h))
  · intro u v ihu ihv σ₁ σ₂ h
    exact bllReducesTo_trans
      (bllReducesTo_congr (fun x => .pair x (subst σ₁ v)) (fun hs => .stepPairL hs) (ihu h))
      (bllReducesTo_congr (fun x => .pair (subst σ₂ u) x) (fun hs => .stepPairR hs) (ihv h))
  · intro s u ihs ihu σ₁ σ₂ h
    exact bllReducesTo_trans
      (bllReducesTo_congr (fun x => .letPair x (subst (liftSubst 2 σ₁) u))
        (fun hs => .stepLetPairL hs) (ihs h))
      (bllReducesTo_congr (fun x => .letPair (subst σ₂ s) x)
        (fun hs => .stepLetPairR hs) (ihu (bllReducesTo_liftSubst 2 h)))
  · intro s ihs σ₁ σ₂ h
    exact bllReducesTo_congr (fun x => .inl x) (fun hs => .stepInl hs) (ihs h)
  · intro s ihs σ₁ σ₂ h
    exact bllReducesTo_congr (fun x => .inr x) (fun hs => .stepInr hs) (ihs h)
  · intro env s u₁ u₂ ihe ihs _ _ σ₁ σ₂ h
    exact bllReducesTo_trans
      (ihe h (fun l => .caseSum l (subst σ₁ s) u₁ u₂) (bllListCtx_caseEnv _ u₁ u₂) [])
      (bllReducesTo_congr (fun x => .caseSum (substList σ₂ env) x u₁ u₂)
        (fun hs => .stepCaseScrut hs) (ihs h))
  · intro u ihu σ₁ σ₂ h
    exact bllReducesTo_congr (fun x => .tLam x) (fun hs => .stepTLam hs) (ihu h)
  · intro u ihu σ₁ σ₂ h
    exact bllReducesTo_congr (fun x => .tApp x) (fun hs => .stepTApp hs) (ihu h)
  · intro args v iha _ σ₁ σ₂ h
    exact iha h (fun l => .promote l v) (bllListCtx_promote v) []
  · intro r z u ihz ihu σ₁ σ₂ h
    exact bllReducesTo_trans
      (bllReducesTo_congr (fun x => .letBang r x (subst (liftSubst r σ₁) u))
        (fun hs => .stepBangScrut hs) (ihz h))
      (bllReducesTo_congr (fun x => .letBang r (subst σ₂ z) x)
        (fun hs => .stepBangBody hs) (ihu (bllReducesTo_liftSubst r h)))
  · intro σ₁ σ₂ _ F _ pre
    exact bllReducesTo_refl _
  · intro t ts iht ihts σ₁ σ₂ h F hF pre
    have hhead : BLLReducesTo (F (pre ++ subst σ₁ t :: substList σ₁ ts))
        (F (pre ++ subst σ₂ t :: substList σ₁ ts)) :=
      bllReducesTo_congr (fun x => F (pre ++ x :: substList σ₁ ts))
        (fun hs => hF pre (substList σ₁ ts) hs) (iht h)
    have htail := ihts h F hF (pre ++ [subst σ₂ t])
    simp only [List.append_assoc, List.singleton_append] at htail
    exact bllReducesTo_trans hhead htail

/-- Reduction of the substituted argument lifts through single-binder substitution. -/
theorem bllReducesTo_subst1 {v v' : BLLTerm} (h : BLLReducesTo v v') (u : BLLTerm) :
    BLLReducesTo (subst1 v u) (subst1 v' u) :=
  bllReducesTo_subst_pointwise.1 u (fun x => by
    cases x with
    | zero => exact h
    | succ _ => exact bllReducesTo_refl _)

/-- Reduction of either substituted component lifts through two-binder substitution. -/
theorem bllReducesTo_subst2 {v₁ v₁' v₂ v₂' : BLLTerm} (h₁ : BLLReducesTo v₁ v₁')
    (h₂ : BLLReducesTo v₂ v₂') (u : BLLTerm) :
    BLLReducesTo (subst2 v₁ v₂ u) (subst2 v₁' v₂' u) :=
  bllReducesTo_subst_pointwise.1 u (fun x => by
    cases x with
    | zero => exact h₁
    | succ y =>
        cases y with
        | zero => exact h₂
        | succ _ => exact bllReducesTo_refl _)

/-! ## Section 3: Reduction through Additive and Exponential Contractions -/

/-- Reduction of one list element lifts to every `caseSubstMap` environment lookup. -/
theorem bllReducesTo_getD_position {e e' : BLLTerm} (h : BLLReducesTo e e')
    (post : List BLLTerm) (v : BLLTerm) :
    ∀ (pre : List BLLTerm) (i : Nat),
      BLLReducesTo (caseSubstMap v (pre ++ e :: post) (i + 1))
        (caseSubstMap v (pre ++ e' :: post) (i + 1))
  | [], 0 => by
      simpa [caseSubstMap] using h
  | [], _ + 1 => by
      simp only [caseSubstMap, List.nil_append, List.getElem?_cons_succ]
      exact bllReducesTo_refl _
  | _ :: _, 0 => by
      simp only [caseSubstMap, List.cons_append, List.getElem?_cons_zero]
      exact bllReducesTo_refl _
  | _ :: pre, i + 1 => by
      simpa only [caseSubstMap, List.cons_append, List.getElem?_cons_succ] using
        bllReducesTo_getD_position h post v pre i

/-- A step in the shared environment lifts to the opened `caseSum` branch. -/
theorem bllReducesTo_substCase_env {e e' : BLLTerm} (h : BLLStep e e') (v : BLLTerm)
    (pre post : List BLLTerm) (u : BLLTerm) :
    BLLReducesTo (substCase v (pre ++ e :: post) u) (substCase v (pre ++ e' :: post) u) :=
  bllReducesTo_subst_pointwise.1 u (fun x => by
    cases x with
    | zero =>
        exact bllReducesTo_refl v
    | succ i =>
        exact bllReducesTo_getD_position (bllReducesTo_of_step h) post v pre i)

/-- A step in the injected payload lifts to the opened `caseSum` branch. -/
theorem bllReducesTo_substCase_payload {v v' : BLLTerm} (h : BLLStep v v')
    (env : List BLLTerm) (u : BLLTerm) :
    BLLReducesTo (substCase v env u) (substCase v' env u) :=
  bllReducesTo_subst_pointwise.1 u (fun x => by
    cases x with
    | zero =>
        exact bllReducesTo_of_step h
    | succ i =>
        exact bllReducesTo_refl (caseSubstMap v env (i + 1)))

/-- A step in the promoted body lifts to every copy substituted by `bangSubstMap`. -/
theorem bllReducesTo_bangSubstMap {v v' : BLLTerm} (h : BLLStep v v') (r m x : Nat) :
    BLLReducesTo (bangSubstMap r m v x) (bangSubstMap r m v' x) := by
  by_cases hx : x < r
  · simp only [bangSubstMap, hx, ↓reduceIte]
    exact bllReducesTo_of_step (bllStep_rename h _)
  · simp only [bangSubstMap, hx, ↓reduceIte]
    exact bllReducesTo_refl _

/-- A step in the merged head body lifts through `mergeSubstMap`. -/
theorem bllReducesTo_mergeSubstMap {w w' : BLLTerm} (h : BLLStep w w') (k x : Nat) :
    BLLReducesTo (mergeSubstMap k w x) (mergeSubstMap k w' x) := by
  cases x with
  | zero =>
      exact bllReducesTo_of_step h
  | succ i =>
      exact bllReducesTo_refl (.var (i + k))

/-- A step in one promoted argument is a step of the wrapped `letBang` chain. -/
theorem bllStep_wrapLetBangs_args (r : Nat) {a b : BLLTerm} (h : BLLStep a b)
    (post : List BLLTerm) (core : BLLTerm) :
    ∀ (pre : List BLLTerm) (depth : Nat),
      BLLStep (wrapLetBangs r depth (pre ++ a :: post) core)
        (wrapLetBangs r depth (pre ++ b :: post) core)
  | [], _ => by
      simp only [List.nil_append, wrapLetBangs]
      exact .stepBangScrut (bllStep_rename h _)
  | _ :: pre, depth => by
      simp only [List.cons_append, wrapLetBangs]
      exact .stepBangBody (bllStep_wrapLetBangs_args r h post core pre (depth + 1))

/-- Multi-step reduction of the core lifts through the wrapped `letBang` chain. -/
theorem bllReducesTo_wrapLetBangs_core (r : Nat) {core core' : BLLTerm}
    (h : BLLReducesTo core core') :
    ∀ (args : List BLLTerm) (depth : Nat),
      BLLReducesTo (wrapLetBangs r depth args core) (wrapLetBangs r depth args core')
  | [], _ => h
  | a :: rest, depth =>
      bllReducesTo_congr (fun x => .letBang r (rename (· + depth * r) a) x)
        (fun hs => .stepBangBody hs) (bllReducesTo_wrapLetBangs_core r h rest (depth + 1))

/-- The commuting conversion `commBangApp` pushes an application through a whole chain of
wrapped `letBang` binders. -/
theorem bllReducesTo_wrapLetBangs_commApp (r : Nat) :
    ∀ (depth : Nat) (args : List BLLTerm) (core v : BLLTerm),
      BLLReducesTo (.app (wrapLetBangs r depth args core) v)
        (wrapLetBangs r depth args (.app core (rename (· + args.length * r) v)))
  | _, [], core, v => by
      simp only [wrapLetBangs, List.length_nil, Nat.zero_mul, Nat.add_zero, rename_id_all.1]
      exact bllReducesTo_refl _
  | depth, s :: rest, core, v => by
      have ih := bllReducesTo_wrapLetBangs_commApp r (depth + 1) rest core (rename (· + r) v)
      have hren : rename (· + rest.length * r) (rename (· + r) v) =
          rename (· + (rest.length + 1) * r) v := by
        rw [rename_comp_all.1]
        apply rename_congr.1
        intro x
        rw [Nat.add_mul, Nat.one_mul]
        omega
      rw [hren] at ih
      exact bllReducesTo_trans (bllReducesTo_of_step (.root (.inl .commBangApp)))
        (bllReducesTo_congr (fun x => .letBang r _ x) (fun hs => .stepBangBody hs) ih)

/-- The commuting conversion `commBangPair` pushes a `letPair` through a whole chain of wrapped
`letBang` binders. -/
theorem bllReducesTo_wrapLetBangs_commPair (r : Nat) :
    ∀ (depth : Nat) (args : List BLLTerm) (core w : BLLTerm),
      BLLReducesTo (.letPair (wrapLetBangs r depth args core) w)
        (wrapLetBangs r depth args (.letPair core (rename (liftRen 2 (· + args.length * r)) w)))
  | _, [], core, w => by
      have hfun : liftRen 2 (· + ([] : List BLLTerm).length * r) = fun x => x := by
        funext x
        simp only [liftRen, List.length_nil, Nat.zero_mul, Nat.add_zero]
        split <;> omega
      simp only [wrapLetBangs, hfun, rename_id_all.1]
      exact bllReducesTo_refl _
  | depth, s :: rest, core, w => by
      have ih := bllReducesTo_wrapLetBangs_commPair r (depth + 1) rest core
        (rename (liftRen 2 (· + r)) w)
      have hren : rename (liftRen 2 (· + rest.length * r)) (rename (liftRen 2 (· + r)) w) =
          rename (liftRen 2 (· + (rest.length + 1) * r)) w := by
        rw [rename_comp_all.1]
        apply rename_congr.1
        intro x
        simp only [liftRen]
        by_cases hx : x < 2
        · simp [hx]
        · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
            show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, Nat.add_mul, Nat.one_mul]
          omega
      rw [hren] at ih
      exact bllReducesTo_trans (bllReducesTo_of_step (.root (.inl .commBangPair)))
        (bllReducesTo_congr (fun x => .letBang r _ x) (fun hs => .stepBangBody hs) ih)

/-- Critical pair of `commBangApp` against `betaBang` on the multiplexed function. -/
theorem bllJoin_commBangApp_betaBang {r : Nat} {args : List BLLTerm} {p u v : BLLTerm}
    (hocc : ∀ j < r, occCount j (.app u (rename (· + r) v)) ≤ 1)
    (hc : closedAt args.length p = true) :
    BLLJoin (.letBang r (.promote args p) (.app u (rename (· + r) v)))
      (.app (reduceBang r args p u) v) := by
  have hsub : subst (bangSubstMap r args.length p) (rename (· + r) v) =
      rename (· + args.length * r) v := by
    rw [subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1
    intro x
    simp only [bangSubstMap, show ¬ x + r < r by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact congrArg SLLTerm.var (by omega)
  have hb := BLLSoftRoot.betaBang (r := r) (args := args) (v := p)
    (u := .app u (rename (· + r) v)) hocc hc
  simp only [reduceBang, subst, hsub] at hb
  exact ⟨_, bllReducesTo_of_step (.root (.inl hb)),
    bllReducesTo_wrapLetBangs_commApp r 0 args _ v⟩

/-- A renamed term has zero free occurrences of any variable outside the range of the renaming. -/
theorem occCount_rename_miss :
    (∀ (t : BLLTerm) (ρ : Nat → Nat) (y : Nat), (∀ x, ρ x ≠ y) → occCount y (rename ρ t) = 0) ∧
    (∀ (ts : List BLLTerm) (ρ : Nat → Nat) (y : Nat),
      (∀ x, ρ x ≠ y) → occCountList y (renameList ρ ts) = 0) :=
  SLLTerm.inductWithList
    (fun x ρ y h => by simp [rename, occCount, beq_false_of_ne (fun he => h x he.symm)])
    (fun _ _ _ => rfl)
    (fun _ _ iht ihu ρ y h => by simp [rename, occCount, iht ρ y h, ihu ρ y h])
    (fun _ ihu ρ y h => ihu (liftRen 1 ρ) (y + 1) fun x => by
      simp only [liftRen]
      split
      · omega
      · exact fun he => h (x - 1) (by omega))
    (fun _ _ ihu ihv ρ y h => by simp [rename, occCount, ihu ρ y h, ihv ρ y h])
    (fun _ _ ihu ihv ρ y h => by simp [rename, occCount, ihu ρ y h, ihv ρ y h])
    (fun _ _ iht ihu ρ y h => by
      simp only [rename, occCount, iht ρ y h, Nat.zero_add]
      exact ihu (liftRen 2 ρ) (y + 2) fun x => by
        simp only [liftRen]
        split
        · omega
        · exact fun he => h (x - 2) (by omega))
    (fun _ iht ρ y h => iht ρ y h)
    (fun _ iht ρ y h => iht ρ y h)
    (fun _ _ _ _ ihe iht _ _ ρ y h => by simp [rename, occCount, ihe ρ y h, iht ρ y h])
    (fun _ ihu ρ y h => ihu ρ y h)
    (fun _ ihu ρ y h => ihu ρ y h)
    (fun _ _ iha _ ρ y h => iha ρ y h)
    (fun r _ _ ihz ihu ρ y h => by
      simp only [rename, occCount, ihz ρ y h, Nat.zero_add]
      exact ihu (liftRen r ρ) (y + r) fun x => by
        simp only [liftRen]
        split
        · omega
        · exact fun he => h (x - r) (by omega))
    (fun _ _ _ => rfl)
    (fun _ _ iht ihts ρ y h => by simp [renameList, occCountList, iht ρ y h, ihts ρ y h])

/-- Critical pair of `commBangPair` against `betaBang` on the multiplexed scrutinee. -/
theorem bllJoin_commBangPair_betaBang {r : Nat} {args : List BLLTerm} {p u w : BLLTerm}
    (hocc : ∀ j < r, occCount j (.letPair u (rename (liftRen 2 (· + r)) w)) ≤ 1)
    (hc : closedAt args.length p = true) :
    BLLJoin (.letBang r (.promote args p) (.letPair u (rename (liftRen 2 (· + r)) w)))
      (.letPair (reduceBang r args p u) w) := by
  have hsub : subst (liftSubst 2 (bangSubstMap r args.length p))
      (rename (liftRen 2 (· + r)) w) = rename (liftRen 2 (· + args.length * r)) w := by
    rw [subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1
    intro x
    simp only [liftRen, liftSubst]
    by_cases hx : x < 2
    · simp [hx]
    · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
        show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, bangSubstMap,
        show ¬ x - 2 + r < r by omega, Nat.add_sub_cancel, rename]
      exact congrArg SLLTerm.var (by omega)
  have hb := BLLSoftRoot.betaBang (r := r) (args := args) (v := p)
    (u := .letPair u (rename (liftRen 2 (· + r)) w)) hocc hc
  simp only [reduceBang, subst, hsub] at hb
  exact ⟨_, bllReducesTo_of_step (.root (.inl hb)),
    bllReducesTo_wrapLetBangs_commPair r 0 args _ w⟩

/-! ## Section 4: Typability of Subterms (`BLLTypedAt`) -/

/-- `BLLTypedAt n t`: the proof term `t` is `BLL2`-typable in some context of length `n`. -/
def BLLTypedAt (n : Nat) (t : BLLTerm) : Prop :=
  ∃ (Γ : BLLCtx) (A : BLLTy) (w : ResPoly), HasBLLType Γ t A w ∧ Γ.length = n

/-- Typability is preserved by `BLLStep` (subject reduction). -/
theorem BLLTypedAt.step {n : Nat} {t t' : BLLTerm} (h : BLLTypedAt n t) (hs : BLLStep t t') :
    BLLTypedAt n t' := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  obtain ⟨w', ht', _⟩ := bllStep_preserves_typing hs ht
  exact ⟨Γ, A, w', ht', hlen⟩

/-- Every free variable of a typable term occurs at most once. -/
theorem BLLTypedAt.occCount_le_one {n : Nat} {t : BLLTerm} (h : BLLTypedAt n t) (x : Nat) :
    occCount x t ≤ 1 := by
  obtain ⟨_, _, _, ht, _⟩ := h
  exact hasBLLType_occCount_le_one ht x

/-- A term typable in a context of length `n` has all free variables below `n`. -/
theorem BLLTypedAt.closed {n : Nat} {t : BLLTerm} (h : BLLTypedAt n t) :
    closedAt n t = true := by
  obtain ⟨_, _, _, ht, hlen⟩ := h
  rw [← hlen]
  exact (hasBLLType_occCount_and_closed.1 ht).2

/-- Every element of a typed term list is typable in a context of the same length. -/
theorem hasBLLTypeList_typedAt {e : BLLTerm} {post : List BLLTerm} :
    ∀ (pre : List BLLTerm) {Γ : BLLCtx} {As : List BLLTy} {w : ResPoly},
      HasBLLTypeList Γ (pre ++ e :: post) As w → BLLTypedAt Γ.length e
  | [], _, _, _, h => by
      rw [List.nil_append] at h
      cases h with
      | cons hsp he _ _ =>
          exact ⟨_, _, _, he, hsp.length_eq.1⟩
  | _ :: pre, _, _, _, h => by
      rw [List.cons_append] at h
      cases h with
      | cons hsp _ hts _ =>
          have ih := hasBLLTypeList_typedAt pre hts
          rw [hsp.length_eq.2] at ih
          exact ih

/-- Subterm typability for `letUnit`. -/
theorem BLLTypedAt.letUnit_inv {n : Nat} {t u : BLLTerm} (h : BLLTypedAt n (.letUnit t u)) :
    BLLTypedAt n t ∧ BLLTypedAt n u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | unitE hsp ht hu _ =>
      exact ⟨⟨_, _, _, ht, hsp.length_eq.1.trans hlen⟩, ⟨_, _, _, hu, hsp.length_eq.2.trans hlen⟩⟩

/-- Subterm typability for `lam`. -/
theorem BLLTypedAt.lam_inv {n : Nat} {u : BLLTerm} (h : BLLTypedAt n (.lam u)) :
    BLLTypedAt (n + 1) u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | lolliI hu _ =>
      exact ⟨_, _, _, hu, by rw [List.length_cons, hlen]⟩

/-- Subterm typability for `app`. -/
theorem BLLTypedAt.app_inv {n : Nat} {u v : BLLTerm} (h : BLLTypedAt n (.app u v)) :
    BLLTypedAt n u ∧ BLLTypedAt n v := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | lolliE hsp hu hv _ =>
      exact ⟨⟨_, _, _, hu, hsp.length_eq.1.trans hlen⟩, ⟨_, _, _, hv, hsp.length_eq.2.trans hlen⟩⟩

/-- Subterm typability for `pair`. -/
theorem BLLTypedAt.pair_inv {n : Nat} {u v : BLLTerm} (h : BLLTypedAt n (.pair u v)) :
    BLLTypedAt n u ∧ BLLTypedAt n v := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | tensorI hsp hu hv _ =>
      exact ⟨⟨_, _, _, hu, hsp.length_eq.1.trans hlen⟩, ⟨_, _, _, hv, hsp.length_eq.2.trans hlen⟩⟩

/-- Subterm typability for `letPair`. -/
theorem BLLTypedAt.letPair_inv {n : Nat} {t u : BLLTerm} (h : BLLTypedAt n (.letPair t u)) :
    BLLTypedAt n t ∧ BLLTypedAt (n + 2) u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | tensorE hsp ht hu _ =>
      refine ⟨⟨_, _, _, ht, hsp.length_eq.1.trans hlen⟩, ⟨_, _, _, hu, ?_⟩⟩
      rw [List.length_cons, List.length_cons, hsp.length_eq.2, hlen]

/-- Subterm typability for `inl`. -/
theorem BLLTypedAt.inl_inv {n : Nat} {t : BLLTerm} (h : BLLTypedAt n (.inl t)) :
    BLLTypedAt n t := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | oplusIL ht _ =>
      exact ⟨_, _, _, ht, hlen⟩

/-- Subterm typability for `inr`. -/
theorem BLLTypedAt.inr_inv {n : Nat} {t : BLLTerm} (h : BLLTypedAt n (.inr t)) :
    BLLTypedAt n t := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | oplusIR ht _ =>
      exact ⟨_, _, _, ht, hlen⟩

/-- Subterm typability for `caseSum`: the scrutinee and every environment entry are typable in
the ambient context, and both branches in their sealed `env.length + 1`-variable scope. -/
theorem BLLTypedAt.caseSum_inv {n : Nat} {env : List BLLTerm} {t u₁ u₂ : BLLTerm}
    (h : BLLTypedAt n (.caseSum env t u₁ u₂)) :
    BLLTypedAt n t ∧
      (∀ pre e post, env = pre ++ e :: post → BLLTypedAt n e) ∧
      BLLTypedAt (env.length + 1) u₁ ∧ BLLTypedAt (env.length + 1) u₂ := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | oplusE hsp ht henv hu₁ hu₂ _ =>
      have hl := henv.length_eq
      refine ⟨⟨_, _, _, ht, hsp.length_eq.1.trans hlen⟩, ?_, ⟨_, _, _, hu₁, ?_⟩,
        ⟨_, _, _, hu₂, ?_⟩⟩
      · intro pre e post heq
        subst heq
        have he := hasBLLTypeList_typedAt pre henv
        rw [hsp.length_eq.2, hlen] at he
        exact he
      · simp [hl]
      · simp [hl]

/-- Subterm typability for `tLam`. -/
theorem BLLTypedAt.tLam_inv {n : Nat} {u : BLLTerm} (h : BLLTypedAt n (.tLam u)) :
    BLLTypedAt n u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | forallI hu _ =>
      exact ⟨_, _, _, hu, by simpa [ctxTyShift0] using hlen⟩

/-- Subterm typability for `tApp`, covering type application, contraction `bllContr z`, and
digging `bllDig z` (whose operands `inr z` and `inl z` are typable as injections). -/
theorem BLLTypedAt.tApp_inv {n : Nat} {u : BLLTerm} (h : BLLTypedAt n (.tApp u)) :
    BLLTypedAt n u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | forallE _ hu _ =>
      exact ⟨_, _, _, hu, hlen⟩
  | contr _ _ hz _ _ _ _ =>
      exact ⟨_, .oplus .one _, _, .oplusIR hz (ResPolyLe.refl _), hlen⟩
  | dig _ _ hz _ _ _ _ =>
      exact ⟨_, .oplus _ .one, _, .oplusIL hz (ResPolyLe.refl _), hlen⟩

/-- Subterm typability for `promote`: every argument is typable in the ambient context, and the
body in its sealed `args.length`-variable scope. -/
theorem BLLTypedAt.promote_inv {n : Nat} {args : List BLLTerm} {v : BLLTerm}
    (h : BLLTypedAt n (.promote args v)) :
    (∀ pre e post, args = pre ++ e :: post → BLLTypedAt n e) ∧ BLLTypedAt args.length v := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | promote _ hargs hv _ =>
      have hl := hargs.length_eq
      refine ⟨?_, ⟨_, _, _, hv, ?_⟩⟩
      · intro pre e post heq
        subst heq
        have he := hasBLLTypeList_typedAt pre hargs
        rw [hlen] at he
        exact he
      · simpa using hl.symm

/-- Subterm typability for `letBang`. -/
theorem BLLTypedAt.letBang_inv {n r : Nat} {z u : BLLTerm} (h : BLLTypedAt n (.letBang r z u)) :
    BLLTypedAt n z ∧ BLLTypedAt (r + n) u := by
  obtain ⟨Γ, A, w, ht, hlen⟩ := h
  cases ht with
  | multiplex _ hsp hz _ hu _ =>
      refine ⟨⟨_, _, _, hz, hsp.length_eq.1.trans hlen⟩, ⟨_, _, _, hu, ?_⟩⟩
      rw [List.length_append, List.length_replicate, hsp.length_eq.2, hlen]

/-- The side conditions of the additive β-contractions for a branch typable in its sealed
`k + 1`-variable scope. -/
theorem BLLTypedAt.branch_conditions {k : Nat} {u : BLLTerm} (h : BLLTypedAt (k + 1) u) :
    occCount 0 u ≤ 1 ∧ (∀ i < k, occCount (i + 1) u ≤ 1) ∧ closedAt (k + 1) u = true :=
  ⟨h.occCount_le_one 0, fun i _ => h.occCount_le_one (i + 1), h.closed⟩

/-! ## Section 5: Critical Pairs and Local Confluence -/

/-- No `BLLStep` rewrites `.unitVal`. -/
theorem bllStep_unitVal_absurd {t' : BLLTerm} (h : BLLStep .unitVal t') : False := by
  cases h with
  | root hr =>
      rcases hr with hr | hr <;> cases hr

/-- No `BLLStep` rewrites a term without a root redex when it is `.lam`, `.pair`, `.inl`, `.inr`,
`.tLam`, or `.promote`. -/
theorem bllRoot_inert_absurd {t t' : BLLTerm} (hr : BLLRoot t t')
    (hshape :
      (∃ u, t = .lam u) ∨ (∃ u v, t = .pair u v) ∨ (∃ v, t = .inl v) ∨
      (∃ v, t = .inr v) ∨ (∃ u, t = .tLam u) ∨ (∃ args v, t = .promote args v)) :
    False := by
  rcases hshape with ⟨u, rfl⟩ | ⟨u, v, rfl⟩ | ⟨v, rfl⟩ | ⟨v, rfl⟩ | ⟨u, rfl⟩ | ⟨args, v, rfl⟩ <;>
    (rcases hr with hr | hr <;> cases hr)

/-- Joinability of a `mergeHead` structural contraction against any step inside its promoted
box. Parameterized over the outer operator `op` (`bllContr` or `bllDig`). -/
theorem bllJoin_mergeHead_step {n : Nat} (op : BLLTerm → BLLTerm)
    (hop : ∀ {a b : BLLTerm}, BLLStep a b → BLLStep (op a) (op b))
    (hop_typed : ∀ {z : BLLTerm}, BLLTypedAt n (op z) → BLLTypedAt n z)
    (hmerge : ∀ {bs rest : List BLLTerm} {w v : BLLTerm},
      closedAt bs.length w = true → closedAt (rest.length + 1) v = true → occCount 0 v ≤ 1 →
      BLLStep (op (.promote (.promote bs w :: rest) v)) (op (mergeHead bs w rest v)))
    {bs rest : List BLLTerm} {w v u₂ : BLLTerm}
    (ht : BLLTypedAt n (op (.promote (.promote bs w :: rest) v)))
    (hw : closedAt bs.length w = true) (hv : closedAt (rest.length + 1) v = true)
    (h0 : occCount 0 v ≤ 1)
    (hprom : BLLStep (.promote (.promote bs w :: rest) v) u₂) :
    BLLJoin (op (mergeHead bs w rest v)) (op u₂) := by
  generalize hargs_eq : (.promote bs w :: rest) = args at hprom
  cases hprom with
  | root hr =>
      exact False.elim (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
  | @stepPromoteArgs pre post a a' _ ha =>
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hargs_eq
          obtain ⟨rfl, rfl⟩ := hargs_eq
          cases ha with
          | root hr =>
              exact False.elim
                (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
          | @stepPromoteArgs bpre bpost b b' _ hbs =>
              have hlen : (bpre ++ b' :: bpost).length = (bpre ++ b :: bpost).length := by
                simp only [List.length_append, List.length_cons]
              have hleft : BLLStep (op (mergeHead (bpre ++ b :: bpost) w rest v))
                  (op (mergeHead (bpre ++ b' :: bpost) w rest v)) := by
                simp only [mergeHead, hlen, List.append_assoc, List.cons_append]
                exact hop (.stepPromoteArgs hbs)
              have hright : BLLStep (op (.promote (.promote (bpre ++ b' :: bpost) w :: rest) v))
                  (op (mergeHead (bpre ++ b' :: bpost) w rest v)) :=
                hmerge (by simpa [hlen] using hw) hv h0
              exact bllJoin_of_steps hleft hright
          | @stepPromoteBody _ _ w' hwstep =>
              have hwt := ((hop_typed ht).promote_inv.1 [] (.promote bs w) rest rfl).promote_inv.2
              have hw' := (hwt.step hwstep).closed
              have hbody : BLLReducesTo (subst (mergeSubstMap bs.length w) v)
                  (subst (mergeSubstMap bs.length w') v) :=
                bllReducesTo_subst_pointwise.1 v (fun x => bllReducesTo_mergeSubstMap hwstep bs.length x)
              have hleft : BLLReducesTo (op (mergeHead bs w rest v))
                  (op (mergeHead bs w' rest v)) :=
                bllReducesTo_congr (fun body => op (.promote (bs ++ rest) body))
                  (fun hs => hop (.stepPromoteBody hs)) hbody
              have hright := bllReducesTo_of_step (hmerge hw' hv h0)
              exact ⟨op (mergeHead bs w' rest v), hleft, hright⟩
      | cons hd pre' =>
          simp only [List.cons_append, List.cons.injEq] at hargs_eq
          obtain ⟨rfl, rfl⟩ := hargs_eq
          have hlen : (pre' ++ a' :: post).length = (pre' ++ a :: post).length := by
            simp only [List.length_append, List.length_cons]
          have hleft : BLLStep (op (mergeHead bs w (pre' ++ a :: post) v))
              (op (mergeHead bs w (pre' ++ a' :: post) v)) := by
            simp only [mergeHead, ← List.append_assoc]
            exact hop (.stepPromoteArgs ha)
          have hright : BLLStep (op (.promote (.promote bs w :: (pre' ++ a' :: post)) v))
              (op (mergeHead bs w (pre' ++ a' :: post) v)) :=
            hmerge hw (by simpa [hlen] using hv) h0
          exact bllJoin_of_steps hleft hright
  | @stepPromoteBody _ _ v' hvstep =>
      subst hargs_eq
      have hvt : BLLTypedAt (rest.length + 1) v := by
        simpa only [List.length_cons] using (hop_typed ht).promote_inv.2
      have hvt' := hvt.step hvstep
      have hleft : BLLStep (op (mergeHead bs w rest v)) (op (mergeHead bs w rest v')) :=
        hop (.stepPromoteBody (bllStep_subst hvstep (mergeSubstMap bs.length w)))
      have hright := hmerge hw hvt'.closed (hvt'.occCount_le_one 0)
      exact bllJoin_of_steps hleft hright

/-- Every soft root contraction `BLLSoftRoot` is joinable with any `BLLStep` out of the same
typable term. -/
theorem bllJoin_softRoot_step {n : Nat} {t t₁ t₂ : BLLTerm} (ht : BLLTypedAt n t)
    (hr₁ : BLLSoftRoot t t₁) (h₂ : BLLStep t t₂) : BLLJoin t₁ t₂ := by
  cases hr₁ with
  | betaUnit =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepLetUnitL hs =>
          exact False.elim (bllStep_unitVal_absurd hs)
      | stepLetUnitR hu =>
          exact bllJoin_of_steps hu (.root (.inl .betaUnit))
  | @betaLam u v h0 =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepAppL hlam =>
          cases hlam with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inl ⟨_, rfl⟩))
          | stepLam hu =>
              have hbody' := ht.app_inv.1.lam_inv.step hu
              exact bllJoin_of_steps (bllStep_subst hu _)
                (.root (.inl (.betaLam (hbody'.occCount_le_one 0))))
      | stepAppR hv =>
          exact ⟨subst1 _ u, bllReducesTo_subst1 (bllReducesTo_of_step hv) u,
            bllReducesTo_of_step (.root (.inl (.betaLam h0)))⟩
  | @betaPair v₁ v₂ u h0 h1 =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepLetPairL hp =>
          cases hp with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inr (.inl ⟨_, _, rfl⟩)))
          | stepPairL hv₁ =>
              exact ⟨subst2 _ v₂ u,
                bllReducesTo_subst2 (bllReducesTo_of_step hv₁) (bllReducesTo_refl v₂) u,
                bllReducesTo_of_step (.root (.inl (.betaPair h0 h1)))⟩
          | stepPairR hv₂ =>
              exact ⟨subst2 v₁ _ u,
                bllReducesTo_subst2 (bllReducesTo_refl v₁) (bllReducesTo_of_step hv₂) u,
                bllReducesTo_of_step (.root (.inl (.betaPair h0 h1)))⟩
      | stepLetPairR hu =>
          have hbody' := ht.letPair_inv.2.step hu
          exact bllJoin_of_steps (bllStep_subst hu _)
            (.root (.inl (.betaPair (hbody'.occCount_le_one 0) (hbody'.occCount_le_one 1))))
  | @betaInl env v u₁ u₂ h0 he hc =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | @stepCaseEnv pre post e e' _ _ _ henv =>
          have hlen : (pre ++ e' :: post).length = (pre ++ e :: post).length := by
            simp only [List.length_append, List.length_cons]
          exact ⟨substCase v (pre ++ e' :: post) u₁,
            bllReducesTo_substCase_env henv v pre post u₁,
            bllReducesTo_of_step (.root (.inl (.betaInl h0 (by simpa [hlen] using he)
              (by simpa [hlen] using hc))))⟩
      | stepCaseScrut hsc =>
          cases hsc with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inr (.inr (.inl ⟨_, rfl⟩))))
          | stepInl hv =>
              exact ⟨substCase _ env u₁, bllReducesTo_substCase_payload hv env u₁,
                bllReducesTo_of_step (.root (.inl (.betaInl h0 he hc)))⟩
      | stepCaseL hu₁ =>
          have ⟨h0', he', hc'⟩ := (ht.caseSum_inv.2.2.1.step hu₁).branch_conditions
          exact bllJoin_of_steps (bllStep_subst hu₁ _) (.root (.inl (.betaInl h0' he' hc')))
      | stepCaseR _ =>
          exact ⟨substCase v env u₁, bllReducesTo_refl _,
            bllReducesTo_of_step (.root (.inl (.betaInl h0 he hc)))⟩
  | @betaInr env v u₁ u₂ h0 he hc =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | @stepCaseEnv pre post e e' _ _ _ henv =>
          have hlen : (pre ++ e' :: post).length = (pre ++ e :: post).length := by
            simp only [List.length_append, List.length_cons]
          exact ⟨substCase v (pre ++ e' :: post) u₂,
            bllReducesTo_substCase_env henv v pre post u₂,
            bllReducesTo_of_step (.root (.inl (.betaInr h0 (by simpa [hlen] using he)
              (by simpa [hlen] using hc))))⟩
      | stepCaseScrut hsc =>
          cases hsc with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))))
          | stepInr hv =>
              exact ⟨substCase _ env u₂, bllReducesTo_substCase_payload hv env u₂,
                bllReducesTo_of_step (.root (.inl (.betaInr h0 he hc)))⟩
      | stepCaseL _ =>
          exact ⟨substCase v env u₂, bllReducesTo_refl _,
            bllReducesTo_of_step (.root (.inl (.betaInr h0 he hc)))⟩
      | stepCaseR hu₂ =>
          have ⟨h0', he', hc'⟩ := (ht.caseSum_inv.2.2.2.step hu₂).branch_conditions
          exact bllJoin_of_steps (bllStep_subst hu₂ _) (.root (.inl (.betaInr h0' he' hc')))
  | betaTy =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepTApp htl =>
          cases htl with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))
          | stepTLam hu =>
              exact bllJoin_of_steps hu (.root (.inl .betaTy))
  | @betaBang r args v u hr hc =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepBangScrut hsc =>
          cases hsc with
          | root hr =>
              exact False.elim (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
          | @stepPromoteArgs pre post a a' _ ha =>
              have hlen : (pre ++ a' :: post).length = (pre ++ a :: post).length := by
                simp only [List.length_append, List.length_cons]
              have hleft : BLLStep (reduceBang r (pre ++ a :: post) v u)
                  (reduceBang r (pre ++ a' :: post) v u) := by
                simp only [reduceBang, hlen]
                exact bllStep_wrapLetBangs_args r ha post _ pre 0
              have hright : BLLStep (.letBang r (.promote (pre ++ a' :: post) v) u)
                  (reduceBang r (pre ++ a' :: post) v u) :=
                .root (.inl (.betaBang hr (by simpa [hlen] using hc)))
              exact bllJoin_of_steps hleft hright
          | @stepPromoteBody _ _ v' hv =>
              have hvt' := ht.letBang_inv.1.promote_inv.2.step hv
              have hleft : BLLReducesTo (reduceBang r args v u) (reduceBang r args v' u) :=
                bllReducesTo_wrapLetBangs_core r
                  (bllReducesTo_subst_pointwise.1 u
                    (fun x => bllReducesTo_bangSubstMap hv r args.length x)) args 0
              have hright := bllReducesTo_of_step (.root (.inl (.betaBang hr hvt'.closed)))
              exact ⟨reduceBang r args v' u, hleft, hright⟩
      | stepBangBody hu =>
          have hut' := ht.letBang_inv.2.step hu
          have hleft : BLLReducesTo (reduceBang r args v u) (reduceBang r args v _) :=
            bllReducesTo_wrapLetBangs_core r (bllReducesTo_of_step (bllStep_subst hu _)) args 0
          have hright := bllReducesTo_of_step
            (.root (.inl (.betaBang (r := r) (fun j _ => hut'.occCount_le_one j) hc)))
          exact ⟨reduceBang r args v _, hleft, hright⟩
  | @commBangApp r z u v =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepAppL hlb =>
          cases hlb with
          | root hr =>
              rcases hr with hr | hr
              · cases hr with
                | @betaBang _ args p _ hr hc =>
                    have hocc : ∀ j < r, occCount j (.app u (rename (· + r) v)) ≤ 1 := by
                      intro j hj
                      have hmiss := occCount_rename_miss.1 v (· + r) j (fun _ => by omega)
                      simp only [occCount, hmiss, Nat.add_zero]
                      exact hr j hj
                    exact bllJoin_commBangApp_betaBang hocc hc
              · cases hr
          | stepBangScrut hz =>
              exact bllJoin_of_steps (.stepBangScrut hz) (.root (.inl .commBangApp))
          | stepBangBody hu =>
              exact bllJoin_of_steps (.stepBangBody (.stepAppL hu)) (.root (.inl .commBangApp))
      | stepAppR hv =>
          exact bllJoin_of_steps (.stepBangBody (.stepAppR (bllStep_rename hv _)))
            (.root (.inl .commBangApp))
  | @commBangPair r z u w =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepLetPairL hlb =>
          cases hlb with
          | root hr =>
              rcases hr with hr | hr
              · cases hr with
                | @betaBang _ args p _ hr hc =>
                    have hocc : ∀ j < r,
                        occCount j (.letPair u (rename (liftRen 2 (· + r)) w)) ≤ 1 := by
                      intro j hj
                      have hmiss := occCount_rename_miss.1 w (liftRen 2 (· + r)) (j + 2) fun x => by
                        simp only [liftRen]
                        split <;> omega
                      simp only [occCount, hmiss, Nat.add_zero]
                      exact hr j hj
                    exact bllJoin_commBangPair_betaBang hocc hc
              · cases hr
          | stepBangScrut hz =>
              exact bllJoin_of_steps (.stepBangScrut hz) (.root (.inl .commBangPair))
          | stepBangBody hu =>
              exact bllJoin_of_steps (.stepBangBody (.stepLetPairL hu)) (.root (.inl .commBangPair))
      | stepLetPairR hw =>
          exact bllJoin_of_steps (.stepBangBody (.stepLetPairR (bllStep_rename hw _)))
            (.root (.inl .commBangPair))

/-- Every structural root contraction `BLLStructRoot` is joinable with any `BLLStep` out of the
same typable term. -/
theorem bllJoin_structRoot_step {n : Nat} {t t₁ t₂ : BLLTerm} (ht : BLLTypedAt n t)
    (hr₁ : BLLStructRoot t t₁) (h₂ : BLLStep t t₂) : BLLJoin t₁ t₂ := by
  cases hr₁ with
  | @contrBox v hc =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepTApp hinr =>
          cases hinr with
          | root hr =>
              exact False.elim (bllRoot_inr_absurd hr)
          | stepInr hprom =>
              generalize hargs_eq : ([] : List BLLTerm) = args at hprom
              cases hprom with
              | root hr =>
                  exact False.elim
                    (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
              | @stepPromoteArgs pre post _ _ _ _ =>
                  cases pre <;> simp at hargs_eq
              | @stepPromoteBody _ _ v' hv =>
                  subst hargs_eq
                  have hvt' : BLLTypedAt 0 v' := by
                    have hvt : BLLTypedAt 0 v := by simpa using ht.tApp_inv.inr_inv.promote_inv.2
                    exact hvt.step hv
                  have hstepL : BLLStep (.pair (.promote [] v) (.promote [] v))
                      (.pair (.promote [] v') (.promote [] v)) :=
                    .stepPairL (.stepPromoteBody hv)
                  have hstepR : BLLStep (.pair (.promote [] v') (.promote [] v))
                      (.pair (.promote [] v') (.promote [] v')) :=
                    .stepPairR (.stepPromoteBody hv)
                  have hleft := bllReducesTo_trans (bllReducesTo_of_step hstepL)
                    (bllReducesTo_of_step hstepR)
                  have hright := bllReducesTo_of_step (.root (.inr (.contrBox hvt'.closed)))
                  exact ⟨.pair (.promote [] v') (.promote [] v'), hleft, hright⟩
  | @digBox v hc =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepTApp hinl =>
          cases hinl with
          | root hr =>
              exact False.elim (bllRoot_inl_absurd hr)
          | stepInl hprom =>
              generalize hargs_eq : ([] : List BLLTerm) = args at hprom
              cases hprom with
              | root hr =>
                  exact False.elim
                    (bllRoot_inert_absurd hr (.inr (.inr (.inr (.inr (.inr ⟨_, _, rfl⟩))))))
              | @stepPromoteArgs pre post _ _ _ _ =>
                  cases pre <;> simp at hargs_eq
              | @stepPromoteBody _ _ v' hv =>
                  subst hargs_eq
                  have hvt' : BLLTypedAt 0 v' := by
                    have hvt : BLLTypedAt 0 v := by simpa using ht.tApp_inv.inl_inv.promote_inv.2
                    exact hvt.step hv
                  exact bllJoin_of_steps (.stepPromoteBody (.stepPromoteBody hv))
                    (.root (.inr (.digBox hvt'.closed)))
  | @mergeContr bs rest w v hw hv h0 =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepTApp hinr =>
          cases hinr with
          | root hr =>
              exact False.elim (bllRoot_inr_absurd hr)
          | stepInr hprom =>
              exact bllJoin_mergeHead_step bllContr (fun hs => .stepTApp (.stepInr hs))
                (fun h => h.tApp_inv.inr_inv)
                (fun hwa hva h0a => .root (.inr (.mergeContr hwa hva h0a)))
                ht hw hv h0 hprom
  | @mergeDig bs rest w v hw hv h0 =>
      cases h₂ with
      | root hr₂ =>
          rcases hr₂ with hr₂ | hr₂ <;> cases hr₂
          exact bllJoin_refl _
      | stepTApp hinl =>
          cases hinl with
          | root hr =>
              exact False.elim (bllRoot_inl_absurd hr)
          | stepInl hprom =>
              exact bllJoin_mergeHead_step bllDig (fun hs => .stepTApp (.stepInl hs))
                (fun h => h.tApp_inv.inl_inv)
                (fun hwa hva h0a => .root (.inr (.mergeDig hwa hva h0a)))
                ht hw hv h0 hprom

/-- Every root contraction `BLLRoot` is joinable with any `BLLStep` out of the same typable
term. -/
theorem bllJoin_root_step {n : Nat} {t t₁ t₂ : BLLTerm} (ht : BLLTypedAt n t)
    (hr₁ : BLLRoot t t₁) (h₂ : BLLStep t t₂) : BLLJoin t₁ t₂ := by
  rcases hr₁ with hr₁ | hr₁
  · exact bllJoin_softRoot_step ht hr₁ h₂
  · exact bllJoin_structRoot_step ht hr₁ h₂

/-- Local confluence of `BLLStep` on `BLLTypedAt`-typable proof terms. -/
theorem bllStep_local_confluent_typedAt {n : Nat} {t t₁ t₂ : BLLTerm}
    (ht : BLLTypedAt n t) (h₁ : BLLStep t t₁) (h₂ : BLLStep t t₂) : BLLJoin t₁ t₂ := by
  induction h₁ generalizing n t₂ with
  | root hr₁ =>
      exact bllJoin_root_step ht hr₁ h₂
  | stepLetUnitL hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepLetUnitL hs₁)).symm
      | stepLetUnitL hs₂ =>
          exact (ih ht.letUnit_inv.1 hs₂).congr (fun x => .letUnit x _) (fun hs => .stepLetUnitL hs)
      | stepLetUnitR hs₂ =>
          exact bllJoin_of_steps (.stepLetUnitR hs₂) (.stepLetUnitL hs₁)
  | stepLetUnitR hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepLetUnitR hs₁)).symm
      | stepLetUnitL hs₂ =>
          exact bllJoin_of_steps (.stepLetUnitL hs₂) (.stepLetUnitR hs₁)
      | stepLetUnitR hs₂ =>
          exact (ih ht.letUnit_inv.2 hs₂).congr (fun x => .letUnit _ x) (fun hs => .stepLetUnitR hs)
  | stepLam hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepLam hs₁)).symm
      | stepLam hs₂ =>
          exact (ih ht.lam_inv hs₂).congr (fun x => .lam x) (fun hs => .stepLam hs)
  | stepAppL hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepAppL hs₁)).symm
      | stepAppL hs₂ =>
          exact (ih ht.app_inv.1 hs₂).congr (fun x => .app x _) (fun hs => .stepAppL hs)
      | stepAppR hs₂ =>
          exact bllJoin_of_steps (.stepAppR hs₂) (.stepAppL hs₁)
  | stepAppR hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepAppR hs₁)).symm
      | stepAppL hs₂ =>
          exact bllJoin_of_steps (.stepAppL hs₂) (.stepAppR hs₁)
      | stepAppR hs₂ =>
          exact (ih ht.app_inv.2 hs₂).congr (fun x => .app _ x) (fun hs => .stepAppR hs)
  | stepPairL hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepPairL hs₁)).symm
      | stepPairL hs₂ =>
          exact (ih ht.pair_inv.1 hs₂).congr (fun x => .pair x _) (fun hs => .stepPairL hs)
      | stepPairR hs₂ =>
          exact bllJoin_of_steps (.stepPairR hs₂) (.stepPairL hs₁)
  | stepPairR hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepPairR hs₁)).symm
      | stepPairL hs₂ =>
          exact bllJoin_of_steps (.stepPairL hs₂) (.stepPairR hs₁)
      | stepPairR hs₂ =>
          exact (ih ht.pair_inv.2 hs₂).congr (fun x => .pair _ x) (fun hs => .stepPairR hs)
  | stepLetPairL hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepLetPairL hs₁)).symm
      | stepLetPairL hs₂ =>
          exact (ih ht.letPair_inv.1 hs₂).congr (fun x => .letPair x _) (fun hs => .stepLetPairL hs)
      | stepLetPairR hs₂ =>
          exact bllJoin_of_steps (.stepLetPairR hs₂) (.stepLetPairL hs₁)
  | stepLetPairR hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepLetPairR hs₁)).symm
      | stepLetPairL hs₂ =>
          exact bllJoin_of_steps (.stepLetPairL hs₂) (.stepLetPairR hs₁)
      | stepLetPairR hs₂ =>
          exact (ih ht.letPair_inv.2 hs₂).congr (fun x => .letPair _ x) (fun hs => .stepLetPairR hs)
  | stepInl hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepInl hs₁)).symm
      | stepInl hs₂ =>
          exact (ih ht.inl_inv hs₂).congr (fun x => .inl x) (fun hs => .stepInl hs)
  | stepInr hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepInr hs₁)).symm
      | stepInr hs₂ =>
          exact (ih ht.inr_inv hs₂).congr (fun x => .inr x) (fun hs => .stepInr hs)
  | @stepCaseEnv pre post e e' t u₁ u₂ hs₁ ih =>
      generalize henv_eq : pre ++ e :: post = env at h₂
      cases h₂ with
      | root hr₂ =>
          subst henv_eq
          exact (bllJoin_root_step ht hr₂ (.stepCaseEnv hs₁)).symm
      | @stepCaseEnv pre' post' e₂ e₂' _ _ _ hs₂ =>
          exact bllListCtx_join (bllListCtx_caseEnv t u₁ u₂) henv_eq hs₁ hs₂
            (fun hs => ih (ht.caseSum_inv.2.1 pre e post rfl) hs)
      | stepCaseScrut hs₂ =>
          subst henv_eq
          exact bllJoin_of_steps (.stepCaseScrut hs₂) (.stepCaseEnv hs₁)
      | stepCaseL hs₂ =>
          subst henv_eq
          exact bllJoin_of_steps (.stepCaseL hs₂) (.stepCaseEnv hs₁)
      | stepCaseR hs₂ =>
          subst henv_eq
          exact bllJoin_of_steps (.stepCaseR hs₂) (.stepCaseEnv hs₁)
  | stepCaseScrut hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepCaseScrut hs₁)).symm
      | stepCaseEnv hs₂ =>
          exact bllJoin_of_steps (.stepCaseEnv hs₂) (.stepCaseScrut hs₁)
      | stepCaseScrut hs₂ =>
          exact (ih ht.caseSum_inv.1 hs₂).congr
            (fun x => .caseSum _ x _ _) (fun hs => .stepCaseScrut hs)
      | stepCaseL hs₂ =>
          exact bllJoin_of_steps (.stepCaseL hs₂) (.stepCaseScrut hs₁)
      | stepCaseR hs₂ =>
          exact bllJoin_of_steps (.stepCaseR hs₂) (.stepCaseScrut hs₁)
  | stepCaseL hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepCaseL hs₁)).symm
      | stepCaseEnv hs₂ =>
          exact bllJoin_of_steps (.stepCaseEnv hs₂) (.stepCaseL hs₁)
      | stepCaseScrut hs₂ =>
          exact bllJoin_of_steps (.stepCaseScrut hs₂) (.stepCaseL hs₁)
      | stepCaseL hs₂ =>
          exact (ih ht.caseSum_inv.2.2.1 hs₂).congr
            (fun x => .caseSum _ _ x _) (fun hs => .stepCaseL hs)
      | stepCaseR hs₂ =>
          exact bllJoin_of_steps (.stepCaseR hs₂) (.stepCaseL hs₁)
  | stepCaseR hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepCaseR hs₁)).symm
      | stepCaseEnv hs₂ =>
          exact bllJoin_of_steps (.stepCaseEnv hs₂) (.stepCaseR hs₁)
      | stepCaseScrut hs₂ =>
          exact bllJoin_of_steps (.stepCaseScrut hs₂) (.stepCaseR hs₁)
      | stepCaseL hs₂ =>
          exact bllJoin_of_steps (.stepCaseL hs₂) (.stepCaseR hs₁)
      | stepCaseR hs₂ =>
          exact (ih ht.caseSum_inv.2.2.2 hs₂).congr
            (fun x => .caseSum _ _ _ x) (fun hs => .stepCaseR hs)
  | stepTLam hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepTLam hs₁)).symm
      | stepTLam hs₂ =>
          exact (ih ht.tLam_inv hs₂).congr (fun x => .tLam x) (fun hs => .stepTLam hs)
  | stepTApp hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepTApp hs₁)).symm
      | stepTApp hs₂ =>
          exact (ih ht.tApp_inv hs₂).congr (fun x => .tApp x) (fun hs => .stepTApp hs)
  | @stepPromoteArgs pre post a a' v hs₁ ih =>
      generalize hargs_eq : pre ++ a :: post = args at h₂
      cases h₂ with
      | root hr₂ =>
          subst hargs_eq
          exact (bllJoin_root_step ht hr₂ (.stepPromoteArgs hs₁)).symm
      | @stepPromoteArgs pre' post' a₂ a₂' _ hs₂ =>
          exact bllListCtx_join (bllListCtx_promote v) hargs_eq hs₁ hs₂
            (fun hs => ih (ht.promote_inv.1 pre a post rfl) hs)
      | stepPromoteBody hs₂ =>
          subst hargs_eq
          exact bllJoin_of_steps (.stepPromoteBody hs₂) (.stepPromoteArgs hs₁)
  | stepPromoteBody hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepPromoteBody hs₁)).symm
      | stepPromoteArgs hs₂ =>
          exact bllJoin_of_steps (.stepPromoteArgs hs₂) (.stepPromoteBody hs₁)
      | stepPromoteBody hs₂ =>
          exact (ih ht.promote_inv.2 hs₂).congr
            (fun x => .promote _ x) (fun hs => .stepPromoteBody hs)
  | stepBangScrut hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepBangScrut hs₁)).symm
      | stepBangScrut hs₂ =>
          exact (ih ht.letBang_inv.1 hs₂).congr
            (fun x => .letBang _ x _) (fun hs => .stepBangScrut hs)
      | stepBangBody hs₂ =>
          exact bllJoin_of_steps (.stepBangBody hs₂) (.stepBangScrut hs₁)
  | stepBangBody hs₁ ih =>
      cases h₂ with
      | root hr₂ =>
          exact (bllJoin_root_step ht hr₂ (.stepBangBody hs₁)).symm
      | stepBangScrut hs₂ =>
          exact bllJoin_of_steps (.stepBangScrut hs₂) (.stepBangBody hs₁)
      | stepBangBody hs₂ =>
          exact (ih ht.letBang_inv.2 hs₂).congr
            (fun x => .letBang _ _ x) (fun hs => .stepBangBody hs)

/-- Local confluence of `BLLStep` on well-typed terms. -/
theorem bllStep_local_confluent {Γ : BLLCtx} {t t₁ t₂ : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h₁ : BLLStep t t₁) (h₂ : BLLStep t t₂) :
    ∃ t₃, BLLReducesTo t₁ t₃ ∧ BLLReducesTo t₂ t₃ :=
  bllStep_local_confluent_typedAt ⟨Γ, A, w, ht, rfl⟩ h₁ h₂

/-! ## Section 6: Confluence and Unique Normal Forms -/

/-- Confluence (Newman's lemma from `bllStep_local_confluent` and `bllStep_potential_lt`). -/
theorem bllStep_confluent {Γ : BLLCtx} {t t₁ t₂ : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h₁ : BLLReducesTo t t₁) (h₂ : BLLReducesTo t t₂) :
    ∃ t₃, BLLReducesTo t₁ t₃ ∧ BLLReducesTo t₂ t₃ := by
  have hmain : ∀ m : Nat, ∀ {t t₁ t₂ : BLLTerm} {w : ResPoly},
      bllPotential (w.eval (fun _ => 0)) t = m →
      HasBLLType Γ t A w → BLLReducesTo t t₁ → BLLReducesTo t t₂ → BLLJoin t₁ t₂ := by
    intro m
    refine Nat.strongRecOn
      (motive := fun m => ∀ {t t₁ t₂ : BLLTerm} {w : ResPoly},
        bllPotential (w.eval (fun _ => 0)) t = m →
        HasBLLType Γ t A w → BLLReducesTo t t₁ → BLLReducesTo t t₂ → BLLJoin t₁ t₂) m ?_
    intro m ih t t₁ t₂ w hm ht hr₁ hr₂
    obtain ⟨n₁, hn₁⟩ := hr₁
    obtain ⟨n₂, hn₂⟩ := hr₂
    cases hn₁ with
    | refl _ =>
        exact ⟨t₂, ⟨n₂, hn₂⟩, bllReducesTo_refl t₂⟩
    | step hs₁ hn₁' =>
        cases hn₂ with
        | refl _ =>
            exact ⟨t₁, bllReducesTo_refl t₁, ⟨_, .step hs₁ hn₁'⟩⟩
        | step hs₂ hn₂' =>
            obtain ⟨u, hj₁, hj₂⟩ := bllStep_local_confluent ht hs₁ hs₂
            obtain ⟨w₁, ht₁, _, hlt₁⟩ := bllStep_potential_lt ht hs₁ (fun _ => 0)
            obtain ⟨w₂, ht₂, _, hlt₂⟩ := bllStep_potential_lt ht hs₂ (fun _ => 0)
            obtain ⟨v₁, hv₁t₁, hv₁u⟩ := ih _ (hm ▸ hlt₁) rfl ht₁ ⟨_, hn₁'⟩ hj₁
            obtain ⟨v₂, hv₂v₁, hv₂t₂⟩ :=
              ih _ (hm ▸ hlt₂) rfl ht₂ (bllReducesTo_trans hj₂ hv₁u) ⟨_, hn₂'⟩
            exact ⟨v₂, bllReducesTo_trans hv₁t₁ hv₂v₁, hv₂t₂⟩
  exact hmain (bllPotential (w.eval (fun _ => 0)) t) rfl ht h₁ h₂

/-- Unique normal forms. -/
theorem bllStep_unique_nf {Γ : BLLCtx} {t nf₁ nf₂ : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h₁ : BLLReducesTo t nf₁) (hn₁ : BLLNormal nf₁)
    (h₂ : BLLReducesTo t nf₂) (hn₂ : BLLNormal nf₂) : nf₁ = nf₂ := by
  obtain ⟨t₃, ⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := bllStep_confluent ht h₁ h₂
  cases hm₁ with
  | refl _ =>
      cases hm₂ with
      | refl _ => rfl
      | step hs _ => exact False.elim (hn₂ _ hs)
  | step hs _ =>
      exact False.elim (hn₁ _ hs)

end PNP.BoundedLinearLogic
