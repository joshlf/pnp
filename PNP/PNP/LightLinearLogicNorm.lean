import PNP.LightLinearLogicCore

/-!
# Light Linear Logic (`LLL2`) Substitution Invariance and Strong Normalization

This file proves substitution/linearity invariance and depth-stratified strong normalization
(`SN LLLStep`) for Second-Order Intuitionistic Light Linear / Light Affine Logic
(`LLL2` / `ILAL2`) defined in `PNP.LightLinearLogicCore`, following:
- Jean-Yves Girard (1998), *Light Linear Logic*, Information & Computation 143(2):175–204;
- Andrea Asperti and Luca Roversi (2002), *Intuitionistic Light Affine Logic*, ACM TOCL 3(1):137–175;
- Olivier Laurent's Coq `Yalla` library (standard linear logic without `LLL` polynomial bounds);
- Yves Lafont (2004), *Soft Linear Logic and Polynomial Time* (for the `(k+1)^d` rank contrast).

Downstream modules build confluence, Girard's `(2*S)^{2^{d+1}}` normalization bound, and
multi-premise `!` separation in `PNP.LightLinearLogicBound`, polynomial-time completeness in
`PNP.LightLinearLogicComplete`, and round-by-round soundness plus `LLL2 = SLL2 = FP` in
`PNP.LightLinearLogicFPEquiv`.

## Contents
1. **Renaming, Substitution, Congruence, and Linearity Invariance**:
   `lllStep_rename`, `lllStep_subst`, `lllStep_tySubstTerm`, multi-step congruence lemmas
   (`lllSteps_*`), and `lllStep_preserves_occCount_and_closed`.
2. **Depth-Stratified Strong Normalization (`SN LLLStep`)**:
   Parametric contraction-rank potential `potAt`, lexicographic `lllStep_sn_measure`,
   and `lllStep_strong_normalization`.
-/

namespace PNP.LightLinearLogic

/-! ## Section 1: Renaming, Substitution, Multi-Step Congruence, and Linearity Preservation -/

/-- Two substitutions agreeing below `k` agree on any term with `closedAt k t = true`. -/
theorem subst_congr_below_all :
    (∀ (t : LLLTerm) (k : Nat) (σ₁ σ₂ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → σ₁ x = σ₂ x) → subst σ₁ t = subst σ₂ t) ∧
    (∀ (o : Option LLLTerm) (k : Nat) (σ₁ σ₂ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → σ₁ x = σ₂ x) → substOpt σ₁ o = substOpt σ₂ o) ∧
    (∀ (ts : List LLLTerm) (k : Nat) (σ₁ σ₂ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → σ₁ x = σ₂ x) → substList σ₁ ts = substList σ₂ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k σ₁ σ₂ hk heq
    simp only [closedAt, decide_eq_true_eq] at hk
    exact heq x hk
  · intro _ _ _ _ _; rfl
  · intro s b ihs ihb k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihs k σ₁ σ₂ hk.1 heq, ihb k σ₁ σ₂ hk.2 heq]
  · intro ty b ihb k σ₁ σ₂ hk heq
    simp only [closedAt] at hk
    refine congrArg (LLLTerm.lam ty) (ihb (k + 1) _ _ hk fun x hx => ?_)
    cases x with
    | zero => rfl
    | succ n =>
        simp only [liftSubst, show ¬ (n + 1 < 1) by omega, ↓reduceIte]
        exact congrArg (rename (· + 1)) (heq n (by omega))
  · intro f a ihf iha k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihf k σ₁ σ₂ hk.1 heq, iha k σ₁ σ₂ hk.2 heq]
  · intro a b iha ihb k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, iha k σ₁ σ₂ hk.1 heq, ihb k σ₁ σ₂ hk.2 heq]
  · intro s b ihs ihb k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    have hb : subst (liftSubst 2 σ₁) b = subst (liftSubst 2 σ₂) b :=
      ihb (k + 2) _ _ hk.2 fun x hx => by
        cases x with
        | zero => rfl
        | succ n =>
            cases n with
            | zero => rfl
            | succ m =>
                simp only [liftSubst, show ¬ (m + 2 < 2) by omega, ↓reduceIte]
                exact congrArg (rename (· + 2)) (heq m (by omega))
    simp [subst, ihs k σ₁ σ₂ hk.1 heq, hb]
  · intro ty v ihv k σ₁ σ₂ hk heq; exact congrArg (LLLTerm.inl ty) (ihv k σ₁ σ₂ hk heq)
  · intro ty v ihv k σ₁ σ₂ hk heq; exact congrArg (LLLTerm.inr ty) (ihv k σ₁ σ₂ hk heq)
  · intro env s u₁ u₂ ihe ihs _ _ k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihe k σ₁ σ₂ hk.1 heq, ihs k σ₁ σ₂ hk.2 heq]
  · intro b ihb k σ₁ σ₂ hk heq
    exact congrArg LLLTerm.tLam (ihb k _ _ hk fun x hx => congrArg tyShiftTerm (heq x hx))
  · intro f ty ihf k σ₁ σ₂ hk heq; exact congrArg (fun z => LLLTerm.tApp z ty) (ihf k σ₁ σ₂ hk heq)
  · intro arg? b iho _ k σ₁ σ₂ hk heq; exact congrArg (fun o => LLLTerm.lightProm o b) (iho k σ₁ σ₂ hk heq)
  · intro args b iha _ k σ₁ σ₂ hk heq; exact congrArg (fun a => LLLTerm.paraProm a b) (iha k σ₁ σ₂ hk heq)
  · intro s b ihs ihb k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [subst, ihs k σ₁ σ₂ hk.1 heq, ihb k σ₁ σ₂ hk.2 heq]
  · intro s b ihs ihb k σ₁ σ₂ hk heq
    simp only [closedAt, Bool.and_eq_true] at hk
    have hb : subst (liftSubst 2 σ₁) b = subst (liftSubst 2 σ₂) b :=
      ihb (k + 2) _ _ hk.2 fun x hx => by
        cases x with
        | zero => rfl
        | succ n =>
            cases n with
            | zero => rfl
            | succ m =>
                simp only [liftSubst, show ¬ (m + 2 < 2) by omega, ↓reduceIte]
                exact congrArg (rename (· + 2)) (heq m (by omega))
    simp [subst, ihs k σ₁ σ₂ hk.1 heq, hb]
  · intro _ _ _ _ _; rfl
  · intro t iht k σ₁ σ₂ hk heq; exact congrArg some (iht k σ₁ σ₂ hk heq)
  · intro _ _ _ _ _; rfl
  · intro t ts iht ihts k σ₁ σ₂ hk heq
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [substList, iht k σ₁ σ₂ hk.1 heq, ihts k σ₁ σ₂ hk.2 heq]

/-- Two substitutions agreeing below `k` agree on `subst _ t` when `closedAt k t = true`. -/
theorem subst_congr_below {t : LLLTerm} {k : Nat} {σ₁ σ₂ : Nat → LLLTerm}
    (hk : closedAt k t = true) (heq : ∀ x, x < k → σ₁ x = σ₂ x) :
    subst σ₁ t = subst σ₂ t :=
  subst_congr_below_all.1 t k σ₁ σ₂ hk heq

/-- Bound `occCount i (rename (liftRen k ρ) t) ≤ occCount i t` for protected indices `i < k`. -/
theorem occCount_rename_lift_le (k : Nat) (ρ : Nat → Nat) (t : LLLTerm) {i : Nat} (hi : i < k) :
    occCount i (rename (liftRen k ρ) t) ≤ occCount i t := by
  have hpre : ∀ x, liftRen k ρ x = i → some i = some x := by
    intro x hx
    simp only [liftRen] at hx
    by_cases hxk : x < k
    · simp only [hxk, ↓reduceIte] at hx; subst hx; rfl
    · simp only [hxk, ↓reduceIte] at hx; omega
  exact occCount_rename_le_opt.1 t (liftRen k ρ) i (some i) hpre

private theorem rename_substTop (ρ : Nat → Nat) (v b : LLLTerm) :
    rename ρ (substTop v b) = substTop (rename ρ v) (rename (liftRen 1 ρ) b) := by
  simp only [substTop, rename_subst_all.1, subst_rename_all.1]
  refine subst_congr_all.1 b fun x => ?_
  cases x with
  | zero => simp [liftRen]
  | succ n => simp [liftRen, rename]

private theorem rename_substPair (ρ : Nat → Nat) (v₀ v₁ u : LLLTerm) :
    rename ρ (substPair v₀ v₁ u) = substPair (rename ρ v₀) (rename ρ v₁) (rename (liftRen 2 ρ) u) := by
  simp only [substPair, rename_subst_all.1, subst_rename_all.1]
  refine subst_congr_all.1 u fun x => ?_
  cases x with
  | zero => simp [liftRen]
  | succ n =>
      cases n with
      | zero => simp [liftRen]
      | succ m => simp only [liftRen, show ¬ (m + 2 < 2) by omega, ↓reduceIte]; rfl

private theorem renameList_length (ρ : Nat → Nat) : ∀ xs : List LLLTerm, (renameList ρ xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [renameList, renameList_length ρ xs]

private theorem renameList_getElem (ρ : Nat → Nat) :
    ∀ (xs : List LLLTerm) {i : Nat} (hi : i < xs.length),
      (renameList ρ xs)[i]'(by rw [renameList_length]; exact hi) = rename ρ (xs[i]'hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, _ + 1, hi => renameList_getElem ρ xs (Nat.lt_of_succ_lt_succ hi)

private theorem rename_substPrefix (ρ : Nat → Nat) (vs : List LLLTerm) (u : LLLTerm)
    (hc : closedAt vs.length u = true) :
    rename ρ (substPrefix vs u) = substPrefix (renameList ρ vs) u := by
  simp only [substPrefix, rename_subst_all.1]
  refine subst_congr_below hc fun x hx => ?_
  have hlt : x < (renameList ρ vs).length := by rw [renameList_length]; exact hx
  simp only [hx, hlt, ↓reduceDIte, renameList_getElem]

private theorem rename_substContract1 (ρ : Nat → Nat) (b₀ u : LLLTerm) :
    rename (liftRen 2 ρ) (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) =
      substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (rename (liftRen 2 ρ) u) := by
  simp only [substContract1, rename_subst_all.1, subst_rename_all.1]
  refine subst_congr_all.1 u fun x => ?_
  cases x with
  | zero => simp [liftRen, rename, renameOpt]
  | succ n =>
      cases n with
      | zero => simp [liftRen, rename, renameOpt]
      | succ m => simp only [liftRen, show ¬ (m + 2 < 2) by omega, ↓reduceIte, rename]

private theorem rename_liftRen2_add2 (ρ : Nat → Nat) (b : LLLTerm) :
    rename (liftRen 2 ρ) (rename (· + 2) b) = rename (· + 2) (rename ρ b) := by
  rw [rename_comp_all.1, rename_comp_all.1]
  exact rename_congr_all.1 b fun y => by
    have hy : y + 2 - 2 = y := by omega
    simp only [Function.comp_apply, liftRen, show ¬ (y + 2 < 2) by omega, ↓reduceIte, hy]

private theorem rename_liftRen2_add2_two (ρ : Nat → Nat) (b : LLLTerm) :
    rename (liftRen 2 (liftRen 2 ρ)) (rename (liftRen 2 (· + 2)) b) =
      rename (liftRen 2 (· + 2)) (rename (liftRen 2 ρ) b) := by
  rw [rename_comp_all.1, rename_comp_all.1]
  refine rename_congr_all.1 b fun x => ?_
  by_cases hx0 : x < 2
  · simp [Function.comp_apply, liftRen, hx0]
  · have hx1 : x - 2 + 2 = x := by omega
    have hx3 : x + 2 - 2 = x := by omega
    simp only [Function.comp_apply, liftRen, hx0, ↓reduceIte, hx1, hx3,
      show ¬ (x + 2 < 2) by omega, show ¬ (ρ (x - 2) + 2 < 2) by omega]
    omega

/-- Variable renaming preserves one-step `LLLStep` and `LLLStepList`. -/
theorem lllStep_rename :
    (∀ {t t'}, LLLStep t t' → ∀ ρ : Nat → Nat, LLLStep (rename ρ t) (rename ρ t')) ∧
    (∀ {ts ts'}, LLLStepList ts ts' → ∀ ρ : Nat → Nat, LLLStepList (renameList ρ ts) (renameList ρ ts')) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b ρ; exact .betaUnit _
  · intro ty b a hb ρ
    rw [rename, rename, rename_substTop]
    exact .betaLolli ty _ _ (Nat.le_trans (occCount_rename_lift_le 1 ρ b (by omega)) hb)
  · intro a b u h0 h1 ρ
    rw [rename, rename, rename_substPair]
    exact .betaTensor _ _ _
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h0)
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h1)
  · intro env ty v u₁ u₂ h0 he hc ρ
    have hlen : (renameList ρ env).length = env.length := renameList_length ρ env
    have hc' : closedAt (env.length + 1) u₁ = true := hc
    rw [rename, rename, rename_substPrefix ρ (v :: env) u₁ hc']
    simpa [renameList] using LLLStep.betaOplusL (renameList ρ env) ty (rename ρ v) u₁ u₂
      h0 (fun i hi => he i (by rwa [hlen] at hi)) (by rwa [hlen])
  · intro env ty v u₁ u₂ h0 he hc ρ
    have hlen : (renameList ρ env).length = env.length := renameList_length ρ env
    have hc' : closedAt (env.length + 1) u₂ = true := hc
    rw [rename, rename, rename_substPrefix ρ (v :: env) u₂ hc']
    simpa [renameList] using LLLStep.betaOplusR (renameList ρ env) ty (rename ρ v) u₁ u₂
      h0 (fun i hi => he i (by rwa [hlen] at hi)) (by rwa [hlen])
  · intro b ty ρ
    simp only [rename, tySubstTermTop]
    rw [← tySubstTerm_rename_all.1]
    exact .betaForall _ ty
  · intro b₀ u ρ; exact .betaWeaken0 b₀ _
  · intro s b₀ u ρ; exact .betaWeaken1 (rename ρ s) b₀ _
  · intro b₀ u h0 h1 hc ρ
    have hcl : rename ρ (.lightProm none b₀) = .lightProm none b₀ := rfl
    rw [rename, rename_substPair, hcl]
    exact .betaContract0 b₀ _
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h0)
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h1) hc
  · intro s b₀ u h0 h1 hb hc ρ
    simp only [rename, renameOpt]
    rw [rename_substContract1]
    exact .betaContract1 (rename ρ s) b₀ _
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h0)
      (Nat.le_trans (occCount_rename_lift_le 2 ρ u (by omega)) h1) hb hc
  · intro b₀ b h0 hc hc0 ρ; exact .betaLightLight0 b₀ b h0 hc hc0
  · intro s b₀ b h0 hc hb hc0 ρ; exact .betaLightLight1 (rename ρ s) b₀ b h0 hc hb hc0
  · intro vs₁ vs₂ b₀ b ho hc ρ
    have hlen := renameList_length ρ vs₁
    simp only [rename, renameList_append, renameList, renameOpt]
    rw [← hlen]
    exact .betaParaLight0 (renameList ρ vs₁) (renameList ρ vs₂) b₀ b (by rwa [hlen]) hc
  · intro vs₁ vs₂ s b₀ b ho hb hc ρ
    have hlen := renameList_length ρ vs₁
    simp only [rename, renameList_append, renameList, renameOpt]
    rw [← hlen]
    exact .betaParaLight1 (renameList ρ vs₁) (renameList ρ vs₂) (rename ρ s) b₀ b
      (by rwa [hlen]) hb hc
  · intro vs₁ vs₂ args b₀ b ho hi hc ρ
    have hlen1 := renameList_length ρ vs₁
    have hlen0 := renameList_length ρ args
    simp only [rename, renameList_append, renameList]
    rw [← hlen1, ← hlen0]
    exact .betaParaPara (renameList ρ vs₁) (renameList ρ vs₂) (renameList ρ args) b₀ b
      (by rwa [hlen1]) (fun i hlt => hi i (by rwa [hlen0] at hlt)) (by rwa [hlen0])
  · intro s a b ρ; exact .commLetUnitWeak _ _ _
  · intro s a b ρ
    simp only [rename]; rw [rename_liftRen2_add2]
    exact .commLetUnitCont _ _ _
  · intro s f a ρ; exact .commAppWeak _ _ _
  · intro s f a ρ
    simp only [rename]; rw [rename_liftRen2_add2]
    exact .commAppCont _ _ _
  · intro s p b ρ; exact .commLetPairWeak _ _ _
  · intro s p b ρ
    simp only [rename]; rw [rename_liftRen2_add2_two]
    exact .commLetPairCont _ _ _
  · intro env s scrut u₁ u₂ ρ; exact .commCaseSumWeak _ _ _ _ _
  · intro env s scrut u₁ u₂ ρ
    simp only [rename]
    have henv : renameList (liftRen 2 ρ) (renameList (· + 2) env) =
        renameList (· + 2) (renameList ρ env) := by
      induction env with
      | nil => rfl
      | cons x xs ih => simp only [renameList, ih, rename_liftRen2_add2]
    rw [henv]; exact .commCaseSumCont _ _ _ _ _
  · intro s f ty ρ; exact .commTAppWeak _ _ ty
  · intro s f ty ρ; exact .commTAppCont _ _ ty
  · intro s s₁ u ρ; exact .commWeakWeak _ _ _
  · intro s s₁ u ρ
    simp only [rename]; rw [rename_liftRen2_add2]
    exact .commWeakCont _ _ _
  · intro s s₁ u ρ; exact .commContWeak _ _ _
  · intro s s₁ u ρ
    simp only [rename]; rw [rename_liftRen2_add2_two]
    exact .commContCont _ _ _
  · intro _ _ _ _ ih ρ; exact .stepLetUnitL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetUnitR (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLam (ih _)
  · intro _ _ _ _ ih ρ; exact .stepAppL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepAppR (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepPairL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepPairR (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetPairL (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLetPairR (ih _)
  · intro _ _ _ _ ih ρ; exact .stepInl (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepInr (ih ρ)
  · intro _ _ _ _ _ _ ih ρ; exact .stepCaseEnv (ih ρ)
  · intro _ _ _ _ _ _ ih ρ; exact .stepCaseScrut (ih ρ)
  · intro _ _ _ _ _ hs _ ρ; exact .stepCaseL hs
  · intro _ _ _ _ _ hs _ ρ; exact .stepCaseR hs
  · intro _ _ _ ih ρ; exact .stepTLam (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepTApp (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepLightPromArg (ih ρ)
  · intro _ _ _ hs _ ρ; exact .stepLightPromBody hs
  · intro _ _ _ _ ih ρ; exact .stepParaPromArgs (ih ρ)
  · intro _ _ _ hs _ ρ; exact .stepParaPromBody hs
  · intro _ _ _ _ ih ρ; exact .stepWeakenScrut (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepWeakenBody (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepContractScrut (ih ρ)
  · intro _ _ _ _ ih ρ; exact .stepContractBody (ih _)
  · intro _ _ _ _ ih ρ; exact .head (ih ρ)
  · intro _ _ _ _ ih ρ; exact .tail (ih ρ)

/-- Renaming stability of multi-step `LLLSteps`. -/
theorem lllSteps_rename {t t' : LLLTerm} {n : Nat} (ρ : Nat → Nat)
    (h : LLLSteps t n t') : LLLSteps (rename ρ t) n (rename ρ t') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (lllStep_rename.1 hs ρ) ih

/-- Bound `occCount i (rename (· + k) t) = 0` for `i < k`. -/
theorem occCount_rename_add_zero (k : Nat) (t : LLLTerm) {i : Nat} (hi : i < k) :
    occCount i (rename (· + k) t) = 0 := by
  have hpre : ∀ x, x + k = i → (none : Option Nat) = some x := fun x hx => by omega
  exact Nat.le_zero.mp (occCount_rename_le_opt.1 t (· + k) i none hpre)

private theorem liftSubst_comp_k (a b : Nat) (σ : Nat → LLLTerm) :
    ∀ x, liftSubst a (liftSubst b σ) x = liftSubst (b + a) σ x := by
  intro x
  simp only [liftSubst]
  by_cases h1 : x < a
  · have h2 : x < b + a := by omega
    simp [h1, h2]
  · by_cases h2 : x - a < b
    · have h3 : x < b + a := by omega
      simp only [h1, h2, h3, ↓reduceIte, rename]
      exact congrArg LLLTerm.var (by omega)
    · have h3 : ¬ (x < b + a) := by omega
      have hsub : x - a - b = x - (b + a) := by omega
      simp only [h1, h2, h3, ↓reduceIte, hsub, rename_comp_all.1]
      exact rename_congr_all.1 _ fun y => by simp only [Function.comp_apply]; omega

/-- Lifted parallel substitution `liftSubst k σ` preserves `occCount i` for every `i < k`. -/
theorem occCount_subst_lift_all :
    (∀ (t : LLLTerm) (k : Nat) (σ : Nat → LLLTerm) {i : Nat}, i < k →
      occCount i (subst (liftSubst k σ) t) = occCount i t) ∧
    (∀ (o : Option LLLTerm) (k : Nat) (σ : Nat → LLLTerm) {i : Nat}, i < k →
      occCountOpt i (substOpt (liftSubst k σ) o) = occCountOpt i o) ∧
    (∀ (ts : List LLLTerm) (k : Nat) (σ : Nat → LLLTerm) {i : Nat}, i < k →
      occCountList i (substList (liftSubst k σ) ts) = occCountList i ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k σ i hi
    simp only [subst, liftSubst]
    by_cases hxk : x < k
    · simp [hxk, occCount]
    · simp only [hxk, ↓reduceIte]
      rw [occCount_rename_add_zero k (σ (x - k)) hi]
      simp [occCount, show ¬ (i == x) = true by simp [beq_iff_eq]; omega]
  · intro k σ i _; rfl
  · intro s b ihs ihb k σ i hi; simp [subst, occCount, ihs k σ hi, ihb k σ hi]
  · intro ty b ihb k σ i hi
    simp only [subst, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 1 k σ)]
    exact ihb (k + 1) σ (Nat.succ_lt_succ hi)
  · intro f a ihf iha k σ i hi; simp [subst, occCount, ihf k σ hi, iha k σ hi]
  · intro a b iha ihb k σ i hi; simp [subst, occCount, iha k σ hi, ihb k σ hi]
  · intro s b ihs ihb k σ i hi
    simp only [subst, occCount, ihs k σ hi]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k σ)]
    exact congrArg (occCount i s + ·) (ihb (k + 2) σ (by omega))
  · intro ty v ihv k σ i hi; exact ihv k σ hi
  · intro ty v ihv k σ i hi; exact ihv k σ hi
  · intro env s u₁ u₂ ihe ihs _ _ k σ i hi; simp [subst, occCount, ihe k σ hi, ihs k σ hi]
  · intro b ihb k σ i hi
    have hl : subst (fun x => tyShiftTerm (liftSubst k σ x)) b =
        subst (liftSubst k fun y => tyShiftTerm (σ y)) b :=
      subst_congr_all.1 b fun x => by
        simp only [liftSubst]
        by_cases hxk : x < k
        · simp [hxk, tyShiftTerm, tySubstTerm]
        · simp only [hxk, ↓reduceIte, tyShiftTerm]
          exact tySubstTerm_rename_all.1 (σ (x - k)) (fun y => .tvar (y + 1)) (· + k)
    simp only [subst, occCount, hl]
    exact ihb k (fun y => tyShiftTerm (σ y)) hi
  · intro f ty ihf k σ i hi; exact ihf k σ hi
  · intro arg? b iho _ k σ i hi; exact iho k σ hi
  · intro args b iha _ k σ i hi; exact iha k σ hi
  · intro s b ihs ihb k σ i hi; simp [subst, occCount, ihs k σ hi, ihb k σ hi]
  · intro s b ihs ihb k σ i hi
    simp only [subst, occCount, ihs k σ hi]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k σ)]
    exact congrArg (occCount i s + ·) (ihb (k + 2) σ (by omega))
  · intro k σ i _; rfl
  · intro t iht k σ i hi; exact iht k σ hi
  · intro k σ i _; rfl
  · intro t ts iht ihts k σ i hi; simp [substList, occCountList, iht k σ hi, ihts k σ hi]

/-- Single-term form of `occCount_subst_lift_all`. -/
theorem occCount_subst_lift (k : Nat) (σ : Nat → LLLTerm) (t : LLLTerm) {i : Nat} (hi : i < k) :
    occCount i (subst (liftSubst k σ) t) = occCount i t :=
  occCount_subst_lift_all.1 t k σ hi

private theorem subst_substTop (σ : Nat → LLLTerm) (v b : LLLTerm) :
    subst σ (substTop v b) = substTop (subst σ v) (subst (liftSubst 1 σ) b) := by
  simp only [substTop, subst_comp_all.1]
  refine subst_congr_all.1 b fun x => ?_
  cases x with
  | zero => rfl
  | succ n =>
      simp only [liftSubst, show ¬ (n + 1 < 1) by omega, ↓reduceIte, subst_rename_all.1, subst]
      exact ((subst_congr_all.1 (σ n) fun _ => rfl).trans (subst_id_all.1 (σ n))).symm

private theorem subst_substPair (σ : Nat → LLLTerm) (v₀ v₁ u : LLLTerm) :
    subst σ (substPair v₀ v₁ u) =
      substPair (subst σ v₀) (subst σ v₁) (subst (liftSubst 2 σ) u) := by
  simp only [substPair, subst_comp_all.1]
  refine subst_congr_all.1 u fun x => ?_
  cases x with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ m =>
          simp only [liftSubst, show ¬ (m + 2 < 2) by omega, ↓reduceIte, subst_rename_all.1, subst]
          exact ((subst_congr_all.1 (σ m) fun _ => rfl).trans (subst_id_all.1 (σ m))).symm

private theorem substList_length (σ : Nat → LLLTerm) :
    ∀ xs : List LLLTerm, (substList σ xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [substList, substList_length σ xs]

private theorem substList_getElem (σ : Nat → LLLTerm) :
    ∀ (xs : List LLLTerm) {i : Nat} (hi : i < xs.length),
      (substList σ xs)[i]'(by rw [substList_length]; exact hi) = subst σ (xs[i]'hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, _ + 1, hi => substList_getElem σ xs (Nat.lt_of_succ_lt_succ hi)

private theorem subst_substPrefix (σ : Nat → LLLTerm) (vs : List LLLTerm) (u : LLLTerm)
    (hc : closedAt vs.length u = true) :
    subst σ (substPrefix vs u) = substPrefix (substList σ vs) u := by
  simp only [substPrefix, subst_comp_all.1]
  refine subst_congr_below hc fun x hx => ?_
  have hlt : x < (substList σ vs).length := by rw [substList_length]; exact hx
  simp only [hx, hlt, ↓reduceDIte, substList_getElem]

private theorem subst_tySubstTermTop (σ : Nat → LLLTerm) (b : LLLTerm) (ty : LLLTy) :
    subst σ (tySubstTermTop b ty) = tySubstTermTop (subst (fun x => tyShiftTerm (σ x)) b) ty := by
  simp only [tySubstTermTop, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm (fun | 0 => ty | n + 1 => .tvar n) b) fun x => ?_
  simp only [tyShiftTerm, tySubstTerm_comp_all.1]
  refine ((tySubstTerm_congr_all.1 (σ x) fun y => ?_).trans (tySubstTerm_id_all.1 (σ x))).symm
  rfl

private theorem subst_substContract1 (σ : Nat → LLLTerm) (b₀ u : LLLTerm) :
    subst (liftSubst 2 σ)
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) =
      substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (subst (liftSubst 2 σ) u) := by
  simp only [substContract1, subst_comp_all.1]
  refine subst_congr_all.1 u fun x => ?_
  cases x with
  | zero => simp [liftSubst, subst, substOpt]
  | succ n =>
      cases n with
      | zero => simp [liftSubst, subst, substOpt]
      | succ m =>
          simp only [liftSubst, show ¬ (m + 2 < 2) by omega, ↓reduceIte, subst, subst_rename_all.1]
          rw [← rename_eq_subst_all.1]

private theorem subst_liftSubst2_add2 (σ : Nat → LLLTerm) (b : LLLTerm) :
    subst (liftSubst 2 σ) (rename (· + 2) b) = rename (· + 2) (subst σ b) := by
  rw [subst_rename_all.1, rename_subst_all.1]
  refine subst_congr_all.1 b fun x => ?_
  simp only [liftSubst, show ¬ (x + 2 < 2) by omega, ↓reduceIte]
  have hx : x + 2 - 2 = x := by omega
  rw [hx]

private theorem subst_liftSubst2_add2_two (σ : Nat → LLLTerm) (b : LLLTerm) :
    subst (liftSubst 2 (liftSubst 2 σ)) (rename (liftRen 2 (· + 2)) b) =
      rename (liftRen 2 (· + 2)) (subst (liftSubst 2 σ) b) := by
  rw [subst_rename_all.1, rename_subst_all.1]
  refine subst_congr_all.1 b fun x => ?_
  cases x with
  | zero => simp [liftRen, liftSubst, rename]
  | succ n =>
      cases n with
      | zero => simp [liftRen, liftSubst, rename]
      | succ m =>
          have h1 : ¬ (m + 2 < 2) := by omega
          have h2 : ¬ (m + 2 + 2 < 2) := by omega
          have h3 : m + 2 + 2 - 2 = m + 2 := by omega
          have h4 : m + 2 - 2 = m := by omega
          simp only [liftRen, liftSubst, h1, h2, ↓reduceIte, h3, h4, rename_comp_all.1]
          exact rename_congr_all.1 (σ m) fun y => by
            simp only [Function.comp_apply, liftRen, show ¬ (y + 2 < 2) by omega, ↓reduceIte]
            omega

/-- Parallel term substitution preserves one-step `LLLStep` and `LLLStepList`. -/
theorem lllStep_subst :
    (∀ {t t'}, LLLStep t t' → ∀ σ : Nat → LLLTerm, LLLStep (subst σ t) (subst σ t')) ∧
    (∀ {ts ts'}, LLLStepList ts ts' → ∀ σ : Nat → LLLTerm, LLLStepList (substList σ ts) (substList σ ts')) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b σ; exact .betaUnit _
  · intro ty b a hb σ
    rw [subst, subst, subst_substTop]
    exact .betaLolli ty _ _ (by rw [occCount_subst_lift 1 σ b (by omega)]; exact hb)
  · intro a b u h0 h1 σ
    rw [subst, subst, subst_substPair]
    exact .betaTensor _ _ _
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h0)
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h1)
  · intro env ty v u₁ u₂ h0 he hc σ
    have hlen := substList_length σ env
    rw [subst, subst, subst_substPrefix σ (v :: env) u₁ hc]
    simpa [substList] using LLLStep.betaOplusL (substList σ env) ty (subst σ v) u₁ u₂
      h0 (fun i hi => he i (by rwa [hlen] at hi)) (by rwa [hlen])
  · intro env ty v u₁ u₂ h0 he hc σ
    have hlen := substList_length σ env
    rw [subst, subst, subst_substPrefix σ (v :: env) u₂ hc]
    simpa [substList] using LLLStep.betaOplusR (substList σ env) ty (subst σ v) u₁ u₂
      h0 (fun i hi => he i (by rwa [hlen] at hi)) (by rwa [hlen])
  · intro b ty σ
    rw [subst, subst, subst_tySubstTermTop]
    exact .betaForall _ ty
  · intro b₀ u σ; exact .betaWeaken0 b₀ _
  · intro s b₀ u σ; exact .betaWeaken1 (subst σ s) b₀ _
  · intro b₀ u h0 h1 hc σ
    have hcl : subst σ (.lightProm none b₀) = .lightProm none b₀ := rfl
    rw [subst, subst_substPair, hcl]
    exact .betaContract0 b₀ _
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h0)
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h1) hc
  · intro s b₀ u h0 h1 hb hc σ
    simp only [subst, substOpt]
    rw [subst_substContract1]
    exact .betaContract1 (subst σ s) b₀ _
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h0)
      (by rw [occCount_subst_lift 2 σ u (by omega)]; exact h1) hb hc
  · intro b₀ b h0 hc hc0 σ; exact .betaLightLight0 b₀ b h0 hc hc0
  · intro s b₀ b h0 hc hb hc0 σ; exact .betaLightLight1 (subst σ s) b₀ b h0 hc hb hc0
  · intro vs₁ vs₂ b₀ b ho hc σ
    have hlen := substList_length σ vs₁
    simp only [subst, substList_append, substList, substOpt]
    rw [← hlen]
    exact .betaParaLight0 (substList σ vs₁) (substList σ vs₂) b₀ b (by rwa [hlen]) hc
  · intro vs₁ vs₂ s b₀ b ho hb hc σ
    have hlen := substList_length σ vs₁
    simp only [subst, substList_append, substList, substOpt]
    rw [← hlen]
    exact .betaParaLight1 (substList σ vs₁) (substList σ vs₂) (subst σ s) b₀ b
      (by rwa [hlen]) hb hc
  · intro vs₁ vs₂ args b₀ b ho hi hc σ
    have hlen1 := substList_length σ vs₁
    have hlen0 := substList_length σ args
    simp only [subst, substList_append, substList]
    rw [← hlen1, ← hlen0]
    exact .betaParaPara (substList σ vs₁) (substList σ vs₂) (substList σ args) b₀ b
      (by rwa [hlen1]) (fun i hlt => hi i (by rwa [hlen0] at hlt)) (by rwa [hlen0])
  · intro s a b σ; exact .commLetUnitWeak _ _ _
  · intro s a b σ
    simp only [subst]; rw [subst_liftSubst2_add2]
    exact .commLetUnitCont _ _ _
  · intro s f a σ; exact .commAppWeak _ _ _
  · intro s f a σ
    simp only [subst]; rw [subst_liftSubst2_add2]
    exact .commAppCont _ _ _
  · intro s p b σ; exact .commLetPairWeak _ _ _
  · intro s p b σ
    simp only [subst]; rw [subst_liftSubst2_add2_two]
    exact .commLetPairCont _ _ _
  · intro env s scrut u₁ u₂ σ; exact .commCaseSumWeak _ _ _ _ _
  · intro env s scrut u₁ u₂ σ
    simp only [subst]
    have henv : substList (liftSubst 2 σ) (renameList (· + 2) env) =
        renameList (· + 2) (substList σ env) := by
      induction env with
      | nil => rfl
      | cons x xs ih => simp only [renameList, substList, ih, subst_liftSubst2_add2]
    rw [henv]; exact .commCaseSumCont _ _ _ _ _
  · intro s f ty σ; exact .commTAppWeak _ _ ty
  · intro s f ty σ; exact .commTAppCont _ _ ty
  · intro s s₁ u σ; exact .commWeakWeak _ _ _
  · intro s s₁ u σ
    simp only [subst]; rw [subst_liftSubst2_add2]
    exact .commWeakCont _ _ _
  · intro s s₁ u σ; exact .commContWeak _ _ _
  · intro s s₁ u σ
    simp only [subst]; rw [subst_liftSubst2_add2_two]
    exact .commContCont _ _ _
  · intro _ _ _ _ ih σ; exact .stepLetUnitL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetUnitR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLam (ih _)
  · intro _ _ _ _ ih σ; exact .stepAppL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepAppR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairR (ih _)
  · intro _ _ _ _ ih σ; exact .stepInl (ih σ)
  · intro _ _ _ _ ih σ; exact .stepInr (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseEnv (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseScrut (ih σ)
  · intro _ _ _ _ _ hs _ σ; exact .stepCaseL hs
  · intro _ _ _ _ _ hs _ σ; exact .stepCaseR hs
  · intro _ _ _ ih σ; exact .stepTLam (ih _)
  · intro _ _ _ _ ih σ; exact .stepTApp (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLightPromArg (ih σ)
  · intro _ _ _ hs _ σ; exact .stepLightPromBody hs
  · intro _ _ _ _ ih σ; exact .stepParaPromArgs (ih σ)
  · intro _ _ _ hs _ σ; exact .stepParaPromBody hs
  · intro _ _ _ _ ih σ; exact .stepWeakenScrut (ih σ)
  · intro _ _ _ _ ih σ; exact .stepWeakenBody (ih σ)
  · intro _ _ _ _ ih σ; exact .stepContractScrut (ih σ)
  · intro _ _ _ _ ih σ; exact .stepContractBody (ih _)
  · intro _ _ _ _ ih σ; exact .head (ih σ)
  · intro _ _ _ _ ih σ; exact .tail (ih σ)

/-- Multi-step substitution stability of `LLLSteps`. -/
theorem lllSteps_subst {t t' : LLLTerm} {n : Nat} (σ : Nat → LLLTerm)
    (h : LLLSteps t n t') : LLLSteps (subst σ t) n (subst σ t') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (lllStep_subst.1 hs σ) ih

private theorem tySubstTermList_length (σ : Nat → LLLTy) :
    ∀ xs : List LLLTerm, (tySubstTermList σ xs).length = xs.length
  | [] => rfl
  | _ :: xs => by simp [tySubstTermList, tySubstTermList_length σ xs]

private theorem tySubstTerm_substTop (σ : Nat → LLLTy) (v b : LLLTerm) :
    tySubstTerm σ (substTop v b) = substTop (tySubstTerm σ v) (tySubstTerm σ b) := by
  simp only [substTop, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm σ b) fun | 0 => rfl | _ + 1 => rfl

private theorem tySubstTerm_substPair (σ : Nat → LLLTy) (v₀ v₁ u : LLLTerm) :
    tySubstTerm σ (substPair v₀ v₁ u) =
      substPair (tySubstTerm σ v₀) (tySubstTerm σ v₁) (tySubstTerm σ u) := by
  simp only [substPair, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm σ u) fun | 0 => rfl | 1 => rfl | _ + 2 => rfl

private theorem tySubstTermList_getElem (σ : Nat → LLLTy) :
    ∀ (xs : List LLLTerm) {i : Nat} (hi : i < xs.length),
      (tySubstTermList σ xs)[i]'(by rw [tySubstTermList_length]; exact hi) = tySubstTerm σ (xs[i]'hi)
  | _ :: _, 0, _ => rfl
  | _ :: xs, _ + 1, hi => tySubstTermList_getElem σ xs (Nat.lt_of_succ_lt_succ hi)

private theorem tySubstTerm_substPrefix (σ : Nat → LLLTy) (vs : List LLLTerm) (u : LLLTerm) :
    tySubstTerm σ (substPrefix vs u) = substPrefix (tySubstTermList σ vs) (tySubstTerm σ u) := by
  simp only [substPrefix, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm σ u) fun x => ?_
  have hlen := tySubstTermList_length σ vs
  by_cases hx : x < vs.length
  · have hlt : x < (tySubstTermList σ vs).length := by rw [hlen]; exact hx
    simp only [hx, hlt, ↓reduceDIte, tySubstTermList_getElem]
  · have hlt : ¬ x < (tySubstTermList σ vs).length := by rw [hlen]; exact hx
    simp [hx, tySubstTerm, hlen]

private theorem tySubstTerm_substContract1 (σ : Nat → LLLTy) (b₀ u : LLLTerm) :
    tySubstTerm σ (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) =
      substContract1 (.lightProm (some (.var 0)) (tySubstTerm σ b₀))
        (.lightProm (some (.var 1)) (tySubstTerm σ b₀)) (tySubstTerm σ u) := by
  simp only [substContract1, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm σ u) fun
    | 0 => by simp [tySubstTerm, tySubstTermOpt]
    | 1 => by simp [tySubstTerm, tySubstTermOpt]
    | _ + 2 => rfl

private theorem tySubstTerm_substSplice (σ : Nat → LLLTy) (i m : Nat) (b₀ b : LLLTerm) :
    tySubstTerm σ (substSplice i m b₀ b) = substSplice i m (tySubstTerm σ b₀) (tySubstTerm σ b) := by
  simp only [substSplice, tySubstTerm_subst_all.1]
  refine subst_congr_all.1 (tySubstTerm σ b) fun x => ?_
  by_cases hx : x < i
  · simp [hx, tySubstTerm]
  · by_cases hxeq : x == i
    · simp [hx, hxeq, tySubstTerm_rename_all.1]
    · simp [hx, hxeq, tySubstTerm]

private theorem tySubstTerm_tySubstTermTop (σ : Nat → LLLTy) (b : LLLTerm) (ty : LLLTy) :
    tySubstTerm σ (tySubstTermTop b ty) =
      tySubstTermTop (tySubstTerm (liftTySubst σ) b) (tySubst σ ty) := by
  simp only [tySubstTermTop, tySubstTerm_comp_all.1]
  refine tySubstTerm_congr_all.1 b fun x => ?_
  cases x with
  | zero => rfl
  | succ n => simp [tySubst, liftTySubst, tyShift, tySubst_tyRename, tySubst_id]

/-- Type substitution preserves one-step `LLLStep` and `LLLStepList`. -/
theorem lllStep_tySubstTerm :
    (∀ {t t'}, LLLStep t t' → ∀ σ : Nat → LLLTy, LLLStep (tySubstTerm σ t) (tySubstTerm σ t')) ∧
    (∀ {ts ts'}, LLLStepList ts ts' →
      ∀ σ : Nat → LLLTy, LLLStepList (tySubstTermList σ ts) (tySubstTermList σ ts')) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b σ; exact .betaUnit _
  · intro ty b a hb σ
    rw [tySubstTerm, tySubstTerm, tySubstTerm_substTop]
    exact .betaLolli (tySubst σ ty) _ _ (by rw [occCount_tySubstTerm_all.1]; exact hb)
  · intro a b u h0 h1 σ
    rw [tySubstTerm, tySubstTerm, tySubstTerm_substPair]
    exact .betaTensor _ _ _
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (by rw [occCount_tySubstTerm_all.1]; exact h1)
  · intro env ty v u₁ u₂ h0 he hc σ
    have hlen := tySubstTermList_length σ env
    rw [tySubstTerm, tySubstTerm, tySubstTerm_substPrefix]
    simpa [tySubstTermList] using LLLStep.betaOplusL (tySubstTermList σ env) (tySubst σ ty)
      (tySubstTerm σ v) (tySubstTerm σ u₁) (tySubstTerm σ u₂)
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (fun i hi => by rw [occCount_tySubstTerm_all.1]; exact he i (by rwa [hlen] at hi))
      (by rw [closedAt_tySubstTerm_all.1]; rwa [hlen])
  · intro env ty v u₁ u₂ h0 he hc σ
    have hlen := tySubstTermList_length σ env
    rw [tySubstTerm, tySubstTerm, tySubstTerm_substPrefix]
    simpa [tySubstTermList] using LLLStep.betaOplusR (tySubstTermList σ env) (tySubst σ ty)
      (tySubstTerm σ v) (tySubstTerm σ u₁) (tySubstTerm σ u₂)
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (fun i hi => by rw [occCount_tySubstTerm_all.1]; exact he i (by rwa [hlen] at hi))
      (by rw [closedAt_tySubstTerm_all.1]; rwa [hlen])
  · intro b ty σ
    rw [tySubstTerm, tySubstTerm, tySubstTerm_tySubstTermTop]
    exact .betaForall _ (tySubst σ ty)
  · intro b₀ u σ; exact .betaWeaken0 _ _
  · intro s b₀ u σ; exact .betaWeaken1 _ _ _
  · intro b₀ u h0 h1 hc σ
    rw [tySubstTerm, tySubstTerm_substPair]
    exact .betaContract0 (tySubstTerm σ b₀) _
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (by rw [occCount_tySubstTerm_all.1]; exact h1)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
  · intro s b₀ u h0 h1 hb hc σ
    simp only [tySubstTerm, tySubstTermOpt]
    rw [tySubstTerm_substContract1]
    exact .betaContract1 (tySubstTerm σ s) (tySubstTerm σ b₀) _
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (by rw [occCount_tySubstTerm_all.1]; exact h1)
      (by rw [occCount_tySubstTerm_all.1]; exact hb)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
  · intro b₀ b h0 hc hc0 σ
    simp only [tySubstTerm, tySubstTermOpt]
    rw [tySubstTerm_substTop]
    exact .betaLightLight0 (tySubstTerm σ b₀) (tySubstTerm σ b)
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc0)
  · intro s b₀ b h0 hc hb hc0 σ
    simp only [tySubstTerm, tySubstTermOpt]
    rw [tySubstTerm_substTop]
    exact .betaLightLight1 (tySubstTerm σ s) (tySubstTerm σ b₀) (tySubstTerm σ b)
      (by rw [occCount_tySubstTerm_all.1]; exact h0)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
      (by rw [occCount_tySubstTerm_all.1]; exact hb)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc0)
  · intro vs₁ vs₂ b₀ b ho hc σ
    have hlen := tySubstTermList_length σ vs₁
    simp only [tySubstTerm, tySubstTermList_append, tySubstTermList, tySubstTermOpt]
    rw [tySubstTerm_substSplice, ← hlen]
    exact .betaParaLight0 (tySubstTermList σ vs₁) (tySubstTermList σ vs₂) (tySubstTerm σ b₀)
      (tySubstTerm σ b)
      (by rw [occCount_tySubstTerm_all.1]; rwa [hlen])
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
  · intro vs₁ vs₂ s b₀ b ho hb hc σ
    have hlen := tySubstTermList_length σ vs₁
    simp only [tySubstTerm, tySubstTermList_append, tySubstTermList, tySubstTermOpt]
    rw [tySubstTerm_substSplice, ← hlen]
    exact .betaParaLight1 (tySubstTermList σ vs₁) (tySubstTermList σ vs₂) (tySubstTerm σ s)
      (tySubstTerm σ b₀) (tySubstTerm σ b)
      (by rw [occCount_tySubstTerm_all.1]; rwa [hlen])
      (by rw [occCount_tySubstTerm_all.1]; exact hb)
      (by rw [closedAt_tySubstTerm_all.1]; exact hc)
  · intro vs₁ vs₂ args b₀ b ho hi hc σ
    have hlen1 := tySubstTermList_length σ vs₁
    have hlen0 := tySubstTermList_length σ args
    simp only [tySubstTerm, tySubstTermList_append, tySubstTermList]
    rw [tySubstTerm_substSplice, ← hlen1, ← hlen0]
    exact .betaParaPara (tySubstTermList σ vs₁) (tySubstTermList σ vs₂) (tySubstTermList σ args)
      (tySubstTerm σ b₀) (tySubstTerm σ b)
      (by rw [occCount_tySubstTerm_all.1]; rwa [hlen1])
      (fun i hi' => by rw [occCount_tySubstTerm_all.1]; exact hi i (by rwa [hlen0] at hi'))
      (by rw [closedAt_tySubstTerm_all.1]; rwa [hlen0])
  · intro _ _ _ σ; exact .commLetUnitWeak _ _ _
  · intro _ _ _ σ; simp only [tySubstTerm, tySubstTerm_rename_all.1]; exact .commLetUnitCont _ _ _
  · intro _ _ _ σ; exact .commAppWeak _ _ _
  · intro _ _ _ σ; simp only [tySubstTerm, tySubstTerm_rename_all.1]; exact .commAppCont _ _ _
  · intro _ _ _ σ; exact .commLetPairWeak _ _ _
  · intro _ _ _ σ; simp only [tySubstTerm, tySubstTerm_rename_all.1]; exact .commLetPairCont _ _ _
  · intro _ _ _ _ _ σ; exact .commCaseSumWeak _ _ _ _ _
  · intro env s scrut u₁ u₂ σ
    simp only [tySubstTerm]
    have henv : tySubstTermList σ (renameList (· + 2) env) =
        renameList (· + 2) (tySubstTermList σ env) := by
      induction env with
      | nil => rfl
      | cons x xs ih => simp only [renameList, tySubstTermList, ih, tySubstTerm_rename_all.1]
    rw [henv]; exact .commCaseSumCont _ _ _ _ _
  · intro _ _ _ σ; exact .commTAppWeak _ _ _
  · intro _ _ _ σ; exact .commTAppCont _ _ _
  · intro _ _ _ σ; exact .commWeakWeak _ _ _
  · intro _ _ _ σ; simp only [tySubstTerm, tySubstTerm_rename_all.1]; exact .commWeakCont _ _ _
  · intro _ _ _ σ; exact .commContWeak _ _ _
  · intro _ _ _ σ; simp only [tySubstTerm, tySubstTerm_rename_all.1]; exact .commContCont _ _ _
  · intro _ _ _ _ ih σ; exact .stepLetUnitL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetUnitR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLam (ih σ)
  · intro _ _ _ _ ih σ; exact .stepAppL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepAppR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepPairR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairL (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLetPairR (ih σ)
  · intro _ _ _ _ ih σ; exact .stepInl (ih σ)
  · intro _ _ _ _ ih σ; exact .stepInr (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseEnv (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseScrut (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseL (ih σ)
  · intro _ _ _ _ _ _ ih σ; exact .stepCaseR (ih σ)
  · intro _ _ _ ih σ; exact .stepTLam (ih _)
  · intro _ _ _ _ ih σ; exact .stepTApp (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLightPromArg (ih σ)
  · intro _ _ _ _ ih σ; exact .stepLightPromBody (ih σ)
  · intro _ _ _ _ ih σ; exact .stepParaPromArgs (ih σ)
  · intro _ _ _ _ ih σ; exact .stepParaPromBody (ih σ)
  · intro _ _ _ _ ih σ; exact .stepWeakenScrut (ih σ)
  · intro _ _ _ _ ih σ; exact .stepWeakenBody (ih σ)
  · intro _ _ _ _ ih σ; exact .stepContractScrut (ih σ)
  · intro _ _ _ _ ih σ; exact .stepContractBody (ih σ)
  · intro _ _ _ _ ih σ; exact .head (ih σ)
  · intro _ _ _ _ ih σ; exact .tail (ih σ)

/-- Multi-step type-substitution stability of `LLLSteps`. -/
theorem lllSteps_tySubstTerm {t t' : LLLTerm} {n : Nat} (σ : Nat → LLLTy)
    (h : LLLSteps t n t') : LLLSteps (tySubstTerm σ t) n (tySubstTerm σ t') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (lllStep_tySubstTerm.1 hs σ) ih

/-- Multi-step list reduction `LLLStepsList ts n ts'`. -/
inductive LLLStepsList : List LLLTerm → Nat → List LLLTerm → Prop where
  | refl (ts : List LLLTerm) : LLLStepsList ts 0 ts
  | step {ts₁ ts₂ ts₃ : List LLLTerm} {n : Nat} :
      LLLStepList ts₁ ts₂ → LLLStepsList ts₂ n ts₃ → LLLStepsList ts₁ (n + 1) ts₃

/-- Embed a single `LLLStepList` step into `LLLStepsList`. -/
theorem lllStepsList_single {ts ts' : List LLLTerm} (h : LLLStepList ts ts') :
    LLLStepsList ts 1 ts' :=
  .step h (.refl ts')

/-- Transitivity for `LLLStepsList`. -/
theorem lllStepsList_trans {ts₁ ts₂ ts₃ : List LLLTerm} {m n : Nat}
    (h₁ : LLLStepsList ts₁ m ts₂) (h₂ : LLLStepsList ts₂ n ts₃) :
    LLLStepsList ts₁ (m + n) ts₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih => rw [Nat.succ_add]; exact .step hs (ih h₂)

/-- Multi-step congruence on `letUnit` scrutinee. -/
theorem lllSteps_letUnitL {s s' b : LLLTerm} {n : Nat} (h : LLLSteps s n s') :
    LLLSteps (.letUnit s b) n (.letUnit s' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetUnitL hs) ih

/-- Multi-step congruence on `letUnit` body. -/
theorem lllSteps_letUnitR {s b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.letUnit s b) n (.letUnit s b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetUnitR hs) ih

/-- Multi-step congruence under `lam`. -/
theorem lllSteps_lam {ty : LLLTy} {b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.lam ty b) n (.lam ty b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLam hs) ih

/-- Multi-step congruence on `app` function. -/
theorem lllSteps_appL {f f' a : LLLTerm} {n : Nat} (h : LLLSteps f n f') :
    LLLSteps (.app f a) n (.app f' a) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepAppL hs) ih

/-- Multi-step congruence on `app` argument. -/
theorem lllSteps_appR {f a a' : LLLTerm} {n : Nat} (h : LLLSteps a n a') :
    LLLSteps (.app f a) n (.app f a') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepAppR hs) ih

/-- Multi-step congruence on `pair` left component. -/
theorem lllSteps_pairL {a a' b : LLLTerm} {n : Nat} (h : LLLSteps a n a') :
    LLLSteps (.pair a b) n (.pair a' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPairL hs) ih

/-- Multi-step congruence on `pair` right component. -/
theorem lllSteps_pairR {a b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.pair a b) n (.pair a b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepPairR hs) ih

/-- Multi-step congruence on `letPair` scrutinee. -/
theorem lllSteps_letPairL {s s' b : LLLTerm} {n : Nat} (h : LLLSteps s n s') :
    LLLSteps (.letPair s b) n (.letPair s' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetPairL hs) ih

/-- Multi-step congruence on `letPair` body. -/
theorem lllSteps_letPairR {s b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.letPair s b) n (.letPair s b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLetPairR hs) ih

/-- Multi-step congruence under `inl`. -/
theorem lllSteps_inl {ty : LLLTy} {v v' : LLLTerm} {n : Nat} (h : LLLSteps v n v') :
    LLLSteps (.inl ty v) n (.inl ty v') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepInl hs) ih

/-- Multi-step congruence under `inr`. -/
theorem lllSteps_inr {ty : LLLTy} {v v' : LLLTerm} {n : Nat} (h : LLLSteps v n v') :
    LLLSteps (.inr ty v) n (.inr ty v') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepInr hs) ih

/-- Multi-step congruence on `caseSum` environment list. -/
theorem lllSteps_caseEnv {env env' : List LLLTerm} {s u₁ u₂ : LLLTerm} {n : Nat}
    (h : LLLStepsList env n env') : LLLSteps (.caseSum env s u₁ u₂) n (.caseSum env' s u₁ u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseEnv hs) ih

/-- Multi-step congruence on `caseSum` scrutinee. -/
theorem lllSteps_caseScrut {env : List LLLTerm} {s s' u₁ u₂ : LLLTerm} {n : Nat}
    (h : LLLSteps s n s') : LLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s' u₁ u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseScrut hs) ih

/-- Multi-step congruence on `caseSum` left branch. -/
theorem lllSteps_caseL {env : List LLLTerm} {s u₁ u₁' u₂ : LLLTerm} {n : Nat}
    (h : LLLSteps u₁ n u₁') : LLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s u₁' u₂) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseL hs) ih

/-- Multi-step congruence on `caseSum` right branch. -/
theorem lllSteps_caseR {env : List LLLTerm} {s u₁ u₂ u₂' : LLLTerm} {n : Nat}
    (h : LLLSteps u₂ n u₂') : LLLSteps (.caseSum env s u₁ u₂) n (.caseSum env s u₁ u₂') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepCaseR hs) ih

/-- Multi-step congruence under `tLam`. -/
theorem lllSteps_tLam {b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.tLam b) n (.tLam b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepTLam hs) ih

/-- Multi-step congruence on `tApp`. -/
theorem lllSteps_tApp {f f' : LLLTerm} {ty : LLLTy} {n : Nat} (h : LLLSteps f n f') :
    LLLSteps (.tApp f ty) n (.tApp f' ty) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepTApp hs) ih

/-- Multi-step congruence on `lightProm` argument. -/
theorem lllSteps_lightPromArg {s s' b : LLLTerm} {n : Nat} (h : LLLSteps s n s') :
    LLLSteps (.lightProm (some s) b) n (.lightProm (some s') b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLightPromArg hs) ih

/-- Multi-step congruence on `lightProm` body. -/
theorem lllSteps_lightPromBody {arg? : Option LLLTerm} {b b' : LLLTerm} {n : Nat}
    (h : LLLSteps b n b') : LLLSteps (.lightProm arg? b) n (.lightProm arg? b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepLightPromBody hs) ih

/-- Multi-step congruence on `paraProm` argument list. -/
theorem lllSteps_paraPromArgs {args args' : List LLLTerm} {b : LLLTerm} {n : Nat}
    (h : LLLStepsList args n args') : LLLSteps (.paraProm args b) n (.paraProm args' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepParaPromArgs hs) ih

/-- Multi-step congruence on `paraProm` body. -/
theorem lllSteps_paraPromBody {args : List LLLTerm} {b b' : LLLTerm} {n : Nat}
    (h : LLLSteps b n b') : LLLSteps (.paraProm args b) n (.paraProm args b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepParaPromBody hs) ih

/-- Multi-step congruence on `weakenBang` scrutinee. -/
theorem lllSteps_weakenScrut {s s' b : LLLTerm} {n : Nat} (h : LLLSteps s n s') :
    LLLSteps (.weakenBang s b) n (.weakenBang s' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepWeakenScrut hs) ih

/-- Multi-step congruence on `weakenBang` body. -/
theorem lllSteps_weakenBody {s b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.weakenBang s b) n (.weakenBang s b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepWeakenBody hs) ih

/-- Multi-step congruence on `contractBang` scrutinee. -/
theorem lllSteps_contractScrut {s s' b : LLLTerm} {n : Nat} (h : LLLSteps s n s') :
    LLLSteps (.contractBang s b) n (.contractBang s' b) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepContractScrut hs) ih

/-- Multi-step congruence on `contractBang` body. -/
theorem lllSteps_contractBody {s b b' : LLLTerm} {n : Nat} (h : LLLSteps b n b') :
    LLLSteps (.contractBang s b) n (.contractBang s b') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.stepContractBody hs) ih

/-- Multi-step head congruence for `LLLStepsList`. -/
theorem lllStepsList_head {t t' : LLLTerm} {ts : List LLLTerm} {n : Nat}
    (h : LLLSteps t n t') : LLLStepsList (t :: ts) n (t' :: ts) := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.head hs) ih

/-- Multi-step tail congruence for `LLLStepsList`. -/
theorem lllStepsList_tail {t : LLLTerm} {ts ts' : List LLLTerm} {n : Nat}
    (h : LLLStepsList ts n ts') : LLLStepsList (t :: ts) n (t :: ts') := by
  induction h with | refl => exact .refl _ | step hs _ ih => exact .step (.tail hs) ih

private theorem lllStepList_append_right (c : List LLLTerm) :
    ∀ {a b : List LLLTerm}, LLLStepList a b → LLLStepList (a ++ c) (b ++ c)
  | _, _, .head h0 => .head h0
  | _, _, .tail h0 => .tail (lllStepList_append_right c h0)

private theorem lllStepsList_append_left :
    ∀ (xs' : List LLLTerm) {ys ys' : List LLLTerm} {n : Nat},
      LLLStepsList ys n ys' → LLLStepsList (xs' ++ ys) n (xs' ++ ys')
  | [], _, _, _, hy => hy
  | _ :: xs', _, _, _, hy => lllStepsList_tail (lllStepsList_append_left xs' hy)

/-- Multi-step `LLLStepList` lifting across `xs ++ ys`. -/
theorem lllStepsList_append {xs xs' ys ys' : List LLLTerm} {m n : Nat}
    (hx : LLLStepsList xs m xs') (hy : LLLStepsList ys n ys') :
    LLLStepsList (xs ++ ys) (m + n) (xs' ++ ys') := by
  have h1 : LLLStepsList (xs ++ ys) m (xs' ++ ys) := by
    induction hx with
    | refl => exact .refl _
    | step hs _ ih => exact .step (lllStepList_append_right ys hs) ih
  exact lllStepsList_trans h1 (lllStepsList_append_left xs' hy)

/-- Multi-step pointwise reduction inside `subst σ t` when each substitute reduces `σ x ↦* σ' x`. -/
theorem lllSteps_subst_pointwise :
    (∀ (t : LLLTerm) (σ σ' : Nat → LLLTerm),
      (∀ x, ∃ k, LLLSteps (σ x) k (σ' x)) →
      ∃ n, LLLSteps (subst σ t) n (subst σ' t)) ∧
    (∀ (o : Option LLLTerm) (σ σ' : Nat → LLLTerm),
      (∀ x, ∃ k, LLLSteps (σ x) k (σ' x)) →
      match o with
      | none => True
      | some s => ∃ n, LLLSteps (subst σ s) n (subst σ' s)) ∧
    (∀ (ts : List LLLTerm) (σ σ' : Nat → LLLTerm),
      (∀ x, ∃ k, LLLSteps (σ x) k (σ' x)) →
      ∃ n, LLLStepsList (substList σ ts) n (substList σ' ts)) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ σ' hσ; exact hσ x
  · intro _ _ _; exact ⟨0, .refl _⟩
  · intro _ _ ihs ihb σ σ' hσ
    obtain ⟨n₁, hs⟩ := ihs σ σ' hσ
    obtain ⟨n₂, hb⟩ := ihb σ σ' hσ
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_letUnitL hs) (lllSteps_letUnitR hb)⟩
  · intro _ _ ihb σ σ' hσ
    have hσ' : ∀ x, ∃ k, LLLSteps (liftSubst 1 σ x) k (liftSubst 1 σ' x) := fun
      | 0 => ⟨0, .refl _⟩
      | x + 1 => let ⟨k, hk⟩ := hσ x; ⟨k, lllSteps_rename (· + 1) hk⟩
    obtain ⟨n, hb⟩ := ihb (liftSubst 1 σ) (liftSubst 1 σ') hσ'
    exact ⟨n, lllSteps_lam hb⟩
  · intro _ _ ihf iha σ σ' hσ
    obtain ⟨n₁, hf⟩ := ihf σ σ' hσ
    obtain ⟨n₂, ha⟩ := iha σ σ' hσ
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_appL hf) (lllSteps_appR ha)⟩
  · intro _ _ iha ihb σ σ' hσ
    obtain ⟨n₁, ha⟩ := iha σ σ' hσ
    obtain ⟨n₂, hb⟩ := ihb σ σ' hσ
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_pairL ha) (lllSteps_pairR hb)⟩
  · intro _ _ ihs ihb σ σ' hσ
    obtain ⟨n₁, hs⟩ := ihs σ σ' hσ
    have hσ' : ∀ x, ∃ k, LLLSteps (liftSubst 2 σ x) k (liftSubst 2 σ' x) := fun
      | 0 => ⟨0, .refl _⟩
      | 1 => ⟨0, .refl _⟩
      | x + 2 => let ⟨k, hk⟩ := hσ x; ⟨k, lllSteps_rename (· + 2) hk⟩
    obtain ⟨n₂, hb⟩ := ihb (liftSubst 2 σ) (liftSubst 2 σ') hσ'
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_letPairL hs) (lllSteps_letPairR hb)⟩
  · intro _ _ ihv σ σ' hσ; obtain ⟨n, hv⟩ := ihv σ σ' hσ; exact ⟨n, lllSteps_inl hv⟩
  · intro _ _ ihv σ σ' hσ; obtain ⟨n, hv⟩ := ihv σ σ' hσ; exact ⟨n, lllSteps_inr hv⟩
  · intro _ _ _ _ ihe ihs _ _ σ σ' hσ
    obtain ⟨n₁, he⟩ := ihe σ σ' hσ
    obtain ⟨n₂, hs⟩ := ihs σ σ' hσ
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_caseEnv he) (lllSteps_caseScrut hs)⟩
  · intro _ ihb σ σ' hσ
    have hσ' : ∀ x, ∃ k, LLLSteps (tyShiftTerm (σ x)) k (tyShiftTerm (σ' x)) := fun x =>
      let ⟨k, hk⟩ := hσ x; ⟨k, lllSteps_tySubstTerm _ hk⟩
    obtain ⟨n, hb⟩ := ihb _ _ hσ'
    exact ⟨n, lllSteps_tLam hb⟩
  · intro _ _ ihf σ σ' hσ; obtain ⟨n, hf⟩ := ihf σ σ' hσ; exact ⟨n, lllSteps_tApp hf⟩
  · intro arg? _ iho _ σ σ' hσ
    cases arg? with
    | none => exact ⟨0, .refl _⟩
    | some _ =>
        obtain ⟨n, hs⟩ := iho σ σ' hσ
        exact ⟨n, lllSteps_lightPromArg hs⟩
  · intro _ _ iha _ σ σ' hσ; obtain ⟨n, ha⟩ := iha σ σ' hσ; exact ⟨n, lllSteps_paraPromArgs ha⟩
  · intro _ _ ihs ihb σ σ' hσ
    obtain ⟨n₁, hs⟩ := ihs σ σ' hσ
    obtain ⟨n₂, hb⟩ := ihb σ σ' hσ
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_weakenScrut hs) (lllSteps_weakenBody hb)⟩
  · intro _ _ ihs ihb σ σ' hσ
    obtain ⟨n₁, hs⟩ := ihs σ σ' hσ
    have hσ' : ∀ x, ∃ k, LLLSteps (liftSubst 2 σ x) k (liftSubst 2 σ' x) := fun
      | 0 => ⟨0, .refl _⟩
      | 1 => ⟨0, .refl _⟩
      | x + 2 => let ⟨k, hk⟩ := hσ x; ⟨k, lllSteps_rename (· + 2) hk⟩
    obtain ⟨n₂, hb⟩ := ihb (liftSubst 2 σ) (liftSubst 2 σ') hσ'
    exact ⟨n₁ + n₂, lllSteps_trans (lllSteps_contractScrut hs) (lllSteps_contractBody hb)⟩
  · intro _ _ _; trivial
  · intro _ iht σ σ' hσ; exact iht σ σ' hσ
  · intro _ _ _; exact ⟨0, .refl _⟩
  · intro _ _ iht ihts σ σ' hσ
    obtain ⟨n₁, ht⟩ := iht σ σ' hσ
    obtain ⟨n₂, hts⟩ := ihts σ σ' hσ
    exact ⟨n₁ + n₂, lllStepsList_trans (lllStepsList_head ht) (lllStepsList_tail hts)⟩

/-- Argument reduction in `substTop v b` lifts to multi-step `LLLSteps`. -/
theorem lllSteps_substTop_arg {v v' b : LLLTerm} (hv : LLLStep v v') :
    ∃ n, LLLSteps (substTop v b) n (substTop v' b) :=
  lllSteps_subst_pointwise.1 b _ _ fun
    | 0 => ⟨1, lllSteps_single hv⟩
    | _ + 1 => ⟨0, .refl _⟩

/-- Argument reduction in `substPair v₀ v₁ u` lifts to multi-step `LLLSteps`. -/
theorem lllSteps_substPair_arg {v₀ v₀' v₁ v₁' u : LLLTerm}
    (h0 : ∃ n, LLLSteps v₀ n v₀') (h1 : ∃ n, LLLSteps v₁ n v₁') :
    ∃ n, LLLSteps (substPair v₀ v₁ u) n (substPair v₀' v₁' u) :=
  lllSteps_subst_pointwise.1 u _ _ fun
    | 0 => h0
    | 1 => h1
    | _ + 2 => ⟨0, .refl _⟩

/-- Argument reduction in `substSplice i m b₀ b` lifts to multi-step `LLLSteps`. -/
theorem lllSteps_substSplice_arg (i m : Nat) {b₀ b₀' b : LLLTerm} (hb : LLLStep b₀ b₀') :
    ∃ n, LLLSteps (substSplice i m b₀ b) n (substSplice i m b₀' b) :=
  lllSteps_subst_pointwise.1 b _ _ fun x => by
    by_cases hx : x < i
    · simp [hx]; exact ⟨0, .refl _⟩
    · by_cases hxeq : x == i
      · simp [hx, hxeq]; exact ⟨1, lllSteps_single (lllStep_rename.1 hb _)⟩
      · simp [hx, hxeq]; exact ⟨0, .refl _⟩

private theorem closedAt_mono_all :
    (∀ (t : LLLTerm) {k m : Nat}, k ≤ m → closedAt k t = true → closedAt m t = true) ∧
    (∀ (o : Option LLLTerm) {k m : Nat}, k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
    (∀ (ts : List LLLTerm) {k m : Nat}, k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m hkm hk; simp only [closedAt, decide_eq_true_eq] at hk ⊢; omega
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih (Nat.succ_le_succ hkm) hk
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (by omega) hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ _ ih1 ih2 _ _ k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (by omega) hk.2⟩
  · intro _ _ _ h; exact h
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ h; exact h
  · intro _ _ ih1 ih2 k m hkm hk
    simp only [closedAtList, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩

private theorem closedAt_rename_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat) (k m : Nat),
      (∀ x, x < k → ρ x < m) → closedAt k t = true → closedAt m (rename ρ t) = true) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat) (k m : Nat),
      (∀ x, x < k → ρ x < m) → closedAtOpt k o = true → closedAtOpt m (renameOpt ρ o) = true) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat) (k m : Nat),
      (∀ x, x < k → ρ x < m) → closedAtList k ts = true → closedAtList m (renameList ρ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ k m hρ hk
    simp only [rename, closedAt, decide_eq_true_eq] at hk ⊢; exact hρ x hk
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩
  · intro _ _ ih ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢
    refine ih (liftRen 1 ρ) (k + 1) (m + 1) (fun x hx => ?_) hk
    cases x with
    | zero => simp [liftRen]
    | succ n =>
        simp only [liftRen, show ¬ (n + 1 < 1) by omega, ↓reduceIte]
        exact Nat.succ_lt_succ (hρ n (by omega))
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    refine ⟨ih1 ρ k m hρ hk.1, ih2 (liftRen 2 ρ) (k + 2) (m + 2) (fun x hx => ?_) hk.2⟩
    by_cases hx2 : x < 2
    · simp [liftRen, hx2]; omega
    · simp only [liftRen, hx2, ↓reduceIte]
      have hlt := hρ (x - 2) (by omega); omega
  · intro _ _ ih ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ ih ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ _ _ ih1 ih2 _ _ ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩
  · intro _ ih ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ ih ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ ih _ ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ ih _ ρ k m hρ hk
    simp only [rename, closedAt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [rename, closedAt, Bool.and_eq_true] at hk ⊢
    refine ⟨ih1 ρ k m hρ hk.1, ih2 (liftRen 2 ρ) (k + 2) (m + 2) (fun x hx => ?_) hk.2⟩
    by_cases hx2 : x < 2
    · simp [liftRen, hx2]; omega
    · simp only [liftRen, hx2, ↓reduceIte]
      have hlt := hρ (x - 2) (by omega); omega
  · intro _ _ _ _ h; exact h
  · intro _ ih ρ k m hρ hk
    simp only [renameOpt, closedAtOpt] at hk ⊢; exact ih ρ k m hρ hk
  · intro _ _ _ _ h; exact h
  · intro _ _ ih1 ih2 ρ k m hρ hk
    simp only [renameList, closedAtList, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 ρ k m hρ hk.1, ih2 ρ k m hρ hk.2⟩

private theorem closedAt_subst_all :
    (∀ (t : LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAt m (subst σ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → closedAt m (σ x) = true) →
        closedAtOpt m (substOpt σ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → closedAt m (σ x) = true) →
        closedAtList m (substList σ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m σ hk hσ
    simp only [closedAt, decide_eq_true_eq] at hk; exact hσ x hk
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢
    refine ih (k + 1) (m + 1) (liftSubst 1 σ) hk fun x hx => ?_
    cases x with
    | zero => simp [liftSubst, closedAt]
    | succ n =>
        simp only [liftSubst, show ¬ (n + 1 < 1) by omega, ↓reduceIte]
        exact closedAt_rename_all.1 _ (· + 1) m (m + 1) (fun _ h => by omega) (hσ n (by omega))
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    refine ⟨ih1 k m σ hk.1 hσ, ih2 (k + 2) (m + 2) (liftSubst 2 σ) hk.2 fun x hx => ?_⟩
    by_cases hx2 : x < 2
    · simp [liftSubst, hx2, closedAt]; omega
    · simp only [liftSubst, hx2, ↓reduceIte]
      exact closedAt_rename_all.1 _ (· + 2) m (m + 2) (fun _ h => by omega) (hσ (x - 2) (by omega))
  · intro _ _ ih k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ ih k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ _ _ ih1 ih2 _ _ k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ ih k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢
    refine ih k m _ hk fun x hx => ?_
    simp only [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hσ x hx
  · intro _ _ ih k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ ih _ k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ ih _ k m σ hk hσ
    simp only [subst, closedAt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [subst, closedAt, Bool.and_eq_true] at hk ⊢
    refine ⟨ih1 k m σ hk.1 hσ, ih2 (k + 2) (m + 2) (liftSubst 2 σ) hk.2 fun x hx => ?_⟩
    by_cases hx2 : x < 2
    · simp [liftSubst, hx2, closedAt]; omega
    · simp only [liftSubst, hx2, ↓reduceIte]
      exact closedAt_rename_all.1 _ (· + 2) m (m + 2) (fun _ h => by omega) (hσ (x - 2) (by omega))
  · intro _ _ _ h _; exact h
  · intro _ ih k m σ hk hσ
    simp only [substOpt, closedAtOpt] at hk ⊢; exact ih k m σ hk hσ
  · intro _ _ _ h _; exact h
  · intro _ _ ih1 ih2 k m σ hk hσ
    simp only [substList, closedAtList, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 k m σ hk.1 hσ, ih2 k m σ hk.2 hσ⟩

private theorem occCount_eq_zero_of_closedAt_all :
    (∀ (t : LLLTerm) {k x : Nat}, closedAt k t = true → k ≤ x → occCount x t = 0) ∧
    (∀ (o : Option LLLTerm) {k x : Nat}, closedAtOpt k o = true → k ≤ x → occCountOpt x o = 0) ∧
    (∀ (ts : List LLLTerm) {k x : Nat}, closedAtList k ts = true → k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y k x hk hx; simp only [closedAt, decide_eq_true_eq] at hk
    have hne : x ≠ y := by omega
    simp [occCount, hne]
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih k x hk hx; exact ih hk (by omega)
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 hk.2 (show k + 2 ≤ x + 2 by omega)
    simp [occCount, ih1 hk.1 hx, h2]
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _ ih1 ih2 _ _ k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    have h2 := ih2 hk.2 (show k + 2 ≤ x + 2 by omega)
    simp [occCount, ih1 hk.1 hx, h2]
  · intro _ _ _ _; rfl
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 hk.1 hx, ih2 hk.2 hx]

private def sumOcc (f : Nat → Nat) : List LLLTerm → Nat → Nat → Nat
  | [], _, _ => 0
  | v :: vs, k, z => f k * occCount z v + sumOcc f vs (k + 1) z

private theorem sumOcc_add (f g h : Nat → Nat) (hf : ∀ m, f m = g m + h m) :
    ∀ (vs : List LLLTerm) (k z : Nat), sumOcc f vs k z = sumOcc g vs k z + sumOcc h vs k z
  | [], _, _ => rfl
  | v :: vs, k, z => by
      simp only [sumOcc, hf k, Nat.add_mul, sumOcc_add f g h hf vs (k + 1) z]
      omega

private theorem sumOcc_shift (f : Nat → Nat) (s : Nat) :
    ∀ (vs : List LLLTerm) (k z : Nat),
      sumOcc (fun m => f (m + s)) vs k z = sumOcc f vs (k + s) z
  | [], _, _ => rfl
  | _ :: vs, k, z => by
      have hk1 : k + 1 + s = k + s + 1 := by omega
      simp only [sumOcc, sumOcc_shift f s vs (k + 1) z, hk1]

private theorem sumOcc_le_list (f : Nat → Nat) :
    ∀ (vs : List LLLTerm) (k z : Nat),
      (∀ i, i < vs.length → f (k + i) ≤ 1) → sumOcc f vs k z ≤ occCountList z vs
  | [], _, _, _ => Nat.zero_le _
  | v :: vs, k, z, hf => by
      have h0 : f k ≤ 1 := by simpa using hf 0 (Nat.zero_lt_succ _)
      have htail : sumOcc f vs (k + 1) z ≤ occCountList z vs :=
        sumOcc_le_list f vs (k + 1) z fun i hi => by
          have hk : k + (i + 1) = k + 1 + i := by omega
          rw [← hk]; exact hf (i + 1) (Nat.succ_lt_succ hi)
      have hm : f k * occCount z v ≤ 1 * occCount z v := Nat.mul_le_mul_right _ h0
      simp only [sumOcc, occCountList, Nat.one_mul] at hm ⊢
      omega

private theorem sumOcc_var :
    ∀ (vs : List LLLTerm) (k z x : Nat) (_hk : k ≤ x) (hlt : x - k < vs.length),
      occCount z (vs[x - k]'hlt) ≤ sumOcc (fun m => occCount m (.var x)) vs k z
  | v :: vs, k, z, x, hk, hlt => by
      by_cases hkx : x = k
      · subst hkx; simp [sumOcc, occCount]
      · have hk1 : k + 1 ≤ x := by omega
        have hlt1 : x - (k + 1) < vs.length := by
          simp only [List.length_cons] at hlt; omega
        have ih := sumOcc_var vs (k + 1) z x hk1 hlt1
        have hidx : x - k = (x - (k + 1)) + 1 := by omega
        simp only [sumOcc]
        calc
          occCount z ((v :: vs)[x - k]) = occCount z (vs[x - (k + 1)]) := by
            simp only [hidx, List.getElem_cons_succ]
          _ ≤ sumOcc (fun m => occCount m (.var x)) vs (k + 1) z := ih
          _ ≤ occCount k (.var x) * occCount z v + _ := Nat.le_add_left _ _

private theorem occCount_rename_add_le (s : Nat) (t : LLLTerm) {y : Nat} (hy : s ≤ y) :
    occCount y (rename (· + s) t) ≤ occCount (y - s) t := by
  refine occCount_rename_le_opt.1 t (· + s) y (some (y - s)) fun x hx => ?_
  congr 1; omega

private theorem sumOcc_tySubstTermList (f : Nat → Nat) (fn : Nat → LLLTy) :
    ∀ (vs : List LLLTerm) (k z : Nat),
      sumOcc f (tySubstTermList fn vs) k z = sumOcc f vs k z
  | [], _, _ => rfl
  | v :: vs, k, z => by
      simp only [tySubstTermList, sumOcc, occCount_tySubstTerm_all.1,
        sumOcc_tySubstTermList f fn vs]

private theorem occCount_substVec_all_aux :
    (∀ (t : LLLTerm) (vs : List LLLTerm) (sh : Nat), (sh = 0 ∨ sh = vs.length) → ∀ (k y : Nat),
      occCount y (subst (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) t) ≤
        if y < k then occCount y t
        else sumOcc (fun m => occCount m t) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCount y t) else occCount (y + vs.length) t) ∧
    (∀ (o : Option LLLTerm) (vs : List LLLTerm) (sh : Nat), (sh = 0 ∨ sh = vs.length) → ∀ (k y : Nat),
      occCountOpt y (substOpt (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) o) ≤
        if y < k then occCountOpt y o
        else sumOcc (fun m => occCountOpt m o) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCountOpt y o) else occCountOpt (y + vs.length) o) ∧
    (∀ (ts : List LLLTerm) (vs : List LLLTerm) (sh : Nat), (sh = 0 ∨ sh = vs.length) → ∀ (k y : Nat),
      occCountList y (substList (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) ts) ≤
        if y < k then occCountList y ts
        else sumOcc (fun m => occCountList m ts) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCountList y ts)
          else occCountList (y + vs.length) ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x vs sh hsh k y
    simp only [subst, liftSubst]
    by_cases hxk : x < k
    · simp only [hxk, ↓reduceIte, occCount]
      by_cases hyk : y < k
      · simp [hyk]
      · have hne : y ≠ x := by omega
        simp [hyk, hne]
    · simp only [hxk, ↓reduceIte]
      by_cases hxvs : x - k < vs.length
      · simp only [hxvs, ↓reduceDIte]
        by_cases hyk : y < k
        · simp only [hyk, ↓reduceIte]
          rw [occCount_rename_add_zero k _ hyk]
          have hne : y ≠ x := by omega
          simp [occCount, hne]
        · simp only [hyk, ↓reduceIte]
          have hle := @occCount_rename_add_le k (vs[x - k]'hxvs) y (by omega)
          have hsv := sumOcc_var vs k (y - k) x (by omega) hxvs
          omega
      · simp only [hxvs, ↓reduceDIte, rename, occCount]
        by_cases hyk : y < k
        · simp only [hyk, ↓reduceIte]
          have hne1 : y ≠ x - k - sh + k := by omega
          have hne2 : y ≠ x := by omega
          simp [hne1, hne2]
        · simp only [hyk, ↓reduceIte]
          rcases hsh with rfl | rfl
          · by_cases hyvs : y - k < vs.length
            · have hne : y ≠ x - k + k := by omega
              simp [hyvs, hne]
            · rw [show x - k - 0 + k = x by omega]
              simp only [hyvs, ↓reduceIte]; exact Nat.le_add_left _ _
          · by_cases hvs0 : vs.length = 0
            · have hyvs : ¬ (y - k < 0) := by omega
              simp only [hvs0, hyvs, ↓reduceIte]
              rw [show x - k - 0 + k = x by omega]
              exact Nat.le_add_left _ _
            · simp only [hvs0, ↓reduceIte]
              by_cases heq : y = x - k - vs.length + k
              · have hxeq : x = y + vs.length := by omega
                subst hxeq
                rw [show y + vs.length - k - vs.length + k = y by omega]
                simp only [beq_self_eq_true, ↓reduceIte]; exact Nat.le_add_left _ _
              · simp [heq]
  · intro vs sh hsh k y; by_cases hyk : y < k <;> simp [hyk, subst, occCount]
  · intro s b ihs ihb vs sh hsh k y
    have h1 := ihs vs sh hsh k y; have h2 := ihb vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m s + occCount m b) (fun m => occCount m s)
        (fun m => occCount m b) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro ty b ihb vs sh hsh k y
    simp only [subst, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 1 k _)]
    have h := ihb vs sh hsh (k + 1) (y + 1)
    by_cases hyk : y < k
    · have hyk1 : y + 1 < k + 1 := by omega
      simpa [hyk, hyk1, occCount] using h
    · have hyk1 : ¬ (y + 1 < k + 1) := by omega
      have hsub : y + 1 - (k + 1) = y - k := by omega
      simp only [hyk, hyk1, ↓reduceIte, hsub] at h ⊢
      rw [sumOcc_shift (fun m => occCount m b) 1 vs k (y - k)]
      simpa [occCount, show y + 1 + vs.length = y + vs.length + 1 by omega] using h
  · intro f a ihf iha vs sh hsh k y
    have h1 := ihf vs sh hsh k y; have h2 := iha vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m f + occCount m a) (fun m => occCount m f)
        (fun m => occCount m a) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro a b iha ihb vs sh hsh k y
    have h1 := iha vs sh hsh k y; have h2 := ihb vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m a + occCount m b) (fun m => occCount m a)
        (fun m => occCount m b) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro s b ihs ihb vs sh hsh k y
    have h1 := ihs vs sh hsh k y
    simp only [subst, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k _)]
    have h2 := ihb vs sh hsh (k + 2) (y + 2)
    by_cases hyk : y < k
    · have hyk2 : y + 2 < k + 2 := by omega
      simp only [hyk, hyk2, ↓reduceIte] at h1 h2 ⊢; omega
    · have hyk2 : ¬ (y + 2 < k + 2) := by omega
      have hsub : y + 2 - (k + 2) = y - k := by omega
      simp only [hyk, hyk2, ↓reduceIte, hsub] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m s + occCount (m + 2) b)
        (fun m => occCount m s) (fun m => occCount (m + 2) b) (fun _ => rfl)]
      rw [sumOcc_shift (fun m => occCount m b) 2 vs k (y - k)]
      have hsh' : y + 2 + vs.length = y + vs.length + 2 := by omega
      rw [hsh'] at h2
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro ty v ihv vs sh hsh k y; exact ihv vs sh hsh k y
  · intro ty v ihv vs sh hsh k y; exact ihv vs sh hsh k y
  · intro env s u₁ u₂ ihe ihs _ _ vs sh hsh k y
    have h1 := ihe vs sh hsh k y; have h2 := ihs vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCountList m env + occCount m s)
        (fun m => occCountList m env) (fun m => occCount m s) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro b ihb vs sh hsh k y
    let vs' := tySubstTermList (fun z => .tvar (z + 1)) vs
    have hsh' : subst (fun x => tyShiftTerm (liftSubst k
        (fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) x)) b =
        subst (liftSubst k fun x =>
          if h : x < vs'.length then vs'[x]'h else .var (x - sh)) b := by
      refine subst_congr_all.1 b fun x => ?_
      simp only [liftSubst]
      by_cases hxk : x < k
      · simp [hxk, tyShiftTerm, tySubstTerm]
      · simp only [hxk, ↓reduceIte]
        by_cases hxvs : x - k < vs.length
        · have hlt : x - k < vs'.length := by
            dsimp [vs']; rw [tySubstTermList_length]; exact hxvs
          simp only [hxvs, hlt, ↓reduceDIte]
          dsimp [vs']; rw [tySubstTermList_getElem]
          simp only [tyShiftTerm]; exact tySubstTerm_rename_all.1 _ _ _
        · have hlt : ¬ x - k < vs'.length := by
            dsimp [vs']; rw [tySubstTermList_length]; exact hxvs
          simp [hxvs, hlt, tyShiftTerm, tySubstTerm, rename]
    have hsh_len : sh = 0 ∨ sh = vs'.length := by
      dsimp [vs']; rw [tySubstTermList_length]; exact hsh
    simp only [subst, occCount]
    rw [hsh']
    have h := ihb vs' sh hsh_len k y
    have hsum : sumOcc (fun m => occCount m b) vs' k (y - k) =
        sumOcc (fun m => occCount m b) vs k (y - k) :=
      sumOcc_tySubstTermList _ _ vs k (y - k)
    have hlen : vs'.length = vs.length := tySubstTermList_length _ vs
    simpa only [hsum, hlen] using h
  · intro _ _ ihf vs sh hsh k y; exact ihf vs sh hsh k y
  · intro arg? _ iho _ vs sh hsh k y
    simp only [subst, occCount]; exact iho vs sh hsh k y
  · intro _ _ iha _ vs sh hsh k y
    simp only [subst, occCount]; exact iha vs sh hsh k y
  · intro s b ihs ihb vs sh hsh k y
    have h1 := ihs vs sh hsh k y; have h2 := ihb vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, subst, occCount] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m s + occCount m b) (fun m => occCount m s)
        (fun m => occCount m b) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro s b ihs ihb vs sh hsh k y
    have h1 := ihs vs sh hsh k y
    simp only [subst, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k _)]
    have h2 := ihb vs sh hsh (k + 2) (y + 2)
    by_cases hyk : y < k
    · have hyk2 : y + 2 < k + 2 := by omega
      simp only [hyk, hyk2, ↓reduceIte] at h1 h2 ⊢; omega
    · have hyk2 : ¬ (y + 2 < k + 2) := by omega
      have hsub : y + 2 - (k + 2) = y - k := by omega
      simp only [hyk, hyk2, ↓reduceIte, hsub] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m s + occCount (m + 2) b)
        (fun m => occCount m s) (fun m => occCount (m + 2) b) (fun _ => rfl)]
      rw [sumOcc_shift (fun m => occCount m b) 2 vs k (y - k)]
      have hsh' : y + 2 + vs.length = y + vs.length + 2 := by omega
      rw [hsh'] at h2
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega
  · intro vs sh hsh k y; by_cases hyk : y < k <;> simp [hyk, substOpt, occCountOpt]
  · intro t iht vs sh hsh k y; exact iht vs sh hsh k y
  · intro vs sh hsh k y; by_cases hyk : y < k <;> simp [hyk, substList, occCountList]
  · intro t ts iht ihts vs sh hsh k y
    have h1 := iht vs sh hsh k y; have h2 := ihts vs sh hsh k y
    by_cases hyk : y < k
    · simp only [hyk, ↓reduceIte, substList, occCountList] at h1 h2 ⊢; omega
    · simp only [hyk, ↓reduceIte, substList, occCountList] at h1 h2 ⊢
      rw [sumOcc_add (fun m => occCount m t + occCountList m ts)
        (fun m => occCount m t) (fun m => occCountList m ts) (fun _ => rfl)]
      by_cases h0 : sh = 0
      · by_cases hyvs : y - k < vs.length <;> simp only [h0, hyvs, ↓reduceIte] at h1 h2 ⊢ <;> omega
      · simp only [h0, ↓reduceIte] at h1 h2 ⊢; omega

private theorem occCount_substVec_all (vs : List LLLTerm) (sh : Nat) (hsh : sh = 0 ∨ sh = vs.length) :
    (∀ (t : LLLTerm) (k y : Nat),
      occCount y (subst (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) t) ≤
        if y < k then occCount y t
        else sumOcc (fun m => occCount m t) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCount y t)
          else occCount (y + vs.length) t) ∧
    (∀ (o : Option LLLTerm) (k y : Nat),
      occCountOpt y (substOpt (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) o) ≤
        if y < k then occCountOpt y o
        else sumOcc (fun m => occCountOpt m o) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCountOpt y o)
          else occCountOpt (y + vs.length) o) ∧
    (∀ (ts : List LLLTerm) (k y : Nat),
      occCountList y (substList (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) ts) ≤
        if y < k then occCountList y ts
        else sumOcc (fun m => occCountList m ts) vs k (y - k) +
          if sh = 0 then (if y - k < vs.length then 0 else occCountList y ts)
          else occCountList (y + vs.length) ts) :=
  ⟨fun t => occCount_substVec_all_aux.1 t vs sh hsh,
   fun o => occCount_substVec_all_aux.2.1 o vs sh hsh,
   fun ts => occCount_substVec_all_aux.2.2 ts vs sh hsh⟩

/-- Bound on `occCount` under top single-variable substitution `substTop`. -/
theorem occCount_substTop_le (v b : LLLTerm) (y : Nat) :
    occCount y (substTop v b) ≤ occCount 0 b * occCount y v + occCount (y + 1) b := by
  have heq : substTop v b =
      subst (liftSubst 0 fun x => if h : x < [v].length then [v][x]'h else .var (x - 1)) b :=
    subst_congr_all.1 b fun
      | 0 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | _ + 1 => rfl
  rw [heq]
  have h := (occCount_substVec_all [v] 1 (Or.inr rfl)).1 b 0 y
  simpa [sumOcc] using h

/-- Bound on `occCount` under pair substitution `substPair`. -/
theorem occCount_substPair_le (v₀ v₁ u : LLLTerm) (y : Nat) :
    occCount y (substPair v₀ v₁ u) ≤
      occCount 0 u * occCount y v₀ + occCount 1 u * occCount y v₁ + occCount (y + 2) u := by
  have heq : substPair v₀ v₁ u =
      subst (liftSubst 0 fun x =>
        if h : x < [v₀, v₁].length then [v₀, v₁][x]'h else .var (x - 2)) u :=
    subst_congr_all.1 u fun
      | 0 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | 1 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | _ + 2 => rfl
  rw [heq]
  have h := (occCount_substVec_all [v₀, v₁] 2 (Or.inr rfl)).1 u 0 y
  simpa [sumOcc, Nat.add_assoc] using h

/-- Bound on `occCount` under prefix substitution `substPrefix`. -/
theorem occCount_substPrefix_le (vs : List LLLTerm) (u : LLLTerm) (y : Nat) :
    occCount y (substPrefix vs u) ≤
      sumOcc (fun m => occCount m u) vs 0 y + occCount (y + vs.length) u := by
  have heq : substPrefix vs u =
      subst (liftSubst 0 fun x =>
        if h : x < vs.length then vs[x]'h else .var (x - vs.length)) u := by
    refine subst_congr_all.1 u fun x => ?_
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    by_cases hx : x < vs.length
    · simp only [hx, ↓reduceDIte]
      exact ((rename_congr_all.1 _ fun _ => rfl).trans (rename_id_all.1 _)).symm
    · simp only [hx, ↓reduceDIte, rename]; rfl
  rw [heq]
  have h := (occCount_substVec_all vs vs.length (Or.inr rfl)).1 u 0 y
  by_cases hvs0 : vs.length = 0 <;> simp only [hvs0, ↓reduceIte, Nat.not_lt_zero, Nat.sub_zero] at h
  · simpa [hvs0] using h
  · exact h

/-- Bound on `occCount (y + 2)` under non-shifting contraction substitution `substContract1`. -/
theorem occCount_substContract1_above_le (b₀ u : LLLTerm) (y : Nat) :
    occCount (y + 2)
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) ≤
      occCount (y + 2) u := by
  let v₀ : LLLTerm := .lightProm (some (.var 0)) b₀
  let v₁ : LLLTerm := .lightProm (some (.var 1)) b₀
  have heq : substContract1 v₀ v₁ u =
      subst (liftSubst 0 fun x => if h : x < [v₀, v₁].length then [v₀, v₁][x]'h else .var (x - 0)) u :=
    subst_congr_all.1 u fun
      | 0 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show (0 : Nat) < 2 by omega, ↓reduceDIte, List.getElem_cons_zero]
          exact (rename_id_all.1 _).symm
      | 1 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show (1 : Nat) < 2 by omega, ↓reduceDIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact (rename_id_all.1 _).symm
      | m + 2 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show ¬ (m + 2 < 2) by omega, ↓reduceDIte, rename]
  rw [heq]
  have h := (occCount_substVec_all [v₀, v₁] 0 (Or.inl rfl)).1 u 0 (y + 2)
  have hv0 : occCount (y + 2) v₀ = 0 := by simp [v₀, occCount, occCountOpt]
  have hv1 : occCount (y + 2) v₁ = 0 := by simp [v₁, occCount, occCountOpt]
  simpa [sumOcc, hv0, hv1, show ¬ y + 2 < 2 by omega] using h

private theorem closedAt_substTop {v b : LLLTerm} {k : Nat}
    (hv : closedAt k v = true) (hb : closedAt (k + 1) b = true) :
    closedAt k (substTop v b) = true :=
  closedAt_subst_all.1 b (k + 1) k _ hb fun
    | 0, _ => hv
    | _ + 1, hx => by simp [closedAt]; omega

private theorem closedAt_substPair {v₀ v₁ u : LLLTerm} {k : Nat}
    (h0 : closedAt k v₀ = true) (h1 : closedAt k v₁ = true) (hu : closedAt (k + 2) u = true) :
    closedAt k (substPair v₀ v₁ u) = true :=
  closedAt_subst_all.1 u (k + 2) k _ hu fun
    | 0, _ => h0
    | 1, _ => h1
    | _ + 2, hx => by simp [closedAt]; omega

private theorem closedAtList_getElem :
    ∀ {vs : List LLLTerm} {k i : Nat}, closedAtList k vs = true → ∀ hi : i < vs.length,
      closedAt k (vs[i]'hi) = true
  | _ :: _, _, 0, hvs, _ => (Bool.and_eq_true _ _ |>.mp hvs).1
  | _ :: _, _, _ + 1, hvs, hi =>
      closedAtList_getElem (Bool.and_eq_true _ _ |>.mp hvs).2 (Nat.lt_of_succ_lt_succ hi)

private theorem closedAt_substPrefix {vs : List LLLTerm} {u : LLLTerm} {k : Nat}
    (hvs : closedAtList k vs = true) (hu : closedAt vs.length u = true) :
    closedAt k (substPrefix vs u) = true :=
  closedAt_subst_all.1 u vs.length k _ hu fun x hx => by
    simp only [hx, ↓reduceDIte]
    exact closedAtList_getElem hvs hx

private theorem closedAt_substContract1 {b₀ u : LLLTerm} {k : Nat}
    (hu : closedAt (k + 2) u = true) :
    closedAt (k + 2)
      (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) = true :=
  closedAt_subst_all.1 u (k + 2) (k + 2) _ hu fun
    | 0, _ => by simp [closedAt, closedAtOpt]
    | 1, _ => by simp [closedAt, closedAtOpt]
    | x + 2, hx => by simpa [closedAt] using hx

private theorem occCount_rename_add_le_exact (m s y : Nat) :
    (∀ t : LLLTerm, occCount (y + m + s) (rename (liftRen m (· + s)) t) ≤ occCount (y + m) t) ∧
    (∀ ts : List LLLTerm, occCountList (y + m + s) (renameList (liftRen m (· + s)) ts) ≤
      occCountList (y + m) ts) :=
  ⟨fun t => occCount_rename_le_opt.1 t (liftRen m (· + s)) (y + m + s) (some (y + m)) fun x hx => by
    simp only [liftRen] at hx
    by_cases hxm : x < m
    · simp only [hxm, ↓reduceIte] at hx; omega
    · simp only [hxm, ↓reduceIte] at hx; congr 1; omega,
   fun ts => occCount_rename_le_opt.2.2 ts (liftRen m (· + s)) (y + m + s) (some (y + m)) fun x hx => by
    simp only [liftRen] at hx
    by_cases hxm : x < m
    · simp only [hxm, ↓reduceIte] at hx; omega
    · simp only [hxm, ↓reduceIte] at hx; congr 1; omega⟩

private theorem closedAt_rename_add_exact (m s k : Nat) :
    (∀ t : LLLTerm, closedAt (k + m) t = true →
      closedAt (k + m + s) (rename (liftRen m (· + s)) t) = true) ∧
    (∀ ts : List LLLTerm, closedAtList (k + m) ts = true →
      closedAtList (k + m + s) (renameList (liftRen m (· + s)) ts) = true) :=
  ⟨fun t ht => closedAt_rename_all.1 t (liftRen m (· + s)) (k + m) (k + m + s) (fun x hx => by
    simp only [liftRen]
    by_cases hxm : x < m
    · simp only [hxm, ↓reduceIte]; omega
    · simp only [hxm, ↓reduceIte]; omega) ht,
   fun ts hts => closedAt_rename_all.2.2 ts (liftRen m (· + s)) (k + m) (k + m + s) (fun x hx => by
    simp only [liftRen]
    by_cases hxm : x < m
    · simp only [hxm, ↓reduceIte]; omega
    · simp only [hxm, ↓reduceIte]; omega) hts⟩

/-- One-step `LLLStep` and `LLLStepList` do not increase `occCount` and preserve `closedAt`. -/
theorem lllStep_preserves_occCount_and_closed :
    (∀ {t t'}, LLLStep t t' →
      (∀ x, occCount x t' ≤ occCount x t) ∧ (∀ k, closedAt k t = true → closedAt k t' = true)) ∧
    (∀ {ts ts'}, LLLStepList ts ts' →
      (∀ x, occCountList x ts' ≤ occCountList x ts) ∧
      (∀ k, closedAtList k ts = true → closedAtList k ts' = true)) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b; exact ⟨fun x => by simp [occCount], fun k h => by simpa [closedAt] using h⟩
  · intro ty b a hb
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substTop_le a b x
      have hm : occCount 0 b * occCount x a ≤ occCount x a := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (occCount x a) hb
      simp only [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true] at hk
      exact closedAt_substTop hk.2 hk.1
  · intro a b u h0 h1
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substPair_le a b u x
      have hm0 : occCount 0 u * occCount x a ≤ occCount x a := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (occCount x a) h0
      have hm1 : occCount 1 u * occCount x b ≤ occCount x b := by
        simpa [Nat.one_mul] using Nat.mul_le_mul_right (occCount x b) h1
      simp only [occCount]; omega
    · simp only [closedAt, Bool.and_eq_true] at hk
      exact closedAt_substPair hk.1.1 hk.1.2 hk.2
  · intro env ty v u₁ u₂ h0 he hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substPrefix_le (v :: env) u₁ x
      have hz : occCount (x + (v :: env).length) u₁ = 0 :=
        occCount_eq_zero_of_closedAt_all.1 u₁ hc (by simp)
      have hs : sumOcc (fun m => occCount m u₁) (v :: env) 0 x ≤ occCountList x (v :: env) := by
        refine sumOcc_le_list _ _ _ _ fun i hi => ?_
        cases i with
        | zero => exact h0
        | succ j => rw [Nat.zero_add]; exact he j (by simp only [List.length_cons] at hi; omega)
      simp only [occCount, occCountList] at hs ⊢; omega
    · simp only [closedAt, Bool.and_eq_true] at hk
      exact closedAt_substPrefix (by simp [closedAtList, hk.2, hk.1]) hc
  · intro env ty v u₁ u₂ h0 he hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substPrefix_le (v :: env) u₂ x
      have hz : occCount (x + (v :: env).length) u₂ = 0 :=
        occCount_eq_zero_of_closedAt_all.1 u₂ hc (by simp)
      have hs : sumOcc (fun m => occCount m u₂) (v :: env) 0 x ≤ occCountList x (v :: env) := by
        refine sumOcc_le_list _ _ _ _ fun i hi => ?_
        cases i with
        | zero => exact h0
        | succ j => rw [Nat.zero_add]; exact he j (by simp only [List.length_cons] at hi; omega)
      simp only [occCount, occCountList] at hs ⊢; omega
    · simp only [closedAt, Bool.and_eq_true] at hk
      exact closedAt_substPrefix (by simp [closedAtList, hk.2, hk.1]) hc
  · intro b ty
    exact ⟨fun x => by simp [tySubstTermTop, occCount, occCount_tySubstTerm_all.1],
           fun k hk => by simpa [tySubstTermTop, closedAt, closedAt_tySubstTerm_all.1] using hk⟩
  · intro b₀ u
    exact ⟨fun x => by simp [occCount], fun k hk => (Bool.and_eq_true _ _ |>.mp hk).2⟩
  · intro s b₀ u
    exact ⟨fun x => by simp [occCount, occCountOpt], fun k hk => by simpa [closedAt, closedAtOpt] using hk⟩
  · intro b₀ u h0 h1 hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substPair_le (.lightProm none b₀) (.lightProm none b₀) u x
      simp only [occCount, occCountOpt] at h ⊢; omega
    · simp only [closedAt, Bool.and_eq_true] at hk
      exact closedAt_substPair rfl rfl hk.2
  · intro s b₀ u h0 h1 hb hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := occCount_substContract1_above_le b₀ u x
      simp only [occCount, occCountOpt]; omega
    · simp only [closedAt, Bool.and_eq_true, closedAtOpt] at hk ⊢
      exact ⟨hk.1, closedAt_substContract1 hk.2⟩
  · intro b₀ b h0 hc hc0; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro s b₀ b h0 hc hb hc0
    exact ⟨fun x => by simp [occCount, occCountOpt], fun k hk => by simpa [closedAt, closedAtOpt] using hk⟩
  · intro vs₁ vs₂ b₀ b ho hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · simp only [occCount, occCountList_append, occCountList, occCountOpt]; omega
    · simpa [closedAt, closedAtList_append, closedAtList, closedAtOpt, Bool.and_assoc] using hk
  · intro vs₁ vs₂ s b₀ b ho hb hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · simp only [occCount, occCountList_append, occCountList, occCountOpt]; omega
    · simpa [closedAt, closedAtList_append, closedAtList, closedAtOpt, Bool.and_assoc] using hk
  · intro vs₁ vs₂ args b₀ b ho hi hc
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · simp only [occCount, occCountList_append, occCountList]; omega
    · simpa [closedAt, closedAtList_append, closedAtList, Bool.and_assoc] using hk
  · intro s a b
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.1.2, h.2⟩⟩
  · intro s a b
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 0 2 x).1 b
      have heq : rename (· + 2) b = rename (liftRen 0 (· + 2)) b :=
        rename_congr_all.1 b fun y => by simp [liftRen]
      rw [← heq] at h; simp only [occCount, Nat.add_zero] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      have heq : rename (· + 2) b = rename (liftRen 0 (· + 2)) b :=
        rename_congr_all.1 b fun y => by simp [liftRen]
      rw [heq]; exact ⟨hk.1.1, hk.1.2, (closedAt_rename_add_exact 0 2 k).1 b hk.2⟩
  · intro s f a
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.1.2, h.2⟩⟩
  · intro s f a
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 0 2 x).1 a
      have heq : rename (· + 2) a = rename (liftRen 0 (· + 2)) a :=
        rename_congr_all.1 a fun y => by simp [liftRen]
      rw [← heq] at h; simp only [occCount, Nat.add_zero] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      have heq : rename (· + 2) a = rename (liftRen 0 (· + 2)) a :=
        rename_congr_all.1 a fun y => by simp [liftRen]
      rw [heq]; exact ⟨hk.1.1, hk.1.2, (closedAt_rename_add_exact 0 2 k).1 a hk.2⟩
  · intro s p b
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.1.2, h.2⟩⟩
  · intro s p b
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 2 2 x).1 b
      simp only [occCount] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      exact ⟨hk.1.1, hk.1.2, (closedAt_rename_add_exact 2 2 k).1 b hk.2⟩
  · intro env s scrut u₁ u₂
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.2.1, h.1, h.2.2⟩⟩
  · intro env s scrut u₁ u₂
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 0 2 x).2 env
      have heq : renameList (· + 2) env = renameList (liftRen 0 (· + 2)) env :=
        rename_congr_all.2.2 env fun y => by simp [liftRen]
      rw [← heq] at h; simp only [occCount, Nat.add_zero] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      have heq : renameList (· + 2) env = renameList (liftRen 0 (· + 2)) env :=
        rename_congr_all.2.2 env fun y => by simp [liftRen]
      rw [heq]; exact ⟨hk.2.1, (closedAt_rename_add_exact 0 2 k).2 env hk.1, hk.2.2⟩
  · intro s f ty; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro s f ty; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro s s₁ u
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.1.2, h.2⟩⟩
  · intro s s₁ u
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 0 2 x).1 u
      have heq : rename (· + 2) u = rename (liftRen 0 (· + 2)) u :=
        rename_congr_all.1 u fun y => by simp [liftRen]
      rw [← heq] at h; simp only [occCount, Nat.add_zero] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      have heq : rename (· + 2) u = rename (liftRen 0 (· + 2)) u :=
        rename_congr_all.1 u fun y => by simp [liftRen]
      rw [heq]; exact ⟨hk.1.1, hk.1.2, (closedAt_rename_add_exact 0 2 k).1 u hk.2⟩
  · intro s s₁ u
    exact ⟨fun _ => by simp [occCount]; omega,
           fun _ h => by simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, h.1.2, h.2⟩⟩
  · intro s s₁ u
    refine ⟨fun x => ?_, fun k hk => ?_⟩
    · have h := (occCount_rename_add_le_exact 2 2 x).1 u
      simp only [occCount] at *; omega
    · simp only [closedAt, Bool.and_eq_true] at hk ⊢
      exact ⟨hk.1.1, hk.1.2, (closedAt_rename_add_exact 2 2 k).1 u hk.2⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => ih.1 (x + 1), fun k hk => ih.2 (k + 1) hk⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 (x + 2); simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 (k + 2) hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => ih.1 x, fun k hk => ih.2 k hk⟩
  · intro _ _ _ _ ih; exact ⟨fun x => ih.1 x, fun k hk => ih.2 k hk⟩
  · intro _ _ _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro _ _ _ _ _ _ _; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro _ _ _ ih; exact ⟨fun x => ih.1 x, fun k hk => ih.2 k hk⟩
  · intro _ _ _ _ ih; exact ⟨fun x => ih.1 x, fun k hk => ih.2 k hk⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by simpa [occCount, occCountOpt] using ih.1 x,
      fun k hk => by simpa [closedAt, closedAtOpt] using ih.2 k hk⟩
  · intro _ _ _ _ _; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro _ _ _ _ ih; exact ⟨fun x => ih.1 x, fun k hk => ih.2 k hk⟩
  · intro _ _ _ _ _; exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 (x + 2); simp [occCount]; omega,
      fun k hk => by simp [closedAt] at hk ⊢; exact ⟨hk.1, ih.2 (k + 2) hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCountList]; omega,
      fun k hk => by simp [closedAtList] at hk ⊢; exact ⟨ih.2 k hk.1, hk.2⟩⟩
  · intro _ _ _ _ ih; exact ⟨fun x => by have := ih.1 x; simp [occCountList]; omega,
      fun k hk => by simp [closedAtList] at hk ⊢; exact ⟨hk.1, ih.2 k hk.2⟩⟩

/-- Multi-step `LLLSteps` preserves `occCount` upper bounds and `closedAt`. -/
theorem lllSteps_preserves_occCount_and_closed {t t' : LLLTerm} {n : Nat} (h : LLLSteps t n t') :
    (∀ x, occCount x t' ≤ occCount x t) ∧ (∀ k, closedAt k t = true → closedAt k t' = true) := by
  induction h with
  | refl => exact ⟨fun _ => Nat.le_refl _, fun _ h => h⟩
  | step hs _ ih =>
      have hs' := lllStep_preserves_occCount_and_closed.1 hs
      exact ⟨fun x => Nat.le_trans (ih.1 x) (hs'.1 x), fun k hk => ih.2 k (hs'.2 k hk)⟩

/-! ## Section 2: Strong Normalization, Local Confluence, and Unique Normal Forms -/

/-- Strong normalization predicate: accessibility under reverse one-step reduction. -/
def SN (R : LLLTerm → LLLTerm → Prop) (t : LLLTerm) : Prop :=
  Acc (fun y x => R x y) t

private theorem lllStepList_length :
    ∀ {xs ys : List LLLTerm}, LLLStepList xs ys → ys.length = xs.length
  | _, _, .head _ => rfl
  | _, _, .tail h => by simp [lllStepList_length h]

private theorem lllStepsList_length {xs ys : List LLLTerm} {n : Nat}
    (h : LLLStepsList xs n ys) : ys.length = xs.length := by
  induction h with
  | refl => rfl
  | step hs _ ih => rw [ih, lllStepList_length hs]

mutual
  private def potAt (nodeW cNodeW : Nat → Nat) : Nat → LLLTerm → Nat
    | _, .var _ => 0
    | lvl, .unitVal => nodeW lvl
    | lvl, .letUnit s b => nodeW lvl + potAt nodeW cNodeW lvl s + potAt nodeW cNodeW lvl b
    | lvl, .lam _ b => nodeW lvl + potAt nodeW cNodeW lvl b
    | lvl, .app f a => nodeW lvl + potAt nodeW cNodeW lvl f + potAt nodeW cNodeW lvl a
    | lvl, .pair a b => nodeW lvl + potAt nodeW cNodeW lvl a + potAt nodeW cNodeW lvl b
    | lvl, .letPair s b => nodeW lvl + potAt nodeW cNodeW lvl s + potAt nodeW cNodeW lvl b
    | lvl, .inl _ v => nodeW lvl + potAt nodeW cNodeW lvl v
    | lvl, .inr _ v => nodeW lvl + potAt nodeW cNodeW lvl v
    | lvl, .caseSum env s u₁ u₂ =>
        nodeW lvl + potAtList nodeW cNodeW lvl env + potAt nodeW cNodeW lvl s +
          potAt nodeW cNodeW lvl u₁ + potAt nodeW cNodeW lvl u₂
    | lvl, .tLam b => nodeW lvl + potAt nodeW cNodeW lvl b
    | lvl, .tApp f _ => nodeW lvl + potAt nodeW cNodeW lvl f
    | lvl, .lightProm arg? _ => nodeW lvl + potAtOpt nodeW cNodeW lvl arg?
    | lvl, .paraProm args _ => nodeW lvl + potAtList nodeW cNodeW lvl args
    | lvl, .weakenBang s b => nodeW lvl + potAt nodeW cNodeW lvl s + potAt nodeW cNodeW lvl b
    | lvl, .contractBang s b => cNodeW lvl + potAt nodeW cNodeW lvl s + potAt nodeW cNodeW (lvl + 1) b

  private def potAtOpt (nodeW cNodeW : Nat → Nat) (lvl : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => potAt nodeW cNodeW lvl t

  private def potAtList (nodeW cNodeW : Nat → Nat) (lvl : Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => potAt nodeW cNodeW lvl t + potAtList nodeW cNodeW lvl ts
end

private abbrev cCount0 (t : LLLTerm) : Nat := potAt (fun _ => 0) (fun _ => 1) 0 t
private abbrev cCount0Opt (o : Option LLLTerm) : Nat := potAtOpt (fun _ => 0) (fun _ => 1) 0 o
private abbrev cCount0List (ts : List LLLTerm) : Nat := potAtList (fun _ => 0) (fun _ => 1) 0 ts
private abbrev wtAt (K lvl : Nat) (t : LLLTerm) : Nat :=
  potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl t
private abbrev wtAtOpt (K lvl : Nat) (o : Option LLLTerm) : Nat :=
  potAtOpt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl o
private abbrev wtAtList (K lvl : Nat) (ts : List LLLTerm) : Nat :=
  potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl ts

private theorem potAt_rename_all (nodeW cNodeW : Nat → Nat) :
    (∀ (t : LLLTerm) (ρ : Nat → Nat) (lvl : Nat), potAt nodeW cNodeW lvl (rename ρ t) = potAt nodeW cNodeW lvl t) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat) (lvl : Nat),
      potAtOpt nodeW cNodeW lvl (renameOpt ρ o) = potAtOpt nodeW cNodeW lvl o) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat) (lvl : Nat),
      potAtList nodeW cNodeW lvl (renameList ρ ts) = potAtList nodeW cNodeW lvl ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [rename, renameOpt, renameList, potAt, potAtOpt, potAtList]

private theorem potAt_tySubstTerm_all (nodeW cNodeW : Nat → Nat) :
    (∀ (t : LLLTerm) (σ : Nat → LLLTy) (lvl : Nat),
      potAt nodeW cNodeW lvl (tySubstTerm σ t) = potAt nodeW cNodeW lvl t) ∧
    (∀ (o : Option LLLTerm) (σ : Nat → LLLTy) (lvl : Nat),
      potAtOpt nodeW cNodeW lvl (tySubstTermOpt σ o) = potAtOpt nodeW cNodeW lvl o) ∧
    (∀ (ts : List LLLTerm) (σ : Nat → LLLTy) (lvl : Nat),
      potAtList nodeW cNodeW lvl (tySubstTermList σ ts) = potAtList nodeW cNodeW lvl ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [tySubstTerm, tySubstTermOpt, tySubstTermList, potAt, potAtOpt, potAtList]

private theorem potAt_const_lvl_all (a b : Nat) :
    (∀ (t : LLLTerm) (lvl : Nat), potAt (fun _ => a) (fun _ => b) lvl t = potAt (fun _ => a) (fun _ => b) 0 t) ∧
    (∀ (o : Option LLLTerm) (lvl : Nat),
      potAtOpt (fun _ => a) (fun _ => b) lvl o = potAtOpt (fun _ => a) (fun _ => b) 0 o) ∧
    (∀ (ts : List LLLTerm) (lvl : Nat),
      potAtList (fun _ => a) (fun _ => b) lvl ts = potAtList (fun _ => a) (fun _ => b) 0 ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [potAt, potAtOpt, potAtList]

private theorem potAt_anti_lvl_all {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a) :
    (∀ (t : LLLTerm) {l₁ l₂ : Nat}, l₁ ≤ l₂ → potAt nodeW cNodeW l₂ t ≤ potAt nodeW cNodeW l₁ t) ∧
    (∀ (o : Option LLLTerm) {l₁ l₂ : Nat}, l₁ ≤ l₂ →
      potAtOpt nodeW cNodeW l₂ o ≤ potAtOpt nodeW cNodeW l₁ o) ∧
    (∀ (ts : List LLLTerm) {l₁ l₂ : Nat}, l₁ ≤ l₂ →
      potAtList nodeW cNodeW l₂ ts ≤ potAtList nodeW cNodeW l₁ ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; exact Nat.le_refl 0
  · intro _ _ h; exact hn h
  · intro _ _ ih1 ih2 _ _ h; simp only [potAt]
    have := hn h; have := ih1 h; have := ih2 h; omega
  · intro _ _ ih _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih1 ih2 _ _ h; simp only [potAt]; have := hn h; have := ih1 h; have := ih2 h; omega
  · intro _ _ ih1 ih2 _ _ h; simp only [potAt]; have := hn h; have := ih1 h; have := ih2 h; omega
  · intro _ _ ih1 ih2 _ _ h; simp only [potAt]; have := hn h; have := ih1 h; have := ih2 h; omega
  · intro _ _ ih _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ _ _ ihe ihs ih1 ih2 _ _ h; simp only [potAt]
    have := hn h; have := ihe h; have := ihs h; have := ih1 h; have := ih2 h; omega
  · intro _ ih _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih _ _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih _ _ _ h; simp only [potAt]; have := hn h; have := ih h; omega
  · intro _ _ ih1 ih2 _ _ h; simp only [potAt]; have := hn h; have := ih1 h; have := ih2 h; omega
  · intro s b ih1 ih2 l₁ l₂ h; simp only [potAt]
    have h1 := hc h; have h2 := ih1 h
    have h3 : potAt nodeW cNodeW (l₂ + 1) b ≤ potAt nodeW cNodeW (l₁ + 1) b := ih2 (by omega)
    omega
  · intro _ _ _; exact Nat.le_refl 0
  · intro _ ih _ _ h; exact ih h
  · intro _ _ _; exact Nat.le_refl 0
  · intro _ _ ih1 ih2 _ _ h; simp only [potAtList]; have := ih1 h; have := ih2 h; omega

private def sumPot (nodeW cNodeW : Nat → Nat) (lvl : Nat) (f : Nat → Nat) : List LLLTerm → Nat → Nat
  | [], _ => 0
  | v :: vs, k => f k * potAt nodeW cNodeW lvl v + sumPot nodeW cNodeW lvl f vs (k + 1)

private theorem sumPot_add (nodeW cNodeW : Nat → Nat) (lvl : Nat) (f g h : Nat → Nat)
    (hf : ∀ m, f m = g m + h m) :
    ∀ (vs : List LLLTerm) (k : Nat), sumPot nodeW cNodeW lvl f vs k =
      sumPot nodeW cNodeW lvl g vs k + sumPot nodeW cNodeW lvl h vs k
  | [], _ => rfl
  | v :: vs, k => by
      simp only [sumPot, hf k, Nat.add_mul, sumPot_add nodeW cNodeW lvl f g h hf vs (k + 1)]
      omega

private theorem sumPot_shift (nodeW cNodeW : Nat → Nat) (lvl : Nat) (f : Nat → Nat) (s : Nat) :
    ∀ (vs : List LLLTerm) (k : Nat),
      sumPot nodeW cNodeW lvl (fun m => f (m + s)) vs k = sumPot nodeW cNodeW lvl f vs (k + s)
  | [], _ => rfl
  | _ :: vs, k => by
      have hk1 : k + 1 + s = k + s + 1 := by omega
      simp only [sumPot, sumPot_shift nodeW cNodeW lvl f s vs (k + 1), hk1]

private theorem sumPot_tySubstTermList (nodeW cNodeW : Nat → Nat) (lvl : Nat) (f : Nat → Nat)
    (fn : Nat → LLLTy) :
    ∀ (vs : List LLLTerm) (k : Nat),
      sumPot nodeW cNodeW lvl f (tySubstTermList fn vs) k = sumPot nodeW cNodeW lvl f vs k
  | [], _ => rfl
  | v :: vs, k => by
      simp only [tySubstTermList, sumPot, (potAt_tySubstTerm_all nodeW cNodeW).1,
        sumPot_tySubstTermList nodeW cNodeW lvl f fn vs]

private theorem sumPot_anti_lvl {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a)
    {l₁ l₂ : Nat} (hl : l₁ ≤ l₂) (f : Nat → Nat) :
    ∀ (vs : List LLLTerm) (k : Nat), sumPot nodeW cNodeW l₂ f vs k ≤ sumPot nodeW cNodeW l₁ f vs k
  | [], _ => Nat.le_refl 0
  | v :: vs, k => by
      have hv := Nat.mul_le_mul_left (f k) ((potAt_anti_lvl_all hn hc).1 v hl)
      have hts := sumPot_anti_lvl hn hc hl f vs (k + 1)
      simp only [sumPot]; omega

private theorem sumPot_le_list (nodeW cNodeW : Nat → Nat) (lvl : Nat) (f : Nat → Nat) :
    ∀ (vs : List LLLTerm) (k : Nat),
      (∀ i, i < vs.length → f (k + i) ≤ 1) → sumPot nodeW cNodeW lvl f vs k ≤ potAtList nodeW cNodeW lvl vs
  | [], _, _ => Nat.zero_le _
  | v :: vs, k, hf => by
      have h0 : f k ≤ 1 := by simpa using hf 0 (Nat.zero_lt_succ _)
      have htail : sumPot nodeW cNodeW lvl f vs (k + 1) ≤ potAtList nodeW cNodeW lvl vs :=
        sumPot_le_list nodeW cNodeW lvl f vs (k + 1) fun i hi => by
          have hk : k + (i + 1) = k + 1 + i := by omega
          rw [← hk]; exact hf (i + 1) (Nat.succ_lt_succ hi)
      have hm : f k * potAt nodeW cNodeW lvl v ≤ 1 * potAt nodeW cNodeW lvl v := Nat.mul_le_mul_right _ h0
      simp only [sumPot, potAtList, Nat.one_mul] at hm ⊢; omega

private theorem sumPot_var (nodeW cNodeW : Nat → Nat) (lvl : Nat) :
    ∀ (vs : List LLLTerm) (k x : Nat) (_hk : k ≤ x) (hlt : x - k < vs.length),
      potAt nodeW cNodeW lvl (vs[x - k]'hlt) ≤ sumPot nodeW cNodeW lvl (fun m => occCount m (.var x)) vs k
  | v :: vs, k, x, hk, hlt => by
      by_cases hkx : x = k
      · subst hkx; simp [sumPot, occCount]
      · have hk1 : k + 1 ≤ x := by omega
        have hlt1 : x - (k + 1) < vs.length := by simp only [List.length_cons] at hlt; omega
        have ih := sumPot_var nodeW cNodeW lvl vs (k + 1) x hk1 hlt1
        have hidx : x - k = (x - (k + 1)) + 1 := by omega
        simp only [sumPot]
        calc
          potAt nodeW cNodeW lvl ((v :: vs)[x - k]) = potAt nodeW cNodeW lvl (vs[x - (k + 1)]) := by
            simp only [hidx, List.getElem_cons_succ]
          _ ≤ sumPot nodeW cNodeW lvl (fun m => occCount m (.var x)) vs (k + 1) := ih
          _ ≤ occCount k (.var x) * potAt nodeW cNodeW lvl v + _ := Nat.le_add_left _ _

private theorem potAt_subst_vec_all {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a) :
    (∀ (t : LLLTerm) (vs : List LLLTerm) (sh k lvl : Nat),
      potAt nodeW cNodeW lvl
          (subst (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) t) ≤
        potAt nodeW cNodeW lvl t + sumPot nodeW cNodeW lvl (fun m => occCount m t) vs k) ∧
    (∀ (o : Option LLLTerm) (vs : List LLLTerm) (sh k lvl : Nat),
      potAtOpt nodeW cNodeW lvl
          (substOpt (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) o) ≤
        potAtOpt nodeW cNodeW lvl o + sumPot nodeW cNodeW lvl (fun m => occCountOpt m o) vs k) ∧
    (∀ (ts : List LLLTerm) (vs : List LLLTerm) (sh k lvl : Nat),
      potAtList nodeW cNodeW lvl
          (substList (liftSubst k fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) ts) ≤
        potAtList nodeW cNodeW lvl ts + sumPot nodeW cNodeW lvl (fun m => occCountList m ts) vs k) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x vs sh k lvl
    simp only [subst, liftSubst]
    by_cases hxk : x < k
    · simp [hxk, potAt]
    · simp only [hxk, ↓reduceIte]
      by_cases hxvs : x - k < vs.length
      · simp only [hxvs, ↓reduceDIte, (potAt_rename_all nodeW cNodeW).1, potAt, Nat.zero_add]
        exact sumPot_var nodeW cNodeW lvl vs k x (by omega) hxvs
      · simp only [hxvs, ↓reduceDIte, rename, potAt]; exact Nat.zero_le _
  · intro vs sh k lvl; simp [subst, potAt]
  · intro s b ihs ihb vs sh k lvl
    have h1 := ihs vs sh k lvl; have h2 := ihb vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m s + occCount m b)
      (fun m => occCount m s) (fun m => occCount m b) (fun _ => rfl)]
    omega
  · intro ty b ihb vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 1 k _)]
    have h := ihb vs sh (k + 1) lvl
    rw [sumPot_shift nodeW cNodeW lvl (fun m => occCount m b) 1 vs k] at ⊢
    omega
  · intro f a ihf iha vs sh k lvl
    have h1 := ihf vs sh k lvl; have h2 := iha vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m f + occCount m a)
      (fun m => occCount m f) (fun m => occCount m a) (fun _ => rfl)]
    omega
  · intro a b iha ihb vs sh k lvl
    have h1 := iha vs sh k lvl; have h2 := ihb vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m a + occCount m b)
      (fun m => occCount m a) (fun m => occCount m b) (fun _ => rfl)]
    omega
  · intro s b ihs ihb vs sh k lvl
    have h1 := ihs vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k _)]
    have h2 := ihb vs sh (k + 2) lvl
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m s + occCount (m + 2) b)
      (fun m => occCount m s) (fun m => occCount (m + 2) b) (fun _ => rfl)]
    rw [sumPot_shift nodeW cNodeW lvl (fun m => occCount m b) 2 vs k]
    omega
  · intro ty v ihv vs sh k lvl; simp only [subst, potAt, occCount]; have := ihv vs sh k lvl; omega
  · intro ty v ihv vs sh k lvl; simp only [subst, potAt, occCount]; have := ihv vs sh k lvl; omega
  · intro env s u₁ u₂ ihe ihs _ _ vs sh k lvl
    have h1 := ihe vs sh k lvl; have h2 := ihs vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCountList m env + occCount m s)
      (fun m => occCountList m env) (fun m => occCount m s) (fun _ => rfl)]
    omega
  · intro b ihb vs sh k lvl
    let vs' := tySubstTermList (fun z => .tvar (z + 1)) vs
    have hsh' : subst (fun x => tyShiftTerm (liftSubst k
        (fun x => if h : x < vs.length then vs[x]'h else .var (x - sh)) x)) b =
        subst (liftSubst k fun x =>
          if h : x < vs'.length then vs'[x]'h else .var (x - sh)) b := by
      refine subst_congr_all.1 b fun x => ?_
      simp only [liftSubst]
      by_cases hxk : x < k
      · simp [hxk, tyShiftTerm, tySubstTerm]
      · simp only [hxk, ↓reduceIte]
        by_cases hxvs : x - k < vs.length
        · have hlt : x - k < vs'.length := by
            dsimp [vs']; rw [tySubstTermList_length]; exact hxvs
          simp only [hxvs, hlt, ↓reduceDIte]
          dsimp [vs']; rw [tySubstTermList_getElem]
          simp only [tyShiftTerm]; exact tySubstTerm_rename_all.1 _ _ _
        · have hlt : ¬ x - k < vs'.length := by
            dsimp [vs']; rw [tySubstTermList_length]; exact hxvs
          simp [hxvs, hlt, tyShiftTerm, tySubstTerm, rename]
    simp only [subst, potAt, occCount]
    rw [hsh']
    have h := ihb vs' sh k lvl
    rw [sumPot_tySubstTermList] at h
    omega
  · intro _ _ ihf vs sh k lvl; simp only [subst, potAt, occCount]; have := ihf vs sh k lvl; omega
  · intro arg? _ iho _ vs sh k lvl; simp only [subst, potAt, occCount]; have := iho vs sh k lvl; omega
  · intro _ _ iha _ vs sh k lvl; simp only [subst, potAt, occCount]; have := iha vs sh k lvl; omega
  · intro s b ihs ihb vs sh k lvl
    have h1 := ihs vs sh k lvl; have h2 := ihb vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m s + occCount m b)
      (fun m => occCount m s) (fun m => occCount m b) (fun _ => rfl)]
    omega
  · intro s b ihs ihb vs sh k lvl
    have h1 := ihs vs sh k lvl
    simp only [subst, potAt, occCount]
    rw [subst_congr_all.1 b (liftSubst_comp_k 2 k _)]
    have h2 := ihb vs sh (k + 2) (lvl + 1)
    have hanti : sumPot nodeW cNodeW (lvl + 1) (fun m => occCount m b) vs (k + 2) ≤
        sumPot nodeW cNodeW lvl (fun m => occCount m b) vs (k + 2) :=
      sumPot_anti_lvl hn hc (by omega) (fun m => occCount m b) vs (k + 2)
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m s + occCount (m + 2) b)
      (fun m => occCount m s) (fun m => occCount (m + 2) b) (fun _ => rfl)]
    rw [sumPot_shift nodeW cNodeW lvl (fun m => occCount m b) 2 vs k]
    omega
  · intro vs sh k lvl; simp [substOpt, potAtOpt, occCountOpt]
  · intro t iht vs sh k lvl; exact iht vs sh k lvl
  · intro vs sh k lvl; simp [substList, potAtList, occCountList]
  · intro t ts iht ihts vs sh k lvl
    have h1 := iht vs sh k lvl; have h2 := ihts vs sh k lvl
    simp only [substList, potAtList, occCountList]
    rw [sumPot_add nodeW cNodeW lvl (fun m => occCount m t + occCountList m ts)
      (fun m => occCount m t) (fun m => occCountList m ts) (fun _ => rfl)]
    omega

private theorem potAt_substTop_le {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a)
    (v b : LLLTerm) (lvl : Nat) :
    potAt nodeW cNodeW lvl (substTop v b) ≤
      potAt nodeW cNodeW lvl b + occCount 0 b * potAt nodeW cNodeW lvl v := by
  have heq : substTop v b =
      subst (liftSubst 0 fun x => if h : x < [v].length then [v][x]'h else .var (x - 1)) b :=
    subst_congr_all.1 b fun
      | 0 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | _ + 1 => rfl
  rw [heq]
  simpa [sumPot] using (potAt_subst_vec_all hn hc).1 b [v] 1 0 lvl

private theorem potAt_substPair_le {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a)
    (v₀ v₁ u : LLLTerm) (lvl : Nat) :
    potAt nodeW cNodeW lvl (substPair v₀ v₁ u) ≤
      potAt nodeW cNodeW lvl u + occCount 0 u * potAt nodeW cNodeW lvl v₀ +
        occCount 1 u * potAt nodeW cNodeW lvl v₁ := by
  have heq : substPair v₀ v₁ u =
      subst (liftSubst 0 fun x =>
        if h : x < [v₀, v₁].length then [v₀, v₁][x]'h else .var (x - 2)) u :=
    subst_congr_all.1 u fun
      | 0 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | 1 => by simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]; exact (rename_id_all.1 _).symm
      | _ + 2 => rfl
  rw [heq]
  simpa [sumPot, Nat.add_assoc] using (potAt_subst_vec_all hn hc).1 u [v₀, v₁] 2 0 lvl

private theorem potAt_substPrefix_le {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a)
    (vs : List LLLTerm) (u : LLLTerm) (lvl : Nat) :
    potAt nodeW cNodeW lvl (substPrefix vs u) ≤
      potAt nodeW cNodeW lvl u + sumPot nodeW cNodeW lvl (fun m => occCount m u) vs 0 := by
  have heq : substPrefix vs u =
      subst (liftSubst 0 fun x =>
        if h : x < vs.length then vs[x]'h else .var (x - vs.length)) u := by
    refine subst_congr_all.1 u fun x => ?_
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    by_cases hx : x < vs.length
    · simp only [hx, ↓reduceDIte]
      exact ((rename_congr_all.1 _ fun _ => rfl).trans (rename_id_all.1 _)).symm
    · simp only [hx, ↓reduceDIte, rename]; rfl
  rw [heq]
  exact (potAt_subst_vec_all hn hc).1 u vs vs.length 0 lvl

private theorem potAt_substContract1_le {nodeW cNodeW : Nat → Nat}
    (hn : ∀ {a b}, a ≤ b → nodeW b ≤ nodeW a) (hc : ∀ {a b}, a ≤ b → cNodeW b ≤ cNodeW a)
    (v₀ v₁ u : LLLTerm) (lvl : Nat) :
    potAt nodeW cNodeW lvl (substContract1 v₀ v₁ u) ≤
      potAt nodeW cNodeW lvl u + occCount 0 u * potAt nodeW cNodeW lvl v₀ +
        occCount 1 u * potAt nodeW cNodeW lvl v₁ := by
  have heq : substContract1 v₀ v₁ u =
      subst (liftSubst 0 fun x =>
        if h : x < [v₀, v₁].length then [v₀, v₁][x]'h else .var (x - 0)) u :=
    subst_congr_all.1 u fun
      | 0 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show (0 : Nat) < 2 by omega, ↓reduceDIte, List.getElem_cons_zero]
          exact (rename_id_all.1 _).symm
      | 1 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show (1 : Nat) < 2 by omega, ↓reduceDIte, List.getElem_cons_succ,
            List.getElem_cons_zero]
          exact (rename_id_all.1 _).symm
      | m + 2 => by
          simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, List.length_cons,
            List.length_nil, show ¬ (m + 2 < 2) by omega, ↓reduceDIte, rename]
  rw [heq]
  simpa [sumPot, Nat.add_assoc] using (potAt_subst_vec_all hn hc).1 u [v₀, v₁] 0 0 lvl

private theorem cCount0_anti_triv {a b : Nat} (_ : a ≤ b) : (0 : Nat) ≤ 0 := Nat.le_refl 0
private theorem cCount0_one_triv {a b : Nat} (_ : a ≤ b) : (1 : Nat) ≤ 1 := Nat.le_refl 1

private theorem wtAt_anti_weight (K : Nat) {a b : Nat} (h : a ≤ b) : 3 ^ (K - b) ≤ 3 ^ (K - a) :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h K)

private theorem cCount0_lvl_eq (t : LLLTerm) (lvl : Nat) :
    potAt (fun _ => 0) (fun _ => 1) lvl t = cCount0 t :=
  (potAt_const_lvl_all 0 1).1 t lvl

private theorem cCount0List_lvl_eq (ts : List LLLTerm) (lvl : Nat) :
    potAtList (fun _ => 0) (fun _ => 1) lvl ts = cCount0List ts :=
  (potAt_const_lvl_all 0 1).2.2 ts lvl

mutual
  private def weakCount0 : LLLTerm → Nat
    | .var _ | .unitVal => 0
    | .letUnit s b => weakCount0 s + weakCount0 b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => weakCount0 b
    | .app f a => weakCount0 f + weakCount0 a
    | .pair a b => weakCount0 a + weakCount0 b
    | .letPair s b => weakCount0 s + weakCount0 b
    | .caseSum env s u₁ u₂ => weakCount0List env + weakCount0 s + weakCount0 u₁ + weakCount0 u₂
    | .lightProm arg? _ => weakCount0Opt arg?
    | .paraProm args _ => weakCount0List args
    | .weakenBang s b => 1 + weakCount0 s + weakCount0 b
    | .contractBang s b => weakCount0 s + weakCount0 b

  private def weakCount0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => weakCount0 t

  private def weakCount0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => weakCount0 t + weakCount0List ts
end

private theorem weakCount0_rename_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat), weakCount0 (rename ρ t) = weakCount0 t) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat), weakCount0Opt (renameOpt ρ o) = weakCount0Opt o) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat), weakCount0List (renameList ρ ts) = weakCount0List ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;> simp_all [rename, renameOpt, renameList, weakCount0, weakCount0Opt, weakCount0List]

mutual
  private def commScore0 : LLLTerm → Nat
    | .var _ | .unitVal => 0
    | .letUnit s b => commScore0 s + commScore0 b + weakCount0 s
    | .lam _ b | .inl _ b | .inr _ b | .tLam b => commScore0 b
    | .app f a => commScore0 f + commScore0 a + weakCount0 f
    | .pair a b => commScore0 a + commScore0 b
    | .letPair s b => commScore0 s + commScore0 b + weakCount0 s
    | .caseSum env s u₁ u₂ =>
        commScore0List env + commScore0 s + commScore0 u₁ + commScore0 u₂ + weakCount0 s
    | .tApp f _ => commScore0 f + weakCount0 f
    | .lightProm arg? _ => commScore0Opt arg?
    | .paraProm args _ => commScore0List args
    | .weakenBang s b => commScore0 s + commScore0 b + weakCount0 s
    | .contractBang s b => commScore0 s + commScore0 b + weakCount0 s

  private def commScore0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => commScore0 t

  private def commScore0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => commScore0 t + commScore0List ts
end

private theorem commScore0_rename_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat), commScore0 (rename ρ t) = commScore0 t) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat), commScore0Opt (renameOpt ρ o) = commScore0Opt o) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat), commScore0List (renameList ρ ts) = commScore0List ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals intro <;>
    simp_all [rename, renameOpt, renameList, commScore0, commScore0Opt, commScore0List,
      weakCount0_rename_all.1]

mutual
  private def boxBodies0 : LLLTerm → List LLLTerm
    | .var _ | .unitVal => []
    | .letUnit s b | .app s b | .pair s b | .letPair s b
    | .weakenBang s b | .contractBang s b => boxBodies0 s ++ boxBodies0 b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => boxBodies0 b
    | .caseSum env s u₁ u₂ =>
        boxBodies0List env ++ boxBodies0 s ++ boxBodies0 u₁ ++ boxBodies0 u₂
    | .lightProm arg? b => b :: boxBodies0Opt arg?
    | .paraProm args b => b :: boxBodies0List args

  private def boxBodies0Opt : Option LLLTerm → List LLLTerm
    | none => []
    | some t => boxBodies0 t

  private def boxBodies0List : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => boxBodies0 t ++ boxBodies0List ts
end

private theorem boxDepth_mem_boxBodies0_lt_all :
    (∀ t b, b ∈ boxBodies0 t → boxDepth b < boxDepth t) ∧
    (∀ o b, b ∈ boxBodies0Opt o → boxDepth b < boxDepthOpt o) ∧
    (∀ ts b, b ∈ boxBodies0List ts → boxDepth b < boxDepthList ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ h; simp [boxBodies0] at h
  · intro _ h; simp [boxBodies0] at h
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ _ ih b hb; exact ih b hb
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ _ ih b hb; exact ih b hb
  · intro _ _ ih b hb; exact ih b hb
  · intro _ _ _ _ ihe ihs ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with ((h | h) | h) | h
    · exact Nat.lt_of_lt_of_le (ihe b h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ihs b h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  · intro _ ih b hb; exact ih b hb
  · intro _ _ ih b hb; exact ih b hb
  · intro arg? _ ih _ b hb
    simp only [boxBodies0, List.mem_cons, boxDepth] at hb ⊢
    rcases hb with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (ih b h) (Nat.le_max_left _ _)
  · intro args _ ih _ b hb
    simp only [boxBodies0, List.mem_cons, boxDepth] at hb ⊢
    rcases hb with rfl | h
    · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (ih b h) (Nat.le_max_left _ _)
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0, List.mem_append, boxDepth] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)
  · intro _ h; simp [boxBodies0Opt] at h
  · intro _ ih b hb; exact ih b hb
  · intro _ h; simp [boxBodies0List] at h
  · intro _ _ ih1 ih2 b hb
    simp only [boxBodies0List, List.mem_append, boxDepthList] at hb ⊢
    rcases hb with h | h
    · exact Nat.lt_of_lt_of_le (ih1 b h) (Nat.le_max_left _ _)
    · exact Nat.lt_of_lt_of_le (ih2 b h) (Nat.le_max_right _ _)

private inductive StepOneInList {α : Type} (R : α → α → Prop) : List α → List α → Prop
  | here {x y : α} (xs : List α) : R x y → StepOneInList R (x :: xs) (y :: xs)
  | there (x : α) {xs ys : List α} : StepOneInList R xs ys → StepOneInList R (x :: xs) (x :: ys)

private theorem stepOneInList_append_left {α : Type} {R : α → α → Prop} :
    ∀ {xs ys : List α} (zs : List α), StepOneInList R xs ys → StepOneInList R (xs ++ zs) (ys ++ zs)
  | _, _, zs, .here xs h => by simpa using StepOneInList.here (xs ++ zs) h
  | _, _, zs, .there x h => by simpa using StepOneInList.there x (stepOneInList_append_left zs h)

private theorem stepOneInList_append_right {α : Type} {R : α → α → Prop} :
    ∀ (zs : List α) {xs ys : List α}, StepOneInList R xs ys → StepOneInList R (zs ++ xs) (zs ++ ys)
  | [], _, _, h => h
  | z :: zs, _, _, h => by simpa using StepOneInList.there z (stepOneInList_append_right zs h)

private theorem acc_stepOneInList_cons {α : Type} {R : α → α → Prop}
    {x : α} (hx : Acc (fun b a => R a b) x)
    {xs : List α} (hxs : Acc (fun ys' xs' => StepOneInList R xs' ys') xs) :
    Acc (fun ys' xs' => StepOneInList R xs' ys') (x :: xs) :=
  Acc.rec
    (motive := fun x _ =>
      ∀ xs, Acc (fun ys' xs' => StepOneInList R xs' ys') xs →
        Acc (fun ys' xs' => StepOneInList R xs' ys') (x :: xs))
    (fun x' _ ihx _ hxs =>
      Acc.rec
        (motive := fun xs _ => Acc (fun ys' xs' => StepOneInList R xs' ys') (x' :: xs))
        (fun xs' hxs_step ihxs =>
          Acc.intro (x' :: xs') fun zs h =>
            match h with
            | .here _ hr => ihx _ hr xs' (Acc.intro xs' hxs_step)
            | .there _ htl => ihxs _ htl)
        hxs)
    hx xs hxs

private theorem snList_stepOneInList {α : Type} {R : α → α → Prop} :
    ∀ (xs : List α), (∀ x ∈ xs, Acc (fun b a => R a b) x) →
      Acc (fun ys' xs' => StepOneInList R xs' ys') xs
  | [], _ => Acc.intro [] fun _ h => nomatch h
  | x :: xs, hx =>
      acc_stepOneInList_cons (hx x List.mem_cons_self)
        (snList_stepOneInList xs fun y hy => hx y (List.mem_cons_of_mem x hy))

private theorem three_pow_succ_gt {l K : Nat} (hlt : l < K) :
    3 * 3 ^ (K - (l + 1)) = 3 ^ (K - l) ∧ 1 ≤ 3 ^ (K - (l + 1)) := by
  have hexp : K - l = (K - (l + 1)) + 1 := by omega
  rw [hexp, Nat.pow_succ]
  exact ⟨by omega, Nat.one_le_pow _ _ (by decide)⟩

private theorem lllStep_sn_measure (K : Nat) :
    (∀ {t t'}, LLLStep t t' → ∀ lvl, lvl + cCount0 t ≤ K →
      cCount0 t' ≤ cCount0 t ∧
      (cCount0 t' = cCount0 t → wtAt K lvl t' ≤ wtAt K lvl t) ∧
      (cCount0 t' = cCount0 t → wtAt K lvl t' = wtAt K lvl t →
        weakCount0 t' = weakCount0 t ∧ commScore0 t' ≤ commScore0 t) ∧
      (cCount0 t' = cCount0 t → wtAt K lvl t' = wtAt K lvl t → commScore0 t' = commScore0 t →
        StepOneInList LLLStep (boxBodies0 t) (boxBodies0 t'))) ∧
    (∀ {ts ts'}, LLLStepList ts ts' → ∀ lvl, lvl + cCount0List ts ≤ K →
      cCount0List ts' ≤ cCount0List ts ∧
      (cCount0List ts' = cCount0List ts → wtAtList K lvl ts' ≤ wtAtList K lvl ts) ∧
      (cCount0List ts' = cCount0List ts → wtAtList K lvl ts' = wtAtList K lvl ts →
        weakCount0List ts' = weakCount0List ts ∧ commScore0List ts' ≤ commScore0List ts) ∧
      (cCount0List ts' = cCount0List ts → wtAtList K lvl ts' = wtAtList K lvl ts →
        commScore0List ts' = commScore0List ts →
        StepOneInList LLLStep (boxBodies0List ts) (boxBodies0List ts'))) := by
  refine LLLStep.inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_
  · intro b lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    refine ⟨by simp [potAt], fun _ => by simp [potAt],
      fun _ hw => by simp [potAt] at hw, fun _ hw _ => by simp [potAt] at hw⟩
  · intro ty b a hb lvl _
    have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hc := potAt_substTop_le cCount0_anti_triv cCount0_one_triv a b 0
    have hw := potAt_substTop_le (wtAt_anti_weight K) (wtAt_anti_weight K) a b lvl
    have hcm : occCount 0 b * cCount0 a ≤ cCount0 a := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (cCount0 a) hb
    have hwm : occCount 0 b * wtAt K lvl a ≤ wtAt K lvl a := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (wtAt K lvl a) hb
    dsimp [cCount0, wtAt] at *
    simp only [potAt] at hc hw ⊢
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro a b u h0 h1 lvl _
    have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hc := potAt_substPair_le cCount0_anti_triv cCount0_one_triv a b u 0
    have hw := potAt_substPair_le (wtAt_anti_weight K) (wtAt_anti_weight K) a b u lvl
    have hcm0 : occCount 0 u * cCount0 a ≤ cCount0 a := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (cCount0 a) h0
    have hcm1 : occCount 1 u * cCount0 b ≤ cCount0 b := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (cCount0 b) h1
    have hwm0 : occCount 0 u * wtAt K lvl a ≤ wtAt K lvl a := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (wtAt K lvl a) h0
    have hwm1 : occCount 1 u * wtAt K lvl b ≤ wtAt K lvl b := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right (wtAt K lvl b) h1
    dsimp [cCount0, wtAt] at *
    simp only [potAt] at hc hw ⊢
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro env ty v u₁ u₂ h0 he _ lvl _
    have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hsb : ∀ i, i < (v :: env).length → occCount (0 + i) u₁ ≤ 1 := fun
      | 0, _ => h0
      | j + 1, hi => by rw [Nat.zero_add]; exact he j (by simp only [List.length_cons] at hi; omega)
    have hcs : sumPot (fun _ => 0) (fun _ => 1) 0 (fun m => occCount m u₁) (v :: env) 0 ≤
        cCount0List (v :: env) := sumPot_le_list _ _ _ _ _ _ hsb
    have hws : sumPot (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl
        (fun m => occCount m u₁) (v :: env) 0 ≤ wtAtList K lvl (v :: env) :=
      sumPot_le_list _ _ _ _ _ _ hsb
    have hc := potAt_substPrefix_le cCount0_anti_triv cCount0_one_triv (v :: env) u₁ 0
    have hw := potAt_substPrefix_le (wtAt_anti_weight K) (wtAt_anti_weight K) (v :: env) u₁ lvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at *
    simp only [potAt, potAtList] at hcs hws hc hw ⊢
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro env ty v u₁ u₂ h0 he _ lvl _
    have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hsb : ∀ i, i < (v :: env).length → occCount (0 + i) u₂ ≤ 1 := fun
      | 0, _ => h0
      | j + 1, hi => by rw [Nat.zero_add]; exact he j (by simp only [List.length_cons] at hi; omega)
    have hcs : sumPot (fun _ => 0) (fun _ => 1) 0 (fun m => occCount m u₂) (v :: env) 0 ≤
        cCount0List (v :: env) := sumPot_le_list _ _ _ _ _ _ hsb
    have hws : sumPot (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl
        (fun m => occCount m u₂) (v :: env) 0 ≤ wtAtList K lvl (v :: env) :=
      sumPot_le_list _ _ _ _ _ _ hsb
    have hc := potAt_substPrefix_le cCount0_anti_triv cCount0_one_triv (v :: env) u₂ 0
    have hw := potAt_substPrefix_le (wtAt_anti_weight K) (wtAt_anti_weight K) (v :: env) u₂ lvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at *
    simp only [potAt, potAtList] at hcs hws hc hw ⊢
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro b ty lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hcb : cCount0 (tySubstTermTop b ty) = cCount0 b := (potAt_tySubstTerm_all _ _).1 b _ 0
    have hwb : wtAt K lvl (tySubstTermTop b ty) = wtAt K lvl b := (potAt_tySubstTerm_all _ _).1 b _ lvl
    dsimp [cCount0, wtAt] at *
    simp only [potAt, hcb, hwb]
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro b₀ u lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    refine ⟨by simp [potAt, potAtOpt], fun _ => by simp [potAt, potAtOpt],
      fun _ hw => by simp [potAt, potAtOpt] at hw,
      fun _ hw _ => by simp [potAt, potAtOpt] at hw⟩
  · intro s b₀ u lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    refine ⟨by simp [potAt, potAtOpt], fun _ => by simp [potAt, potAtOpt],
      fun _ hw => by simp [potAt, potAtOpt] at hw,
      fun _ hw _ => by simp [potAt, potAtOpt] at hw⟩
  · intro b₀ u _ _ _ lvl _
    have hc := potAt_substPair_le cCount0_anti_triv cCount0_one_triv (.lightProm none b₀) (.lightProm none b₀) u 0
    simp only [potAt, potAtOpt, Nat.mul_zero, Nat.add_zero, cCount0_lvl_eq] at hc ⊢
    refine ⟨by omega, fun hceq => by omega, fun hceq _ => by omega, fun hceq _ _ => by omega⟩
  · intro s b₀ u h0 h1 _ _ lvl hlvl
    have hlt : lvl < K := by simp only [potAt, potAtOpt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hc := potAt_substContract1_le cCount0_anti_triv cCount0_one_triv
      (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u 0
    have hw := potAt_substContract1_le (wtAt_anti_weight K) (wtAt_anti_weight K)
      (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u (lvl + 1)
    have hwm0 : occCount 0 u * 3 ^ (K - (lvl + 1)) ≤ 3 ^ (K - (lvl + 1)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right _ h0
    have hwm1 : occCount 1 u * 3 ^ (K - (lvl + 1)) ≤ 3 ^ (K - (lvl + 1)) := by
      simpa [Nat.one_mul] using Nat.mul_le_mul_right _ h1
    dsimp [cCount0, wtAt] at *
    simp only [potAt, potAtOpt, Nat.mul_zero, Nat.add_zero, cCount0_lvl_eq] at hc hw hlvl ⊢
    refine ⟨by omega, fun _ => by omega, fun _ _ => by omega, fun _ _ _ => by omega⟩
  · intro b₀ b _ _ _ lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    refine ⟨by simp [potAt, potAtOpt], fun _ => by simp [potAt, potAtOpt],
      fun _ hw => by simp [potAt, potAtOpt] at hw,
      fun _ hw _ => by simp [potAt, potAtOpt] at hw⟩
  · intro s b₀ b _ _ _ _ lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    refine ⟨by simp [potAt, potAtOpt], fun _ => by simp [potAt, potAtOpt],
      fun _ hw => by simp [potAt, potAtOpt] at hw,
      fun _ hw _ => by simp [potAt, potAtOpt] at hw⟩
  · intro vs₁ vs₂ b₀ b _ _ lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hca : ∀ a b, potAtList (fun _ => 0) (fun _ => 1) 0 (a ++ b) =
        potAtList (fun _ => 0) (fun _ => 1) 0 a + potAtList (fun _ => 0) (fun _ => 1) 0 b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    have hwa : ∀ a b, potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl (a ++ b) =
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl a +
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    simp only [potAt, potAtList, potAtOpt, hca, hwa]
    refine ⟨by omega, fun _ => by omega, fun _ hw => by omega, fun _ hw _ => by omega⟩
  · intro vs₁ vs₂ s b₀ b _ _ _ lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hca : ∀ a b, potAtList (fun _ => 0) (fun _ => 1) 0 (a ++ b) =
        potAtList (fun _ => 0) (fun _ => 1) 0 a + potAtList (fun _ => 0) (fun _ => 1) 0 b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    have hwa : ∀ a b, potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl (a ++ b) =
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl a +
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    simp only [potAt, potAtList, potAtOpt, hca, hwa]
    refine ⟨by omega, fun _ => by omega, fun _ hw => by omega, fun _ hw _ => by omega⟩
  · intro vs₁ vs₂ args b₀ b _ _ _ lvl _; have h3 : 1 ≤ 3 ^ (K - lvl) := Nat.one_le_pow _ _ (by decide)
    have hca : ∀ a b, potAtList (fun _ => 0) (fun _ => 1) 0 (a ++ b) =
        potAtList (fun _ => 0) (fun _ => 1) 0 a + potAtList (fun _ => 0) (fun _ => 1) 0 b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    have hwa : ∀ a b, potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl (a ++ b) =
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl a +
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl b := by
      intro a b; induction a with | nil => simp [potAtList] | cons x xs ih => simp [potAtList, ih, Nat.add_assoc]
    simp only [potAt, potAtList, hca, hwa]
    refine ⟨by omega, fun _ => by omega, fun _ hw => by omega, fun _ hw _ => by omega⟩
  · intro s a b lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro s a b lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).1 b (· + 2) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).1 b (· + 2) (lvl + 1)
    have hanti : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) b ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl b :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 b (by omega)
    simp only [potAt, cCount0_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro s f a lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro s f a lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).1 a (· + 2) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).1 a (· + 2) (lvl + 1)
    have hanti : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) a ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl a :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 a (by omega)
    simp only [potAt, cCount0_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro s p b lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro s p b lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).1 b (liftRen 2 (· + 2)) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).1
      b (liftRen 2 (· + 2)) (lvl + 1)
    have hanti : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) b ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl b :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 b (by omega)
    simp only [potAt, cCount0_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro env s scrut u₁ u₂ lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro env s scrut u₁ u₂ lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).2.2 env (· + 2) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).2.2
      env (· + 2) (lvl + 1)
    have ha_e : potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) env ≤
        potAtList (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl env :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).2.2 env (by omega)
    have ha_1 : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) u₁ ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl u₁ :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 u₁ (by omega)
    have ha_2 : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) u₂ ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl u₂ :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 u₂ (by omega)
    simp only [potAt, cCount0_lvl_eq, cCount0List_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro s f ty lvl _; dsimp [cCount0, wtAt] at *; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨trivial, by omega⟩, fun _ _ hm => by omega⟩
  · intro s f ty lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    simp only [potAt] at ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro s s₁ u lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro s s₁ u lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).1 u (· + 2) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).1
      u (· + 2) (lvl + 1)
    have hanti : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) u ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl u :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 u (by omega)
    simp only [potAt, cCount0_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro s s₁ u lvl _; simp only [potAt, weakCount0, commScore0]
    refine ⟨by omega, fun _ => by omega, fun _ _ => ⟨by omega, by omega⟩, fun _ _ hm => by omega⟩
  · intro s s₁ u lvl hlvl
    have hlt : lvl < K := by simp only [potAt] at hlvl; omega
    obtain ⟨h3mul, h3pos⟩ := three_pow_succ_gt hlt
    have hrn := (potAt_rename_all (fun _ => 0) (fun _ => 1)).1 u (liftRen 2 (· + 2)) 1
    have hrw := (potAt_rename_all (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l))).1
      u (liftRen 2 (· + 2)) (lvl + 1 + 1)
    have ha_s : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) s₁ ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) lvl s₁ :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 s₁ (by omega)
    have ha_u : potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1 + 1) u ≤
        potAt (fun l => 3 ^ (K - l)) (fun l => 3 ^ (K - l)) (lvl + 1) u :=
      (potAt_anti_lvl_all (wtAt_anti_weight K) (wtAt_anti_weight K)).1 u (by omega)
    simp only [potAt, cCount0_lvl_eq] at hrn hrw ⊢
    refine ⟨by omega, fun _ => by omega,
      fun _ hw => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega,
      fun _ hw _ => by (try dsimp only [wtAt] at hw); (try simp only [potAt] at hw); omega⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq =>
        stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq =>
        stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => hm (by omega) (by have := hw (by omega); omega),
      fun hceq hweq hmeq => hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega)⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => hm (by omega) (by have := hw (by omega); omega),
      fun hceq hweq hmeq => hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega)⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => hm (by omega) (by have := hw (by omega); omega),
      fun hceq hweq hmeq => hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega)⟩
  · intro _ _ _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => stepOneInList_append_left _ (stepOneInList_append_left _
        (stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))))⟩
  · intro _ _ _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => stepOneInList_append_left _ (stepOneInList_append_left _
        (stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))))⟩
  · intro _ _ _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => stepOneInList_append_left _ (stepOneInList_append_right _
        (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega)))⟩
  · intro _ _ _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => stepOneInList_append_right _
        (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => hm (by omega) (by have := hw (by omega); omega),
      fun hceq hweq hmeq => hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega)⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨h1, by omega⟩,
      fun hceq hweq hmeq => hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega)⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt, potAtOpt] at hlvl; omega)
    simp only [potAt, potAtOpt, weakCount0, weakCount0Opt, commScore0, commScore0Opt, boxBodies0, boxBodies0Opt]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => hm (by omega) (by have := hw (by omega); omega),
      fun hceq hweq hmeq => StepOneInList.there _ (hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ h _ lvl _
    exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _⟩,
      fun _ _ _ => StepOneInList.here _ h⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => StepOneInList.there _ (hb (by omega)
        (by have := hw (by omega); omega) (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ h _ lvl _
    exact ⟨Nat.le_refl _, fun _ => Nat.le_refl _, fun _ _ => ⟨rfl, Nat.le_refl _⟩,
      fun _ _ _ => StepOneInList.here _ h⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, wtAt] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAt] at hlvl; omega)
    simp only [potAt, weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro s _ _ _ ih lvl hlvl
    simp only [potAt, cCount0_lvl_eq] at hlvl ⊢
    obtain ⟨hc, hw, hm, hb⟩ := ih (lvl + 1) (by omega)
    dsimp [wtAt] at hw hm hb
    simp only [weakCount0, commScore0, boxBodies0]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0, cCount0List, wtAt, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAtList] at hlvl; omega)
    simp only [potAtList, weakCount0List, commScore0List, boxBodies0List]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_left _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩
  · intro _ _ _ _ ih lvl hlvl
    dsimp [cCount0List, wtAtList] at hlvl ih
    obtain ⟨hc, hw, hm, hb⟩ := ih lvl (by simp only [potAtList] at hlvl; omega)
    simp only [potAtList, weakCount0List, commScore0List, boxBodies0List]
    refine ⟨by omega, fun hceq => by have := hw (by omega); omega,
      fun hceq hweq => by
        obtain ⟨h1, h2⟩ := hm (by omega) (by have := hw (by omega); omega)
        exact ⟨by omega, by omega⟩,
      fun hceq hweq hmeq => by
        exact stepOneInList_append_right _ (hb (by omega) (by have := hw (by omega); omega)
          (by have := hm (by omega) (by have := hw (by omega); omega); omega))⟩

private theorem sn_of_depth_aux (d : Nat) (ihd : ∀ s, boxDepth s < d → SN LLLStep s) :
    ∀ (c : Nat) (t : LLLTerm), cCount0 t ≤ c → boxDepth t ≤ d → SN LLLStep t := by
  intro c
  refine Nat.strongRecOn (motive := fun c => ∀ t, cCount0 t ≤ c → boxDepth t ≤ d → SN LLLStep t)
      c fun c ihc => ?_
  suffices hmain : ∀ (w m : Nat) (bs : List LLLTerm) (t : LLLTerm),
      cCount0 t = c → wtAt c 0 t ≤ w → commScore0 t ≤ m → boxBodies0 t = bs →
      boxDepth t ≤ d → SN LLLStep t by
    intro t hct hd
    by_cases heq : cCount0 t = c
    · exact hmain (wtAt c 0 t) (commScore0 t) (boxBodies0 t) t heq (Nat.le_refl _) (Nat.le_refl _) rfl hd
    · exact ihc (cCount0 t) (by omega) t (Nat.le_refl _) hd
  intro w
  refine Nat.strongRecOn (motive := fun w => ∀ m bs t, cCount0 t = c → wtAt c 0 t ≤ w →
      commScore0 t ≤ m → boxBodies0 t = bs → boxDepth t ≤ d → SN LLLStep t) w fun w ihw => ?_
  intro m
  refine Nat.strongRecOn (motive := fun m => ∀ bs t, cCount0 t = c → wtAt c 0 t ≤ w →
      commScore0 t ≤ m → boxBodies0 t = bs → boxDepth t ≤ d → SN LLLStep t) m fun m ihm => ?_
  intro bs
  have hacc_all : ∀ (t : LLLTerm), boxBodies0 t = bs → boxDepth t ≤ d →
      Acc (fun ys xs => StepOneInList LLLStep xs ys) bs := fun t hbs hd =>
    snList_stepOneInList (boxBodies0 t) (fun b hb =>
      ihd b (Nat.lt_of_lt_of_le (boxDepth_mem_boxBodies0_lt_all.1 t b hb) hd))
    |> fun ha => hbs ▸ ha
  intro t hct hwt hmt hbs hd
  have hacc := hacc_all t hbs hd
  clear hacc_all
  induction hacc generalizing t with
  | intro bs _ ihbs =>
      refine Acc.intro t fun t' hstep => ?_
      have hd' : boxDepth t' ≤ d := Nat.le_trans (lllStep_preserves_depth.1 hstep) hd
      obtain ⟨hc, hw, hm, hb⟩ := (lllStep_sn_measure c).1 hstep 0 (by omega)
      by_cases hc' : cCount0 t' = c
      · have hw' : wtAt c 0 t' ≤ w := Nat.le_trans (hw (hc'.trans hct.symm)) hwt
        by_cases hweq : wtAt c 0 t' = wtAt c 0 t
        · have hm' : commScore0 t' ≤ m :=
            Nat.le_trans (hm (hc'.trans hct.symm) hweq).2 hmt
          by_cases hmeq : commScore0 t' = commScore0 t
          · have hbs' : StepOneInList LLLStep bs (boxBodies0 t') :=
              hbs ▸ hb (hc'.trans hct.symm) hweq hmeq
            exact ihbs (boxBodies0 t') hbs' t' hc' hw' hm' rfl hd'
          · exact ihm (commScore0 t') (by omega) (boxBodies0 t') t' hc' hw' (Nat.le_refl _) rfl hd'
        · exact ihw (wtAt c 0 t') (by omega) (commScore0 t') (boxBodies0 t') t'
            hc' (Nat.le_refl _) (Nat.le_refl _) rfl hd'
      · exact ihc (cCount0 t') (by omega) t' (Nat.le_refl _) hd'

private theorem sn_of_depth : ∀ (d : Nat) (t : LLLTerm), boxDepth t ≤ d → SN LLLStep t := by
  intro d
  refine Nat.strongRecOn (motive := fun d => ∀ t, boxDepth t ≤ d → SN LLLStep t) d fun d ih t hd => ?_
  exact sn_of_depth_aux d (fun s hs => ih (boxDepth s) hs s (Nat.le_refl _)) (cCount0 t) t (Nat.le_refl _) hd

/-- Strong normalization (`SN LLLStep t`) holds for every untyped and typed `LLLTerm`. -/
theorem lllStep_strong_normalization (t : LLLTerm) : SN LLLStep t :=
  sn_of_depth (boxDepth t) t (Nat.le_refl _)

end PNP.LightLinearLogic
