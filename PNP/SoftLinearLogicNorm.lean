/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.SoftLinearLogicCore

/-!
# Soft Linear Logic Polynomial Normalization and Digging Obstruction (`PNP.SoftLinearLogicNorm`)

This module builds on `PNP.SoftLinearLogicCore` to prove Yves Lafont's (2004) polynomial-time
strong normalization theorem for second-order Soft Linear Logic (`SLL2`) together with the
impossibility and exponential-blowup obstruction for full Linear Logic digging (`!A ⊸ !!A`).

## Main Components

1. **Modal Rank and Box-Depth Preservation (`sllStep_maxRank_le`, `sllStep_boxDepth_le`):**
   Every cut-elimination step preserves both the maximum multiplexing rank and the modal box
   depth of an `SLL2` proof term.
2. **Lafont's Polynomial Weight Theorem (`sllStep_weight_lt`, `sll_strong_normalization_bound`,
   `sll_program_poly_steps`, `sll_promoted_program_poly_steps`):**
   Exact inductive weight `lafontWeightAt k t` strictly decreasing on every `SLLStep`,
   bounding both reduction length and intermediate term size (`termSize_le_lafontWeightAt`),
   and yielding an explicit `O((|w| + 1)^D)` normalization bound for fixed-depth programs
   applied to Church binary words.
3. **Deterministic Normalizer (`sllNextStep`, `sllEvalFuel`, `sllNormalize`):**
   Leftmost-outermost one-step reduction proved sound and complete for `IsNormal`, yielding a
   canonical terminating normalizer `sllNormalize` with step budget `lafontWeight t`.
4. **Impossibility of Digging and Exponential Obstruction (`sll_cannot_type_digging`,
   `sll_cannot_type_contraction`, `digging_breaks_boxDepth_stratification`,
   `digging_yields_exponential_blowup`):**
   Unprovability of digging `∀α, !α ⊸ !!α` and contraction `∀α, !α ⊸ (!α ⊗ !α)` in `SLL2`,
   paired with an explicit `O(1)`-size extension by `dig` whose normalization breaks box-depth
   stratification and takes at least `2^n` reduction steps.

Every declaration in this module is constructive and `Classical.choice`-free.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SoftLinearLogic

/-! ## Section 5: Lafont's Polynomial Weight Theorem and Strong Normalization -/

/-- Variable renaming preserves `maxRank` and `maxRankList`. -/
theorem maxRank_rename_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), maxRank (rename ρ t) = maxRank t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat), maxRankList (renameList ρ ts) = maxRankList ts) :=
  SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => by simp [rename, maxRank, iht ρ, ihu ρ])
    (fun _ ihu ρ => by simp [rename, maxRank, ihu _])
    (fun _ _ ihu ihv ρ => by simp [rename, maxRank, ihu ρ, ihv ρ])
    (fun _ _ ihu ihv ρ => by simp [rename, maxRank, ihu ρ, ihv ρ])
    (fun _ _ iht ihu ρ => by simp [rename, maxRank, iht ρ, ihu _])
    (fun _ iht ρ => by simp [rename, maxRank, iht ρ])
    (fun _ iht ρ => by simp [rename, maxRank, iht ρ])
    (fun _ _ _ _ ihe iht _ _ ρ => by simp [rename, maxRank, ihe ρ, iht ρ])
    (fun _ ihu ρ => by simp [rename, maxRank, ihu ρ])
    (fun _ ihu ρ => by simp [rename, maxRank, ihu ρ])
    (fun _ _ iha _ ρ => by simp [rename, maxRank, iha ρ])
    (fun _ _ _ ihz ihu ρ => by simp [rename, maxRank, ihz ρ, ihu _])
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => by simp [renameList, maxRankList, iht ρ, ihts ρ])

/-- Variable renaming preserves `boxDepth` and `boxDepthList`. -/
theorem boxDepth_rename_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), boxDepth (rename ρ t) = boxDepth t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat), boxDepthList (renameList ρ ts) = boxDepthList ts) :=
  SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => by simp [rename, boxDepth, iht ρ, ihu ρ])
    (fun _ ihu ρ => by simp [rename, boxDepth, ihu _])
    (fun _ _ ihu ihv ρ => by simp [rename, boxDepth, ihu ρ, ihv ρ])
    (fun _ _ ihu ihv ρ => by simp [rename, boxDepth, ihu ρ, ihv ρ])
    (fun _ _ iht ihu ρ => by simp [rename, boxDepth, iht ρ, ihu _])
    (fun _ iht ρ => by simp [rename, boxDepth, iht ρ])
    (fun _ iht ρ => by simp [rename, boxDepth, iht ρ])
    (fun _ _ _ _ ihe iht _ _ ρ => by simp [rename, boxDepth, ihe ρ, iht ρ])
    (fun _ ihu ρ => by simp [rename, boxDepth, ihu ρ])
    (fun _ ihu ρ => by simp [rename, boxDepth, ihu ρ])
    (fun _ _ iha _ ρ => by simp [rename, boxDepth, iha ρ])
    (fun _ _ _ ihz ihu ρ => by simp [rename, boxDepth, ihz ρ, ihu _])
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => by simp [renameList, boxDepthList, iht ρ, ihts ρ])

private theorem maxRank_subst_le_all (K : Nat) :
    (∀ (t : SLLTerm) (σ : Nat → SLLTerm),
      maxRank t ≤ K → (∀ x, maxRank (σ x) ≤ K) → maxRank (subst σ t) ≤ K) ∧
    (∀ (ts : List SLLTerm) (σ : Nat → SLLTerm),
      maxRankList ts ≤ K → (∀ x, maxRank (σ x) ≤ K) → maxRankList (substList σ ts) ≤ K) := by
  have hLift (b : Nat) {σ : Nat → SLLTerm} (hσ : ∀ x, maxRank (σ x) ≤ K) (x : Nat) :
      maxRank (liftSubst b σ x) ≤ K := by
    simp only [liftSubst]
    split
    · exact Nat.zero_le K
    · rw [maxRank_rename_all.1]; exact hσ _
  exact SLLTerm.inductWithList
    (fun x _ _ hσ => hσ x) (fun _ ht _ => ht)
    (fun _ _ iht ihu σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihu σ ht.2 hσ⟩)
    (fun _ ihu σ ht hσ => ihu _ ht (hLift 1 hσ))
    (fun _ _ ihu ihv σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨ihu σ ht.1 hσ, ihv σ ht.2 hσ⟩)
    (fun _ _ ihu ihv σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨ihu σ ht.1 hσ, ihv σ ht.2 hσ⟩)
    (fun _ _ iht ihu σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihu _ ht.2 (hLift 2 hσ)⟩)
    (fun _ iht σ ht hσ => iht σ ht hσ)
    (fun _ iht σ ht hσ => iht σ ht hσ)
    (fun _ _ _ _ ihe iht _ _ σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨ihe σ ht.1 hσ, iht σ ht.2.1 hσ, ht.2.2⟩)
    (fun _ ihu σ ht hσ => ihu σ ht hσ)
    (fun _ ihu σ ht hσ => ihu σ ht hσ)
    (fun _ _ iha _ σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢; exact ⟨iha σ ht.1 hσ, ht.2⟩)
    (fun r _ _ ihz ihu σ ht hσ => by
      simp only [subst, maxRank, Nat.max_le] at ht ⊢
      exact ⟨ht.1, ihz σ ht.2.1 hσ, ihu _ ht.2.2 (hLift r hσ)⟩)
    (fun _ _ _ => Nat.zero_le K)
    (fun _ _ iht ihts σ ht hσ => by
      simp only [substList, maxRankList, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihts σ ht.2 hσ⟩)

private theorem boxDepth_subst_le_all (D : Nat) :
    (∀ (t : SLLTerm) (σ : Nat → SLLTerm),
      boxDepth t ≤ D → (∀ x, boxDepth (σ x) ≤ D) → boxDepth (subst σ t) ≤ D) ∧
    (∀ (ts : List SLLTerm) (σ : Nat → SLLTerm),
      boxDepthList ts ≤ D → (∀ x, boxDepth (σ x) ≤ D) → boxDepthList (substList σ ts) ≤ D) := by
  have hLift (b : Nat) {σ : Nat → SLLTerm} (hσ : ∀ x, boxDepth (σ x) ≤ D) (x : Nat) :
      boxDepth (liftSubst b σ x) ≤ D := by
    simp only [liftSubst]
    split
    · exact Nat.zero_le D
    · rw [boxDepth_rename_all.1]; exact hσ _
  exact SLLTerm.inductWithList
    (fun x _ _ hσ => hσ x) (fun _ ht _ => ht)
    (fun _ _ iht ihu σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihu σ ht.2 hσ⟩)
    (fun _ ihu σ ht hσ => ihu _ ht (hLift 1 hσ))
    (fun _ _ ihu ihv σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨ihu σ ht.1 hσ, ihv σ ht.2 hσ⟩)
    (fun _ _ ihu ihv σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨ihu σ ht.1 hσ, ihv σ ht.2 hσ⟩)
    (fun _ _ iht ihu σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihu _ ht.2 (hLift 2 hσ)⟩)
    (fun _ iht σ ht hσ => iht σ ht hσ)
    (fun _ iht σ ht hσ => iht σ ht hσ)
    (fun _ _ _ _ ihe iht _ _ σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨ihe σ ht.1 hσ, iht σ ht.2.1 hσ, ht.2.2⟩)
    (fun _ ihu σ ht hσ => ihu σ ht hσ)
    (fun _ ihu σ ht hσ => ihu σ ht hσ)
    (fun _ _ iha _ σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨iha σ ht.1 hσ, ht.2⟩)
    (fun r _ _ ihz ihu σ ht hσ => by
      simp only [subst, boxDepth, Nat.max_le] at ht ⊢; exact ⟨ihz σ ht.1 hσ, ihu _ ht.2 (hLift r hσ)⟩)
    (fun _ _ _ => Nat.zero_le D)
    (fun _ _ iht ihts σ ht hσ => by
      simp only [substList, boxDepthList, Nat.max_le] at ht ⊢; exact ⟨iht σ ht.1 hσ, ihts σ ht.2 hσ⟩)

private theorem getElem_maxRank_le : ∀ (ts : List SLLTerm) (i : Nat),
    maxRank ((ts[i]?).getD (.var 0)) ≤ maxRankList ts
  | [], _ => Nat.zero_le _
  | t :: _, 0 => Nat.le_max_left (maxRank t) _
  | _ :: ts, i + 1 => Nat.le_trans (getElem_maxRank_le ts i) (Nat.le_max_right _ _)

private theorem getElem_boxDepth_le : ∀ (ts : List SLLTerm) (i : Nat),
    boxDepth ((ts[i]?).getD (.var 0)) ≤ boxDepthList ts
  | [], _ => Nat.zero_le _
  | t :: _, 0 => Nat.le_max_left (boxDepth t) _
  | _ :: ts, i + 1 => Nat.le_trans (getElem_boxDepth_le ts i) (Nat.le_max_right _ _)

private theorem wrapLetBangs_maxRank_le (r K : Nat) (hr : r ≤ K) :
    ∀ (depth : Nat) (args : List SLLTerm) (core : SLLTerm),
      maxRankList args ≤ K → maxRank core ≤ K → maxRank (wrapLetBangs r depth args core) ≤ K
  | _, [], _, _, hc => hc
  | depth, s :: rest, core, ha, hc => by
      simp only [maxRankList, Nat.max_le] at ha
      simp only [wrapLetBangs, maxRank, maxRank_rename_all.1, Nat.max_le]
      exact ⟨hr, ha.1, wrapLetBangs_maxRank_le r K hr (depth + 1) rest core ha.2 hc⟩

private theorem wrapLetBangs_boxDepth_le (r D : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (core : SLLTerm),
      boxDepthList args ≤ D → boxDepth core ≤ D → boxDepth (wrapLetBangs r depth args core) ≤ D
  | _, [], _, _, hc => hc
  | depth, s :: rest, core, ha, hc => by
      simp only [boxDepthList, Nat.max_le] at ha
      simp only [wrapLetBangs, boxDepth, boxDepth_rename_all.1, Nat.max_le]
      exact ⟨ha.1, wrapLetBangs_boxDepth_le r D (depth + 1) rest core ha.2 hc⟩

/-- Every single-step reduction `SLLStep t t'` preserves or lowers `maxRank` (`maxRank t' ≤ maxRank t`). -/
theorem sllStep_maxRank_le :
    (∀ {t t'}, SLLStep t t' → maxRank t' ≤ maxRank t) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → maxRankList ts' ≤ maxRankList ts) := by
  apply SLLStep.inductWithList
  · intro u; exact Nat.le_max_right _ _
  · intro u v _
    apply (maxRank_subst_le_all (maxRank (.app (.lam u) v))).1 u _ (Nat.le_max_left _ _)
    intro x; cases x with | zero => exact Nat.le_max_right _ _ | succ _ => exact Nat.zero_le _
  · intro v₁ v₂ u _ _
    apply (maxRank_subst_le_all (maxRank (.letPair (.pair v₁ v₂) u))).1 u _ (Nat.le_max_right _ _)
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    | succ y => cases y with
      | zero => exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      | succ _ => exact Nat.zero_le _
  · intro env v u₁ u₂ _ _ _
    let K := maxRank (.caseSum env (.inl v) u₁ u₂)
    apply (maxRank_subst_le_all K).1 u₁ _
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | succ i => exact Nat.le_trans (getElem_maxRank_le env i) (Nat.le_max_left _ _)
  · intro env v u₁ u₂ _ _ _
    let K := maxRank (.caseSum env (.inr v) u₁ u₂)
    apply (maxRank_subst_le_all K).1 u₂ _
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | succ i => exact Nat.le_trans (getElem_maxRank_le env i) (Nat.le_max_left _ _)
  · intro u; exact Nat.le_refl _
  · intro r args v u _ _
    let K := maxRank (.letBang r (.promote args v) u)
    have hr : r ≤ K := Nat.le_max_left _ _
    have ha : maxRankList args ≤ K :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hv : maxRank v ≤ K :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
    have hu : maxRank u ≤ K := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    apply wrapLetBangs_maxRank_le r K hr 0 args _ ha
    apply (maxRank_subst_le_all K).1 u _ hu
    intro x; simp only [bangSubstMap]; split
    · rw [maxRank_rename_all.1]; exact hv
    · exact Nat.zero_le K
  · intro r z u v
    simp only [maxRank, maxRank_rename_all.1, Nat.max_assoc]; exact Nat.le_refl _
  · intro r z u w
    simp only [maxRank, maxRank_rename_all.1, Nat.max_assoc]; exact Nat.le_refl _
  · intro t t' u _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t u u' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro u u' _ ih; exact ih
  · intro u u' v _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro u v v' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro u u' v _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro u v v' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro t t' u _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t u u' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro t t' _ ih; exact ih
  · intro t t' _ ih; exact ih
  · intro env env' t u₁ u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro env t t' u₁ u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩⟩
  · intro env t u₁ u₁' u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
         Nat.le_trans (Nat.le_max_right _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩⟩
  · intro env t u₁ u₂ u₂' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
         Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩⟩⟩
  · intro u u' _ ih; exact ih
  · intro u u' _ ih; exact ih
  · intro args args' v _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro args v v' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro r z z' u _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩⟩
  · intro r z u u' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩
  · intro t t' ts _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t ts ts' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

/-- **Modal Box-Depth Stratification (`sllStep_boxDepth_le`):** Without digging, nested `!`-box
depth NEVER increases during cut-elimination (`boxDepth t' ≤ boxDepth t`). -/
theorem sllStep_boxDepth_le :
    (∀ {t t'}, SLLStep t t' → boxDepth t' ≤ boxDepth t) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → boxDepthList ts' ≤ boxDepthList ts) := by
  apply SLLStep.inductWithList
  · intro u; exact Nat.le_max_right _ _
  · intro u v _
    apply (boxDepth_subst_le_all (boxDepth (.app (.lam u) v))).1 u _ (Nat.le_max_left _ _)
    intro x; cases x with | zero => exact Nat.le_max_right _ _ | succ _ => exact Nat.zero_le _
  · intro v₁ v₂ u _ _
    apply (boxDepth_subst_le_all (boxDepth (.letPair (.pair v₁ v₂) u))).1 u _ (Nat.le_max_right _ _)
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    | succ y => cases y with
      | zero => exact Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
      | succ _ => exact Nat.zero_le _
  · intro env v u₁ u₂ _ _ _
    let D := boxDepth (.caseSum env (.inl v) u₁ u₂)
    apply (boxDepth_subst_le_all D).1 u₁ _
      (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | succ i => exact Nat.le_trans (getElem_boxDepth_le env i) (Nat.le_max_left _ _)
  · intro env v u₁ u₂ _ _ _
    let D := boxDepth (.caseSum env (.inr v) u₁ u₂)
    apply (boxDepth_subst_le_all D).1 u₂ _
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
    intro x; cases x with
    | zero => exact Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    | succ i => exact Nat.le_trans (getElem_boxDepth_le env i) (Nat.le_max_left _ _)
  · intro u; exact Nat.le_refl _
  · intro r args v u _ _
    let D := boxDepth (.letBang r (.promote args v) u)
    have ha : boxDepthList args ≤ D :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hv : boxDepth v ≤ D :=
      Nat.le_trans (Nat.le_succ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
    have hu : boxDepth u ≤ D := Nat.le_max_right _ _
    apply wrapLetBangs_boxDepth_le r D 0 args _ ha
    apply (boxDepth_subst_le_all D).1 u _ hu
    intro x; simp only [bangSubstMap]; split
    · rw [boxDepth_rename_all.1]; exact hv
    · exact Nat.zero_le D
  · intro r z u v
    simp only [boxDepth, boxDepth_rename_all.1, Nat.max_assoc]; exact Nat.le_refl _
  · intro r z u w
    simp only [boxDepth, boxDepth_rename_all.1, Nat.max_assoc]; exact Nat.le_refl _
  · intro t t' u _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t u u' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro u u' _ ih; exact ih
  · intro u u' v _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro u v v' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro u u' v _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro u v v' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro t t' u _ ih; exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t u u' _ ih; exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro t t' _ ih; exact ih
  · intro t t' _ ih; exact ih
  · intro env env' t u₁ u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro env t t' u₁ u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)),
       Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩⟩
  · intro env t u₁ u₁' u₂ _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))),
         Nat.le_trans (Nat.le_max_right _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))⟩⟩⟩
  · intro env t u₁ u₂ u₂' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr
      ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _),
       Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)),
         Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
         (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))⟩⟩⟩
  · intro u u' _ ih; exact ih
  · intro u u' _ ih; exact ih
  · intro args args' v _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro args v v' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans (Nat.succ_le_succ ih) (Nat.le_max_right _ _)⟩
  · intro r z z' u _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro r z u u' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩
  · intro t t' ts _ ih
    exact Nat.max_le.mpr ⟨Nat.le_trans ih (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  · intro t ts ts' _ ih
    exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩

mutual
/-- Lafont's (2004, Theorem 1) inductive integer weight `W_k(t)` at rank parameter `k`
(using `K := max k 1` inside `promote`). -/
def lafontWeightAt (k : Nat) : SLLTerm → Nat
  | .var _ => 0
  | .unitVal => 1
  | .letUnit t u => lafontWeightAt k t + lafontWeightAt k u + 1
  | .lam u => lafontWeightAt k u + 1
  | .app u v => lafontWeightAt k u + lafontWeightAt k v + 1
  | .pair u v => lafontWeightAt k u + lafontWeightAt k v + 1
  | .letPair t u => lafontWeightAt k t + lafontWeightAt k u + 1
  | .inl t => lafontWeightAt k t + 1
  | .inr t => lafontWeightAt k t + 1
  | .caseSum env t u₁ u₂ =>
      lafontWeightList k env + env.length + lafontWeightAt k t +
        lafontWeightAt k u₁ + lafontWeightAt k u₂ + 1
  | .tLam u => lafontWeightAt k u + 1
  | .tApp u => lafontWeightAt k u + 1
  | .promote args v =>
      let K := Nat.max k 1
      lafontWeightList k args + args.length + K * lafontWeightAt k v + 1
  | .letBang _ z u => lafontWeightAt k z + lafontWeightAt k u + 1

/-- Sum of `lafontWeightAt k` across a list of `SLLTerm`s. -/
def lafontWeightList (k : Nat) : List SLLTerm → Nat
  | [] => 0
  | t :: ts => lafontWeightAt k t + lafontWeightList k ts
end

/-- Self-contained Lafont weight `W(t) := W_{maxRank t}(t)`. -/
def lafontWeight (t : SLLTerm) : Nat :=
  lafontWeightAt (maxRank t) t

/-- Syntactic node count `termSize t` is linearly bounded by `3 * lafontWeightAt k t + 1`. -/
theorem termSize_le_lafontWeightAt (k : Nat) :
    (∀ t : SLLTerm, termSize t ≤ 3 * lafontWeightAt k t + 1) ∧
    (∀ ts : List SLLTerm, termSizeList ts ≤ 3 * lafontWeightList k ts + ts.length) := by
  have hK : 1 ≤ Nat.max k 1 := Nat.le_max_right k 1
  exact SLLTerm.inductWithList
    (fun _ => Nat.le_refl 1) (by simp [termSize, lafontWeightAt])
    (fun _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ _ _ _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (fun _ v _ _ => by
      simp only [termSize, lafontWeightAt]
      have h2 : lafontWeightAt k v ≤ Nat.max k 1 * lafontWeightAt k v :=
        Nat.le_trans (by omega) (Nat.mul_le_mul_right _ hK)
      omega)
    (fun _ _ _ _ _ => by simp only [termSize, lafontWeightAt]; omega)
    (Nat.zero_le 0)
    (fun _ _ _ _ => by simp only [termSizeList, lafontWeightList, List.length_cons]; omega)

/-- Monotonicity of `lafontWeightAt` in the rank parameter `k₁ ≤ k₂`. -/
theorem lafontWeightAt_mono {k₁ k₂ : Nat} (hk : k₁ ≤ k₂) :
    (∀ t : SLLTerm, lafontWeightAt k₁ t ≤ lafontWeightAt k₂ t) ∧
    (∀ ts : List SLLTerm, lafontWeightList k₁ ts ≤ lafontWeightList k₂ ts) := by
  have hK : Nat.max k₁ 1 ≤ Nat.max k₂ 1 :=
    Nat.max_le.mpr ⟨Nat.le_trans hk (Nat.le_max_left _ _), Nat.le_max_right _ _⟩
  exact SLLTerm.inductWithList
    (fun _ => Nat.le_refl 0) (Nat.le_refl 1)
    (fun _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ _ _ _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ _ => by simp only [lafontWeightAt]; omega)
    (fun _ v _ ihv => by
      simp only [lafontWeightAt]
      have h2 := Nat.mul_le_mul hK ihv
      omega)
    (fun _ _ _ _ _ => by simp only [lafontWeightAt]; omega)
    (Nat.le_refl 0)
    (fun _ _ _ _ => by simp only [lafontWeightList]; omega)

/-- Variable renaming leaves `lafontWeightAt k` invariant (`W_k(rename ρ t) = W_k(t)`). -/
theorem lafontWeightAt_rename (k : Nat) :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), lafontWeightAt k (rename ρ t) = lafontWeightAt k t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat),
      lafontWeightList k (renameList ρ ts) = lafontWeightList k ts) :=
  SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => by simp [rename, lafontWeightAt, iht ρ, ihu ρ])
    (fun _ ihu ρ => by simp [rename, lafontWeightAt, ihu _])
    (fun _ _ ihu ihv ρ => by simp [rename, lafontWeightAt, ihu ρ, ihv ρ])
    (fun _ _ ihu ihv ρ => by simp [rename, lafontWeightAt, ihu ρ, ihv ρ])
    (fun _ _ iht ihu ρ => by simp [rename, lafontWeightAt, iht ρ, ihu _])
    (fun _ iht ρ => by simp [rename, lafontWeightAt, iht ρ])
    (fun _ iht ρ => by simp [rename, lafontWeightAt, iht ρ])
    (fun _ _ _ _ ihe iht _ _ ρ => by simp [rename, lafontWeightAt, ihe ρ, iht ρ])
    (fun _ ihu ρ => by simp [rename, lafontWeightAt, ihu ρ])
    (fun _ ihu ρ => by simp [rename, lafontWeightAt, ihu ρ])
    (fun _ _ iha _ ρ => by simp [rename, lafontWeightAt, iha ρ])
    (fun _ _ _ ihz ihu ρ => by simp [rename, lafontWeightAt, ihz ρ, ihu _])
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => by simp [renameList, lafontWeightList, iht ρ, ihts ρ])

private theorem nat_pow_pos_of_pos {b : Nat} (hb : 1 ≤ b) : ∀ d : Nat, 1 ≤ b ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul (nat_pow_pos_of_pos hb d) hb

private theorem nat_pow_mono_exp {b : Nat} (hb : 1 ≤ b) {d₁ d₂ : Nat} (hd : d₁ ≤ d₂) :
    b ^ d₁ ≤ b ^ d₂ := by
  induction hd with
  | refl => exact Nat.le_refl _
  | @step m _ ih =>
      rw [Nat.pow_succ]
      simpa using Nat.mul_le_mul ih hb

/-- **Lafont's Exact Degree-`d` Polynomial Bound (`lafontWeightAt_le_exp_boxDepth`):**
For every `SLLTerm` `t` and parameter `k`, with `K := max k 1`,
`lafontWeightAt k t + 1 ≤ 2 * termSize t * K ^ (boxDepth t)`.
When `boxDepth t = d` is fixed, `lafontWeightAt k t` is bounded by `2 * |t| * K^d`! -/
theorem lafontWeightAt_le_exp_boxDepth (k : Nat) :
    let K := Nat.max k 1
    (∀ t : SLLTerm, lafontWeightAt k t + 1 ≤ 2 * termSize t * K ^ boxDepth t) ∧
    (∀ ts : List SLLTerm,
      lafontWeightList k ts + ts.length ≤ 2 * termSizeList ts * K ^ boxDepthList ts) := by
  intro K
  have hK : 1 ≤ K := Nat.le_max_right k 1
  have h1K (d : Nat) : 1 ≤ K ^ d := nat_pow_pos_of_pos hK d
  have hdist (a b p : Nat) : 2 * (a + b) * p = 2 * a * p + 2 * b * p := by
    rw [Nat.mul_add, Nat.add_mul]
  have hmaxL (a b : Nat) : a ≤ Nat.max a b := Nat.le_max_left a b
  have hmaxR (a b : Nat) : b ≤ Nat.max a b := Nat.le_max_right a b
  exact SLLTerm.inductWithList
    (fun _ => by simp [lafontWeightAt, termSize, boxDepth])
    (by simp [lafontWeightAt, termSize, boxDepth])
    (fun t u iht ihu => by
      have ht := Nat.le_trans iht (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth t) (boxDepth u))))
      have hu := Nat.le_trans ihu (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth t) (boxDepth u))))
      have hc := h1K (Nat.max (boxDepth t) (boxDepth u))
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun u ihu => by
      have hc := h1K (boxDepth u)
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun u v ihu ihv => by
      have hu := Nat.le_trans ihu (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth u) (boxDepth v))))
      have hv := Nat.le_trans ihv (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth u) (boxDepth v))))
      have hc := h1K (Nat.max (boxDepth u) (boxDepth v))
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun u v ihu ihv => by
      have hu := Nat.le_trans ihu (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth u) (boxDepth v))))
      have hv := Nat.le_trans ihv (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth u) (boxDepth v))))
      have hc := h1K (Nat.max (boxDepth u) (boxDepth v))
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun t u iht ihu => by
      have ht := Nat.le_trans iht (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth t) (boxDepth u))))
      have hu := Nat.le_trans ihu (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth t) (boxDepth u))))
      have hc := h1K (Nat.max (boxDepth t) (boxDepth u))
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun t iht => by
      have hc := h1K (boxDepth t)
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun t iht => by
      have hc := h1K (boxDepth t)
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun env t u₁ u₂ ihe iht ihu₁ ihu₂ => by
      let d := Nat.max (boxDepthList env)
        (Nat.max (boxDepth t) (Nat.max (boxDepth u₁) (boxDepth u₂)))
      have he : lafontWeightList k env + env.length ≤ 2 * termSizeList env * K ^ d :=
        Nat.le_trans ihe (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL _ _)))
      have ht : lafontWeightAt k t + 1 ≤ 2 * termSize t * K ^ d :=
        Nat.le_trans iht (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK
          (Nat.le_trans (hmaxL _ _) (hmaxR _ _))))
      have h1 : lafontWeightAt k u₁ + 1 ≤ 2 * termSize u₁ * K ^ d :=
        Nat.le_trans ihu₁ (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK
          (Nat.le_trans (hmaxL _ _) (Nat.le_trans (hmaxR _ _) (hmaxR _ _)))))
      have h2 : lafontWeightAt k u₂ + 1 ≤ 2 * termSize u₂ * K ^ d :=
        Nat.le_trans ihu₂ (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK
          (Nat.le_trans (hmaxR _ _) (Nat.le_trans (hmaxR _ _) (hmaxR _ _)))))
      have hc := h1K d
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]
      dsimp only [d] at he ht h1 h2 hc; omega)
    (fun u ihu => by
      have hc := h1K (boxDepth u)
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun u ihu => by
      have hc := h1K (boxDepth u)
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (fun args v iha ihv => by
      let d := Nat.max (boxDepthList args) (boxDepth v + 1)
      have ha : lafontWeightList k args + args.length ≤ 2 * termSizeList args * K ^ d :=
        Nat.le_trans iha (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL _ _)))
      have hv_mul : K * (lafontWeightAt k v + 1) ≤ 2 * termSize v * K ^ (boxDepth v + 1) := by
        have hm := Nat.mul_le_mul_right K ihv
        rw [Nat.mul_comm _ K] at hm
        rwa [Nat.mul_assoc (2 * termSize v), ← Nat.pow_succ] at hm
      have hv : K * (lafontWeightAt k v + 1) ≤ 2 * termSize v * K ^ d :=
        Nat.le_trans hv_mul (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR _ _)))
      have hc := h1K d
      rw [Nat.mul_add, Nat.mul_one] at hv
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]
      dsimp only [K, d] at ha hv hc ⊢; omega)
    (fun r z u ihz ihu => by
      have hz := Nat.le_trans ihz (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth z) (boxDepth u))))
      have hu := Nat.le_trans ihu (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth z) (boxDepth u))))
      have hc := h1K (Nat.max (boxDepth z) (boxDepth u))
      simp only [lafontWeightAt, termSize, boxDepth, hdist, Nat.mul_one]; omega)
    (by simp [lafontWeightList, termSizeList])
    (fun t ts iht ihts => by
      have ht := Nat.le_trans iht (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxL (boxDepth t) (boxDepthList ts))))
      have hts := Nat.le_trans ihts (Nat.mul_le_mul_left _ (nat_pow_mono_exp hK (hmaxR (boxDepth t) (boxDepthList ts))))
      simp only [lafontWeightList, termSizeList, boxDepthList, List.length_cons, hdist]; omega)

/-- Weighted finite sum `∑_{x < B} occ x · W_k(σ x)` indexed from `0` upward. -/
def substOccSum (k : Nat) (σ : Nat → SLLTerm) (occ : Nat → Nat) : Nat → Nat
  | 0 => 0
  | B + 1 =>
      occ 0 * lafontWeightAt k (σ 0) +
        substOccSum k (fun x => σ (x + 1)) (fun x => occ (x + 1)) B

private theorem substOccSum_add (k : Nat) :
    ∀ (B : Nat) (σ : Nat → SLLTerm) (occ₁ occ₂ : Nat → Nat),
      substOccSum k σ (fun x => occ₁ x + occ₂ x) B =
        substOccSum k σ occ₁ B + substOccSum k σ occ₂ B
  | 0, _, _, _ => rfl
  | B + 1, σ, occ₁, occ₂ => by
      simp only [substOccSum, Nat.add_mul, substOccSum_add k B]
      omega

private theorem substOccSum_congr_rename (k : Nat) :
    ∀ (B b : Nat) (σ : Nat → SLLTerm) (occ : Nat → Nat),
      substOccSum k (fun x => rename (· + b) (σ x)) occ B = substOccSum k σ occ B
  | 0, _, _, _ => rfl
  | B + 1, b, σ, occ => by
      simp [substOccSum, lafontWeightAt_rename k |>.1, substOccSum_congr_rename k B b]

private theorem substOccSum_lift (k : Nat) :
    ∀ (b B : Nat) (σ : Nat → SLLTerm) (occ : Nat → Nat),
      substOccSum k (liftSubst b σ) occ (b + B) =
        substOccSum k σ (fun x => occ (x + b)) B
  | 0, B, σ, occ => by
      have h1 : ∀ (n : Nat) (σ₁ σ₂ : Nat → SLLTerm) (o₁ o₂ : Nat → Nat),
          (∀ x, lafontWeightAt k (σ₁ x) = lafontWeightAt k (σ₂ x)) →
          (∀ x, o₁ x = o₂ x) →
          substOccSum k σ₁ o₁ n = substOccSum k σ₂ o₂ n := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ih =>
            intro σ₁ σ₂ o₁ o₂ hs ho
            simp only [substOccSum, hs 0, ho 0]
            exact congrArg (o₂ 0 * lafontWeightAt k (σ₂ 0) + ·)
              (ih _ _ _ _ (fun x => hs (x + 1)) (fun x => ho (x + 1)))
      simpa only [Nat.zero_add] using h1 B (liftSubst 0 σ) σ occ (fun x => occ (x + 0))
        (fun x => by simp [liftSubst, lafontWeightAt_rename k |>.1])
        (fun x => by simp)
  | b + 1, B, σ, occ => by
      rw [Nat.succ_add, substOccSum]
      have h0 : lafontWeightAt k (liftSubst (b + 1) σ 0) = 0 := rfl
      have hsh : ∀ n (σ₁ σ₂ : Nat → SLLTerm) (o : Nat → Nat),
          (∀ x, lafontWeightAt k (σ₁ x) = lafontWeightAt k (σ₂ x)) →
          substOccSum k σ₁ o n = substOccSum k σ₂ o n := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ih =>
            intro σ₁ σ₂ o hs
            simp only [substOccSum, hs 0]
            exact congrArg (o 0 * lafontWeightAt k (σ₂ 0) + ·) (ih _ _ _ fun x => hs (x + 1))
      have hstep : substOccSum k (fun x => liftSubst (b + 1) σ (x + 1)) (fun x => occ (x + 1)) (b + B) =
          substOccSum k (liftSubst b σ) (fun x => occ (x + 1)) (b + B) := by
        apply hsh
        intro x
        simp only [liftSubst]
        by_cases hx : x < b
        · have hx' : x + 1 < b + 1 := by omega
          simp [hx, hx', lafontWeightAt]
        · have hx' : ¬ x + 1 < b + 1 := by omega
          have hsub : x + 1 - (b + 1) = x - b := by omega
          simp [hx, hx', hsub, lafontWeightAt_rename k |>.1]
      rw [h0, Nat.mul_zero, Nat.zero_add, hstep, substOccSum_lift k b B]
      have ho : ∀ n (s : Nat → SLLTerm) (o₁ o₂ : Nat → Nat),
          (∀ x, o₁ x = o₂ x) → substOccSum k s o₁ n = substOccSum k s o₂ n := by
        intro n; induction n with
        | zero => intros; rfl
        | succ m ih =>
            intro s o₁ o₂ ho
            simp only [substOccSum, ho 0]
            exact congrArg _ (ih _ _ _ fun x => ho (x + 1))
      exact ho B σ _ _ fun x => congrArg occ (by omega)

private theorem le_substOccSum_single (k : Nat) :
    ∀ (B y : Nat) (σ : Nat → SLLTerm), y < B →
      lafontWeightAt k (σ y) ≤ substOccSum k σ (fun x => if x == y then 1 else 0) B := by
  intro B; induction B with
  | zero => intro _ _ hy; exact False.elim (Nat.not_lt_zero _ hy)
  | succ B ih =>
      intro y σ hy
      cases y with
      | zero =>
          change lafontWeightAt k (σ 0) ≤ 1 * lafontWeightAt k (σ 0) +
            substOccSum k (fun x => σ (x + 1)) (fun x => if x + 1 == 0 then 1 else 0) B
          omega
      | succ y =>
          rw [substOccSum]
          have h := ih y (fun x => σ (x + 1)) (Nat.lt_of_succ_lt_succ hy)
          have heq : (fun x : Nat => if x + 1 == y + 1 then 1 else 0) =
              (fun x : Nat => if x == y then 1 else 0) := by
            funext x
            have hb : (x + 1 == y + 1) = (x == y) := by
              cases Nat.decEq x y with
              | isTrue h => subst h; simp only [BEq.beq, decide_eq_true rfl]
              | isFalse h =>
                  have h' : x + 1 ≠ y + 1 := fun e => h (Nat.succ.inj e)
                  simp only [BEq.beq, decide_eq_false h, decide_eq_false h']
            rw [hb]
          rw [heq]; omega

/-- **Master Substitution Weight Inequality (`lafontWeightAt_subst_le`):**
For any parallel substitution `σ` whose entries at `x ≥ B` have `lafontWeightAt k (σ x) = 0`
(e.g. shifted variables), `W_k(subst σ t) ≤ W_k(t) + ∑_{x < B} occCount x t · W_k(σ x)`. -/
theorem lafontWeightAt_subst_le (k : Nat) :
    (∀ (t : SLLTerm) (B : Nat) (σ : Nat → SLLTerm),
      (∀ x, B ≤ x → lafontWeightAt k (σ x) = 0) →
      lafontWeightAt k (subst σ t) ≤
        lafontWeightAt k t + substOccSum k σ (fun x => occCount x t) B) ∧
    (∀ (ts : List SLLTerm) (B : Nat) (σ : Nat → SLLTerm),
      (∀ x, B ≤ x → lafontWeightAt k (σ x) = 0) →
      lafontWeightList k (substList σ ts) ≤
        lafontWeightList k ts + substOccSum k σ (fun x => occCountList x ts) B) := by
  have hLiftZero (b B : Nat) {σ : Nat → SLLTerm}
      (h0 : ∀ x, B ≤ x → lafontWeightAt k (σ x) = 0) (x : Nat) (hx : b + B ≤ x) :
      lafontWeightAt k (liftSubst b σ x) = 0 := by
    simp only [liftSubst]
    split
    · omega
    · rw [lafontWeightAt_rename k |>.1]; exact h0 (x - b) (by omega)
  exact SLLTerm.inductWithList
    (fun y B σ h0 => by
      simp only [subst, lafontWeightAt, Nat.zero_add, occCount]
      by_cases hy : y < B
      · exact le_substOccSum_single k B y σ hy
      · rw [h0 y (by omega)]; exact Nat.zero_le _)
    (fun _ _ _ => by simp [subst, lafontWeightAt])
    (fun t u iht ihu B σ h0 => by
      have ht := iht B σ h0; have hu := ihu B σ h0
      simp only [subst, lafontWeightAt, occCount, substOccSum_add]; omega)
    (fun u ihu B σ h0 => by
      have hu := ihu (1 + B) (liftSubst 1 σ) (hLiftZero 1 B h0)
      rw [substOccSum_lift k 1 B] at hu
      simp only [subst, lafontWeightAt, occCount]; omega)
    (fun u v ihu ihv B σ h0 => by
      have hu := ihu B σ h0; have hv := ihv B σ h0
      simp only [subst, lafontWeightAt, occCount, substOccSum_add]; omega)
    (fun u v ihu ihv B σ h0 => by
      have hu := ihu B σ h0; have hv := ihv B σ h0
      simp only [subst, lafontWeightAt, occCount, substOccSum_add]; omega)
    (fun t u iht ihu B σ h0 => by
      have ht := iht B σ h0
      have hu := ihu (2 + B) (liftSubst 2 σ) (hLiftZero 2 B h0)
      rw [substOccSum_lift k 2 B] at hu
      simp only [subst, lafontWeightAt, occCount, substOccSum_add]; omega)
    (fun t iht B σ h0 => by have ht := iht B σ h0; simp only [subst, lafontWeightAt, occCount]; omega)
    (fun t iht B σ h0 => by have ht := iht B σ h0; simp only [subst, lafontWeightAt, occCount]; omega)
    (fun env t u₁ u₂ ihe iht _ _ B σ h0 => by
      have he := ihe B σ h0; have ht := iht B σ h0
      simp only [subst, lafontWeightAt, substList_length, occCount, substOccSum_add]; omega)
    (fun u ihu B σ h0 => by have hu := ihu B σ h0; simp only [subst, lafontWeightAt, occCount]; omega)
    (fun u ihu B σ h0 => by have hu := ihu B σ h0; simp only [subst, lafontWeightAt, occCount]; omega)
    (fun args v iha _ B σ h0 => by
      have ha := iha B σ h0
      simp only [subst, lafontWeightAt, substList_length, occCount]; omega)
    (fun r z u ihz ihu B σ h0 => by
      have hz := ihz B σ h0
      have hu := ihu (r + B) (liftSubst r σ) (hLiftZero r B h0)
      rw [substOccSum_lift k r B] at hu
      simp only [subst, lafontWeightAt, occCount, substOccSum_add]; omega)
    (fun _ _ _ => by simp [substList, lafontWeightList])
    (fun t ts iht ihts B σ h0 => by
      have ht := iht B σ h0; have hts := ihts B σ h0
      simp only [substList, lafontWeightList, occCountList, substOccSum_add]; omega)

private theorem substOccSum_env_le (k : Nat) :
    ∀ (env : List SLLTerm) (occ : Nat → Nat),
      (∀ i < env.length, occ i ≤ 1) →
      substOccSum k (fun i => (env[i]?).getD (.var 0)) occ env.length ≤ lafontWeightList k env
  | [], _, _ => Nat.zero_le 0
  | e :: es, occ, hocc => by
      simp only [List.length_cons, substOccSum, List.getElem?_cons_zero, Option.getD_some,
        lafontWeightList]
      have h0 : occ 0 * lafontWeightAt k e ≤ lafontWeightAt k e := by
        have := hocc 0 (Nat.zero_lt_succ _)
        have hm := Nat.mul_le_mul_right (lafontWeightAt k e) this
        simpa using hm
      have ih := substOccSum_env_le k es (fun x => occ (x + 1)) fun i hi =>
        hocc (i + 1) (Nat.succ_lt_succ hi)
      have hsh : substOccSum k (fun x => ((e :: es)[x + 1]?).getD (.var 0)) (fun x => occ (x + 1)) es.length =
          substOccSum k (fun i => (es[i]?).getD (.var 0)) (fun x => occ (x + 1)) es.length := rfl
      rw [hsh]
      omega

private theorem substOccSum_const_le (k W : Nat) :
    ∀ (r : Nat) (σ : Nat → SLLTerm) (occ : Nat → Nat),
      (∀ j < r, lafontWeightAt k (σ j) ≤ W) →
      (∀ j < r, occ j ≤ 1) →
      substOccSum k σ occ r ≤ r * W
  | 0, _, _, _, _ => by simp [substOccSum]
  | r + 1, σ, occ, hw, ho => by
      rw [substOccSum, Nat.add_mul, Nat.one_mul]
      have h0 : occ 0 * lafontWeightAt k (σ 0) ≤ W :=
        Nat.le_trans (Nat.mul_le_mul_right _ (ho 0 (Nat.zero_lt_succ _)))
          (by simpa using hw 0 (Nat.zero_lt_succ _))
      have ih := substOccSum_const_le k W r (fun x => σ (x + 1)) (fun x => occ (x + 1))
        (fun j hj => hw (j + 1) (Nat.succ_lt_succ hj))
        (fun j hj => ho (j + 1) (Nat.succ_lt_succ hj))
      omega

private theorem wrapLetBangs_weightAt (k r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (core : SLLTerm),
      lafontWeightAt k (wrapLetBangs r depth args core) =
        lafontWeightList k args + args.length + lafontWeightAt k core
  | _, [], core => by simp [wrapLetBangs, lafontWeightList]
  | depth, s :: rest, core => by
      simp only [wrapLetBangs, lafontWeightAt, lafontWeightAt_rename k |>.1,
        wrapLetBangs_weightAt k r (depth + 1) rest core, lafontWeightList, List.length_cons]
      omega

mutual
/-- Count of `letBang` multiplexing nodes in an `SLLTerm`. -/
def bangCount : SLLTerm → Nat
  | .var _ | .unitVal => 0
  | .letUnit t u | .app t u | .pair t u | .letPair t u => bangCount t + bangCount u
  | .lam u | .inl u | .inr u | .tLam u | .tApp u => bangCount u
  | .caseSum env t u₁ u₂ => bangCountList env + bangCount t + bangCount u₁ + bangCount u₂
  | .promote args v => bangCountList args + bangCount v
  | .letBang _ z u => 1 + bangCount z + bangCount u

/-- Sum of `bangCount` across a list of `SLLTerm`s. -/
def bangCountList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => bangCount t + bangCountList ts
end

mutual
/-- Commuting-conversion score counting `letBang` nodes nested inside `.app` and `.letPair`
scrutinees, strictly decreasing on every `commBangApp` and `commBangPair` step. -/
def commScore : SLLTerm → Nat
  | .var _ | .unitVal => 0
  | .letUnit t u | .pair t u => commScore t + commScore u
  | .lam u | .inl u | .inr u | .tLam u | .tApp u => commScore u
  | .app u v => commScore u + commScore v + bangCount u
  | .letPair t u => commScore t + commScore u + bangCount t
  | .caseSum env t u₁ u₂ => commScoreList env + commScore t + commScore u₁ + commScore u₂
  | .promote args v => commScoreList args + commScore v
  | .letBang _ z u => commScore z + commScore u

/-- Sum of `commScore` across a list of `SLLTerm`s. -/
def commScoreList : List SLLTerm → Nat
  | [] => 0
  | t :: ts => commScore t + commScoreList ts
end

private theorem bangCount_rename_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), bangCount (rename ρ t) = bangCount t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat), bangCountList (renameList ρ ts) = bangCountList ts) :=
  SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => by simp [rename, bangCount, iht ρ, ihu ρ])
    (fun _ ihu ρ => by simp [rename, bangCount, ihu _])
    (fun _ _ ihu ihv ρ => by simp [rename, bangCount, ihu ρ, ihv ρ])
    (fun _ _ ihu ihv ρ => by simp [rename, bangCount, ihu ρ, ihv ρ])
    (fun _ _ iht ihu ρ => by simp [rename, bangCount, iht ρ, ihu _])
    (fun _ iht ρ => by simp [rename, bangCount, iht ρ])
    (fun _ iht ρ => by simp [rename, bangCount, iht ρ])
    (fun _ _ _ _ ihe iht _ _ ρ => by simp [rename, bangCount, ihe ρ, iht ρ])
    (fun _ ihu ρ => by simp [rename, bangCount, ihu ρ])
    (fun _ ihu ρ => by simp [rename, bangCount, ihu ρ])
    (fun _ _ iha _ ρ => by simp [rename, bangCount, iha ρ])
    (fun _ _ _ ihz ihu ρ => by simp [rename, bangCount, ihz ρ, ihu _])
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => by simp [renameList, bangCountList, iht ρ, ihts ρ])

private theorem commScore_rename_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat), commScore (rename ρ t) = commScore t) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat), commScoreList (renameList ρ ts) = commScoreList ts) :=
  SLLTerm.inductWithList
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ iht ihu ρ => by simp [rename, commScore, iht ρ, ihu ρ])
    (fun _ ihu ρ => by simp [rename, commScore, ihu _])
    (fun _ _ ihu ihv ρ => by simp [rename, commScore, ihu ρ, ihv ρ, bangCount_rename_all.1])
    (fun _ _ ihu ihv ρ => by simp [rename, commScore, ihu ρ, ihv ρ])
    (fun _ _ iht ihu ρ => by simp [rename, commScore, iht ρ, ihu _, bangCount_rename_all.1])
    (fun _ iht ρ => by simp [rename, commScore, iht ρ])
    (fun _ iht ρ => by simp [rename, commScore, iht ρ])
    (fun _ _ _ _ ihe iht _ _ ρ => by simp [rename, commScore, ihe ρ, iht ρ])
    (fun _ ihu ρ => by simp [rename, commScore, ihu ρ])
    (fun _ ihu ρ => by simp [rename, commScore, ihu ρ])
    (fun _ _ iha _ ρ => by simp [rename, commScore, iha ρ])
    (fun _ _ _ ihz ihu ρ => by simp [rename, commScore, ihz ρ, ihu _])
    (fun _ => rfl)
    (fun _ _ iht ihts ρ => by simp [renameList, commScoreList, iht ρ, ihts ρ])

private theorem bangCount_le_termSize :
    (∀ t : SLLTerm, bangCount t ≤ termSize t) ∧
    (∀ ts : List SLLTerm, bangCountList ts ≤ termSizeList ts) :=
  SLLTerm.inductWithList
    (fun _ => Nat.zero_le _) (Nat.zero_le _)
    (fun _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (fun _ _ _ _ _ => by simp only [bangCount, termSize]; omega)
    (Nat.zero_le _)
    (fun _ _ _ _ => by simp only [bangCountList, termSizeList]; omega)

private theorem sq_add_le (a b : Nat) : a * a + b * b ≤ (a + b) * (a + b) := by
  rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega

private theorem sq_add_one_le (a b : Nat) : a * a + b * b + a ≤ (a + b + 1) * (a + b + 1) := by
  have h1 := sq_add_le a b
  have h2 : (a + b + 1) * (a + b + 1) = (a + b) * (a + b) + 2 * (a + b) + 1 := by
    rw [Nat.add_mul, Nat.mul_add (a + b)]; omega
  omega

private theorem sq_succ_le (a : Nat) : a * a ≤ (a + 1) * (a + 1) :=
  Nat.mul_le_mul (Nat.le_succ a) (Nat.le_succ a)

private theorem commScore_le_termSize_sq :
    (∀ t : SLLTerm, commScore t ≤ termSize t * termSize t) ∧
    (∀ ts : List SLLTerm, commScoreList ts ≤ termSizeList ts * termSizeList ts) :=
  SLLTerm.inductWithList
    (fun _ => Nat.zero_le _) (Nat.zero_le _)
    (fun t u iht ihu => by simp only [commScore, termSize]; have := sq_add_one_le (termSize t) (termSize u); omega)
    (fun u ihu => by simp only [commScore, termSize]; have := sq_succ_le (termSize u); omega)
    (fun u v ihu ihv => by
      simp only [commScore, termSize]
      have := bangCount_le_termSize.1 u; have := sq_add_one_le (termSize u) (termSize v); omega)
    (fun u v ihu ihv => by simp only [commScore, termSize]; have := sq_add_one_le (termSize u) (termSize v); omega)
    (fun s u ihs ihu => by
      simp only [commScore, termSize]
      have := bangCount_le_termSize.1 s; have := sq_add_one_le (termSize s) (termSize u); omega)
    (fun t iht => by simp only [commScore, termSize]; have := sq_succ_le (termSize t); omega)
    (fun t iht => by simp only [commScore, termSize]; have := sq_succ_le (termSize t); omega)
    (fun env t u₁ u₂ ihe iht ih1 ih2 => by
      simp only [commScore, termSize]
      have := sq_add_le (termSizeList env) (termSize t)
      have := sq_add_le (termSize u₁) (termSize u₂)
      have := sq_add_le (termSizeList env + termSize t) (termSize u₁ + termSize u₂)
      have : (termSizeList env + termSize t + (termSize u₁ + termSize u₂)) *
          (termSizeList env + termSize t + (termSize u₁ + termSize u₂)) ≤
          (termSizeList env + termSize t + termSize u₁ + termSize u₂ + 1) *
          (termSizeList env + termSize t + termSize u₁ + termSize u₂ + 1) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega)
    (fun u ihu => by simp only [commScore, termSize]; have := sq_succ_le (termSize u); omega)
    (fun u ihu => by simp only [commScore, termSize]; have := sq_succ_le (termSize u); omega)
    (fun args v iha ihv => by
      simp only [commScore, termSize]; have := sq_add_one_le (termSizeList args) (termSize v); omega)
    (fun _ z u ihz ihu => by simp only [commScore, termSize]; have := sq_add_one_le (termSize z) (termSize u); omega)
    (Nat.zero_le _)
    (fun t ts iht ihts => by
      simp only [commScoreList, termSizeList]; have := sq_add_le (termSize t) (termSizeList ts); omega)

/-- Polynomial termination potential combining Lafont's weight `lafontWeight t` with
`commScore t`, strictly decreasing on every `SLLStep` (both β-contractions and
`commBangApp`/`commBangPair` commuting conversions). -/
def sllPotential (t : SLLTerm) : Nat :=
  lafontWeight t * ((3 * lafontWeight t + 1) * (3 * lafontWeight t + 1) + 1) + commScore t

/-- Cubic upper bound `sllPotential t ≤ (3 * lafontWeight t + 2) ^ 3`. -/
theorem sllPotential_le_cube (t : SLLTerm) :
    sllPotential t ≤ (3 * lafontWeight t + 2) ^ 3 := by
  let W := lafontWeight t
  have hsz : termSize t ≤ 3 * W + 1 := (termSize_le_lafontWeightAt (maxRank t)).1 t
  have hcs : commScore t ≤ (3 * W + 1) * (3 * W + 1) :=
    Nat.le_trans (commScore_le_termSize_sq.1 t) (Nat.mul_le_mul hsz hsz)
  have h1 : (3 * W + 1) * (3 * W + 1) + 1 ≤ (3 * W + 2) * (3 * W + 2) := by
    have hsq := sq_add_one_le (3 * W + 1) 0
    simp only [Nat.add_zero, Nat.mul_zero] at hsq
    rw [show 3 * W + 2 = 3 * W + 1 + 1 by omega]; omega
  have h2 : (W + 1) * ((3 * W + 1) * (3 * W + 1) + 1) ≤ (3 * W + 2) * ((3 * W + 2) * (3 * W + 2)) :=
    Nat.mul_le_mul (by omega) h1
  have h3 : (3 * W + 2) ^ 3 = (3 * W + 2) * ((3 * W + 2) * (3 * W + 2)) := by
    simp [Nat.pow_succ, Nat.pow_zero, Nat.mul_assoc]
  unfold sllPotential
  rw [Nat.add_mul, Nat.one_mul] at h2
  dsimp only [W] at h2 h3 hcs
  omega

/-- **Lafont's Weight-and-Commuting Decrease at Rank `k` (`sllStep_weightAt_decr`):**
Whenever `maxRank t ≤ k`, every `SLLStep t t'` either strictly decreases `lafontWeightAt k`
(all β-contractions) or preserves both `lafontWeightAt k` and `bangCount` while strictly
decreasing `commScore` (`commBangApp` and `commBangPair`). -/
theorem sllStep_weightAt_decr (k : Nat) :
    (∀ {t t'}, SLLStep t t' → maxRank t ≤ k →
      lafontWeightAt k t' < lafontWeightAt k t ∨
        (lafontWeightAt k t' = lafontWeightAt k t ∧ bangCount t' = bangCount t ∧
          commScore t' < commScore t)) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → maxRankList ts ≤ k →
      lafontWeightList k ts' < lafontWeightList k ts ∨
        (lafontWeightList k ts' = lafontWeightList k ts ∧ bangCountList ts' = bangCountList ts ∧
          commScoreList ts' < commScoreList ts)) := by
  have hK : 1 ≤ Nat.max k 1 := Nat.le_max_right k 1
  apply SLLStep.inductWithList
  · intro u _; left; simp [lafontWeightAt]; omega
  · intro u v h0 _
    left
    have hsub := (lafontWeightAt_subst_le k).1 u 1
      (fun x => match x with | 0 => v | n + 1 => .var n)
      (fun x hx => by cases x with | zero => omega | succ _ => rfl)
    change lafontWeightAt k (subst1 v u) ≤ _ at hsub
    simp only [substOccSum, lafontWeightAt, Nat.add_zero] at hsub ⊢
    have hm : occCount 0 u * lafontWeightAt k v ≤ lafontWeightAt k v := by
      have := Nat.mul_le_mul_right (lafontWeightAt k v) h0; simpa using this
    omega
  · intro v₁ v₂ u h0 h1 _
    left
    have hsub := (lafontWeightAt_subst_le k).1 u 2
      (fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n)
      (fun x hx => by
        cases x with
        | zero => omega
        | succ y => cases y with | zero => omega | succ _ => rfl)
    change lafontWeightAt k (subst2 v₁ v₂ u) ≤ _ at hsub
    rw [show (2 : Nat) = 1 + 1 from rfl, substOccSum, substOccSum] at hsub
    simp only [substOccSum, lafontWeightAt, Nat.zero_add, Nat.add_zero] at hsub ⊢
    have hm0 : occCount 0 u * lafontWeightAt k v₁ ≤ lafontWeightAt k v₁ := by
      have := Nat.mul_le_mul_right (lafontWeightAt k v₁) h0; simpa using this
    have hm1 : occCount 1 u * lafontWeightAt k v₂ ≤ lafontWeightAt k v₂ := by
      have := Nat.mul_le_mul_right (lafontWeightAt k v₂) h1; simpa using this
    omega
  · intro env v u₁ u₂ h0 he _ _
    left
    have hsub := (lafontWeightAt_subst_le k).1 u₁ (env.length + 1) (caseSubstMap v env)
      (fun x hx => by
        cases x with
        | zero => omega
        | succ i =>
            have hi : env.length ≤ i := by omega
            simp [caseSubstMap, List.getElem?_eq_none hi, lafontWeightAt])
    rw [substOccSum] at hsub
    have hm0 : occCount 0 u₁ * lafontWeightAt k v ≤ lafontWeightAt k v := by
      have := Nat.mul_le_mul_right (lafontWeightAt k v) h0; simpa using this
    have hme := substOccSum_env_le k env (fun x => occCount (x + 1) u₁) he
    simp only [caseSubstMap, lafontWeightAt] at hsub ⊢
    unfold substCase; omega
  · intro env v u₁ u₂ h0 he _ _
    left
    have hsub := (lafontWeightAt_subst_le k).1 u₂ (env.length + 1) (caseSubstMap v env)
      (fun x hx => by
        cases x with
        | zero => omega
        | succ i =>
            have hi : env.length ≤ i := by omega
            simp [caseSubstMap, List.getElem?_eq_none hi, lafontWeightAt])
    rw [substOccSum] at hsub
    have hm0 : occCount 0 u₂ * lafontWeightAt k v ≤ lafontWeightAt k v := by
      have := Nat.mul_le_mul_right (lafontWeightAt k v) h0; simpa using this
    have hme := substOccSum_env_le k env (fun x => occCount (x + 1) u₂) he
    simp only [caseSubstMap, lafontWeightAt] at hsub ⊢
    unfold substCase; omega
  · intro u _; left; simp [lafontWeightAt]; omega
  · intro r args v u hr _ hrank
    left
    have hr_le_k : r ≤ k := Nat.le_trans (Nat.le_max_left _ _) hrank
    have hr_le_K : r ≤ Nat.max k 1 := Nat.le_trans hr_le_k (Nat.le_max_left k 1)
    have hsub := (lafontWeightAt_subst_le k).1 u r (bangSubstMap r args.length v)
      (fun x hx => by
        have hnot : ¬ x < r := by omega
        simp [bangSubstMap, hnot, lafontWeightAt])
    have hsum := substOccSum_const_le k (lafontWeightAt k v) r
      (bangSubstMap r args.length v) (fun x => occCount x u)
      (fun j hj => by simp [bangSubstMap, hj, lafontWeightAt_rename k |>.1]) hr
    have hlen_K : args.length ≤ Nat.max k 1 * args.length :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_right args.length hK)
    have hv_K : r * lafontWeightAt k v ≤ Nat.max k 1 * lafontWeightAt k v :=
      Nat.mul_le_mul_right (lafontWeightAt k v) hr_le_K
    simp only [reduceBang, wrapLetBangs_weightAt, lafontWeightAt]
    omega
  · intro r z u v _
    right
    refine ⟨by simp [lafontWeightAt, lafontWeightAt_rename k |>.1]; omega,
      by simp [bangCount, bangCount_rename_all.1]; omega,
      by simp [commScore, commScore_rename_all.1, bangCount]; omega⟩
  · intro r z u w _
    right
    refine ⟨by simp [lafontWeightAt, lafontWeightAt_rename k |>.1]; omega,
      by simp [bangCount, bangCount_rename_all.1]; omega,
      by simp [commScore, commScore_rename_all.1, bangCount]; omega⟩
  · intro t t' u _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih hm).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u u' v _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u v v' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u u' v _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u v v' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t t' u _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t t' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih hm).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t t' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih hm).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro env env' t u₁ u₂ hs ih hm; simp only [lafontWeightAt, hs.length_eq, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro env t t' u₁ u₂ _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hm)).imp
      (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro env t u₁ u₁' u₂ _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hm)))).imp
      (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro env t u₁ u₂ u₂' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hm)))).imp
      (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih hm).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih hm).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro args args' v hs ih hm; simp only [lafontWeightAt, hs.length_eq, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro args v v' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp
      (fun h => by have := Nat.mul_lt_mul_of_pos_left h hK; omega)
      (fun ⟨a, b, c⟩ => ⟨by rw [a], by omega, by omega⟩)
  · intro r z z' u _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)) hm)).imp
      (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro r z u u' _ ih hm; simp only [lafontWeightAt, bangCount, commScore]
    exact (ih (Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)) hm)).imp
      (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t t' ts _ ih hm; simp only [lafontWeightList, bangCountList, commScoreList]
    exact (ih (Nat.le_trans (Nat.le_max_left _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)
  · intro t ts ts' _ ih hm; simp only [lafontWeightList, bangCountList, commScoreList]
    exact (ih (Nat.le_trans (Nat.le_max_right _ _) hm)).imp (by omega) (fun ⟨a, b, c⟩ => ⟨by omega, by omega, by omega⟩)

/-- Every single `SLLStep t t'` preserves or lowers `lafontWeight`. -/
theorem sllStep_weight_le {t t' : SLLTerm} (hs : SLLStep t t') :
    lafontWeight t' ≤ lafontWeight t := by
  have hr : maxRank t' ≤ maxRank t := sllStep_maxRank_le.1 hs
  have hm : lafontWeightAt (maxRank t') t' ≤ lafontWeightAt (maxRank t) t' :=
    (lafontWeightAt_mono hr).1 t'
  rcases (sllStep_weightAt_decr (maxRank t)).1 hs (Nat.le_refl _) with hlt | ⟨heq, _, _⟩
  · unfold lafontWeight; omega
  · unfold lafontWeight; omega

/-- **Unconditional Potential Decrease (`sllStep_potential_lt`):** Every single `SLLStep t t'`
strictly decreases `sllPotential` (`sllPotential t' < sllPotential t`). -/
theorem sllStep_potential_lt {t t' : SLLTerm} (hs : SLLStep t t') :
    sllPotential t' < sllPotential t := by
  have hr : maxRank t' ≤ maxRank t := sllStep_maxRank_le.1 hs
  have hm : lafontWeightAt (maxRank t') t' ≤ lafontWeightAt (maxRank t) t' :=
    (lafontWeightAt_mono hr).1 t'
  have hlt_of_w : lafontWeight t' < lafontWeight t → sllPotential t' < sllPotential t := by
    intro hlt
    let W := lafontWeight t
    let W' := lafontWeight t'
    have hsz' : termSize t' ≤ 3 * W' + 1 := (termSize_le_lafontWeightAt (maxRank t')).1 t'
    have hcs' : commScore t' ≤ (3 * W' + 1) * (3 * W' + 1) :=
      Nat.le_trans (commScore_le_termSize_sq.1 t') (Nat.mul_le_mul hsz' hsz')
    have hB : (3 * W' + 1) * (3 * W' + 1) ≤ (3 * W + 1) * (3 * W + 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hmul : (W' + 1) * ((3 * W + 1) * (3 * W + 1) + 1) ≤
        W * ((3 * W + 1) * (3 * W + 1) + 1) := Nat.mul_le_mul_right _ hlt
    have hmul' : W' * ((3 * W' + 1) * (3 * W' + 1) + 1) ≤
        W' * ((3 * W + 1) * (3 * W + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
    unfold sllPotential
    rw [Nat.add_mul, Nat.one_mul] at hmul
    dsimp only [W, W'] at hcs' hB hmul hmul'
    omega
  rcases (sllStep_weightAt_decr (maxRank t)).1 hs (Nat.le_refl _) with hlt | ⟨heq, _, hcs⟩
  · exact hlt_of_w (by unfold lafontWeight; omega)
  · by_cases hstrict : lafontWeight t' < lafontWeight t
    · exact hlt_of_w hstrict
    · have hw_eq : lafontWeight t' = lafontWeight t := by unfold lafontWeight at hstrict ⊢; omega
      unfold sllPotential; rw [hw_eq]; omega

/-- **Strong Normalization Bound (`sll_strong_normalization_bound`):** Every reduction sequence
`SLLSteps t n t'` from `t` has length `n ≤ sllPotential t`, non-increasing Lafont weight
`lafontWeight t' ≤ lafontWeight t`, and intermediate syntactic size
`termSize t' ≤ 3 * lafontWeight t + 1`. -/
theorem sll_strong_normalization_bound {t t' : SLLTerm} {n : Nat}
    (hs : SLLSteps t n t') :
    n ≤ sllPotential t ∧ lafontWeight t' ≤ lafontWeight t ∧
      termSize t' ≤ 3 * lafontWeight t + 1 := by
  suffices h : sllPotential t' + n ≤ sllPotential t ∧ lafontWeight t' ≤ lafontWeight t by
    refine ⟨by omega, h.2, ?_⟩
    have hsz := (termSize_le_lafontWeightAt (maxRank t')).1 t'
    unfold lafontWeight at h ⊢
    omega
  induction hs with
  | refl _ => exact ⟨by simp, Nat.le_refl _⟩
  | step h1 _ ih =>
      have hlt := sllStep_potential_lt h1
      have hwl := sllStep_weight_le h1
      exact ⟨by omega, Nat.le_trans ih.2 hwl⟩

/-- Check `(∀ i < n, f i ≤ 1)` as a computable `Bool`. -/
def allOccLeOne : Nat → (Nat → Nat) → Bool
  | 0, _ => true
  | n + 1, f => decide (f 0 ≤ 1) && allOccLeOne n (fun i => f (i + 1))

private theorem allOccLeOne_iff : ∀ (n : Nat) (f : Nat → Nat),
    allOccLeOne n f = true ↔ ∀ i < n, f i ≤ 1
  | 0, _ => ⟨fun _ _ hi => by omega, fun _ => rfl⟩
  | n + 1, f => by
      simp only [allOccLeOne, Bool.and_eq_true, decide_eq_true_eq, allOccLeOne_iff n]
      constructor
      · rintro ⟨h0, hn⟩ i hi
        cases i with
        | zero => exact h0
        | succ j => exact hn j (by omega)
      · intro h
        exact ⟨h 0 (Nat.zero_lt_succ _), fun j hj => h (j + 1) (Nat.succ_lt_succ hj)⟩

/-- Attempt a root-level β-contraction on `t`, returning `none` if the root of `t` is not an
active soft-linear redex. -/
def contractRoot? : SLLTerm → Option SLLTerm
  | .letUnit .unitVal u => some u
  | .app (.lam u) v => if occCount 0 u ≤ 1 then some (subst1 v u) else none
  | .letPair (.pair v₁ v₂) u =>
      if occCount 0 u ≤ 1 && occCount 1 u ≤ 1 then some (subst2 v₁ v₂ u) else none
  | .caseSum env (.inl v) u₁ _ =>
      if occCount 0 u₁ ≤ 1 && allOccLeOne env.length (fun i => occCount (i + 1) u₁) &&
          closedAt (env.length + 1) u₁ then
        some (substCase v env u₁)
      else none
  | .caseSum env (.inr v) _ u₂ =>
      if occCount 0 u₂ ≤ 1 && allOccLeOne env.length (fun i => occCount (i + 1) u₂) &&
          closedAt (env.length + 1) u₂ then
        some (substCase v env u₂)
      else none
  | .tApp (.tLam u) => some u
  | .letBang r (.promote args v) u =>
      if allOccLeOne r (fun j => occCount j u) && closedAt args.length v then
        some (reduceBang r args v u)
      else none
  | .app (.letBang r z u) v => some (.letBang r z (.app u (rename (· + r) v)))
  | .letPair (.letBang r z u) w => some (.letBang r z (.letPair u (rename (liftRen 2 (· + r)) w)))
  | _ => none

private def stepOr2 {α β γ : Type} (f : α → γ) (g : β → γ) (oa : Option α) (ob : Option β) : Option γ :=
  match oa with | some a => some (f a) | none => ob.map g

mutual
/-- Deterministic leftmost-outermost single-step reducer `sllNextStep t`. -/
def sllNextStep (t : SLLTerm) : Option SLLTerm :=
  match contractRoot? t with
  | some r => some r
  | none =>
      match t with
      | .var _ | .unitVal => none
      | .letUnit s u => stepOr2 (.letUnit · u) (.letUnit s ·) (sllNextStep s) (sllNextStep u)
      | .lam u => (sllNextStep u).map .lam
      | .app u v => stepOr2 (.app · v) (.app u ·) (sllNextStep u) (sllNextStep v)
      | .pair u v => stepOr2 (.pair · v) (.pair u ·) (sllNextStep u) (sllNextStep v)
      | .letPair s u => stepOr2 (.letPair · u) (.letPair s ·) (sllNextStep s) (sllNextStep u)
      | .inl s => (sllNextStep s).map .inl
      | .inr s => (sllNextStep s).map .inr
      | .caseSum env s u₁ u₂ =>
          stepOr2 (.caseSum · s u₁ u₂) id (sllNextStepList env)
            (stepOr2 (.caseSum env · u₁ u₂) id (sllNextStep s)
              (stepOr2 (.caseSum env s · u₂) (.caseSum env s u₁ ·) (sllNextStep u₁) (sllNextStep u₂)))
      | .tLam u => (sllNextStep u).map .tLam
      | .tApp u => (sllNextStep u).map .tApp
      | .promote args v => stepOr2 (.promote · v) (.promote args ·) (sllNextStepList args) (sllNextStep v)
      | .letBang r z u => stepOr2 (.letBang r · u) (.letBang r z ·) (sllNextStep z) (sllNextStep u)

/-- Leftmost-outermost single-element step on a list of `SLLTerm`s. -/
def sllNextStepList : List SLLTerm → Option (List SLLTerm)
  | [] => none
  | t :: ts => stepOr2 (· :: ts) (t :: ·) (sllNextStep t) (sllNextStepList ts)
end

private theorem contractRoot_sound : ∀ {t res : SLLTerm}, contractRoot? t = some res → SLLStep t res
  | .letUnit .unitVal _, _, h => by injection h with h'; exact h' ▸ .betaUnit
  | .app (.lam u) v, _, h => by
      simp only [contractRoot?] at h; split at h
      · rename_i h0; injection h with h'; exact h' ▸ .betaLam h0
      · cases h
  | .letPair (.pair v₁ v₂) u, _, h => by
      simp only [contractRoot?] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
        injection h with h'; exact h' ▸ .betaPair hc.1 hc.2
      · cases h
  | .caseSum env (.inl v) u₁ u₂, _, h => by
      simp only [contractRoot?] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, allOccLeOne_iff] at hc
        injection h with h'; exact h' ▸ .betaInl hc.1.1 hc.1.2 hc.2
      · cases h
  | .caseSum env (.inr v) u₁ u₂, _, h => by
      simp only [contractRoot?] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, decide_eq_true_eq, allOccLeOne_iff] at hc
        injection h with h'; exact h' ▸ .betaInr hc.1.1 hc.1.2 hc.2
      · cases h
  | .tApp (.tLam _), _, h => by injection h with h'; exact h' ▸ .betaTy
  | .letBang r (.promote args v) u, _, h => by
      simp only [contractRoot?] at h; split at h
      · rename_i hc; simp only [Bool.and_eq_true, allOccLeOne_iff] at hc
        injection h with h'; exact h' ▸ .betaBang hc.1 hc.2
      · cases h
  | .app (.letBang _ _ _) _, _, h => by injection h with h'; exact h' ▸ .commBangApp
  | .letPair (.letBang _ _ _) _, _, h => by injection h with h'; exact h' ▸ .commBangPair

private theorem stepOr2_sound {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α} {ob : Option β}
    {P : γ → Prop} (ha : ∀ a, oa = some a → P (f a)) (hb : ∀ b, ob = some b → P (g b))
    {res : γ} (h : stepOr2 f g oa ob = some res) : P res := by
  cases hoa : oa with
  | some a =>
      simp only [stepOr2, hoa, Option.some.injEq] at h
      exact h ▸ ha a hoa
  | none =>
      cases hob : ob with
      | none => simp [stepOr2, hoa, hob] at h
      | some b =>
          simp only [stepOr2, hoa, hob, Option.map_some, Option.some.injEq] at h
          exact h ▸ hb b hob

private theorem stepOr2_ne_none_left {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α} {ob : Option β}
    (ha : oa ≠ none) : stepOr2 f g oa ob ≠ none := by
  cases oa with | none => exact False.elim (ha rfl) | some _ => simp [stepOr2]

private theorem stepOr2_ne_none_right {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α} {ob : Option β}
    (hb : ob ≠ none) : stepOr2 f g oa ob ≠ none := by
  cases oa with
  | some _ => simp [stepOr2]
  | none => cases ob with | none => exact False.elim (hb rfl) | some _ => simp [stepOr2]

private theorem rootOr_ne_none {t : SLLTerm} {rest : Option SLLTerm} (h : rest ≠ none) :
    (match contractRoot? t with | some r => some r | none => rest) ≠ none := by
  cases contractRoot? t with | some _ => simp | none => exact h

/-- Soundness of `sllNextStep`: every `some t'` returned is a valid `SLLStep t t'`. -/
theorem sllNextStep_sound :
    (∀ (t : SLLTerm) {t' : SLLTerm}, sllNextStep t = some t' → SLLStep t t') ∧
    (∀ (ts : List SLLTerm) {ts' : List SLLTerm},
      sllNextStepList ts = some ts' → SLLStepList ts ts') := by
  have rootOr {t res : SLLTerm} {rest : Option SLLTerm}
      (hrest : rest = some res → SLLStep t res)
      (h : (match contractRoot? t with | some r => some r | none => rest) = some res) :
      SLLStep t res := by
    cases hc : contractRoot? t with
    | some r => rw [hc] at h; injection h with h'; exact h' ▸ contractRoot_sound hc
    | none => rw [hc] at h; exact hrest h
  have map1 {t res : SLLTerm} {f : SLLTerm → SLLTerm} {ou : Option SLLTerm}
      (hu : ∀ u', ou = some u' → SLLStep t (f u')) (h : ou.map f = some res) : SLLStep t res := by
    cases hou : ou with
    | none => simp [hou] at h
    | some u' => simp only [hou, Option.map_some, Option.some.injEq] at h; exact h ▸ hu u' hou
  exact SLLTerm.inductWithList
    (fun x {_} h => by rw [sllNextStep] at h; exact rootOr (fun h' => by cases h') h)
    (fun {_} h => by rw [sllNextStep] at h; exact rootOr (fun h' => by cases h') h)
    (fun s u ihs ihu {_} h => by
      rw [sllNextStep] at h
      exact rootOr (stepOr2_sound (fun _ hs => .stepLetUnitL (ihs hs)) (fun _ hu => .stepLetUnitR (ihu hu))) h)
    (fun u ihu {_} h => by
      rw [sllNextStep] at h; exact map1 (fun _ hu => .stepLam (ihu hu)) h)
    (fun u v ihu ihv {_} h => by
      rw [sllNextStep] at h
      exact rootOr (stepOr2_sound (fun _ hu => .stepAppL (ihu hu)) (fun _ hv => .stepAppR (ihv hv))) h)
    (fun u v ihu ihv {_} h => by
      rw [sllNextStep] at h
      exact stepOr2_sound (fun _ hu => .stepPairL (ihu hu)) (fun _ hv => .stepPairR (ihv hv)) h)
    (fun s u ihs ihu {_} h => by
      rw [sllNextStep] at h
      exact rootOr (stepOr2_sound (fun _ hs => .stepLetPairL (ihs hs)) (fun _ hu => .stepLetPairR (ihu hu))) h)
    (fun s ihs {_} h => by
      rw [sllNextStep] at h; exact map1 (fun _ hs => .stepInl (ihs hs)) h)
    (fun s ihs {_} h => by
      rw [sllNextStep] at h; exact map1 (fun _ hs => .stepInr (ihs hs)) h)
    (fun env s u₁ u₂ ihe ihs ih₁ ih₂ {_} h => by
      rw [sllNextStep] at h
      exact rootOr (stepOr2_sound (fun _ he => .stepCaseEnv (ihe he))
        (fun _ h2 => stepOr2_sound (fun _ hs => .stepCaseScrut (ihs hs))
          (fun _ h3 => stepOr2_sound (fun _ h1' => .stepCaseL (ih₁ h1'))
            (fun _ h2' => .stepCaseR (ih₂ h2')) h3) h2)) h)
    (fun u ihu {_} h => by
      rw [sllNextStep] at h; exact map1 (fun _ hu => .stepTLam (ihu hu)) h)
    (fun u ihu {_} h => by
      rw [sllNextStep] at h; exact rootOr (map1 fun _ hu => .stepTApp (ihu hu)) h)
    (fun args v iha ihv {_} h => by
      rw [sllNextStep] at h
      exact stepOr2_sound (fun _ ha => .stepPromoteArgs (iha ha)) (fun _ hv => .stepPromoteBody (ihv hv)) h)
    (fun r z u ihz ihu {_} h => by
      rw [sllNextStep] at h
      exact rootOr (stepOr2_sound (fun _ hz => .stepBangScrut (ihz hz)) (fun _ hu => .stepBangBody (ihu hu))) h)
    (fun {_} h => by cases h)
    (fun t ts iht ihts {_} h => stepOr2_sound (fun _ ht => .head (iht ht)) (fun _ hts => .tail (ihts hts)) h)

/-- Completeness of `sllNextStep` for normality: `sllNextStep t = none → IsNormal t`. -/
theorem sllNextStep_none_isNormal :
    (∀ {t t'}, SLLStep t t' → sllNextStep t ≠ none) ∧
    (∀ {ts ts'}, SLLStepList ts ts' → sllNextStepList ts ≠ none) := by
  have mapNe {f : SLLTerm → SLLTerm} {ou : Option SLLTerm} (h : ou ≠ none) : ou.map f ≠ none := by
    cases ou with | none => exact False.elim (h rfl) | some _ => simp
  apply SLLStep.inductWithList
  · intro u; simp [sllNextStep, contractRoot?]
  · intro u v h0; simp [sllNextStep, contractRoot?, h0]
  · intro v₁ v₂ u h0 h1; simp [sllNextStep, contractRoot?, h0, h1]
  · intro env v u₁ u₂ h0 he hc
    have he' := (allOccLeOne_iff _ _).mpr he; simp [sllNextStep, contractRoot?, h0, he', hc]
  · intro env v u₁ u₂ h0 he hc
    have he' := (allOccLeOne_iff _ _).mpr he; simp [sllNextStep, contractRoot?, h0, he', hc]
  · intro u; simp [sllNextStep, contractRoot?]
  · intro r args v u hr hc
    have hr' := (allOccLeOne_iff _ _).mpr hr; simp [sllNextStep, contractRoot?, hr', hc]
  · intro r z u v; simp [sllNextStep, contractRoot?]
  · intro r z u w; simp [sllNextStep, contractRoot?]
  · intro t t' u _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_left ih)
  · intro t u u' _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_right ih)
  · intro u u' _ ih; rw [sllNextStep]; exact mapNe ih
  · intro u u' v _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_left ih)
  · intro u v v' _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_right ih)
  · intro u u' v _ ih; rw [sllNextStep]; exact stepOr2_ne_none_left ih
  · intro u v v' _ ih; rw [sllNextStep]; exact stepOr2_ne_none_right ih
  · intro t t' u _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_left ih)
  · intro t u u' _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_right ih)
  · intro t t' _ ih; rw [sllNextStep]; exact mapNe ih
  · intro t t' _ ih; rw [sllNextStep]; exact mapNe ih
  · intro env env' t u₁ u₂ _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_left ih)
  · intro env t t' u₁ u₂ _ ih; rw [sllNextStep]
    exact rootOr_ne_none (stepOr2_ne_none_right (stepOr2_ne_none_left ih))
  · intro env t u₁ u₁' u₂ _ ih; rw [sllNextStep]
    exact rootOr_ne_none (stepOr2_ne_none_right (stepOr2_ne_none_right (stepOr2_ne_none_left ih)))
  · intro env t u₁ u₂ u₂' _ ih; rw [sllNextStep]
    exact rootOr_ne_none (stepOr2_ne_none_right (stepOr2_ne_none_right (stepOr2_ne_none_right ih)))
  · intro u u' _ ih; rw [sllNextStep]; exact mapNe ih
  · intro u u' _ ih; rw [sllNextStep]; exact rootOr_ne_none (mapNe ih)
  · intro args args' v _ ih; rw [sllNextStep]; exact stepOr2_ne_none_left ih
  · intro args v v' _ ih; rw [sllNextStep]; exact stepOr2_ne_none_right ih
  · intro r z z' u _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_left ih)
  · intro r z u u' _ ih; rw [sllNextStep]; exact rootOr_ne_none (stepOr2_ne_none_right ih)
  · intro t t' ts _ ih; exact stepOr2_ne_none_left ih
  · intro t ts ts' _ ih; exact stepOr2_ne_none_right ih

/-- Step-counted bounded evaluator iterating `sllNextStep` for up to `fuel` transitions,
returning `(finalTerm, stepsTaken)`. -/
def sllEvalFuel : Nat → SLLTerm → SLLTerm × Nat
  | 0, t => (t, 0)
  | fuel + 1, t =>
      match sllNextStep t with
      | none => (t, 0)
      | some t' =>
          let (nf, steps) := sllEvalFuel fuel t'
          (nf, steps + 1)

/-- Canonical normalizer running `sllEvalFuel` with exact budget `sllPotential t`. -/
def sllNormalize (t : SLLTerm) : SLLTerm :=
  (sllEvalFuel (sllPotential t) t).1

/-- Soundness and sufficiency of `sllEvalFuel`: whenever `sllPotential t ≤ fuel`, `sllEvalFuel fuel t`
reaches a genuine `IsNormal` normal form via `SLLSteps` in `steps ≤ sllPotential t` transitions. -/
theorem sllEvalFuel_spec : ∀ (fuel : Nat) (t : SLLTerm),
    SLLSteps t (sllEvalFuel fuel t).2 (sllEvalFuel fuel t).1 ∧
      (sllPotential t ≤ fuel → IsNormal (sllEvalFuel fuel t).1) := by
  intro fuel; induction fuel with
  | zero =>
      intro t
      simp only [sllEvalFuel]
      refine ⟨.refl t, fun hw t' hs => ?_⟩
      have hlt := sllStep_potential_lt hs
      omega
  | succ fuel ih =>
      intro t
      simp only [sllEvalFuel]
      cases hs : sllNextStep t with
      | none =>
          exact ⟨.refl t, fun _ t' hstep => sllNextStep_none_isNormal.1 hstep hs⟩
      | some t' =>
          have hstep := sllNextStep_sound.1 t hs
          have hlt := sllStep_potential_lt hstep
          have ih' := ih t'
          exact ⟨.step hstep ih'.1, fun hw => ih'.2 (by omega)⟩

/-- `sllNormalize t` always reaches an `IsNormal` normal form preserving `HasType`. -/
theorem sllNormalize_spec (t : SLLTerm) :
    (∃ n ≤ sllPotential t, SLLSteps t n (sllNormalize t)) ∧ IsNormal (sllNormalize t) := by
  have h := sllEvalFuel_spec (sllPotential t) t
  have hb := sll_strong_normalization_bound h.1
  exact ⟨⟨_, hb.1, h.1⟩, h.2 (Nat.le_refl _)⟩

/-- Type of linear Church binary words `WordSLL := ∀α, !(α ⊸ α) ⊸ !(α ⊸ α) ⊸ (α ⊸ α)`
in Lafont's `SLL2` (`Lafont 2004, §3.2`). -/
def WordSLL : SLLTy :=
  .forallTy (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
    (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
      (.lolli (.tvar 0) (.tvar 0))))

/-- Build the linear application chain `g_{b_0} (... (g_{b_{n-1}} z))` inside `churchWordRaw`,
consuming `true`-slots starting at `i₁` (`0 .. c₁ - 1`), `false`-slots starting at `c₁ + i₀`
(`c₁ .. c₁ + c₀ - 1`), and ending at the base variable `var (c₁ + c₀)`. -/
def buildWordChain (c₀ c₁ : Nat) : List Bool → Nat → Nat → SLLTerm
  | [], _, _ => .var (c₁ + c₀)
  | false :: bs, i₀, i₁ =>
      .app (.var (c₁ + i₀)) (buildWordChain c₀ c₁ bs (i₀ + 1) i₁)
  | true :: bs, i₀, i₁ =>
      .app (.var i₁) (buildWordChain c₀ c₁ bs i₀ (i₁ + 1))

/-- Raw (`boxDepth = 0`) linear Church binary word `churchWordRaw w : WordSLL`. -/
def churchWordRaw (w : List Bool) : SLLTerm :=
  let c₀ := w.count false
  let c₁ := w.count true
  .tLam (.lam (.lam (.lam
    (.letBang c₀ (.var 2)
      (.letBang c₁ (.var (c₀ + 1))
        (buildWordChain c₀ c₁ w 0 0))))))

/-- `d`-fold promoted Church binary word `promoteWordSLL d w : !^d WordSLL` (`boxDepth = d`;
in particular `promoteWordSLL 1 w : !WordSLL` has `boxDepth = 1`). -/
def promoteWordSLL : Nat → List Bool → SLLTerm
  | 0, w => churchWordRaw w
  | d + 1, w => .promote [] (promoteWordSLL d w)

private theorem buildWordChain_stats (c₀ c₁ : Nat) : ∀ (w : List Bool) (i₀ i₁ k : Nat),
    boxDepth (buildWordChain c₀ c₁ w i₀ i₁) = 0 ∧
      maxRank (buildWordChain c₀ c₁ w i₀ i₁) = 0 ∧
      lafontWeightAt k (buildWordChain c₀ c₁ w i₀ i₁) = w.length
  | [], _, _, _ => ⟨rfl, rfl, rfl⟩
  | false :: bs, i₀, i₁, k => by
      obtain ⟨hb, hr, hw⟩ := buildWordChain_stats c₀ c₁ bs (i₀ + 1) i₁ k
      exact ⟨by simp [buildWordChain, boxDepth, hb],
        by simp [buildWordChain, maxRank, hr],
        by simp [buildWordChain, lafontWeightAt, hw]⟩
  | true :: bs, i₀, i₁, k => by
      obtain ⟨hb, hr, hw⟩ := buildWordChain_stats c₀ c₁ bs i₀ (i₁ + 1) k
      exact ⟨by simp [buildWordChain, boxDepth, hb],
        by simp [buildWordChain, maxRank, hr],
        by simp [buildWordChain, lafontWeightAt, hw]⟩

private theorem count_le_length : ∀ (b : Bool) (w : List Bool), w.count b ≤ w.length
  | _, [] => Nat.zero_le 0
  | b, x :: xs => by
      rw [List.count_cons, List.length_cons]
      have ih := count_le_length b xs
      by_cases h : x == b <;> simp [h] <;> omega

/-- Exact `boxDepth`, `maxRank`, and `O(|w|)` `lafontWeightAt` of `churchWordRaw w`. -/
theorem churchWordRaw_metrics (w : List Bool) (k : Nat) :
    boxDepth (churchWordRaw w) = 0 ∧
      maxRank (churchWordRaw w) ≤ w.length ∧
      lafontWeightAt k (churchWordRaw w) = w.length + 6 := by
  obtain ⟨hb, hr, hw⟩ := buildWordChain_stats (w.count false) (w.count true) w 0 0 k
  refine ⟨by simp [churchWordRaw, boxDepth, hb], ?_, by simp [churchWordRaw, lafontWeightAt, hw]⟩
  simp only [churchWordRaw, maxRank, hr, Nat.max_zero]
  exact Nat.max_le.mpr ⟨count_le_length false w, count_le_length true w⟩

private theorem nat_pow_le_pow_left {a b : Nat} (hab : a ≤ b) : ∀ d : Nat, a ^ d ≤ b ^ d
  | 0 => Nat.le_refl 1
  | d + 1 => by
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul (nat_pow_le_pow_left hab d) hab

/-- **Lafont (2004) Theorem 1 — Polynomial-Time Normalization of Fixed `SLL2` Programs
(`sll_program_poly_steps`):**
Let `P` be any `SLL2` program of modal box depth `d := boxDepth P` (`d ≥ 1`), applied to a
Church binary word `churchWordRaw w` (`boxDepth = 0`, `W = |w| + 6`). There exists an explicit
constant `C_P` depending ONLY on `P` such that for EVERY input word `w : List Bool` and EVERY
reduction sequence `SLLSteps (.app P (churchWordRaw w)) steps t'`,
`steps ≤ C_P * (w.length + 1) ^ d`! -/
theorem sll_program_poly_steps (P : SLLTerm) (hd : 1 ≤ boxDepth P) :
    ∃ C_P : Nat, ∀ (w : List Bool) (steps : Nat) (t' : SLLTerm),
      SLLSteps (.app P (churchWordRaw w)) steps t' →
      steps ≤ C_P * (w.length + 1) ^ (3 * boxDepth P) := by
  let d := boxDepth P
  let kP := maxRank P + 1
  let C0 := 2 * termSize P * kP ^ d + 7
  refine ⟨(3 * C0 + 2) ^ 3, fun w steps t' hs => ?_⟩
  have hsn := (sll_strong_normalization_bound hs).1
  let n1 := w.length + 1
  have hn1 : 1 ≤ n1 := Nat.succ_pos _
  let k := maxRank (.app P (churchWordRaw w))
  let K := Nat.max k 1
  obtain ⟨_, hrank_w, hw_wt⟩ := churchWordRaw_metrics w k
  have hk_le : K ≤ kP * n1 := by
    have h1 : k ≤ maxRank P + w.length :=
      Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hrank_w (Nat.le_add_left _ _)⟩
    have hw_le : w.length ≤ kP * w.length :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_right w.length (Nat.succ_pos (maxRank P)))
    dsimp only [K, kP, n1] at hw_le ⊢
    rw [Nat.mul_add, Nat.mul_one]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hP_wt : lafontWeightAt k P ≤ 2 * termSize P * kP ^ d * n1 ^ d := by
    have hexp := (lafontWeightAt_le_exp_boxDepth k).1 P
    have hpow : K ^ d ≤ kP ^ d * n1 ^ d := by
      rw [← Nat.mul_pow]
      exact nat_pow_le_pow_left hk_le d
    have hmul := Nat.mul_le_mul_left (2 * termSize P) hpow
    rw [← Nat.mul_assoc] at hmul
    dsimp only [K, d] at hexp hmul ⊢
    omega
  have hn1_le_pow : n1 ≤ n1 ^ d := by
    cases hd' : d with
    | zero => omega
    | succ m =>
        rw [Nat.pow_succ]
        have hp : 1 ≤ n1 ^ m := nat_pow_pos_of_pos hn1 m
        have := Nat.mul_le_mul_right n1 hp
        simpa using this
  have htot : lafontWeight (.app P (churchWordRaw w)) ≤ C0 * n1 ^ d := by
    change lafontWeightAt k P + lafontWeightAt k (churchWordRaw w) + 1 ≤
      (2 * termSize P * kP ^ d + 7) * n1 ^ d
    rw [hw_wt, Nat.add_mul]
    have h7 : w.length + 7 ≤ 7 * n1 ^ d := by
      have : w.length + 7 ≤ 7 * n1 := by dsimp only [n1]; omega
      exact Nat.le_trans this (Nat.mul_le_mul_left 7 hn1_le_pow)
    omega
  have hp1 : 1 ≤ n1 ^ d := nat_pow_pos_of_pos hn1 d
  have hlin3 : 3 * lafontWeight (.app P (churchWordRaw w)) + 2 ≤ (3 * C0 + 2) * n1 ^ d := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hcub := Nat.le_trans (sllPotential_le_cube _) (nat_pow_le_pow_left hlin3 3)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm d 3] at hcub
  exact Nat.le_trans hsn hcub

/-- General modal-input corollary (`sll_promoted_program_poly_steps`): applying `P` to an
`m`-times promoted Church binary word `promoteWordSLL m w : !^m WordSLL` normalizes in at most
`C * (w.length + 1) ^ (3 * Nat.max (boxDepth P) (m + 1))` steps on every reduction sequence. -/
theorem sll_promoted_program_poly_steps (P : SLLTerm) (m : Nat) :
    let D := Nat.max (boxDepth P) (m + 1)
    ∃ C : Nat, ∀ (w : List Bool) (steps : Nat) (t' : SLLTerm),
      SLLSteps (.app P (promoteWordSLL m w)) steps t' →
      steps ≤ C * (w.length + 1) ^ (3 * D) := by
  intro D
  let kP := maxRank P + 1
  let C0 := 2 * termSize P * kP ^ D + (2 * m + 18) * kP ^ D
  refine ⟨(3 * C0 + 2) ^ 3, fun w steps t' hs => ?_⟩
  have hsn := (sll_strong_normalization_bound hs).1
  let n1 := w.length + 1
  have hn1 : 1 ≤ n1 := Nat.succ_pos _
  let k := maxRank (.app P (promoteWordSLL m w))
  let K := Nat.max k 1
  have hK : 1 ≤ K := Nat.le_max_right k 1
  have hprom_rank : ∀ j : Nat, maxRank (promoteWordSLL j w) = maxRank (churchWordRaw w) ∧
      boxDepth (promoteWordSLL j w) = j ∧ termSize (promoteWordSLL j w) ≤ j + termSize (churchWordRaw w) := by
    intro j; induction j with
    | zero => exact ⟨rfl, (churchWordRaw_metrics w 0).1, by simp [promoteWordSLL]⟩
    | succ j ih =>
        exact ⟨by simp [promoteWordSLL, maxRank, maxRankList, ih.1],
          by simp [promoteWordSLL, boxDepth, boxDepthList, ih.2.1],
          by simp only [promoteWordSLL, termSize, termSizeList]; have := ih.2.2; omega⟩
  obtain ⟨_, hrank_w, _⟩ := churchWordRaw_metrics w k
  have hk_le : K ≤ kP * n1 := by
    have h1 : k ≤ maxRank P + w.length := by
      have hm : maxRank (promoteWordSLL m w) ≤ w.length := (hprom_rank m).1 ▸ hrank_w
      exact Nat.max_le.mpr ⟨Nat.le_add_right _ _, Nat.le_trans hm (Nat.le_add_left _ _)⟩
    have hw_le : w.length ≤ kP * w.length :=
      Nat.le_trans (by omega) (Nat.mul_le_mul_right w.length (Nat.succ_pos (maxRank P)))
    dsimp only [K, kP, n1] at hw_le ⊢; rw [Nat.mul_add, Nat.mul_one]
    exact Nat.max_le.mpr ⟨by omega, by omega⟩
  have hpowD : K ^ D ≤ kP ^ D * n1 ^ D := by
    rw [← Nat.mul_pow]; exact nat_pow_le_pow_left hk_le D
  have hP_wt : lafontWeightAt k P ≤ 2 * termSize P * kP ^ D * n1 ^ D := by
    have hexp := (lafontWeightAt_le_exp_boxDepth k).1 P
    have hp1 : K ^ boxDepth P ≤ K ^ D := nat_pow_mono_exp hK (Nat.le_max_left _ _)
    have hm1 := Nat.mul_le_mul_left (2 * termSize P) (Nat.le_trans hp1 hpowD)
    rw [← Nat.mul_assoc] at hm1; dsimp only [K] at hexp hm1 ⊢; omega
  have hsz_raw : ∀ (c₀ c₁ : Nat) (bs : List Bool) (a b : Nat),
      termSize (buildWordChain c₀ c₁ bs a b) = 2 * bs.length + 1 := by
    intro c₀ c₁ bs; induction bs with
    | nil => intros; rfl
    | cons x xs ih =>
        intro a b; cases x <;> simp only [buildWordChain, termSize, List.length_cons, ih] <;> omega
  have hsz_w : termSize (promoteWordSLL m w) ≤ m + 2 * w.length + 9 := by
    have h1 := (hprom_rank m).2.2
    have h2 := hsz_raw (w.count false) (w.count true) w 0 0
    simp only [churchWordRaw, termSize, h2] at h1
    omega
  have hw_wt : lafontWeightAt k (promoteWordSLL m w) + 1 ≤
      (2 * m + 18) * kP ^ D * n1 ^ D := by
    have hexp := (lafontWeightAt_le_exp_boxDepth k).1 (promoteWordSLL m w)
    rw [(hprom_rank m).2.1] at hexp
    have hp_m : K ^ m * n1 ≤ kP ^ D * n1 ^ D := by
      have hm_le : m + 1 ≤ D := Nat.le_max_right _ _
      have hkP_pos : 1 ≤ kP := Nat.succ_pos _
      have hKm : K ^ m ≤ kP ^ m * n1 ^ m := by
        rw [← Nat.mul_pow]; exact nat_pow_le_pow_left hk_le m
      have h1 : K ^ m * n1 ≤ kP ^ m * (n1 ^ m * n1) := by
        have := Nat.mul_le_mul_right n1 hKm; rwa [Nat.mul_assoc] at this
      rw [← Nat.pow_succ] at h1
      exact Nat.le_trans h1 (Nat.mul_le_mul
        (nat_pow_mono_exp hkP_pos (Nat.le_trans (Nat.le_succ m) hm_le))
        (nat_pow_mono_exp hn1 hm_le))
    have hlin : 2 * termSize (promoteWordSLL m w) ≤ (2 * m + 18) * n1 := by
      have h4 : 4 * w.length ≤ (2 * m + 18) * w.length :=
        Nat.mul_le_mul_right w.length (by omega)
      dsimp only [n1]; rw [Nat.mul_add, Nat.mul_one]; omega
    have hstep1 : 2 * termSize (promoteWordSLL m w) * K ^ m ≤ (2 * m + 18) * (K ^ m * n1) := by
      have hm := Nat.mul_le_mul_right (K ^ m) hlin
      rwa [Nat.mul_assoc (2 * m + 18) n1 (K ^ m), Nat.mul_comm n1 (K ^ m)] at hm
    have hstep2 := Nat.le_trans hstep1 (Nat.mul_le_mul_left (2 * m + 18) hp_m)
    rw [← Nat.mul_assoc] at hstep2
    dsimp only [K] at hexp hstep2 ⊢; omega
  have htot : lafontWeight (.app P (promoteWordSLL m w)) ≤ C0 * n1 ^ D := by
    change lafontWeightAt k P + lafontWeightAt k (promoteWordSLL m w) + 1 ≤ C0 * n1 ^ D
    dsimp only [C0]; rw [Nat.add_mul]; omega
  have hp1 : 1 ≤ n1 ^ D := nat_pow_pos_of_pos hn1 D
  have hlin3 : 3 * lafontWeight (.app P (promoteWordSLL m w)) + 2 ≤ (3 * C0 + 2) * n1 ^ D := by
    rw [Nat.add_mul, Nat.mul_assoc]; omega
  have hcub := Nat.le_trans (sllPotential_le_cube _) (nat_pow_le_pow_left hlin3 3)
  rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm D 3] at hcub
  exact Nat.le_trans hsn hcub

/-! ## Section 6: Soft Phase Semantics, Unprovability of Digging/Contraction, and Exponential Blowup -/

/-! ### Part 6A: Soft Phase Model on `Nat × Int` and Unprovability of Digging & Contraction -/

/-- Carrier of the two-coordinate soft phase monoid `(Nat × Int, +, (0, 0))`, tracking modal
box-depth weight in the first coordinate and linear multiplicity balance in the second. -/
abbrev PhaseM := Nat × Int

/-- Identity element `(0, 0)` of the soft phase monoid `PhaseM`. -/
def pZero : PhaseM := (0, 0)

/-- Componentwise addition on `PhaseM`. -/
def pAdd (a b : PhaseM) : PhaseM := (a.1 + b.1, a.2 + b.2)

private theorem pAdd_zero_left (a : PhaseM) : pAdd pZero a = a := by
  cases a with | mk b k => simp [pAdd, pZero]

private theorem pAdd_zero_right (a : PhaseM) : pAdd a pZero = a := by
  cases a with | mk b k => simp [pAdd, pZero]

private theorem pAdd_comm (a b : PhaseM) : pAdd a b = pAdd b a := by
  cases a with | mk b₁ k₁ => cases b with | mk b₂ k₂ =>
    simp [pAdd, Nat.add_comm, Int.add_comm]

private theorem pAdd_assoc (a b c : PhaseM) : pAdd (pAdd a b) c = pAdd a (pAdd b c) := by
  cases a with | mk b₁ k₁ => cases b with | mk b₂ k₂ => cases c with | mk b₃ k₃ =>
    simp [pAdd, Nat.add_assoc, Int.add_assoc]

/-- Distinguishing phase pole `⊥ ⊆ PhaseM`: accepts elements with box-depth coordinate `≥ 2`,
or box-depth `1` with positive multiplicity coordinate `≥ 1`. -/
def Pole (x : PhaseM) : Prop := 2 ≤ x.1 ∨ (x.1 = 1 ∧ 1 ≤ x.2)

/-- Phase orthogonal `S^⊥ := { y | ∀ x ∈ S, y + x ∈ ⊥ }`. -/
def phasePerp (S : PhaseM → Prop) : PhaseM → Prop :=
  fun y => ∀ x, S x → Pole (pAdd y x)

/-- Phase biorthogonal closure `S^{⊥⊥}` generating facts in `(PhaseM, pAdd, pZero, Pole)`. -/
def phaseClosure (S : PhaseM → Prop) : PhaseM → Prop :=
  phasePerp (phasePerp S)

/-- Fact predicate `IsFact S`: `S` is closed under biorthogonal closure `S^{⊥⊥} ⊆ S`. -/
def IsFact (S : PhaseM → Prop) : Prop :=
  ∀ x, phaseClosure S x → S x

/-- Pointwise monoid sum `S + T` of phase subsets. -/
def pAddSet (S T : PhaseM → Prop) : PhaseM → Prop :=
  fun z => ∃ x y, z = pAdd x y ∧ S x ∧ T y

/-- `r`-fold monoid power `S^r` of a phase subset (`S^0 = {0}`, `S^{r+1} = S + S^r`). -/
def pPow (S : PhaseM → Prop) : Nat → PhaseM → Prop
  | 0 => fun x => x = pZero
  | r + 1 => pAddSet S (pPow S r)

private theorem phaseClosure_inc {S : PhaseM → Prop} {x : PhaseM} (hx : S x) :
    phaseClosure S x :=
  fun y hy => pAdd_comm y x ▸ hy x hx

private theorem phaseClosure_mono {S T : PhaseM → Prop} (h : ∀ x, S x → T x) :
    ∀ x, phaseClosure S x → phaseClosure T x :=
  fun _ hx y hy => hx y (fun z hz => hy z (h z hz))

private theorem phaseClosure_idem (S : PhaseM → Prop) : IsFact (phaseClosure S) :=
  fun _ hx y hy => hx y (fun z hz => pAdd_comm z y ▸ hz y hy)

private theorem pAdd_closure_mem {S T : PhaseM → Prop} {x y : PhaseM}
    (hx : phaseClosure S x) (hy : phaseClosure T y) :
    phaseClosure (pAddSet S T) (pAdd x y) := by
  intro w hw
  have hy' : Pole (pAdd y (pAdd x w)) := by
    apply hy (pAdd x w)
    intro b hb
    have hx' : Pole (pAdd x (pAdd b w)) := by
      apply hx (pAdd b w)
      intro a ha
      have h1 := hw (pAdd a b) ⟨a, b, rfl, ha, hb⟩
      rwa [pAdd_comm w (pAdd a b), pAdd_assoc, pAdd_comm a (pAdd b w)] at h1
    rwa [← pAdd_assoc, pAdd_comm x b, pAdd_assoc, pAdd_comm b (pAdd x w)] at hx'
  rwa [← pAdd_assoc, pAdd_comm y x] at hy'

private theorem pAdd_closure_elim {S T C : PhaseM → Prop} (hC : IsFact C)
    (h : ∀ x y, S x → T y → C (pAdd x y)) {a b : PhaseM}
    (ha : phaseClosure S a) (hb : T b) : C (pAdd a b) := by
  apply hC
  intro w hw
  have h1 : Pole (pAdd a (pAdd b w)) := by
    apply ha (pAdd b w)
    intro x hx
    have h2 := hw (pAdd x b) (h x b hx hb)
    rwa [pAdd_comm w (pAdd x b), pAdd_assoc, pAdd_comm x (pAdd b w)] at h2
  rwa [← pAdd_assoc] at h1

private theorem pAddSet_mono {S₁ S₂ T₁ T₂ : PhaseM → Prop}
    (hS : ∀ x, S₁ x → S₂ x) (hT : ∀ x, T₁ x → T₂ x) {z : PhaseM}
    (hz : pAddSet S₁ T₁ z) : pAddSet S₂ T₂ z := by
  obtain ⟨x, y, rfl, hx, hy⟩ := hz
  exact ⟨x, y, rfl, hS x hx, hT y hy⟩

private theorem pPow_mono {S T : PhaseM → Prop} (h : ∀ x, S x → T x) :
    ∀ (r : Nat) (x : PhaseM), pPow S r x → pPow T r x
  | 0, _, hx => hx
  | r + 1, _, hx => pAddSet_mono h (pPow_mono h r) hx

private theorem pPow_pAddSet_sub (S T : PhaseM → Prop) :
    ∀ (r : Nat) (z : PhaseM), pAddSet (pPow S r) (pPow T r) z → pPow (pAddSet S T) r z
  | 0, _, ⟨_, _, rfl, hx, hy⟩ => by simp [pPow] at hx hy; simp [pPow, hx, hy, pAdd_zero_left]
  | r + 1, _, ⟨_, _, rfl, ⟨a, as, rfl, ha, has⟩, ⟨b, bs, rfl, hb, hbs⟩⟩ => by
      refine ⟨pAdd a b, pAdd as bs, ?_, ⟨a, b, rfl, ha, hb⟩,
        pPow_pAddSet_sub S T r _ ⟨as, bs, rfl, has, hbs⟩⟩
      rw [pAdd_assoc, ← pAdd_assoc as b bs, pAdd_comm as b, pAdd_assoc b as bs, ← pAdd_assoc]

/-- Denotational phase semantics `semTy ρ A : PhaseM → Prop` of `SLL2` formulas in the
impredicative soft phase model on `PhaseM`. Every interpretation `semTy ρ A` is a fact. -/
def semTy (ρ : Nat → PhaseM → Prop) : SLLTy → PhaseM → Prop
  | .tvar n => phaseClosure (ρ n)
  | .one => phaseClosure (fun x => x = pZero)
  | .lolli A B => fun f => ∀ a, semTy ρ A a → semTy ρ B (pAdd f a)
  | .tensor A B => phaseClosure (pAddSet (semTy ρ A) (semTy ρ B))
  | .oplus A B => phaseClosure (fun x => semTy ρ A x ∨ semTy ρ B x)
  | .bang A => fun x => ∀ r : Nat, phaseClosure (pPow (semTy ρ A) r) x
  | .forallTy A => fun x =>
      ∀ P : PhaseM → Prop, semTy (fun n => match n with | 0 => P | k + 1 => ρ k) A x

/-- Every `SLL2` formula interprets to a biorthogonally closed fact (`IsFact (semTy ρ A)`). -/
theorem semTy_isFact : ∀ (A : SLLTy) (ρ : Nat → PhaseM → Prop), IsFact (semTy ρ A)
  | .tvar _, _ => phaseClosure_idem _
  | .one, _ => phaseClosure_idem _
  | .lolli A B, ρ => fun f hf a ha => by
      apply semTy_isFact B ρ
      intro w hw
      have h1 : Pole (pAdd f (pAdd a w)) := by
        apply hf (pAdd a w)
        intro g hg
        have h2 := hw (pAdd g a) (hg a ha)
        rwa [pAdd_comm w (pAdd g a), pAdd_assoc, pAdd_comm g (pAdd a w)] at h2
      rwa [← pAdd_assoc] at h1
  | .tensor _ _, _ => phaseClosure_idem _
  | .oplus _ _, _ => phaseClosure_idem _
  | .bang A, ρ => fun x hx r =>
      phaseClosure_idem _ x (phaseClosure_mono (fun _ hz => hz r) x hx)
  | .forallTy A, ρ => fun x hx P =>
      semTy_isFact A _ x (phaseClosure_mono (fun _ hz => hz P) x hx)

private theorem semTy_congr {ρ₁ ρ₂ : Nat → PhaseM → Prop}
    (h : ∀ n, phaseClosure (ρ₁ n) = phaseClosure (ρ₂ n)) :
    ∀ A : SLLTy, semTy ρ₁ A = semTy ρ₂ A
  | .tvar n => h n
  | .one => rfl
  | .lolli A B => by simp only [semTy, semTy_congr h A, semTy_congr h B]
  | .tensor A B => by simp only [semTy, semTy_congr h A, semTy_congr h B]
  | .oplus A B => by simp only [semTy, semTy_congr h A, semTy_congr h B]
  | .bang A => by simp only [semTy, semTy_congr h A]
  | .forallTy A => by
      funext x; apply propext
      refine ⟨fun hx P => ?_, fun hx P => ?_⟩
      · have hc := semTy_congr
          (ρ₁ := fun n => match n with | 0 => P | k + 1 => ρ₁ k)
          (ρ₂ := fun n => match n with | 0 => P | k + 1 => ρ₂ k)
          (fun n => by cases n with | zero => rfl | succ k => exact h k) A
        exact hc ▸ hx P
      · have hc := semTy_congr
          (ρ₁ := fun n => match n with | 0 => P | k + 1 => ρ₁ k)
          (ρ₂ := fun n => match n with | 0 => P | k + 1 => ρ₂ k)
          (fun n => by cases n with | zero => rfl | succ k => exact h k) A
        exact hc.symm ▸ hx P

private theorem semTy_tyShift (delta cutoff : Nat) :
    ∀ (A : SLLTy) (ρ ρ' : Nat → PhaseM → Prop),
      (∀ n, phaseClosure (ρ' (if cutoff ≤ n then n + delta else n)) = phaseClosure (ρ n)) →
      semTy ρ' (tyShift delta cutoff A) = semTy ρ A
  | .tvar n, ρ, ρ', h => by
      by_cases hle : cutoff ≤ n
      · simpa [tyShift, semTy, hle] using h n
      · simpa [tyShift, semTy, hle] using h n
  | .one, _, _, _ => rfl
  | .lolli A B, ρ, ρ', h => by
      simp only [tyShift, semTy, semTy_tyShift delta cutoff A ρ ρ' h,
        semTy_tyShift delta cutoff B ρ ρ' h]
  | .tensor A B, ρ, ρ', h => by
      simp only [tyShift, semTy, semTy_tyShift delta cutoff A ρ ρ' h,
        semTy_tyShift delta cutoff B ρ ρ' h]
  | .oplus A B, ρ, ρ', h => by
      simp only [tyShift, semTy, semTy_tyShift delta cutoff A ρ ρ' h,
        semTy_tyShift delta cutoff B ρ ρ' h]
  | .bang A, ρ, ρ', h => by
      simp only [tyShift, semTy, semTy_tyShift delta cutoff A ρ ρ' h]
  | .forallTy A, ρ, ρ', h => by
      funext x; apply propext
      have heq : ∀ Q : PhaseM → Prop,
          semTy (fun n => match n with | 0 => Q | k + 1 => ρ' k) (tyShift delta (cutoff + 1) A) =
          semTy (fun n => match n with | 0 => Q | k + 1 => ρ k) A := by
        intro Q
        apply semTy_tyShift delta (cutoff + 1) A
        intro n
        cases n with
        | zero => simp
        | succ k =>
            by_cases hle : cutoff ≤ k
            · have hle' : cutoff + 1 ≤ k + 1 := by omega
              have hadd : k + 1 + delta = (k + delta) + 1 := by omega
              simp only [hle', ↓reduceIte, hadd]
              simpa [hle] using h k
            · have hle' : ¬ cutoff + 1 ≤ k + 1 := by omega
              simp only [hle', ↓reduceIte]
              simpa [hle] using h k
      simp only [tyShift, semTy]
      exact ⟨fun hx Q => (heq Q) ▸ hx Q, fun hx Q => (heq Q).symm ▸ hx Q⟩

private theorem semTy_tySubst (target : Nat) (A S : SLLTy) (ρ : Nat → PhaseM → Prop) :
    semTy ρ (tySubst target S A) =
      semTy (fun n => if n < target then ρ n
        else if n = target then semTy (fun k => ρ (k + target)) S else ρ (n - 1)) A := by
  induction A generalizing target S ρ with
  | tvar n =>
      by_cases hlt : n < target
      · simp [tySubst, semTy, hlt]
      · by_cases heq : n = target
        · subst heq
          simp only [tySubst, semTy, Nat.lt_irrefl, ↓reduceIte]
          have hsh : semTy ρ (tyShift n 0 S) = semTy (fun k => ρ (k + n)) S := by
            apply semTy_tyShift n 0 S (fun k => ρ (k + n)) ρ
            intro k; simp
          rw [hsh]
          funext x; apply propext
          exact ⟨phaseClosure_inc, semTy_isFact S (fun k => ρ (k + n)) x⟩
        · simp [tySubst, semTy, hlt, heq]
  | one => rfl
  | lolli A B ihA ihB => simp only [tySubst, semTy, ihA, ihB]
  | tensor A B ihA ihB => simp only [tySubst, semTy, ihA, ihB]
  | oplus A B ihA ihB => simp only [tySubst, semTy, ihA, ihB]
  | bang A ihA => simp only [tySubst, semTy, ihA]
  | forallTy A ihA =>
      funext x; apply propext
      have heq : ∀ Q : PhaseM → Prop,
          semTy (fun n => match n with | 0 => Q | j + 1 => ρ j) (tySubst (target + 1) S A) =
          semTy (fun n => match n with
            | 0 => Q
            | j + 1 => if j < target then ρ j
                else if j = target then semTy (fun k => ρ (k + target)) S else ρ (j - 1)) A := by
        intro Q
        rw [ihA (target + 1) S (fun n => match n with | 0 => Q | j + 1 => ρ j)]
        apply semTy_congr
        intro n
        cases n with
        | zero => simp
        | succ j =>
            if hlt : j < target then
              have hlt' : j + 1 < target + 1 := Nat.succ_lt_succ hlt
              simp [hlt, hlt']
            else if heq' : j = target then
              subst heq'; simp
            else
              have h1' : ¬ j + 1 < target + 1 := fun h => hlt (Nat.lt_of_succ_lt_succ h)
              have h2' : j + 1 ≠ target + 1 := fun h => heq' (Nat.succ.inj h)
              cases j with
              | zero =>
                  cases target with
                  | zero => exact False.elim (heq' rfl)
                  | succ _ => exact False.elim (hlt (Nat.zero_lt_succ _))
              | succ m => simp [hlt, heq', h1', h2']
      simp only [tySubst, semTy]
      exact ⟨fun hx Q => (heq Q) ▸ hx Q, fun hx Q => (heq Q).symm ▸ hx Q⟩

/-- Phase interpretation of an option-masked linear context `Γ` as the monoid sum of its active
entries. -/
def semCtx (ρ : Nat → PhaseM → Prop) : LinCtx → PhaseM → Prop
  | [] => fun x => x = pZero
  | none :: Γ => semCtx ρ Γ
  | some A :: Γ => pAddSet (semTy ρ A) (semCtx ρ Γ)

/-- Phase interpretation of a list of formula types as their pointwise monoid sum. -/
def semTyList (ρ : Nat → PhaseM → Prop) : List SLLTy → PhaseM → Prop
  | [] => fun x => x = pZero
  | A :: As => pAddSet (semTy ρ A) (semTyList ρ As)

private theorem semCtx_allNone (ρ : Nat → PhaseM → Prop) :
    ∀ {Γ : LinCtx} {x : PhaseM}, AllNone Γ → semCtx ρ Γ x → x = pZero := by
  intro Γ; induction Γ with
  | nil => intro _ _ hx; exact hx
  | cons o Γ ih =>
      cases o with
      | none => intro x hn hx; exact ih hn hx
      | some _ => intro _ hn _; exact False.elim hn

private theorem semCtx_isSingleton (ρ : Nat → PhaseM → Prop) :
    ∀ {Γ : LinCtx} {i : Nat} {A : SLLTy} {x : PhaseM},
      IsSingletonCtx Γ i A → semCtx ρ Γ x → semTy ρ A x
  | some _ :: _, 0, _, _, .head hn, ⟨a, b, rfl, ha, hb⟩ => by
      rw [semCtx_allNone ρ hn hb, pAdd_zero_right]; exact ha
  | none :: _, _ + 1, _, _, .tail hs, hx => semCtx_isSingleton ρ hs hx

private theorem semCtx_split (ρ : Nat → PhaseM → Prop) {Γ₁ Γ₂ Γ : LinCtx} {x : PhaseM}
    (hsp : CtxSplit Γ₁ Γ₂ Γ) (hx : semCtx ρ Γ x) :
    pAddSet (semCtx ρ Γ₁) (semCtx ρ Γ₂) x := by
  induction hsp generalizing x with
  | nil =>
      have hx0 : x = pZero := hx
      exact ⟨pZero, pZero, by simp [hx0, pAdd_zero_left], rfl, rfl⟩
  | cons he _ ih =>
      cases he with
      | none => exact ih hx
      | left _ =>
          obtain ⟨a, b, rfl, ha, hb⟩ := hx
          obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ih hb
          exact ⟨pAdd a b₁, b₂, (pAdd_assoc a b₁ b₂).symm, ⟨a, b₁, rfl, ha, hb₁⟩, hb₂⟩
      | right _ =>
          obtain ⟨a, b, rfl, ha, hb⟩ := hx
          obtain ⟨b₁, b₂, rfl, hb₁, hb₂⟩ := ih hb
          exact ⟨b₁, pAdd a b₂, by rw [← pAdd_assoc, pAdd_comm a b₁, pAdd_assoc],
            hb₁, ⟨a, b₂, rfl, ha, hb₂⟩⟩

private theorem semCtx_map_some (ρ : Nat → PhaseM → Prop) :
    ∀ (As : List SLLTy), semCtx ρ (As.map some) = semTyList ρ As
  | [] => rfl
  | A :: As => by simp [semCtx, semTyList, semCtx_map_some ρ As]

private theorem semCtx_tyShift0 (ρ : Nat → PhaseM → Prop) (P : PhaseM → Prop) :
    ∀ (Γ : LinCtx),
      semCtx (fun n => match n with | 0 => P | k + 1 => ρ k) (ctxTyShift0 Γ) = semCtx ρ Γ := by
  intro Γ; induction Γ with
  | nil => rfl
  | cons o Γ ih =>
      cases o with
      | none => exact ih
      | some A =>
          have hA : semTy (fun n => match n with | 0 => P | k + 1 => ρ k) (tyShift0 A) =
              semTy ρ A := by
            apply semTy_tyShift 1 0 A ρ
            intro n; simp
          change pAddSet _ (semCtx _ (ctxTyShift0 Γ)) = pAddSet (semTy ρ A) (semCtx ρ Γ)
          rw [hA, ih]

private theorem semCtx_replicate_append (ρ : Nat → PhaseM → Prop) (A : SLLTy) (Γ : LinCtx) :
    ∀ (r : Nat) (x : PhaseM),
      pAddSet (pPow (semTy ρ A) r) (semCtx ρ Γ) x →
      semCtx ρ (List.replicate r (some A) ++ Γ) x
  | 0, _, ⟨_, b, rfl, ha, hb⟩ => by
      simp [pPow] at ha; simp [ha, pAdd_zero_left, hb]
  | r + 1, _, ⟨_, b, rfl, ⟨a, ar, rfl, ha, har⟩, hb⟩ => by
      simp only [List.replicate_succ, List.cons_append, semCtx]
      exact ⟨a, pAdd ar b, pAdd_assoc a ar b, ha,
        semCtx_replicate_append ρ A Γ r _ ⟨ar, b, rfl, har, hb⟩⟩

private theorem semTyList_bang_pow (ρ : Nat → PhaseM → Prop) (r : Nat) :
    ∀ (As : List SLLTy) (x : PhaseM),
      semTyList ρ (As.map .bang) x → phaseClosure (pPow (semTyList ρ As) r) x
  | [], _, hx => by
      simp only [List.map_nil, semTyList] at hx; subst hx
      exact phaseClosure_inc (by
        induction r with
        | zero => rfl
        | succ k ih => exact ⟨pZero, pZero, (pAdd_zero_left _).symm, rfl, ih⟩)
  | A :: As, _, ⟨a, as, rfl, ha, has⟩ => by
      have h1 : phaseClosure (pPow (semTy ρ A) r) a := ha r
      have h2 : phaseClosure (pPow (semTyList ρ As) r) as := semTyList_bang_pow ρ r As as has
      have h3 := pAdd_closure_mem h1 h2
      exact phaseClosure_mono (pPow_pAddSet_sub (semTy ρ A) (semTyList ρ As) r) _ h3

/-- Soundness of the soft phase semantics: every derivable `SLL2` typing judgment `HasType Γ t A`
holds semantically in `(PhaseM, pAdd, pZero, Pole)`. -/
theorem sem_sound :
    (∀ {Γ t A}, HasType Γ t A → ∀ (ρ : Nat → PhaseM → Prop) (x : PhaseM),
      semCtx ρ Γ x → semTy ρ A x) ∧
    (∀ {Γ ts As}, HasTypeList Γ ts As → ∀ (ρ : Nat → PhaseM → Prop) (x : PhaseM),
      semCtx ρ Γ x → semTyList ρ As x) := by
  apply HasType.inductWithList
  · intro Γ i A hs ρ x hx; exact semCtx_isSingleton ρ hs hx
  · intro Γ hn ρ x hx; exact phaseClosure_inc (semCtx_allNone ρ hn hx)
  · intro Γ₁ Γ₂ Γ t u C hsp _ _ iht ihu ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact pAdd_closure_elim (semTy_isFact C ρ)
      (fun z y hz hy => by rw [hz, pAdd_zero_left]; exact ihu ρ y hy) (iht ρ a ha) hb
  · intro Γ A B u _ ihu ρ x hx a ha
    exact ihu ρ (pAdd a x) ⟨a, x, rfl, ha, hx⟩ |> fun h => by rwa [pAdd_comm] at h
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact ihu ρ a ha b (ihv ρ b hb)
  · intro Γ₁ Γ₂ Γ A B u v hsp _ _ ihu ihv ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact phaseClosure_inc ⟨a, b, rfl, ihu ρ a ha, ihv ρ b hb⟩
  · intro Γ₁ Γ₂ Γ A B C t u hsp _ _ iht ihu ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact pAdd_closure_elim (semTy_isFact C ρ)
      (fun z y ⟨p, q, hz, hp, hq⟩ hy => by
        rw [hz, pAdd_assoc]; exact ihu ρ _ ⟨p, pAdd q y, rfl, hp, ⟨q, y, rfl, hq, hy⟩⟩)
      (iht ρ a ha) hb
  · intro Γ A B t _ iht ρ x hx; exact phaseClosure_inc (Or.inl (iht ρ x hx))
  · intro Γ A B t _ iht ρ x hx; exact phaseClosure_inc (Or.inr (iht ρ x hx))
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ hsp _ _ _ _ iht ihenv ihu₁ ihu₂ ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    have hbe : semCtx ρ (As.map some) b := (semCtx_map_some ρ As).symm ▸ ihenv ρ b hb
    exact pAdd_closure_elim (semTy_isFact C ρ)
      (fun z y hz hy => match hz with
        | Or.inl h1 => ihu₁ ρ (pAdd z y) ⟨z, y, rfl, h1, hy⟩
        | Or.inr h2 => ihu₂ ρ (pAdd z y) ⟨z, y, rfl, h2, hy⟩)
      (iht ρ a ha) hbe
  · intro Γ A u _ ihu ρ x hx P
    exact ihu (fun n => match n with | 0 => P | k + 1 => ρ k) x
      ((semCtx_tyShift0 ρ P Γ).symm ▸ hx)
  · intro Γ A S u _ ihu ρ x hx
    rw [tySubst0, semTy_tySubst 0 A S ρ]
    have h1 := ihu ρ x hx (semTy ρ S)
    have hc := semTy_congr
      (ρ₁ := fun n => match n with | 0 => semTy ρ S | k + 1 => ρ k)
      (ρ₂ := fun n => if n < 0 then ρ n else if n = 0 then semTy (fun k => ρ (k + 0)) S else ρ (n - 1))
      (fun n => by cases n with | zero => simp | succ k => simp) A
    exact hc ▸ h1
  · intro Γ As B args v _ _ ihargs ihv ρ x hx r
    have hpow := semTyList_bang_pow ρ r As x (ihargs ρ x hx)
    have hsub : ∀ y, semTyList ρ As y → semTy ρ B y := fun y hy =>
      ihv ρ y ((semCtx_map_some ρ As).symm ▸ hy)
    exact phaseClosure_mono (pPow_mono hsub r) x hpow
  · intro Γ₁ Γ₂ Γ A C r z u hsp _ _ ihz ihu ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact pAdd_closure_elim (semTy_isFact C ρ)
      (fun s y hs hy => ihu ρ (pAdd s y) (semCtx_replicate_append ρ A Γ₂ r _ ⟨s, y, rfl, hs, hy⟩))
      (ihz ρ a ha r) hb
  · intro Γ hn ρ x hx; exact semCtx_allNone ρ hn hx
  · intro Γ₁ Γ₂ Γ t ts A As hsp _ _ iht ihts ρ x hx
    obtain ⟨a, b, rfl, ha, hb⟩ := semCtx_split ρ hsp hx
    exact ⟨a, b, rfl, iht ρ a ha, ihts ρ b hb⟩

/-- Distinguishing witness predicate `A₀ := { (b, k) | 1 ≤ b ∨ 1 ≤ k }` in `PhaseM`. -/
private def digWitnessPred (x : PhaseM) : Prop := 1 ≤ x.1 ∨ 1 ≤ x.2

private theorem digWitnessPred_isFact : IsFact digWitnessPred := by
  intro ⟨b, k⟩ hx
  have h1 : Pole (pAdd (b, k) (1, 0)) := by
    apply hx (1, 0)
    intro ⟨a, j⟩ ha
    simp only [digWitnessPred] at ha
    simp only [Pole, pAdd]
    rcases ha with ha | ha
    · left; exact Nat.add_le_add_left ha 1
    · cases a with
      | zero => right; exact ⟨rfl, by simpa only [Int.zero_add] using ha⟩
      | succ m => left; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) 1
  simp only [Pole, pAdd] at h1
  simp only [digWitnessPred]
  rcases h1 with h1 | ⟨_, h1b⟩
  · left; exact Nat.le_of_succ_le_succ h1
  · right; simpa only [Int.add_zero] using h1b

private theorem digWitnessPred_pPow_mem (r : Nat) (x : PhaseM)
    (hx : pPow (phaseClosure digWitnessPred) r x) :
    1 ≤ x.1 ∨ (r : Int) ≤ x.2 := by
  induction r generalizing x with
  | zero =>
      simp only [pPow] at hx; subst hx; right; exact Int.le_refl 0
  | succ m ih =>
      obtain ⟨a, b, rfl, ha, hb⟩ := hx
      have ha' : digWitnessPred a := digWitnessPred_isFact a ha
      have hb' := ih b hb
      simp only [digWitnessPred] at ha'
      simp only [pAdd]
      rcases ha' with ha' | ha'
      · left; exact Nat.le_trans ha' (Nat.le_add_right _ _)
      · rcases hb' with hb' | hb'
        · left; exact Nat.le_trans hb' (Nat.le_add_left _ _)
        · right
          have hsum := Int.add_le_add ha' hb'
          rw [Int.add_comm (1 : Int) (m : Int)] at hsum
          exact hsum

private theorem int_le_toNat_succ (k : Int) : k ≤ ((k.toNat : Int) + 1) := by
  cases k with
  | ofNat n =>
      show (n : Int) ≤ (n : Int) + 1
      exact Int.le.intro 1 rfl
  | negSucc n =>
      show Int.negSucc n ≤ 0 + 1
      exact Int.le_trans (Int.le_of_lt (Int.negSucc_lt_zero n)) (Int.le.intro 1 rfl)

private theorem digWitness_bang_fst_pos (x : PhaseM)
    (hx : semTy (fun _ => digWitnessPred) (.bang (.tvar 0)) x) : 1 ≤ x.1 := by
  cases x with
  | mk b k =>
      cases b with
      | succ m => exact Nat.succ_le_succ (Nat.zero_le m)
      | zero =>
          let r : Nat := k.toNat + 1
          have hy : phasePerp (pPow (phaseClosure digWitnessPred) r) (1, (1 : Int) - (r : Int)) := by
            intro z hz
            have hmem := digWitnessPred_pPow_mem r z hz
            simp only [Pole, pAdd]
            rcases hmem with h1 | h2
            · left; exact Nat.add_le_add_left h1 1
            · cases hz1 : z.1 with
              | succ m => left; exact Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le m)) 1
              | zero =>
                  right
                  refine ⟨rfl, ?_⟩
                  have hsub : (1 : Int) = ((1 : Int) - (r : Int)) + (r : Int) :=
                    (Int.sub_add_cancel 1 (r : Int)).symm
                  exact Int.le_trans (Int.le_of_eq hsub) (Int.add_le_add_left h2 _)
          have hpole := hx r (1, (1 : Int) - (r : Int)) hy
          simp only [Pole, pAdd] at hpole
          rcases hpole with hp | ⟨_, hp⟩
          · exact False.elim (Nat.not_le_of_lt (Nat.lt_succ_self 1) hp)
          · have hle : k ≤ (r : Int) := by
              change k ≤ ((k.toNat + 1 : Nat) : Int)
              rw [Int.natCast_add, Int.natCast_one]
              exact int_le_toNat_succ k
            have h1 : k + ((1 : Int) - (r : Int)) ≤ (r : Int) + ((1 : Int) - (r : Int)) :=
              Int.add_le_add_right hle _
            rw [Int.add_comm (r : Int), Int.sub_add_cancel] at h1
            have hlt : k ≤ (k.toNat : Int) := by
              cases k with
              | ofNat n => exact Int.le_refl _
              | negSucc n => exact Int.le_of_lt (Int.negSucc_lt_zero n)
            have hstrict : k + ((1 : Int) - (r : Int)) ≤ 0 := by
              have h2 := Int.add_le_add_right hlt ((1 : Int) - (r : Int))
              have hr : (r : Int) = (k.toNat : Int) + 1 := by
                change ((k.toNat + 1 : Nat) : Int) = _; rw [Int.natCast_add, Int.natCast_one]
              rw [hr] at h2
              have hzero : (k.toNat : Int) + ((1 : Int) - ((k.toNat : Int) + 1)) = 0 := by
                rw [Int.sub_eq_add_neg, Int.neg_add, ← Int.add_assoc, Int.add_comm (k.toNat : Int) 1,
                  Int.add_assoc, ← Int.add_assoc (k.toNat : Int), Int.add_right_neg, Int.zero_add,
                  Int.add_right_neg]
              rwa [hzero] at h2
            have h10 : (1 : Int) ≤ 0 := Int.le_trans hp hstrict
            cases h10

private theorem digWitness_one_zero_in_bang :
    semTy (fun _ => digWitnessPred) (.bang (.tvar 0)) (1, 0) := by
  intro r y hy
  cases r with
  | zero =>
      have hy0 : Pole y := by simpa [pAdd_zero_right] using hy pZero rfl
      simp only [Pole, pAdd] at hy0 ⊢
      rcases hy0 with hy0 | ⟨hy1, _⟩
      · left; omega
      · left; omega
  | succ m =>
      have h01 : phaseClosure digWitnessPred (0, 1) := phaseClosure_inc (Or.inr (by omega))
      have h0r : ∀ j : Nat, pPow (phaseClosure digWitnessPred) j (0, (j : Int)) := by
        intro j; induction j with
        | zero => rfl
        | succ t iht =>
            refine ⟨(0, 1), (0, (t : Int)), ?_, h01, iht⟩
            simp [pAdd]; omega
      have hpy := hy (0, ((m + 1 : Nat) : Int)) (h0r (m + 1))
      simp only [Pole, pAdd] at hpy ⊢
      rcases hpy with hpy | ⟨hpy1, _⟩
      · left; omega
      · left; omega

private theorem digWitness_one_zero_not_in_pair_bang :
    ¬ phaseClosure (pAddSet (semTy (fun _ => digWitnessPred) (.bang (.tvar 0)))
      (semTy (fun _ => digWitnessPred) (.bang (.tvar 0)))) (1, 0) := by
  intro hmem
  have hy : phasePerp (pAddSet (semTy (fun _ => digWitnessPred) (.bang (.tvar 0)))
      (semTy (fun _ => digWitnessPred) (.bang (.tvar 0)))) pZero := by
    rintro z ⟨a, b, rfl, ha, hb⟩
    have ha1 := digWitness_bang_fst_pos a ha
    have hb1 := digWitness_bang_fst_pos b hb
    simp only [Pole, pAdd, pZero]
    left; omega
  have hpole := hmem pZero hy
  simp only [Pole, pAdd, pZero] at hpole
  rcases hpole with hp | ⟨_, hp⟩ <;> omega

/-- **Unprovability of Digging in `SLL2` (`sll_cannot_type_digging`):**
There is NO closed `SLL2` proof term of the full Linear Logic digging axiom `∀α, !α ⊸ !!α`. -/
theorem sll_cannot_type_digging :
    ¬ ∃ t : SLLTerm, HasType [] t (.forallTy (.lolli (.bang (.tvar 0)) (.bang (.bang (.tvar 0))))) := by
  rintro ⟨t, ht⟩
  have hsem := sem_sound.1 ht (fun _ => digWitnessPred) pZero rfl digWitnessPred
  have h10 : semTy (fun n => match n with | 0 => digWitnessPred | _ + 1 => digWitnessPred)
      (.bang (.bang (.tvar 0))) (1, 0) := by
    have h := hsem (1, 0)
    have hcongr := semTy_congr (ρ₁ := fun n => match n with | 0 => digWitnessPred | _ + 1 => digWitnessPred)
      (ρ₂ := fun _ => digWitnessPred) (fun n => by cases n <;> rfl)
    rw [pAdd_zero_left] at h
    exact h (by rw [hcongr (.bang (.tvar 0))]; exact digWitness_one_zero_in_bang)
  have hcongr := semTy_congr (ρ₁ := fun n => match n with | 0 => digWitnessPred | _ + 1 => digWitnessPred)
    (ρ₂ := fun _ => digWitnessPred) (fun n => by cases n <;> rfl)
  rw [hcongr (.bang (.bang (.tvar 0)))] at h10
  have h2 := h10 2
  apply digWitness_one_zero_not_in_pair_bang
  exact phaseClosure_mono (fun z hz => by
    obtain ⟨a, b, rfl, ha, ⟨c, d, rfl, hc, hd⟩⟩ := hz
    simp only [pPow] at hd; subst hd
    rw [pAdd_zero_right]
    exact ⟨a, c, rfl, ha, hc⟩) (1, 0) h2

/-- **Unprovability of Contraction in `SLL2` (`sll_cannot_type_contraction`):**
There is NO closed `SLL2` proof term of unrestricted contraction `∀α, !α ⊸ (!α ⊗ !α)`. -/
theorem sll_cannot_type_contraction :
    ¬ ∃ t : SLLTerm, HasType [] t
      (.forallTy (.lolli (.bang (.tvar 0)) (.tensor (.bang (.tvar 0)) (.bang (.tvar 0))))) := by
  rintro ⟨t, ht⟩
  have hsem := sem_sound.1 ht (fun _ => digWitnessPred) pZero rfl digWitnessPred
  have hcongr := semTy_congr (ρ₁ := fun n => match n with | 0 => digWitnessPred | _ + 1 => digWitnessPred)
    (ρ₂ := fun _ => digWitnessPred) (fun n => by cases n <;> rfl)
  have h10 := hsem (1, 0) (by rw [hcongr (.bang (.tvar 0))]; exact digWitness_one_zero_in_bang)
  rw [pAdd_zero_left, hcongr (.tensor (.bang (.tvar 0)) (.bang (.tvar 0)))] at h10
  exact digWitness_one_zero_not_in_pair_bang h10

/-! ### Part 6B: Digging Extension (`SLLDigTerm`) and `2^n` Exponential Blowup Obstruction -/

/-- Minimal extension of the `SLL2` proof-term calculus with the full Linear Logic digging
constructor `dig : !A ⊸ !!A`. -/
inductive SLLDigTerm : Type
  | var (idx : Nat)
  | unitVal
  | lam (body : SLLDigTerm)
  | app (fn arg : SLLDigTerm)
  | promote (args : List SLLDigTerm) (body : SLLDigTerm)
  | letBang (r : Nat) (scrut body : SLLDigTerm)
  | dig (scrut : SLLDigTerm)
  deriving Repr

mutual
/-- AST size of an `SLLDigTerm`. -/
def digTermSize : SLLDigTerm → Nat
  | .var _ => 1
  | .unitVal => 1
  | .lam u => digTermSize u + 1
  | .app u v => digTermSize u + digTermSize v + 1
  | .promote args v => digTermSizeList args + digTermSize v + 1
  | .letBang _ z u => digTermSize z + digTermSize u + 1
  | .dig t => digTermSize t + 1

/-- Sum of AST sizes across a list of `SLLDigTerm`s. -/
def digTermSizeList : List SLLDigTerm → Nat
  | [] => 0
  | t :: ts => digTermSize t + digTermSizeList ts
end

mutual
/-- Modal box depth of an `SLLDigTerm`. -/
def digBoxDepth : SLLDigTerm → Nat
  | .var _ => 0
  | .unitVal => 0
  | .lam u => digBoxDepth u
  | .app u v => Nat.max (digBoxDepth u) (digBoxDepth v)
  | .promote args v => Nat.max (digBoxDepthList args) (digBoxDepth v + 1)
  | .letBang _ z u => Nat.max (digBoxDepth z) (digBoxDepth u)
  | .dig t => digBoxDepth t

/-- Maximum modal box depth across a list of `SLLDigTerm`s. -/
def digBoxDepthList : List SLLDigTerm → Nat
  | [] => 0
  | t :: ts => Nat.max (digBoxDepth t) (digBoxDepthList ts)
end

mutual
/-- Maximum multiplexing rank appearing in an `SLLDigTerm`. -/
def digMaxRank : SLLDigTerm → Nat
  | .var _ => 0
  | .unitVal => 0
  | .lam u => digMaxRank u
  | .app u v => Nat.max (digMaxRank u) (digMaxRank v)
  | .promote args v => Nat.max (digMaxRankList args) (digMaxRank v)
  | .letBang r z u => Nat.max r (Nat.max (digMaxRank z) (digMaxRank u))
  | .dig t => digMaxRank t

/-- Maximum multiplexing rank across a list of `SLLDigTerm`s. -/
def digMaxRankList : List SLLDigTerm → Nat
  | [] => 0
  | t :: ts => Nat.max (digMaxRank t) (digMaxRankList ts)
end

mutual
/-- Variable renaming on `SLLDigTerm`. -/
def digRename (ρ : Nat → Nat) : SLLDigTerm → SLLDigTerm
  | .var i => .var (ρ i)
  | .unitVal => .unitVal
  | .lam u => .lam (digRename (liftRen 1 ρ) u)
  | .app u v => .app (digRename ρ u) (digRename ρ v)
  | .promote args v => .promote (digRenameList ρ args) v
  | .letBang r z u => .letBang r (digRename ρ z) (digRename (liftRen r ρ) u)
  | .dig t => .dig (digRename ρ t)

/-- Variable renaming on lists of `SLLDigTerm`s. -/
def digRenameList (ρ : Nat → Nat) : List SLLDigTerm → List SLLDigTerm
  | [] => []
  | t :: ts => digRename ρ t :: digRenameList ρ ts
end

/-- Lift a parallel `SLLDigTerm` substitution under `k` newly bound linear variables. -/
def digLiftSubst (k : Nat) (σ : Nat → SLLDigTerm) (x : Nat) : SLLDigTerm :=
  if x < k then .var x else digRename (· + k) (σ (x - k))

mutual
/-- Parallel substitution on `SLLDigTerm`. -/
def digSubst (σ : Nat → SLLDigTerm) : SLLDigTerm → SLLDigTerm
  | .var i => σ i
  | .unitVal => .unitVal
  | .lam u => .lam (digSubst (digLiftSubst 1 σ) u)
  | .app u v => .app (digSubst σ u) (digSubst σ v)
  | .promote args v => .promote (digSubstList σ args) v
  | .letBang r z u => .letBang r (digSubst σ z) (digSubst (digLiftSubst r σ) u)
  | .dig t => .dig (digSubst σ t)

/-- Parallel substitution on lists of `SLLDigTerm`s. -/
def digSubstList (σ : Nat → SLLDigTerm) : List SLLDigTerm → List SLLDigTerm
  | [] => []
  | t :: ts => digSubst σ t :: digSubstList σ ts
end

/-- Single-variable substitution `u[v / var 0]` on `SLLDigTerm`. -/
def digSubst1 (v u : SLLDigTerm) : SLLDigTerm :=
  digSubst (fun x => match x with | 0 => v | n + 1 => .var n) u

/-- Closed `r`-copy substitution `u[v / var 0, ..., v / var (r-1)]` on `SLLDigTerm`. -/
def digSubstBang (r : Nat) (v u : SLLDigTerm) : SLLDigTerm :=
  digSubst (fun x => if x < r then v else .var (x - r)) u

mutual
/-- Linear typing judgment `HasTypeDig Γ t A` for `SLL2` extended with `dig : !A ⊸ !!A`. -/
inductive HasTypeDig : LinCtx → SLLDigTerm → SLLTy → Prop
  | var {Γ : LinCtx} {i : Nat} {A : SLLTy} :
      IsSingletonCtx Γ i A → HasTypeDig Γ (.var i) A
  | unitI {Γ : LinCtx} : AllNone Γ → HasTypeDig Γ .unitVal .one
  | lam {Γ : LinCtx} {A B : SLLTy} {u : SLLDigTerm} :
      HasTypeDig (some A :: Γ) u B → HasTypeDig Γ (.lam u) (.lolli A B)
  | app {Γ₁ Γ₂ Γ : LinCtx} {A B : SLLTy} {u v : SLLDigTerm} :
      CtxSplit Γ₁ Γ₂ Γ → HasTypeDig Γ₁ u (.lolli A B) → HasTypeDig Γ₂ v A →
      HasTypeDig Γ (.app u v) B
  | softProm {Γ : LinCtx} {As : List SLLTy} {B : SLLTy}
      {args : List SLLDigTerm} {v : SLLDigTerm} :
      HasTypeDigList Γ args (As.map .bang) → HasTypeDig (As.map some) v B →
      HasTypeDig Γ (.promote args v) (.bang B)
  | multiplex (r : Nat) {Γ₁ Γ₂ Γ : LinCtx} {A C : SLLTy} {z u : SLLDigTerm} :
      CtxSplit Γ₁ Γ₂ Γ → HasTypeDig Γ₁ z (.bang A) →
      HasTypeDig (List.replicate r (some A) ++ Γ₂) u C →
      HasTypeDig Γ (.letBang r z u) C
  | digI {Γ : LinCtx} {A : SLLTy} {t : SLLDigTerm} :
      HasTypeDig Γ t (.bang A) → HasTypeDig Γ (.dig t) (.bang (.bang A))

/-- Linear typing judgment for argument lists in `SLLDigTerm`. -/
inductive HasTypeDigList : LinCtx → List SLLDigTerm → List SLLTy → Prop
  | nil {Γ : LinCtx} : AllNone Γ → HasTypeDigList Γ [] []
  | cons {Γ₁ Γ₂ Γ : LinCtx} {t : SLLDigTerm} {ts : List SLLDigTerm} {A : SLLTy} {As : List SLLTy} :
      CtxSplit Γ₁ Γ₂ Γ → HasTypeDig Γ₁ t A → HasTypeDigList Γ₂ ts As →
      HasTypeDigList Γ (t :: ts) (A :: As)
end

/-- One-step cut-elimination relation `SLLDigStep` for `SLL2 + dig`, including `betaDig`
(`dig (promote [] v) → promote [] (promote [] v)`) and promotion-box absorption `betaPromMerge`
(`promote [promote [] y] body → promote [] (digSubst1 y body)`). -/
inductive SLLDigStep : SLLDigTerm → SLLDigTerm → Prop
  | betaLam (u v : SLLDigTerm) : SLLDigStep (.app (.lam u) v) (digSubst1 v u)
  | betaBang (r : Nat) (v u : SLLDigTerm) :
      SLLDigStep (.letBang r (.promote [] v) u) (digSubstBang r v u)
  | betaDig (v : SLLDigTerm) :
      SLLDigStep (.dig (.promote [] v)) (.promote [] (.promote [] v))
  | betaPromMerge (y body : SLLDigTerm) :
      SLLDigStep (.promote [.promote [] y] body) (.promote [] (digSubst1 y body))
  | stepAppL {u u' v : SLLDigTerm} : SLLDigStep u u' → SLLDigStep (.app u v) (.app u' v)
  | stepAppR {u v v' : SLLDigTerm} : SLLDigStep v v' → SLLDigStep (.app u v) (.app u v')
  | stepPromArg1 {a a' v : SLLDigTerm} :
      SLLDigStep a a' → SLLDigStep (.promote [a] v) (.promote [a'] v)
  | stepPromBody {args : List SLLDigTerm} {v v' : SLLDigTerm} :
      SLLDigStep v v' → SLLDigStep (.promote args v) (.promote args v')
  | stepBangScrut {r : Nat} {z z' u : SLLDigTerm} :
      SLLDigStep z z' → SLLDigStep (.letBang r z u) (.letBang r z' u)

/-- Exact `n`-step reduction relation `SLLDigSteps t n t'` in `SLL2 + dig`. -/
inductive SLLDigSteps : SLLDigTerm → Nat → SLLDigTerm → Prop
  | refl (t : SLLDigTerm) : SLLDigSteps t 0 t
  | step {t₁ t₂ t₃ : SLLDigTerm} {n : Nat} :
      SLLDigStep t₁ t₂ → SLLDigSteps t₂ n t₃ → SLLDigSteps t₁ (n + 1) t₃

private theorem sllDigSteps_trans {t₁ t₂ t₃ : SLLDigTerm} {m n : Nat}
    (h₁ : SLLDigSteps t₁ m t₂) (h₂ : SLLDigSteps t₂ n t₃) : SLLDigSteps t₁ (m + n) t₃ := by
  induction h₁ with
  | refl => simpa using h₂
  | step hs _ ih =>
      rw [Nat.succ_add]
      exact .step hs (ih h₂)

private theorem sllDigSteps_appR {u v v' : SLLDigTerm} {n : Nat}
    (h : SLLDigSteps v n v') : SLLDigSteps (.app u v) n (.app u v') := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.stepAppR hs) ih

private theorem sllDigSteps_bangScrut {r : Nat} {z z' u : SLLDigTerm} {n : Nat}
    (h : SLLDigSteps z n z') : SLLDigSteps (.letBang r z u) n (.letBang r z' u) := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (.stepBangScrut hs) ih

/-- **Digging Breaks Box-Depth Stratification (`digging_breaks_boxDepth_stratification`):**
In `SLL2 + dig`, the closed well-typed term `dig (promote [] unitVal) : !!1` has modal box depth
`1`, yet reduces in one `betaDig` step to `promote [] (promote [] unitVal)` of modal box depth `2`,
directly violating `sllStep_boxDepth_le`. -/
theorem digging_breaks_boxDepth_stratification :
    ∃ t t' : SLLDigTerm,
      HasTypeDig [] t (.bang (.bang .one)) ∧
      SLLDigStep t t' ∧
      digBoxDepth t < digBoxDepth t' := by
  refine ⟨.dig (.promote [] .unitVal), .promote [] (.promote [] .unitVal), ?_, .betaDig _, by decide⟩
  exact .digI (.softProm (As := []) (.nil trivial) (.unitI trivial))

/-- Constant-size (`O(1)`) doubling combinator `digDouble : !(1 ⊸ 1) ⊸ !(1 ⊸ 1)` definable in
`SLL2 + dig` at fixed modal box depth `1` and multiplexing rank `2`. -/
def digDouble : SLLDigTerm :=
  .lam (.promote [.dig (.var 0)]
    (.letBang 2 (.var 0)
      (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))

/-- Linear-size (`O(n)`) iterated application of `digDouble` to `promote [] (λx. x)`. -/
def iterDigDouble : Nat → SLLDigTerm
  | 0 => .promote [] (.lam (.var 0))
  | n + 1 => .app digDouble (iterDigDouble n)

/-- Closed `SLL2 + dig` term `digExpTerm n : 1` of linear size `O(n)`, constant box depth `1`,
and constant multiplexing rank `2` whose normalization requires at least `2^n` reduction steps. -/
def digExpTerm (n : Nat) : SLLDigTerm :=
  .letBang 1 (iterDigDouble n) (.app (.var 0) .unitVal)

/-- Syntactic `2^n`-fold self-composition of `λx. x` produced by reducing `iterDigDouble n`. -/
def compPowDig : Nat → SLLDigTerm
  | 0 => .lam (.var 0)
  | n + 1 => .lam (.app (compPowDig n) (.app (compPowDig n) (.var 0)))

private theorem digRename_compPowDig (n : Nat) (ρ : Nat → Nat) :
    digRename ρ (compPowDig n) = compPowDig n := by
  induction n generalizing ρ with
  | zero => simp [compPowDig, digRename, liftRen]
  | succ k ih =>
      simp [compPowDig, digRename, liftRen, ih]

private theorem digSubst_compPowDig (n : Nat) (σ : Nat → SLLDigTerm) :
    digSubst σ (compPowDig n) = compPowDig n := by
  induction n generalizing σ with
  | zero => simp [compPowDig, digSubst, digLiftSubst]
  | succ k ih =>
      simp [compPowDig, digSubst, digLiftSubst, ih]

private theorem digDouble_hasType :
    HasTypeDig [] digDouble (.lolli (.bang (.lolli .one .one)) (.bang (.lolli .one .one))) := by
  let T := SLLTy.lolli .one .one
  refine .lam (.softProm (As := [.bang T]) ?_ ?_)
  · exact .cons (.cons (.left (.bang T)) .nil)
      (.digI (.var (.head trivial))) (.nil (show AllNone [none] from trivial))
  · refine .multiplex 2 (.cons (.left (.bang T)) .nil) (.var (.head trivial)) (.lam ?_)
    have hsp₁ : CtxSplit [none, none, some T, none] [some .one, some T, none, none]
        [some .one, some T, some T, none] :=
      .cons (.right .one) (.cons (.right T) (.cons (.left T) (.cons .none .nil)))
    have hsp₂ : CtxSplit [none, some T, none, none] [some .one, none, none, none]
        [some .one, some T, none, none] :=
      .cons (.right .one) (.cons (.left T) (.cons .none (.cons .none .nil)))
    exact .app hsp₁ (.var (.tail (.tail (.head (show AllNone [none] from trivial)))))
      (.app hsp₂ (.var (.tail (.head (show AllNone [none, none] from trivial))))
        (.var (.head (show AllNone [none, none, none] from trivial))))

private theorem iterDigDouble_hasType (n : Nat) :
    HasTypeDig [] (iterDigDouble n) (.bang (.lolli .one .one)) := by
  induction n with
  | zero => exact .softProm (As := []) (.nil trivial) (.lam (.var (.head trivial)))
  | succ k ih => exact .app .nil digDouble_hasType ih

private theorem digExpTerm_hasType (n : Nat) : HasTypeDig [] (digExpTerm n) .one := by
  refine .multiplex 1 .nil (iterDigDouble_hasType n) ?_
  exact .app (.cons (.left (.lolli .one .one)) .nil)
    (.var (.head trivial)) (.unitI (show AllNone [none] from trivial))

private theorem digExpTerm_metrics (n : Nat) :
    digTermSize (digExpTerm n) = 13 * n + 7 ∧
      digBoxDepth (digExpTerm n) = 1 ∧
      digMaxRank (digExpTerm n) ≤ 2 := by
  have hiter : ∀ k : Nat,
      digTermSize (iterDigDouble k) = 13 * k + 3 ∧
      digBoxDepth (iterDigDouble k) = 1 ∧
      digMaxRank (iterDigDouble k) ≤ 2 := by
    intro k; induction k with
    | zero => exact ⟨rfl, rfl, by decide⟩
    | succ m ih =>
        refine ⟨?_, ?_, ?_⟩
        · simp only [iterDigDouble, digTermSize, digDouble, digTermSizeList, ih.1]; omega
        · simp only [iterDigDouble, digBoxDepth, digDouble, digBoxDepthList, ih.2.1]; decide
        · simp only [iterDigDouble, digMaxRank, digDouble, digMaxRankList]
          have h2 : digMaxRank (iterDigDouble m) ≤ 2 := ih.2.2
          exact Nat.max_le.mpr ⟨by decide, h2⟩
  obtain ⟨hs, hd, hr⟩ := hiter n
  refine ⟨by simp only [digExpTerm, digTermSize, hs],
    by simp only [digExpTerm, digBoxDepth, hd]; decide,
    by simp only [digExpTerm, digMaxRank]
       exact Nat.max_le.mpr ⟨by decide, Nat.max_le.mpr ⟨hr, by decide⟩⟩⟩

private theorem iterDigDouble_reduces (n : Nat) :
    ∃ m : Nat, SLLDigSteps (iterDigDouble n) m (.promote [] (compPowDig n)) := by
  induction n with
  | zero => exact ⟨0, .refl _⟩
  | succ k ih =>
      obtain ⟨m, hm⟩ := ih
      have h1 : SLLDigSteps (iterDigDouble (k + 1)) m
          (.app digDouble (.promote [] (compPowDig k))) := sllDigSteps_appR hm
      have h2 : SLLDigStep (.app digDouble (.promote [] (compPowDig k)))
          (.promote [.dig (.promote [] (compPowDig k))]
            (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))) := by
        simpa [digDouble, digSubst1, digSubst, digSubstList] using
          SLLDigStep.betaLam
            (.promote [.dig (.var 0)]
              (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))
            (.promote [] (compPowDig k))
      have h3 : SLLDigStep
          (.promote [.dig (.promote [] (compPowDig k))]
            (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))
          (.promote [.promote [] (.promote [] (compPowDig k))]
            (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))) :=
        .stepPromArg1 (.betaDig (compPowDig k))
      have h4 : SLLDigStep
          (.promote [.promote [] (.promote [] (compPowDig k))]
            (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))
          (.promote []
            (.letBang 2 (.promote [] (compPowDig k))
              (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))) := by
        simpa [digSubst1, digSubst, digLiftSubst, digRename] using
          SLLDigStep.betaPromMerge (.promote [] (compPowDig k))
            (.letBang 2 (.var 0) (.lam (.app (.var 2) (.app (.var 1) (.var 0)))))
      have h5 : SLLDigStep
          (.promote []
            (.letBang 2 (.promote [] (compPowDig k))
              (.lam (.app (.var 2) (.app (.var 1) (.var 0))))))
          (.promote [] (compPowDig (k + 1))) := by
        have hb := SLLDigStep.betaBang 2 (compPowDig k)
          (.lam (.app (.var 2) (.app (.var 1) (.var 0))))
        have hsub : digSubstBang 2 (compPowDig k)
            (.lam (.app (.var 2) (.app (.var 1) (.var 0)))) = compPowDig (k + 1) := by
          simp [digSubstBang, digSubst, digLiftSubst, digRename_compPowDig, compPowDig]
        rw [hsub] at hb
        exact .stepPromBody hb
      exact ⟨m + 4, sllDigSteps_trans h1 (.step h2 (.step h3 (.step h4 (.step h5 (.refl _)))))⟩

private theorem compPowDig_app_unit_steps (n : Nat) :
    ∃ k : Nat, 2 ^ n ≤ k ∧ SLLDigSteps (.app (compPowDig n) .unitVal) k .unitVal := by
  induction n with
  | zero =>
      refine ⟨1, Nat.le_refl 1, .step ?_ (.refl _)⟩
      simpa [compPowDig, digSubst1, digSubst] using SLLDigStep.betaLam (.var 0) .unitVal
  | succ m ih =>
      obtain ⟨k, hk, hsteps⟩ := ih
      have h1 : SLLDigStep (.app (compPowDig (m + 1)) .unitVal)
          (.app (compPowDig m) (.app (compPowDig m) .unitVal)) := by
        have hsub : digSubst1 .unitVal (.app (compPowDig m) (.app (compPowDig m) (.var 0))) =
            .app (compPowDig m) (.app (compPowDig m) .unitVal) := by
          simp [digSubst1, digSubst, digSubst_compPowDig]
        rw [← hsub]
        exact .betaLam _ _
      have h2 := sllDigSteps_appR (u := compPowDig m) hsteps
      refine ⟨k + k + 1, ?_, .step h1 (sllDigSteps_trans h2 hsteps)⟩
      rw [Nat.pow_succ]; omega

/-- **Digging Exponential Blowup Obstruction (`digging_yields_exponential_blowup`):**
Adding full Linear Logic digging `dig : !A ⊸ !!A` breaks Lafont's polynomial normalization bound
even at constant modal box depth `1` and constant multiplexing rank `2`: for every `n : Nat`,
the closed well-typed `SLL2 + dig` term `digExpTerm n : 1` has linear size `13 * n + 7`, box depth
`1`, and rank `≤ 2`, yet reduces to `unitVal` in at least `2 ^ n` steps. -/
theorem digging_yields_exponential_blowup (n : Nat) :
    HasTypeDig [] (digExpTerm n) .one ∧
      digTermSize (digExpTerm n) = 13 * n + 7 ∧
      digBoxDepth (digExpTerm n) = 1 ∧
      digMaxRank (digExpTerm n) ≤ 2 ∧
      ∃ k : Nat, 2 ^ n ≤ k ∧ SLLDigSteps (digExpTerm n) k .unitVal := by
  obtain ⟨hs, hd, hr⟩ := digExpTerm_metrics n
  obtain ⟨m, hm⟩ := iterDigDouble_reduces n
  obtain ⟨k, hk, hsteps⟩ := compPowDig_app_unit_steps n
  have h1 : SLLDigSteps (digExpTerm n) m
      (.letBang 1 (.promote [] (compPowDig n)) (.app (.var 0) .unitVal)) :=
    sllDigSteps_bangScrut hm
  have h2 : SLLDigStep (.letBang 1 (.promote [] (compPowDig n)) (.app (.var 0) .unitVal))
      (.app (compPowDig n) .unitVal) := by
    simpa [digSubstBang, digSubst] using
      SLLDigStep.betaBang 1 (compPowDig n) (.app (.var 0) .unitVal)
  refine ⟨digExpTerm_hasType n, hs, hd, hr, m + (k + 1), by omega,
    sllDigSteps_trans h1 (.step h2 hsteps)⟩

/-! ## Section 7: Confluence and Unique Normal Forms (`sllSteps_unique_nf`) -/

private theorem sllStepList_length_eq : ∀ {ts ts' : List SLLTerm}, SLLStepList ts ts' → ts'.length = ts.length
  | _, _, .head _ => rfl
  | _, _, .tail hs => congrArg Nat.succ (sllStepList_length_eq hs)

private theorem sllStepList_getElem_join : ∀ {ts ts' : List SLLTerm}, SLLStepList ts ts' →
    ∀ i : Nat, ∃ n, SLLSteps (ts[i]?.getD (.var 0)) n (ts'[i]?.getD (.var 0))
  | _, _, .head hs, 0 => ⟨1, sllSteps_single hs⟩
  | _, _, .head _, _ + 1 => ⟨0, .refl _⟩
  | _, _, .tail _, 0 => ⟨0, .refl _⟩
  | _, _, .tail hs, j + 1 => sllStepList_getElem_join hs j

private theorem hasType_closedAt_fpe {Γ : LinCtx} {t : SLLTerm} {A : SLLTy}
    (h : HasType Γ t A) : closedAt Γ.length t = true :=
  (hasType_occCount_and_closed.1 h).2

private theorem wrapLetBangs_commApp (r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (core v : SLLTerm),
      SLLSteps (.app (wrapLetBangs r depth args core) v) args.length
        (wrapLetBangs r depth args (.app core (rename (· + args.length * r) v)))
  | _, [], core, v => by simp [wrapLetBangs, rename_id_all.1]; exact .refl _
  | depth, s :: rest, core, v => by
      have ih := wrapLetBangs_commApp r (depth + 1) rest core (rename (· + r) v)
      have hren : rename (· + rest.length * r) (rename (· + r) v) =
          rename (· + (rest.length + 1) * r) v := by
        rw [rename_comp_all.1]; apply rename_congr.1; intro x; rw [Nat.add_mul, Nat.one_mul]; omega
      rw [hren] at ih
      exact .step .commBangApp (sllSteps_bangBody ih)

private theorem wrapLetBangs_commPair (r : Nat) :
    ∀ (depth : Nat) (args : List SLLTerm) (core w : SLLTerm),
      SLLSteps (.letPair (wrapLetBangs r depth args core) w) args.length
        (wrapLetBangs r depth args (.letPair core (rename (liftRen 2 (· + args.length * r)) w)))
  | _, [], core, w => by
      have hid : rename (liftRen 2 (· + 0)) w = w := by
        have h : (liftRen 2 (· + 0)) = (fun x => x) := by funext x; simp only [liftRen]; split <;> omega
        rw [h, rename_id_all.1]
      simp only [wrapLetBangs, List.length_nil, Nat.zero_mul, hid]; exact .refl _
  | depth, s :: rest, core, w => by
      have ih := wrapLetBangs_commPair r (depth + 1) rest core (rename (liftRen 2 (· + r)) w)
      have hren : rename (liftRen 2 (· + rest.length * r)) (rename (liftRen 2 (· + r)) w) =
          rename (liftRen 2 (· + (rest.length + 1) * r)) w := by
        rw [rename_comp_all.1]; apply rename_congr.1; intro x
        simp only [Function.comp_apply, liftRen]
        by_cases hx : x < 2
        · simp [hx]
        · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
            show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, Nat.add_mul, Nat.one_mul]; omega
      rw [hren] at ih
      exact .step .commBangPair (sllSteps_bangBody ih)

private theorem occCount_rename_miss_all :
    (∀ (t : SLLTerm) (ρ : Nat → Nat) (y : Nat), (∀ x, ρ x ≠ y) → occCount y (rename ρ t) = 0) ∧
    (∀ (ts : List SLLTerm) (ρ : Nat → Nat) (y : Nat), (∀ x, ρ x ≠ y) → occCountList y (renameList ρ ts) = 0) :=
  SLLTerm.inductWithList
    (fun x ρ y h => by simp [rename, occCount, beq_false_of_ne (fun he => h x he.symm)])
    (fun _ _ _ => rfl)
    (fun _ _ iht ihu ρ y h => by simp [rename, occCount, iht ρ y h, ihu ρ y h])
    (fun _ ihu ρ y h => ihu (liftRen 1 ρ) (y + 1) fun x => by
      simp only [liftRen]; split
      · omega
      · exact fun he => h (x - 1) (by omega))
    (fun _ _ ihu ihv ρ y h => by simp [rename, occCount, ihu ρ y h, ihv ρ y h])
    (fun _ _ ihu ihv ρ y h => by simp [rename, occCount, ihu ρ y h, ihv ρ y h])
    (fun _ _ iht ihu ρ y h => by
      simp only [rename, occCount, iht ρ y h, Nat.zero_add]
      exact ihu (liftRen 2 ρ) (y + 2) fun x => by
        simp only [liftRen]; split
        · omega
        · exact fun he => h (x - 2) (by omega))
    (fun _ iht ρ y h => iht ρ y h) (fun _ iht ρ y h => iht ρ y h)
    (fun _ _ _ _ ihe iht _ _ ρ y h => by simp [rename, occCount, ihe ρ y h, iht ρ y h])
    (fun _ ihu ρ y h => ihu ρ y h) (fun _ ihu ρ y h => ihu ρ y h)
    (fun _ _ iha _ ρ y h => iha ρ y h)
    (fun r _ _ ihz ihu ρ y h => by
      simp only [rename, occCount, ihz ρ y h, Nat.zero_add]
      exact ihu (liftRen r ρ) (y + r) fun x => by
        simp only [liftRen]; split
        · omega
        · exact fun he => h (x - r) (by omega))
    (fun _ _ _ => rfl)
    (fun _ _ iht ihts ρ y h => by simp [renameList, occCountList, iht ρ y h, ihts ρ y h])

private theorem join_commApp_betaBang {r : Nat} {args : List SLLTerm} {p u v : SLLTerm}
    (hr : ∀ j < r, occCount j u ≤ 1) (hc : closedAt args.length p = true) :
    ∃ t₃ m₁ m₂, SLLSteps (.letBang r (.promote args p) (.app u (rename (· + r) v))) m₁ t₃ ∧
      SLLSteps (.app (reduceBang r args p u) v) m₂ t₃ := by
  have hocc : ∀ j < r, occCount j (.app u (rename (· + r) v)) ≤ 1 := fun j hj => by
    simp only [occCount, occCount_rename_miss_all.1 v (· + r) j (fun _ => by omega), Nat.add_zero]
    exact hr j hj
  have hsub : subst (bangSubstMap r args.length p) (rename (· + r) v) = rename (· + args.length * r) v := by
    rw [subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1; intro x
    simp only [Function.comp_apply, bangSubstMap, show ¬ x + r < r by omega, ↓reduceIte, Nat.add_sub_cancel]
    exact congrArg SLLTerm.var (by omega)
  refine ⟨wrapLetBangs r 0 args (.app (subst (bangSubstMap r args.length p) u) (rename (· + args.length * r) v)),
    1, args.length, ?_, wrapLetBangs_commApp r 0 args _ v⟩
  have hb := SLLStep.betaBang (r := r) (args := args) (v := p) (u := .app u (rename (· + r) v)) hocc hc
  simpa only [reduceBang, subst, hsub] using sllSteps_single hb

private theorem join_commPair_betaBang {r : Nat} {args : List SLLTerm} {p u w : SLLTerm}
    (hr : ∀ j < r, occCount j u ≤ 1) (hc : closedAt args.length p = true) :
    ∃ t₃ m₁ m₂, SLLSteps (.letBang r (.promote args p) (.letPair u (rename (liftRen 2 (· + r)) w))) m₁ t₃ ∧
      SLLSteps (.letPair (reduceBang r args p u) w) m₂ t₃ := by
  have hocc : ∀ j < r, occCount j (.letPair u (rename (liftRen 2 (· + r)) w)) ≤ 1 := fun j hj => by
    have h0 := occCount_rename_miss_all.1 w (liftRen 2 (· + r)) (j + 2) fun x => by
      simp only [liftRen]; split <;> omega
    simp only [occCount, h0, Nat.add_zero]; exact hr j hj
  have hsub : subst (liftSubst 2 (bangSubstMap r args.length p)) (rename (liftRen 2 (· + r)) w) =
      rename (liftRen 2 (· + args.length * r)) w := by
    rw [subst_rename_all.1, rename_eq_subst.1]
    apply subst_congr.1; intro x
    simp only [Function.comp_apply, liftRen, liftSubst]
    by_cases hx : x < 2
    · simp [hx]
    · simp only [hx, ↓reduceIte, show ¬ 2 + (x - 2 + r) < 2 by omega,
        show 2 + (x - 2 + r) - 2 = x - 2 + r by omega, bangSubstMap, show ¬ x - 2 + r < r by omega,
        Nat.add_sub_cancel, rename]
      exact congrArg SLLTerm.var (by omega)
  refine ⟨wrapLetBangs r 0 args (.letPair (subst (bangSubstMap r args.length p) u)
      (rename (liftRen 2 (· + args.length * r)) w)),
    1, args.length, ?_, wrapLetBangs_commPair r 0 args _ w⟩
  have hb := SLLStep.betaBang (r := r) (args := args) (v := p)
    (u := .letPair u (rename (liftRen 2 (· + r)) w)) hocc hc
  simpa only [reduceBang, subst, hsub] using sllSteps_single hb

private theorem sllStep_local_confluent :
    (∀ {t t₁}, SLLStep t t₁ → ∀ {t₂ Γ A}, HasType Γ t A → SLLStep t t₂ →
      ∃ t₃ m₁ m₂, SLLSteps t₁ m₁ t₃ ∧ SLLSteps t₂ m₂ t₃) ∧
    (∀ {ts ts₁}, SLLStepList ts ts₁ → ∀ {ts₂ Γ As}, HasTypeList Γ ts As → SLLStepList ts ts₂ →
      ∃ ts₃ m₁ m₂, SLLStepsList ts₁ m₁ ts₃ ∧ SLLStepsList ts₂ m₂ ts₃) := by
  apply SLLStep.inductWithList
  · intro u t₂ Γ A ht h2
    cases h2 with
    | betaUnit => exact ⟨u, 0, 0, .refl _, .refl _⟩
    | stepLetUnitL hs => cases hs
    | stepLetUnitR hu => exact ⟨_, 1, 1, sllSteps_single hu, sllSteps_single .betaUnit⟩
  · intro u v h0 t₂ Γ A ht h2
    cases h2 with
    | betaLam => exact ⟨subst1 v u, 0, 0, .refl _, .refl _⟩
    | stepAppL hlam =>
        cases hlam with
        | stepLam hu =>
            cases ht with
            | lolliE _ hfn _ =>
                cases hfn with
                | lolliI hbody =>
                    have hbody' := sllStep_preserves_typing.1 hu hbody
                    have h0' := hasType_occCount_le_one hbody' 0
                    exact ⟨subst1 v _, 1, 1,
                      sllSteps_single (sllStep_subst.1 hu _),
                      sllSteps_single (.betaLam h0')⟩
    | stepAppR hv =>
        obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
          (σ₁ := fun x => match x with | 0 => v | n + 1 => .var n)
          (σ₂ := fun x => match x with | 0 => _ | n + 1 => .var n)
          (fun x => by cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
        exact ⟨subst1 _ u, n, 1, hn, sllSteps_single (.betaLam h0)⟩
  · intro v₁ v₂ u h0 h1 t₂ Γ A ht h2
    cases h2 with
    | betaPair => exact ⟨subst2 v₁ v₂ u, 0, 0, .refl _, .refl _⟩
    | stepLetPairL hp =>
        cases hp with
        | stepPairL hv₁ =>
            rename_i v₁'
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
              (σ₁ := fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n)
              (σ₂ := fun x => match x with | 0 => v₁' | 1 => v₂ | n + 2 => .var n)
              (fun x => by
                cases x with
                | zero => exact ⟨1, sllSteps_single hv₁⟩
                | succ y => cases y with | zero => exact ⟨0, .refl _⟩ | succ _ => exact ⟨0, .refl _⟩)
            exact ⟨subst2 v₁' v₂ u, n, 1, hn, sllSteps_single (.betaPair h0 h1)⟩
        | stepPairR hv₂ =>
            rename_i v₂'
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
              (σ₁ := fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n)
              (σ₂ := fun x => match x with | 0 => v₁ | 1 => v₂' | n + 2 => .var n)
              (fun x => by
                cases x with
                | zero => exact ⟨0, .refl _⟩
                | succ y => cases y with | zero => exact ⟨1, sllSteps_single hv₂⟩ | succ _ => exact ⟨0, .refl _⟩)
            exact ⟨subst2 v₁ v₂' u, n, 1, hn, sllSteps_single (.betaPair h0 h1)⟩
    | stepLetPairR hu =>
        cases ht with
        | tensorE _ _ hbody =>
            have hbody' := sllStep_preserves_typing.1 hu hbody
            exact ⟨subst2 v₁ v₂ _, 1, 1,
              sllSteps_single (sllStep_subst.1 hu _),
              sllSteps_single (.betaPair (hasType_occCount_le_one hbody' 0) (hasType_occCount_le_one hbody' 1))⟩
  · intro env v u₁ u₂ h0 he hc t₂ Γ A ht h2
    cases h2 with
    | betaInl => exact ⟨substCase v env u₁, 0, 0, .refl _, .refl _⟩
    | stepCaseEnv henv =>
        rename_i env'
        have hlen := sllStepList_length_eq henv
        obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₁
          (σ₁ := caseSubstMap v env) (σ₂ := caseSubstMap v env')
          (fun x => by
            cases x with
            | zero => exact ⟨0, .refl _⟩
            | succ i =>
                simp only [caseSubstMap]
                cases h1 : env[i]? with
                | none =>
                    have hi : env.length ≤ i := List.getElem?_eq_none_iff.mp h1
                    have h2' := List.getElem?_eq_none (by omega : env'.length ≤ i)
                    rw [h2']; exact ⟨0, .refl _⟩
                | some e =>
                    have hg := sllStepList_getElem_join henv i
                    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h1
                    cases h2' : env'[i]? with
                    | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp h2'; omega)
                    | some e' => rw [h1, h2'] at hg; exact hg)
        exact ⟨substCase v env' u₁, n, 1, hn,
          sllSteps_single (.betaInl h0 (by simpa [hlen] using he) (by simpa [hlen] using hc))⟩
    | stepCaseScrut hsc =>
        cases hsc with
        | stepInl hv =>
            rename_i v'
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₁
              (σ₁ := caseSubstMap v env) (σ₂ := caseSubstMap v' env)
              (fun x => by
                cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
            exact ⟨substCase v' env u₁, n, 1, hn, sllSteps_single (.betaInl h0 he hc)⟩
    | stepCaseL hu₁ =>
        rename_i u₁'
        cases ht with
        | @oplusE _ _ _ As _ _ _ _ _ _ _ _ _ henv hu₁t _ =>
            have hlen : env.length = As.length := by
              have h := henv.length_eq; simpa using h
            have hu₁t' := sllStep_preserves_typing.1 hu₁ hu₁t
            have h0' := hasType_occCount_le_one hu₁t' 0
            have he' : ∀ i < env.length, occCount (i + 1) u₁' ≤ 1 := fun i _ => hasType_occCount_le_one hu₁t' (i + 1)
            have hc' : closedAt (env.length + 1) u₁' = true := by
              have hcl := hasType_closedAt_fpe hu₁t'
              simpa [hlen] using hcl
            exact ⟨substCase v env u₁', 1, 1,
              sllSteps_single (sllStep_subst.1 hu₁ _),
              sllSteps_single (.betaInl h0' he' hc')⟩
    | stepCaseR _ =>
        exact ⟨substCase v env u₁, 0, 1, .refl _, sllSteps_single (.betaInl h0 he hc)⟩
  · intro env v u₁ u₂ h0 he hc t₂ Γ A ht h2
    cases h2 with
    | betaInr => exact ⟨substCase v env u₂, 0, 0, .refl _, .refl _⟩
    | stepCaseEnv henv =>
        rename_i env'
        have hlen := sllStepList_length_eq henv
        obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₂
          (σ₁ := caseSubstMap v env) (σ₂ := caseSubstMap v env')
          (fun x => by
            cases x with
            | zero => exact ⟨0, .refl _⟩
            | succ i =>
                simp only [caseSubstMap]
                cases h1 : env[i]? with
                | none =>
                    have hi : env.length ≤ i := List.getElem?_eq_none_iff.mp h1
                    have h2' := List.getElem?_eq_none (by omega : env'.length ≤ i)
                    rw [h2']; exact ⟨0, .refl _⟩
                | some e =>
                    have hg := sllStepList_getElem_join henv i
                    obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h1
                    cases h2' : env'[i]? with
                    | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp h2'; omega)
                    | some e' => rw [h1, h2'] at hg; exact hg)
        exact ⟨substCase v env' u₂, n, 1, hn,
          sllSteps_single (.betaInr h0 (by simpa [hlen] using he) (by simpa [hlen] using hc))⟩
    | stepCaseScrut hsc =>
        cases hsc with
        | stepInr hv =>
            rename_i v'
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₂
              (σ₁ := caseSubstMap v env) (σ₂ := caseSubstMap v' env)
              (fun x => by
                cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
            exact ⟨substCase v' env u₂, n, 1, hn, sllSteps_single (.betaInr h0 he hc)⟩
    | stepCaseL _ =>
        exact ⟨substCase v env u₂, 0, 1, .refl _, sllSteps_single (.betaInr h0 he hc)⟩
    | stepCaseR hu₂ =>
        rename_i u₂'
        cases ht with
        | @oplusE _ _ _ As _ _ _ _ _ _ _ _ _ henv _ hu₂t =>
            have hlen : env.length = As.length := by
              have h := henv.length_eq; simpa using h
            have hu₂t' := sllStep_preserves_typing.1 hu₂ hu₂t
            have h0' := hasType_occCount_le_one hu₂t' 0
            have he' : ∀ i < env.length, occCount (i + 1) u₂' ≤ 1 := fun i _ => hasType_occCount_le_one hu₂t' (i + 1)
            have hc' : closedAt (env.length + 1) u₂' = true := by
              have hcl := hasType_closedAt_fpe hu₂t'
              simpa [hlen] using hcl
            exact ⟨substCase v env u₂', 1, 1,
              sllSteps_single (sllStep_subst.1 hu₂ _),
              sllSteps_single (.betaInr h0' he' hc')⟩
  · intro u t₂ Γ A ht h2
    cases h2 with
    | betaTy => exact ⟨u, 0, 0, .refl _, .refl _⟩
    | stepTApp htl =>
        cases htl with
        | stepTLam hu => exact ⟨_, 1, 1, sllSteps_single hu, sllSteps_single .betaTy⟩
  · intro r args v u hr hc t₂ Γ A ht h2
    cases h2 with
    | betaBang => exact ⟨reduceBang r args v u, 0, 0, .refl _, .refl _⟩
    | stepBangScrut hsc =>
        cases hsc with
        | stepPromoteArgs hargs =>
            have hlen := sllStepList_length_eq hargs
            refine ⟨reduceBang r _ v u, 1, 1, ?_, sllSteps_single (.betaBang hr (by simpa [hlen] using hc))⟩
            simp only [reduceBang, hlen]
            exact sllSteps_single (sllSteps_wrapLetBangs_args r 0 _ hargs)
        | stepPromoteBody hv =>
            rename_i v'
            cases ht with
            | multiplex _ _ hprom _ =>
                cases hprom with
                | @softProm _ As _ _ _ hargs hv_t =>
                    have hlen : args.length = As.length := by
                      have h := hargs.length_eq; simpa using h
                    have hv_t' := sllStep_preserves_typing.1 hv hv_t
                    have hc' : closedAt args.length v' = true := by
                      have hcl := hasType_closedAt_fpe hv_t'
                      simpa [hlen] using hcl
                    obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
                      (σ₁ := bangSubstMap r args.length v)
                      (σ₂ := bangSubstMap r args.length v')
                      (fun x => by
                        by_cases hx : x < r
                        · exact ⟨1, by simp [bangSubstMap, hx]; exact sllSteps_single (sllStep_rename.1 hv _)⟩
                        · exact ⟨0, by simp [bangSubstMap, hx]; exact .refl _⟩)
                    exact ⟨reduceBang r args v' u, n, 1,
                      sllSteps_wrapLetBangs_core r 0 args hn,
                      sllSteps_single (.betaBang hr hc')⟩
    | stepBangBody hu =>
        cases ht with
        | multiplex _ _ _ hu_t =>
            have hu_t' := sllStep_preserves_typing.1 hu hu_t
            have hr' : ∀ i < r, occCount i _ ≤ 1 := fun i _ => hasType_occCount_le_one hu_t' i
            exact ⟨reduceBang r args v _, 1, 1,
              sllSteps_wrapLetBangs_core r 0 args (sllSteps_single (sllStep_subst.1 hu _)),
              sllSteps_single (.betaBang hr' hc)⟩
  · intro r z u v t₂ Γ A _ h2
    cases h2 with
    | commBangApp => exact ⟨_, 0, 0, .refl _, .refl _⟩
    | stepAppL hlb =>
        cases hlb with
        | betaBang hr hc => exact join_commApp_betaBang hr hc
        | stepBangScrut hz =>
            exact ⟨.letBang r _ (.app u (rename (· + r) v)), 1, 1,
              sllSteps_single (.stepBangScrut hz), sllSteps_single .commBangApp⟩
        | stepBangBody hu =>
            exact ⟨.letBang r z (.app _ (rename (· + r) v)), 1, 1,
              sllSteps_single (.stepBangBody (.stepAppL hu)), sllSteps_single .commBangApp⟩
    | stepAppR hv =>
        exact ⟨.letBang r z (.app u (rename (· + r) _)), 1, 1,
          sllSteps_single (.stepBangBody (.stepAppR (sllStep_rename.1 hv _))),
          sllSteps_single .commBangApp⟩
  · intro r z u w t₂ Γ A _ h2
    cases h2 with
    | commBangPair => exact ⟨_, 0, 0, .refl _, .refl _⟩
    | stepLetPairL hlb =>
        cases hlb with
        | betaBang hr hc => exact join_commPair_betaBang hr hc
        | stepBangScrut hz =>
            exact ⟨.letBang r _ (.letPair u (rename (liftRen 2 (· + r)) w)), 1, 1,
              sllSteps_single (.stepBangScrut hz), sllSteps_single .commBangPair⟩
        | stepBangBody hu =>
            exact ⟨.letBang r z (.letPair _ (rename (liftRen 2 (· + r)) w)), 1, 1,
              sllSteps_single (.stepBangBody (.stepLetPairL hu)), sllSteps_single .commBangPair⟩
    | stepLetPairR hw =>
        exact ⟨.letBang r z (.letPair u (rename (liftRen 2 (· + r)) _)), 1, 1,
          sllSteps_single (.stepBangBody (.stepLetPairR (sllStep_rename.1 hw _))),
          sllSteps_single .commBangPair⟩
  · intro s s' u hs ih t₂ Γ A ht h2
    cases ht with
    | unitE _ hst hut =>
        cases h2 with
        | betaUnit => cases hs
        | stepLetUnitL hs2 =>
            obtain ⟨s₃, m₁, m₂, h₁, h₂⟩ := ih hst hs2
            exact ⟨.letUnit s₃ u, m₁, m₂, sllSteps_letUnitL h₁, sllSteps_letUnitL h₂⟩
        | stepLetUnitR hu2 =>
            exact ⟨.letUnit s' _, 1, 1, sllSteps_single (.stepLetUnitR hu2), sllSteps_single (.stepLetUnitL hs)⟩
  · intro s u u' hu ih t₂ Γ A ht h2
    cases ht with
    | unitE _ hst hut =>
        cases h2 with
        | betaUnit => exact ⟨u', 1, 1, sllSteps_single .betaUnit, sllSteps_single hu⟩
        | stepLetUnitL hs2 =>
            exact ⟨.letUnit _ u', 1, 1, sllSteps_single (.stepLetUnitL hs2), sllSteps_single (.stepLetUnitR hu)⟩
        | stepLetUnitR hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.letUnit s u₃, m₁, m₂, sllSteps_letUnitR h₁, sllSteps_letUnitR h₂⟩
  · intro u u' _ ih t₂ Γ A ht h2
    cases ht with
    | lolliI hut =>
        cases h2 with
        | stepLam hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.lam u₃, m₁, m₂, sllSteps_lam h₁, sllSteps_lam h₂⟩
  · intro u u' v hu ih t₂ Γ A ht h2
    cases ht with
    | lolliE _ hut hvt =>
        cases h2 with
        | betaLam h0 =>
            cases hu with
            | stepLam hu' =>
                cases hut with
                | lolliI hbody =>
                    have hbody' := sllStep_preserves_typing.1 hu' hbody
                    exact ⟨subst1 v _, 1, 1,
                      sllSteps_single (.betaLam (hasType_occCount_le_one hbody' 0)),
                      sllSteps_single (sllStep_subst.1 hu' _)⟩
        | commBangApp =>
            cases hu with
            | betaBang hr hc =>
                obtain ⟨t₃, m₁, m₂, h₁, h₂⟩ := join_commApp_betaBang hr hc
                exact ⟨t₃, m₂, m₁, h₂, h₁⟩
            | stepBangScrut hz =>
                exact ⟨.letBang _ _ (.app _ (rename (· + _) v)), 1, 1,
                  sllSteps_single .commBangApp, sllSteps_single (.stepBangScrut hz)⟩
            | stepBangBody hub =>
                exact ⟨.letBang _ _ (.app _ (rename (· + _) v)), 1, 1,
                  sllSteps_single .commBangApp, sllSteps_single (.stepBangBody (.stepAppL hub))⟩
        | stepAppL hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.app u₃ v, m₁, m₂, sllSteps_appL h₁, sllSteps_appL h₂⟩
        | stepAppR hv2 =>
            exact ⟨.app u' _, 1, 1, sllSteps_single (.stepAppR hv2), sllSteps_single (.stepAppL hu)⟩
  · intro u v v' hv ih t₂ Γ A ht h2
    cases ht with
    | lolliE _ hut hvt =>
        cases h2 with
        | betaLam h0 =>
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 _
              (σ₁ := fun x => match x with | 0 => v | n + 1 => .var n)
              (σ₂ := fun x => match x with | 0 => v' | n + 1 => .var n)
              (fun x => by cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
            exact ⟨subst1 v' _, 1, n, sllSteps_single (.betaLam h0), hn⟩
        | commBangApp =>
            exact ⟨.letBang _ _ (.app _ (rename (· + _) v')), 1, 1,
              sllSteps_single .commBangApp,
              sllSteps_single (.stepBangBody (.stepAppR (sllStep_rename.1 hv _)))⟩
        | stepAppL hu2 =>
            exact ⟨.app _ v', 1, 1, sllSteps_single (.stepAppL hu2), sllSteps_single (.stepAppR hv)⟩
        | stepAppR hv2 =>
            obtain ⟨v₃, m₁, m₂, h₁, h₂⟩ := ih hvt hv2
            exact ⟨.app u v₃, m₁, m₂, sllSteps_appR h₁, sllSteps_appR h₂⟩
  · intro u u' v hu ih t₂ Γ A ht h2
    cases ht with
    | tensorI _ hut _ =>
        cases h2 with
        | stepPairL hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.pair u₃ v, m₁, m₂, sllSteps_pairL h₁, sllSteps_pairL h₂⟩
        | stepPairR hv2 =>
            exact ⟨.pair u' _, 1, 1, sllSteps_single (.stepPairR hv2), sllSteps_single (.stepPairL hu)⟩
  · intro u v v' hv ih t₂ Γ A ht h2
    cases ht with
    | tensorI _ _ hvt =>
        cases h2 with
        | stepPairL hu2 =>
            exact ⟨.pair _ v', 1, 1, sllSteps_single (.stepPairL hu2), sllSteps_single (.stepPairR hv)⟩
        | stepPairR hv2 =>
            obtain ⟨v₃, m₁, m₂, h₁, h₂⟩ := ih hvt hv2
            exact ⟨.pair u v₃, m₁, m₂, sllSteps_pairR h₁, sllSteps_pairR h₂⟩
  · intro s s' u hs ih t₂ Γ A ht h2
    cases ht with
    | tensorE _ hst _ =>
        cases h2 with
        | @betaPair v₁ v₂ _ h0 h1 =>
            cases hs with
            | stepPairL hv₁ =>
                rename_i v₁'
                obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
                  (σ₁ := fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n)
                  (σ₂ := fun x => match x with | 0 => v₁' | 1 => v₂ | n + 2 => .var n)
                  (fun x => by
                    cases x with
                    | zero => exact ⟨1, sllSteps_single hv₁⟩
                    | succ y => cases y with | zero => exact ⟨0, .refl _⟩ | succ _ => exact ⟨0, .refl _⟩)
                exact ⟨subst2 v₁' v₂ u, 1, n, sllSteps_single (.betaPair h0 h1), hn⟩
            | stepPairR hv₂ =>
                rename_i v₂'
                obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
                  (σ₁ := fun x => match x with | 0 => v₁ | 1 => v₂ | n + 2 => .var n)
                  (σ₂ := fun x => match x with | 0 => v₁ | 1 => v₂' | n + 2 => .var n)
                  (fun x => by
                    cases x with
                    | zero => exact ⟨0, .refl _⟩
                    | succ y => cases y with | zero => exact ⟨1, sllSteps_single hv₂⟩ | succ _ => exact ⟨0, .refl _⟩)
                exact ⟨subst2 v₁ v₂' u, 1, n, sllSteps_single (.betaPair h0 h1), hn⟩
        | commBangPair =>
            cases hs with
            | betaBang hr hc =>
                obtain ⟨t₃, m₁, m₂, h₁, h₂⟩ := join_commPair_betaBang hr hc
                exact ⟨t₃, m₂, m₁, h₂, h₁⟩
            | stepBangScrut hz =>
                exact ⟨.letBang _ _ (.letPair _ (rename (liftRen 2 (· + _)) u)), 1, 1,
                  sllSteps_single .commBangPair, sllSteps_single (.stepBangScrut hz)⟩
            | stepBangBody hub =>
                exact ⟨.letBang _ _ (.letPair _ (rename (liftRen 2 (· + _)) u)), 1, 1,
                  sllSteps_single .commBangPair, sllSteps_single (.stepBangBody (.stepLetPairL hub))⟩
        | stepLetPairL hs2 =>
            obtain ⟨s₃, m₁, m₂, h₁, h₂⟩ := ih hst hs2
            exact ⟨.letPair s₃ u, m₁, m₂, sllSteps_letPairL h₁, sllSteps_letPairL h₂⟩
        | stepLetPairR hu2 =>
            exact ⟨.letPair s' _, 1, 1, sllSteps_single (.stepLetPairR hu2), sllSteps_single (.stepLetPairL hs)⟩
  · intro s u u' hu ih t₂ Γ A ht h2
    cases ht with
    | tensorE _ _ hut =>
        cases h2 with
        | betaPair h0 h1 =>
            have hut' := sllStep_preserves_typing.1 hu hut
            exact ⟨subst2 _ _ u', 1, 1,
              sllSteps_single (.betaPair (hasType_occCount_le_one hut' 0) (hasType_occCount_le_one hut' 1)),
              sllSteps_single (sllStep_subst.1 hu _)⟩
        | commBangPair =>
            exact ⟨.letBang _ _ (.letPair _ (rename (liftRen 2 (· + _)) u')), 1, 1,
              sllSteps_single .commBangPair,
              sllSteps_single (.stepBangBody (.stepLetPairR (sllStep_rename.1 hu _)))⟩
        | stepLetPairL hs2 =>
            exact ⟨.letPair _ u', 1, 1, sllSteps_single (.stepLetPairL hs2), sllSteps_single (.stepLetPairR hu)⟩
        | stepLetPairR hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.letPair s u₃, m₁, m₂, sllSteps_letPairR h₁, sllSteps_letPairR h₂⟩
  · intro s s' _ ih t₂ Γ A ht h2
    cases ht with
    | oplusIL hst =>
        cases h2 with
        | stepInl hs2 =>
            obtain ⟨s₃, m₁, m₂, h₁, h₂⟩ := ih hst hs2
            exact ⟨.inl s₃, m₁, m₂, sllSteps_inl h₁, sllSteps_inl h₂⟩
  · intro s s' _ ih t₂ Γ A ht h2
    cases ht with
    | oplusIR hst =>
        cases h2 with
        | stepInr hs2 =>
            obtain ⟨s₃, m₁, m₂, h₁, h₂⟩ := ih hst hs2
            exact ⟨.inr s₃, m₁, m₂, sllSteps_inr h₁, sllSteps_inr h₂⟩
  · intro env env' s u₁ u₂ henv ih t₂ Γ A ht h2
    cases ht with
    | oplusE _ _ henvt _ _ =>
        cases h2 with
        | betaInl h0 he hc =>
            have hlen := sllStepList_length_eq henv
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₁
              (σ₁ := caseSubstMap _ env) (σ₂ := caseSubstMap _ env')
              (fun x => by
                cases x with
                | zero => exact ⟨0, .refl _⟩
                | succ i =>
                    simp only [caseSubstMap]
                    cases h1 : env[i]? with
                    | none =>
                        have hi : env.length ≤ i := List.getElem?_eq_none_iff.mp h1
                        rw [List.getElem?_eq_none (by omega : env'.length ≤ i)]; exact ⟨0, .refl _⟩
                    | some e =>
                        have hg := sllStepList_getElem_join henv i
                        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h1
                        cases h2' : env'[i]? with
                        | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp h2'; omega)
                        | some e' => rw [h1, h2'] at hg; exact hg)
            exact ⟨substCase _ env' u₁, 1, n,
              sllSteps_single (.betaInl h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)), hn⟩
        | betaInr h0 he hc =>
            have hlen := sllStepList_length_eq henv
            obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₂
              (σ₁ := caseSubstMap _ env) (σ₂ := caseSubstMap _ env')
              (fun x => by
                cases x with
                | zero => exact ⟨0, .refl _⟩
                | succ i =>
                    simp only [caseSubstMap]
                    cases h1 : env[i]? with
                    | none =>
                        have hi : env.length ≤ i := List.getElem?_eq_none_iff.mp h1
                        rw [List.getElem?_eq_none (by omega : env'.length ≤ i)]; exact ⟨0, .refl _⟩
                    | some e =>
                        have hg := sllStepList_getElem_join henv i
                        obtain ⟨hi, _⟩ := List.getElem?_eq_some_iff.mp h1
                        cases h2' : env'[i]? with
                        | none => exact False.elim (by have := List.getElem?_eq_none_iff.mp h2'; omega)
                        | some e' => rw [h1, h2'] at hg; exact hg)
            exact ⟨substCase _ env' u₂, 1, n,
              sllSteps_single (.betaInr h0 (by simpa [hlen] using he) (by simpa [hlen] using hc)), hn⟩
        | stepCaseEnv henv2 =>
            obtain ⟨env₃, m₁, m₂, h₁, h₂⟩ := ih henvt henv2
            exact ⟨.caseSum env₃ s u₁ u₂, m₁, m₂, sllSteps_caseEnv h₁, sllSteps_caseEnv h₂⟩
        | stepCaseScrut hs2 =>
            exact ⟨.caseSum env' _ u₁ u₂, 1, 1,
              sllSteps_single (.stepCaseScrut hs2), sllSteps_single (.stepCaseEnv henv)⟩
        | stepCaseL hu1 =>
            exact ⟨.caseSum env' s _ u₂, 1, 1, sllSteps_single (.stepCaseL hu1), sllSteps_single (.stepCaseEnv henv)⟩
        | stepCaseR hu2 =>
            exact ⟨.caseSum env' s u₁ _, 1, 1, sllSteps_single (.stepCaseR hu2), sllSteps_single (.stepCaseEnv henv)⟩
  · intro env s s' u₁ u₂ hs ih t₂ Γ A ht h2
    cases ht with
    | oplusE _ hst _ _ _ =>
        cases h2 with
        | betaInl h0 he hc =>
            cases hs with
            | stepInl hv =>
                obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₁
                  (σ₁ := caseSubstMap _ env) (σ₂ := caseSubstMap _ env)
                  (fun x => by cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
                exact ⟨substCase _ env u₁, 1, n, sllSteps_single (.betaInl h0 he hc), hn⟩
        | betaInr h0 he hc =>
            cases hs with
            | stepInr hv =>
                obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u₂
                  (σ₁ := caseSubstMap _ env) (σ₂ := caseSubstMap _ env)
                  (fun x => by cases x with | zero => exact ⟨1, sllSteps_single hv⟩ | succ _ => exact ⟨0, .refl _⟩)
                exact ⟨substCase _ env u₂, 1, n, sllSteps_single (.betaInr h0 he hc), hn⟩
        | stepCaseEnv henv2 =>
            exact ⟨.caseSum _ s' u₁ u₂, 1, 1, sllSteps_single (.stepCaseEnv henv2), sllSteps_single (.stepCaseScrut hs)⟩
        | stepCaseScrut hs2 =>
            obtain ⟨s₃, m₁, m₂, h₁, h₂⟩ := ih hst hs2
            exact ⟨.caseSum env s₃ u₁ u₂, m₁, m₂, sllSteps_caseScrut h₁, sllSteps_caseScrut h₂⟩
        | stepCaseL hu1 =>
            exact ⟨.caseSum env s' _ u₂, 1, 1, sllSteps_single (.stepCaseL hu1), sllSteps_single (.stepCaseScrut hs)⟩
        | stepCaseR hu2 =>
            exact ⟨.caseSum env s' u₁ _, 1, 1, sllSteps_single (.stepCaseR hu2), sllSteps_single (.stepCaseScrut hs)⟩
  · intro env s u₁ u₁' u₂ hu₁ ih t₂ Γ A ht h2
    cases ht with
    | @oplusE _ _ _ As _ _ _ _ _ _ _ _ _ henvt hu₁t _ =>
        cases h2 with
        | betaInl h0 he hc =>
            have hlen : env.length = As.length := by have h := henvt.length_eq; simpa using h
            have hu₁t' := sllStep_preserves_typing.1 hu₁ hu₁t
            exact ⟨substCase _ env u₁', 1, 1,
              sllSteps_single (.betaInl (hasType_occCount_le_one hu₁t' 0)
                (fun i _ => hasType_occCount_le_one hu₁t' (i + 1))
                (by simpa [hlen] using hasType_closedAt_fpe hu₁t')),
              sllSteps_single (sllStep_subst.1 hu₁ _)⟩
        | betaInr h0 he hc =>
            exact ⟨substCase _ env u₂, 1, 0, sllSteps_single (.betaInr h0 he hc), .refl _⟩
        | stepCaseEnv henv2 =>
            exact ⟨.caseSum _ s u₁' u₂, 1, 1, sllSteps_single (.stepCaseEnv henv2), sllSteps_single (.stepCaseL hu₁)⟩
        | stepCaseScrut hs2 =>
            exact ⟨.caseSum env _ u₁' u₂, 1, 1, sllSteps_single (.stepCaseScrut hs2), sllSteps_single (.stepCaseL hu₁)⟩
        | stepCaseL hu1' =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hu₁t hu1'
            exact ⟨.caseSum env s u₃ u₂, m₁, m₂, sllSteps_caseL h₁, sllSteps_caseL h₂⟩
        | stepCaseR hu2 =>
            exact ⟨.caseSum env s u₁' _, 1, 1, sllSteps_single (.stepCaseR hu2), sllSteps_single (.stepCaseL hu₁)⟩
  · intro env s u₁ u₂ u₂' hu₂ ih t₂ Γ A ht h2
    cases ht with
    | @oplusE _ _ _ As _ _ _ _ _ _ _ _ _ henvt _ hu₂t =>
        cases h2 with
        | betaInl h0 he hc =>
            exact ⟨substCase _ env u₁, 1, 0, sllSteps_single (.betaInl h0 he hc), .refl _⟩
        | betaInr h0 he hc =>
            have hlen : env.length = As.length := by have h := henvt.length_eq; simpa using h
            have hu₂t' := sllStep_preserves_typing.1 hu₂ hu₂t
            exact ⟨substCase _ env u₂', 1, 1,
              sllSteps_single (.betaInr (hasType_occCount_le_one hu₂t' 0)
                (fun i _ => hasType_occCount_le_one hu₂t' (i + 1))
                (by simpa [hlen] using hasType_closedAt_fpe hu₂t')),
              sllSteps_single (sllStep_subst.1 hu₂ _)⟩
        | stepCaseEnv henv2 =>
            exact ⟨.caseSum _ s u₁ u₂', 1, 1, sllSteps_single (.stepCaseEnv henv2), sllSteps_single (.stepCaseR hu₂)⟩
        | stepCaseScrut hs2 =>
            exact ⟨.caseSum env _ u₁ u₂', 1, 1, sllSteps_single (.stepCaseScrut hs2), sllSteps_single (.stepCaseR hu₂)⟩
        | stepCaseL hu1 =>
            exact ⟨.caseSum env s _ u₂', 1, 1, sllSteps_single (.stepCaseL hu1), sllSteps_single (.stepCaseR hu₂)⟩
        | stepCaseR hu2' =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hu₂t hu2'
            exact ⟨.caseSum env s u₁ u₃, m₁, m₂, sllSteps_caseR h₁, sllSteps_caseR h₂⟩
  · intro u u' _ ih t₂ Γ A ht h2
    cases ht with
    | forallI hut =>
        cases h2 with
        | stepTLam hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.tLam u₃, m₁, m₂, sllSteps_tLam h₁, sllSteps_tLam h₂⟩
  · intro u u' hu ih t₂ Γ A ht h2
    cases ht with
    | forallE _ hut =>
        cases h2 with
        | betaTy =>
            cases hu with
            | stepTLam hu' => exact ⟨_, 1, 1, sllSteps_single .betaTy, sllSteps_single hu'⟩
        | stepTApp hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.tApp u₃, m₁, m₂, sllSteps_tApp h₁, sllSteps_tApp h₂⟩
  · intro args args' v hargs ih t₂ Γ A ht h2
    cases ht with
    | softProm hargst _ =>
        cases h2 with
        | stepPromoteArgs hargs2 =>
            obtain ⟨a₃, m₁, m₂, h₁, h₂⟩ := ih hargst hargs2
            exact ⟨.promote a₃ v, m₁, m₂, sllSteps_promoteArgs h₁, sllSteps_promoteArgs h₂⟩
        | stepPromoteBody hv2 =>
            exact ⟨.promote args' _, 1, 1,
              sllSteps_single (.stepPromoteBody hv2), sllSteps_single (.stepPromoteArgs hargs)⟩
  · intro args v v' hv ih t₂ Γ A ht h2
    cases ht with
    | softProm _ hvt =>
        cases h2 with
        | stepPromoteArgs hargs2 =>
            exact ⟨.promote _ v', 1, 1,
              sllSteps_single (.stepPromoteArgs hargs2), sllSteps_single (.stepPromoteBody hv)⟩
        | stepPromoteBody hv2 =>
            obtain ⟨v₃, m₁, m₂, h₁, h₂⟩ := ih hvt hv2
            exact ⟨.promote args v₃, m₁, m₂, sllSteps_promoteBody h₁, sllSteps_promoteBody h₂⟩
  · intro r z z' u hz ih t₂ Γ A ht h2
    cases ht with
    | multiplex _ _ hzt _ =>
        cases h2 with
        | betaBang hr hc =>
            cases hz with
            | stepPromoteArgs hargs =>
                have hlen := sllStepList_length_eq hargs
                refine ⟨reduceBang r _ _ u, 1, 1,
                  sllSteps_single (.betaBang hr (by simpa [hlen] using hc)), ?_⟩
                simp only [reduceBang, hlen]
                exact sllSteps_single (sllSteps_wrapLetBangs_args r 0 _ hargs)
            | stepPromoteBody hv =>
                rename_i args v v'
                cases hzt with
                | @softProm _ As _ _ _ hargs hvt =>
                    have hlen : args.length = As.length := by have h := hargs.length_eq; simpa using h
                    have hvt' := sllStep_preserves_typing.1 hv hvt
                    have hc' : closedAt args.length v' = true := by simpa [hlen] using hasType_closedAt_fpe hvt'
                    obtain ⟨n, hn⟩ := sllSteps_subst_pointwise.1 u
                      (σ₁ := bangSubstMap r args.length v) (σ₂ := bangSubstMap r args.length v')
                      (fun x => by
                        by_cases hx : x < r
                        · exact ⟨1, by simp [bangSubstMap, hx]; exact sllSteps_single (sllStep_rename.1 hv _)⟩
                        · exact ⟨0, by simp [bangSubstMap, hx]; exact .refl _⟩)
                    exact ⟨reduceBang r args v' u, 1, n,
                      sllSteps_single (.betaBang hr hc'),
                      sllSteps_wrapLetBangs_core r 0 args hn⟩
        | stepBangScrut hz2 =>
            obtain ⟨z₃, m₁, m₂, h₁, h₂⟩ := ih hzt hz2
            exact ⟨.letBang r z₃ u, m₁, m₂, sllSteps_bangScrut h₁, sllSteps_bangScrut h₂⟩
        | stepBangBody hu2 =>
            exact ⟨.letBang r z' _, 1, 1, sllSteps_single (.stepBangBody hu2), sllSteps_single (.stepBangScrut hz)⟩
  · intro r z u u' hu ih t₂ Γ A ht h2
    cases ht with
    | multiplex _ _ _ hut =>
        cases h2 with
        | betaBang hr hc =>
            have hut' := sllStep_preserves_typing.1 hu hut
            exact ⟨reduceBang r _ _ u', 1, 1,
              sllSteps_single (.betaBang (fun i _ => hasType_occCount_le_one hut' i) hc),
              sllSteps_wrapLetBangs_core r 0 _ (sllSteps_single (sllStep_subst.1 hu _))⟩
        | stepBangScrut hz2 =>
            exact ⟨.letBang r _ u', 1, 1, sllSteps_single (.stepBangScrut hz2), sllSteps_single (.stepBangBody hu)⟩
        | stepBangBody hu2 =>
            obtain ⟨u₃, m₁, m₂, h₁, h₂⟩ := ih hut hu2
            exact ⟨.letBang r z u₃, m₁, m₂, sllSteps_bangBody h₁, sllSteps_bangBody h₂⟩
  · intro t t' ts ht ih ts₂ Γ As hts h2
    cases hts with
    | cons _ htt _ =>
        cases h2 with
        | head ht2 =>
            obtain ⟨t₃, m₁, m₂, h₁, h₂⟩ := ih htt ht2
            exact ⟨t₃ :: ts, m₁, m₂, sllStepsList_cons h₁ (.refl _), sllStepsList_cons h₂ (.refl _)⟩
        | tail hts2 =>
            exact ⟨t' :: _, 1, 1, .step (.tail hts2) (.refl _), .step (.head ht) (.refl _)⟩
  · intro t ts ts' hts ih ts₂ Γ As htsT h2
    cases htsT with
    | cons _ _ htst =>
        cases h2 with
        | head ht2 =>
            exact ⟨_ :: ts', 1, 1, .step (.head ht2) (.refl _), .step (.tail hts) (.refl _)⟩
        | tail hts2 =>
            obtain ⟨ts₃, m₁, m₂, h₁, h₂⟩ := ih htst hts2
            exact ⟨t :: ts₃, 0 + m₁, 0 + m₂, sllStepsList_cons (.refl _) h₁, sllStepsList_cons (.refl _) h₂⟩

/-- **Confluence and Unique Normal Forms for `SLL2` (`sllSteps_unique_nf`):**
By Newman's Lemma using Lafont's strictly decreasing weight `lafontWeight`, every well-typed
`SLL2` term has a unique normal form: any two reductions `SLLSteps t n₁ nf₁` and
`SLLSteps t n₂ nf₂` to `IsNormal` terms satisfy `nf₁ = nf₂`. -/
theorem sllSteps_unique_nf {Γ : LinCtx} {t nf₁ nf₂ : SLLTerm} {A : SLLTy} {n₁ n₂ : Nat}
    (ht : HasType Γ t A)
    (h₁ : SLLSteps t n₁ nf₁) (hn₁ : IsNormal nf₁)
    (h₂ : SLLSteps t n₂ nf₂) (hn₂ : IsNormal nf₂) : nf₁ = nf₂ := by
  have hmain : ∀ w : Nat, ∀ {t nf₁ nf₂ : SLLTerm} {n₁ n₂ : Nat},
      sllPotential t = w → HasType Γ t A →
      SLLSteps t n₁ nf₁ → IsNormal nf₁ →
      SLLSteps t n₂ nf₂ → IsNormal nf₂ → nf₁ = nf₂ := by
    intro w
    refine Nat.strongRecOn
      (motive := fun w => ∀ {t nf₁ nf₂ : SLLTerm} {n₁ n₂ : Nat},
        sllPotential t = w → HasType Γ t A →
        SLLSteps t n₁ nf₁ → IsNormal nf₁ →
        SLLSteps t n₂ nf₂ → IsNormal nf₂ → nf₁ = nf₂) w ?_
    intro w ih t nf₁ nf₂ n₁ n₂ hw ht h₁ hn₁ h₂ hn₂
    cases h₁ with
    | refl =>
        cases h₂ with
        | refl => rfl
        | step hs _ => exact False.elim (hn₁ _ hs)
    | step hs₁ h₁' =>
        cases h₂ with
        | refl => exact False.elim (hn₂ _ hs₁)
        | step hs₂ h₂' =>
            obtain ⟨t₃, m₁, m₂, hj₁, hj₂⟩ := sllStep_local_confluent.1 hs₁ ht hs₂
            have ht₁ := sllStep_preserves_typing.1 hs₁ ht
            have ht₂ := sllStep_preserves_typing.1 hs₂ ht
            have hw₁ : sllPotential _ < w := hw ▸ sllStep_potential_lt hs₁
            have hw₂ : sllPotential _ < w := hw ▸ sllStep_potential_lt hs₂
            obtain ⟨⟨n₃, _, h₃⟩, hn₃⟩ := sllNormalize_spec t₃
            have heq₁ : nf₁ = sllNormalize t₃ :=
              ih _ hw₁ rfl ht₁ h₁' hn₁ (sllSteps_trans hj₁ h₃) hn₃
            have heq₂ : nf₂ = sllNormalize t₃ :=
              ih _ hw₂ rfl ht₂ h₂' hn₂ (sllSteps_trans hj₂ h₃) hn₃
            exact heq₁.trans heq₂.symm
  exact hmain (sllPotential t) rfl ht h₁ hn₁ h₂ hn₂

/-- Any reduction of a well-typed term `t` to a normal form `nf` uniquely identifies `sllNormalize t`. -/
theorem sllNormalize_eq_of_steps {Γ : LinCtx} {t nf : SLLTerm} {A : SLLTy} {n : Nat}
    (ht : HasType Γ t A) (hs : SLLSteps t n nf) (hn : IsNormal nf) :
    sllNormalize t = nf := by
  obtain ⟨⟨_, _, hnorm⟩, hnf⟩ := sllNormalize_spec t
  exact sllSteps_unique_nf ht hnorm hnf hs hn


end PNP.SoftLinearLogic
