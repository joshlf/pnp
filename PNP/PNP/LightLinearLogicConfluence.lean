import PNP.LightLinearLogicNorm

/-!
# Light Linear Logic (`LLL2`): Local Confluence, Newman's Lemma, and Unique Normal Forms

This module builds on `PNP.LightLinearLogicCore` and `PNP.LightLinearLogicNorm` to establish
the Church–Rosser / confluence theorem and uniqueness of normal forms for the 56-rule reduction
relation `LLLStep`:

- `NormalForm`, `Joinable`, `LocalConfluent`, and `Confluent`;
- `lllStep_local_confluent`: every diverging one-step peak joins in multi-step `LLLSteps`,
  handling all beta overlaps, weakening/contraction commuting conversions, and multi-premise
  splicing/substitution critical pairs;
- `newman_of_sn`: Newman's lemma deduced from `lllStep_strong_normalization` and local confluence;
- `lllSteps_confluent` and `lllSteps_unique_nf`: multi-step confluence and unique normal forms.

References:
- Jean-Yves Girard (1998), *Light Linear Logic*, Information & Computation 143(2):175–204;
- Andrea Asperti and Luca Roversi (2002), *Intuitionistic Light Affine Logic*, ACM TOCL 3(1):137–175;
- Olivier Laurent's Coq `Yalla` library (standard linear logic);
- Yves Lafont (2004), *Soft Linear Logic and Polynomial Time*.
-/

namespace PNP.LightLinearLogic

/-! ## Section 1: Local Confluence, Newman's Lemma, and Unique Normal Forms -/

/-- A term or state is in normal form under `R` when no one-step reduction exits it. -/
def NormalForm {α : Type} (R : α → α → Prop) (x : α) : Prop :=
  ∀ y, ¬ R x y

/-- Multi-step joinability between two terms under step-indexed reduction `Rstar`. -/
def Joinable {α : Type} (Rstar : α → Nat → α → Prop) (x y : α) : Prop :=
  ∃ z m n, Rstar x m z ∧ Rstar y n z

/-- Local confluence (weak Church-Rosser) for a binary reduction relation. -/
def LocalConfluent (R : LLLTerm → LLLTerm → Prop) : Prop :=
  ∀ x y₁ y₂, R x y₁ → R x y₂ → Joinable LLLSteps y₁ y₂

/-- Full confluence (Church-Rosser property) for multi-step reduction `LLLSteps`. -/
def Confluent (Rstar : LLLTerm → Nat → LLLTerm → Prop) : Prop :=
  ∀ x y₁ y₂ m₁ m₂, Rstar x m₁ y₁ → Rstar x m₂ y₂ → Joinable Rstar y₁ y₂

private theorem joinable_refl (x : LLLTerm) : Joinable LLLSteps x x :=
  ⟨x, 0, 0, .refl x, .refl x⟩

private theorem joinable_symm {x y : LLLTerm}
    (h : Joinable LLLSteps x y) : Joinable LLLSteps y x := by
  obtain ⟨z, m, n, hm, hn⟩ := h
  exact ⟨z, n, m, hn, hm⟩

private theorem joinable_step_left {x x' y : LLLTerm}
    (hx : ∃ k, LLLSteps x k x') (h : Joinable LLLSteps x' y) :
    Joinable LLLSteps x y := by
  obtain ⟨k, hkx⟩ := hx
  obtain ⟨z, m, n, hm, hn⟩ := h
  exact ⟨z, k + m, n, lllSteps_trans hkx hm, hn⟩

private theorem joinable_step_right {x y y' : LLLTerm}
    (hy : ∃ k, LLLSteps y k y') (h : Joinable LLLSteps x y') :
    Joinable LLLSteps x y := by
  obtain ⟨k, hky⟩ := hy
  obtain ⟨z, m, n, hm, hn⟩ := h
  exact ⟨z, m, k + n, hm, lllSteps_trans hky hn⟩

private theorem joinable_one_left {x x' y : LLLTerm}
    (hx : LLLStep x x') (h : Joinable LLLSteps x' y) :
    Joinable LLLSteps x y :=
  joinable_step_left ⟨1, lllSteps_single hx⟩ h

private theorem joinable_one_right {x y y' : LLLTerm}
    (hy : LLLStep y y') (h : Joinable LLLSteps x y') :
    Joinable LLLSteps x y :=
  joinable_step_right ⟨1, lllSteps_single hy⟩ h

private theorem lllSteps_of_exists_congr {a b : LLLTerm}
    (f : LLLTerm → LLLTerm)
    (hf : ∀ {x y : LLLTerm} {n : Nat}, LLLSteps x n y → LLLSteps (f x) n (f y))
    (h : ∃ n, LLLSteps a n b) : ∃ n, LLLSteps (f a) n (f b) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hf hn⟩

private theorem lllStepsList_of_exists_congr {a b : List LLLTerm}
    (f : List LLLTerm → LLLTerm)
    (hf : ∀ {xs ys : List LLLTerm} {n : Nat}, LLLStepsList xs n ys → LLLSteps (f xs) n (f ys))
    (h : ∃ n, LLLStepsList a n b) : ∃ n, LLLSteps (f a) n (f b) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, hf hn⟩

private theorem occCount_eq_zero_of_closedAt_all_local :
    (∀ (t : LLLTerm) (k : Nat), closedAt k t = true → ∀ x, k ≤ x → occCount x t = 0) ∧
    (∀ (o : Option LLLTerm) (k : Nat), closedAtOpt k o = true → ∀ x, k ≤ x → occCountOpt x o = 0) ∧
    (∀ (ts : List LLLTerm) (k : Nat), closedAtList k ts = true → ∀ x, k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i k hk x hkx
    simp only [closedAt, decide_eq_true_eq] at hk
    simp only [occCount]
    by_cases hxi : x = i
    · omega
    · simp [hxi]
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 k hk.2 x hkx]
  · intro _ _ ih k hk x hkx
    simp only [closedAt] at hk
    simpa [occCount] using ih (k + 1) hk (x + 1) (by omega)
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 k hk.2 x hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 k hk.2 x hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 (k + 2) hk.2 (x + 2) (by omega)]
  · intro _ _ ih k hk x hkx
    simp only [closedAt] at hk
    exact ih k hk x hkx
  · intro _ _ ih k hk x hkx
    simp only [closedAt] at hk
    exact ih k hk x hkx
  · intro _ _ _ _ ihe ihs _ _ k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ihe k hk.1 x hkx, ihs k hk.2 x hkx]
  · intro _ ih k hk x hkx
    simp only [closedAt] at hk
    exact ih k hk x hkx
  · intro _ _ ih k hk x hkx
    simp only [closedAt] at hk
    exact ih k hk x hkx
  · intro _ _ iho _ k hk x hkx
    simp only [closedAt] at hk
    simp [occCount, iho k hk x hkx]
  · intro _ _ iha _ k hk x hkx
    simp only [closedAt] at hk
    simp [occCount, iha k hk x hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 k hk.2 x hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 k hk.1 x hkx, ih2 (k + 2) hk.2 (x + 2) (by omega)]
  · intro _ _ _ _; rfl
  · intro _ ih k hk x hkx
    simp only [closedAtOpt] at hk
    exact ih k hk x hkx
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 k hk.1 x hkx, ih2 k hk.2 x hkx]

private theorem closedAt_mono_all :
    (∀ (t : LLLTerm) (k m : Nat), k ≤ m → closedAt k t = true → closedAt m t = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat), k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat), k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m hkm hx
    simp only [closedAt, decide_eq_true_eq] at hx ⊢
    omega
  · intro _ _ _ h; exact h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih k m hkm h
    simp only [closedAt] at h ⊢
    exact ih (k + 1) (m + 1) (Nat.add_le_add_right hkm 1) h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (Nat.add_le_add_right hkm 2) h.2⟩
  · intro _ _ ih k m hkm h
    simp only [closedAt] at h ⊢
    exact ih k m hkm h
  · intro _ _ ih k m hkm h
    simp only [closedAt] at h ⊢
    exact ih k m hkm h
  · intro _ _ _ _ ihe ihs _ _ k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ihe k m hkm h.1, ihs k m hkm h.2⟩
  · intro _ ih k m hkm h
    simp only [closedAt] at h ⊢
    exact ih k m hkm h
  · intro _ _ ih k m hkm h
    simp only [closedAt] at h ⊢
    exact ih k m hkm h
  · intro _ _ iho _ k m hkm h
    simp only [closedAt] at h ⊢
    exact iho k m hkm h
  · intro _ _ iha _ k m hkm h
    simp only [closedAt] at h ⊢
    exact iha k m hkm h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (Nat.add_le_add_right hkm 2) h.2⟩
  · intro _ _ _ h; exact h
  · intro _ ih k m hkm h
    simp only [closedAtOpt] at h ⊢
    exact ih k m hkm h
  · intro _ _ _ h; exact h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAtList, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩

private theorem closedAt_rename_bound_all :
    (∀ (t : LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAt k t = true → (∀ x, x < k → ρ x < m) → closedAt m (rename ρ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtOpt k o = true → (∀ x, x < k → ρ x < m) → closedAtOpt m (renameOpt ρ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtList k ts = true → (∀ x, x < k → ρ x < m) → closedAtList m (renameList ρ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m ρ hx hbd
    simp only [closedAt, rename, decide_eq_true_eq] at hx ⊢
    exact hbd x hx
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m ρ h.1 hbd, ih2 k m ρ h.2 hbd⟩
  · intro _ _ ih k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    refine ih (k + 1) (m + 1) (liftRen 1 ρ) h fun
      | 0, _ => Nat.zero_lt_succ m
      | x + 1, hx => by
          simp only [liftRen]
          exact Nat.add_lt_add_right (hbd x (Nat.lt_of_succ_lt_succ hx)) 1
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m ρ h.1 hbd, ih2 k m ρ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m ρ h.1 hbd, ih2 k m ρ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    refine ⟨ih1 k m ρ h.1 hbd, ih2 (k + 2) (m + 2) (liftRen 2 ρ) h.2 fun x hx => ?_⟩
    rcases x with _ | _ | x
    · simp [liftRen]
    · simp [liftRen]
    · simp only [liftRen]; exact Nat.add_lt_add_right (hbd x (by omega)) 2
  · intro _ _ ih k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact ih k m ρ h hbd
  · intro _ _ ih k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact ih k m ρ h hbd
  · intro _ _ _ _ ihe ihs _ _ k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    exact ⟨ihe k m ρ h.1 hbd, ihs k m ρ h.2 hbd⟩
  · intro _ ih k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact ih k m ρ h hbd
  · intro _ _ ih k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact ih k m ρ h hbd
  · intro _ _ iho _ k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact iho k m ρ h hbd
  · intro _ _ iha _ k m ρ h hbd
    simp only [closedAt, rename] at h ⊢
    exact iha k m ρ h hbd
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m ρ h.1 hbd, ih2 k m ρ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAt, rename, Bool.and_eq_true] at h ⊢
    refine ⟨ih1 k m ρ h.1 hbd, ih2 (k + 2) (m + 2) (liftRen 2 ρ) h.2 fun x hx => ?_⟩
    rcases x with _ | _ | x
    · simp [liftRen]
    · simp [liftRen]
    · simp only [liftRen]; exact Nat.add_lt_add_right (hbd x (by omega)) 2
  · intro _ _ _ _ _; rfl
  · intro _ ih k m ρ h hbd
    simp only [closedAtOpt, renameOpt] at h ⊢
    exact ih k m ρ h hbd
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ h hbd
    simp only [closedAtList, renameList, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m ρ h.1 hbd, ih2 k m ρ h.2 hbd⟩

private theorem closedAt_subst_bound_all :
    (∀ (t : LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAt m (subst σ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → closedAt m (σ x) = true) →
        closedAtOpt m (substOpt σ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → closedAt m (σ x) = true) →
        closedAtList m (substList σ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m σ hx hbd
    simp only [closedAt, decide_eq_true_eq] at hx
    exact hbd x hx
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m σ h.1 hbd, ih2 k m σ h.2 hbd⟩
  · intro _ _ ih k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    refine ih (k + 1) (m + 1) (liftSubst 1 σ) h fun
      | 0, _ => by simp [liftSubst, closedAt]
      | x + 1, hx => by
          simp only [liftSubst]
          exact closedAt_rename_bound_all.1 (σ x) m (m + 1) (· + 1)
            (hbd x (Nat.lt_of_succ_lt_succ hx)) fun y hy => Nat.add_lt_add_right hy 1
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m σ h.1 hbd, ih2 k m σ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m σ h.1 hbd, ih2 k m σ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    refine ⟨ih1 k m σ h.1 hbd, ih2 (k + 2) (m + 2) (liftSubst 2 σ) h.2 fun x hx => ?_⟩
    rcases x with _ | _ | x
    · simp [liftSubst, closedAt]
    · simp [liftSubst, closedAt]
    · simp only [liftSubst]
      exact closedAt_rename_bound_all.1 (σ x) m (m + 2) (· + 2)
        (hbd x (by omega)) fun y hy => Nat.add_lt_add_right hy 2
  · intro _ _ ih k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    exact ih k m σ h hbd
  · intro _ _ ih k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    exact ih k m σ h hbd
  · intro _ _ _ _ ihe ihs _ _ k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    exact ⟨ihe k m σ h.1 hbd, ihs k m σ h.2 hbd⟩
  · intro _ ih k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    refine ih k m (fun x => tyShiftTerm (σ x)) h fun x hx => ?_
    dsimp only [tyShiftTerm]
    rw [closedAt_tySubstTerm_all.1]
    exact hbd x hx
  · intro _ _ ih k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    exact ih k m σ h hbd
  · intro _ _ iho _ k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    exact iho k m σ h hbd
  · intro _ _ iha _ k m σ h hbd
    simp only [closedAt, subst] at h ⊢
    exact iha k m σ h hbd
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m σ h.1 hbd, ih2 k m σ h.2 hbd⟩
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAt, subst, Bool.and_eq_true] at h ⊢
    refine ⟨ih1 k m σ h.1 hbd, ih2 (k + 2) (m + 2) (liftSubst 2 σ) h.2 fun x hx => ?_⟩
    rcases x with _ | _ | x
    · simp [liftSubst, closedAt]
    · simp [liftSubst, closedAt]
    · simp only [liftSubst]
      exact closedAt_rename_bound_all.1 (σ x) m (m + 2) (· + 2)
        (hbd x (by omega)) fun y hy => Nat.add_lt_add_right hy 2
  · intro _ _ _ _ _; rfl
  · intro _ ih k m σ h hbd
    simp only [closedAtOpt, substOpt] at h ⊢
    exact ih k m σ h hbd
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ h hbd
    simp only [closedAtList, substList, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m σ h.1 hbd, ih2 k m σ h.2 hbd⟩

private theorem closedAt_substTop_1 {b₁ b₀ : LLLTerm}
    (hb₁ : closedAt 1 b₁ = true) (hb₀ : closedAt 1 b₀ = true) :
    closedAt 1 (substTop b₁ b₀) = true :=
  closedAt_subst_bound_all.1 b₀ 1 1 _ hb₀ fun
    | 0, _ => hb₁
    | _ + 1, hx => absurd hx (by omega)

private theorem closedAt_substTop_0 {b₁ b₀ : LLLTerm}
    (hb₁ : closedAt 0 b₁ = true) (hb₀ : closedAt 1 b₀ = true) :
    closedAt 0 (substTop b₁ b₀) = true :=
  closedAt_subst_bound_all.1 b₀ 1 0 _ hb₀ fun
    | 0, _ => hb₁
    | _ + 1, hx => absurd hx (by omega)

private theorem closedAt_substSplice_of_closed (i m₁ m₂ : Nat) {b₁ b₀ : LLLTerm}
    (hb₁ : closedAt m₂ b₁ = true) (hb₀ : closedAt (i + 1 + m₁) b₀ = true) :
    closedAt (i + m₂ + m₁) (substSplice i m₂ b₁ b₀) = true := by
  refine closedAt_subst_bound_all.1 b₀ (i + 1 + m₁) (i + m₂ + m₁) _ hb₀ fun x hx => ?_
  by_cases hxi : x < i
  · simp only [hxi, ↓reduceIte, closedAt, decide_eq_true_eq]
    omega
  · by_cases hxeq : x = i
    · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
      simp only [hxi, ↓reduceIte, hbeq]
      exact closedAt_rename_bound_all.1 b₁ m₂ (i + m₂ + m₁) (· + i) hb₁ fun y hy => by omega
    · have hneq : (x == i) = false := beq_false_of_ne hxeq
      simp only [hxi, ↓reduceIte, hneq]
      simp [closedAt]
      omega

private theorem tyShiftTerm_liftSubst (k : Nat) (σ : Nat → LLLTerm) :
    ∀ x, tyShiftTerm (liftSubst k σ x) = liftSubst k (fun y => tyShiftTerm (σ y)) x := by
  intro x
  by_cases hxk : x < k
  · simp [liftSubst, hxk, tyShiftTerm, tySubstTerm]
  · simp [liftSubst, hxk, tyShiftTerm, tySubstTerm_rename_all.1]

private theorem liftSubst_add_1 (k : Nat) (σ : Nat → LLLTerm) :
    ∀ x, liftSubst 1 (liftSubst k σ) x = liftSubst (k + 1) σ x := by
  intro x
  by_cases hx1 : x < 1
  · have hx1k : x < k + 1 := by omega
    simp [liftSubst, hx1, hx1k]
  · by_cases hxk1 : x < k + 1
    · have hxsub : x - 1 < k := by omega
      simp only [liftSubst, hx1, hxk1, hxsub, ↓reduceIte, rename]
      congr 1
      omega
    · have hxksub : ¬ x - 1 < k := by omega
      simp only [liftSubst, hx1, hxk1, hxksub, ↓reduceIte, rename_comp_all.1]
      have heq : x - 1 - k = x - (k + 1) := by omega
      rw [heq]
      refine rename_congr_all.1 (σ (x - (k + 1))) fun y => ?_
      dsimp only [Function.comp]
      omega

private theorem liftSubst_add_2 (k : Nat) (σ : Nat → LLLTerm) :
    ∀ x, liftSubst 2 (liftSubst k σ) x = liftSubst (k + 2) σ x := by
  intro x
  by_cases hx2 : x < 2
  · have hx2k : x < k + 2 := by omega
    simp [liftSubst, hx2, hx2k]
  · by_cases hxk2 : x < k + 2
    · have hxsub : x - 2 < k := by omega
      simp only [liftSubst, hx2, hxk2, hxsub, ↓reduceIte, rename]
      congr 1
      omega
    · have hxksub : ¬ x - 2 < k := by omega
      simp only [liftSubst, hx2, hxk2, hxksub, ↓reduceIte, rename_comp_all.1]
      have heq : x - 2 - k = x - (k + 2) := by omega
      rw [heq]
      refine rename_congr_all.1 (σ (x - (k + 2))) fun y => ?_
      dsimp only [Function.comp]
      omega

private theorem liftSubst_contract1_occ_le_all :
    let mkσ : LLLTerm → Nat → LLLTerm := fun b₀ => fun
      | 0 => .lightProm (some (.var 0)) b₀
      | 1 => .lightProm (some (.var 1)) b₀
      | x + 2 => .var (x + 2)
    (∀ (t : LLLTerm) (k : Nat) (b₀ : LLLTerm), closedAt 1 b₀ = true →
      occCount k (subst (liftSubst k (mkσ b₀)) t) ≤ occCount k t ∧
      occCount (k + 1) (subst (liftSubst k (mkσ b₀)) t) ≤ occCount (k + 1) t) ∧
    (∀ (o : Option LLLTerm) (k : Nat) (b₀ : LLLTerm), closedAt 1 b₀ = true →
      occCountOpt k (substOpt (liftSubst k (mkσ b₀)) o) ≤ occCountOpt k o ∧
      occCountOpt (k + 1) (substOpt (liftSubst k (mkσ b₀)) o) ≤ occCountOpt (k + 1) o) ∧
    (∀ (ts : List LLLTerm) (k : Nat) (b₀ : LLLTerm), closedAt 1 b₀ = true →
      occCountList k (substList (liftSubst k (mkσ b₀)) ts) ≤ occCountList k ts ∧
      occCountList (k + 1) (substList (liftSubst k (mkσ b₀)) ts) ≤ occCountList (k + 1) ts) := by
  intro mkσ
  have hlift_id : ∀ (b₀ : LLLTerm) (k x : Nat), x < k → liftSubst k (mkσ b₀) x = .var x := by
    intro b₀ k x hx
    simp [liftSubst, hx]
  have hlift_k : ∀ (b₀ : LLLTerm) (k : Nat), liftSubst k (mkσ b₀) k = rename (· + k) (mkσ b₀ 0) := by
    intro b₀ k
    simp [liftSubst]
  have hlift_k1 : ∀ (b₀ : LLLTerm) (k : Nat),
      liftSubst k (mkσ b₀) (k + 1) = rename (· + k) (mkσ b₀ 1) := by
    intro b₀ k
    have hlt : ¬ k + 1 < k := by omega
    have hsub : k + 1 - k = 1 := by omega
    simp [liftSubst, hlt, hsub]
  have hlift_gt : ∀ (b₀ : LLLTerm) (k d : Nat),
      liftSubst k (mkσ b₀) (k + d + 2) = .var (k + d + 2) := by
    intro b₀ k d
    have hlt : ¬ k + d + 2 < k := by omega
    have hsub : k + d + 2 - k = d + 2 := by omega
    simp [liftSubst, hlt, hsub, mkσ, rename]
    omega
  have hocc_b0 : ∀ (b₀ : LLLTerm), closedAt 1 b₀ = true →
      ∀ (z : Nat), 1 ≤ z → occCount z b₀ = 0 := by
    intro b₀ hb₀ z hz
    exact occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hb₀ z hz
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k b₀ hb₀
    by_cases hxk : x < k
    · rw [subst, hlift_id b₀ k x hxk]
      exact ⟨Nat.le_refl _, Nat.le_refl _⟩
    · have hxge : k ≤ x := by omega
      rcases Nat.eq_or_lt_of_le hxge with hkx | hxgt
      · subst hkx
        rw [subst, hlift_k b₀ k]
        have heq0 : rename (· + k) (mkσ b₀ 0) = .lightProm (some (.var k)) b₀ := by
          simp only [mkσ, rename, renameOpt, Nat.zero_add]
        rw [heq0]
        simp only [occCount, occCountOpt]
        exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      · have hx1 : k + 1 ≤ x := by omega
        rcases Nat.eq_or_lt_of_le hx1 with hxeq | hxgt1
        · subst hxeq
          rw [subst, hlift_k1 b₀ k]
          have heq1 : rename (· + k) (mkσ b₀ 1) = .lightProm (some (.var (k + 1))) b₀ := by
            simp only [mkσ, rename, renameOpt]
            exact congrArg (fun z => LLLTerm.lightProm (some (LLLTerm.var z)) b₀) (Nat.add_comm 1 k)
          rw [heq1]
          simp only [occCount, occCountOpt]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
        · obtain ⟨d, rfl⟩ : ∃ d, x = k + d + 2 := ⟨x - k - 2, by omega⟩
          rw [subst, hlift_gt b₀ k d]
          exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro k b₀ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 k b₀ hb₀
    simp only [subst, occCount]; omega
  · intro _ _ ih k b₀ hb₀
    obtain ⟨a, b⟩ := ih (k + 1) b₀ hb₀
    simp only [subst, occCount]
    rw [subst_congr_all.1 _ (liftSubst_add_1 k (mkσ b₀))]
    exact ⟨a, b⟩
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 k b₀ hb₀
    simp only [subst, occCount]; omega
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 k b₀ hb₀
    simp only [subst, occCount]; omega
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 (k + 2) b₀ hb₀
    simp only [subst, occCount]
    rw [subst_congr_all.1 _ (liftSubst_add_2 k (mkσ b₀))]
    have h21 : k + 1 + 2 = k + 2 + 1 := by omega
    rw [h21]
    exact ⟨by omega, by omega⟩
  · intro _ _ ih k b₀ hb₀; exact ih k b₀ hb₀
  · intro _ _ ih k b₀ hb₀; exact ih k b₀ hb₀
  · intro _ _ _ _ ihe ihs _ _ k b₀ hb₀
    obtain ⟨a1, b1⟩ := ihe k b₀ hb₀; obtain ⟨a2, b2⟩ := ihs k b₀ hb₀
    simp only [subst, occCount]; omega
  · intro b ih k b₀ hb₀
    have hsub : subst (fun x => tyShiftTerm (liftSubst k (mkσ b₀) x)) b =
        subst (liftSubst k (mkσ (tyShiftTerm b₀))) b := by
      refine subst_congr_all.1 b fun x => ?_
      rw [tyShiftTerm_liftSubst]
      have hmk : (fun y => tyShiftTerm (mkσ b₀ y)) = mkσ (tyShiftTerm b₀) := by
        funext y
        cases y with
        | zero => rfl
        | succ z => cases z with | zero => rfl | succ w => rfl
      rw [hmk]
    have hb₀' : closedAt 1 (tyShiftTerm b₀) = true := by
      dsimp only [tyShiftTerm]; rwa [closedAt_tySubstTerm_all.1]
    obtain ⟨a, c⟩ := ih k (tyShiftTerm b₀) hb₀'
    simp only [subst, occCount]
    rw [hsub]
    exact ⟨a, c⟩
  · intro _ _ ih k b₀ hb₀; exact ih k b₀ hb₀
  · intro _ _ iho _ k b₀ hb₀; exact iho k b₀ hb₀
  · intro _ _ iha _ k b₀ hb₀; exact iha k b₀ hb₀
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 k b₀ hb₀
    simp only [subst, occCount]; omega
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 (k + 2) b₀ hb₀
    simp only [subst, occCount]
    rw [subst_congr_all.1 _ (liftSubst_add_2 k (mkσ b₀))]
    have h21 : k + 1 + 2 = k + 2 + 1 := by omega
    rw [h21]
    exact ⟨by omega, by omega⟩
  · intro k b₀ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro _ ih k b₀ hb₀; exact ih k b₀ hb₀
  · intro k b₀ _; exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro _ _ ih1 ih2 k b₀ hb₀
    obtain ⟨a1, b1⟩ := ih1 k b₀ hb₀; obtain ⟨a2, b2⟩ := ih2 k b₀ hb₀
    simp only [substList, occCountList]; omega

private theorem occCount_substContract1_0_le {b₀ u : LLLTerm} (hb₀ : closedAt 1 b₀ = true) :
    occCount 0 (substContract1 (.lightProm (some (.var 0)) b₀)
      (.lightProm (some (.var 1)) b₀) u) ≤ occCount 0 u := by
  have heq : substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u =
      subst (liftSubst 0 (fun
        | 0 => .lightProm (some (.var 0)) b₀
        | 1 => .lightProm (some (.var 1)) b₀
        | x + 2 => .var (x + 2))) u := by
    refine subst_congr_all.1 u fun x => ?_
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hid : ∀ t, rename (· + 0) t = t := fun t =>
      (rename_congr_all.1 t fun _ => rfl).trans (rename_id_all.1 t)
    exact (hid _).symm
  rw [heq]
  exact (liftSubst_contract1_occ_le_all.1 u 0 b₀ hb₀).1

private theorem occCount_substContract1_1_le {b₀ u : LLLTerm} (hb₀ : closedAt 1 b₀ = true) :
    occCount 1 (substContract1 (.lightProm (some (.var 0)) b₀)
      (.lightProm (some (.var 1)) b₀) u) ≤ occCount 1 u := by
  have heq : substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u =
      subst (liftSubst 0 (fun
        | 0 => .lightProm (some (.var 0)) b₀
        | 1 => .lightProm (some (.var 1)) b₀
        | x + 2 => .var (x + 2))) u := by
    refine subst_congr_all.1 u fun x => ?_
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
    have hid : ∀ t, rename (· + 0) t = t := fun t =>
      (rename_congr_all.1 t fun _ => rfl).trans (rename_id_all.1 t)
    exact (hid _).symm
  rw [heq]
  exact (liftSubst_contract1_occ_le_all.1 u 0 b₀ hb₀).2

private theorem liftRen_inj {k : Nat} {ρ : Nat → Nat} (h : ∀ x y, ρ x = ρ y → x = y) :
    ∀ x y, liftRen k ρ x = liftRen k ρ y → x = y := by
  intro x y heq
  by_cases hx : x < k
  · by_cases hy : y < k
    · simp only [liftRen, hx, hy, ↓reduceIte] at heq
      exact heq
    · simp only [liftRen, hx, hy, ↓reduceIte] at heq
      omega
  · by_cases hy : y < k
    · simp only [liftRen, hx, hy, ↓reduceIte] at heq
      omega
    · simp only [liftRen, hx, hy, ↓reduceIte, Nat.add_right_cancel_iff] at heq
      have hsub := h (x - k) (y - k) heq
      omega

private theorem occCount_rename_inj_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat), (∀ x y, ρ x = ρ y → x = y) →
      ∀ x, occCount (ρ x) (rename ρ t) = occCount x t) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat), (∀ x y, ρ x = ρ y → x = y) →
      ∀ x, occCountOpt (ρ x) (renameOpt ρ o) = occCountOpt x o) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat), (∀ x y, ρ x = ρ y → x = y) →
      ∀ x, occCountList (ρ x) (renameList ρ ts) = occCountList x ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i ρ hinj x
    simp only [rename, occCount]
    by_cases hxi : x = i
    · subst hxi; simp
    · have hne : ρ x ≠ ρ i := fun heq => hxi (hinj x i heq)
      simp [hxi, hne]
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 ρ hinj x
    simp [rename, occCount, ih1 ρ hinj x, ih2 ρ hinj x]
  · intro _ _ ih ρ hinj x
    simp only [rename, occCount]
    have hx : ¬ x + 1 < 1 := by omega
    have hl : ρ x + 1 = liftRen 1 ρ (x + 1) := by simp [liftRen, hx]
    rw [hl]
    exact ih (liftRen 1 ρ) (liftRen_inj hinj) (x + 1)
  · intro _ _ ih1 ih2 ρ hinj x
    simp [rename, occCount, ih1 ρ hinj x, ih2 ρ hinj x]
  · intro _ _ ih1 ih2 ρ hinj x
    simp [rename, occCount, ih1 ρ hinj x, ih2 ρ hinj x]
  · intro _ _ ih1 ih2 ρ hinj x
    simp only [rename, occCount]
    have hx : ¬ x + 2 < 2 := by omega
    have hl : ρ x + 2 = liftRen 2 ρ (x + 2) := by simp [liftRen, hx]
    rw [ih1 ρ hinj x, hl, ih2 (liftRen 2 ρ) (liftRen_inj hinj) (x + 2)]
  · intro _ _ ih ρ hinj x; exact ih ρ hinj x
  · intro _ _ ih ρ hinj x; exact ih ρ hinj x
  · intro _ _ _ _ ihe ihs _ _ ρ hinj x
    simp [rename, occCount, ihe ρ hinj x, ihs ρ hinj x]
  · intro _ ih ρ hinj x; exact ih ρ hinj x
  · intro _ _ ih ρ hinj x; exact ih ρ hinj x
  · intro _ _ iho _ ρ hinj x; exact iho ρ hinj x
  · intro _ _ iha _ ρ hinj x; exact iha ρ hinj x
  · intro _ _ ih1 ih2 ρ hinj x
    simp [rename, occCount, ih1 ρ hinj x, ih2 ρ hinj x]
  · intro _ _ ih1 ih2 ρ hinj x
    simp only [rename, occCount]
    have hx : ¬ x + 2 < 2 := by omega
    have hl : ρ x + 2 = liftRen 2 ρ (x + 2) := by simp [liftRen, hx]
    rw [ih1 ρ hinj x, hl, ih2 (liftRen 2 ρ) (liftRen_inj hinj) (x + 2)]
  · intro _ _ _; rfl
  · intro _ ih ρ hinj x; exact ih ρ hinj x
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 ρ hinj x; simp [renameList, occCountList, ih1 ρ hinj x, ih2 ρ hinj x]

private theorem occCount_rename_add_exact (i j : Nat) (t : LLLTerm) :
    occCount (j + i) (rename (· + i) t) = occCount j t :=
  occCount_rename_inj_all.1 t (· + i) (fun _ _ h => by omega) j

private theorem liftSubst_spliceSubst (d i m : Nat) (b₀ : LLLTerm) :
    ∀ x,
      liftSubst d (fun y =>
        if y < i then .var y
        else if (y == i) = true then rename (· + i) b₀
        else .var (y - 1 + m)) x =
      (if x < i + d then .var x
       else if (x == i + d) = true then rename (· + (i + d)) b₀
       else .var (x - 1 + m)) := by
  intro x
  by_cases hxd : x < d
  · have hxid : x < i + d := by omega
    simp [liftSubst, hxd, hxid]
  · by_cases hxi : x - d < i
    · have hxid : x < i + d := by omega
      simp only [liftSubst, hxd, hxi, ↓reduceIte, rename, hxid]
      congr 1
      omega
    · by_cases hxeq : x - d = i
      · have hbeq1 : ((x - d) == i) = true := beq_iff_eq.mpr hxeq
        have hxidn : ¬ x < i + d := by omega
        have hbeq2 : (x == i + d) = true := beq_iff_eq.mpr (by omega)
        simp only [liftSubst, hxd, hxi, hbeq1, ↓reduceIte, hxidn, hbeq2, rename_comp_all.1]
        refine rename_congr_all.1 b₀ fun y => ?_
        dsimp only [Function.comp]
        omega
      · have hneq1 : ((x - d) == i) = false := beq_false_of_ne hxeq
        have hxidn : ¬ x < i + d := by omega
        have hneq2 : (x == i + d) = false := beq_false_of_ne (by omega)
        have hxdge : d + 1 ≤ x := by omega
        have hdle : d ≤ x := by omega
        simp only [liftSubst, hxd, hxidn, ↓reduceIte, hneq2]
        simp only [hxi, hneq1, ↓reduceIte]
        simp [rename]
        omega

private theorem tyShiftTerm_spliceSubst (i m : Nat) (b₀ : LLLTerm) :
    ∀ x,
      tyShiftTerm (if x < i then .var x
        else if (x == i) = true then rename (· + i) b₀
        else .var (x - 1 + m)) =
      (if x < i then .var x
       else if (x == i) = true then rename (· + i) (tyShiftTerm b₀)
       else .var (x - 1 + m)) := by
  intro x
  by_cases hxi : x < i
  · simp [hxi, tyShiftTerm, tySubstTerm]
  · by_cases hxeq : x = i
    · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
      simp [hxi, hbeq, tyShiftTerm, tySubstTerm_rename_all.1]
    · have hneq : (x == i) = false := beq_false_of_ne hxeq
      simp [hxi, hneq, tyShiftTerm, tySubstTerm]

private theorem occCount_substSplice_bounds_all :
    (∀ (b : LLLTerm) (i m : Nat) (b₀ : LLLTerm),
      (∀ (j : Nat), j < m → occCount (i + j) (substSplice i m b₀ b) ≤ occCount i b * occCount j b₀) ∧
      (closedAt m b₀ = true → ∀ (k : Nat),
        occCount (i + m + k) (substSplice i m b₀ b) ≤ occCount (i + 1 + k) b)) ∧
    (∀ (o : Option LLLTerm) (i m : Nat) (b₀ : LLLTerm),
      (∀ (j : Nat), j < m →
        occCountOpt (i + j) (substOpt (fun x =>
          if x < i then .var x else if (x == i) = true then rename (· + i) b₀
          else .var (x - 1 + m)) o) ≤ occCountOpt i o * occCount j b₀) ∧
      (closedAt m b₀ = true → ∀ (k : Nat),
        occCountOpt (i + m + k) (substOpt (fun x =>
          if x < i then .var x else if (x == i) = true then rename (· + i) b₀
          else .var (x - 1 + m)) o) ≤ occCountOpt (i + 1 + k) o)) ∧
    (∀ (ts : List LLLTerm) (i m : Nat) (b₀ : LLLTerm),
      (∀ (j : Nat), j < m →
        occCountList (i + j) (substList (fun x =>
          if x < i then .var x else if (x == i) = true then rename (· + i) b₀
          else .var (x - 1 + m)) ts) ≤ occCountList i ts * occCount j b₀) ∧
      (closedAt m b₀ = true → ∀ (k : Nat),
        occCountList (i + m + k) (substList (fun x =>
          if x < i then .var x else if (x == i) = true then rename (· + i) b₀
          else .var (x - 1 + m)) ts) ≤ occCountList (i + 1 + k) ts)) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · by_cases hxi : x < i
      · simp only [substSplice, subst, hxi, ↓reduceIte]
        simp only [occCount]
        have hne : ¬ i + j = x := by omega
        have hbeq : (i + j == x) = false := beq_false_of_ne hne
        simp [hbeq]
      · by_cases hxeq : x = i
        · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
          simp only [substSplice, subst, hxi, ↓reduceIte, hbeq]
          rw [Nat.add_comm i j, occCount_rename_add_exact, hxeq]
          simp [occCount]
        · have hneq : (x == i) = false := beq_false_of_ne hxeq
          simp only [substSplice, subst, hxi, ↓reduceIte, hneq]
          have hne : ¬ i + j = x - 1 + m := by omega
          have hbeq : (i + j == x - 1 + m) = false := beq_false_of_ne hne
          simp [occCount, hbeq]
    · by_cases hxi : x < i
      · simp only [substSplice, subst, hxi, ↓reduceIte]
        have hne : ¬ i + m + k = x := by omega
        have hbeq : (i + m + k == x) = false := beq_false_of_ne hne
        simp [occCount, hbeq]
      · by_cases hxeq : x = i
        · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
          simp only [substSplice, subst, hxi, ↓reduceIte, hbeq]
          have hcl' : closedAt (i + m) (rename (· + i) b₀) = true :=
            closedAt_rename_bound_all.1 b₀ m (i + m) (· + i) hcl fun y hy => by omega
          have hz := occCount_eq_zero_of_closedAt_all_local.1 _ (i + m) hcl' (i + m + k) (by omega)
          rw [hz]
          exact Nat.zero_le _
        · have hneq : (x == i) = false := beq_false_of_ne hxeq
          simp only [substSplice, subst, hxi, ↓reduceIte, hneq, Bool.false_eq_true]
          by_cases hxk : x = i + 1 + k
          · subst hxk
            have h1 : i + 1 + k - 1 + m = i + m + k := by omega
            rw [h1]
            simp [occCount]
          · have h1 : ¬ i + m + k = x - 1 + m := by omega
            have hb1 : (i + m + k == x - 1 + m) = false := beq_false_of_ne h1
            simp [occCount, hb1]
  · intro i m b₀
    exact ⟨fun _ _ => by simp [substSplice, subst, occCount], fun _ _ => by simp [substSplice, subst, occCount]⟩
  · intro _ _ ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      calc occCount (i + j) _ + occCount (i + j) _
          ≤ occCount i _ * occCount j b₀ + occCount i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCount i _ + occCount i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substSplice, subst, occCount]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)
  · intro _ b ih i m b₀
    obtain ⟨a, c⟩ := ih (i + 1) m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 1 i m b₀)]
      have hord : i + j + 1 = i + 1 + j := by omega
      rw [hord]
      exact a j hj
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 1 i m b₀)]
      have hord : i + m + k + 1 = i + 1 + m + k := by omega
      have hord2 : i + 1 + k + 1 = i + 1 + 1 + k := by omega
      rw [hord, hord2]
      exact c hcl k
  · intro _ _ ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      calc occCount (i + j) _ + occCount (i + j) _
          ≤ occCount i _ * occCount j b₀ + occCount i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCount i _ + occCount i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substSplice, subst, occCount]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)
  · intro _ _ ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      calc occCount (i + j) _ + occCount (i + j) _
          ≤ occCount i _ * occCount j b₀ + occCount i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCount i _ + occCount i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substSplice, subst, occCount]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)
  · intro _ b ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 (i + 2) m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 2 i m b₀)]
      have hord : i + j + 2 = i + 2 + j := by omega
      rw [hord]
      have hle := Nat.add_le_add (a1 j hj) (a2 j hj)
      simpa [substSplice, Nat.add_mul] using hle
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 2 i m b₀)]
      have hord : i + m + k + 2 = i + 2 + m + k := by omega
      rw [hord]
      have hb2 := b2 hcl k
      have hk1 : i + 1 + k + 2 = i + 2 + 1 + k := by omega
      rw [hk1]
      exact Nat.add_le_add (b1 hcl k) hb2
  · intro _ _ ih i m b₀; exact ih i m b₀
  · intro _ _ ih i m b₀; exact ih i m b₀
  · intro _ _ _ _ ih1 ih2 _ _ i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      calc occCountList (i + j) _ + occCount (i + j) _
          ≤ occCountList i _ * occCount j b₀ + occCount i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCountList i _ + occCount i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substSplice, subst, occCount]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)
  · intro b ih i m b₀
    obtain ⟨a, c⟩ := ih i m (tyShiftTerm b₀)
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (tyShiftTerm_spliceSubst i m b₀)]
      have hocc : occCount j (tyShiftTerm b₀) = occCount j b₀ := occCount_tySubstTerm_all.1 _ _ _
      simpa only [substSplice, hocc] using a j hj
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (tyShiftTerm_spliceSubst i m b₀)]
      have hcl' : closedAt m (tyShiftTerm b₀) = true := by
        dsimp only [tyShiftTerm]
        rwa [closedAt_tySubstTerm_all.1]
      simpa only [substSplice] using c hcl' k
  · intro _ _ ih i m b₀; exact ih i m b₀
  · intro _ _ ih _ i m b₀
    obtain ⟨a, c⟩ := ih i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simpa [substSplice, subst, occCount] using a j hj
    · simpa [substSplice, subst, occCount] using c hcl k
  · intro _ _ ih _ i m b₀
    obtain ⟨a, c⟩ := ih i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simpa [substSplice, subst, occCount] using a j hj
    · simpa [substSplice, subst, occCount] using c hcl k
  · intro _ _ ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      calc occCount (i + j) _ + occCount (i + j) _
          ≤ occCount i _ * occCount j b₀ + occCount i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCount i _ + occCount i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substSplice, subst, occCount]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)
  · intro _ b ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 (i + 2) m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 2 i m b₀)]
      have hord : i + j + 2 = i + 2 + j := by omega
      rw [hord]
      have hle := Nat.add_le_add (a1 j hj) (a2 j hj)
      simpa [substSplice, Nat.add_mul] using hle
    · simp only [substSplice, subst, occCount]
      rw [subst_congr_all.1 b (liftSubst_spliceSubst 2 i m b₀)]
      have hord : i + m + k + 2 = i + 2 + m + k := by omega
      rw [hord]
      have hb2 := b2 hcl k
      have hk1 : i + 1 + k + 2 = i + 2 + 1 + k := by omega
      rw [hk1]
      exact Nat.add_le_add (b1 hcl k) hb2
  · intro i m b₀
    exact ⟨fun _ _ => by simp [substOpt, occCountOpt], fun _ _ => by simp [substOpt, occCountOpt]⟩
  · intro _ ih i m b₀; exact ih i m b₀
  · intro i m b₀
    exact ⟨fun _ _ => by simp [substList, occCountList], fun _ _ => by simp [substList, occCountList]⟩
  · intro _ _ ih1 ih2 i m b₀
    obtain ⟨a1, b1⟩ := ih1 i m b₀
    obtain ⟨a2, b2⟩ := ih2 i m b₀
    refine ⟨fun j hj => ?_, fun hcl k => ?_⟩
    · simp only [substList, occCountList]
      calc occCount (i + j) _ + occCountList (i + j) _
          ≤ occCount i _ * occCount j b₀ + occCountList i _ * occCount j b₀ := Nat.add_le_add (a1 j hj) (a2 j hj)
        _ = (occCount i _ + occCountList i _) * occCount j b₀ := (Nat.add_mul _ _ _).symm
    · simp only [substList, occCountList]
      exact Nat.add_le_add (b1 hcl k) (b2 hcl k)

private theorem occCount_substSplice_here_le {i m j : Nat} {b₀ b : LLLTerm} (hj : j < m) :
    occCount (i + j) (substSplice i m b₀ b) ≤ occCount i b * occCount j b₀ :=
  (occCount_substSplice_bounds_all.1 b i m b₀).1 j hj

private theorem occCount_substSplice_above_le {i m k : Nat} {b₀ b : LLLTerm}
    (hcl : closedAt m b₀ = true) :
    occCount (i + m + k) (substSplice i m b₀ b) ≤ occCount (i + 1 + k) b :=
  (occCount_substSplice_bounds_all.1 b i m b₀).2 hcl k

private theorem substTop_substTop_eq {b₁ b₀ b : LLLTerm} (hb : closedAt 1 b = true) :
    substTop b₁ (substTop b₀ b) = substTop (substTop b₁ b₀) b := by
  simp only [substTop, subst_comp_all.1]
  refine subst_congr_below hb fun x hx => ?_
  have hx0 : x = 0 := by omega
  subst hx0
  rfl

private theorem substPair_substContract1_eq (p b₀ u : LLLTerm) :
    substPair p p (substContract1 (.lightProm (some (.var 0)) b₀)
      (.lightProm (some (.var 1)) b₀) u) =
      substPair (.lightProm (some p) b₀) (.lightProm (some p) b₀) u := by
  simp only [substPair, substContract1, subst_comp_all.1]
  refine subst_congr_all.1 u fun
    | 0 => by simp [subst, substOpt]
    | 1 => by simp [subst, substOpt]
    | x + 2 => rfl

private theorem substContract1_substContract1_join {b₁ b₀ u : LLLTerm}
    (hb₁ : closedAt 1 b₁ = true) (hb₁_occ : occCount 0 b₁ ≤ 1)
    (hb₀ : closedAt 1 b₀ = true) (hb₀_occ : occCount 0 b₀ ≤ 1) :
    ∃ n, LLLSteps
      (substContract1 (.lightProm (some (.var 0)) b₁) (.lightProm (some (.var 1)) b₁)
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u))
      n
      (substContract1 (.lightProm (some (.var 0)) (substTop b₁ b₀))
        (.lightProm (some (.var 1)) (substTop b₁ b₀)) u) := by
  have hcomp :
      substContract1 (.lightProm (some (.var 0)) b₁) (.lightProm (some (.var 1)) b₁)
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) u) =
      subst (fun
        | 0 => .lightProm (some (.lightProm (some (.var 0)) b₁)) b₀
        | 1 => .lightProm (some (.lightProm (some (.var 1)) b₁)) b₀
        | x + 2 => .var (x + 2)) u := by
    simp only [substContract1, subst_comp_all.1]
    refine subst_congr_all.1 u fun
      | 0 => by simp [subst, substOpt]
      | 1 => by simp [subst, substOpt]
      | x + 2 => rfl
  rw [hcomp]
  dsimp only [substContract1]
  refine lllSteps_subst_pointwise.1 u _ _ fun
    | 0 => ⟨1, lllSteps_single (.betaLightLight1 (.var 0) b₁ b₀ hb₀_occ hb₀ hb₁_occ hb₁)⟩
    | 1 => ⟨1, lllSteps_single (.betaLightLight1 (.var 1) b₁ b₀ hb₀_occ hb₀ hb₁_occ hb₁)⟩
    | x + 2 => ⟨0, .refl _⟩

private theorem subst_var (σ : Nat → LLLTerm) (x : Nat) : subst σ (.var x) = σ x := rfl

private theorem rename_var (ρ : Nat → Nat) (x : Nat) : rename ρ (.var x) = .var (ρ x) := rfl

private theorem substSplice_substTop {i m : Nat} {b₁ b₀ b : LLLTerm}
    (hb₀ : closedAt 1 b₀ = true) :
    substSplice i m b₁ (substSplice i 1 b₀ b) = substSplice i m (substTop b₁ b₀) b := by
  simp only [substSplice, subst_comp_all.1]
  refine subst_congr_all.1 b fun x => ?_
  by_cases hxi : x < i
  · simp only [hxi, ↓reduceIte]
    rw [subst_var]
    simp only [hxi, ↓reduceIte]
  · by_cases hxeq : x = i
    · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
      simp only [hxi, ↓reduceIte, hbeq, subst_rename_all.1]
      rw [substTop, rename_subst_all.1]
      refine subst_congr_below hb₀ fun y hy => ?_
      have hy0 : y = 0 := by omega
      subst hy0
      simp only [Nat.zero_add, Nat.lt_irrefl, ↓reduceIte, beq_self_eq_true]
    · have hneq : (x == i) = false := beq_false_of_ne hxeq
      have hgt : ¬ x - 1 + 1 < i := by omega
      have hne2 : (x - 1 + 1 == i) = false := beq_false_of_ne (by omega)
      simp only [hxi, ↓reduceIte, hneq, Bool.false_eq_true]
      rw [subst_var]
      simp only [hgt, ↓reduceIte, hne2, Bool.false_eq_true]
      congr 1

private theorem substSplice_assoc {i j m₁ m₂ : Nat} {b₁ b₀ b : LLLTerm}
    (hj : j + 1 ≤ m₁) :
    substSplice (i + j) m₂ b₁ (substSplice i m₁ b₀ b) =
      substSplice i (m₁ - 1 + m₂) (substSplice j m₂ b₁ b₀) b := by
  simp only [substSplice, subst_comp_all.1]
  refine subst_congr_all.1 b fun x => ?_
  by_cases hxi : x < i
  · have hlt : x < i + j := by omega
    simp only [hxi, ↓reduceIte]
    rw [subst_var]
    simp only [hlt, ↓reduceIte]
  · by_cases hxeq : x = i
    · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
      simp only [hxi, ↓reduceIte, hbeq, subst_rename_all.1, rename_subst_all.1]
      refine subst_congr_all.1 b₀ fun y => ?_
      by_cases hyj : y < j
      · have hlt : y + i < i + j := by omega
        simp only [hyj, ↓reduceIte, hlt]
        rw [rename_var]
      · by_cases hyeq : y = j
        · have hbeq1 : (y + i == i + j) = true := beq_iff_eq.mpr (by omega)
          have hbeq2 : (y == j) = true := beq_iff_eq.mpr hyeq
          have hnlt : ¬ y + i < i + j := by omega
          simp only [hyj, ↓reduceIte, hbeq2, hnlt, hbeq1, rename_comp_all.1]
          refine rename_congr_all.1 b₁ fun z => ?_
          dsimp only [Function.comp]
          omega
        · have hneq1 : (y + i == i + j) = false := beq_false_of_ne (by omega)
          have hneq2 : (y == j) = false := beq_false_of_ne hyeq
          have hnlt : ¬ y + i < i + j := by omega
          have hyge : 1 ≤ y := by omega
          simp only [hyj, ↓reduceIte, hneq2, hnlt, hneq1, Bool.false_eq_true]
          rw [rename_var]
          have hsub : y - 1 + m₂ + i = y + i - 1 + m₂ := by omega
          rw [hsub]
    · have hneq : (x == i) = false := beq_false_of_ne hxeq
      have hnlt : ¬ x - 1 + m₁ < i + j := by omega
      have hneq2 : (x - 1 + m₁ == i + j) = false := beq_false_of_ne (by omega)
      have hxge : 1 ≤ x := by omega
      simp only [hxi, ↓reduceIte, hneq, Bool.false_eq_true]
      rw [subst_var]
      simp only [hnlt, ↓reduceIte, hneq2, Bool.false_eq_true]
      have hsub : x - 1 + m₁ - 1 + m₂ = x - 1 + (m₁ - 1 + m₂) := by omega
      rw [hsub]

private theorem substSplice_comm {i₁ k m₁ m₂ : Nat} {b₁ b₂ b : LLLTerm}
    (hb₁ : closedAt m₁ b₁ = true) :
    substSplice (i₁ + m₁ + k) m₂ b₂ (substSplice i₁ m₁ b₁ b) =
      substSplice i₁ m₁ b₁ (substSplice (i₁ + 1 + k) m₂ b₂ b) := by
  simp only [substSplice, subst_comp_all.1]
  refine subst_congr_all.1 b fun x => ?_
  by_cases hx1 : x < i₁
  · have hlt_a : x < i₁ + m₁ + k := by omega
    have hlt_b : x < i₁ + 1 + k := by omega
    simp only [hx1, ↓reduceIte, hlt_b]
    rw [subst_var, subst_var]
    simp only [hlt_a, hx1, ↓reduceIte]
  · by_cases hx1eq : x = i₁
    · have hbeq : (x == i₁) = true := beq_iff_eq.mpr hx1eq
      have hlt_b : x < i₁ + 1 + k := by omega
      simp only [hx1, ↓reduceIte, hbeq, hlt_b]
      rw [subst_var]
      simp only [hx1, ↓reduceIte, hbeq]
      have hcl' : closedAt (i₁ + m₁ + k) (rename (· + i₁) b₁) = true :=
        closedAt_rename_bound_all.1 b₁ m₁ (i₁ + m₁ + k) (· + i₁) hb₁ fun y hy => by omega
      conv =>
        rhs
        rw [← subst_id_all.1 (rename (· + i₁) b₁)]
      refine subst_congr_below hcl' fun y hy => ?_
      simp [hy]
    · have hne1 : (x == i₁) = false := beq_false_of_ne hx1eq
      by_cases hx2 : x < i₁ + 1 + k
      · have hlt_a : x - 1 + m₁ < i₁ + m₁ + k := by omega
        simp only [hx1, ↓reduceIte, hne1, hx2, Bool.false_eq_true]
        rw [subst_var, subst_var]
        simp only [hlt_a, hx1, hne1, ↓reduceIte, Bool.false_eq_true]
      · by_cases hx2eq : x = i₁ + 1 + k
        · have hbeq_b : (x == i₁ + 1 + k) = true := beq_iff_eq.mpr hx2eq
          have hnlt_a : ¬ x - 1 + m₁ < i₁ + m₁ + k := by omega
          have hbeq_a : (x - 1 + m₁ == i₁ + m₁ + k) = true := beq_iff_eq.mpr (by omega)
          simp only [hx1, ↓reduceIte, hne1, hx2, hbeq_b, Bool.false_eq_true]
          rw [subst_var]
          simp only [hnlt_a, ↓reduceIte, hbeq_a, subst_rename_all.1]
          have h1 : ∀ y, (fun z =>
              if z < i₁ then .var z else if (z == i₁) = true then rename (· + i₁) b₁ else .var (z - 1 + m₁))
              (y + (i₁ + 1 + k)) = .var (y + (i₁ + m₁ + k)) := by
            intro y
            have hn1 : ¬ y + (i₁ + 1 + k) < i₁ := by omega
            have hne_i : (y + (i₁ + 1 + k) == i₁) = false := beq_false_of_ne (by omega)
            simp only [hn1, ↓reduceIte, hne_i, Bool.false_eq_true]
            congr 1
            have hy1 : y + (i₁ + 1 + k) - 1 + m₁ = y + (i₁ + m₁ + k) := by omega
            exact hy1
          rw [subst_congr_all.1 b₂ h1, ← rename_eq_subst_all.1]
        · have hne2 : (x == i₁ + 1 + k) = false := beq_false_of_ne hx2eq
          have hnlt_a : ¬ x - 1 + m₁ < i₁ + m₁ + k := by omega
          have hne_a : (x - 1 + m₁ == i₁ + m₁ + k) = false := beq_false_of_ne (by omega)
          have hnlt_b : ¬ x - 1 + m₂ < i₁ := by omega
          have hne_b : (x - 1 + m₂ == i₁) = false := beq_false_of_ne (by omega)
          simp only [hx1, ↓reduceIte, hne1, hx2, hne2, Bool.false_eq_true]
          rw [subst_var, subst_var]
          simp only [hnlt_a, ↓reduceIte, hne_a, hnlt_b, hne_b, Bool.false_eq_true]
          have hxge : 1 ≤ x := by omega
          have hsub : x - 1 + m₁ - 1 + m₂ = x - 1 + m₂ - 1 + m₁ := by omega
          rw [hsub]

private theorem lllStepList_length :
    ∀ {ts ts' : List LLLTerm}, LLLStepList ts ts' → ts'.length = ts.length
  | _, _, .head _ => rfl
  | _, _, .tail ht => congrArg Nat.succ (lllStepList_length ht)

private theorem lllSteps_substPrefix_arg {vs₁ vs₂ : List LLLTerm} {u : LLLTerm}
    (hlen : vs₁.length = vs₂.length)
    (hstep : ∀ i (hi : i < vs₁.length), ∃ n, LLLSteps (vs₁[i]'hi) n (vs₂[i]'(hlen ▸ hi))) :
    ∃ n, LLLSteps (substPrefix vs₁ u) n (substPrefix vs₂ u) := by
  refine lllSteps_subst_pointwise.1 u _ _ fun x => ?_
  by_cases hx : x < vs₁.length
  · have hx2 : x < vs₂.length := hlen ▸ hx
    simp only [hx, hx2, ↓reduceDIte]
    exact hstep x hx
  · have hx2 : ¬ x < vs₂.length := by omega
    simp only [hx2, ↓reduceDIte, hlen]
    exact ⟨0, .refl _⟩

private theorem lllStepsList_getElem_step :
    ∀ {xs ys : List LLLTerm} (h : LLLStepList xs ys) i (hi : i < xs.length),
      ∃ n, LLLSteps (xs[i]'hi) n (ys[i]'(lllStepList_length h ▸ hi))
  | _ :: _, _ :: _, .head h, 0, _ => ⟨1, lllSteps_single h⟩
  | _ :: _, _ :: _, .head _, _ + 1, _ => ⟨0, .refl _⟩
  | _ :: _, _ :: _, .tail _, 0, _ => ⟨0, .refl _⟩
  | _ :: _, _ :: _, .tail ht, i + 1, hi => lllStepsList_getElem_step ht i (Nat.lt_of_succ_lt_succ hi)

private theorem lllStep_var_false {i : Nat} {t' : LLLTerm} (h : LLLStep (.var i) t') : False := by
  cases h

private theorem lllStep_unitVal_false {t' : LLLTerm} (h : LLLStep .unitVal t') : False := by
  cases h

private theorem lllStep_lam_inv {ty : LLLTy} {b t' : LLLTerm}
    (h : LLLStep (.lam ty b) t') : ∃ b', t' = .lam ty b' ∧ LLLStep b b' := by
  cases h with
  | stepLam hb => exact ⟨_, rfl, hb⟩

private theorem lllStep_pair_inv {a b t' : LLLTerm}
    (h : LLLStep (.pair a b) t') :
    (∃ a', t' = .pair a' b ∧ LLLStep a a') ∨ (∃ b', t' = .pair a b' ∧ LLLStep b b') := by
  cases h with
  | stepPairL ha => exact Or.inl ⟨_, rfl, ha⟩
  | stepPairR hb => exact Or.inr ⟨_, rfl, hb⟩

private theorem lllStep_inl_inv {ty : LLLTy} {v t' : LLLTerm}
    (h : LLLStep (.inl ty v) t') : ∃ v', t' = .inl ty v' ∧ LLLStep v v' := by
  cases h with
  | stepInl hv => exact ⟨_, rfl, hv⟩

private theorem lllStep_inr_inv {ty : LLLTy} {v t' : LLLTerm}
    (h : LLLStep (.inr ty v) t') : ∃ v', t' = .inr ty v' ∧ LLLStep v v' := by
  cases h with
  | stepInr hv => exact ⟨_, rfl, hv⟩

private theorem lllStep_tLam_inv {b t' : LLLTerm}
    (h : LLLStep (.tLam b) t') : ∃ b', t' = .tLam b' ∧ LLLStep b b' := by
  cases h with
  | stepTLam hb => exact ⟨_, rfl, hb⟩

private theorem lllStep_lightProm_inv {arg? : Option LLLTerm} {b t' : LLLTerm}
    (h : LLLStep (.lightProm arg? b) t') :
    (∃ b₀, arg? = some (.lightProm none b₀) ∧ occCount 0 b ≤ 1 ∧ closedAt 1 b = true ∧
        closedAt 0 b₀ = true ∧ t' = .lightProm none (substTop b₀ b)) ∨
    (∃ s b₀, arg? = some (.lightProm (some s) b₀) ∧ occCount 0 b ≤ 1 ∧ closedAt 1 b = true ∧
        occCount 0 b₀ ≤ 1 ∧ closedAt 1 b₀ = true ∧ t' = .lightProm (some s) (substTop b₀ b)) ∨
    (∃ s s', arg? = some s ∧ t' = .lightProm (some s') b ∧ LLLStep s s') ∨
    (∃ b', t' = .lightProm arg? b' ∧ LLLStep b b') := by
  cases h with
  | betaLightLight0 b₀ _ h0 hc hc0 => exact Or.inl ⟨b₀, rfl, h0, hc, hc0, rfl⟩
  | betaLightLight1 s b₀ _ h0 hc hb hc0 => exact Or.inr (Or.inl ⟨s, b₀, rfl, h0, hc, hb, hc0, rfl⟩)
  | stepLightPromArg hs => exact Or.inr (Or.inr (Or.inl ⟨_, _, rfl, rfl, hs⟩))
  | stepLightPromBody hb => exact Or.inr (Or.inr (Or.inr ⟨_, rfl, hb⟩))

private theorem lllStep_weakenBang_inv {s u t' : LLLTerm}
    (h : LLLStep (.weakenBang s u) t') :
    (∃ b₀, s = .lightProm none b₀ ∧ t' = u) ∨
    (∃ s₁ b₀, s = .lightProm (some s₁) b₀ ∧ t' = .weakenBang s₁ u) ∨
    (∃ s₁ b, s = .weakenBang s₁ b ∧ t' = .weakenBang s₁ (.weakenBang b u)) ∨
    (∃ s₁ b, s = .contractBang s₁ b ∧ t' = .contractBang s₁ (.weakenBang b (rename (· + 2) u))) ∨
    (∃ s', t' = .weakenBang s' u ∧ LLLStep s s') ∨
    (∃ u', t' = .weakenBang s u' ∧ LLLStep u u') := by
  cases h with
  | betaWeaken0 b₀ _ => exact Or.inl ⟨b₀, rfl, rfl⟩
  | betaWeaken1 s₁ b₀ _ => exact Or.inr (Or.inl ⟨s₁, b₀, rfl, rfl⟩)
  | commWeakWeak s₁ b _ => exact Or.inr (Or.inr (Or.inl ⟨s₁, b, rfl, rfl⟩))
  | commWeakCont s₁ b _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s₁, b, rfl, rfl⟩)))
  | stepWeakenScrut hs => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hs⟩))))
  | stepWeakenBody hu => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hu⟩))))

private theorem lllStep_contractBang_inv {s u t' : LLLTerm}
    (h : LLLStep (.contractBang s u) t') :
    (∃ b₀, s = .lightProm none b₀ ∧ occCount 0 u ≤ 1 ∧ occCount 1 u ≤ 1 ∧ closedAt 0 b₀ = true ∧
        t' = substPair (.lightProm none b₀) (.lightProm none b₀) u) ∨
    (∃ s₁ b₀, s = .lightProm (some s₁) b₀ ∧ occCount 0 u ≤ 1 ∧ occCount 1 u ≤ 1 ∧
        occCount 0 b₀ ≤ 1 ∧ closedAt 1 b₀ = true ∧
        t' = .contractBang s₁ (substContract1 (.lightProm (some (.var 0)) b₀)
          (.lightProm (some (.var 1)) b₀) u)) ∨
    (∃ s₁ b, s = .weakenBang s₁ b ∧ t' = .weakenBang s₁ (.contractBang b u)) ∨
    (∃ s₁ b, s = .contractBang s₁ b ∧
        t' = .contractBang s₁ (.contractBang b (rename (liftRen 2 (· + 2)) u))) ∨
    (∃ s', t' = .contractBang s' u ∧ LLLStep s s') ∨
    (∃ u', t' = .contractBang s u' ∧ LLLStep u u') := by
  cases h with
  | betaContract0 b₀ _ h0 h1 hc => exact Or.inl ⟨b₀, rfl, h0, h1, hc, rfl⟩
  | betaContract1 s₁ b₀ _ h0 h1 hb hc => exact Or.inr (Or.inl ⟨s₁, b₀, rfl, h0, h1, hb, hc, rfl⟩)
  | commContWeak s₁ b _ => exact Or.inr (Or.inr (Or.inl ⟨s₁, b, rfl, rfl⟩))
  | commContCont s₁ b _ => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨s₁, b, rfl, rfl⟩)))
  | stepContractScrut hs => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, hs⟩))))
  | stepContractBody hu => exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hu⟩))))

private theorem lllStepList_append_cons_inv :
    ∀ {xs₁ xs₂ : List LLLTerm} {x : LLLTerm} {ys : List LLLTerm},
      LLLStepList (xs₁ ++ x :: xs₂) ys →
      (∃ xs₁', ys = xs₁' ++ x :: xs₂ ∧ LLLStepList xs₁ xs₁') ∨
      (∃ x', ys = xs₁ ++ x' :: xs₂ ∧ LLLStep x x') ∨
      (∃ xs₂', ys = xs₁ ++ x :: xs₂' ∧ LLLStepList xs₂ xs₂')
  | [], xs₂, x, ys, h => by
      cases h with
      | head hx => exact Or.inr (Or.inl ⟨_, rfl, hx⟩)
      | tail hxs₂ => exact Or.inr (Or.inr ⟨_, rfl, hxs₂⟩)
  | a :: xs₁, xs₂, x, ys, h => by
      cases h with
      | head ha => exact Or.inl ⟨_, rfl, .head ha⟩
      | tail htail =>
          rcases lllStepList_append_cons_inv htail with ⟨xs₁', rfl, h1⟩ | ⟨x', rfl, hx⟩ | ⟨xs₂', rfl, h2⟩
          · exact Or.inl ⟨a :: xs₁', rfl, .tail h1⟩
          · exact Or.inr (Or.inl ⟨x', rfl, hx⟩)
          · exact Or.inr (Or.inr ⟨xs₂', rfl, h2⟩)

private theorem lllStepList_append_left :
    ∀ (zs : List LLLTerm) {xs ys : List LLLTerm}, LLLStepList xs ys → LLLStepList (zs ++ xs) (zs ++ ys)
  | [], _, _, h => h
  | _ :: zs, _, _, h => .tail (lllStepList_append_left zs h)

private theorem lllStepList_append_right (zs : List LLLTerm) :
    ∀ {xs ys : List LLLTerm}, LLLStepList xs ys → LLLStepList (xs ++ zs) (ys ++ zs)
  | _, _, .head h => .head h
  | _, _, .tail h => .tail (lllStepList_append_right zs h)

private theorem list_append_cons_eq_append_cons {α : Type} :
    ∀ {xs₁ xs₂ ys₁ ys₂ : List α} {x y : α},
      xs₁ ++ x :: xs₂ = ys₁ ++ y :: ys₂ →
      (xs₁ = ys₁ ∧ x = y ∧ xs₂ = ys₂) ∨
      (∃ mid, ys₁ = xs₁ ++ x :: mid ∧ xs₂ = mid ++ y :: ys₂) ∨
      (∃ mid, xs₁ = ys₁ ++ y :: mid ∧ ys₂ = mid ++ x :: xs₂)
  | [], xs₂, [], ys₂, x, y, h => by
      injection h with hxy hrest
      exact Or.inl ⟨rfl, hxy, hrest⟩
  | [], xs₂, y₀ :: ys₁, ys₂, x, y, h => by
      injection h with hxy hrest
      subst hxy
      exact Or.inr (Or.inl ⟨ys₁, rfl, hrest⟩)
  | x₀ :: xs₁, xs₂, [], ys₂, x, y, h => by
      injection h with hxy hrest
      subst hxy
      exact Or.inr (Or.inr ⟨xs₁, rfl, hrest.symm⟩)
  | x₀ :: xs₁, xs₂, y₀ :: ys₁, ys₂, x, y, h => by
      injection h with hhd htl
      subst hhd
      rcases list_append_cons_eq_append_cons htl with ⟨rfl, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨mid, rfl, rfl⟩)
      · exact Or.inr (Or.inr ⟨mid, rfl, rfl⟩)

private theorem rename_add2_liftRen2_comp (t : LLLTerm) :
    rename (liftRen 2 (· + 2)) (rename (· + 2) t) =
      rename (· + 2) (rename (· + 2) t) := by
  simp only [rename_comp_all.1]
  refine rename_congr_all.1 t fun x => ?_
  dsimp only [Function.comp]
  have hn : ¬ x + 2 < 2 := by omega
  simp [liftRen, hn]

private theorem rename_liftRen2_add2_comp (t : LLLTerm) :
    rename (liftRen 2 (liftRen 2 (· + 2))) (rename (liftRen 2 (· + 2)) t) =
      rename (liftRen 2 (· + 2)) (rename (liftRen 2 (· + 2)) t) := by
  simp only [rename_comp_all.1]
  refine rename_congr_all.1 t fun
    | 0 => rfl
    | 1 => rfl
    | x + 2 => by
        dsimp only [Function.comp]
        have hn1 : ¬ x + 2 < 2 := by omega
        simp [liftRen, hn1]

private theorem renameList_liftRen2_add2_comp :
    ∀ env : List LLLTerm,
      renameList (liftRen 2 (· + 2)) (renameList (· + 2) env) =
        renameList (· + 2) (renameList (· + 2) env)
  | [] => rfl
  | x :: xs => by
      simp only [renameList]
      rw [rename_add2_liftRen2_comp x, renameList_liftRen2_add2_comp xs]

private theorem occCount_rename_not_hit_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat) (y : Nat), (∀ x, ρ x ≠ y) → occCount y (rename ρ t) = 0) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat) (y : Nat),
      (∀ x, ρ x ≠ y) → occCountOpt y (renameOpt ρ o) = 0) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat) (y : Nat),
      (∀ x, ρ x ≠ y) → occCountList y (renameList ρ ts) = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i ρ y hne
    by_cases heq : y = ρ i
    · exact absurd heq.symm (hne i)
    · simp [rename, occCount, heq]
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 ρ y hne; simp [rename, occCount, ih1 ρ y hne, ih2 ρ y hne]
  · intro _ _ ih ρ y hne
    simp only [rename, occCount]
    refine ih (liftRen 1 ρ) (y + 1) fun
      | 0 => by simp [liftRen]
      | x + 1 => by
          intro heq
          simp only [liftRen, show ¬ x + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel] at heq
          exact hne x (Nat.succ.inj heq)
  · intro _ _ ih1 ih2 ρ y hne; simp [rename, occCount, ih1 ρ y hne, ih2 ρ y hne]
  · intro _ _ ih1 ih2 ρ y hne; simp [rename, occCount, ih1 ρ y hne, ih2 ρ y hne]
  · intro s b ih1 ih2 ρ y hne
    simp only [rename, occCount]
    have h2 : occCount (y + 2) (rename (liftRen 2 ρ) b) = 0 := by
      refine ih2 (liftRen 2 ρ) (y + 2) fun
        | 0 => by simp [liftRen]
        | 1 => by simp [liftRen]
        | x + 2 => by
            intro heq
            simp only [liftRen, show ¬ x + 2 < 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at heq
            exact hne x (Nat.add_right_cancel heq)
    rw [ih1 ρ y hne, h2]
  · intro _ _ ih ρ y hne; exact ih ρ y hne
  · intro _ _ ih ρ y hne; exact ih ρ y hne
  · intro _ _ _ _ ihe ihs _ _ ρ y hne; simp [rename, occCount, ihe ρ y hne, ihs ρ y hne]
  · intro _ ih ρ y hne; exact ih ρ y hne
  · intro _ _ ih ρ y hne; exact ih ρ y hne
  · intro _ _ iho _ ρ y hne; exact iho ρ y hne
  · intro _ _ iha _ ρ y hne; exact iha ρ y hne
  · intro _ _ ih1 ih2 ρ y hne; simp [rename, occCount, ih1 ρ y hne, ih2 ρ y hne]
  · intro s b ih1 ih2 ρ y hne
    simp only [rename, occCount]
    have h2 : occCount (y + 2) (rename (liftRen 2 ρ) b) = 0 := by
      refine ih2 (liftRen 2 ρ) (y + 2) fun
        | 0 => by simp [liftRen]
        | 1 => by simp [liftRen]
        | x + 2 => by
            intro heq
            simp only [liftRen, show ¬ x + 2 < 2 by omega, ↓reduceIte, Nat.add_sub_cancel] at heq
            exact hne x (Nat.add_right_cancel heq)
    rw [ih1 ρ y hne, h2]
  · intro _ _ _; rfl
  · intro _ ih ρ y hne; exact ih ρ y hne
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 ρ y hne; simp [renameList, occCountList, ih1 ρ y hne, ih2 ρ y hne]

private theorem occCount_rename_liftRen2_add2_zero (u : LLLTerm) {y : Nat} (hy : y = 2 ∨ y = 3) :
    occCount y (rename (liftRen 2 (· + 2)) u) = 0 := by
  refine occCount_rename_not_hit_all.1 u (liftRen 2 (· + 2)) y fun x => ?_
  rcases x with _ | _ | x
  · simp [liftRen]; omega
  · simp [liftRen]; omega
  · have hx : ¬ x + 2 < 2 := by omega
    simp [liftRen, hx]
    omega

private theorem substPair_rename_add2 (v₀ v₁ u : LLLTerm) :
    substPair v₀ v₁ (rename (· + 2) u) = u := by
  simp only [substPair, subst_rename_all.1]
  exact subst_id_all.1 u

private theorem substContract1_rename_add2 (v₀ v₁ u : LLLTerm) :
    substContract1 v₀ v₁ (rename (· + 2) u) = rename (· + 2) u := by
  simp only [substContract1, subst_rename_all.1]
  rw [← rename_eq_subst_all.1]

private theorem subst_liftSubst2_liftRen2_add2_cancel (σ : Nat → LLLTerm)
    (h : ∀ x, σ (x + 2) = .var x) (u : LLLTerm) :
    subst (liftSubst 2 σ) (rename (liftRen 2 (· + 2)) u) = u := by
  rw [subst_rename_all.1]
  refine (subst_congr_all.1 u (σ₂ := LLLTerm.var) fun
    | 0 => by simp [liftSubst, liftRen]
    | 1 => by simp [liftSubst, liftRen]
    | x + 2 => by
        have hx1 : ¬ x + 2 < 2 := by omega
        have hx2 : ¬ x + 2 + 2 < 2 := by omega
        simp only [liftSubst, liftRen, hx1, hx2, ↓reduceIte, Nat.add_sub_cancel]
        rw [h x]
        rfl).trans (subst_id_all.1 u)

private theorem subst_liftSubst2_liftRen2_add2_id (σ : Nat → LLLTerm)
    (h : ∀ x, σ (x + 2) = .var (x + 2)) (u : LLLTerm) :
    subst (liftSubst 2 σ) (rename (liftRen 2 (· + 2)) u) = rename (liftRen 2 (· + 2)) u := by
  rw [subst_rename_all.1]
  refine (subst_congr_all.1 u (σ₂ := fun x => .var (liftRen 2 (· + 2) x)) fun
    | 0 => by simp [liftSubst, liftRen]
    | 1 => by simp [liftSubst, liftRen]
    | x + 2 => by
        have hx1 : ¬ x + 2 < 2 := by omega
        have hx2 : ¬ x + 2 + 2 < 2 := by omega
        simp only [liftSubst, liftRen, hx1, hx2, ↓reduceIte, Nat.add_sub_cancel]
        rw [h x]
        rfl).trans (rename_eq_subst_all.1 u (liftRen 2 (· + 2))).symm

private theorem substPair_letPair_rename_liftRen2_add2 (v₀ v₁ b u : LLLTerm) :
    substPair v₀ v₁ (.letPair b (rename (liftRen 2 (· + 2)) u)) = .letPair (substPair v₀ v₁ b) u := by
  simp only [substPair, subst]
  congr 1
  apply subst_liftSubst2_liftRen2_add2_cancel
  intro _; rfl

private theorem substContract1_letPair_rename_liftRen2_add2 (b₀ b u : LLLTerm) :
    substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (.letPair b (rename (liftRen 2 (· + 2)) u)) =
      .letPair
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) b)
        (rename (liftRen 2 (· + 2)) u) := by
  simp only [substContract1, subst]
  congr 1
  apply subst_liftSubst2_liftRen2_add2_id
  intro _; rfl

private theorem join_commLetUnitWeak_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.letUnit b u)) (.letUnit t₁ u) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commLetUnitWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commLetUnitWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commLetUnitWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commLetUnitCont _ _ _)
        (joinable_one_right (.stepContractBody (.commLetUnitWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs')
      (joinable_one_right (.commLetUnitWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepLetUnitL hb'))
      (joinable_one_right (.commLetUnitWeak _ _ _) (joinable_refl _))

private theorem join_commLetUnitCont_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.letUnit b (rename (· + 2) u))) (.letUnit t₁ u) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.letUnit b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.letUnit b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    simp only [substPair, subst]
    change Joinable LLLSteps
      (.letUnit (substPair (.lightProm none b₀) (.lightProm none b₀) b)
        (substPair (.lightProm none b₀) (.lightProm none b₀) (rename (· + 2) u))) _
    rw [substPair_rename_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.letUnit b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.letUnit b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    simp only [substContract1, subst]
    change Joinable LLLSteps
      (.contractBang s' (.letUnit (substContract1 _ _ b) (substContract1 _ _ (rename (· + 2) u)))) _
    rw [substContract1_rename_add2]
    exact joinable_one_right (.commLetUnitCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commLetUnitWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commLetUnitCont _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commLetUnitCont _ _ _)
        (joinable_one_right (.stepContractBody (.commLetUnitCont _ _ _)) ?_))
    simp only [rename]
    rw [rename_add2_liftRen2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs')
      (joinable_one_right (.commLetUnitCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepLetUnitL hb'))
      (joinable_one_right (.commLetUnitCont _ _ _) (joinable_refl _))

private theorem join_commAppWeak_vs_scrut {s₁ b a t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.app b a)) (.app t₁ a) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commAppWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commAppWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commAppWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commAppCont _ _ _)
        (joinable_one_right (.stepContractBody (.commAppWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs') (joinable_one_right (.commAppWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepAppL hb'))
      (joinable_one_right (.commAppWeak _ _ _) (joinable_refl _))

private theorem join_commAppCont_vs_scrut {s₁ b a t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.app b (rename (· + 2) a))) (.app t₁ a) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.app b (rename (· + 2) a)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 a (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.app b (rename (· + 2) a)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 a (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    simp only [substPair, subst]
    change Joinable LLLSteps
      (.app (substPair (.lightProm none b₀) (.lightProm none b₀) b)
        (substPair (.lightProm none b₀) (.lightProm none b₀) (rename (· + 2) a))) _
    rw [substPair_rename_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.app b (rename (· + 2) a)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 a (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.app b (rename (· + 2) a)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 a (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    simp only [substContract1, subst]
    change Joinable LLLSteps
      (.contractBang s' (.app (substContract1 _ _ b) (substContract1 _ _ (rename (· + 2) a)))) _
    rw [substContract1_rename_add2]
    exact joinable_one_right (.commAppCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commAppWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commAppCont _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commAppCont _ _ _)
        (joinable_one_right (.stepContractBody (.commAppCont _ _ _)) ?_))
    simp only [rename]
    rw [rename_add2_liftRen2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs') (joinable_one_right (.commAppCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepAppL hb'))
      (joinable_one_right (.commAppCont _ _ _) (joinable_refl _))

private theorem join_commLetPairWeak_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.letPair b u)) (.letPair t₁ u) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _)
      (joinable_one_right (.commLetPairWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commLetPairWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commLetPairWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commLetPairCont _ _ _)
        (joinable_one_right (.stepContractBody (.commLetPairWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs')
      (joinable_one_right (.commLetPairWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepLetPairL hb'))
      (joinable_one_right (.commLetPairWeak _ _ _) (joinable_refl _))

private theorem join_commLetPairCont_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.letPair b (rename (liftRen 2 (· + 2)) u))) (.letPair t₁ u) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.letPair b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inl rfl)] using h0
    have h1' : occCount 1 (.letPair b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inr rfl)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    rw [substPair_letPair_rename_liftRen2_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.letPair b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inl rfl)] using h0
    have h1' : occCount 1 (.letPair b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inr rfl)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    rw [substContract1_letPair_rename_liftRen2_add2]
    exact joinable_one_right (.commLetPairCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commLetPairWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commLetPairCont _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commLetPairCont _ _ _)
        (joinable_one_right (.stepContractBody (.commLetPairCont _ _ _)) ?_))
    simp only [rename]
    rw [rename_liftRen2_add2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs')
      (joinable_one_right (.commLetPairCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepLetPairL hb'))
      (joinable_one_right (.commLetPairCont _ _ _) (joinable_refl _))

private theorem occCountList_rename_add_zero (k : Nat) (ts : List LLLTerm) {i : Nat} (hi : i < k) :
    occCountList i (renameList (· + k) ts) = 0 :=
  occCount_rename_not_hit_all.2.2 ts (· + k) i fun x hx => by omega

private theorem subst_rename_add2_cancel (σ : Nat → LLLTerm) (h : ∀ x, σ (x + 2) = .var x)
    (u : LLLTerm) : subst σ (rename (· + 2) u) = u := by
  rw [subst_rename_all.1]
  refine (subst_congr_all.1 u (σ₂ := LLLTerm.var) fun x => h x).trans (subst_id_all.1 u)

private theorem subst_rename_add2_id (σ : Nat → LLLTerm) (h : ∀ x, σ (x + 2) = .var (x + 2))
    (u : LLLTerm) : subst σ (rename (· + 2) u) = rename (· + 2) u := by
  rw [subst_rename_all.1]
  refine (subst_congr_all.1 u (σ₂ := fun x => .var (x + 2)) fun x => h x).trans
    (rename_eq_subst_all.1 u (· + 2)).symm

private theorem substList_rename_add2_cancel (σ : Nat → LLLTerm) (h : ∀ x, σ (x + 2) = .var x) :
    ∀ env : List LLLTerm, substList σ (renameList (· + 2) env) = env
  | [] => rfl
  | x :: xs => by
      simp only [renameList, substList]
      rw [subst_rename_add2_cancel σ h x, substList_rename_add2_cancel σ h xs]

private theorem substList_rename_add2_id (σ : Nat → LLLTerm) (h : ∀ x, σ (x + 2) = .var (x + 2)) :
    ∀ env : List LLLTerm, substList σ (renameList (· + 2) env) = renameList (· + 2) env
  | [] => rfl
  | x :: xs => by
      simp only [renameList, substList]
      rw [subst_rename_add2_id σ h x, substList_rename_add2_id σ h xs]

private theorem substPair_caseSum_renameList_add2 (v₀ v₁ : LLLTerm)
    (env : List LLLTerm) (scrut u₁ u₂ : LLLTerm) :
    substPair v₀ v₁ (.caseSum (renameList (· + 2) env) scrut u₁ u₂) =
      .caseSum env (substPair v₀ v₁ scrut) u₁ u₂ := by
  simp only [substPair, subst]
  congr 1
  apply substList_rename_add2_cancel
  intro _; rfl

private theorem substContract1_caseSum_renameList_add2 (b₀ : LLLTerm)
    (env : List LLLTerm) (scrut u₁ u₂ : LLLTerm) :
    substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (.caseSum (renameList (· + 2) env) scrut u₁ u₂) =
      .caseSum (renameList (· + 2) env)
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) scrut)
        u₁ u₂ := by
  simp only [substContract1, subst]
  congr 1
  apply substList_rename_add2_id
  intro _; rfl

private theorem substPair_weakenBang_rename_add2 (v₀ v₁ b u : LLLTerm) :
    substPair v₀ v₁ (.weakenBang b (rename (· + 2) u)) = .weakenBang (substPair v₀ v₁ b) u := by
  simp only [substPair, subst]
  congr 1
  apply subst_rename_add2_cancel
  intro _; rfl

private theorem substContract1_weakenBang_rename_add2 (b₀ b u : LLLTerm) :
    substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (.weakenBang b (rename (· + 2) u)) =
      .weakenBang
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) b)
        (rename (· + 2) u) := by
  simp only [substContract1, subst]
  congr 1
  apply subst_rename_add2_id
  intro _; rfl

private theorem substPair_contractBang_rename_liftRen2_add2 (v₀ v₁ b u : LLLTerm) :
    substPair v₀ v₁ (.contractBang b (rename (liftRen 2 (· + 2)) u)) =
      .contractBang (substPair v₀ v₁ b) u := by
  simp only [substPair, subst]
  congr 1
  apply subst_liftSubst2_liftRen2_add2_cancel
  intro _; rfl

private theorem substContract1_contractBang_rename_liftRen2_add2 (b₀ b u : LLLTerm) :
    substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        (.contractBang b (rename (liftRen 2 (· + 2)) u)) =
      .contractBang
        (substContract1 (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀) b)
        (rename (liftRen 2 (· + 2)) u) := by
  simp only [substContract1, subst]
  congr 1
  apply subst_liftSubst2_liftRen2_add2_id
  intro _; rfl

private theorem join_commCaseSumWeak_vs_scrut {env : List LLLTerm} {s₁ b u₁ u₂ t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.caseSum env b u₁ u₂)) (.caseSum env t₁ u₁ u₂) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commCaseSumWeak _ _ _ _ _)
        (joinable_one_right (.stepWeakenBody (.commCaseSumWeak _ _ _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commCaseSumCont _ _ _ _ _)
        (joinable_one_right (.stepContractBody (.commCaseSumWeak _ _ _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs')
      (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepCaseScrut hb'))
      (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))

private theorem join_commCaseSumCont_vs_scrut {env : List LLLTerm} {s₁ b u₁ u₂ t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.caseSum (renameList (· + 2) env) b u₁ u₂)) (.caseSum env t₁ u₁ u₂) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.caseSum (renameList (· + 2) env) b u₁ u₂) ≤ 1 := by
      simpa [occCount, occCountList_rename_add_zero 2 env (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.caseSum (renameList (· + 2) env) b u₁ u₂) ≤ 1 := by
      simpa [occCount, occCountList_rename_add_zero 2 env (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    rw [substPair_caseSum_renameList_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.caseSum (renameList (· + 2) env) b u₁ u₂) ≤ 1 := by
      simpa [occCount, occCountList_rename_add_zero 2 env (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.caseSum (renameList (· + 2) env) b u₁ u₂) ≤ 1 := by
      simpa [occCount, occCountList_rename_add_zero 2 env (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    rw [substContract1_caseSum_renameList_add2]
    exact joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commCaseSumWeak _ _ _ _ _)
        (joinable_one_right (.stepWeakenBody (.commCaseSumCont _ _ _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commCaseSumCont _ _ _ _ _)
        (joinable_one_right (.stepContractBody (.commCaseSumCont _ _ _ _ _)) ?_))
    simp only [rename]
    rw [renameList_liftRen2_add2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs')
      (joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepCaseScrut hb'))
      (joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _))

private theorem join_commTAppWeak_vs_scrut {s₁ b t₁ : LLLTerm} {ty : LLLTy}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.tApp b ty)) (.tApp t₁ ty) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commTAppWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commTAppWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commTAppWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commTAppCont _ _ _)
        (joinable_one_right (.stepContractBody (.commTAppWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs') (joinable_one_right (.commTAppWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepTApp hb'))
      (joinable_one_right (.commTAppWeak _ _ _) (joinable_refl _))

private theorem join_commTAppCont_vs_scrut {s₁ b t₁ : LLLTerm} {ty : LLLTy}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.tApp b ty)) (.tApp t₁ ty) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · refine joinable_one_left (.betaContract0 b₀ _ h0 h1 hcl) ?_
    exact joinable_refl _
  · refine joinable_one_left (.betaContract1 s' b₀ _ h0 h1 hb0 hcl) ?_
    exact joinable_one_right (.commTAppCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commTAppWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commTAppCont _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commTAppCont _ _ _)
        (joinable_one_right (.stepContractBody (.commTAppCont _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepContractScrut hs') (joinable_one_right (.commTAppCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepTApp hb'))
      (joinable_one_right (.commTAppCont _ _ _) (joinable_refl _))

private theorem join_commWeakWeak_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.weakenBang b u)) (.weakenBang t₁ u) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commWeakWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commWeakWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commWeakWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commWeakCont _ _ _)
        (joinable_one_right (.stepContractBody (.commWeakWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs') (joinable_one_right (.commWeakWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepWeakenScrut hb'))
      (joinable_one_right (.commWeakWeak _ _ _) (joinable_refl _))

private theorem join_commWeakCont_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps (.contractBang s₁ (.weakenBang b (rename (· + 2) u))) (.weakenBang t₁ u) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.weakenBang b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.weakenBang b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    rw [substPair_weakenBang_rename_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.weakenBang b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 0) (by decide)] using h0
    have h1' : occCount 1 (.weakenBang b (rename (· + 2) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_add_zero 2 u (i := 1) (by decide)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    rw [substContract1_weakenBang_rename_add2]
    exact joinable_one_right (.commWeakCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commWeakWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commWeakCont _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commWeakCont _ _ _)
        (joinable_one_right (.stepContractBody (.commWeakCont _ _ _)) ?_))
    simp only [rename]
    rw [rename_add2_liftRen2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs')
      (joinable_one_right (.commWeakCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepWeakenScrut hb'))
      (joinable_one_right (.commWeakCont _ _ _) (joinable_refl _))

private theorem join_commContWeak_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hw : LLLStep (.weakenBang s₁ b) t₁) :
    Joinable LLLSteps (.weakenBang s₁ (.contractBang b u)) (.contractBang t₁ u) := by
  rcases lllStep_weakenBang_inv hw with
    ⟨b₀, rfl, rfl⟩ | ⟨s', b₀, rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ |
    ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · exact joinable_one_left (.betaWeaken0 _ _) (joinable_refl _)
  · exact joinable_one_left (.betaWeaken1 _ _ _) (joinable_one_right (.commContWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.commWeakWeak _ _ _)
      (joinable_one_right (.commContWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commContWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.commWeakCont _ _ _)
      (joinable_one_right (.commContCont _ _ _)
        (joinable_one_right (.stepContractBody (.commContWeak _ _ _)) (joinable_refl _)))
  · exact joinable_one_left (.stepWeakenScrut hs') (joinable_one_right (.commContWeak _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepWeakenBody (.stepContractScrut hb'))
      (joinable_one_right (.commContWeak _ _ _) (joinable_refl _))

private theorem join_commContCont_vs_scrut {s₁ b u t₁ : LLLTerm}
    (hc : LLLStep (.contractBang s₁ b) t₁) :
    Joinable LLLSteps
      (.contractBang s₁ (.contractBang b (rename (liftRen 2 (· + 2)) u)))
      (.contractBang t₁ u) := by
  rcases lllStep_contractBang_inv hc with
    ⟨b₀, rfl, h0, h1, hcl, rfl⟩ | ⟨s', b₀, rfl, h0, h1, hb0, hcl, rfl⟩ |
    ⟨s', b', rfl, rfl⟩ | ⟨s', b', rfl, rfl⟩ | ⟨s', rfl, hs'⟩ | ⟨b', rfl, hb'⟩
  · have h0' : occCount 0 (.contractBang b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inl rfl)] using h0
    have h1' : occCount 1 (.contractBang b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inr rfl)] using h1
    refine joinable_one_left (.betaContract0 b₀ _ h0' h1' hcl) ?_
    rw [substPair_contractBang_rename_liftRen2_add2]
    exact joinable_refl _
  · have h0' : occCount 0 (.contractBang b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inl rfl)] using h0
    have h1' : occCount 1 (.contractBang b (rename (liftRen 2 (· + 2)) u)) ≤ 1 := by
      simpa [occCount, occCount_rename_liftRen2_add2_zero u (Or.inr rfl)] using h1
    refine joinable_one_left (.betaContract1 s' b₀ _ h0' h1' hb0 hcl) ?_
    rw [substContract1_contractBang_rename_liftRen2_add2]
    exact joinable_one_right (.commContCont _ _ _) (joinable_refl _)
  · exact joinable_one_left (.commContWeak _ _ _)
      (joinable_one_right (.commContWeak _ _ _)
        (joinable_one_right (.stepWeakenBody (.commContCont _ _ _)) (joinable_refl _)))
  · refine joinable_one_left (.commContCont _ _ _)
      (joinable_one_right (.commContCont _ _ _)
        (joinable_one_right (.stepContractBody (.commContCont _ _ _)) ?_))
    simp only [rename]
    rw [rename_liftRen2_add2_comp]
    exact joinable_refl _
  · exact joinable_one_left (.stepContractScrut hs')
      (joinable_one_right (.commContCont _ _ _) (joinable_refl _))
  · exact joinable_one_left (.stepContractBody (.stepContractScrut hb'))
      (joinable_one_right (.commContCont _ _ _) (joinable_refl _))

private theorem occCount_of_step {t t' : LLLTerm} (h : LLLStep t t') (x : Nat) :
    occCount x t' ≤ occCount x t :=
  (lllStep_preserves_occCount_and_closed.1 h).1 x

private theorem closedAt_of_step {t t' : LLLTerm} {k : Nat}
    (h : LLLStep t t') (hc : closedAt k t = true) : closedAt k t' = true :=
  (lllStep_preserves_occCount_and_closed.1 h).2 k hc

private theorem lllStepList_rename (ρ : Nat → Nat) :
    ∀ {xs ys : List LLLTerm}, LLLStepList xs ys → LLLStepList (renameList ρ xs) (renameList ρ ys)
  | _, _, .head h => .head (lllStep_rename.1 h ρ)
  | _, _, .tail h => .tail (lllStepList_rename ρ h)

private theorem lllStep_paraProm_inv {args : List LLLTerm} {b t' : LLLTerm}
    (h : LLLStep (.paraProm args b) t') :
    (∃ vs₁ vs₂ b₀, args = vs₁ ++ [.lightProm none b₀] ++ vs₂ ∧
        occCount vs₁.length b ≤ 1 ∧ closedAt 0 b₀ = true ∧
        t' = .paraProm (vs₁ ++ vs₂) (substSplice vs₁.length 0 b₀ b)) ∨
    (∃ vs₁ vs₂ s b₀, args = vs₁ ++ [.lightProm (some s) b₀] ++ vs₂ ∧
        occCount vs₁.length b ≤ 1 ∧ occCount 0 b₀ ≤ 1 ∧ closedAt 1 b₀ = true ∧
        t' = .paraProm (vs₁ ++ [s] ++ vs₂) (substSplice vs₁.length 1 b₀ b)) ∨
    (∃ vs₁ vs₂ innerArgs b₀, args = vs₁ ++ [.paraProm innerArgs b₀] ++ vs₂ ∧
        occCount vs₁.length b ≤ 1 ∧ (∀ i, i < innerArgs.length → occCount i b₀ ≤ 1) ∧
        closedAt innerArgs.length b₀ = true ∧
        t' = .paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b)) ∨
    (∃ args', t' = .paraProm args' b ∧ LLLStepList args args') ∨
    (∃ b', t' = .paraProm args b' ∧ LLLStep b b') := by
  cases h with
  | betaParaLight0 vs₁ vs₂ b₀ _ h0 hcl => exact Or.inl ⟨vs₁, vs₂, b₀, rfl, h0, hcl, rfl⟩
  | betaParaLight1 vs₁ vs₂ s b₀ _ h0 hb hcl => exact Or.inr (Or.inl ⟨vs₁, vs₂, s, b₀, rfl, h0, hb, hcl, rfl⟩)
  | betaParaPara vs₁ vs₂ innerArgs b₀ _ h0 hi hcl =>
      exact Or.inr (Or.inr (Or.inl ⟨vs₁, vs₂, innerArgs, b₀, rfl, h0, hi, hcl, rfl⟩))
  | stepParaPromArgs ha => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, rfl, ha⟩)))
  | stepParaPromBody hb => exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl, hb⟩)))

private def PreserveVar (y : Nat) (σ : Nat → LLLTerm) : Prop :=
  σ y = .var y ∧ ∀ x, x ≠ y → occCount y (σ x) = 0

private theorem preserveVar_liftSubst {y d : Nat} {σ : Nat → LLLTerm}
    (hp : PreserveVar y σ) : PreserveVar (y + d) (liftSubst d σ) := by
  refine ⟨?_, ?_⟩
  · have hnd : ¬ y + d < d := by omega
    simp only [liftSubst, hnd, ↓reduceIte, Nat.add_sub_cancel, hp.1, rename]
  · intro x hne
    by_cases hxd : x < d
    · simp only [liftSubst, hxd, ↓reduceIte, occCount]
      have hne' : (y + d == x) = false := beq_false_of_ne (by omega)
      rw [hne']
      rfl
    · simp only [liftSubst, hxd, ↓reduceIte]
      rw [occCount_rename_add_exact d y (σ (x - d))]
      exact hp.2 (x - d) (by omega)

private theorem occCount_subst_preserveVar_all :
    (∀ (t : LLLTerm) (y : Nat) (σ : Nat → LLLTerm),
      PreserveVar y σ → occCount y (subst σ t) = occCount y t) ∧
    (∀ (o : Option LLLTerm) (y : Nat) (σ : Nat → LLLTerm),
      PreserveVar y σ → occCountOpt y (substOpt σ o) = occCountOpt y o) ∧
    (∀ (ts : List LLLTerm) (y : Nat) (σ : Nat → LLLTerm),
      PreserveVar y σ → occCountList y (substList σ ts) = occCountList y ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i y σ hp
    by_cases hiy : i = y
    · subst hiy
      rw [subst_var, hp.1]
    · rw [subst_var, hp.2 i hiy]
      simp [occCount, beq_false_of_ne (Ne.symm hiy)]
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 y σ hp; simp [subst, occCount, ih1 y σ hp, ih2 y σ hp]
  · intro _ _ ih y σ hp; simp [subst, occCount]; exact ih (y + 1) (liftSubst 1 σ) (preserveVar_liftSubst hp)
  · intro _ _ ih1 ih2 y σ hp; simp [subst, occCount, ih1 y σ hp, ih2 y σ hp]
  · intro _ _ ih1 ih2 y σ hp; simp [subst, occCount, ih1 y σ hp, ih2 y σ hp]
  · intro _ _ ih1 ih2 y σ hp
    simp [subst, occCount, ih1 y σ hp, ih2 (y + 2) (liftSubst 2 σ) (preserveVar_liftSubst hp)]
  · intro _ _ ih y σ hp; exact ih y σ hp
  · intro _ _ ih y σ hp; exact ih y σ hp
  · intro _ _ _ _ ihe ihs _ _ y σ hp; simp [subst, occCount, ihe y σ hp, ihs y σ hp]
  · intro _ ih y σ hp
    simp only [subst, occCount]
    refine ih y (fun x => tyShiftTerm (σ x)) ⟨?_, ?_⟩
    · dsimp only
      rw [hp.1]
      rfl
    · intro x hne
      dsimp only [tyShiftTerm]
      rw [occCount_tySubstTerm_all.1]
      exact hp.2 x hne
  · intro _ _ ih y σ hp; exact ih y σ hp
  · intro _ _ iho _ y σ hp; exact iho y σ hp
  · intro _ _ iha _ y σ hp; exact iha y σ hp
  · intro _ _ ih1 ih2 y σ hp; simp [subst, occCount, ih1 y σ hp, ih2 y σ hp]
  · intro _ _ ih1 ih2 y σ hp
    simp [subst, occCount, ih1 y σ hp, ih2 (y + 2) (liftSubst 2 σ) (preserveVar_liftSubst hp)]
  · intro _ _ _; rfl
  · intro _ ih y σ hp; exact ih y σ hp
  · intro _ _ _; rfl
  · intro _ _ ih1 ih2 y σ hp; simp [substList, occCountList, ih1 y σ hp, ih2 y σ hp]

private theorem occCount_substSplice_lt_eq {i m y : Nat} {b₀ b : LLLTerm} (hy : y < i) :
    occCount y (substSplice i m b₀ b) = occCount y b := by
  refine occCount_subst_preserveVar_all.1 b y _ ⟨?_, ?_⟩
  · simp [hy]
  · intro x hne
    by_cases hxi : x < i
    · simp only [hxi, ↓reduceIte, occCount]
      have hne' : (y == x) = false := beq_false_of_ne (Ne.symm hne)
      rw [hne']
      rfl
    · by_cases hxeq : x = i
      · have hbeq : (x == i) = true := beq_iff_eq.mpr hxeq
        simp only [hxi, ↓reduceIte, hbeq]
        exact occCount_rename_add_zero i b₀ hy
      · have hneq : (x == i) = false := beq_false_of_ne hxeq
        simp only [hxi, ↓reduceIte, hneq, Bool.false_eq_true, occCount]
        have hne' : (y == x - 1 + m) = false := beq_false_of_ne (by omega)
        rw [hne']
        rfl

private theorem betaParaLight0_cons (vs₁ vs₂ : List LLLTerm) (b₀ b : LLLTerm)
    (h0 : occCount vs₁.length b ≤ 1) (hcl : closedAt 0 b₀ = true) :
    LLLStep (.paraProm (vs₁ ++ .lightProm none b₀ :: vs₂) b)
      (.paraProm (vs₁ ++ vs₂) (substSplice vs₁.length 0 b₀ b)) := by
  simpa [List.append_assoc] using LLLStep.betaParaLight0 vs₁ vs₂ b₀ b h0 hcl

private theorem betaParaLight1_cons (vs₁ vs₂ : List LLLTerm) (s b₀ b : LLLTerm)
    (h0 : occCount vs₁.length b ≤ 1) (hb : occCount 0 b₀ ≤ 1) (hcl : closedAt 1 b₀ = true) :
    LLLStep (.paraProm (vs₁ ++ .lightProm (some s) b₀ :: vs₂) b)
      (.paraProm (vs₁ ++ s :: vs₂) (substSplice vs₁.length 1 b₀ b)) := by
  simpa [List.append_assoc] using LLLStep.betaParaLight1 vs₁ vs₂ s b₀ b h0 hb hcl

private theorem betaParaPara_cons (vs₁ vs₂ innerArgs : List LLLTerm) (b₀ b : LLLTerm)
    (h0 : occCount vs₁.length b ≤ 1)
    (hocc : ∀ i, i < innerArgs.length → occCount i b₀ ≤ 1)
    (hcl : closedAt innerArgs.length b₀ = true) :
    LLLStep (.paraProm (vs₁ ++ .paraProm innerArgs b₀ :: vs₂) b)
      (.paraProm (vs₁ ++ (innerArgs ++ vs₂)) (substSplice vs₁.length innerArgs.length b₀ b)) := by
  simpa [List.append_assoc] using LLLStep.betaParaPara vs₁ vs₂ innerArgs b₀ b h0 hocc hcl

private structure ParaExp where
  term : LLLTerm
  args : List LLLTerm
  body : LLLTerm
  hocc : ∀ i, i < args.length → occCount i body ≤ 1
  hcl : closedAt args.length body = true
  step : ∀ (vs₁ vs₂ : List LLLTerm) (outer : LLLTerm), occCount vs₁.length outer ≤ 1 →
    LLLStep (.paraProm (vs₁ ++ [term] ++ vs₂) outer)
      (.paraProm (vs₁ ++ args ++ vs₂) (substSplice vs₁.length args.length body outer))

private def ParaExp.light0 (b₀ : LLLTerm) (hcl : closedAt 0 b₀ = true) : ParaExp where
  term := .lightProm none b₀
  args := []
  body := b₀
  hocc := fun _ hi => by simp at hi
  hcl := hcl
  step := fun vs₁ vs₂ outer h => by
    simpa [List.append_assoc] using LLLStep.betaParaLight0 vs₁ vs₂ b₀ outer h hcl

private def ParaExp.light1 (s b₀ : LLLTerm) (h0 : occCount 0 b₀ ≤ 1)
    (hcl : closedAt 1 b₀ = true) : ParaExp where
  term := .lightProm (some s) b₀
  args := [s]
  body := b₀
  hocc := fun i hi => by
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0; exact h0
  hcl := hcl
  step := fun vs₁ vs₂ outer h => by
    simpa [List.append_assoc] using LLLStep.betaParaLight1 vs₁ vs₂ s b₀ outer h h0 hcl

private def ParaExp.para (innerArgs : List LLLTerm) (b₀ : LLLTerm)
    (hocc : ∀ i, i < innerArgs.length → occCount i b₀ ≤ 1)
    (hcl : closedAt innerArgs.length b₀ = true) : ParaExp where
  term := .paraProm innerArgs b₀
  args := innerArgs
  body := b₀
  hocc := hocc
  hcl := hcl
  step := fun vs₁ vs₂ outer h => by
    simpa [List.append_assoc] using LLLStep.betaParaPara vs₁ vs₂ innerArgs b₀ outer h hocc hcl

private theorem join_paraExp_ordered {vs₁ mid ws₂ : List LLLTerm} {e₁ e₂ : ParaExp} {b : LLLTerm}
    (hb1 : occCount vs₁.length b ≤ 1)
    (hb2 : occCount (vs₁ ++ e₁.term :: mid).length b ≤ 1) :
    Joinable LLLSteps
      (.paraProm (vs₁ ++ e₁.args ++ (mid ++ e₂.term :: ws₂)) (substSplice vs₁.length e₁.args.length e₁.body b))
      (.paraProm ((vs₁ ++ e₁.term :: mid) ++ e₂.args ++ ws₂)
        (substSplice (vs₁ ++ e₁.term :: mid).length e₂.args.length e₂.body b)) := by
  have hL : vs₁ ++ e₁.args ++ (mid ++ e₂.term :: ws₂) = (vs₁ ++ e₁.args ++ mid) ++ [e₂.term] ++ ws₂ := by
    simp [List.append_assoc]
  have hR : (vs₁ ++ e₁.term :: mid) ++ e₂.args ++ ws₂ = vs₁ ++ [e₁.term] ++ (mid ++ e₂.args ++ ws₂) := by
    simp [List.append_assoc]
  have hoccL : occCount (vs₁ ++ e₁.args ++ mid).length (substSplice vs₁.length e₁.args.length e₁.body b) ≤ 1 := by
    have hlen : (vs₁ ++ e₁.args ++ mid).length = vs₁.length + e₁.args.length + mid.length := by
      simp [List.length_append, Nat.add_assoc]
    have hlen2 : (vs₁ ++ e₁.term :: mid).length = vs₁.length + 1 + mid.length := by
      simp [List.length_append]; omega
    rw [hlen]
    exact Nat.le_trans (occCount_substSplice_above_le e₁.hcl) (by rw [← hlen2]; exact hb2)
  have hoccR : occCount vs₁.length
      (substSplice (vs₁ ++ e₁.term :: mid).length e₂.args.length e₂.body b) ≤ 1 := by
    have hlt : vs₁.length < (vs₁ ++ e₁.term :: mid).length := by
      simp [List.length_append]
    rw [occCount_substSplice_lt_eq hlt]
    exact hb1
  have hsL := e₂.step (vs₁ ++ e₁.args ++ mid) ws₂ (substSplice vs₁.length e₁.args.length e₁.body b) hoccL
  have hsR := e₁.step vs₁ (mid ++ e₂.args ++ ws₂)
    (substSplice (vs₁ ++ e₁.term :: mid).length e₂.args.length e₂.body b) hoccR
  rw [← hL] at hsL
  rw [← hR] at hsR
  refine joinable_one_left hsL (joinable_one_right hsR ?_)
  have heqList : (vs₁ ++ e₁.args ++ mid) ++ e₂.args ++ ws₂ = vs₁ ++ e₁.args ++ (mid ++ e₂.args ++ ws₂) := by
    simp [List.append_assoc]
  have hlen1 : (vs₁ ++ e₁.args ++ mid).length = vs₁.length + e₁.args.length + mid.length := by
    simp [List.length_append, Nat.add_assoc]
  have hlen2 : (vs₁ ++ e₁.term :: mid).length = vs₁.length + 1 + mid.length := by
    simp [List.length_append]; omega
  rw [heqList, hlen1, hlen2, substSplice_comm e₁.hcl]
  exact joinable_refl _

private theorem join_paraLight0_vs_list {vs₁ vs₂ args' : List LLLTerm} {b₀ b : LLLTerm}
    (h0 : occCount vs₁.length b ≤ 1) (hcl : closedAt 0 b₀ = true)
    (ha : LLLStepList (vs₁ ++ [.lightProm none b₀] ++ vs₂) args') :
    Joinable LLLSteps (.paraProm (vs₁ ++ vs₂) (substSplice vs₁.length 0 b₀ b)) (.paraProm args' b) := by
  have ha' : LLLStepList (vs₁ ++ .lightProm none b₀ :: vs₂) args' := by simpa [List.append_assoc] using ha
  rcases lllStepList_append_cons_inv ha' with ⟨vs₁', rfl, h1⟩ | ⟨p', rfl, hp⟩ | ⟨vs₂', rfl, h2⟩
  · refine joinable_one_left (.stepParaPromArgs (lllStepList_append_right vs₂ h1))
      (joinable_one_right (betaParaLight0_cons vs₁' vs₂ b₀ b ?_ hcl) ?_)
    · rw [lllStepList_length h1]; exact h0
    · rw [lllStepList_length h1]; exact joinable_refl _
  · rcases lllStep_lightProm_inv hp with
      ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, hb₀'⟩
    · simp at heq
    · simp at heq
    · simp at heq
    · refine joinable_step_left
        (lllSteps_of_exists_congr (fun body => .paraProm (vs₁ ++ vs₂) body) lllSteps_paraPromBody
          (lllSteps_substSplice_arg vs₁.length 0 hb₀')) ?_
      exact joinable_one_right (betaParaLight0_cons vs₁ vs₂ b₀' b h0 (closedAt_of_step hb₀' hcl))
        (joinable_refl _)
  · exact joinable_one_left (.stepParaPromArgs (lllStepList_append_left vs₁ h2))
      (joinable_one_right (betaParaLight0_cons vs₁ vs₂' b₀ b h0 hcl) (joinable_refl _))

private theorem join_paraLight1_vs_list {vs₁ vs₂ args' : List LLLTerm} {s b₀ b : LLLTerm}
    (h0 : occCount vs₁.length b ≤ 1) (hb : occCount 0 b₀ ≤ 1) (hcl : closedAt 1 b₀ = true)
    (ha : LLLStepList (vs₁ ++ [.lightProm (some s) b₀] ++ vs₂) args') :
    Joinable LLLSteps (.paraProm (vs₁ ++ [s] ++ vs₂) (substSplice vs₁.length 1 b₀ b)) (.paraProm args' b) := by
  have ha' : LLLStepList (vs₁ ++ .lightProm (some s) b₀ :: vs₂) args' := by
    simpa [List.append_assoc] using ha
  rcases lllStepList_append_cons_inv ha' with ⟨vs₁', rfl, h1⟩ | ⟨p', rfl, hp⟩ | ⟨vs₂', rfl, h2⟩
  · refine joinable_one_left
        (.stepParaPromArgs (by simpa [List.append_assoc] using lllStepList_append_right (s :: vs₂) h1))
      (joinable_one_right (betaParaLight1_cons vs₁' vs₂ s b₀ b ?_ hb hcl) ?_)
    · rw [lllStepList_length h1]; exact h0
    · rw [lllStepList_length h1]
      exact joinable_refl _
  · rcases lllStep_lightProm_inv hp with
      ⟨b₁, heq, hb1occ, hb1cl, hb1c0, rfl⟩ | ⟨s', b₁, heq, hb1occ, hb1cl, hs1occ, hs1cl, rfl⟩ |
      ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, hb₀'⟩
    · injection heq with hinner
      subst hinner
      have hocc' : occCount vs₁.length (substSplice vs₁.length 1 b₀ b) ≤ 1 :=
        Nat.le_trans (occCount_substSplice_here_le (j := 0) (by decide)) (by
          have := Nat.mul_le_mul h0 hb; omega)
      refine joinable_one_left (.betaParaLight0 vs₁ vs₂ b₁ _ hocc' hb1c0) ?_
      rw [substSplice_substTop hcl]
      exact joinable_one_right
        (betaParaLight0_cons vs₁ vs₂ (substTop b₁ b₀) b h0 (closedAt_substTop_0 hb1c0 hcl))
        (joinable_refl _)
    · injection heq with hinner
      subst hinner
      have hocc' : occCount vs₁.length (substSplice vs₁.length 1 b₀ b) ≤ 1 :=
        Nat.le_trans (occCount_substSplice_here_le (j := 0) (by decide)) (by
          have := Nat.mul_le_mul h0 hb; omega)
      refine joinable_one_left (.betaParaLight1 vs₁ vs₂ s' b₁ _ hocc' hs1occ hs1cl) ?_
      rw [substSplice_substTop hcl]
      have hsub_occ : occCount 0 (substTop b₁ b₀) ≤ 1 := by
        have h := occCount_substTop_le b₁ b₀ 0
        have hm : occCount 0 b₀ * occCount 0 b₁ ≤ 1 := by
          simpa [Nat.one_mul] using Nat.mul_le_mul hb hs1occ
        have h1b0 : occCount 1 b₀ = 0 := occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hcl 1 (by omega)
        rw [h1b0, Nat.add_zero] at h
        exact Nat.le_trans h hm
      refine joinable_one_right
        (betaParaLight1_cons vs₁ vs₂ s' (substTop b₁ b₀) b h0 hsub_occ (closedAt_substTop_1 hs1cl hcl)) ?_
      simpa [List.append_assoc] using joinable_refl _
    · injection heq with hinner
      subst hinner
      refine joinable_one_left
          (.stepParaPromArgs (by simpa [List.append_assoc] using lllStepList_append_left vs₁ (.head hs'))) ?_
      refine joinable_one_right (betaParaLight1_cons vs₁ vs₂ s' b₀ b h0 hb hcl) ?_
      exact joinable_refl _
    · refine joinable_step_left
        (lllSteps_of_exists_congr (fun body => .paraProm (vs₁ ++ [s] ++ vs₂) body) lllSteps_paraPromBody
          (lllSteps_substSplice_arg vs₁.length 1 hb₀')) ?_
      refine joinable_one_right
        (betaParaLight1_cons vs₁ vs₂ s b₀' b h0 (Nat.le_trans (occCount_of_step hb₀' 0) hb)
          (closedAt_of_step hb₀' hcl)) ?_
      simpa [List.append_assoc] using joinable_refl _
  · refine joinable_one_left
        (.stepParaPromArgs (by simpa [List.append_assoc] using lllStepList_append_left vs₁ (.tail h2))) ?_
    refine joinable_one_right (betaParaLight1_cons vs₁ vs₂' s b₀ b h0 hb hcl) ?_
    exact joinable_refl _

private theorem join_paraPara_inner {vs₁ vs₂ in₁ in₂ : List LLLTerm} {e : ParaExp} {b₀ b : LLLTerm}
    (h0 : occCount vs₁.length b ≤ 1)
    (hocc : ∀ i, i < (in₁ ++ [e.term] ++ in₂).length → occCount i b₀ ≤ 1)
    (hcl : closedAt (in₁ ++ [e.term] ++ in₂).length b₀ = true)
    (hci : occCount in₁.length b₀ ≤ 1) :
    Joinable LLLSteps
      (.paraProm (vs₁ ++ (in₁ ++ [e.term] ++ in₂) ++ vs₂)
        (substSplice vs₁.length (in₁ ++ [e.term] ++ in₂).length b₀ b))
      (.paraProm (vs₁ ++ .paraProm (in₁ ++ e.args ++ in₂)
        (substSplice in₁.length e.args.length e.body b₀) :: vs₂) b) := by
  have hocc_sub : occCount (vs₁ ++ in₁).length
      (substSplice vs₁.length (in₁ ++ [e.term] ++ in₂).length b₀ b) ≤ 1 := by
    rw [List.length_append]
    exact Nat.le_trans (occCount_substSplice_here_le (by simp [List.length_append]))
      (by
        have hbi := hocc in₁.length (by simp [List.length_append])
        have hm := Nat.mul_le_mul h0 hbi
        omega)
  have hstepL := e.step (vs₁ ++ in₁) (in₂ ++ vs₂)
    (substSplice vs₁.length (in₁ ++ [e.term] ++ in₂).length b₀ b) hocc_sub
  have hlistL : vs₁ ++ (in₁ ++ [e.term] ++ in₂) ++ vs₂ =
      (vs₁ ++ in₁) ++ [e.term] ++ (in₂ ++ vs₂) := by
    simp [List.append_assoc]
  have hlistL2 : (vs₁ ++ in₁) ++ e.args ++ (in₂ ++ vs₂) =
      vs₁ ++ ((in₁ ++ e.args ++ in₂) ++ vs₂) := by
    simp [List.append_assoc]
  have hlen_in : (vs₁ ++ in₁).length = vs₁.length + in₁.length := List.length_append
  rw [← hlistL] at hstepL
  rw [hlistL2, hlen_in] at hstepL
  have hocc_res : ∀ i, i < (in₁ ++ e.args ++ in₂).length →
      occCount i (substSplice in₁.length e.args.length e.body b₀) ≤ 1 := by
    intro i hi
    by_cases hil : i < in₁.length
    · rw [occCount_substSplice_lt_eq hil]
      exact hocc i (by simp [List.length_append] at hi ⊢; omega)
    · by_cases hid : i < in₁.length + e.args.length
      · obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hil)
        have hjlt : j < e.args.length := by omega
        rw [hj]
        exact Nat.le_trans (occCount_substSplice_here_le hjlt) (by
          have hm := Nat.mul_le_mul hci (e.hocc j hjlt)
          omega)
      · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hid)
        rw [hk]
        have hk' : in₁.length + 1 + k < (in₁ ++ [e.term] ++ in₂).length := by
          simp [List.length_append] at hi ⊢; omega
        exact Nat.le_trans (occCount_substSplice_above_le e.hcl) (hocc _ hk')
  have hcl_res : closedAt (in₁ ++ e.args ++ in₂).length
      (substSplice in₁.length e.args.length e.body b₀) = true := by
    have hcl' : closedAt (in₁.length + 1 + in₂.length) b₀ = true := by
      simpa [List.length_append, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using hcl
    have h := closedAt_substSplice_of_closed in₁.length in₂.length e.args.length e.hcl hcl'
    simpa [List.length_append, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using h
  refine joinable_one_left hstepL (joinable_one_right
    (betaParaPara_cons vs₁ vs₂ (in₁ ++ e.args ++ in₂)
      (substSplice in₁.length e.args.length e.body b₀) b h0 hocc_res hcl_res) ?_)
  rw [substSplice_assoc (by simp [List.length_append])]
  have hlenSub : (in₁ ++ [e.term] ++ in₂).length - 1 + e.args.length =
      (in₁ ++ e.args ++ in₂).length := by
    simp [List.length_append]; omega
  rw [hlenSub]
  exact joinable_refl _

private theorem join_paraPara_vs_list {vs₁ vs₂ innerArgs args' : List LLLTerm} {b₀ b : LLLTerm}
    (h0 : occCount vs₁.length b ≤ 1)
    (hocc : ∀ i, i < innerArgs.length → occCount i b₀ ≤ 1)
    (hcl : closedAt innerArgs.length b₀ = true)
    (ha : LLLStepList (vs₁ ++ [.paraProm innerArgs b₀] ++ vs₂) args') :
    Joinable LLLSteps (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
      (.paraProm args' b) := by
  have ha' : LLLStepList (vs₁ ++ .paraProm innerArgs b₀ :: vs₂) args' := by
    simpa [List.append_assoc] using ha
  rcases lllStepList_append_cons_inv ha' with ⟨vs₁', rfl, h1⟩ | ⟨p', rfl, hp⟩ | ⟨vs₂', rfl, h2⟩
  · have hstepL : LLLStep
        (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
        (.paraProm (vs₁' ++ (innerArgs ++ vs₂)) (substSplice vs₁.length innerArgs.length b₀ b)) := by
      simpa [List.append_assoc] using
        LLLStep.stepParaPromArgs (lllStepList_append_right (innerArgs ++ vs₂) h1)
    refine joinable_one_left hstepL
      (joinable_one_right (betaParaPara_cons vs₁' vs₂ innerArgs b₀ b ?_ hocc hcl) ?_)
    · rw [lllStepList_length h1]; exact h0
    · rw [lllStepList_length h1]; exact joinable_refl _
  · rcases lllStep_paraProm_inv hp with
      ⟨in₁, in₂, c₀, rfl, hci, hcl0, rfl⟩ |
      ⟨in₁, in₂, s, c₀, rfl, hci, hc0, hcl0, rfl⟩ |
      ⟨in₁, in₂, deep, c₀, rfl, hci, hdeep, hcl0, rfl⟩ |
      ⟨inner', rfl, hinner⟩ | ⟨b₀', rfl, hb₀'⟩
    · simpa [ParaExp.light0] using join_paraPara_inner (e := ParaExp.light0 c₀ hcl0) h0 hocc hcl hci
    · simpa [ParaExp.light1] using join_paraPara_inner (e := ParaExp.light1 s c₀ hc0 hcl0) h0 hocc hcl hci
    · simpa [ParaExp.para] using join_paraPara_inner (e := ParaExp.para deep c₀ hdeep hcl0) h0 hocc hcl hci
    · have hstepL : LLLStep
          (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
          (.paraProm (vs₁ ++ (inner' ++ vs₂)) (substSplice vs₁.length innerArgs.length b₀ b)) := by
        simpa [List.append_assoc] using
          LLLStep.stepParaPromArgs (lllStepList_append_left vs₁ (lllStepList_append_right vs₂ hinner))
      refine joinable_one_left hstepL ?_
      refine joinable_one_right
        (betaParaPara_cons vs₁ vs₂ inner' b₀ b h0
          (fun i hi => hocc i (by rw [← lllStepList_length hinner]; exact hi))
          (by rw [lllStepList_length hinner]; exact hcl)) ?_
      rw [lllStepList_length hinner]
      exact joinable_refl _
    · refine joinable_step_left
        (lllSteps_of_exists_congr (fun body => .paraProm (vs₁ ++ innerArgs ++ vs₂) body) lllSteps_paraPromBody
          (lllSteps_substSplice_arg vs₁.length innerArgs.length hb₀')) ?_
      refine joinable_one_right
        (betaParaPara_cons vs₁ vs₂ innerArgs b₀' b h0
          (fun i hi => Nat.le_trans (occCount_of_step hb₀' i) (hocc i hi))
          (closedAt_of_step hb₀' hcl)) ?_
      simpa [List.append_assoc] using joinable_refl _
  · have hstepL : LLLStep
        (.paraProm (vs₁ ++ innerArgs ++ vs₂) (substSplice vs₁.length innerArgs.length b₀ b))
        (.paraProm (vs₁ ++ (innerArgs ++ vs₂')) (substSplice vs₁.length innerArgs.length b₀ b)) := by
      simpa [List.append_assoc] using
        LLLStep.stepParaPromArgs (lllStepList_append_left vs₁ (lllStepList_append_left innerArgs h2))
    exact joinable_one_left hstepL
      (joinable_one_right (betaParaPara_cons vs₁ vs₂' innerArgs b₀ b h0 hocc hcl) (joinable_refl _))

private theorem join_para_vs_para {vs₁ vs₂ ws₁ ws₂ : List LLLTerm} {e₁ e₂ : ParaExp} {b : LLLTerm}
    (heq : vs₁ ++ [e₁.term] ++ vs₂ = ws₁ ++ [e₂.term] ++ ws₂)
    (hb1 : occCount vs₁.length b ≤ 1) (hb2 : occCount ws₁.length b ≤ 1)
    (hsame : vs₁ = ws₁ → e₁.term = e₂.term → vs₂ = ws₂ →
      Joinable LLLSteps
        (.paraProm (vs₁ ++ e₁.args ++ vs₂) (substSplice vs₁.length e₁.args.length e₁.body b))
        (.paraProm (ws₁ ++ e₂.args ++ ws₂) (substSplice ws₁.length e₂.args.length e₂.body b))) :
    Joinable LLLSteps
      (.paraProm (vs₁ ++ e₁.args ++ vs₂) (substSplice vs₁.length e₁.args.length e₁.body b))
      (.paraProm (ws₁ ++ e₂.args ++ ws₂) (substSplice ws₁.length e₂.args.length e₂.body b)) := by
  have heq' : vs₁ ++ e₁.term :: vs₂ = ws₁ ++ e₂.term :: ws₂ := by simpa [List.append_assoc] using heq
  rcases list_append_cons_eq_append_cons heq' with
    ⟨h1, ht, h2⟩ | ⟨mid, rfl, rfl⟩ | ⟨mid, rfl, rfl⟩
  · exact hsame h1 ht h2
  · exact join_paraExp_ordered hb1 hb2
  · exact joinable_symm (join_paraExp_ordered hb2 hb1)

private def JoinableList (ts₁ ts₂ : List LLLTerm) : Prop :=
  ∃ zs m n, LLLStepsList ts₁ m zs ∧ LLLStepsList ts₂ n zs

private theorem joinableList_refl (ts : List LLLTerm) : JoinableList ts ts :=
  ⟨ts, 0, 0, .refl ts, .refl ts⟩

private theorem joinableList_head {t₁ t₂ : LLLTerm} {ts : List LLLTerm}
    (h : Joinable LLLSteps t₁ t₂) : JoinableList (t₁ :: ts) (t₂ :: ts) := by
  obtain ⟨z, m, n, hm, hn⟩ := h
  exact ⟨z :: ts, m, n, lllStepsList_head hm, lllStepsList_head hn⟩

private theorem joinableList_tail {t : LLLTerm} {ts₁ ts₂ : List LLLTerm}
    (h : JoinableList ts₁ ts₂) : JoinableList (t :: ts₁) (t :: ts₂) := by
  obtain ⟨zs, m, n, hm, hn⟩ := h
  exact ⟨t :: zs, m, n, lllStepsList_tail hm, lllStepsList_tail hn⟩

private theorem joinable_congr (f : LLLTerm → LLLTerm)
    (hf : ∀ {x y : LLLTerm} {n : Nat}, LLLSteps x n y → LLLSteps (f x) n (f y))
    {a b : LLLTerm} (h : Joinable LLLSteps a b) : Joinable LLLSteps (f a) (f b) := by
  obtain ⟨z, m, n, hm, hn⟩ := h
  exact ⟨f z, m, n, hf hm, hf hn⟩

private theorem joinableList_congr (f : List LLLTerm → LLLTerm)
    (hf : ∀ {xs ys : List LLLTerm} {n : Nat}, LLLStepsList xs n ys → LLLSteps (f xs) n (f ys))
    {xs ys : List LLLTerm} (h : JoinableList xs ys) : Joinable LLLSteps (f xs) (f ys) := by
  obtain ⟨zs, m, n, hm, hn⟩ := h
  exact ⟨f zs, m, n, hf hm, hf hn⟩

/-- **Local Confluence (`LLLStep`)**: Any diverging pair of one-step `LLLStep` reductions from the
same term can be joined in multi-step `LLLSteps`. Proved across all 54 term rules and 2 list
rules, covering beta critical pairs, weakening/contraction commuting conversions, and
multi-premise splicing/substitution interactions. -/
theorem lllStep_local_confluent : LocalConfluent LLLStep := by
  have hboth :
      (∀ {t t₁ : LLLTerm} (_ : LLLStep t t₁), ∀ {t₂ : LLLTerm}, LLLStep t t₂ → Joinable LLLSteps t₁ t₂) ∧
      (∀ {ts ts₁ : List LLLTerm} (_ : LLLStepList ts ts₁),
        ∀ {ts₂ : List LLLTerm}, LLLStepList ts ts₂ → JoinableList ts₁ ts₂) := by
    refine LLLStep.inductWithList (P := fun t t₁ _ => ∀ {t₂}, LLLStep t t₂ → Joinable LLLSteps t₁ t₂)
      (Plist := fun ts ts₁ _ => ∀ {ts₂}, LLLStepList ts ts₂ → JoinableList ts₁ ts₂)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro b t₂ h₂
      cases h₂ with
      | betaUnit => exact joinable_refl _
      | stepLetUnitL hs => exact absurd hs lllStep_unitVal_false
      | stepLetUnitR hb => exact joinable_one_left hb (joinable_one_right (.betaUnit _) (joinable_refl _))
    · intro ty b a hb t₂ h₂
      cases h₂ with
      | betaLolli => exact joinable_refl _
      | stepAppL hf =>
          rcases lllStep_lam_inv hf with ⟨b', rfl, hb'⟩
          exact ⟨_, _, _, lllSteps_subst _ (lllSteps_single hb'),
            lllSteps_single (.betaLolli ty b' a (Nat.le_trans (occCount_of_step hb' 0) hb))⟩
      | stepAppR ha =>
          obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) ha
          exact ⟨_, k, 1, hk, lllSteps_single (.betaLolli ty b _ hb)⟩
    · intro a b u h0 h1 t₂ h₂
      cases h₂ with
      | betaTensor => exact joinable_refl _
      | stepLetPairL hp =>
          rcases lllStep_pair_inv hp with ⟨a', rfl, ha'⟩ | ⟨b', rfl, hb'⟩
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u) ⟨1, lllSteps_single ha'⟩ ⟨0, .refl b⟩
            exact ⟨_, k, 1, hk, lllSteps_single (.betaTensor a' b u h0 h1)⟩
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u) ⟨0, .refl a⟩ ⟨1, lllSteps_single hb'⟩
            exact ⟨_, k, 1, hk, lllSteps_single (.betaTensor a b' u h0 h1)⟩
      | stepLetPairR hu =>
          exact ⟨_, _, _, lllSteps_subst _ (lllSteps_single hu),
            lllSteps_single (.betaTensor a b _
              (Nat.le_trans (occCount_of_step hu 0) h0) (Nat.le_trans (occCount_of_step hu 1) h1))⟩
    · intro env ty v u₁ u₂ h0 he hcl t₂ h₂
      cases h₂ with
      | betaOplusL => exact joinable_refl _
      | @stepCaseEnv _ env' _ _ _ henv =>
          have hlen := lllStepList_length henv
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v :: env') (u := u₁)
            (by simp [hlen]) fun
            | 0, _ => ⟨0, .refl v⟩
            | i + 1, hi => by
                simpa using lllStepsList_getElem_step henv i (Nat.lt_of_succ_lt_succ hi)
          exact ⟨_, k, 1, hk, lllSteps_single (.betaOplusL env' ty v u₁ u₂ h0
            (fun i hi => he i (hlen ▸ hi)) (hlen ▸ hcl))⟩
      | stepCaseScrut hs =>
          rcases lllStep_inl_inv hs with ⟨v', rfl, hv'⟩
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v' :: env) (u := u₁)
            rfl fun
            | 0, _ => ⟨1, lllSteps_single hv'⟩
            | _ + 1, _ => ⟨0, .refl _⟩
          exact ⟨_, k, 1, hk, lllSteps_single (.betaOplusL env ty v' u₁ u₂ h0 he hcl)⟩
      | stepCaseL hu₁ =>
          exact ⟨_, _, _, lllSteps_subst _ (lllSteps_single hu₁),
            lllSteps_single (.betaOplusL env ty v _ u₂
              (Nat.le_trans (occCount_of_step hu₁ 0) h0)
              (fun i hi => Nat.le_trans (occCount_of_step hu₁ (i + 1)) (he i hi))
              (closedAt_of_step hu₁ hcl))⟩
      | stepCaseR hu₂ =>
          exact joinable_one_right (.betaOplusL env ty v u₁ _ h0 he hcl) (joinable_refl _)
    · intro env ty v u₁ u₂ h0 he hcl t₂ h₂
      cases h₂ with
      | betaOplusR => exact joinable_refl _
      | @stepCaseEnv _ env' _ _ _ henv =>
          have hlen := lllStepList_length henv
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v :: env') (u := u₂)
            (by simp [hlen]) fun
            | 0, _ => ⟨0, .refl v⟩
            | i + 1, hi => by
                simpa using lllStepsList_getElem_step henv i (Nat.lt_of_succ_lt_succ hi)
          exact ⟨_, k, 1, hk, lllSteps_single (.betaOplusR env' ty v u₁ u₂ h0
            (fun i hi => he i (hlen ▸ hi)) (hlen ▸ hcl))⟩
      | stepCaseScrut hs =>
          rcases lllStep_inr_inv hs with ⟨v', rfl, hv'⟩
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v' :: env) (u := u₂)
            rfl fun
            | 0, _ => ⟨1, lllSteps_single hv'⟩
            | _ + 1, _ => ⟨0, .refl _⟩
          exact ⟨_, k, 1, hk, lllSteps_single (.betaOplusR env ty v' u₁ u₂ h0 he hcl)⟩
      | stepCaseL hu₁ =>
          exact joinable_one_right (.betaOplusR env ty v _ u₂ h0 he hcl) (joinable_refl _)
      | stepCaseR hu₂ =>
          exact ⟨_, _, _, lllSteps_subst _ (lllSteps_single hu₂),
            lllSteps_single (.betaOplusR env ty v u₁ _
              (Nat.le_trans (occCount_of_step hu₂ 0) h0)
              (fun i hi => Nat.le_trans (occCount_of_step hu₂ (i + 1)) (he i hi))
              (closedAt_of_step hu₂ hcl))⟩
    · intro b ty t₂ h₂
      cases h₂ with
      | betaForall => exact joinable_refl _
      | stepTApp hf =>
          rcases lllStep_tLam_inv hf with ⟨b', rfl, hb'⟩
          exact ⟨_, _, _, lllSteps_tySubstTerm _ (lllSteps_single hb'),
            lllSteps_single (.betaForall b' ty)⟩
    · intro b₀ u t₂ h₂
      cases h₂ with
      | betaWeaken0 => exact joinable_refl _
      | stepWeakenScrut hs =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, _⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · exact joinable_one_right (.betaWeaken0 b₀' u) (joinable_refl _)
      | stepWeakenBody hu =>
          exact joinable_one_left hu (joinable_one_right (.betaWeaken0 b₀ _) (joinable_refl _))
    · intro s b₀ u t₂ h₂
      cases h₂ with
      | betaWeaken1 => exact joinable_refl _
      | stepWeakenScrut hs =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, _, rfl⟩ | ⟨s', b₁, heq, _, _, _, _, rfl⟩ |
            ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, _⟩
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaWeaken0 b₁ u)
              (joinable_one_right (.betaWeaken0 _ u) (joinable_refl _))
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaWeaken1 s' b₁ u)
              (joinable_one_right (.betaWeaken1 s' _ u) (joinable_refl _))
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.stepWeakenScrut hs')
              (joinable_one_right (.betaWeaken1 s' b₀ u) (joinable_refl _))
          · exact joinable_one_right (.betaWeaken1 s b₀' u) (joinable_refl _)
      | stepWeakenBody hu =>
          exact joinable_one_left (.stepWeakenBody hu)
            (joinable_one_right (.betaWeaken1 s b₀ _) (joinable_refl _))
    · intro b₀ u h0 h1 hcl t₂ h₂
      cases h₂ with
      | betaContract0 => exact joinable_refl _
      | stepContractScrut hs =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, hb₀'⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u)
              ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩ ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
            exact ⟨_, k, 1, hk, lllSteps_single (.betaContract0 b₀' u h0 h1 (closedAt_of_step hb₀' hcl))⟩
      | stepContractBody hu =>
          exact ⟨_, _, _, lllSteps_subst _ (lllSteps_single hu),
            lllSteps_single (.betaContract0 b₀ _
              (Nat.le_trans (occCount_of_step hu 0) h0) (Nat.le_trans (occCount_of_step hu 1) h1) hcl)⟩
    · intro s b₀ u h0 h1 hb hcl t₂ h₂
      cases h₂ with
      | betaContract1 => exact joinable_refl _
      | stepContractScrut hs =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, hb1c0, rfl⟩ | ⟨s', b₁, heq, _, _, hs1occ, hs1cl, rfl⟩ |
            ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, hb₀'⟩
          · injection heq with hinner; subst hinner
            have h0' := Nat.le_trans (occCount_substContract1_0_le hcl) h0
            have h1' := Nat.le_trans (occCount_substContract1_1_le hcl) h1
            refine joinable_one_left (.betaContract0 b₁ _ h0' h1' hb1c0) ?_
            rw [substPair_substContract1_eq]
            obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u)
              ⟨1, lllSteps_single (.betaLightLight0 b₁ b₀ hb hcl hb1c0)⟩
              ⟨1, lllSteps_single (.betaLightLight0 b₁ b₀ hb hcl hb1c0)⟩
            exact joinable_step_left ⟨k, hk⟩
              (joinable_one_right (.betaContract0 (substTop b₁ b₀) u h0 h1 (closedAt_substTop_0 hb1c0 hcl))
                (joinable_refl _))
          · injection heq with hinner; subst hinner
            have h0' := Nat.le_trans (occCount_substContract1_0_le hcl) h0
            have h1' := Nat.le_trans (occCount_substContract1_1_le hcl) h1
            refine joinable_one_left (.betaContract1 s' b₁ _ h0' h1' hs1occ hs1cl) ?_
            obtain ⟨k, hk⟩ := substContract1_substContract1_join hs1cl hs1occ hcl hb
            have hsub_occ : occCount 0 (substTop b₁ b₀) ≤ 1 := by
              have h := occCount_substTop_le b₁ b₀ 0
              have hm : occCount 0 b₀ * occCount 0 b₁ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul hb hs1occ
              have h1b0 : occCount 1 b₀ = 0 := occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hcl 1 (by omega)
              rw [h1b0, Nat.add_zero] at h
              exact Nat.le_trans h hm
            exact joinable_step_left ⟨k, lllSteps_contractBody hk⟩
              (joinable_one_right
                (.betaContract1 s' (substTop b₁ b₀) u h0 h1 hsub_occ (closedAt_substTop_1 hs1cl hcl))
                (joinable_refl _))
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.stepContractScrut hs')
              (joinable_one_right (.betaContract1 s' b₀ u h0 h1 hb hcl) (joinable_refl _))
          · obtain ⟨k, hk⟩ := lllSteps_subst_pointwise.1 u
              (fun
                | 0 => .lightProm (some (.var 0)) b₀
                | 1 => .lightProm (some (.var 1)) b₀
                | x + 2 => .var (x + 2))
              (fun
                | 0 => .lightProm (some (.var 0)) b₀'
                | 1 => .lightProm (some (.var 1)) b₀'
                | x + 2 => .var (x + 2))
              fun
                | 0 => ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
                | 1 => ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
                | _ + 2 => ⟨0, .refl _⟩
            exact joinable_step_left ⟨k, lllSteps_contractBody hk⟩
              (joinable_one_right
                (.betaContract1 s b₀' u h0 h1 (Nat.le_trans (occCount_of_step hb₀' 0) hb)
                  (closedAt_of_step hb₀' hcl))
                (joinable_refl _))
      | stepContractBody hu =>
          exact ⟨_, _, _, lllSteps_contractBody (lllSteps_subst _ (lllSteps_single hu)),
            lllSteps_single (.betaContract1 s b₀ _
              (Nat.le_trans (occCount_of_step hu 0) h0) (Nat.le_trans (occCount_of_step hu 1) h1) hb hcl)⟩
    · intro b₀ b h0 hcl hb0 t₂ h₂
      cases h₂ with
      | betaLightLight0 => exact joinable_refl _
      | stepLightPromArg hs =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, hb₀'⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) hb₀'
            exact ⟨_, k, 1, lllSteps_lightPromBody hk,
              lllSteps_single (.betaLightLight0 b₀' b h0 hcl (closedAt_of_step hb₀' hb0))⟩
      | stepLightPromBody hb' =>
          exact ⟨_, _, _, lllSteps_lightPromBody (lllSteps_subst _ (lllSteps_single hb')),
            lllSteps_single (.betaLightLight0 b₀ _
              (Nat.le_trans (occCount_of_step hb' 0) h0) (closedAt_of_step hb' hcl) hb0)⟩
    · intro s b₀ b h0 hcl hb hb0 t₂ h₂
      cases h₂ with
      | betaLightLight1 => exact joinable_refl _
      | stepLightPromArg hs =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, hb1c0, rfl⟩ | ⟨s', b₁, heq, _, _, hs1occ, hs1cl, rfl⟩ |
            ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, hb₀'⟩
          · injection heq with hinner; subst hinner
            have hocc' : occCount 0 (substTop b₀ b) ≤ 1 := by
              have h := occCount_substTop_le b₀ b 0
              have hm : occCount 0 b * occCount 0 b₀ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul h0 hb
              have h1b : occCount 1 b = 0 := occCount_eq_zero_of_closedAt_all_local.1 b 1 hcl 1 (by omega)
              rw [h1b, Nat.add_zero] at h
              exact Nat.le_trans h hm
            refine joinable_one_left (.betaLightLight0 b₁ (substTop b₀ b) hocc' (closedAt_substTop_1 hb0 hcl) hb1c0) ?_
            rw [substTop_substTop_eq hcl]
            exact joinable_one_right (.betaLightLight0 (substTop b₁ b₀) b h0 hcl (closedAt_substTop_0 hb1c0 hb0))
              (joinable_refl _)
          · injection heq with hinner; subst hinner
            have hocc' : occCount 0 (substTop b₀ b) ≤ 1 := by
              have h := occCount_substTop_le b₀ b 0
              have hm : occCount 0 b * occCount 0 b₀ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul h0 hb
              have h1b : occCount 1 b = 0 := occCount_eq_zero_of_closedAt_all_local.1 b 1 hcl 1 (by omega)
              rw [h1b, Nat.add_zero] at h
              exact Nat.le_trans h hm
            refine joinable_one_left (.betaLightLight1 s' b₁ (substTop b₀ b) hocc'
              (closedAt_substTop_1 hb0 hcl) hs1occ hs1cl) ?_
            rw [substTop_substTop_eq hcl]
            have hsub_occ : occCount 0 (substTop b₁ b₀) ≤ 1 := by
              have h := occCount_substTop_le b₁ b₀ 0
              have hm : occCount 0 b₀ * occCount 0 b₁ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul hb hs1occ
              have h1b0 : occCount 1 b₀ = 0 := occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hb0 1 (by omega)
              rw [h1b0, Nat.add_zero] at h
              exact Nat.le_trans h hm
            exact joinable_one_right
              (.betaLightLight1 s' (substTop b₁ b₀) b h0 hcl hsub_occ (closedAt_substTop_1 hs1cl hb0))
              (joinable_refl _)
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.stepLightPromArg hs')
              (joinable_one_right (.betaLightLight1 s' b₀ b h0 hcl hb hb0) (joinable_refl _))
          · obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) hb₀'
            exact ⟨_, k, 1, lllSteps_lightPromBody hk,
              lllSteps_single (.betaLightLight1 s b₀' b h0 hcl
                (Nat.le_trans (occCount_of_step hb₀' 0) hb) (closedAt_of_step hb₀' hb0))⟩
      | stepLightPromBody hb' =>
          exact ⟨_, _, _, lllSteps_lightPromBody (lllSteps_subst _ (lllSteps_single hb')),
            lllSteps_single (.betaLightLight1 s b₀ _
              (Nat.le_trans (occCount_of_step hb' 0) h0) (closedAt_of_step hb' hcl) hb hb0)⟩
    · intro vs₁ vs₂ b₀ b h0 hcl t₂ h₂
      rcases lllStep_paraProm_inv h₂ with
        ⟨ws₁, ws₂, c₀, heq, h0w, hclw, rfl⟩ |
        ⟨ws₁, ws₂, s, c₀, heq, h0w, hc0, hclw, rfl⟩ |
        ⟨ws₁, ws₂, inner, c₀, heq, h0w, hoccw, hclw, rfl⟩ |
        ⟨args', rfl, ha⟩ | ⟨b', rfl, hb'⟩
      · simpa [ParaExp.light0] using
          join_para_vs_para (e₁ := ParaExp.light0 b₀ hcl) (e₂ := ParaExp.light0 c₀ hclw)
            heq h0 h0w fun h1 ht h2 => by
              injection ht with _ ho; subst ho; subst h1 h2; exact joinable_refl _
      · simpa [ParaExp.light0, ParaExp.light1] using
          join_para_vs_para (e₁ := ParaExp.light0 b₀ hcl) (e₂ := ParaExp.light1 s c₀ hc0 hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.light0, ParaExp.light1] at ht
      · simpa [ParaExp.light0, ParaExp.para] using
          join_para_vs_para (e₁ := ParaExp.light0 b₀ hcl) (e₂ := ParaExp.para inner c₀ hoccw hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.light0, ParaExp.para] at ht
      · exact join_paraLight0_vs_list h0 hcl ha
      · exact joinable_one_left (.stepParaPromBody (lllStep_subst.1 hb' _))
          (joinable_one_right (.betaParaLight0 vs₁ vs₂ b₀ _
            (Nat.le_trans (occCount_of_step hb' vs₁.length) h0) hcl) (joinable_refl _))
    · intro vs₁ vs₂ s b₀ b h0 hb hcl t₂ h₂
      rcases lllStep_paraProm_inv h₂ with
        ⟨ws₁, ws₂, c₀, heq, h0w, hclw, rfl⟩ |
        ⟨ws₁, ws₂, s', c₀, heq, h0w, hc0, hclw, rfl⟩ |
        ⟨ws₁, ws₂, inner, c₀, heq, h0w, hoccw, hclw, rfl⟩ |
        ⟨args', rfl, ha⟩ | ⟨b', rfl, hb'⟩
      · simpa [ParaExp.light1, ParaExp.light0] using
          join_para_vs_para (e₁ := ParaExp.light1 s b₀ hb hcl) (e₂ := ParaExp.light0 c₀ hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.light1, ParaExp.light0] at ht
      · simpa [ParaExp.light1] using
          join_para_vs_para (e₁ := ParaExp.light1 s b₀ hb hcl) (e₂ := ParaExp.light1 s' c₀ hc0 hclw)
            heq h0 h0w fun h1 ht h2 => by
              injection ht with ho hc; injection ho with hs
              subst hs hc h1 h2; exact joinable_refl _
      · simpa [ParaExp.light1, ParaExp.para] using
          join_para_vs_para (e₁ := ParaExp.light1 s b₀ hb hcl) (e₂ := ParaExp.para inner c₀ hoccw hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.light1, ParaExp.para] at ht
      · exact join_paraLight1_vs_list h0 hb hcl ha
      · exact joinable_one_left (.stepParaPromBody (lllStep_subst.1 hb' _))
          (joinable_one_right (.betaParaLight1 vs₁ vs₂ s b₀ _
            (Nat.le_trans (occCount_of_step hb' vs₁.length) h0) hb hcl) (joinable_refl _))
    · intro vs₁ vs₂ inner b₀ b h0 hocc hcl t₂ h₂
      rcases lllStep_paraProm_inv h₂ with
        ⟨ws₁, ws₂, c₀, heq, h0w, hclw, rfl⟩ |
        ⟨ws₁, ws₂, s, c₀, heq, h0w, hc0, hclw, rfl⟩ |
        ⟨ws₁, ws₂, inner', c₀, heq, h0w, hoccw, hclw, rfl⟩ |
        ⟨args', rfl, ha⟩ | ⟨b', rfl, hb'⟩
      · simpa [ParaExp.para, ParaExp.light0] using
          join_para_vs_para (e₁ := ParaExp.para inner b₀ hocc hcl) (e₂ := ParaExp.light0 c₀ hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.para, ParaExp.light0] at ht
      · simpa [ParaExp.para, ParaExp.light1] using
          join_para_vs_para (e₁ := ParaExp.para inner b₀ hocc hcl) (e₂ := ParaExp.light1 s c₀ hc0 hclw)
            heq h0 h0w fun _ ht _ => by simp [ParaExp.para, ParaExp.light1] at ht
      · simpa [ParaExp.para] using
          join_para_vs_para (e₁ := ParaExp.para inner b₀ hocc hcl)
            (e₂ := ParaExp.para inner' c₀ hoccw hclw) heq h0 h0w fun h1 ht h2 => by
              injection ht with hi hc; subst hi hc h1 h2; exact joinable_refl _
      · exact join_paraPara_vs_list h0 hocc hcl ha
      · exact joinable_one_left (.stepParaPromBody (lllStep_subst.1 hb' _))
          (joinable_one_right (.betaParaPara vs₁ vs₂ inner b₀ _
            (Nat.le_trans (occCount_of_step hb' vs₁.length) h0) hocc hcl) (joinable_refl _))
    · intro s a b t₂ h₂
      cases h₂ with
      | commLetUnitWeak => exact joinable_refl _
      | stepLetUnitL hs => exact join_commLetUnitWeak_vs_scrut hs
      | stepLetUnitR hb =>
          exact joinable_one_left (.stepWeakenBody (.stepLetUnitR hb))
            (joinable_one_right (.commLetUnitWeak _ _ _) (joinable_refl _))
    · intro s a b t₂ h₂
      cases h₂ with
      | commLetUnitCont => exact joinable_refl _
      | stepLetUnitL hs => exact join_commLetUnitCont_vs_scrut hs
      | stepLetUnitR hb =>
          exact joinable_one_left (.stepContractBody (.stepLetUnitR (lllStep_rename.1 hb (· + 2))))
            (joinable_one_right (.commLetUnitCont _ _ _) (joinable_refl _))
    · intro s f a t₂ h₂
      cases h₂ with
      | commAppWeak => exact joinable_refl _
      | stepAppL hf => exact join_commAppWeak_vs_scrut hf
      | stepAppR ha =>
          exact joinable_one_left (.stepWeakenBody (.stepAppR ha))
            (joinable_one_right (.commAppWeak _ _ _) (joinable_refl _))
    · intro s f a t₂ h₂
      cases h₂ with
      | commAppCont => exact joinable_refl _
      | stepAppL hf => exact join_commAppCont_vs_scrut hf
      | stepAppR ha =>
          exact joinable_one_left (.stepContractBody (.stepAppR (lllStep_rename.1 ha (· + 2))))
            (joinable_one_right (.commAppCont _ _ _) (joinable_refl _))
    · intro s p b t₂ h₂
      cases h₂ with
      | commLetPairWeak => exact joinable_refl _
      | stepLetPairL hp => exact join_commLetPairWeak_vs_scrut hp
      | stepLetPairR hb =>
          exact joinable_one_left (.stepWeakenBody (.stepLetPairR hb))
            (joinable_one_right (.commLetPairWeak _ _ _) (joinable_refl _))
    · intro s p b t₂ h₂
      cases h₂ with
      | commLetPairCont => exact joinable_refl _
      | stepLetPairL hp => exact join_commLetPairCont_vs_scrut hp
      | stepLetPairR hb =>
          exact joinable_one_left (.stepContractBody (.stepLetPairR (lllStep_rename.1 hb (liftRen 2 (· + 2)))))
            (joinable_one_right (.commLetPairCont _ _ _) (joinable_refl _))
    · intro env s scrut u₁ u₂ t₂ h₂
      cases h₂ with
      | commCaseSumWeak => exact joinable_refl _
      | stepCaseEnv he =>
          exact joinable_one_left (.stepWeakenBody (.stepCaseEnv he))
            (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))
      | stepCaseScrut hs => exact join_commCaseSumWeak_vs_scrut hs
      | stepCaseL hu₁ =>
          exact joinable_one_left (.stepWeakenBody (.stepCaseL hu₁))
            (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))
      | stepCaseR hu₂ =>
          exact joinable_one_left (.stepWeakenBody (.stepCaseR hu₂))
            (joinable_one_right (.commCaseSumWeak _ _ _ _ _) (joinable_refl _))
    · intro env s scrut u₁ u₂ t₂ h₂
      cases h₂ with
      | commCaseSumCont => exact joinable_refl _
      | stepCaseEnv he =>
          exact joinable_one_left (.stepContractBody (.stepCaseEnv (lllStepList_rename (· + 2) he)))
            (joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _))
      | stepCaseScrut hs => exact join_commCaseSumCont_vs_scrut hs
      | stepCaseL hu₁ =>
          exact joinable_one_left (.stepContractBody (.stepCaseL hu₁))
            (joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _))
      | stepCaseR hu₂ =>
          exact joinable_one_left (.stepContractBody (.stepCaseR hu₂))
            (joinable_one_right (.commCaseSumCont _ _ _ _ _) (joinable_refl _))
    · intro s f ty t₂ h₂
      cases h₂ with
      | commTAppWeak => exact joinable_refl _
      | stepTApp hf => exact join_commTAppWeak_vs_scrut hf
    · intro s f ty t₂ h₂
      cases h₂ with
      | commTAppCont => exact joinable_refl _
      | stepTApp hf => exact join_commTAppCont_vs_scrut hf
    · intro s s₁ u t₂ h₂
      cases h₂ with
      | commWeakWeak => exact joinable_refl _
      | stepWeakenScrut hs => exact join_commWeakWeak_vs_scrut hs
      | stepWeakenBody hu =>
          exact joinable_one_left (.stepWeakenBody (.stepWeakenBody hu))
            (joinable_one_right (.commWeakWeak _ _ _) (joinable_refl _))
    · intro s s₁ u t₂ h₂
      cases h₂ with
      | commWeakCont => exact joinable_refl _
      | stepWeakenScrut hs => exact join_commWeakCont_vs_scrut hs
      | stepWeakenBody hu =>
          exact joinable_one_left (.stepContractBody (.stepWeakenBody (lllStep_rename.1 hu (· + 2))))
            (joinable_one_right (.commWeakCont _ _ _) (joinable_refl _))
    · intro s s₁ u t₂ h₂
      cases h₂ with
      | commContWeak => exact joinable_refl _
      | stepContractScrut hs => exact join_commContWeak_vs_scrut hs
      | stepContractBody hu =>
          exact joinable_one_left (.stepWeakenBody (.stepContractBody hu))
            (joinable_one_right (.commContWeak _ _ _) (joinable_refl _))
    · intro s s₁ u t₂ h₂
      cases h₂ with
      | commContCont => exact joinable_refl _
      | stepContractScrut hs => exact join_commContCont_vs_scrut hs
      | stepContractBody hu =>
          exact joinable_one_left (.stepContractBody (.stepContractBody (lllStep_rename.1 hu (liftRen 2 (· + 2)))))
            (joinable_one_right (.commContCont _ _ _) (joinable_refl _))
    · intro _ _ _ hs ih t₂ h₂
      cases h₂ with
      | betaUnit => exact absurd hs lllStep_unitVal_false
      | commLetUnitWeak => exact joinable_symm (join_commLetUnitWeak_vs_scrut hs)
      | commLetUnitCont => exact joinable_symm (join_commLetUnitCont_vs_scrut hs)
      | stepLetUnitL hs₂ => exact joinable_congr (fun x => .letUnit x _) lllSteps_letUnitL (ih hs₂)
      | stepLetUnitR hb₂ =>
          exact joinable_one_left (.stepLetUnitR hb₂) (joinable_one_right (.stepLetUnitL hs) (joinable_refl _))
    · intro _ _ _ hb ih t₂ h₂
      cases h₂ with
      | betaUnit => exact joinable_one_left (.betaUnit _) (joinable_one_right hb (joinable_refl _))
      | commLetUnitWeak =>
          exact joinable_one_left (.commLetUnitWeak _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepLetUnitR hb)) (joinable_refl _))
      | commLetUnitCont =>
          exact joinable_one_left (.commLetUnitCont _ _ _)
            (joinable_one_right (.stepContractBody (.stepLetUnitR (lllStep_rename.1 hb (· + 2))))
              (joinable_refl _))
      | stepLetUnitL hs₂ =>
          exact joinable_one_left (.stepLetUnitL hs₂) (joinable_one_right (.stepLetUnitR hb) (joinable_refl _))
      | stepLetUnitR hb₂ => exact joinable_congr (.letUnit _) lllSteps_letUnitR (ih hb₂)
    · intro ty _ _ hb ih t₂ h₂
      cases h₂ with
      | stepLam hb₂ => exact joinable_congr (.lam ty) lllSteps_lam (ih hb₂)
    · intro _ _ _ hf ih t₂ h₂
      cases h₂ with
      | @betaLolli ty b _ hb =>
          rcases lllStep_lam_inv hf with ⟨b', rfl, hb'⟩
          exact ⟨_, 1, _, lllSteps_single (.betaLolli ty b' _ (Nat.le_trans (occCount_of_step hb' 0) hb)),
            lllSteps_subst _ (lllSteps_single hb')⟩
      | commAppWeak => exact joinable_symm (join_commAppWeak_vs_scrut hf)
      | commAppCont => exact joinable_symm (join_commAppCont_vs_scrut hf)
      | stepAppL hf₂ => exact joinable_congr (fun x => .app x _) lllSteps_appL (ih hf₂)
      | stepAppR ha₂ =>
          exact joinable_one_left (.stepAppR ha₂) (joinable_one_right (.stepAppL hf) (joinable_refl _))
    · intro _ _ _ ha ih t₂ h₂
      cases h₂ with
      | @betaLolli ty b _ hb =>
          obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) ha
          exact ⟨_, 1, k, lllSteps_single (.betaLolli ty b _ hb), hk⟩
      | commAppWeak =>
          exact joinable_one_left (.commAppWeak _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepAppR ha)) (joinable_refl _))
      | commAppCont =>
          exact joinable_one_left (.commAppCont _ _ _)
            (joinable_one_right (.stepContractBody (.stepAppR (lllStep_rename.1 ha (· + 2)))) (joinable_refl _))
      | stepAppL hf₂ =>
          exact joinable_one_left (.stepAppL hf₂) (joinable_one_right (.stepAppR ha) (joinable_refl _))
      | stepAppR ha₂ => exact joinable_congr (.app _) lllSteps_appR (ih ha₂)
    · intro _ _ _ ha ih t₂ h₂
      cases h₂ with
      | stepPairL ha₂ => exact joinable_congr (fun x => .pair x _) lllSteps_pairL (ih ha₂)
      | stepPairR hb₂ =>
          exact joinable_one_left (.stepPairR hb₂) (joinable_one_right (.stepPairL ha) (joinable_refl _))
    · intro _ _ _ hb ih t₂ h₂
      cases h₂ with
      | stepPairL ha₂ =>
          exact joinable_one_left (.stepPairL ha₂) (joinable_one_right (.stepPairR hb) (joinable_refl _))
      | stepPairR hb₂ => exact joinable_congr (.pair _) lllSteps_pairR (ih hb₂)
    · intro _ _ u hs ih t₂ h₂
      cases h₂ with
      | @betaTensor a b _ h0 h1 =>
          rcases lllStep_pair_inv hs with ⟨a', rfl, ha'⟩ | ⟨b', rfl, hb'⟩
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u) ⟨1, lllSteps_single ha'⟩ ⟨0, .refl b⟩
            exact ⟨_, 1, k, lllSteps_single (.betaTensor a' b u h0 h1), hk⟩
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u) ⟨0, .refl a⟩ ⟨1, lllSteps_single hb'⟩
            exact ⟨_, 1, k, lllSteps_single (.betaTensor a b' u h0 h1), hk⟩
      | commLetPairWeak => exact joinable_symm (join_commLetPairWeak_vs_scrut hs)
      | commLetPairCont => exact joinable_symm (join_commLetPairCont_vs_scrut hs)
      | stepLetPairL hs₂ => exact joinable_congr (fun x => .letPair x _) lllSteps_letPairL (ih hs₂)
      | stepLetPairR hb₂ =>
          exact joinable_one_left (.stepLetPairR hb₂) (joinable_one_right (.stepLetPairL hs) (joinable_refl _))
    · intro _ _ _ hb ih t₂ h₂
      cases h₂ with
      | @betaTensor a b _ h0 h1 =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaTensor a b _
              (Nat.le_trans (occCount_of_step hb 0) h0) (Nat.le_trans (occCount_of_step hb 1) h1)),
            lllSteps_subst _ (lllSteps_single hb)⟩
      | commLetPairWeak =>
          exact joinable_one_left (.commLetPairWeak _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepLetPairR hb)) (joinable_refl _))
      | commLetPairCont =>
          exact joinable_one_left (.commLetPairCont _ _ _)
            (joinable_one_right (.stepContractBody (.stepLetPairR (lllStep_rename.1 hb (liftRen 2 (· + 2)))))
              (joinable_refl _))
      | stepLetPairL hs₂ =>
          exact joinable_one_left (.stepLetPairL hs₂) (joinable_one_right (.stepLetPairR hb) (joinable_refl _))
      | stepLetPairR hb₂ => exact joinable_congr (.letPair _) lllSteps_letPairR (ih hb₂)
    · intro ty _ _ hv ih t₂ h₂
      cases h₂ with
      | stepInl hv₂ => exact joinable_congr (.inl ty) lllSteps_inl (ih hv₂)
    · intro ty _ _ hv ih t₂ h₂
      cases h₂ with
      | stepInr hv₂ => exact joinable_congr (.inr ty) lllSteps_inr (ih hv₂)
    · intro env env' s u₁ u₂ he ih t₂ h₂
      cases h₂ with
      | @betaOplusL _ ty v _ _ h0 hve hcl =>
          have hlen := lllStepList_length he
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v :: env') (u := u₁)
            (by simp [hlen]) fun
            | 0, _ => ⟨0, .refl v⟩
            | i + 1, hi => by
                simpa using lllStepsList_getElem_step he i (Nat.lt_of_succ_lt_succ hi)
          exact ⟨_, 1, k,
            lllSteps_single (.betaOplusL env' ty v u₁ u₂ h0 (fun i hi => hve i (hlen ▸ hi)) (hlen ▸ hcl)),
            hk⟩
      | @betaOplusR _ ty v _ _ h0 hve hcl =>
          have hlen := lllStepList_length he
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v :: env') (u := u₂)
            (by simp [hlen]) fun
            | 0, _ => ⟨0, .refl v⟩
            | i + 1, hi => by
                simpa using lllStepsList_getElem_step he i (Nat.lt_of_succ_lt_succ hi)
          exact ⟨_, 1, k,
            lllSteps_single (.betaOplusR env' ty v u₁ u₂ h0 (fun i hi => hve i (hlen ▸ hi)) (hlen ▸ hcl)),
            hk⟩
      | commCaseSumWeak =>
          exact joinable_one_left (.commCaseSumWeak _ _ _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepCaseEnv he)) (joinable_refl _))
      | commCaseSumCont =>
          exact joinable_one_left (.commCaseSumCont _ _ _ _ _)
            (joinable_one_right (.stepContractBody (.stepCaseEnv (lllStepList_rename (· + 2) he)))
              (joinable_refl _))
      | stepCaseEnv he₂ =>
          exact joinableList_congr (fun xs => .caseSum xs s u₁ u₂) lllSteps_caseEnv (ih he₂)
      | stepCaseScrut hs₂ =>
          exact joinable_one_left (.stepCaseScrut hs₂) (joinable_one_right (.stepCaseEnv he) (joinable_refl _))
      | stepCaseL hu₁ =>
          exact joinable_one_left (.stepCaseL hu₁) (joinable_one_right (.stepCaseEnv he) (joinable_refl _))
      | stepCaseR hu₂ =>
          exact joinable_one_left (.stepCaseR hu₂) (joinable_one_right (.stepCaseEnv he) (joinable_refl _))
    · intro env _ _ u₁ u₂ hs ih t₂ h₂
      cases h₂ with
      | @betaOplusL _ ty v _ _ h0 hve hcl =>
          rcases lllStep_inl_inv hs with ⟨v', rfl, hv'⟩
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v' :: env) (u := u₁)
            rfl fun
            | 0, _ => ⟨1, lllSteps_single hv'⟩
            | _ + 1, _ => ⟨0, .refl _⟩
          exact ⟨_, 1, k, lllSteps_single (.betaOplusL env ty v' u₁ u₂ h0 hve hcl), hk⟩
      | @betaOplusR _ ty v _ _ h0 hve hcl =>
          rcases lllStep_inr_inv hs with ⟨v', rfl, hv'⟩
          obtain ⟨k, hk⟩ := lllSteps_substPrefix_arg (vs₁ := v :: env) (vs₂ := v' :: env) (u := u₂)
            rfl fun
            | 0, _ => ⟨1, lllSteps_single hv'⟩
            | _ + 1, _ => ⟨0, .refl _⟩
          exact ⟨_, 1, k, lllSteps_single (.betaOplusR env ty v' u₁ u₂ h0 hve hcl), hk⟩
      | commCaseSumWeak => exact joinable_symm (join_commCaseSumWeak_vs_scrut hs)
      | commCaseSumCont => exact joinable_symm (join_commCaseSumCont_vs_scrut hs)
      | stepCaseEnv he₂ =>
          exact joinable_one_left (.stepCaseEnv he₂) (joinable_one_right (.stepCaseScrut hs) (joinable_refl _))
      | stepCaseScrut hs₂ =>
          exact joinable_congr (fun x => .caseSum env x u₁ u₂) lllSteps_caseScrut (ih hs₂)
      | stepCaseL hu₁ =>
          exact joinable_one_left (.stepCaseL hu₁) (joinable_one_right (.stepCaseScrut hs) (joinable_refl _))
      | stepCaseR hu₂ =>
          exact joinable_one_left (.stepCaseR hu₂) (joinable_one_right (.stepCaseScrut hs) (joinable_refl _))
    · intro env s _ _ u₂ hu₁ ih t₂ h₂
      cases h₂ with
      | @betaOplusL _ ty v _ _ h0 hve hcl =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaOplusL env ty v _ u₂
              (Nat.le_trans (occCount_of_step hu₁ 0) h0)
              (fun i hi => Nat.le_trans (occCount_of_step hu₁ (i + 1)) (hve i hi))
              (closedAt_of_step hu₁ hcl)),
            lllSteps_subst _ (lllSteps_single hu₁)⟩
      | @betaOplusR _ ty v _ _ h0 hve hcl =>
          exact joinable_one_left (.betaOplusR env ty v _ u₂ h0 hve hcl) (joinable_refl _)
      | commCaseSumWeak =>
          exact joinable_one_left (.commCaseSumWeak _ _ _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepCaseL hu₁)) (joinable_refl _))
      | commCaseSumCont =>
          exact joinable_one_left (.commCaseSumCont _ _ _ _ _)
            (joinable_one_right (.stepContractBody (.stepCaseL hu₁)) (joinable_refl _))
      | stepCaseEnv he₂ =>
          exact joinable_one_left (.stepCaseEnv he₂) (joinable_one_right (.stepCaseL hu₁) (joinable_refl _))
      | stepCaseScrut hs₂ =>
          exact joinable_one_left (.stepCaseScrut hs₂) (joinable_one_right (.stepCaseL hu₁) (joinable_refl _))
      | stepCaseL hu₁' =>
          exact joinable_congr (fun x => .caseSum env s x u₂) lllSteps_caseL (ih hu₁')
      | stepCaseR hu₂' =>
          exact joinable_one_left (.stepCaseR hu₂') (joinable_one_right (.stepCaseL hu₁) (joinable_refl _))
    · intro env s u₁ _ _ hu₂ ih t₂ h₂
      cases h₂ with
      | @betaOplusL _ ty v _ _ h0 hve hcl =>
          exact joinable_one_left (.betaOplusL env ty v u₁ _ h0 hve hcl) (joinable_refl _)
      | @betaOplusR _ ty v _ _ h0 hve hcl =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaOplusR env ty v u₁ _
              (Nat.le_trans (occCount_of_step hu₂ 0) h0)
              (fun i hi => Nat.le_trans (occCount_of_step hu₂ (i + 1)) (hve i hi))
              (closedAt_of_step hu₂ hcl)),
            lllSteps_subst _ (lllSteps_single hu₂)⟩
      | commCaseSumWeak =>
          exact joinable_one_left (.commCaseSumWeak _ _ _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepCaseR hu₂)) (joinable_refl _))
      | commCaseSumCont =>
          exact joinable_one_left (.commCaseSumCont _ _ _ _ _)
            (joinable_one_right (.stepContractBody (.stepCaseR hu₂)) (joinable_refl _))
      | stepCaseEnv he₂ =>
          exact joinable_one_left (.stepCaseEnv he₂) (joinable_one_right (.stepCaseR hu₂) (joinable_refl _))
      | stepCaseScrut hs₂ =>
          exact joinable_one_left (.stepCaseScrut hs₂) (joinable_one_right (.stepCaseR hu₂) (joinable_refl _))
      | stepCaseL hu₁' =>
          exact joinable_one_left (.stepCaseL hu₁') (joinable_one_right (.stepCaseR hu₂) (joinable_refl _))
      | stepCaseR hu₂' =>
          exact joinable_congr (fun x => .caseSum env s u₁ x) lllSteps_caseR (ih hu₂')
    · intro _ _ hb ih t₂ h₂
      cases h₂ with
      | stepTLam hb₂ => exact joinable_congr .tLam lllSteps_tLam (ih hb₂)
    · intro _ _ ty hf ih t₂ h₂
      cases h₂ with
      | @betaForall b _ =>
          rcases lllStep_tLam_inv hf with ⟨b', rfl, hb'⟩
          exact ⟨_, 1, _, lllSteps_single (.betaForall b' ty),
            lllSteps_tySubstTerm _ (lllSteps_single hb')⟩
      | commTAppWeak => exact joinable_symm (join_commTAppWeak_vs_scrut hf)
      | commTAppCont => exact joinable_symm (join_commTAppCont_vs_scrut hf)
      | stepTApp hf₂ => exact joinable_congr (fun x => .tApp x ty) lllSteps_tApp (ih hf₂)
    · intro _ _ b hs ih t₂ h₂
      cases h₂ with
      | @betaLightLight0 b₀ _ h0 hcl hb0 =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, hb₀'⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) hb₀'
            exact ⟨_, 1, k, lllSteps_single (.betaLightLight0 b₀' b h0 hcl (closedAt_of_step hb₀' hb0)),
              lllSteps_lightPromBody hk⟩
      | @betaLightLight1 s' b₀ _ h0 hcl hb hb0 =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, hb1c0, rfl⟩ | ⟨s'', b₁, heq, _, _, hs1occ, hs1cl, rfl⟩ |
            ⟨s₀, s'', heq, rfl, hs'⟩ | ⟨b₀', rfl, hb₀'⟩
          · injection heq with hinner; subst hinner
            have hocc' : occCount 0 (substTop b₀ b) ≤ 1 := by
              have h := occCount_substTop_le b₀ b 0
              have hm : occCount 0 b * occCount 0 b₀ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul h0 hb
              have h1b : occCount 1 b = 0 := occCount_eq_zero_of_closedAt_all_local.1 b 1 hcl 1 (by omega)
              rw [h1b, Nat.add_zero] at h
              exact Nat.le_trans h hm
            refine joinable_one_left (.betaLightLight0 (substTop b₁ b₀) b h0 hcl (closedAt_substTop_0 hb1c0 hb0))
              (joinable_one_right (.betaLightLight0 b₁ (substTop b₀ b) hocc' (closedAt_substTop_1 hb0 hcl) hb1c0) ?_)
            rw [substTop_substTop_eq hcl]
            exact joinable_refl _
          · injection heq with hinner; subst hinner
            have hocc' : occCount 0 (substTop b₀ b) ≤ 1 := by
              have h := occCount_substTop_le b₀ b 0
              have hm : occCount 0 b * occCount 0 b₀ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul h0 hb
              have h1b : occCount 1 b = 0 := occCount_eq_zero_of_closedAt_all_local.1 b 1 hcl 1 (by omega)
              rw [h1b, Nat.add_zero] at h
              exact Nat.le_trans h hm
            have hsub_occ : occCount 0 (substTop b₁ b₀) ≤ 1 := by
              have h := occCount_substTop_le b₁ b₀ 0
              have hm : occCount 0 b₀ * occCount 0 b₁ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul hb hs1occ
              have h1b0 : occCount 1 b₀ = 0 := occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hb0 1 (by omega)
              rw [h1b0, Nat.add_zero] at h
              exact Nat.le_trans h hm
            refine joinable_one_left
              (.betaLightLight1 s'' (substTop b₁ b₀) b h0 hcl hsub_occ (closedAt_substTop_1 hs1cl hb0))
              (joinable_one_right
                (.betaLightLight1 s'' b₁ (substTop b₀ b) hocc' (closedAt_substTop_1 hb0 hcl) hs1occ hs1cl) ?_)
            rw [substTop_substTop_eq hcl]
            exact joinable_refl _
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaLightLight1 s'' b₀ b h0 hcl hb hb0)
              (joinable_one_right (.stepLightPromArg hs') (joinable_refl _))
          · obtain ⟨k, hk⟩ := lllSteps_substTop_arg (b := b) hb₀'
            exact ⟨_, 1, k,
              lllSteps_single (.betaLightLight1 s' b₀' b h0 hcl
                (Nat.le_trans (occCount_of_step hb₀' 0) hb) (closedAt_of_step hb₀' hb0)),
              lllSteps_lightPromBody hk⟩
      | stepLightPromArg hs₂ => exact joinable_congr (fun x => .lightProm (some x) b) lllSteps_lightPromArg (ih hs₂)
      | stepLightPromBody hb₂ =>
          exact joinable_one_left (.stepLightPromBody hb₂) (joinable_one_right (.stepLightPromArg hs) (joinable_refl _))
    · intro arg? _ _ hb ih t₂ h₂
      cases h₂ with
      | @betaLightLight0 b₀ _ h0 hcl hb0 =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaLightLight0 b₀ _
              (Nat.le_trans (occCount_of_step hb 0) h0) (closedAt_of_step hb hcl) hb0),
            lllSteps_lightPromBody (lllSteps_subst _ (lllSteps_single hb))⟩
      | @betaLightLight1 s b₀ _ h0 hcl hb0 hcl0 =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaLightLight1 s b₀ _
              (Nat.le_trans (occCount_of_step hb 0) h0) (closedAt_of_step hb hcl) hb0 hcl0),
            lllSteps_lightPromBody (lllSteps_subst _ (lllSteps_single hb))⟩
      | stepLightPromArg hs₂ =>
          exact joinable_one_left (.stepLightPromArg hs₂)
            (joinable_one_right (.stepLightPromBody hb) (joinable_refl _))
      | stepLightPromBody hb₂ =>
          exact joinable_congr (.lightProm arg?) lllSteps_lightPromBody (ih hb₂)
    · intro _ _ b ha ih t₂ h₂
      cases h₂ with
      | @betaParaLight0 vs₁ vs₂ b₀ _ h0 hcl => exact joinable_symm (join_paraLight0_vs_list h0 hcl ha)
      | @betaParaLight1 vs₁ vs₂ s b₀ _ h0 hb hcl => exact joinable_symm (join_paraLight1_vs_list h0 hb hcl ha)
      | @betaParaPara vs₁ vs₂ inner b₀ _ h0 hocc hcl => exact joinable_symm (join_paraPara_vs_list h0 hocc hcl ha)
      | stepParaPromArgs ha₂ =>
          obtain ⟨zs, m, n, hm, hn⟩ := ih ha₂
          exact ⟨.paraProm zs b, m, n, lllSteps_paraPromArgs hm, lllSteps_paraPromArgs hn⟩
      | stepParaPromBody hb₂ =>
          exact joinable_one_left (.stepParaPromBody hb₂)
            (joinable_one_right (.stepParaPromArgs ha) (joinable_refl _))
    · intro args _ _ hb ih t₂ h₂
      cases h₂ with
      | @betaParaLight0 vs₁ vs₂ b₀ _ h0 hcl =>
          exact joinable_one_left (.betaParaLight0 vs₁ vs₂ b₀ _
            (Nat.le_trans (occCount_of_step hb vs₁.length) h0) hcl)
            (joinable_one_right (.stepParaPromBody (lllStep_subst.1 hb _)) (joinable_refl _))
      | @betaParaLight1 vs₁ vs₂ s b₀ _ h0 hb0 hcl =>
          exact joinable_one_left (.betaParaLight1 vs₁ vs₂ s b₀ _
            (Nat.le_trans (occCount_of_step hb vs₁.length) h0) hb0 hcl)
            (joinable_one_right (.stepParaPromBody (lllStep_subst.1 hb _)) (joinable_refl _))
      | @betaParaPara vs₁ vs₂ inner b₀ _ h0 hocc hcl =>
          exact joinable_one_left (.betaParaPara vs₁ vs₂ inner b₀ _
            (Nat.le_trans (occCount_of_step hb vs₁.length) h0) hocc hcl)
            (joinable_one_right (.stepParaPromBody (lllStep_subst.1 hb _)) (joinable_refl _))
      | stepParaPromArgs ha₂ =>
          exact joinable_one_left (.stepParaPromArgs ha₂)
            (joinable_one_right (.stepParaPromBody hb) (joinable_refl _))
      | stepParaPromBody hb₂ =>
          exact joinable_congr (.paraProm args) lllSteps_paraPromBody (ih hb₂)
    · intro _ _ b hs ih t₂ h₂
      cases h₂ with
      | @betaWeaken0 b₀ _ =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, _⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · exact joinable_one_left (.betaWeaken0 b₀' b) (joinable_refl _)
      | @betaWeaken1 s b₀ _ =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, _, rfl⟩ | ⟨s', b₁, heq, _, _, _, _, rfl⟩ |
            ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, _⟩
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaWeaken0 _ b)
              (joinable_one_right (.betaWeaken0 b₁ b) (joinable_refl _))
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaWeaken1 s' _ b)
              (joinable_one_right (.betaWeaken1 s' b₁ b) (joinable_refl _))
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaWeaken1 s' b₀ b)
              (joinable_one_right (.stepWeakenScrut hs') (joinable_refl _))
          · exact joinable_one_left (.betaWeaken1 s b₀' b) (joinable_refl _)
      | commWeakWeak => exact joinable_symm (join_commWeakWeak_vs_scrut hs)
      | commWeakCont => exact joinable_symm (join_commWeakCont_vs_scrut hs)
      | stepWeakenScrut hs₂ =>
          exact joinable_congr (fun x => .weakenBang x b) lllSteps_weakenScrut (ih hs₂)
      | stepWeakenBody hb₂ =>
          exact joinable_one_left (.stepWeakenBody hb₂) (joinable_one_right (.stepWeakenScrut hs) (joinable_refl _))
    · intro s _ _ hb ih t₂ h₂
      cases h₂ with
      | @betaWeaken0 b₀ _ =>
          exact joinable_one_left (.betaWeaken0 b₀ _) (joinable_one_right hb (joinable_refl _))
      | @betaWeaken1 s' b₀ _ =>
          exact joinable_one_left (.betaWeaken1 s' b₀ _)
            (joinable_one_right (.stepWeakenBody hb) (joinable_refl _))
      | commWeakWeak =>
          exact joinable_one_left (.commWeakWeak _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepWeakenBody hb)) (joinable_refl _))
      | commWeakCont =>
          exact joinable_one_left (.commWeakCont _ _ _)
            (joinable_one_right (.stepContractBody (.stepWeakenBody (lllStep_rename.1 hb (· + 2))))
              (joinable_refl _))
      | stepWeakenScrut hs₂ =>
          exact joinable_one_left (.stepWeakenScrut hs₂) (joinable_one_right (.stepWeakenBody hb) (joinable_refl _))
      | stepWeakenBody hb₂ =>
          exact joinable_congr (.weakenBang s) lllSteps_weakenBody (ih hb₂)
    · intro _ _ u hs ih t₂ h₂
      cases h₂ with
      | @betaContract0 b₀ _ h0 h1 hcl =>
          rcases lllStep_lightProm_inv hs with ⟨_, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨_, _, heq, _⟩ | ⟨b₀', rfl, hb₀'⟩
          · simp at heq
          · simp at heq
          · simp at heq
          · obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u)
              ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩ ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
            exact ⟨_, 1, k, lllSteps_single (.betaContract0 b₀' u h0 h1 (closedAt_of_step hb₀' hcl)), hk⟩
      | @betaContract1 s b₀ _ h0 h1 hb hcl =>
          rcases lllStep_lightProm_inv hs with
            ⟨b₁, heq, _, _, hb1c0, rfl⟩ | ⟨s', b₁, heq, _, _, hs1occ, hs1cl, rfl⟩ |
            ⟨s₀, s', heq, rfl, hs'⟩ | ⟨b₀', rfl, hb₀'⟩
          · injection heq with hinner; subst hinner
            have h0' := Nat.le_trans (occCount_substContract1_0_le hcl) h0
            have h1' := Nat.le_trans (occCount_substContract1_1_le hcl) h1
            refine joinable_one_left (.betaContract0 (substTop b₁ b₀) u h0 h1 (closedAt_substTop_0 hb1c0 hcl))
              (joinable_one_right (.betaContract0 b₁ _ h0' h1' hb1c0) ?_)
            rw [substPair_substContract1_eq]
            obtain ⟨k, hk⟩ := lllSteps_substPair_arg (u := u)
              ⟨1, lllSteps_single (.betaLightLight0 b₁ b₀ hb hcl hb1c0)⟩
              ⟨1, lllSteps_single (.betaLightLight0 b₁ b₀ hb hcl hb1c0)⟩
            exact ⟨_, 0, k, .refl _, hk⟩
          · injection heq with hinner; subst hinner
            have h0' := Nat.le_trans (occCount_substContract1_0_le hcl) h0
            have h1' := Nat.le_trans (occCount_substContract1_1_le hcl) h1
            obtain ⟨k, hk⟩ := substContract1_substContract1_join hs1cl hs1occ hcl hb
            have hsub_occ : occCount 0 (substTop b₁ b₀) ≤ 1 := by
              have h := occCount_substTop_le b₁ b₀ 0
              have hm : occCount 0 b₀ * occCount 0 b₁ ≤ 1 := by
                simpa [Nat.one_mul] using Nat.mul_le_mul hb hs1occ
              have h1b0 : occCount 1 b₀ = 0 := occCount_eq_zero_of_closedAt_all_local.1 b₀ 1 hcl 1 (by omega)
              rw [h1b0, Nat.add_zero] at h
              exact Nat.le_trans h hm
            exact joinable_one_left
              (.betaContract1 s' (substTop b₁ b₀) u h0 h1 hsub_occ (closedAt_substTop_1 hs1cl hcl))
              (joinable_one_right (.betaContract1 s' b₁ _ h0' h1' hs1occ hs1cl)
                ⟨_, 0, k, .refl _, lllSteps_contractBody hk⟩)
          · injection heq with hinner; subst hinner
            exact joinable_one_left (.betaContract1 s' b₀ u h0 h1 hb hcl)
              (joinable_one_right (.stepContractScrut hs') (joinable_refl _))
          · obtain ⟨k, hk⟩ := lllSteps_subst_pointwise.1 u
              (fun
                | 0 => .lightProm (some (.var 0)) b₀
                | 1 => .lightProm (some (.var 1)) b₀
                | x + 2 => .var (x + 2))
              (fun
                | 0 => .lightProm (some (.var 0)) b₀'
                | 1 => .lightProm (some (.var 1)) b₀'
                | x + 2 => .var (x + 2))
              fun
                | 0 => ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
                | 1 => ⟨1, lllSteps_single (.stepLightPromBody hb₀')⟩
                | _ + 2 => ⟨0, .refl _⟩
            exact joinable_one_left
              (.betaContract1 s b₀' u h0 h1 (Nat.le_trans (occCount_of_step hb₀' 0) hb)
                (closedAt_of_step hb₀' hcl))
              ⟨_, 0, k, .refl _, lllSteps_contractBody hk⟩
      | commContWeak => exact joinable_symm (join_commContWeak_vs_scrut hs)
      | commContCont => exact joinable_symm (join_commContCont_vs_scrut hs)
      | stepContractScrut hs₂ =>
          exact joinable_congr (fun x => .contractBang x u) lllSteps_contractScrut (ih hs₂)
      | stepContractBody hu₂ =>
          exact joinable_one_left (.stepContractBody hu₂) (joinable_one_right (.stepContractScrut hs) (joinable_refl _))
    · intro s _ _ hb ih t₂ h₂
      cases h₂ with
      | @betaContract0 b₀ _ h0 h1 hcl =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaContract0 b₀ _
              (Nat.le_trans (occCount_of_step hb 0) h0) (Nat.le_trans (occCount_of_step hb 1) h1) hcl),
            lllSteps_subst _ (lllSteps_single hb)⟩
      | @betaContract1 s' b₀ _ h0 h1 hb0 hcl =>
          exact ⟨_, 1, _,
            lllSteps_single (.betaContract1 s' b₀ _
              (Nat.le_trans (occCount_of_step hb 0) h0) (Nat.le_trans (occCount_of_step hb 1) h1) hb0 hcl),
            lllSteps_contractBody (lllSteps_subst _ (lllSteps_single hb))⟩
      | commContWeak =>
          exact joinable_one_left (.commContWeak _ _ _)
            (joinable_one_right (.stepWeakenBody (.stepContractBody hb)) (joinable_refl _))
      | commContCont =>
          exact joinable_one_left (.commContCont _ _ _)
            (joinable_one_right
              (.stepContractBody (.stepContractBody (lllStep_rename.1 hb (liftRen 2 (· + 2)))))
              (joinable_refl _))
      | stepContractScrut hs₂ =>
          exact joinable_one_left (.stepContractScrut hs₂)
            (joinable_one_right (.stepContractBody hb) (joinable_refl _))
      | stepContractBody hb₂ =>
          exact joinable_congr (.contractBang s) lllSteps_contractBody (ih hb₂)
    · intro _ _ _ h ih ts₂ h₂
      cases h₂ with
      | head h₂' => exact joinableList_head (ih h₂')
      | tail ht => exact ⟨_ :: _, 1, 1, lllStepsList_single (.tail ht), lllStepsList_single (.head h)⟩
    · intro _ _ _ ht ih ts₂ h₂
      cases h₂ with
      | head h₂' => exact ⟨_ :: _, 1, 1, lllStepsList_single (.head h₂'), lllStepsList_single (.tail ht)⟩
      | tail ht₂ => exact joinableList_tail (ih ht₂)
  exact fun _ _ _ h₁ h₂ => hboth.1 h₁ h₂

/-- **Newman's Lemma (`LLLStep` / `LLLSteps`)**: Strong normalization together with local
confluence yields full confluence (`Confluent LLLSteps`). -/
theorem newman_of_sn (hsn : ∀ t, SN LLLStep t) (hlc : LocalConfluent LLLStep) :
    Confluent LLLSteps := by
  intro x
  induction (hsn x) with
  | intro x _ ih =>
      intro y₁ y₂ m₁ m₂ hm₁ hm₂
      cases hm₁ with
      | refl => exact ⟨y₂, m₂, 0, hm₂, .refl y₂⟩
      | @step _ x₁ _ _ hs₁ hm₁' =>
          cases hm₂ with
          | refl => exact ⟨y₁, 0, _, .refl y₁, .step hs₁ hm₁'⟩
          | @step _ x₂ _ _ hs₂ hm₂' =>
              obtain ⟨u, k₁, k₂, hu₁, hu₂⟩ := hlc x x₁ x₂ hs₁ hs₂
              obtain ⟨v₁, j₁, l₁, hj₁, hl₁⟩ := ih x₁ hs₁ y₁ u _ _ hm₁' hu₁
              obtain ⟨w, p₁, p₂, hp₁, hp₂⟩ := ih x₂ hs₂ v₁ y₂ _ _ (lllSteps_trans hu₂ hl₁) hm₂'
              exact ⟨w, j₁ + p₁, p₂, lllSteps_trans hj₁ hp₁, hp₂⟩

/-- **Church–Rosser / Confluence (`LLLSteps`)**: Multi-step `LLL2` reduction is confluent. -/
theorem lllSteps_confluent : Confluent LLLSteps :=
  newman_of_sn lllStep_strong_normalization lllStep_local_confluent

/-- Any multi-step `LLLSteps` reduction starting from an `LLLStep`-normal form terminates at that
same term. -/
theorem lllSteps_normalForm_steps_eq {t nf : LLLTerm} {n : Nat}
    (hnf : NormalForm LLLStep t) (h : LLLSteps t n nf) : nf = t := by
  cases h with
  | refl => rfl
  | step hs _ => exact absurd hs (hnf _)

/-- **Unique Normal Forms**: If `t` reduces via `LLLSteps` to two `LLLStep`-normal forms `nf₁` and
`nf₂`, then `nf₁ = nf₂`. -/
theorem lllSteps_unique_nf {t nf₁ nf₂ : LLLTerm} {n₁ n₂ : Nat}
    (h₁ : LLLSteps t n₁ nf₁) (hnf₁ : NormalForm LLLStep nf₁)
    (h₂ : LLLSteps t n₂ nf₂) (hnf₂ : NormalForm LLLStep nf₂) : nf₁ = nf₂ := by
  obtain ⟨z, m₁, m₂, hz₁, hz₂⟩ := lllSteps_confluent t nf₁ nf₂ n₁ n₂ h₁ h₂
  rw [← lllSteps_normalForm_steps_eq hnf₁ hz₁, ← lllSteps_normalForm_steps_eq hnf₂ hz₂]

end PNP.LightLinearLogic
