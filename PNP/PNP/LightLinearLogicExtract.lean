/-
Copyright (c) 2026 Josh Lerner. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Josh Lerner
-/
import PNP.LightLinearLogicFPEquivCore

/-!
# Light Linear Logic Output Extraction and CPS Normalizing Decoder

This module implements:
- `extractWordConfigLLL Q : ConfigLLL Q ⊸ §WordLLL`, extracting the output word
  `L.filterMap id ++ R.filterMap id ++ Out.filterMap id` from a three-stack BM configuration.
- `wordParaToAtClean M : §^M WordLLL ⊸ WordLLLAt (M + 2)`, a CPS normal-form word extractor that
  eliminates internal `§`-boxes via `betaParaPara` splicing and returns an `LLLStep`-normal form
  decoding cleanly under `decodeWordLLL`.
-/

namespace PNP.LightLinearLogic

/-! ## Section 1: Reduction and `TagWrap` Helpers -/

private theorem reduces_refl (t : LLLTerm) : ReducesTo t t := ⟨0, .refl t⟩

private theorem reduces_single {t t' : LLLTerm} (h : LLLStep t t') : ReducesTo t t' :=
  ⟨1, .step h (.refl t')⟩

private theorem reduces_trans {a b c : LLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) :
    ReducesTo a c := by
  obtain ⟨k₁, hs₁⟩ := h₁
  obtain ⟨k₂, hs₂⟩ := h₂
  exact ⟨k₁ + k₂, lllSteps_trans hs₁ hs₂⟩

private theorem reduces_cong (C : LLLTerm → LLLTerm)
    (hstep : ∀ {u u'}, LLLStep u u' → LLLStep (C u) (C u'))
    {a b : LLLTerm} (h : ReducesTo a b) : ReducesTo (C a) (C b) := by
  obtain ⟨k, hs⟩ := h
  refine ⟨k, ?_⟩
  induction hs with
  | refl u => exact .refl (C u)
  | step h1 _ ih => exact .step (hstep h1) ih

private theorem reduces_appL {u u' v : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.app u v) (.app u' v) :=
  reduces_cong (·.app v) (fun hs => .stepAppL hs) h

private theorem reduces_appR {u v v' : LLLTerm} (h : ReducesTo v v') :
    ReducesTo (.app u v) (.app u v') :=
  reduces_cong (u.app ·) (fun hs => .stepAppR hs) h

private theorem reduces_app {u u' v v' : LLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.app u v) (.app u' v') :=
  reduces_trans (reduces_appL hu) (reduces_appR hv)

private theorem reduces_tApp {u u' : LLLTerm} {ty : LLLTy} (h : ReducesTo u u') :
    ReducesTo (.tApp u ty) (.tApp u' ty) :=
  reduces_cong (·.tApp ty) (fun hs => .stepTApp hs) h

private theorem reduces_lam {ty : LLLTy} {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.lam ty u) (.lam ty u') :=
  reduces_cong (.lam ty ·) (fun hs => .stepLam hs) h

private theorem reduces_tLam {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.tLam u) (.tLam u') :=
  reduces_cong .tLam (fun hs => .stepTLam hs) h

private theorem reduces_contractBody {s b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.contractBang s b) (.contractBang s b') :=
  reduces_cong (.contractBang s ·) (fun hs => .stepContractBody hs) h

private theorem reduces_paraPromHead {a a' : LLLTerm} {vs₁ vs₂ : List LLLTerm} {b : LLLTerm}
    (h : ReducesTo a a') :
    ReducesTo (.paraProm (vs₁ ++ [a] ++ vs₂) b) (.paraProm (vs₁ ++ [a'] ++ vs₂) b) := by
  have hlist : ∀ {u u' : LLLTerm}, LLLStep u u' →
      LLLStepList (vs₁ ++ [u] ++ vs₂) (vs₁ ++ [u'] ++ vs₂) := by
    intro u u' hu
    induction vs₁ with
    | nil => exact .head hu
    | cons x xs ih => exact .tail ih
  exact reduces_cong (fun x => .paraProm (vs₁ ++ [x] ++ vs₂) b)
    (fun hs => .stepParaPromArgs (hlist hs)) h

private theorem reduces_paraPromBody {args : List LLLTerm} {b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.paraProm args b) (.paraProm args b') :=
  reduces_cong (.paraProm args ·) (fun hs => .stepParaPromBody hs) h

private theorem reduces_rename (ρ : Nat → Nat) {t t' : LLLTerm} (h : ReducesTo t t') :
    ReducesTo (rename ρ t) (rename ρ t') := by
  obtain ⟨k, hs⟩ := h
  refine ⟨k, ?_⟩
  induction hs with
  | refl u => exact .refl (rename ρ u)
  | step h1 _ ih => exact .step (lllStep_rename.1 h1 ρ) ih

private theorem tagWrap_elim {tags : List (Option Bool)} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hw : TagWrap tags t R) :
    ∃ v, ReducesTo t v ∧ R tags v := by
  induction hw with
  | base h => exact ⟨_, reduces_refl _, h⟩
  | step hr _ ih =>
      obtain ⟨v, hv1, hv2⟩ := ih
      exact ⟨v, reduces_trans hr hv1, hv2⟩

private theorem tagWrap_bind_appL {Q R : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {u v : LLLTerm} (hu : TagWrap tags u Q)
    (hk : ∀ u', Q tags u' → TagWrap tags (.app u' v) R) :
    TagWrap tags (.app u v) R := by
  obtain ⟨u', hru, hqu⟩ := tagWrap_elim hu
  exact .step (reduces_appL hru) (hk u' hqu)

private theorem evalParaL_flatten_loc {Q : List (Option Bool) → LLLTerm → Prop} :
    ∀ (a b : Nat) {t : LLLTerm},
      EvalParaL a (fun _ z => closedAt 0 z = true ∧ EvalParaL b Q [] z) [] t →
      EvalParaL (a + b) Q [] t
  | 0, _, _, ht => by
      obtain ⟨z, hrz, _, hz⟩ := tagWrap_elim ht
      simpa [Nat.zero_add] using evalParaL_backClosed _ _ [] _ _ hrz hz
  | a + 1, b, _, ht => by
      rw [Nat.succ_add]
      intro tg' ρ' hρ'
      obtain ⟨v, hcv, hrv, hv⟩ := ht tg' ρ' hρ'
      exact ⟨v, hcv, hrv, evalParaL_flatten_loc a b hv⟩

private theorem hasLLLType_closed_zero {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    closedAt 0 t = true :=
  (hasLLLType_occ_closed.1 ht).2

private theorem hasLLLType_closed_weaken {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) : HasLLLType Γ t A := by
  have hr := rename_closed0 (hasLLLType_closed_zero ht) (· + Γ.length)
  simpa [List.append_nil, hr] using ht.padPrefix Γ

private theorem ctxSplit_none_left_core : ∀ Γ : LinCtx, CtxSplit (Γ.map (fun _ => none)) Γ Γ
  | [] => .nil
  | o :: rest => .cons (match o with | none => .none | some ty => .right ty)
      (ctxSplit_none_left_core rest)

private theorem hasLLLType_closed_app {Γ : LinCtx} {f a : LLLTerm} {A B : LLLTy}
    (hf : HasLLLType [] f (.lolli A B)) (ha : HasLLLType Γ a A) :
    HasLLLType Γ (.app f a) B :=
  .lolliE (ctxSplit_none_left_core Γ) (hasLLLType_closed_weaken hf) ha

private theorem hasLLLType_occCount_le_one {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (x : Nat) : occCount x t ≤ 1 := by
  have h := (hasLLLType_occ_closed.1 ht).1 x
  cases hgx : Γ[x]? with
  | none => rw [hgx] at h; simp [lllSlotWt] at h; omega
  | some opt => cases opt with
    | none => rw [hgx] at h; simp [lllSlotWt] at h; omega
    | some _ => rw [hgx] at h; exact h

private theorem occCount_eq_zero_closed :
    (∀ t {k : Nat}, closedAt k t = true → ∀ {x}, k ≤ x → occCount x t = 0) ∧
    (∀ o {k : Nat}, closedAtOpt k o = true → ∀ {x}, k ≤ x → occCountOpt x o = 0) ∧
    (∀ ts {k : Nat}, closedAtList k ts = true → ∀ {x}, k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y k hk x hkx
    simp only [closedAt, decide_eq_true_eq] at hk
    simp only [occCount, beq_iff_eq]
    split_ifs <;> omega
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 hkx]
  · intro _ _ ih k hk x hkx; exact ih hk (Nat.succ_le_succ hkx)
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 (Nat.add_le_add_right hkx 2)]
  · intro _ _ ih k hk x hkx; exact ih hk hkx
  · intro _ _ ih k hk x hkx; exact ih hk hkx
  · intro _ _ _ _ ih1 ih2 _ _ k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 hkx]
  · intro _ ih k hk x hkx; exact ih hk hkx
  · intro _ _ ih k hk x hkx; exact ih hk hkx
  · intro _ _ ih _ k hk x hkx; exact ih hk hkx
  · intro _ _ ih _ k hk x hkx; exact ih hk hkx
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 hkx]
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hkx, ih2 hk.2 (Nat.add_le_add_right hkx 2)]
  · intro _ _ _ _; rfl
  · intro _ ih k hk x hkx; exact ih hk hkx
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k hk x hkx
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 hk.1 hkx, ih2 hk.2 hkx]

private theorem liftRen_liftRen (k m : Nat) (ρ : Nat → Nat) :
    liftRen k (liftRen m ρ) = liftRen (k + m) ρ := by
  funext x
  simp only [liftRen]
  split_ifs <;> try omega
  rw [show x - k - m = x - (k + m) by omega]
  omega

private theorem occCount_ren_add_zero (m : Nat) (t : LLLTerm) (i : Nat) (hi : i < m) :
    occCount i (rename (· + m) t) = 0 := by
  have aux :
      (∀ (t : LLLTerm) (k : Nat), occCount (k + i) (rename (liftRen k (· + m)) t) = 0) ∧
      (∀ (o : Option LLLTerm) (k : Nat), occCountOpt (k + i) (renameOpt (liftRen k (· + m)) o) = 0) ∧
      (∀ (ts : List LLLTerm) (k : Nat), occCountList (k + i) (renameList (liftRen k (· + m)) ts) = 0) := by
    refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x k
      simp only [rename, occCount, liftRen, beq_iff_eq]
      split_ifs <;> omega
    · intro _; rfl
    · intro _ _ ih1 ih2 k; simp [rename, occCount, ih1 k, ih2 k]
    · intro _ _ ih k
      have h1 := ih (k + 1)
      rw [show k + 1 + i = k + i + 1 by omega] at h1
      simpa [rename, occCount, liftRen_liftRen, Nat.add_comm 1 k] using h1
    · intro _ _ ih1 ih2 k; simp [rename, occCount, ih1 k, ih2 k]
    · intro _ _ ih1 ih2 k; simp [rename, occCount, ih1 k, ih2 k]
    · intro _ _ ih1 ih2 k
      have h2 := ih2 (k + 2)
      rw [show k + 2 + i = k + i + 2 by omega] at h2
      simpa [rename, occCount, ih1 k, liftRen_liftRen, Nat.add_comm 2 k] using h2
    · intro _ _ ih k; exact ih k
    · intro _ _ ih k; exact ih k
    · intro _ _ _ _ ih1 ih2 _ _ k; simp [rename, occCount, ih1 k, ih2 k]
    · intro _ ih k; exact ih k
    · intro _ _ ih k; exact ih k
    · intro _ _ ih _ k; exact ih k
    · intro _ _ ih _ k; exact ih k
    · intro _ _ ih1 ih2 k; simp [rename, occCount, ih1 k, ih2 k]
    · intro _ _ ih1 ih2 k
      have h2 := ih2 (k + 2)
      rw [show k + 2 + i = k + i + 2 by omega] at h2
      simpa [rename, occCount, ih1 k, liftRen_liftRen, Nat.add_comm 2 k] using h2
    · intro _; rfl
    · intro _ ih k; exact ih k
    · intro _; rfl
    · intro _ _ ih1 ih2 k; simp [renameList, occCountList, ih1 k, ih2 k]
  have h0 : liftRen 0 (· + m) = (· + m) := funext fun x => by simp [liftRen]
  simpa [h0, Nat.zero_add] using aux.1 t 0

private theorem tySubst_finLLL_loc (σ : Nat → LLLTy) :
    ∀ n : Nat, tySubst σ (FinLLL n) = FinLLL n
  | 0 => rfl
  | 1 => rfl
  | n + 2 => by simp [FinLLL, tySubst, tySubst_finLLL_loc σ (n + 1)]

private theorem symToNat_lt_loc (s : BinaryMachine.Symbol) : symToNat s < max 1 3 := by
  cases s with
  | none => decide
  | some b => cases b <;> decide

private theorem idLLL_red_loc (A : LLLTy) (x : LLLTerm) : ReducesTo (.app (idLLL A) x) x :=
  reduces_single (LLLStep.betaLolli A (.var 0) x (by simp [occCount]))

private theorem tySubst_wordLLL_loc (σ : Nat → LLLTy) (k : Nat) :
    tySubst σ (WordLLLAt k) = WordLLLAt k := by
  simp [WordLLLAt, tySubst, tySubst_bangIter, tySubst_paraIter, liftTySubst]

private theorem tyRename_wordLLL_loc (ρ : Nat → Nat) (k : Nat) :
    tyRename ρ (WordLLLAt k) = WordLLLAt k := by
  simp [WordLLLAt, tyRename, tyRename_bangIter, tyRename_paraIter, liftTyRen]

private theorem tySubst_contLLL (σ : Nat → LLLTy) (Q : Nat) (A B : LLLTy) :
    tySubst σ (ContLLL Q A B) = ContLLL Q (tySubst σ A) (tySubst σ B) := by
  simp [ContLLL, tySubst, tySubst_finLLL_loc]

private theorem substTop_rename_succ (c t : LLLTerm) :
    substTop c (rename (· + 1) t) = t := by
  rw [substTop, subst_rename_all.1]
  exact (subst_congr_all.1 t fun _ => rfl).trans (subst_id_all.1 t)

private theorem closedAt_mono {t : LLLTerm} {k m : Nat} (hkm : k ≤ m)
    (hk : closedAt k t = true) : closedAt m t = true := by
  have aux :
      (∀ (t : LLLTerm) (k m : Nat), k ≤ m → closedAt k t = true → closedAt m t = true) ∧
      (∀ (o : Option LLLTerm) (k m : Nat), k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
      (∀ (ts : List LLLTerm) (k m : Nat), k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
    refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x k m hkm hx; simp only [closedAt, decide_eq_true_eq] at hx ⊢; omega
    · intro _ _ _ _; rfl
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
    · intro _ _ ih k m hkm h; exact ih (k + 1) (m + 1) (Nat.succ_le_succ hkm) h
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (by omega) h.2⟩
    · intro _ _ ih k m hkm h; exact ih k m hkm h
    · intro _ _ ih k m hkm h; exact ih k m hkm h
    · intro _ _ _ _ ih1 ih2 _ _ k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
    · intro _ ih k m hkm h; exact ih k m hkm h
    · intro _ _ ih k m hkm h; exact ih k m hkm h
    · intro _ _ ih _ k m hkm h; exact ih k m hkm h
    · intro _ _ ih _ k m hkm h; exact ih k m hkm h
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAt, Bool.and_eq_true] at h ⊢
      exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (by omega) h.2⟩
    · intro _ _ _ _; rfl
    · intro _ ih k m hkm h; exact ih k m hkm h
    · intro _ _ _ _; rfl
    · intro _ _ ih1 ih2 k m hkm h
      simp only [closedAtList, Bool.and_eq_true] at h ⊢; exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  exact aux.1 t k m hkm hk

private theorem closedAt_rename_all :
    (∀ (t : LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAt k t = true → (∀ x, x < k → ρ x < m) → closedAt m (rename ρ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtOpt k o = true → (∀ x, x < k → ρ x < m) → closedAtOpt m (renameOpt ρ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtList k ts = true → (∀ x, x < k → ρ x < m) → closedAtList m (renameList ρ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m ρ hx hρ; simp only [rename, closedAt, decide_eq_true_eq] at hx ⊢; exact hρ x hx
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [rename, closedAt, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]
  · intro _ _ ih k m ρ h hρ
    refine ih (k + 1) (m + 1) (liftRen 1 ρ) h fun x hx => ?_
    cases x with
    | zero => simp [liftRen]
    | succ x' =>
        simp only [liftRen, show ¬ x' + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact Nat.succ_lt_succ (hρ x' (Nat.lt_of_succ_lt_succ hx))
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [rename, closedAt, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [rename, closedAt, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [rename, closedAt, Bool.and_eq_true]
    refine ⟨ih1 k m ρ h.1 hρ, ih2 (k + 2) (m + 2) (liftRen 2 ρ) h.2 fun x hx => ?_⟩
    by_cases hlt : x < 2
    · simp [liftRen, hlt]; omega
    · simp only [liftRen, hlt, ↓reduceIte]; have := hρ (x - 2) (by omega); omega
  · intro _ _ ih k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ ih k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ _ _ ih1 ih2 _ _ k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [rename, closedAt, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]
  · intro _ ih k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ ih k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ ih _ k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ ih _ k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [rename, closedAt, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [rename, closedAt, Bool.and_eq_true]
    refine ⟨ih1 k m ρ h.1 hρ, ih2 (k + 2) (m + 2) (liftRen 2 ρ) h.2 fun x hx => ?_⟩
    by_cases hlt : x < 2
    · simp [liftRen, hlt]; omega
    · simp only [liftRen, hlt, ↓reduceIte]; have := hρ (x - 2) (by omega); omega
  · intro _ _ _ _ _; rfl
  · intro _ ih k m ρ h hρ; exact ih k m ρ h hρ
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m ρ h hρ
    simp only [closedAtList, Bool.and_eq_true] at h
    simp [renameList, closedAtList, ih1 k m ρ h.1 hρ, ih2 k m ρ h.2 hρ]

private theorem closedAt_subst_all :
    (∀ (t : LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAt m (subst σ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAtOpt m (substOpt σ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → closedAt m (σ x) = true) →
        closedAtList m (substList σ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m σ hx hσ; simp only [closedAt, decide_eq_true_eq] at hx; exact hσ x hx
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  · intro _ _ ih k m σ h hσ
    refine ih (k + 1) (m + 1) (liftSubst 1 σ) h fun x hx => ?_
    cases x with
    | zero => simp [liftSubst, closedAt]
    | succ x' =>
        simp only [liftSubst, show ¬ x' + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
        exact closedAt_rename_all.1 (σ x') m (m + 1) (· + 1)
          (hσ x' (Nat.lt_of_succ_lt_succ hx)) (fun y hy => by omega)
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [subst, closedAt, Bool.and_eq_true]
    refine ⟨ih1 k m σ h.1 hσ, ih2 (k + 2) (m + 2) (liftSubst 2 σ) h.2 fun x hx => ?_⟩
    by_cases hlt : x < 2
    · simp [liftSubst, hlt, closedAt]; omega
    · simp only [liftSubst, hlt, ↓reduceIte]
      exact closedAt_rename_all.1 (σ (x - 2)) m (m + 2) (· + 2)
        (hσ (x - 2) (by omega)) (fun y hy => by omega)
  · intro _ _ ih k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ ih k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ _ _ ih1 ih2 _ _ k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  · intro _ ih k m σ h hσ
    simp only [subst, closedAt]
    exact ih k m (tyShiftTerm ∘ σ) h fun x hx => by
      simpa [tyShiftTerm] using (closedAt_tySubstTerm_all.1 (σ x) m _).trans (hσ x hx)
  · intro _ _ ih k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ ih _ k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ ih _ k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAt, Bool.and_eq_true] at h
    simp only [subst, closedAt, Bool.and_eq_true]
    refine ⟨ih1 k m σ h.1 hσ, ih2 (k + 2) (m + 2) (liftSubst 2 σ) h.2 fun x hx => ?_⟩
    by_cases hlt : x < 2
    · simp [liftSubst, hlt, closedAt]; omega
    · simp only [liftSubst, hlt, ↓reduceIte]
      exact closedAt_rename_all.1 (σ (x - 2)) m (m + 2) (· + 2)
        (hσ (x - 2) (by omega)) (fun y hy => by omega)
  · intro _ _ _ _ _; rfl
  · intro _ ih k m σ h hσ; exact ih k m σ h hσ
  · intro _ _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m σ h hσ
    simp only [closedAtList, Bool.and_eq_true] at h
    simp [substList, closedAtList, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]

private theorem lllStep_preserves_closed :
    (∀ {t t' : LLLTerm}, LLLStep t t' → ∀ k, closedAt k t = true → closedAt k t' = true) ∧
    (∀ {ts ts' : List LLLTerm}, LLLStepList ts ts' → ∀ k, closedAtList k ts = true → closedAtList k ts' = true) := by
  refine LLLStep.inductWithList
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro b k h; simp only [closedAt, Bool.true_and] at h; exact h
  · intro _ b a _ k h
    simp only [closedAt, Bool.and_eq_true] at h
    exact closedAt_subst_all.1 b (k + 1) k _ h.1 fun x hx => by
      cases x with
      | zero => exact h.2
      | succ x' => simp [closedAt]; omega
  · intro a b u _ _ k h
    simp only [closedAt, Bool.and_eq_true] at h
    exact closedAt_subst_all.1 u (k + 2) k _ h.2 fun x hx => by
      rcases x with _ | _ | x'
      · exact h.1.1
      · exact h.1.2
      · simp [closedAt]; omega
  · intro env ty v u₁ u₂ _ _ hc1 k h
    simp only [closedAt, Bool.and_eq_true] at h
    exact closedAt_subst_all.1 u₁ (env.length + 1) k _ hc1 fun x hx => by
      simp only [List.length_cons, hx, ↓reduceDIte]
      cases x with
      | zero => exact h.2
      | succ x' =>
          have hmem : env[x']'(Nat.lt_of_succ_lt_succ hx) ∈ env := List.getElem_mem _
          have aux : ∀ ts, closedAtList k ts = true → ∀ y ∈ ts, closedAt k y = true := fun ts hts y hy => by
            induction ts with
            | nil => cases hy
            | cons a ts ih =>
                simp only [closedAtList, Bool.and_eq_true] at hts
                rcases List.mem_cons.1 hy with rfl | hy'
                · exact hts.1
                · exact ih hts.2 hy'
          exact aux env h.1 _ hmem
  · intro env ty v u₁ u₂ _ _ hc2 k h
    simp only [closedAt, Bool.and_eq_true] at h
    exact closedAt_subst_all.1 u₂ (env.length + 1) k _ hc2 fun x hx => by
      simp only [List.length_cons, hx, ↓reduceDIte]
      cases x with
      | zero => exact h.2
      | succ x' =>
          have hmem : env[x']'(Nat.lt_of_succ_lt_succ hx) ∈ env := List.getElem_mem _
          have aux : ∀ ts, closedAtList k ts = true → ∀ y ∈ ts, closedAt k y = true := fun ts hts y hy => by
            induction ts with
            | nil => cases hy
            | cons a ts ih =>
                simp only [closedAtList, Bool.and_eq_true] at hts
                rcases List.mem_cons.1 hy with rfl | hy'
                · exact hts.1
                · exact ih hts.2 hy'
          exact aux env h.1 _ hmem
  · intro b ty k h; simpa [tySubstTermTop, closedAt, closedAt_tySubstTerm_all.1] using h
  · intro _ u k h; simp only [closedAt, Bool.and_eq_true] at h; exact h.2
  · intro s _ u k h; simpa [closedAt, closedAtOpt] using h
  · intro b₀ u _ _ hc0 k h
    simp only [closedAt, Bool.and_eq_true] at h
    exact closedAt_subst_all.1 u (k + 2) k _ h.2 fun x hx => by
      rcases x with _ | _ | x'
      · simp [closedAt, closedAtOpt]
      · simp [closedAt, closedAtOpt]
      · simp [closedAt]; omega
  · intro s b₀ u _ _ _ _ k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    refine ⟨h.1, closedAt_subst_all.1 u (k + 2) (k + 2) _ h.2 fun x hx => ?_⟩
    rcases x with _ | _ | x'
    · simp [closedAt, closedAtOpt]
    · simp [closedAt, closedAtOpt]
    · simp [closedAt]; omega
  · intro _ _ _ _ _ _ _; rfl
  · intro s _ _ _ _ _ _ k h; exact h
  · intro vs₁ vs₂ b₀ _ _ _ k h
    simp only [closedAt, closedAtList_append, closedAtList, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.2⟩
  · intro vs₁ vs₂ s b₀ _ _ _ _ k h
    simp only [closedAt, closedAtList_append, closedAtList, closedAtOpt, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2⟩, h.2⟩
  · intro vs₁ vs₂ innerArgs b₀ _ _ _ _ k h
    simp only [closedAt, closedAtList_append, closedAtList, Bool.and_eq_true] at h ⊢
    exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩
  · intro s a b k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  · intro s a b k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.1.2, closedAt_rename_all.1 b k (k + 2) (· + 2) h.2 fun _ hx => by omega⟩
  · intro s f a k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  · intro s f a k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.1.2, closedAt_rename_all.1 a k (k + 2) (· + 2) h.2 fun _ hx => by omega⟩
  · intro s p b k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  · intro s p b k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.1.2, closedAt_rename_all.1 b (k + 2) (k + 4) (liftRen 2 (· + 2)) h.2 fun x hx => by
      simp only [liftRen]; split_ifs <;> omega⟩
  · intro env s scrut u₁ u₂ k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.2.1, ⟨h.1, h.2.2⟩⟩
  · intro env s scrut u₁ u₂ k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.2.1, closedAt_rename_all.2.2 env k (k + 2) (· + 2) h.1 (fun _ hx => by omega), h.2.2⟩
  · intro s f ty k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact h
  · intro s f ty k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact h
  · intro s s₁ u k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  · intro s s₁ u k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.1.2, closedAt_rename_all.1 u k (k + 2) (· + 2) h.2 fun _ hx => by omega⟩
  · intro s s₁ u k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1.1, ⟨h.1.2, h.2⟩⟩
  · intro s s₁ u k h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨h.1.1, h.1.2, closedAt_rename_all.1 u (k + 2) (k + 4) (liftRen 2 (· + 2)) h.2 fun x hx => by
      simp only [liftRen]; split_ifs <;> omega⟩
  · intro _ _ _ hs ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hb ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩
  · intro _ _ _ hb ih k h; exact ih (k + 1) h
  · intro _ _ _ hf ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ ha ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩
  · intro _ _ _ ha ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hb ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩
  · intro _ _ _ hs ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hb ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih (k + 2) h.2⟩
  · intro _ _ _ hv ih k h; exact ih k h
  · intro _ _ _ hv ih k h; exact ih k h
  · intro _ _ _ _ _ _ ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ _ _ _ ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩
  · intro _ _ _ _ _ _ _ k h; exact h
  · intro _ _ _ _ _ _ _ k h; exact h
  · intro _ _ _ ih k h; exact ih k h
  · intro _ _ _ hf ih k h; exact ih k h
  · intro _ _ _ hs ih k h; exact ih k h
  · intro _ _ _ _ _ k h; exact h
  · intro _ _ _ _ ih k h; exact ih k h
  · intro _ _ _ _ _ k h; exact h
  · intro _ _ _ hs ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hb ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩
  · intro _ _ _ hs ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hb ih k h; simp only [closedAt, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih (k + 2) h.2⟩
  · intro _ _ _ hs ih k h; simp only [closedAtList, Bool.and_eq_true] at h ⊢; exact ⟨ih k h.1, h.2⟩
  · intro _ _ _ hts ih k h; simp only [closedAtList, Bool.and_eq_true] at h ⊢; exact ⟨h.1, ih k h.2⟩

private theorem reduces_preserves_closed0 {t t' : LLLTerm}
    (hc : closedAt 0 t = true) (hr : ReducesTo t t') : closedAt 0 t' = true := by
  obtain ⟨k, hs⟩ := hr
  induction hs with
  | refl => exact hc
  | step hst _ ih => exact ih (lllStep_preserves_closed.1 hst 0 hc)


/-! ## Section 2: Extracting `§WordLLL` from `ConfigLLL Q` -/

/-- Pure word extraction from a 3-stack configuration state: concatenates all `some b` bits across
`(L, R, Out)`. -/
def extractConfigBits (st : ConfigState) : LLLWord :=
  st.2.1.filterMap id ++ st.2.2.2.1.filterMap id ++ st.2.2.2.2.filterMap id

/-- Closed `LLL2` term `consBitCellLLL : StepFnTyLLL WordLLL` dispatching on a cell symbol to
prepend `some b` bits onto a `WordLLL` accumulator. -/
def consBitCellLLL : LLLTerm :=
  finCaseClosedLLL 3 fun i =>
    if i = 0 then idLLL WordLLL else if i = 1 then consBitLLL false else consBitLLL true

/-- `consBitCellLLL` has closed type `StepFnTyLLL WordLLL`. -/
theorem consBitCellLLL_hasType : HasLLLType [] consBitCellLLL (StepFnTyLLL WordLLL) :=
  finCaseClosedLLL_hasType 3 (.lolli WordLLL WordLLL) _ fun i _ => by
    split_ifs
    · exact idLLL_hasType WordLLL
    · exact consBitLLL_hasType false
    · exact consBitLLL_hasType true

private theorem consBitCellLLL_red (s : BinaryMachine.Symbol) {sTerm wAcc : LLLTerm}
    {u : LLLWord} (hs : ReducesTo sTerm (symValLLL s))
    (hcw : closedAt 0 wAcc = true) (hw : RepresentsWordLLL u [] wAcc) :
    ∃ v, ReducesTo (.app (.app consBitCellLLL sTerm) wAcc) v ∧
      closedAt 0 v = true ∧ RepresentsWordLLL (s.toList ++ u) [] v := by
  have ht := fun i (_ : i < max 1 3) =>
    show HasLLLType [] (if i = 0 then idLLL WordLLL else if i = 1 then consBitLLL false
      else consBitLLL true) (.lolli WordLLL WordLLL) by
      split_ifs
      · exact idLLL_hasType WordLLL
      · exact consBitLLL_hasType false
      · exact consBitLLL_hasType true
  have hr1 : ReducesTo (.app consBitCellLLL sTerm)
      (if symToNat s = 0 then idLLL WordLLL else if symToNat s = 1 then consBitLLL false
        else consBitLLL true) :=
    reduces_trans (reduces_appR hs)
      (finCaseClosedLLL_red 3 (symToNat s) (.lolli WordLLL WordLLL) _ (symToNat_lt_loc s) ht)
  cases s with
  | none =>
      refine ⟨wAcc, reduces_trans (reduces_appL hr1) (idLLL_red_loc WordLLL wAcc), hcw, ?_⟩
      simpa using hw
  | some b =>
      cases b with
      | false =>
          refine ⟨.app (consBitLLL false) wAcc, reduces_appL hr1, ?_, consBitLLL_spec false hcw hw⟩
          simp [closedAt, hasLLLType_closed_zero (consBitLLL_hasType false), hcw]
      | true =>
          refine ⟨.app (consBitLLL true) wAcc, reduces_appL hr1, ?_, consBitLLL_spec true hcw hw⟩
          simp [closedAt, hasLLLType_closed_zero (consBitLLL_hasType true), hcw]

/-- Closed `LLL2` continuation `extractContLLL Q : ContLLL Q WordLLL WordLLL` evaluating
`tL (tR (tO (encodeWordLLL [])))` while discarding head symbol and control state. -/
def extractContLLL (Q : Nat) : LLLTerm :=
  let W := LLLTy.lolli WordLLL WordLLL
  wrapLams [W, W, W, SymLLL, FinLLL Q]
    (.app (.app (discardFinLLL Q WordLLL) (.var 0))
      (.app (.app (discardFinLLL 3 WordLLL) (.var 1))
        (.app (.var 4) (.app (.var 3) (.app (.var 2) (encodeWordLLL []))))))

/-- `extractContLLL Q` has closed type `ContLLL Q WordLLL WordLLL`. -/
theorem extractContLLL_hasType (Q : Nat) :
    HasLLLType [] (extractContLLL Q) (ContLLL Q WordLLL WordLLL) := by
  let W := LLLTy.lolli WordLLL WordLLL
  let Γ5 : LinCtx := [some (FinLLL Q), some SymLLL, some W, some W, some W]
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
  change HasLLLType Γ5 _ WordLLL
  have h2 : HasLLLType [none, none, some W, none, none]
      (.app (.var 2) (encodeWordLLL [])) WordLLL :=
    .lolliE (.cons .none (.cons .none (.cons (.left _) (.cons .none (.cons .none .nil)))))
      (.var rfl) (hasLLLType_closed_weaken (encodeWordLLL_hasType []))
  have h32 : HasLLLType [none, none, some W, some W, none]
      (.app (.var 3) (.app (.var 2) (encodeWordLLL []))) WordLLL :=
    .lolliE (.cons .none (.cons .none (.cons (.right _) (.cons (.left _) (.cons .none .nil)))))
      (.var rfl) h2
  have h432 : HasLLLType [none, none, some W, some W, some W]
      (.app (.var 4) (.app (.var 3) (.app (.var 2) (encodeWordLLL [])))) WordLLL :=
    .lolliE (.cons .none (.cons .none (.cons (.right _) (.cons (.right _) (.cons (.left _) .nil)))))
      (.var rfl) h32
  have hd3 : HasLLLType [none, some SymLLL, some W, some W, some W]
      (.app (.app (discardFinLLL 3 WordLLL) (.var 1))
        (.app (.var 4) (.app (.var 3) (.app (.var 2) (encodeWordLLL []))))) WordLLL :=
    .lolliE (.cons .none (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons (.right _) .nil)))))
      (hasLLLType_closed_app (discardFinLLL_hasType 3 WordLLL) (.var rfl)) h432
  exact .lolliE (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons (.right _) (.cons (.right _) .nil)))))
    (hasLLLType_closed_app (discardFinLLL_hasType Q WordLLL) (.var rfl)) hd3

/-- Closed `LLL2` term `extractWordConfigLLL Q : ConfigLLL Q ⊸ §WordLLL` extracting the
concatenated bit word from a 3-stack configuration. -/
def extractWordConfigLLL (Q : Nat) : LLLTerm :=
  .lam (ConfigLLL Q)
    (.app (.app (.tApp (.tApp (.var 0) WordLLL) WordLLL) (.lightProm none consBitCellLLL))
      (.paraProm [] (extractContLLL Q)))

/-- `extractWordConfigLLL Q` has closed type `ConfigLLL Q ⊸ §WordLLL`. -/
theorem extractWordConfigLLL_hasType (Q : Nat) :
    HasLLLType [] (extractWordConfigLLL Q) (.lolli (ConfigLLL Q) (.para WordLLL)) := by
  refine .lolliI ?_
  have h1 : HasLLLType [some (ConfigLLL Q)]
      (.tApp (.tApp (.var 0) WordLLL) WordLLL)
      (.lolli (.bang (StepFnTyLLL WordLLL)) (.lolli (.para (ContLLL Q WordLLL WordLLL)) (.para WordLLL))) := by
    have ha := HasLLLType.forallE (B := WordLLL) (@HasLLLType.var [some (ConfigLLL Q)] 0 (ConfigLLL Q) rfl)
    have hta : tySubstTop (.forallTy (.lolli (.bang (StepFnTyLLL (.tvar 1)))
          (.lolli (.para (ContLLL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0))))) WordLLL =
        .forallTy (.lolli (.bang (StepFnTyLLL WordLLL))
          (.lolli (.para (ContLLL Q WordLLL (.tvar 0))) (.para (.tvar 0)))) := by
      simp [tySubstTop, tySubst, liftTySubst, tyShift, StepFnTyLLL, tySubst_contLLL,
        tySubst_finLLL_loc, tyRename_wordLLL_loc]
    have hb := HasLLLType.forallE (B := WordLLL) (hta ▸ ha)
    have htb : tySubstTop (.lolli (.bang (StepFnTyLLL WordLLL))
          (.lolli (.para (ContLLL Q WordLLL (.tvar 0))) (.para (.tvar 0)))) WordLLL =
        .lolli (.bang (StepFnTyLLL WordLLL)) (.lolli (.para (ContLLL Q WordLLL WordLLL)) (.para WordLLL)) := by
      simp [tySubstTop, tySubst, StepFnTyLLL, tySubst_contLLL, tySubst_finLLL_loc, tySubst_wordLLL_loc]
    exact htb ▸ hb
  have h2 : HasLLLType [some (ConfigLLL Q)]
      (.app (.tApp (.tApp (.var 0) WordLLL) WordLLL) (.lightProm none consBitCellLLL))
      (.lolli (.para (ContLLL Q WordLLL WordLLL)) (.para WordLLL)) :=
    .lolliE (.cons (.left _) .nil) h1 (.lightProm0 consBitCellLLL_hasType)
  exact .lolliE (.cons (.left _) .nil) h2
    (.paraProm (Bs := []) .nil (extractContLLL_hasType Q))

private theorem discardFinLLL_red_loc (n i : Nat) (hi : i < max 1 n) (A : LLLTy) (x : LLLTerm) :
    ReducesTo (.app (.app (discardFinLLL n A) (finValLLL n i)) x) x :=
  reduces_trans (reduces_appL (finCaseClosedLLL_red n i (.lolli A A) (fun _ => idLLL A) hi
    (fun _ _ => idLLL_hasType A))) (idLLL_red_loc A x)

private theorem app5_wrapLams5 (tys : List LLLTy) (hl : tys.length = 5) (b a0 a1 a2 a3 a4 : LLLTerm)
    (ho : ∀ i < 5, occCount i b ≤ 1) :
    ReducesTo (.app (.app (.app (.app (.app (wrapLams tys b) a0) a1) a2) a3) a4)
      (substPrefix [a4, a3, a2, a1, a0] b) := by
  have hr := appArgs_wrapLams_red [a0, a1, a2, a3, a4] tys b (by simp [hl]) ho
  exact hr

/-- Semantic preservation of `extractWordConfigLLL Q`. -/
theorem extractWordConfigLLL_spec {Q : Nat} {st : ConfigState} {cfg : LLLTerm}
    (_hcc : closedAt 0 cfg = true) (hcfg : RepresentsConfigLLL Q st [] cfg) :
    RepresentsWordPara 1 (extractConfigBits st) (.app (extractWordConfigLLL Q) cfg) := by
  have hec_cl := hasLLLType_closed_zero (extractWordConfigLLL_hasType Q)
  have hb : ReducesTo (.app (extractWordConfigLLL Q) cfg)
      (.app (.app (.tApp (.tApp cfg WordLLL) WordLLL) (.lightProm none consBitCellLLL))
        (.paraProm [] (extractContLLL Q))) := by
    cases extractWordConfigLLL_hasType Q with | lolliI h0 =>
    have hocc := hasLLLType_occCount_le_one h0 0
    have hsub : substTop cfg (match extractWordConfigLLL Q with | .lam _ b => b | _ => .unitVal) =
        .app (.app (.tApp (.tApp cfg WordLLL) WordLLL) (.lightProm none consBitCellLLL))
          (.paraProm [] (extractContLLL Q)) := by
      simp [extractWordConfigLLL, substTop, subst, substOpt, substList]
    exact hsub ▸ reduces_single (LLLStep.betaLolli (ConfigLLL Q) _ cfg hocc)
  let P_cell : List (Option Bool) → LLLTerm → Prop := fun _ f => f = consBitCellLLL
  have hP_inv : TagRenInv P_cell := fun _ _ ρ f _ hf => by
    subst hf; exact rename_closed0 (hasLLLType_closed_zero consBitCellLLL_hasType) ρ
  let Res_w : List (Option Bool) → LLLTerm → Prop :=
    fun _ y => closedAt 0 y = true ∧ RepresentsWordLLL (extractConfigBits st) [] y
  have hRes_inv : TagRenInv Res_w := fun _ _ ρ y _ ⟨hcy, hy⟩ => by
    rw [rename_closed0 hcy ρ]; exact ⟨hcy, hy⟩
  let W_inv : List BinaryMachine.Symbol → List (Option Bool) → LLLTerm → Prop :=
    fun xs _ u => closedAt 0 u = true ∧ RepresentsWordLLL (xs.filterMap id) [] u
  have hW_inv : ∀ xs, TagRenInv (W_inv xs) := fun xs _ _ ρ u _ ⟨hcu, hu⟩ => by
    rw [rename_closed0 hcu ρ]; exact ⟨hcu, hu⟩
  have hW_step : ∀ xs tg f s y, P_cell tg f → TagWrap tg y (W_inv xs) →
      TagWrap tg (.app (.app f (symValLLL s)) y) (W_inv (s :: xs)) := by
    intro xs tg f s y hf hy
    subst hf
    obtain ⟨y', hry, hcy', hy'⟩ := tagWrap_elim hy
    obtain ⟨v, hrv, hcv, hv⟩ := consBitCellLLL_red s (reduces_refl _) hcy' hy'
    have hfilt : s.toList ++ xs.filterMap id = (s :: xs).filterMap id := by
      cases s <;> simp [Option.toList, List.filterMap]
    refine .step (reduces_trans (reduces_appR hry) hrv) (.base ⟨hcv, ?_⟩)
    rwa [← hfilt]
  have hec_cl2 := hasLLLType_closed_zero (extractContLLL_hasType Q)
  have hks : TagWrap [] (.paraProm [] (extractContLLL Q)) (EvalParaL 1 fun tg' k' =>
      closedAt 0 k' = true ∧ ∀ tg'' ρ'', TagRen tg' tg'' ρ'' → ∀ tL tR tO,
        RepresentsStackLLL P_cell st.2.1 tg'' tL →
        RepresentsStackLLL P_cell st.2.2.2.1 tg'' tR →
        RepresentsStackLLL P_cell st.2.2.2.2 tg'' tO →
        TagWrap tg'' (.app (.app (.app (.app (.app k' tL) tR) tO)
          (symValLLL st.2.2.1)) (finValLLL Q st.1)) Res_w) := by
    refine .base fun _ _ _ => ⟨extractContLLL Q, hec_cl2, by simp [rename, renameList]; exact reduces_refl _, ?_⟩
    refine .base ⟨hec_cl2, fun tg'' ρ'' _ tL tR tO htL htR htO => ?_⟩
    let W := LLLTy.lolli WordLLL WordLLL
    have ho : ∀ i < 5, occCount i
        (.app (.app (discardFinLLL Q WordLLL) (.var 0))
          (.app (.app (discardFinLLL 3 WordLLL) (.var 1))
            (.app (.var 4) (.app (.var 3) (.app (.var 2) (encodeWordLLL [])))))) ≤ 1 := by
      intro i hi
      simp [occCount, occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (discardFinLLL_hasType Q WordLLL))
          (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (discardFinLLL_hasType 3 WordLLL))
          (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (encodeWordLLL_hasType [])) (Nat.zero_le _)]
      split_ifs <;> omega
    have hred_k := app5_wrapLams5 [W, W, W, SymLLL, FinLLL Q] rfl
      (.app (.app (discardFinLLL Q WordLLL) (.var 0))
        (.app (.app (discardFinLLL 3 WordLLL) (.var 1))
          (.app (.var 4) (.app (.var 3) (.app (.var 2) (encodeWordLLL []))))))
      tL tR tO (symValLLL st.2.2.1) (finValLLL Q st.1) ho
    simp only [substPrefix, subst, subst_closed0 (hasLLLType_closed_zero (discardFinLLL_hasType Q WordLLL)),
      subst_closed0 (hasLLLType_closed_zero (discardFinLLL_hasType 3 WordLLL)),
      subst_closed0 (hasLLLType_closed_zero (encodeWordLLL_hasType []))] at hred_k
    change ReducesTo (.app (.app (.app (.app (.app (extractContLLL Q) tL) tR) tO)
        (symValLLL st.2.2.1)) (finValLLL Q st.1))
      (.app (.app (discardFinLLL Q WordLLL) (finValLLL Q st.1))
        (.app (.app (discardFinLLL 3 WordLLL) (symValLLL st.2.2.1))
          (.app tL (.app tR (.app tO (encodeWordLLL [])))))) at hred_k
    have hred_d1 := discardFinLLL_red_loc Q st.1 hcfg.1 WordLLL
      (.app (.app (discardFinLLL 3 WordLLL) (symValLLL st.2.2.1))
        (.app tL (.app tR (.app tO (encodeWordLLL [])))))
    have hred_d2 := discardFinLLL_red_loc 3 (symToNat st.2.2.1) (by have := symToNat_lt_loc st.2.2.1; omega)
      WordLLL (.app tL (.app tR (.app tO (encodeWordLLL []))))
    have hbase0 : TagWrap tg'' (encodeWordLLL []) (W_inv []) :=
      .base ⟨hasLLLType_closed_zero (encodeWordLLL_hasType []), encodeWordLLL_spec []⟩
    have h_o := htO W_inv hW_inv hW_step tg'' (fun i => i) (encodeWordLLL []) (fun _ => rfl) hbase0
    simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at h_o
    have hr_step : ∀ (xs₁ xs₂ : List BinaryMachine.Symbol) (tg : List (Option Bool)) (stk u : LLLTerm),
        RepresentsStackLLL P_cell xs₁ tg stk → TagWrap tg u (W_inv xs₂) →
        TagWrap tg (.app stk u) (W_inv (xs₁ ++ xs₂)) := by
      intro xs₁ xs₂ tg stk u hstk hu
      have hw := hstk (fun zs => W_inv (zs ++ xs₂)) (fun zs => hW_inv (zs ++ xs₂))
        (fun zs tg0 f s y hf hy => by simpa [List.cons_append] using hW_step (zs ++ xs₂) tg0 f s y hf hy)
        tg (fun i => i) u (fun _ => rfl) hu
      simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hw
    have h_ro := hr_step st.2.2.2.1 st.2.2.2.2 tg'' tR (.app tO (encodeWordLLL [])) htR h_o
    have h_lro := hr_step st.2.1 (st.2.2.2.1 ++ st.2.2.2.2) tg'' tL
      (.app tR (.app tO (encodeWordLLL []))) htL h_ro
    have h_lro' : TagWrap tg'' (.app tL (.app tR (.app tO (encodeWordLLL [])))) Res_w := by
      simpa [Res_w, W_inv, extractConfigBits, List.filterMap_append, List.append_assoc] using h_lro
    exact .step (reduces_trans hred_k (reduces_trans hred_d1 hred_d2)) h_lro'
  have hc_cbc := hasLLLType_closed_zero consBitCellLLL_hasType
  have hcfg_use := hcfg.2 WordLLL WordLLL P_cell Res_w hP_inv hRes_inv (tgk := []) (ρ := fun i => i)
    (fun _ => rfl) hc_cbc (fun _ => rfl) hks
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hcfg_use
  have htw := tagWrap_elim hcfg_use
  obtain ⟨v, hrv, hv⟩ := htw
  exact evalParaL_backClosed 1 _ [] _ _ (reduces_trans hb hrv) hv

/-- Lift `extractWordConfigLLL Q` across `d` paragraph boxes. -/
theorem extractWordConfigPara_eval {Q d : Nat} {st : ConfigState} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsConfigPara d Q st t) :
    RepresentsWordPara (d + 1) (extractConfigBits st)
      (.app (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) d) t) := by
  have hP : TagRenInv (fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q st [] y) :=
    fun _ _ ρ y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ]; exact ⟨hcy, hy⟩
  have hQ : TagRenInv (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL (extractConfigBits st) [] u) :=
    fun _ _ ρ u _ ⟨hcu, hu⟩ => by rw [rename_closed0 hcu ρ]; exact ⟨hcu, hu⟩
  have hl := liftParaFun_eval (extractWordConfigLLL_hasType Q) hP
    (Q := fun _ u => closedAt 0 u = true ∧
      EvalParaL 1 (fun _ y => closedAt 0 y = true ∧ RepresentsWordLLL (extractConfigBits st) [] y) [] u)
    (fun tg x _ hx => by
      obtain ⟨x', hr, hcx', hx'⟩ := tagWrap_elim hx
      have hec := hasLLLType_closed_zero (extractWordConfigLLL_hasType Q)
      exact .step (reduces_appR hr) (.base ⟨by simp [closedAt, hec, hcx'],
        extractWordConfigLLL_spec hcx' hx'⟩))
    d [] t hct ht
  exact evalParaL_flatten_loc d 1 hl


/-! ## Section 3: CPS Clean Extraction (`wordParaToAtClean`) & `NormalForm` Decoder -/

/-- Continuation result type `KOutTy X := !F ⊸ !F ⊸ §F ⊸ §F` (`F := X ⊸ X`). -/
def KOutTy (X : LLLTy) : LLLTy :=
  let F := LLLTy.lolli X X
  .lolli (.bang F) (.lolli (.bang F) (.lolli (.para F) (.para F)))

/-- CPS output accumulator type `GammaOutTy X := KOutTy X ⊸ §(X ⊸ X)`. -/
def GammaOutTy (X : LLLTy) : LLLTy :=
  .lolli (KOutTy X) (.para (.lolli X X))

/-- Flat chain application `chainApps base m := .app (.var base) (.app (.var (base+1)) ... (.var 0))`. -/
def chainApps (base : Nat) : Nat → LLLTerm
  | 0 => .var 0
  | m + 1 => .app (.var base) (chainApps (base + 1) m)

/-- Closed `LLL2` term `initEmitCPSFn X : !F ⊸ !F ⊸ GammaOutTy X` supplying the empty chain
`§(id X)` to the CPS continuation. -/
def initEmitCPSFn (X : LLLTy) : LLLTerm :=
  let F := LLLTy.lolli X X
  .lam (.bang F) (.lam (.bang F) (.lam (KOutTy X)
    (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0))))))

/-- `initEmitCPSFn X` has closed type `!F ⊸ !F ⊸ GammaOutTy X`. -/
theorem initEmitCPSFn_hasType (X : LLLTy) :
    HasLLLType [] (initEmitCPSFn X) (.lolli (.bang (.lolli X X)) (.lolli (.bang (.lolli X X)) (GammaOutTy X))) := by
  let F := LLLTy.lolli X X
  refine .lolliI (.lolliI (.lolliI ?_))
  have h1 : HasLLLType [some (KOutTy X), none, some (.bang F)] (.app (.var 0) (.var 2))
      (.lolli (.bang F) (.lolli (.para F) (.para F))) :=
    .lolliE (.cons (.left _) (.cons .none (.cons (.right _) .nil))) (.var rfl) (.var rfl)
  have h2 : HasLLLType [some (KOutTy X), some (.bang F), some (.bang F)]
      (.app (.app (.var 0) (.var 2)) (.var 1)) (.lolli (.para F) (.para F)) :=
    .lolliE (.cons (.left _) (.cons (.right _) (.cons (.left _) .nil))) h1 (.var rfl)
  have hid : HasLLLType [] (.paraProm [] (.lam X (.var 0))) (.para F) :=
    .paraProm (Bs := []) .nil (.lolliI (.var rfl))
  exact .lolliE (.cons (.left _) (.cons (.left _) (.cons (.left _) .nil))) h2
    (hasLLLType_closed_weaken hid)

/-- Closed `LLL2` term `projEmitBit X : GammaOutTy X ⊸ §(X ⊸ X)` projecting the flat chain
by weakening the two `!F` handles around `acc`. -/
def projEmitBit (X : LLLTy) : LLLTerm :=
  let F := LLLTy.lolli X X
  .lam (GammaOutTy X) (.app (.var 0)
    (.lam (.bang F) (.lam (.bang F) (.lam (.para F)
      (.weakenBang (.var 2) (.weakenBang (.var 1) (.var 0)))))))

/-- `projEmitBit X` has closed type `GammaOutTy X ⊸ §(X ⊸ X)`. -/
theorem projEmitBit_hasType (X : LLLTy) :
    HasLLLType [] (projEmitBit X) (.lolli (GammaOutTy X) (.para (.lolli X X))) := by
  let F := LLLTy.lolli X X
  refine .lolliI (.lolliE (.cons (.left _) .nil) (.var rfl) ?_)
  refine .lolliI (.lolliI (.lolliI ?_))
  exact .weaken (.cons (.right _) (.cons (.right _) (.cons (.left _) (.cons .none .nil)))) (.var rfl)
    (.weaken (.cons (.right _) (.cons (.left _) (.cons .none (.cons .none .nil)))) (.var rfl) (.var rfl))

/-- CPS step continuation transformer `kStepEmit b X k : KOutTy X` contracting `!u_b` and splicing
one copy into the flat `.paraProm` chain before invoking `k`. -/
def kStepEmit (b : Bool) (X : LLLTy) (k : LLLTerm) : LLLTerm :=
  let F := LLLTy.lolli X X
  let body := if b then
    .contractBang (.var 1)
      (.app (.app (.app (rename (· + 5) k) (.var 4)) (.var 0))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  else
    .contractBang (.var 2)
      (.app (.app (.app (rename (· + 5) k) (.var 0)) (.var 3))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  .lam (.bang F) (.lam (.bang F) (.lam (.para F) body))

/-- Closed `LLL2` term `stepEmitBit b X : GammaOutTy X ⊸ GammaOutTy X` composing one CPS bit step. -/
def stepEmitBit (b : Bool) (X : LLLTy) : LLLTerm :=
  .lam (GammaOutTy X) (.lam (KOutTy X) (.app (.var 1) (kStepEmit b X (.var 0))))

/-- `stepEmitBit b X` has closed type `GammaOutTy X ⊸ GammaOutTy X`. -/
theorem stepEmitBit_hasType (b : Bool) (X : LLLTy) :
    HasLLLType [] (stepEmitBit b X) (.lolli (GammaOutTy X) (GammaOutTy X)) := by
  let F := LLLTy.lolli X X
  refine .lolliI (.lolliI (.lolliE (.cons (.right _) (.cons (.left _) .nil)) (.var rfl) ?_))
  refine .lolliI (.lolliI (.lolliI ?_))
  have hacc : HasLLLType [none, some (.bang F), some (.para F), none, none, none, none]
      (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))) (.para F) := by
    refine .paraProm (Bs := [(true, F), (false, F)]) ?_
      (.lolliI (.lolliE (.cons (.right _) (.cons (.left _) (.cons (.right _) .nil))) (.var rfl)
        (.lolliE (.cons (.right _) (.cons .none (.cons (.left _) .nil))) (.var rfl) (.var rfl))))
    exact .cons (.cons .none (.cons (.left _) (.cons (.right _)
        (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
      (@HasLLLType.var [none, some (.bang F), none, none, none, none, none] 1 _ rfl)
      (.cons (.cons .none (.cons .none (.cons (.left _)
          (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
        (@HasLLLType.var [none, none, some (.para F), none, none, none, none] 2 _ rfl) .nil)
  cases b with
  | false =>
      refine .contract (.cons (.right _) (.cons (.right _)
          (.cons (.left _) (.cons (.right _) (.cons .none .nil)))))
        (.var rfl) ?_
      have h1 : HasLLLType [some (.bang F), none, none, none, none, some (KOutTy X), none]
          (.app (.var 5) (.var 0)) (.lolli (.bang F) (.lolli (.para F) (.para F))) :=
        .lolliE (.cons (.right _) (.cons .none (.cons .none (.cons .none
            (.cons .none (.cons (.left _) (.cons .none .nil)))))))
          (.var rfl) (.var rfl)
      have h2 : HasLLLType [some (.bang F), none, none, some (.bang F), none, some (KOutTy X), none]
          (.app (.app (.var 5) (.var 0)) (.var 3)) (.lolli (.para F) (.para F)) :=
        .lolliE (.cons (.left _) (.cons .none (.cons .none (.cons (.right _)
            (.cons .none (.cons (.left _) (.cons .none .nil)))))))
          h1 (.var rfl)
      exact .lolliE (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons (.left _)
        (.cons .none (.cons (.left _) (.cons .none .nil))))))) h2 hacc
  | true =>
      refine .contract (.cons (.right _) (.cons (.left _)
          (.cons (.right _) (.cons (.right _) (.cons .none .nil)))))
        (.var rfl) ?_
      have h1 : HasLLLType [none, none, none, none, some (.bang F), some (KOutTy X), none]
          (.app (.var 5) (.var 4)) (.lolli (.bang F) (.lolli (.para F) (.para F))) :=
        .lolliE (.cons .none (.cons .none (.cons .none (.cons .none
            (.cons (.right _) (.cons (.left _) (.cons .none .nil)))))))
          (.var rfl) (.var rfl)
      have h2 : HasLLLType [some (.bang F), none, none, none, some (.bang F), some (KOutTy X), none]
          (.app (.app (.var 5) (.var 4)) (.var 0)) (.lolli (.para F) (.para F)) :=
        .lolliE (.cons (.right _) (.cons .none (.cons .none (.cons .none
            (.cons (.left _) (.cons (.left _) (.cons .none .nil)))))))
          h1 (.var rfl)
      exact .lolliE (.cons (.left _) (.cons (.right _) (.cons (.right _) (.cons .none
        (.cons (.left _) (.cons (.left _) (.cons .none .nil))))))) h2 hacc

/-- Closed `LLL2` term `wordAt0Clean : WordLLL ⊸ WordLLLAt 2` translating any depth-`1` word
into a clean `WordLLLAt 2` normal form. -/
def wordAt0Clean : LLLTerm :=
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  .lam WordLLL (.tLam (.lam (bangIter 2 F) (.lam (bangIter 2 F)
    (.paraProm [.var 0, .var 1,
      .app (.app (.tApp (.var 2) (GammaOutTy (.tvar 0)))
        (.lightProm none (stepEmitBit false (.tvar 0))))
        (.lightProm none (stepEmitBit true (.tvar 0)))]
      (.app (projEmitBit (.tvar 0))
        (.app (.var 2) (.app (.app (initEmitCPSFn (.tvar 0)) (.var 1)) (.var 0))))))))

private theorem tySubst_kOutTy (σ : Nat → LLLTy) (X : LLLTy) :
    tySubst σ (KOutTy X) = KOutTy (tySubst σ X) := by
  simp [KOutTy, tySubst]

private theorem tySubst_gammaOutTy (σ : Nat → LLLTy) (X : LLLTy) :
    tySubst σ (GammaOutTy X) = GammaOutTy (tySubst σ X) := by
  simp [GammaOutTy, tySubst, tySubst_kOutTy]

/-- `wordAt0Clean` has closed type `WordLLL ⊸ WordLLLAt 2`. -/
theorem wordAt0Clean_hasType : HasLLLType [] wordAt0Clean (.lolli WordLLL (WordLLLAt 2)) := by
  refine .lolliI (.forallI ?_)
  have hctx : ctxTyRename Nat.succ [some WordLLL] = [some WordLLL] := by
    simp [ctxTyRename, tyRename_wordLLL_loc]
  rw [hctx]
  let X := LLLTy.tvar 0
  let F := LLLTy.lolli X X
  refine .lolliI (.lolliI ?_)
  have hw : HasLLLType [none, none, some WordLLL]
      (.app (.app (.tApp (.var 2) (GammaOutTy X)) (.lightProm none (stepEmitBit false X)))
        (.lightProm none (stepEmitBit true X)))
      (.para (.lolli (GammaOutTy X) (GammaOutTy X))) := by
    have hta := HasLLLType.forallE (B := GammaOutTy X)
      (@HasLLLType.var [none, none, some WordLLL] 2 WordLLL rfl)
    have htb : tySubstTop (.lolli (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.lolli (.bang (.lolli (.tvar 0) (.tvar 0))) (.para (.lolli (.tvar 0) (.tvar 0)))))
          (GammaOutTy X) =
        .lolli (.bang (.lolli (GammaOutTy X) (GammaOutTy X)))
          (.lolli (.bang (.lolli (GammaOutTy X) (GammaOutTy X)))
            (.para (.lolli (GammaOutTy X) (GammaOutTy X)))) := by
      simp [tySubstTop, tySubst]
    have h0 : HasLLLType [none, none, some WordLLL]
        (.app (.tApp (.var 2) (GammaOutTy X)) (.lightProm none (stepEmitBit false X)))
        (.lolli (.bang (.lolli (GammaOutTy X) (GammaOutTy X))) (.para (.lolli (GammaOutTy X) (GammaOutTy X)))) :=
      .lolliE (.cons .none (.cons .none (.cons (.left _) .nil))) (htb ▸ hta)
        (.lightProm0 (stepEmitBit_hasType false X))
    exact .lolliE (.cons .none (.cons .none (.cons (.left _) .nil))) h0
      (.lightProm0 (stepEmitBit_hasType true X))
  have hbody : HasLLLType [some (.bang F), some (.bang F), some (.lolli (GammaOutTy X) (GammaOutTy X))]
      (.app (projEmitBit X)
        (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))) (.para F) := by
    have hi1 : HasLLLType [none, some (.bang F), none] (.app (initEmitCPSFn X) (.var 1))
        (.lolli (.bang F) (GammaOutTy X)) :=
      hasLLLType_closed_app (initEmitCPSFn_hasType X) (.var rfl)
    have hi2 : HasLLLType [some (.bang F), some (.bang F), none]
        (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)) (GammaOutTy X) :=
      .lolliE (.cons (.right _) (.cons (.left _) (.cons .none .nil))) hi1 (.var rfl)
    have hfn : HasLLLType [some (.bang F), some (.bang F), some (.lolli (GammaOutTy X) (GammaOutTy X))]
        (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0))) (GammaOutTy X) :=
      .lolliE (.cons (.right _) (.cons (.right _) (.cons (.left _) .nil))) (.var rfl) hi2
    exact hasLLLType_closed_app (projEmitBit_hasType X) hfn
  refine .paraProm (Bs := [(true, .bang F), (true, .bang F), (false, .lolli (GammaOutTy X) (GammaOutTy X))])
    ?_ hbody
  exact .cons (.cons (.left _) (.cons (.right _) (.cons (.right _) .nil))) (@HasLLLType.var _ 0 _ rfl)
    (.cons (.cons .none (.cons (.left _) (.cons (.right _) .nil))) (@HasLLLType.var _ 1 _ rfl)
      (.cons (.cons .none (.cons .none (.cons (.left _) .nil))) hw .nil))

/-- Depth-indexed clean normal-form translator `wordParaToAtClean M : §^M WordLLL ⊸ WordLLLAt (M + 2)`. -/
def wordParaToAtClean : Nat → LLLTerm
  | 0 => wordAt0Clean
  | M + 1 =>
      let F := LLLTy.lolli (.tvar 0) (.tvar 0)
      .lam (paraIter (M + 1) WordLLL) (.tLam (.lam (bangIter (M + 3) F) (.lam (bangIter (M + 3) F)
        (.paraProm [.var 0, .var 1, .var 2]
          (.app (.app (.tApp (.app (rename (· + 3) (wordParaToAtClean M)) (.var 2)) (.tvar 0))
            (.var 1)) (.var 0))))))

/-- `wordParaToAtClean M` has closed type `§^M WordLLL ⊸ WordLLLAt (M + 2)`. -/
theorem wordParaToAtClean_hasType : ∀ M : Nat,
    HasLLLType [] (wordParaToAtClean M) (.lolli (paraIter M WordLLL) (WordLLLAt (M + 2)))
  | 0 => wordAt0Clean_hasType
  | M + 1 => by
      have ih := wordParaToAtClean_hasType M
      have hcl_m := hasLLLType_closed_zero ih
      refine .lolliI (.forallI ?_)
      have hctx : ctxTyRename Nat.succ [some (paraIter (M + 1) WordLLL)] =
          [some (paraIter (M + 1) WordLLL)] := by
        simp [ctxTyRename, tyRename_paraIter, tyRename_wordLLL_loc]
      rw [hctx]
      let F := LLLTy.lolli (.tvar 0) (.tvar 0)
      refine .lolliI (.lolliI ?_)
      refine .paraProm
        (Bs := [(true, bangIter (M + 2) F), (true, bangIter (M + 2) F), (false, paraIter M WordLLL)])
        (.cons (.cons (.left _) (.cons (.right _) (.cons (.right _) .nil))) (@HasLLLType.var _ 0 _ rfl)
          (.cons (.cons .none (.cons (.left _) (.cons (.right _) .nil))) (@HasLLLType.var _ 1 _ rfl)
            (.cons (.cons .none (.cons .none (.cons (.left _) .nil))) (@HasLLLType.var _ 2 _ rfl) .nil))) ?_
      rw [rename_closed0 hcl_m]
      have h_app := hasLLLType_closed_app ih (@HasLLLType.var
        [none, none, some (paraIter M WordLLL)] 2 (paraIter M WordLLL) rfl)
      have hta := HasLLLType.forallE (B := .tvar 0) h_app
      have htb : tySubstTop (.lolli (bangIter (M + 2) (.lolli (.tvar 0) (.tvar 0)))
            (.lolli (bangIter (M + 2) (.lolli (.tvar 0) (.tvar 0)))
              (paraIter (M + 2) (.lolli (.tvar 0) (.tvar 0))))) (.tvar 0) =
          .lolli (bangIter (M + 2) F) (.lolli (bangIter (M + 2) F) (paraIter (M + 2) F)) := by
        simp [tySubstTop, tySubst, tySubst_bangIter, tySubst_paraIter, F]
      have h1 : HasLLLType [none, some (bangIter (M + 2) F), some (paraIter M WordLLL)]
          (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1))
          (.lolli (bangIter (M + 2) F) (paraIter (M + 2) F)) :=
        .lolliE (.cons .none (.cons (.right _) (.cons (.left _) .nil))) (htb ▸ hta) (.var rfl)
      exact .lolliE (.cons (.right _) (.cons (.left _) (.cons (.left _) .nil))) h1 (.var rfl)

private theorem tySubstTerm_chainApps (σ : Nat → LLLTy) (base m : Nat) :
    tySubstTerm σ (chainApps base m) = chainApps base m := by
  induction m generalizing base with
  | zero => rfl
  | succ m ih => simp [chainApps, tySubstTerm, ih (base + 1)]

private theorem tySubstTerm_kStepEmit (σ : Nat → LLLTy) (b : Bool) (X : LLLTy) (kt : LLLTerm) :
    tySubstTerm σ (kStepEmit b X kt) = kStepEmit b (tySubst σ X) (tySubstTerm σ kt) := by
  cases b <;> simp [kStepEmit, tySubstTerm, tySubstTermList, tySubstTerm_rename_all.1, tySubst]

private theorem tySubstTerm_stepEmitBit (σ : Nat → LLLTy) (b : Bool) (X : LLLTy) :
    tySubstTerm σ (stepEmitBit b X) = stepEmitBit b (tySubst σ X) := by
  simp [stepEmitBit, tySubstTerm, tySubst_gammaOutTy, tySubst_kOutTy, tySubstTerm_kStepEmit]

private theorem tySubstTerm_initEmitCPSFn (σ : Nat → LLLTy) (X : LLLTy) :
    tySubstTerm σ (initEmitCPSFn X) = initEmitCPSFn (tySubst σ X) := by
  simp [initEmitCPSFn, tySubstTerm, tySubstTermList, tySubst_kOutTy, tySubst]

private theorem tySubstTerm_projEmitBit (σ : Nat → LLLTy) (X : LLLTy) :
    tySubstTerm σ (projEmitBit X) = projEmitBit (tySubst σ X) := by
  simp [projEmitBit, tySubstTerm, tySubst_gammaOutTy, tySubst]

/-- Syntactic characterization of clean normal-form inner bodies emitted by `wordParaToAtClean`. -/
inductive CleanWordInner : LLLWord → List (Option Bool) → LLLTerm → Prop where
  | chain (w : LLLWord) (vs : List Nat) (tags : List (Option Bool)) (X : LLLTy) :
      (hlen : vs.length = w.length) →
      (∀ k (hk : k < w.length), (tags[vs[k]'(hlen ▸ hk)]?).join = some w[k]) →
      CleanWordInner w tags (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length)))
  | weaken {w : LLLWord} {tags : List (Option Bool)} (i : Nat) {b : LLLTerm} :
      CleanWordInner w tags b → CleanWordInner w tags (.weakenBang (.var i) b)
  | contract {w : LLLWord} {tags : List (Option Bool)} (i : Nat) {b : LLLTerm} :
      CleanWordInner w ((tags[i]?).join :: (tags[i]?).join :: tags) b →
      CleanWordInner w tags (.contractBang (.var i) b)
  | paraWrap {w : LLLWord} {b : LLLTerm} :
      CleanWordInner w [some true, some false] b →
      CleanWordInner w [some true, some false] (.paraProm [.var 0, .var 1] b)

private theorem cleanWordInner_tySubstTerm (σ : Nat → LLLTy) {w : LLLWord}
    {tags : List (Option Bool)} {t : LLLTerm} (h : CleanWordInner w tags t) :
    CleanWordInner w tags (tySubstTerm σ t) := by
  induction h with
  | chain vs tags X hlen htag =>
      have hl : tySubstTermList σ (vs.map LLLTerm.var) = vs.map LLLTerm.var := by
        clear hlen htag
        induction vs with
        | nil => rfl
        | cons v vs ih => simp [tySubstTermList, tySubstTerm, ih]
      simpa [tySubstTerm, hl, tySubstTerm_chainApps] using
        CleanWordInner.chain w vs tags (tySubst σ X) hlen htag
  | weaken i _ ih => simpa [tySubstTerm] using .weaken i ih
  | contract i _ ih => simpa [tySubstTerm] using .contract i ih
  | paraWrap _ ih => simpa [tySubstTerm, tySubstTermList] using .paraWrap ih

private theorem normalForm_chainApps (base m : Nat) : NormalForm LLLStep (chainApps base m) := by
  induction m generalizing base with
  | zero => intro z hz; cases hz
  | succ m ih =>
      intro z hz
      cases hz with
      | stepAppL hl => cases hl
      | stepAppR hr => exact ih (base + 1) _ hr

private theorem normalForm_paraProm_vars (vs : List Nat) {b : LLLTerm} (hb : NormalForm LLLStep b) :
    NormalForm LLLStep (.paraProm (vs.map .var) b) := by
  have no_step_list : ∀ {xs : List Nat} {ys : List LLLTerm}, ¬ LLLStepList (xs.map .var) ys := by
    intro xs ys hsl
    induction xs generalizing ys with
    | nil => cases hsl
    | cons x xs ih =>
        cases hsl with
        | head hs => cases hs
        | tail hs => exact ih hs
  have no_prom : ∀ {xs : List Nat} {vs₁ vs₂ : List LLLTerm} {t : LLLTerm},
      (match t with | .lightProm _ _ => true | .paraProm _ _ => true | _ => false) = true →
      xs.map LLLTerm.var ≠ vs₁ ++ [t] ++ vs₂ := by
    intro xs vs₁ vs₂ t ht heq
    have hmem : t ∈ vs₁ ++ [t] ++ vs₂ := by simp
    rw [← heq, List.mem_map] at hmem
    obtain ⟨_, _, rfl⟩ := hmem
    simp at ht
  intro z hz
  generalize h_args : vs.map LLLTerm.var = args at hz
  cases hz with
  | betaParaLight0 => exact absurd h_args (no_prom rfl)
  | betaParaLight1 => exact absurd h_args (no_prom rfl)
  | betaParaPara => exact absurd h_args (no_prom rfl)
  | stepParaPromArgs hsl => exact no_step_list (h_args ▸ hsl)
  | stepParaPromBody hsb => exact hb _ hsb

private theorem cleanWordInner_normalForm {w : LLLWord} {tags : List (Option Bool)} {t : LLLTerm}
    (h : CleanWordInner w tags t) : NormalForm LLLStep t := by
  induction h with
  | chain vs tags X _ _ =>
      exact normalForm_paraProm_vars vs fun z hz => by
        cases hz with
        | stepLam hb => exact normalForm_chainApps 1 w.length _ hb
  | weaken i _ ih =>
      intro z hz
      cases hz with
      | stepWeakenScrut hs => cases hs
      | stepWeakenBody hb => exact ih _ hb
  | contract i _ ih =>
      intro z hz
      cases hz with
      | stepContractScrut hs => cases hs
      | stepContractBody hb => exact ih _ hb
  | paraWrap _ ih =>
      exact normalForm_paraProm_vars [0, 1] ih

private theorem decodeWordBody_chainApps :
    ∀ (w : LLLWord) (base : Nat) (ts : List (Option Bool)),
      (∀ k (hk : k < w.length), (ts[base + k]?).join = some w[k]) →
      decodeWordBody ts (chainApps base w.length) = w
  | [], base, ts, _ => by simp [chainApps, decodeWordBody]
  | b :: w, base, ts, htag => by
      have h0 : (ts[base]?).join = some b := by simpa using htag 0 (Nat.zero_lt_succ _)
      have ih := decodeWordBody_chainApps w (base + 1) ts fun k hk => by
        simpa [Nat.add_assoc, Nat.add_comm 1 k] using htag (k + 1) (Nat.succ_lt_succ hk)
      simp [chainApps, decodeWordBody, h0, ih]

private theorem cleanWordInner_decode {w : LLLWord} {tags : List (Option Bool)} {t : LLLTerm}
    (h : CleanWordInner w tags t) : decodeWordBody tags t = w := by
  induction h with
  | chain vs tags X hlen htag =>
      let tags' : List (Option Bool) := vs.map fun j => (tags[j]?).join
      let nt := none :: tags'
      have hget : ∀ k (hk : k < w.length), (nt[1 + k]?).join = some w[k] := by
        intro k hk
        have hkv : k < vs.length := hlen ▸ hk
        simp only [nt, Nat.add_comm 1 k, List.getElem?_cons_succ, tags', List.getElem?_map,
          List.getElem?_eq_getElem hkv]
        simpa using htag k hk
      simpa [decodeWordBody, nt, tags', List.map_map, Function.comp_def] using
        decodeWordBody_chainApps w 1 nt hget
  | weaken i _ ih => simp [decodeWordBody, ih]
  | contract i _ ih => simp [decodeWordBody, ih]
  | paraWrap _ ih => simpa [decodeWordBody] using ih

/-- Normal-form witness produced by `wordParaToAtClean M`. -/
def WordAtCleanNF (M : Nat) (w : LLLWord) (nf : LLLTerm) : Prop :=
  ∃ body : LLLTerm,
    nf = .tLam (.lam (bangIter (M + 2) (.lolli (.tvar 0) (.tvar 0)))
      (.lam (bangIter (M + 2) (.lolli (.tvar 0) (.tvar 0))) (.paraProm [.var 0, .var 1] body))) ∧
    CleanWordInner w [some true, some false] body

private theorem wordAtCleanNF_normalForm {M : Nat} {w : LLLWord} {nf : LLLTerm}
    (h : WordAtCleanNF M w nf) : NormalForm LLLStep nf := by
  obtain ⟨body, rfl, hb⟩ := h
  intro z hz
  cases hz with | stepTLam h1 => cases h1 with | stepLam h2 => cases h2 with | stepLam h3 =>
  exact normalForm_paraProm_vars [0, 1] (cleanWordInner_normalForm hb) _ h3

private theorem wordAtCleanNF_decode {M : Nat} {w : LLLWord} {nf : LLLTerm}
    (h : WordAtCleanNF M w nf) : decodeWordLLL nf = w := by
  obtain ⟨body, rfl, hb⟩ := h
  simpa [decodeWordLLL, decodeWordLam1, decodeWordBody] using cleanWordInner_decode hb

private theorem rename_liftRen_chainApps (m d : Nat) :
    ∀ base, rename (liftRen 1 (· + d)) (chainApps (base + 1) m) = chainApps (base + 1 + d) m := by
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
      intro base
      simp only [chainApps, rename, liftRen, show ¬ base + 1 < 1 by omega, ↓reduceIte,
        Nat.add_sub_cancel]
      rw [ih (base + 1), show base + 1 + 1 + d = base + 1 + d + 1 by omega,
        show base + d + 1 = base + 1 + d by omega]

private theorem substTop_zero_chainApps :
    ∀ (m base : Nat), substTop (.var 0) (chainApps (base + 1) m) = chainApps base m
  | 0, _ => rfl
  | m + 1, base => by
      have ih := substTop_zero_chainApps m (base + 1)
      dsimp only [substTop, subst] at ih
      simp [chainApps, substTop, subst, ih]

private theorem closedAt_chainApps (base m : Nat) (hbase : 0 < base) :
    closedAt (base + m) (chainApps base m) = true := by
  induction m generalizing base with
  | zero => simp [chainApps, closedAt, hbase]
  | succ m ih =>
      simp only [chainApps, closedAt, Bool.and_eq_true, decide_eq_true_eq]
      rw [show base + (m + 1) = (base + 1) + m by omega]
      exact ⟨by omega, ih (base + 1) (by omega)⟩

private theorem occCount_chainApps_ge (base m k : Nat) (hk : k < base) (hk0 : 0 < k) :
    occCount k (chainApps base m) = 0 := by
  induction m generalizing base with
  | zero => simp [chainApps, occCount]; omega
  | succ m ih =>
      simp only [chainApps, occCount]
      have h1 : (if k == base then 1 else 0) = 0 := by
        simp [show k ≠ base by omega]
      rw [h1, Nat.zero_add]
      exact ih (base + 1) (by omega)

private theorem occCount_chainApps (m i : Nat) (hi : i < m) :
    occCount (i + 1) (chainApps 1 m) ≤ 1 := by
  have aux : ∀ (m base i : Nat), 0 < base → i < m → occCount (base + i) (chainApps base m) ≤ 1 := by
    intro m base i hbase hi
    induction m generalizing base i with
    | zero => omega
    | succ m ih =>
        cases i with
        | zero =>
            simp only [Nat.add_zero, chainApps, occCount, beq_self_eq_true, ↓reduceIte]
            have h0 : occCount base (chainApps (base + 1) m) = 0 :=
              occCount_chainApps_ge (base + 1) m base (by omega) hbase
            rw [h0]
        | succ i' =>
            simp only [chainApps, occCount]
            have hne : (if base + (i' + 1) == base then 1 else 0) = 0 := by simp
            rw [hne, Nat.zero_add, show base + (i' + 1) = (base + 1) + i' by omega]
            exact ih (base + 1) i' (by omega) (Nat.lt_of_succ_lt_succ hi)
  simpa [Nat.add_comm] using aux m 1 i (by omega) hi

private theorem splice_chain_step (vHead : Nat) (vs : List Nat) (X : LLLTy) :
    ReducesTo
      (.paraProm [.var vHead, .paraProm (vs.map .var) (.lam X (chainApps 1 vs.length))]
        (.lam X (.app (.var 1) (.app (.var 2) (.var 0)))))
      (.paraProm ((vHead :: vs).map .var) (.lam X (chainApps 1 (vs.length + 1)))) := by
  let m := vs.length
  let innerArgs := vs.map LLLTerm.var
  let b₀ := LLLTerm.lam X (chainApps 1 m)
  have hocc1 : occCount 1 (.lam X (.app (.var 1) (.app (.var 2) (.var 0)))) ≤ 1 := by
    simp [occCount]
  have hocc_i : ∀ i, i < innerArgs.length → occCount i b₀ ≤ 1 := by
    intro i hi
    simp only [innerArgs, List.length_map] at hi
    exact occCount_chainApps m i hi
  have hcl_b0 : closedAt innerArgs.length b₀ = true := by
    simp only [b₀, innerArgs, List.length_map, closedAt]
    simpa [Nat.add_comm] using closedAt_chainApps 1 m (by omega)
  have hbpp := reduces_single (LLLStep.betaParaPara [.var vHead] [] innerArgs b₀
    (.lam X (.app (.var 1) (.app (.var 2) (.var 0)))) hocc1 hocc_i hcl_b0)
  have hargs : [.var vHead] ++ innerArgs ++ [] = (vHead :: vs).map .var := by
    simp [innerArgs]
  have hbody_sub : substSplice 1 innerArgs.length b₀ (.lam X (.app (.var 1) (.app (.var 2) (.var 0)))) =
      .lam X (.app (.var 1) (.app (.lam X (chainApps 3 m)) (.var 0))) := by
    simp only [substSplice, subst, liftSubst, rename, b₀,
      show (0 : Nat) < 1 by omega, Nat.lt_irrefl, show ¬ (2 : Nat) < 1 by omega,
      beq_self_eq_true, ↓reduceIte]
    rw [rename_liftRen_chainApps m 1 0, rename_liftRen_chainApps m 1 1]
  simp only [List.length_singleton] at hbpp
  rw [hargs, hbody_sub] at hbpp
  have hocc_bl : occCount 0 (chainApps 3 m) ≤ 1 := by
    have : ∀ k, occCount 0 (chainApps (k + 1) m) ≤ 1 := fun k => by
      induction m generalizing k with
      | zero => simp [chainApps, occCount]
      | succ m ih => simp [chainApps, occCount, ih (k + 1)]
    exact this 2
  have hbl := reduces_paraPromBody (args := (vHead :: vs).map .var)
    (reduces_lam (ty := X)
      (reduces_appR (u := .var 1) (reduces_single (LLLStep.betaLolli X (chainApps 3 m) (.var 0) hocc_bl))))
  rw [substTop_zero_chainApps m 2] at hbl
  exact reduces_trans hbpp hbl

private theorem renameList_map_var (ρ : Nat → Nat) (vs : List Nat) :
    renameList ρ (vs.map LLLTerm.var) = (vs.map ρ).map LLLTerm.var := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp [renameList, rename, ih]

private theorem kStepEmit_red (b : Bool) (X : LLLTy) (k acc : LLLTerm) (i0 i1 : Nat)
    (hck : closedAt 0 k = true) :
    ReducesTo (.app (.app (.app (kStepEmit b X k) (.var i0)) (.var i1)) acc)
      (if b then
        .contractBang (.var i1)
          (.app (.app (.app k (.var (i0 + 2))) (.var 0))
            (.paraProm [.var 1, rename (· + 2) acc] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
      else
        .contractBang (.var i0)
          (.app (.app (.app k (.var 0)) (.var (i1 + 2)))
            (.paraProm [.var 1, rename (· + 2) acc] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
  let F := LLLTy.lolli X X
  let body := if b then
    LLLTerm.contractBang (.var 1)
      (.app (.app (.app (rename (· + 5) k) (.var 4)) (.var 0))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  else
    .contractBang (.var 2)
      (.app (.app (.app (rename (· + 5) k) (.var 0)) (.var 3))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  have hk_ren : rename (· + 5) k = k := rename_closed0 hck _
  have hk_occ : ∀ i, occCount i k = 0 := fun i => occCount_eq_zero_closed.1 _ hck (Nat.zero_le _)
  let body1 := if b then
    LLLTerm.contractBang (.var 1)
      (.app (.app (.app k (.var (i0 + 4))) (.var 0))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  else
    .contractBang (.var (i0 + 2))
      (.app (.app (.app k (.var 0)) (.var 3))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  let body2 := if b then
    LLLTerm.contractBang (.var (i1 + 1))
      (.app (.app (.app k (.var (i0 + 3))) (.var 0))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  else
    .contractBang (.var (i0 + 1))
      (.app (.app (.app k (.var 0)) (.var (i1 + 3)))
        (.paraProm [.var 1, .var 2] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
  have h_occ0 : occCount 0 (.lam (.bang F) (.lam (.para F) body)) ≤ 1 := by
    cases b <;> simp [body, occCount, occCountList, hk_ren, hk_occ]
  have h1 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var i0) h_occ0)
  have h_sub1 : substTop (.var i0) (.lam (.bang F) (.lam (.para F) body)) =
      .lam (.bang F) (.lam (.para F) body1) := by
    cases b <;> simp [body, body1, substTop, subst, substList, liftSubst, rename,
      hk_ren, subst_closed0 hck]
  have h_occ1 : occCount 0 (.lam (.para F) body1) ≤ 1 := by
    cases b <;> simp [body1, occCount, occCountList, hk_occ]
  have h2 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var i1) h_occ1)
  have h_sub2 : substTop (.var i1) (.lam (.para F) body1) = .lam (.para F) body2 := by
    cases b <;> simp [body1, body2, substTop, subst, substList, liftSubst, rename,
      subst_closed0 hck]
  have h_occ2 : occCount 0 body2 ≤ 1 := by
    cases b <;> simp [body2, occCount, occCountList, hk_occ]
  have h3 := reduces_single (LLLStep.betaLolli (.para F) _ acc h_occ2)
  have h_sub3 : substTop acc body2 =
      (if b then
        .contractBang (.var i1)
          (.app (.app (.app k (.var (i0 + 2))) (.var 0))
            (.paraProm [.var 1, rename (· + 2) acc] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))
      else
        .contractBang (.var i0)
          (.app (.app (.app k (.var 0)) (.var (i1 + 2)))
            (.paraProm [.var 1, rename (· + 2) acc] (.lam X (.app (.var 1) (.app (.var 2) (.var 0))))))) := by
    cases b <;> simp [body2, substTop, subst, substList, liftSubst, rename, subst_closed0 hck]
  exact reduces_trans (reduces_appL (reduces_appL (h_sub1 ▸ h1)))
    (reduces_trans (reduces_appL (h_sub2 ▸ h2)) (h_sub3 ▸ h3))

private theorem wordAt0Clean_spec {w : LLLWord} {tw : LLLTerm}
    (hcw : closedAt 0 tw = true) (hw : RepresentsWordLLL w [] tw) :
    ∃ nf, ReducesTo (.app wordAt0Clean tw) nf ∧ WordAtCleanNF 0 w nf := by
  let X := LLLTy.tvar 0
  let F := LLLTy.lolli X X
  let stepF := stepEmitBit false X
  let stepT := stepEmitBit true X
  let fn_para := LLLTerm.app (.app (.tApp (tyShiftTerm tw) (GammaOutTy X)) (.lightProm none stepF))
    (.lightProm none stepT)
  have hcsF := hasLLLType_closed_zero (stepEmitBit_hasType false X)
  have hcsT := hasLLLType_closed_zero (stepEmitBit_hasType true X)
  have hcp := hasLLLType_closed_zero (projEmitBit_hasType X)
  have hci := hasLLLType_closed_zero (initEmitCPSFn_hasType X)
  have hcw_s : closedAt 0 (tyShiftTerm tw) = true := by
    rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hcw
  have hb1 : ReducesTo (.app wordAt0Clean tw)
      (.tLam (.lam (bangIter 2 F) (.lam (bangIter 2 F)
        (.paraProm [.var 0, .var 1, fn_para]
          (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))))))) := by
    cases wordAt0Clean_hasType with | lolliI h0 =>
    have hocc := hasLLLType_occCount_le_one h0 0
    have hbody : (match wordAt0Clean with | .lam _ b => b | _ => .unitVal) =
        .tLam (.lam (bangIter 2 F) (.lam (bangIter 2 F)
          (.paraProm [.var 0, .var 1,
            .app (.app (.tApp (.var 2) (GammaOutTy X)) (.lightProm none stepF)) (.lightProm none stepT)]
            (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0))))))) := rfl
    have hsub : substTop tw (match wordAt0Clean with | .lam _ b => b | _ => .unitVal) =
        .tLam (.lam (bangIter 2 F) (.lam (bangIter 2 F)
          (.paraProm [.var 0, .var 1, fn_para]
            (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0))))))) := by
      rw [hbody]
      simp [substTop, subst, substOpt, substList, liftSubst, rename, rename_closed0 hcw_s, fn_para]
    exact hsub ▸ reduces_single (LLLStep.betaLolli WordLLL _ tw hocc)
  let CleanAcc : LLLWord → List (Option Bool) → LLLTerm → Prop :=
    fun u tg acc => ∃ vs : List Nat, ∃ hlen : vs.length = u.length,
      (∀ k (hk : k < u.length), (tg[vs[k]'(hlen ▸ hk)]?).join = some u[k]) ∧
      acc = .paraProm (vs.map .var) (.lam X (chainApps 1 u.length))
  let P0 : List (Option Bool) → LLLTerm → Prop := fun _ g => g = stepF
  let P1 : List (Option Bool) → LLLTerm → Prop := fun _ g => g = stepT
  have hP0_inv : TagRenInv P0 := fun _ _ ρ g _ hg => by subst hg; exact rename_closed0 hcsF ρ
  have hP1_inv : TagRenInv P1 := fun _ _ ρ g _ hg => by subst hg; exact rename_closed0 hcsT ρ
  let I : LLLWord → List (Option Bool) → LLLTerm → Prop :=
    fun u tg p => ∀ (Q : List (Option Bool) → LLLTerm → Prop),
      BackClosed Q →
      (∀ tg0 i b, Q ((tg0[i]?).join :: (tg0[i]?).join :: tg0) b → Q tg0 (.contractBang (.var i) b)) →
      ∀ (tg' : List (Option Bool)) (ρ' : Nat → Nat) (k : LLLTerm),
        TagRen tg tg' ρ' → closedAt 0 k = true →
        (∀ (tg'' : List (Option Bool)) (ρ'' : Nat → Nat) (i0 i1 : Nat) (acc : LLLTerm),
          TagRen tg' tg'' ρ'' →
          (tg''[i0]?).join = some false → (tg''[i1]?).join = some true →
          CleanAcc u tg'' acc →
          TagWrap tg'' (.app (.app (.app (rename ρ'' k) (.var i0)) (.var i1)) acc) Q) →
        TagWrap tg' (.app (rename ρ' p) k) Q
  have hI_inv : ∀ u, TagRenInv (I u) := by
    intro u tg0 tg1 ρ0 p hρ0 hp Q hBack hCont tg' ρ' k hρ' hck hk
    rw [rename_comp_all.1]
    exact hp Q hBack hCont tg' (ρ' ∘ ρ0) k (fun i => (hρ' (ρ0 i)).trans (hρ0 i)) hck hk
  have mk_step : ∀ (b : Bool) (u : LLLWord) tg g p,
      g = stepEmitBit b X → TagWrap tg p (I u) → TagWrap tg (.app g p) (I (b :: u)) := by
    intro b u tg g p hg hp
    subst hg
    obtain ⟨p', hrp, hp'⟩ := tagWrap_elim hp
    have hcb_cl := hasLLLType_closed_zero (stepEmitBit_hasType b X)
    let p_next := LLLTerm.lam (KOutTy X) (.app (rename (· + 1) p') (kStepEmit b X (.var 0)))
    have hocc_s : occCount 0 (.lam (KOutTy X) (.app (.var 1) (kStepEmit b X (.var 0)))) ≤ 1 := by
      cases b <;> simp [kStepEmit, occCount, occCountList, rename]
    have hsub_s : substTop p' (.lam (KOutTy X) (.app (.var 1) (kStepEmit b X (.var 0)))) = p_next := by
      cases b <;> simp [p_next, kStepEmit, substTop, subst, substList, liftSubst, rename]
    have hr1 : ReducesTo (.app (stepEmitBit b X) p) p_next :=
      reduces_trans (reduces_appR hrp) (hsub_s ▸ reduces_single (LLLStep.betaLolli (GammaOutTy X) _ p' hocc_s))
    refine .step hr1 (.base fun Q hBack hCont tg' ρ' k hρ' hck hk => ?_)
    have hocc_n : occCount 0 (.app (rename (liftRen 1 ρ') (rename (· + 1) p'))
        (rename (liftRen 1 ρ') (kStepEmit b X (.var 0)))) ≤ 1 := by
      have hrl : rename (liftRen 1 ρ') (rename (· + 1) p') = rename (· + 1) (rename ρ' p') := by
        rw [rename_comp_all.1, rename_comp_all.1]
        exact rename_congr_all.1 p' fun x => by simp [liftRen]
      rw [hrl]
      cases b <;> simp [kStepEmit, occCount, occCountList,
        occCount_ren_add_zero 1 (rename ρ' p') 0 (by omega), rename, renameList, liftRen]
    have hsub_n : substTop k (.app (rename (liftRen 1 ρ') (rename (· + 1) p'))
        (rename (liftRen 1 ρ') (kStepEmit b X (.var 0)))) =
        .app (rename ρ' p') (kStepEmit b X k) := by
      have hrl : rename (liftRen 1 ρ') (rename (· + 1) p') = rename (· + 1) (rename ρ' p') := by
        rw [rename_comp_all.1, rename_comp_all.1]
        exact rename_congr_all.1 p' fun x => by simp [liftRen]
      have hsub1 : substTop k (rename (· + 1) (rename ρ' p')) = rename ρ' p' :=
        substTop_rename_succ k (rename ρ' p')
      have hsub2 : substTop k (rename (liftRen 1 ρ') (kStepEmit b X (.var 0))) = kStepEmit b X k := by
        cases b <;> simp [kStepEmit, substTop, subst, substList, liftSubst, rename, renameList,
          liftRen, rename_closed0 hck]
      rw [hrl]
      exact congrArg₂ LLLTerm.app hsub1 hsub2
    have hr_k : ReducesTo (.app (rename ρ' p_next) k) (.app (rename ρ' p') (kStepEmit b X k)) :=
      hsub_n ▸ reduces_single (LLLStep.betaLolli (KOutTy X) _ k hocc_n)
    have hkcs : closedAt 0 (kStepEmit b X k) = true := by
      have hck5 : closedAt 5 k = true := closedAt_mono (Nat.zero_le 5) hck
      cases b <;> simp [kStepEmit, closedAt, closedAtList, rename_closed0 hck, hck5]
    have hk_cont : ∀ (tg'' : List (Option Bool)) (ρ'' : Nat → Nat) (i0 i1 : Nat) (acc : LLLTerm),
        TagRen tg' tg'' ρ'' →
        (tg''[i0]?).join = some false → (tg''[i1]?).join = some true →
        CleanAcc u tg'' acc →
        TagWrap tg'' (.app (.app (.app (rename ρ'' (kStepEmit b X k)) (.var i0)) (.var i1)) acc) Q := by
      intro tg'' ρ'' i0 i1 acc hρ'' hi0 hi1 ⟨vs, hvs_len, hvs_tags, hacc_eq⟩
      subst hacc_eq
      rw [rename_closed0 hkcs]
      have hr_ks := kStepEmit_red b X k (.paraProm (vs.map .var) (.lam X (chainApps 1 u.length))) i0 i1 hck
      cases b with
      | false =>
          have h_ren_acc : rename (· + 2) (.paraProm (vs.map .var) (.lam X (chainApps 1 u.length))) =
              .paraProm ((vs.map (· + 2)).map .var) (.lam X (chainApps 1 vs.length)) := by
            simp [rename, renameList_map_var, hvs_len]
          have h_sp := splice_chain_step 1 (vs.map (· + 2)) X
          rw [List.length_map, hvs_len] at h_sp
          have hr_full : ReducesTo (.app (.app (.app (kStepEmit false X k) (.var i0)) (.var i1))
              (.paraProm (vs.map .var) (.lam X (chainApps 1 u.length))))
              (.contractBang (.var i0)
                (.app (.app (.app k (.var 0)) (.var (i1 + 2)))
                  (.paraProm ((1 :: vs.map (· + 2)).map .var) (.lam X (chainApps 1 (false :: u).length))))) :=
            reduces_trans (by simpa [h_ren_acc] using hr_ks)
              (reduces_contractBody (reduces_appR (by
                simpa [List.length_cons, hvs_len, List.map_cons] using h_sp)))
          let tg3 := (tg''[i0]?).join :: (tg''[i0]?).join :: tg''
          have htg3_0 : (tg3[0]?).join = some false := by simp [tg3, hi0]
          have htg3_1 : (tg3[i1 + 2]?).join = some true := by simp [tg3, hi1]
          have hρ3 : TagRen tg' tg3 (fun x => ρ'' x + 2) := fun i => by
            simp only [tg3, List.getElem?_cons_succ]; exact hρ'' i
          have hca_new : CleanAcc (false :: u) tg3
              (.paraProm ((1 :: vs.map (· + 2)).map .var) (.lam X (chainApps 1 (false :: u).length))) := by
            refine ⟨1 :: vs.map (· + 2), by simp [hvs_len], fun q hq => ?_, rfl⟩
            cases q with
            | zero => simp [tg3, hi0]
            | succ q' =>
                simp only [List.getElem_cons_succ, List.getElem_map]
                simpa [tg3] using hvs_tags q' (Nat.lt_of_succ_lt_succ hq)
          have hk_rec := hk tg3 (fun x => ρ'' x + 2) 0 (i1 + 2) _ hρ3 htg3_0 htg3_1 hca_new
          obtain ⟨bf, hrbf, hqbf⟩ := tagWrap_elim (by simpa [rename_closed0 hck] using hk_rec)
          exact .step (reduces_trans hr_full (reduces_contractBody (by
            simpa [List.map_cons, List.map_map] using hrbf)))
            (.base (hCont tg'' i0 bf (by simpa [tg3] using hqbf)))
      | true =>
          have h_ren_acc : rename (· + 2) (.paraProm (vs.map .var) (.lam X (chainApps 1 u.length))) =
              .paraProm ((vs.map (· + 2)).map .var) (.lam X (chainApps 1 vs.length)) := by
            simp [rename, renameList_map_var, hvs_len]
          have h_sp := splice_chain_step 1 (vs.map (· + 2)) X
          rw [List.length_map, hvs_len] at h_sp
          have hr_full : ReducesTo (.app (.app (.app (kStepEmit true X k) (.var i0)) (.var i1))
              (.paraProm (vs.map .var) (.lam X (chainApps 1 u.length))))
              (.contractBang (.var i1)
                (.app (.app (.app k (.var (i0 + 2))) (.var 0))
                  (.paraProm ((1 :: vs.map (· + 2)).map .var) (.lam X (chainApps 1 (true :: u).length))))) :=
            reduces_trans (by simpa [h_ren_acc] using hr_ks)
              (reduces_contractBody (reduces_appR (by
                simpa [List.length_cons, hvs_len, List.map_cons] using h_sp)))
          let tg3 := (tg''[i1]?).join :: (tg''[i1]?).join :: tg''
          have htg3_0 : (tg3[i0 + 2]?).join = some false := by simp [tg3, hi0]
          have htg3_1 : (tg3[0]?).join = some true := by simp [tg3, hi1]
          have hρ3 : TagRen tg' tg3 (fun x => ρ'' x + 2) := fun i => by
            simp only [tg3, List.getElem?_cons_succ]; exact hρ'' i
          have hca_new : CleanAcc (true :: u) tg3
              (.paraProm ((1 :: vs.map (· + 2)).map .var) (.lam X (chainApps 1 (true :: u).length))) := by
            refine ⟨1 :: vs.map (· + 2), by simp [hvs_len], fun q hq => ?_, rfl⟩
            cases q with
            | zero => simp [tg3, hi1]
            | succ q' =>
                simp only [List.getElem_cons_succ, List.getElem_map]
                simpa [tg3] using hvs_tags q' (Nat.lt_of_succ_lt_succ hq)
          have hk_rec := hk tg3 (fun x => ρ'' x + 2) (i0 + 2) 0 _ hρ3 htg3_0 htg3_1 hca_new
          obtain ⟨bf, hrbf, hqbf⟩ := tagWrap_elim (by simpa [rename_closed0 hck] using hk_rec)
          exact .step (reduces_trans hr_full (reduces_contractBody (by
            simpa [List.map_cons, List.map_map] using hrbf)))
            (.base (hCont tg'' i1 bf (by simpa [tg3] using hqbf)))
    exact .step hr_k (hp' Q hBack hCont tg' ρ' (kStepEmit b X k) hρ' hkcs hk_cont)
  have hstep0 : ∀ u tg g p, P0 tg g → TagWrap tg p (I u) → TagWrap tg (.app g p) (I (false :: u)) :=
    fun u tg g p hg hp => mk_step false u tg g p hg hp
  have hstep1 : ∀ u tg g p, P1 tg g → TagWrap tg p (I u) → TagWrap tg (.app g p) (I (true :: u)) :=
    fun u tg g p hg hp => mk_step true u tg g p hg hp
  have hword := hw (fun x => .tvar (x + 1)) (GammaOutTy X) P0 P1 I hP0_inv hP1_inv hI_inv hstep0 hstep1 []
    (fun i => i) (.lightProm none stepF) (.lightProm none stepT) (fun _ => rfl)
    (fun _ _ _ => ⟨stepF, hcsF, reduces_refl _, .base rfl⟩)
    (fun _ _ _ => ⟨stepT, hcsT, reduces_refl _, .base rfl⟩)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1,
    show tySubstTerm (fun x => .tvar (x + 1)) tw = tyShiftTerm tw from rfl] at hword
  obtain ⟨fn, hcfn, hrfn, hfn⟩ := hword [] (fun i => i) (fun _ => rfl)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hrfn
  obtain ⟨fn', hrfn', hfn'⟩ := tagWrap_elim hfn
  let initCPS := LLLTerm.lam (KOutTy X)
    (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0))))
  have hr_init : ReducesTo (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)) initCPS := by
    have ho0 : occCount 0 (.lam (.bang F) (.lam (KOutTy X)
        (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0)))))) ≤ 1 := by
      simp [occCount, occCountList]
    have hb_i1 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var 1) ho0)
    have hsub_i1 : substTop (.var 1) (.lam (.bang F) (.lam (KOutTy X)
        (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0)))))) =
        .lam (.bang F) (.lam (KOutTy X)
          (.app (.app (.app (.var 0) (.var 3)) (.var 1)) (.paraProm [] (.lam X (.var 0))))) := by
      simp [substTop, subst, substList, liftSubst, rename]
    have ho1 : occCount 0 (.lam (KOutTy X)
        (.app (.app (.app (.var 0) (.var 3)) (.var 1)) (.paraProm [] (.lam X (.var 0))))) ≤ 1 := by
      simp [occCount, occCountList]
    have hb_i2 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var 0) ho1)
    have hsub_i2 : substTop (.var 0) (.lam (KOutTy X)
        (.app (.app (.app (.var 0) (.var 3)) (.var 1)) (.paraProm [] (.lam X (.var 0))))) = initCPS := by
      simp [initCPS, substTop, subst, substList, liftSubst, rename]
    exact reduces_trans (reduces_appL (hsub_i1 ▸ hb_i1)) (hsub_i2 ▸ hb_i2)
  have h_init_I : I [] [some true, some false] initCPS := by
    intro Q hBack hCont tg' ρ' k hρ' hck hk
    have hi0 : (tg'[ρ' 1]?).join = some false := by simpa using hρ' 1
    have hi1 : (tg'[ρ' 0]?).join = some true := by simpa using hρ' 0
    have hocc_i : occCount 0 (rename (liftRen 1 ρ')
        (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0))))) ≤ 1 := by
      simp [rename, renameList, liftRen, occCount, occCountList]
    have hsub_i : substTop k (rename (liftRen 1 ρ')
        (.app (.app (.app (.var 0) (.var 2)) (.var 1)) (.paraProm [] (.lam X (.var 0))))) =
        .app (.app (.app k (.var (ρ' 1))) (.var (ρ' 0))) (.paraProm [] (.lam X (.var 0))) := by
      simp [rename, renameList, liftRen, substTop, subst, substList]
    have hr_ik : ReducesTo (.app (rename ρ' initCPS) k)
        (.app (.app (.app k (.var (ρ' 1))) (.var (ρ' 0))) (.paraProm [] (.lam X (.var 0)))) :=
      hsub_i ▸ reduces_single (LLLStep.betaLolli (KOutTy X) _ k hocc_i)
    have hca0 : CleanAcc [] tg' (.paraProm [] (.lam X (.var 0))) :=
      ⟨[], rfl, fun _ hk0 => absurd hk0 (Nat.not_lt_zero _), rfl⟩
    have h_call := hk tg' (fun i => i) (ρ' 1) (ρ' 0) (.paraProm [] (.lam X (.var 0)))
      (fun _ => rfl) hi0 hi1 hca0
    simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at h_call
    exact .step hr_ik h_call
  have hfn_call := hfn' [some true, some false] (· + 2) initCPS (fun _ => rfl) (.base h_init_I)
  rw [rename_closed0 (reduces_preserves_closed0 hcfn hrfn')] at hfn_call
  obtain ⟨p_out, hrp_out, hp_out⟩ := tagWrap_elim hfn_call
  let k_proj := LLLTerm.lam (.bang F) (.lam (.bang F) (.lam (.para F)
    (.weakenBang (.var 2) (.weakenBang (.var 1) (.var 0)))))
  have hck_proj : closedAt 0 k_proj = true := by simp [k_proj, closedAt]
  let Q_fin : List (Option Bool) → LLLTerm → Prop :=
    fun tg_f t_f => ∃ body_nf, ReducesTo t_f body_nf ∧ CleanWordInner w tg_f body_nf
  have hBack_fin : BackClosed Q_fin := fun _ _ _ hr ⟨nf, hrf, hcl⟩ => ⟨nf, reduces_trans hr hrf, hcl⟩
  have hCont_fin : ∀ tg0 i b, Q_fin ((tg0[i]?).join :: (tg0[i]?).join :: tg0) b →
      Q_fin tg0 (.contractBang (.var i) b) :=
    fun tg0 i b ⟨nf, hrb, hcl⟩ => ⟨.contractBang (.var i) nf, reduces_contractBody hrb, .contract i hcl⟩
  have h_kproj : TagWrap [some true, some false] (.app p_out k_proj) Q_fin := by
    have hk_spec : ∀ (tg'' : List (Option Bool)) (ρ'' : Nat → Nat) (i0 i1 : Nat) (acc : LLLTerm),
        TagRen [some true, some false] tg'' ρ'' →
        (tg''[i0]?).join = some false → (tg''[i1]?).join = some true →
        CleanAcc w tg'' acc →
        TagWrap tg'' (.app (.app (.app (rename ρ'' k_proj) (.var i0)) (.var i1)) acc) Q_fin := by
      intro tg'' ρ'' i0 i1 acc _ hi0 hi1 ⟨vs, hvs_len, hvs_tags, hacc_eq⟩
      subst hacc_eq
      rw [rename_closed0 hck_proj]
      have ho0 : occCount 0 (.lam (.bang F) (.lam (.para F)
          (.weakenBang (.var 2) (.weakenBang (.var 1) (.var 0))))) ≤ 1 := by simp [occCount]
      have h1 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var i0) ho0)
      have hs1 : substTop (.var i0) (.lam (.bang F) (.lam (.para F)
          (.weakenBang (.var 2) (.weakenBang (.var 1) (.var 0))))) =
          .lam (.bang F) (.lam (.para F)
            (.weakenBang (.var (i0 + 2)) (.weakenBang (.var 1) (.var 0)))) := by
        simp [substTop, subst, liftSubst, rename]
      have ho1 : occCount 0 (.lam (.para F)
          (.weakenBang (.var (i0 + 2)) (.weakenBang (.var 1) (.var 0)))) ≤ 1 := by
        simp [occCount]
      have h2 := reduces_single (LLLStep.betaLolli (.bang F) _ (.var i1) ho1)
      have hs2 : substTop (.var i1) (.lam (.para F)
          (.weakenBang (.var (i0 + 2)) (.weakenBang (.var 1) (.var 0)))) =
          .lam (.para F) (.weakenBang (.var (i0 + 1)) (.weakenBang (.var (i1 + 1)) (.var 0))) := by
        simp [substTop, subst, liftSubst, rename]
      have ho2 : occCount 0 (.weakenBang (.var (i0 + 1)) (.weakenBang (.var (i1 + 1)) (.var 0))) ≤ 1 := by
        simp [occCount]
      have h3 := reduces_single (LLLStep.betaLolli (.para F) _
        (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length))) ho2)
      have hs3 : substTop (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length)))
          (.weakenBang (.var (i0 + 1)) (.weakenBang (.var (i1 + 1)) (.var 0))) =
          .weakenBang (.var i0) (.weakenBang (.var i1) (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length)))) := by
        simp [substTop, subst]
      have hr_kp : ReducesTo (.app (.app (.app k_proj (.var i0)) (.var i1))
          (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length))))
          (.weakenBang (.var i0) (.weakenBang (.var i1)
            (.paraProm (vs.map .var) (.lam X (chainApps 1 w.length))))) :=
        reduces_trans (reduces_appL (reduces_appL (hs1 ▸ h1)))
          (reduces_trans (reduces_appL (hs2 ▸ h2)) (hs3 ▸ h3))
      exact .base ⟨_, hr_kp, .weaken i0 (.weaken i1 (.chain w vs tg'' X hvs_len hvs_tags))⟩
    have hp_use := hp_out Q_fin hBack_fin hCont_fin [some true, some false] (fun i => i) k_proj
      (fun _ => rfl) hck_proj hk_spec
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hp_use
  obtain ⟨_, hr_q, body_nf, hr_bnf, h_bnf⟩ := tagWrap_elim h_kproj
  have ho_proj : occCount 0 (.app (.var 0) k_proj) ≤ 1 := by
    simp [occCount, occCount_eq_zero_closed.1 _ hck_proj (Nat.zero_le _)]
  have h_sub_proj : substTop p_out (.app (.var 0) k_proj) = .app p_out k_proj := by
    simp [substTop, subst, subst_closed0 hck_proj]
  have hr_proj : ReducesTo (.app (projEmitBit X) p_out) (.app p_out k_proj) :=
    h_sub_proj ▸ reduces_single (LLLStep.betaLolli (GammaOutTy X) _ p_out ho_proj)
  have h_body_red : ReducesTo (.paraProm [.var 0, .var 1, fn_para]
      (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))))
      (.paraProm [.var 0, .var 1] body_nf) := by
    have ho_sp : occCount 2 (.app (projEmitBit X)
        (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hcp (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ hci (Nat.zero_le _)]
    have hsp0 := reduces_single (LLLStep.betaParaPara [.var 0, .var 1] [] [] fn
      (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0))))
      ho_sp (fun _ hi => absurd hi (Nat.not_lt_zero _)) hcfn)
    have hsub_sp : substSplice 2 0 fn
        (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))) =
        .app (projEmitBit X) (.app fn (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0))) := by
      simp [substSplice, subst, subst_closed0 hcp, subst_closed0 hci, rename_closed0 hcfn]
    have hr_sp : ReducesTo (.paraProm [.var 0, .var 1, fn_para]
        (.app (projEmitBit X) (.app (.var 2) (.app (.app (initEmitCPSFn X) (.var 1)) (.var 0)))))
        (.paraProm [.var 0, .var 1] (.app (projEmitBit X) (.app fn initCPS))) :=
      reduces_trans (reduces_paraPromHead (vs₁ := [.var 0, .var 1]) (vs₂ := []) hrfn)
        (reduces_trans (hsub_sp ▸ hsp0) (reduces_paraPromBody (reduces_appR (reduces_appR hr_init))))
    exact reduces_trans hr_sp (reduces_paraPromBody
      (reduces_trans (reduces_appR (reduces_trans (reduces_appL hrfn') hrp_out))
        (reduces_trans hr_proj (reduces_trans hr_q hr_bnf))))
  refine ⟨_, reduces_trans hb1 (reduces_tLam (reduces_lam (reduces_lam h_body_red))),
    ⟨body_nf, rfl, h_bnf⟩⟩

private theorem reduces_tyShiftTerm {a b : LLLTerm} (h : ReducesTo a b) :
    ReducesTo (tyShiftTerm a) (tyShiftTerm b) :=
  let ⟨k, hs⟩ := h
  ⟨k, lllSteps_tySubstTerm _ hs⟩

private theorem tySubstTerm_wordAt0Clean (σ : Nat → LLLTy) :
    tySubstTerm σ wordAt0Clean = wordAt0Clean := by
  simp [wordAt0Clean, projEmitBit, stepEmitBit, kStepEmit, initEmitCPSFn, tySubstTerm,
    tySubstTermOpt, tySubstTermList, tySubst, tySubst_wordLLL_loc, tySubst_bangIter,
    tySubst_gammaOutTy, tySubst_kOutTy, liftTySubst, rename]

private theorem tySubstTerm_wordParaToAtClean :
    ∀ (M : Nat) (σ : Nat → LLLTy), tySubstTerm σ (wordParaToAtClean M) = wordParaToAtClean M
  | 0, σ => tySubstTerm_wordAt0Clean σ
  | M + 1, σ => by
      have hren : rename (· + 3) (wordParaToAtClean M) = wordParaToAtClean M :=
        rename_closed0 (hasLLLType_closed_zero (wordParaToAtClean_hasType M)) _
      simp [wordParaToAtClean, hren, tySubstTerm, tySubstTermList, tySubst, tySubst_paraIter,
        tySubst_wordLLL_loc, tySubst_bangIter, liftTySubst, tySubstTerm_wordParaToAtClean M]

/-- Every `RepresentsWordPara M w t` reduces under `wordParaToAtClean M` to an
`LLLStep`-normal form witnessing `w`. -/
theorem wordParaToAtClean_clean : ∀ (M : Nat) {w : LLLWord} {t : LLLTerm},
    closedAt 0 t = true → RepresentsWordPara M w t →
    ∃ nf, ReducesTo (.app (wordParaToAtClean M) t) nf ∧ WordAtCleanNF M w nf
  | 0, w, t, _, ht => by
      obtain ⟨nf0, hr0, hc0, hw0⟩ := tagWrap_elim ht
      obtain ⟨nf, hr, hwnf⟩ := wordAt0Clean_spec hc0 hw0
      exact ⟨nf, reduces_trans (reduces_appR hr0) hr, hwnf⟩
  | M + 1, w, t, hct, ht => by
      obtain ⟨y_m, hcy_m, hry_m, hy_m⟩ := ht [] (fun i => i) (fun _ => rfl)
      simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hry_m
      obtain ⟨nf_m, hr_m, ⟨body_m, hnf_m_eq, hcl_m⟩⟩ := wordParaToAtClean_clean M hcy_m hy_m
      let F := LLLTy.lolli (.tvar 0) (.tvar 0)
      have hcw_m := hasLLLType_closed_zero (wordParaToAtClean_hasType M)
      have hct_s : closedAt 0 (tyShiftTerm t) = true := by
        rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hct
      have hcy_s : closedAt 0 (tyShiftTerm y_m) = true := by
        rw [tyShiftTerm, closedAt_tySubstTerm_all.1]; exact hcy_m
      have hb1 : ReducesTo (.app (wordParaToAtClean (M + 1)) t)
          (.tLam (.lam (bangIter (M + 3) F) (.lam (bangIter (M + 3) F)
            (.paraProm [.var 0, .var 1, tyShiftTerm t]
              (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0)))))) := by
        cases wordParaToAtClean_hasType (M + 1) with | lolliI h0 =>
        have hocc := hasLLLType_occCount_le_one h0 0
        have hren3 : rename (· + 3) (wordParaToAtClean M) = wordParaToAtClean M :=
          rename_closed0 hcw_m (· + 3)
        have hbody : (match wordParaToAtClean (M + 1) with | .lam _ b => b | _ => .unitVal) =
            .tLam (.lam (bangIter (M + 3) F) (.lam (bangIter (M + 3) F)
              (.paraProm [.var 0, .var 1, .var 2]
                (.app (.app (.tApp (.app (rename (· + 3) (wordParaToAtClean M)) (.var 2))
                  (.tvar 0)) (.var 1)) (.var 0))))) := rfl
        have hsub : substTop t (match wordParaToAtClean (M + 1) with | .lam _ b => b | _ => .unitVal) =
            .tLam (.lam (bangIter (M + 3) F) (.lam (bangIter (M + 3) F)
              (.paraProm [.var 0, .var 1, tyShiftTerm t]
                (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0))))) := by
          rw [hbody, hren3]
          simp [substTop, subst, substList, liftSubst, rename, rename_closed0 hct_s]
        exact hsub ▸ reduces_single (LLLStep.betaLolli (paraIter (M + 1) WordLLL) _ t hocc)
      have hry_ms : ReducesTo (tyShiftTerm t) (.paraProm [] (tyShiftTerm y_m)) :=
        reduces_tyShiftTerm hry_m
      have h_peel : ReducesTo (.paraProm [.var 0, .var 1, tyShiftTerm t]
          (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0)))
          (.paraProm [.var 0, .var 1]
            (.app (.app (.tApp (.app (wordParaToAtClean M) (tyShiftTerm y_m)) (.tvar 0)) (.var 1)) (.var 0))) := by
        have ho_sp : occCount 2
            (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0)) ≤ 1 := by
          simp [occCount, occCount_eq_zero_closed.1 _ hcw_m (Nat.zero_le _)]
        have hsp := reduces_single (LLLStep.betaParaPara [.var 0, .var 1] [] [] (tyShiftTerm y_m)
          (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0))
          ho_sp (fun _ hi => absurd hi (Nat.not_lt_zero _)) hcy_s)
        have hsub_sp : substSplice 2 0 (tyShiftTerm y_m)
            (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0)) =
            .app (.app (.tApp (.app (wordParaToAtClean M) (tyShiftTerm y_m)) (.tvar 0)) (.var 1)) (.var 0) := by
          simp [substSplice, subst, subst_closed0 hcw_m, rename_closed0 hcy_s]
        exact reduces_trans (reduces_paraPromHead (vs₁ := [.var 0, .var 1]) (vs₂ := []) hry_ms)
          (hsub_sp ▸ hsp)
      have hr_ms : ReducesTo (.app (wordParaToAtClean M) (tyShiftTerm y_m)) (tyShiftTerm nf_m) := by
        simpa [tyShiftTerm, tySubstTerm, tySubstTerm_wordParaToAtClean M] using reduces_tyShiftTerm hr_m
      have h_tapp : ReducesTo (.tApp (tyShiftTerm nf_m) (.tvar 0))
          (.lam (bangIter (M + 2) F) (.lam (bangIter (M + 2) F)
            (.paraProm [.var 0, .var 1] body_m))) := by
        rw [hnf_m_eq]
        have hs : tySubstTermTop (.lam (bangIter (M + 2) F) (.lam (bangIter (M + 2) F)
            (.paraProm [.var 0, .var 1]
              (tySubstTerm (liftTySubst (fun x => .tvar (x + 1))) body_m)))) (.tvar 0) =
            .lam (bangIter (M + 2) F) (.lam (bangIter (M + 2) F)
              (.paraProm [.var 0, .var 1] body_m)) := by
          dsimp only [tySubstTermTop]
          simp only [tySubstTerm, tySubstTermList, tySubst, tySubst_bangIter, F]
          refine congrArg (LLLTerm.lam _) (congrArg (LLLTerm.lam _)
            (congrArg (LLLTerm.paraProm [.var 0, .var 1]) ?_))
          rw [tySubstTerm_comp_all.1]
          exact (tySubstTerm_congr_all.1 body_m (show ∀ x, tySubst (fun | 0 => .tvar 0 | n + 1 => .tvar n)
              (liftTySubst (fun y => .tvar (y + 1)) x) = LLLTy.tvar x from
            fun | 0 => rfl | _ + 1 => rfl)).trans (tySubstTerm_id_all.1 body_m)
        simpa [tyShiftTerm, tySubstTerm, tySubstTermList, tySubst, tySubst_bangIter, F] using
          hs ▸ reduces_single (LLLStep.betaForall _ (.tvar 0))
      have ho_v1 : occCount 0 (.lam (bangIter (M + 2) F) (.paraProm [.var 0, .var 1] body_m)) ≤ 1 := by
        simp [occCount, occCountList]
      have h_v1 := reduces_single (LLLStep.betaLolli (bangIter (M + 2) F) _ (.var 1) ho_v1)
      have hs_v1 : substTop (.var 1) (.lam (bangIter (M + 2) F) (.paraProm [.var 0, .var 1] body_m)) =
          .lam (bangIter (M + 2) F) (.paraProm [.var 0, .var 2] body_m) := by
        simp [substTop, subst, substList, liftSubst, rename]
      have ho_v0 : occCount 0 (.paraProm [.var 0, .var 2] body_m) ≤ 1 := by
        simp [occCount, occCountList]
      have h_v0 := reduces_single (LLLStep.betaLolli (bangIter (M + 2) F) _ (.var 0) ho_v0)
      have hs_v0 : substTop (.var 0) (.paraProm [.var 0, .var 2] body_m) =
          .paraProm [.var 0, .var 1] body_m := by
        simp [substTop, subst, substList]
      have h_body : ReducesTo (.paraProm [.var 0, .var 1, tyShiftTerm t]
          (.app (.app (.tApp (.app (wordParaToAtClean M) (.var 2)) (.tvar 0)) (.var 1)) (.var 0)))
          (.paraProm [.var 0, .var 1] (.paraProm [.var 0, .var 1] body_m)) :=
        reduces_trans h_peel (reduces_paraPromBody
          (reduces_trans (reduces_appL (reduces_appL (reduces_trans (reduces_tApp hr_ms) h_tapp)))
            (reduces_trans (reduces_appL (hs_v1 ▸ h_v1)) (hs_v0 ▸ h_v0))))
      refine ⟨_, reduces_trans hb1 (reduces_tLam (reduces_lam (reduces_lam h_body))),
        ⟨.paraProm [.var 0, .var 1] body_m, rfl, .paraWrap hcl_m⟩⟩

/-- Complete extraction theorem: `wordParaToAtClean M` normalizes any `RepresentsWordPara M w t`
to an `LLLStep`-normal form whose `decodeWordLLL` equals `w`. -/
theorem wordParaToAtClean_decode (M : Nat) {w : LLLWord} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsWordPara M w t) :
    ∃ nf, ReducesTo (.app (wordParaToAtClean M) t) nf ∧ NormalForm LLLStep nf ∧
      decodeWordLLL nf = w := by
  obtain ⟨nf, hr, hwnf⟩ := wordParaToAtClean_clean M hct ht
  exact ⟨nf, hr, wordAtCleanNF_normalForm hwnf, wordAtCleanNF_decode hwnf⟩

end PNP.LightLinearLogic
