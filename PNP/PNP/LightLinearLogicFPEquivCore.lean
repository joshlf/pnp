/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicPolyClock
import PNP.SoftLinearLogicComplete

/-!
# Intuitionistic Light Linear Logic (`LLL2`): Linear 3-Stack & Clean Output Core

This module builds the cell-conserving three-stack `BinaryMachine` simulation kernel and clean
normal-form word extractor for second-order Light Linear / Light Affine Logic (`LLL2` / `ILAL2`),
bridging `PNP.LightLinearLogicPolyClock` to `PNP.LightLinearLogicFPEquiv` (following Girard 1998,
*Information & Computation* 143(2):175–204, Asperti–Roversi 2002, *TOCL*, Olivier Laurent's
Coq `Yalla`, and Lafont 2004, *Theoretical Computer Science* 318):

1. **Finite Additive Types (`FinLLL`, `SymLLL`, `finCaseClosedLLL`, `discardFinLLL`):**
   Sum-based finite enumerations, linear eliminators, and symbol encodings for `BinaryMachine`.
2. **Paragraph Three-Stack Configurations (`ConfigLLL`, `unpop3LLL`, `configTransLLL`):**
   Polymorphic 3-stack `ConfigLLL Q := ∀ α β, !(StepFnTy α) ⊸ §(ContLLL Q α β) ⊸ §β`,
   cell-conserving unpop/repush combinators, and seven-action transition dispatchers.
3. **Configuration Initialization, Iteration, Word Loading, and Clean Output Extraction:**
   Clocked blank-tape right padding (`initRightPaddedConfigLLL`), CPS-free `seqPara`-based
   `clockToConfigFnLLL` / `wordToConfigFnLLL` preserving `§`-depth, and clean `stepEmitBit`
   normal-form output extraction (`extractWordConfigLLL`, `wordParaToAtClean`).
-/

set_option autoImplicit false

namespace PNP.LightLinearLogic

open PNP.BinaryMachine

/-! ## Section 1: Reduction, Context, Substitution, and Logical-Relation Utilities -/

private theorem reduces_refl (t : LLLTerm) : ReducesTo t t := ⟨0, .refl t⟩

private theorem reduces_single {t t' : LLLTerm} (h : LLLStep t t') : ReducesTo t t' :=
  ⟨1, .step h (.refl t')⟩

private theorem reduces_trans {a b c : LLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) :
    ReducesTo a c := by
  rcases h₁ with ⟨m, hm⟩
  rcases h₂ with ⟨n, hn⟩
  exact ⟨m + n, lllSteps_trans hm hn⟩

private theorem reduces_cong (C : LLLTerm → LLLTerm)
    (hstep : ∀ {a b : LLLTerm}, LLLStep a b → LLLStep (C a) (C b))
    {t t' : LLLTerm} (h : ReducesTo t t') : ReducesTo (C t) (C t') := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl => exact reduces_refl _
  | step hs _ ih => exact reduces_trans (reduces_single (hstep hs)) ih

private theorem reduces_appL {u u' v : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.app u v) (.app u' v) :=
  reduces_cong (·.app v) .stepAppL h

private theorem reduces_appR {u v v' : LLLTerm} (h : ReducesTo v v') :
    ReducesTo (.app u v) (.app u v') :=
  reduces_cong (u.app ·) .stepAppR h

private theorem reduces_app {u u' v v' : LLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.app u v) (.app u' v') :=
  reduces_trans (reduces_appL hu) (reduces_appR hv)

private theorem reduces_tApp {u u' : LLLTerm} {ty : LLLTy} (h : ReducesTo u u') :
    ReducesTo (.tApp u ty) (.tApp u' ty) :=
  reduces_cong (·.tApp ty) .stepTApp h

private theorem reduces_lam {ty : LLLTy} {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.lam ty u) (.lam ty u') :=
  reduces_cong (.lam ty) .stepLam h

private theorem reduces_tLam {u u' : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.tLam u) (.tLam u') :=
  reduces_cong .tLam .stepTLam h

private theorem reduces_pairL {a a' b : LLLTerm} (h : ReducesTo a a') :
    ReducesTo (.pair a b) (.pair a' b) :=
  reduces_cong (·.pair b) .stepPairL h

private theorem reduces_pairR {a b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.pair a b) (.pair a b') :=
  reduces_cong (a.pair ·) .stepPairR h

private theorem reduces_pair {a a' b b' : LLLTerm} (ha : ReducesTo a a') (hb : ReducesTo b b') :
    ReducesTo (.pair a b) (.pair a' b') :=
  reduces_trans (reduces_pairL ha) (reduces_pairR hb)

private theorem reduces_letPairL {s s' b : LLLTerm} (h : ReducesTo s s') :
    ReducesTo (.letPair s b) (.letPair s' b) :=
  reduces_cong (·.letPair b) .stepLetPairL h

private theorem reduces_weakenBody {s b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.weakenBang s b) (.weakenBang s b') :=
  reduces_cong (.weakenBang s) .stepWeakenBody h

private theorem reduces_contractBody {s b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.contractBang s b) (.contractBang s b') :=
  reduces_cong (.contractBang s) .stepContractBody h

private theorem reduces_paraPromHead {a a' : LLLTerm} {vs₁ vs₂ : List LLLTerm} {b : LLLTerm}
    (h : ReducesTo a a') :
    ReducesTo (.paraProm (vs₁ ++ a :: vs₂) b) (.paraProm (vs₁ ++ a' :: vs₂) b) := by
  have hstep : ∀ {u u' : LLLTerm} (pre : List LLLTerm),
      LLLStep u u' → LLLStepList (pre ++ u :: vs₂) (pre ++ u' :: vs₂) := by
    intro u u' pre hs
    induction pre with
    | nil => exact .head hs
    | cons _ _ ih => exact .tail ih
  exact reduces_cong (fun t => .paraProm (vs₁ ++ t :: vs₂) b)
    (fun hs => .stepParaPromArgs (hstep vs₁ hs)) h

private theorem reduces_paraPromBody {args : List LLLTerm} {b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.paraProm args b) (.paraProm args b') :=
  reduces_cong (.paraProm args) (fun hs => .stepParaPromBody hs) h

private theorem reduces_rename (ρ : Nat → Nat) {t t' : LLLTerm} (h : ReducesTo t t') :
    ReducesTo (rename ρ t) (rename ρ t') := by
  rcases h with ⟨n, hn⟩
  induction hn with
  | refl => exact reduces_refl _
  | step hs _ ih => exact reduces_trans (reduces_single (lllStep_rename.1 hs ρ)) ih

private theorem occCount_eq_zero_closed :
    (∀ (t : LLLTerm) {k x : Nat}, closedAt k t = true → k ≤ x → occCount x t = 0) ∧
    (∀ (o : Option LLLTerm) {k x : Nat}, closedAtOpt k o = true → k ≤ x → occCountOpt x o = 0) ∧
    (∀ (ts : List LLLTerm) {k x : Nat}, closedAtList k ts = true → k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y k x hk hx
    simp only [closedAt, decide_eq_true_eq] at hk
    have hne : x ≠ y := Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hx)
    simp [occCount, hne]
  · intro _ _ _ _
    rfl
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih k x hk hx
    exact ih hk (Nat.succ_le_succ hx)
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (Nat.succ_le_succ (Nat.succ_le_succ hx))]
  · intro _ _ ih k x hk hx
    exact ih hk hx
  · intro _ _ ih k x hk hx
    exact ih hk hx
  · intro _ _ _ _ ih1 ih2 _ _ k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ ih k x hk hx
    exact ih hk hx
  · intro _ _ ih k x hk hx
    exact ih hk hx
  · intro _ _ ih _ k x hk hx
    exact ih hk hx
  · intro _ _ ih _ k x hk hx
    exact ih hk hx
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (Nat.succ_le_succ (Nat.succ_le_succ hx))]
  · intro _ _ _ _
    rfl
  · intro _ ih k x hk hx
    exact ih hk hx
  · intro _ _ _ _
    rfl
  · intro _ _ ih1 ih2 k x hk hx
    simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 hk.1 hx, ih2 hk.2 hx]

private theorem hasLLLType_closed_zero {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    closedAt 0 t = true :=
  (hasLLLType_occ_closed.1 ht).2

private theorem hasLLLType_occCount_le_one {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType Γ t A) (x : Nat) : occCount x t ≤ 1 := by
  have h := (hasLLLType_occ_closed.1 ht).1 x
  cases hgx : Γ[x]? with
  | none =>
      simp [hgx, lllSlotWt] at h
      omega
  | some o =>
      cases o <;> simp [hgx, lllSlotWt] at h <;> omega

private theorem hasLLLType_closed_weaken {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) : HasLLLType Γ t A := by
  have hr := rename_closed0 (hasLLLType_closed_zero ht) (· + Γ.length)
  simpa [List.append_nil, hr] using ht.padPrefix Γ

private theorem hasLLLType_closed_subst {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) (σ : Nat → LLLTerm) : subst σ t = t :=
  subst_closed0 (hasLLLType_closed_zero ht) σ

private theorem hasLLLType_closed_rename {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) (ρ : Nat → Nat) : rename ρ t = t :=
  rename_closed0 (hasLLLType_closed_zero ht) ρ

private theorem ctxSplit_none_left_core : ∀ Γ : LinCtx, CtxSplit (Γ.map (fun _ => none)) Γ Γ
  | [] => .nil
  | o :: rest => .cons (match o with | none => .none | some ty => .right ty)
      (ctxSplit_none_left_core rest)

private theorem hasLLLType_closed_app {Γ : LinCtx} {f a : LLLTerm} {A B : LLLTy}
    (hf : HasLLLType [] f (.lolli A B)) (ha : HasLLLType Γ a A) :
    HasLLLType Γ (.app f a) B :=
  .lolliE (ctxSplit_none_left_core Γ) (hasLLLType_closed_weaken hf) ha

private theorem hasLLLType_closed_app2 {Γ : LinCtx} {f a b : LLLTerm} {A B C : LLLTy}
    (hf : HasLLLType [] f (.lolli A (.lolli B C)))
    {Γ₁ Γ₂ : LinCtx} (hs : CtxSplit Γ₁ Γ₂ Γ)
    (ha : HasLLLType Γ₁ a A) (hb : HasLLLType Γ₂ b B) :
    HasLLLType Γ (.app (.app f a) b) C :=
  .lolliE hs (hasLLLType_closed_app hf ha) hb

private theorem maskCtx_allTrue : ∀ Γ : LinCtx, maskCtx Γ (fun _ => true) = Γ
  | [] => rfl
  | o :: Γ => congrArg (o :: ·) (maskCtx_allTrue Γ)

private theorem ctxSplit_mask :
    ∀ (Γ : LinCtx) (m₁ m₂ m : Nat → Bool),
      (∀ i < Γ.length, m₁ i = true → m₂ i = false) →
      (∀ i < Γ.length, (m₁ i || m₂ i) = m i) →
      CtxSplit (maskCtx Γ m₁) (maskCtx Γ m₂) (maskCtx Γ m)
  | [], _, _, _, _, _ => .nil
  | o :: rest, m₁, m₂, m, hdisj, hunion => by
      have h0d := hdisj 0 (Nat.zero_lt_succ _)
      have h0u := hunion 0 (Nat.zero_lt_succ _)
      have htl := ctxSplit_mask rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1))
        (fun i => m (i + 1))
        (fun i hi => hdisj (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hunion (i + 1) (Nat.succ_lt_succ hi))
      refine .cons ?_ htl
      cases o with
      | none =>
          simp only [ite_self]
          exact .none
      | some A =>
          cases hm1 : m₁ 0 <;> cases hm2 : m₂ 0
          · simp only [hm1, hm2, Bool.false_or] at h0u
            simp [← h0u]
            exact .none
          · simp only [hm1, hm2, Bool.false_or] at h0u
            simp [← h0u]
            exact .right A
          · simp only [hm1, hm2, Bool.true_or] at h0u
            simp [← h0u]
            exact .left A
          · exact absurd (h0d hm1) (by simp [hm2])

private theorem hasLLLType_mask_var :
    ∀ (Γ : LinCtx) (m : Nat → Bool) (i : Nat) (A : LLLTy),
      Γ[i]? = some (some A) → (∀ j < Γ.length, m j = (j == i)) →
      HasLLLType (maskCtx Γ m) (.var i) A
  | [], _, _, _, hget, _ => by simp at hget
  | _ :: rest, m, 0, A, hget, hm => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      have hm0 : m 0 = true := by simpa using hm 0 (Nat.zero_lt_succ _)
      simpa [maskCtx, hm0] using HasLLLType.var (i := 0) rfl
  | _ :: rest, m, i + 1, A, hget, hm => by
      have ih := hasLLLType_mask_var rest (fun j => m (j + 1)) i A hget fun j hj => by
        simpa using hm (j + 1) (Nat.succ_lt_succ hj)
      have hm0 : m 0 = false := by simpa using hm 0 (Nat.zero_lt_succ _)
      simpa [maskCtx, hm0, rename] using ih.padPrefix [none]

private theorem tagWrap_rename {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hR : TagRenInv R) (hρ : TagRen tags tags' ρ)
    (hw : TagWrap tags t R) : TagWrap tags' (rename ρ t) R := by
  induction hw with
  | base h => exact .base (hR _ _ ρ _ hρ h)
  | step hr _ ih => exact .step (reduces_rename ρ hr) (ih hR)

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

private theorem tagWrap_bind_letPair {Q R : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {s b : LLLTerm} (hs : TagWrap tags s Q)
    (hk : ∀ s', Q tags s' → TagWrap tags (.letPair s' b) R) :
    TagWrap tags (.letPair s b) R := by
  obtain ⟨s', hrs, hqs⟩ := tagWrap_elim hs
  exact .step (reduces_letPairL hrs) (hk s' hqs)

private theorem evalParaL_flatten {Q : List (Option Bool) → LLLTerm → Prop} (hQ : TagRenInv Q) :
    ∀ (a b : Nat) {tags : List (Option Bool)} {t : LLLTerm},
      EvalParaL a (fun _ u => closedAt 0 u = true ∧ EvalParaL b Q [] u) tags t →
      EvalParaL (a + b) Q tags t
  | 0, b, tags, t, h => by
      obtain ⟨u, hru, hcu, hu⟩ := tagWrap_elim h
      have hu' : EvalParaL b Q tags u := by
        have htr := evalParaL_tagRenInv b hQ [] tags (· + tags.length) u (fun i => by simp) hu
        rwa [rename_closed0 hcu] at htr
      simpa [Nat.zero_add] using evalParaL_backClosed b Q tags t u hru hu'
  | a + 1, b, tags, t, h => by
      rw [Nat.succ_add]
      intro tags' ρ hρ
      obtain ⟨v, hcv, hrv, hv⟩ := h tags' ρ hρ
      exact ⟨v, hcv, hrv, evalParaL_flatten hQ a b hv⟩

private theorem reduces_paraProm_peel_para0 {b₀ b : LLLTerm} {vs : List LLLTerm}
    (hb0 : closedAt 0 b₀ = true) (hocc : occCount 0 b ≤ 1) :
    ReducesTo (.paraProm (.paraProm [] b₀ :: vs) b) (.paraProm vs (substTop b₀ b)) := by
  have h : LLLStep (.paraProm ([] ++ [.paraProm [] b₀] ++ vs) b)
      (.paraProm ([] ++ [] ++ vs) (substSplice [].length [].length b₀ b)) :=
    .betaParaPara [] vs [] b₀ b hocc (fun _ hi => by cases hi) hb0
  have hsp : substSplice 0 0 b₀ b = substTop b₀ b := by
    dsimp only [substSplice, substTop]
    apply subst_congr_all.1
    intro x
    cases x with
    | zero => simp [rename_closed0 hb0]
    | succ _ => simp
  simpa [hsp] using reduces_single h

private theorem reduces_paraProm_peel_para2 {a₀ a₁ b : LLLTerm}
    (ha0 : closedAt 0 a₀ = true) (ha1 : closedAt 0 a₁ = true)
    (ho0 : occCount 0 b ≤ 1) (ho1 : occCount 1 b ≤ 1) :
    ReducesTo (.paraProm [.paraProm [] a₀, .paraProm [] a₁] b)
      (.paraProm [] (substTop a₁ (substTop a₀ b))) := by
  have h1 := reduces_paraProm_peel_para0 (vs := [.paraProm [] a₁]) ha0 ho0
  have hocc_sub : occCount 0 (substTop a₀ b) ≤ 1 := by
    have h := occCount_substTop_le a₀ b 0
    have ha0z : occCount 0 a₀ = 0 := occCount_eq_zero_closed.1 a₀ ha0 (Nat.zero_le 0)
    rw [ha0z, Nat.mul_zero, Nat.zero_add] at h
    exact Nat.le_trans h ho1
  have h2 := reduces_paraProm_peel_para0 (vs := []) ha1 hocc_sub
  exact reduces_trans h1 h2

private theorem liftRen_zero' (ρ : Nat → Nat) : liftRen 0 ρ = ρ := by
  funext x
  cases x <;> simp [liftRen]

private theorem liftRen_add' (a b : Nat) (ρ : Nat → Nat) : liftRen a (liftRen b ρ) = liftRen (a + b) ρ := by
  funext x
  simp only [liftRen]
  by_cases hx : x < a
  · simp [hx, show x < a + b by omega]
  · by_cases hx' : x - a < b
    · simp [hx, hx', show x < a + b by omega]
      omega
    · simp only [hx, hx', ↓reduceIte, show ¬ x < a + b by omega]
      have hd : x - a - b = x - (a + b) := by omega
      rw [hd]
      omega

private theorem rename_add_add (a b : Nat) (t : LLLTerm) :
    rename (· + a) (rename (· + b) t) = rename (· + (a + b)) t := by
  rw [rename_comp_all.1]
  exact rename_congr_all.1 t fun _ => by simp only [Function.comp_apply]; omega

private theorem occCount_ren_add_go (k : Nat) : ∀ (t : LLLTerm) (c j : Nat),
    c ≤ j → j < c + k → occCount j (rename (liftRen c (· + k)) t) = 0 := by
  have h :
      (∀ (t : LLLTerm) (c j : Nat), c ≤ j → j < c + k →
        occCount j (rename (liftRen c (· + k)) t) = 0) ∧
      (∀ (o : Option LLLTerm) (c j : Nat), c ≤ j → j < c + k →
        occCountOpt j (renameOpt (liftRen c (· + k)) o) = 0) ∧
      (∀ (ts : List LLLTerm) (c j : Nat), c ≤ j → j < c + k →
        occCountList j (renameList (liftRen c (· + k)) ts) = 0) := by
    refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x c j hc hj
      simp only [rename, occCount, liftRen]
      by_cases hxc : x < c
      · have hne : j ≠ x := by omega
        simp [hxc, beq_iff_eq, hne]
      · have hne : j ≠ x - c + k + c := by omega
        simp [hxc, beq_iff_eq, hne]
    · intro _ _ _ _
      rfl
    · intro _ _ ih1 ih2 c j hc hj
      simp [rename, occCount, ih1 c j hc hj, ih2 c j hc hj]
    · intro _ _ ih c j hc hj
      simp only [rename, occCount, liftRen_add', Nat.add_comm 1 c]
      exact ih (c + 1) (j + 1) (by omega) (by omega)
    · intro _ _ ih1 ih2 c j hc hj
      simp [rename, occCount, ih1 c j hc hj, ih2 c j hc hj]
    · intro _ _ ih1 ih2 c j hc hj
      simp [rename, occCount, ih1 c j hc hj, ih2 c j hc hj]
    · intro _ _ ih1 ih2 c j hc hj
      simp only [rename, occCount, liftRen_add', Nat.add_comm 2 c]
      simp [ih1 c j hc hj, ih2 (c + 2) (j + 2) (by omega) (by omega)]
    · intro _ _ ih c j hc hj
      exact ih c j hc hj
    · intro _ _ ih c j hc hj
      exact ih c j hc hj
    · intro _ _ _ _ ihs ihe _ _ c j hc hj
      simp [rename, occCount, ihs c j hc hj, ihe c j hc hj]
    · intro _ ih c j hc hj
      exact ih c j hc hj
    · intro _ _ ih c j hc hj
      exact ih c j hc hj
    · intro _ _ iho _ c j hc hj
      exact iho c j hc hj
    · intro _ _ iha _ c j hc hj
      exact iha c j hc hj
    · intro _ _ ih1 ih2 c j hc hj
      simp [rename, occCount, ih1 c j hc hj, ih2 c j hc hj]
    · intro _ _ ih1 ih2 c j hc hj
      simp only [rename, occCount, liftRen_add', Nat.add_comm 2 c]
      simp [ih1 c j hc hj, ih2 (c + 2) (j + 2) (by omega) (by omega)]
    · intro _ _ _ _
      rfl
    · intro _ ih c j hc hj
      exact ih c j hc hj
    · intro _ _ _ _
      rfl
    · intro _ _ ih1 ih2 c j hc hj
      simp [renameList, occCountList, ih1 c j hc hj, ih2 c j hc hj]
  exact h.1

private theorem occCount_ren_add_zero (k : Nat) (t : LLLTerm) (i : Nat) (hi : i < k) :
    occCount i (rename (· + k) t) = 0 := by
  have h := occCount_ren_add_go k t 0 i (Nat.zero_le i) (by omega)
  rwa [liftRen_zero'] at h

private theorem liftSubst_add' (a b : Nat) (σ : Nat → LLLTerm) :
    liftSubst a (liftSubst b σ) = liftSubst (a + b) σ := by
  funext x
  simp only [liftSubst]
  by_cases hx : x < a
  · simp [hx, show x < a + b by omega]
  · by_cases hx' : x - a < b
    · simp [hx, hx', show x < a + b by omega, rename]
      omega
    · simp only [hx, hx', ↓reduceIte, show ¬ x < a + b by omega,
        show x - a - b = x - (a + b) by omega, rename_comp_all.1]
      congr 1
      funext z
      simp only [Function.comp_apply]
      omega

private theorem subst_pref_zero (m : Nat) (vs : List LLLTerm) (hm : vs.length = m) (t : LLLTerm) :
    substPrefix vs (rename (· + m) t) = t := by
  rw [substPrefix, subst_rename_all.1]
  refine (subst_congr_all.1 t fun x => ?_).trans (subst_id_all.1 t)
  simp [hm, show ¬ x + m < m by omega]

private theorem substTop_rename_succ (c t : LLLTerm) :
    substTop c (rename (· + 1) t) = t := by
  rw [substTop, subst_rename_all.1]
  exact (subst_congr_all.1 t fun _ => rfl).trans (subst_id_all.1 t)

/-- Multi-argument curried application `appArgs f [a₁, ..., aₙ] = (... ((f a₁) a₂) ...) aₙ`. -/
def appArgs : LLLTerm → List LLLTerm → LLLTerm
  | f, [] => f
  | f, a :: as => appArgs (.app f a) as

/-- Multi-lambda telescope `wrapLams tys b` binding `tys` in order outside `b`. -/
def wrapLams : List LLLTy → LLLTerm → LLLTerm
  | [], b => b
  | ty :: tys, b => .lam ty (wrapLams tys b)

private theorem subst_wrapLams (σ : Nat → LLLTerm) (tys : List LLLTy) (b : LLLTerm) :
    subst σ (wrapLams tys b) = wrapLams tys (subst (liftSubst tys.length σ) b) := by
  induction tys generalizing σ with
  | nil =>
      simp only [wrapLams, List.length_nil]
      refine subst_congr_all.1 b fun x => ?_
      simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero]
      exact (rename_id_all.1 _).symm
  | cons ty tys ih =>
      simp only [wrapLams, subst, List.length_cons, ih, liftSubst_add', Nat.add_comm tys.length 1]

private theorem rename_wrapLams (ρ : Nat → Nat) (tys : List LLLTy) (b : LLLTerm) :
    rename ρ (wrapLams tys b) = wrapLams tys (rename (liftRen tys.length ρ) b) := by
  induction tys generalizing ρ with
  | nil => simp [wrapLams, liftRen_zero']
  | cons ty tys ih =>
      simp only [wrapLams, rename, List.length_cons, ih, liftRen_add', Nat.add_comm tys.length 1]

private theorem occCount_wrapLams (x : Nat) (tys : List LLLTy) (b : LLLTerm) :
    occCount x (wrapLams tys b) = occCount (x + tys.length) b := by
  induction tys generalizing x with
  | nil => simp [wrapLams]
  | cons ty tys ih =>
      simp only [wrapLams, occCount, List.length_cons, ih]
      congr 1
      omega

private theorem closedAt_wrapLams (k : Nat) (tys : List LLLTy) (b : LLLTerm) :
    closedAt k (wrapLams tys b) = closedAt (k + tys.length) b := by
  induction tys generalizing k with
  | nil => simp [wrapLams]
  | cons ty tys ih =>
      simp only [wrapLams, closedAt, List.length_cons, ih]
      congr 1
      omega

/-- Multi-argument beta reduction for `appArgs (wrapLams tys b) args`. -/
theorem appArgs_wrapLams_red :
    ∀ (args : List LLLTerm) (tys : List LLLTy) (b : LLLTerm),
      args.length = tys.length →
      (∀ i < args.length, occCount i b ≤ 1) →
      ReducesTo (appArgs (wrapLams tys b) args) (substPrefix args.reverse b)
  | [], [], b, _, _ => by
      simp only [appArgs, wrapLams, List.reverse_nil, substPrefix]
      rw [(subst_congr_all.1 b fun x => by simp).trans (subst_id_all.1 b)]
      exact reduces_refl _
  | a :: args, ty :: tys, b, hlen, hocc => by
      have hlen' : args.length = tys.length := by simpa using hlen
      have hsub : substTop a (wrapLams tys b) =
          wrapLams tys (subst (liftSubst tys.length (fun | 0 => a | x + 1 => .var x)) b) :=
        subst_wrapLams _ tys b
      have hb1 : ReducesTo (.app (wrapLams (ty :: tys) b) a)
          (wrapLams tys (subst (liftSubst tys.length (fun | 0 => a | x + 1 => .var x)) b)) := by
        rw [← hsub]
        exact reduces_single (.betaLolli ty (wrapLams tys b) a (by
          rw [occCount_wrapLams, Nat.zero_add]
          simpa [hlen'] using hocc args.length (by simp)))
      have hcong' : ∀ (u u' : LLLTerm) (xs : List LLLTerm), ReducesTo u u' →
          ReducesTo (appArgs u xs) (appArgs u' xs) := by
        intro u u' xs hu
        induction xs generalizing u u' with
        | nil => exact hu
        | cons x xs ih => exact ih (.app u x) (.app u' x) (reduces_appL hu)
      have ih := appArgs_wrapLams_red args tys
        (subst (liftSubst tys.length (fun | 0 => a | x + 1 => .var x)) b) hlen'
        (fun i hi => by
          rw [occCount_subst_lift tys.length _ b (by rw [← hlen']; exact hi)]
          exact hocc i (Nat.lt_succ_of_lt hi))
      refine reduces_trans (hcong' _ _ args hb1) (reduces_trans ih ?_)
      have heq : substPrefix args.reverse
          (subst (liftSubst tys.length (fun | 0 => a | x + 1 => .var x)) b) =
          substPrefix (a :: args).reverse b := by
        rw [substPrefix, substPrefix, subst_comp_all.1]
        refine subst_congr_all.1 b fun x => ?_
        simp only [liftSubst]
        by_cases hx : x < tys.length
        · have hx_r : x < args.reverse.length := by simp [hlen', hx]
          have hx_r2 : x < (a :: args).reverse.length := by
            simp [List.length_reverse, hlen', Nat.lt_succ_of_lt hx]
          simp only [hx, ↓reduceIte, hx_r2, ↓reduceDIte]
          simp only [subst, hx_r, ↓reduceDIte, List.reverse_cons, List.getElem_append_left hx_r]
        · cases hdiff : x - tys.length with
          | zero =>
              have hxeq : x = args.reverse.length := by simp [hlen']; omega
              have hx_r2 : x < (a :: args).reverse.length := by simp [hxeq]
              simp only [hx, ↓reduceIte, hx_r2, ↓reduceDIte]
              have hget : (a :: args).reverse[x]'hx_r2 = a := by
                simp only [List.reverse_cons]
                rw [List.getElem_append_right (by omega)]
                simp [hxeq]
              rw [hget]
              exact subst_pref_zero tys.length args.reverse (by simp [hlen']) a
          | succ z =>
              have hx_ge : ¬ x < (a :: args).reverse.length := by
                simp [List.length_reverse, hlen']
                omega
              have hz_ge : ¬ z + tys.length < args.reverse.length := by simp [hlen']
              simp only [hx, ↓reduceIte, subst, rename, hx_ge, ↓reduceDIte, hz_ge]
              congr 1
              simp [List.length_reverse, hlen']
              omega
      rw [heq]
      exact reduces_refl _


/-! ## Section 2: Finite Additive Types and Symbol Encodings (`FinLLL`, `SymLLL`) -/

/-- Closed linear identity combinator `idLLL A : A ⊸ A`. -/
def idLLL (A : LLLTy) : LLLTerm := .lam A (.var 0)

/-- `idLLL A` has closed type `A ⊸ A`. -/
theorem idLLL_hasType (A : LLLTy) : HasLLLType [] (idLLL A) (.lolli A A) :=
  .lolliI (.var rfl)

private theorem idLLL_red (A : LLLTy) (x : LLLTerm) : ReducesTo (.app (idLLL A) x) x :=
  reduces_single (.betaLolli A (.var 0) x (by decide))

/-- Finite linear sum type `FinLLL n` with `max 1 n` inhabitants (`0, 1 ↦ 1`; `n+2 ↦ 1 ⊕ FinLLL (n+1)`). -/
def FinLLL : Nat → LLLTy
  | 0 => .one
  | 1 => .one
  | n + 2 => .oplus .one (FinLLL (n + 1))

/-- Linear Boolean type `BoolLLL := FinLLL 2 = 1 ⊕ 1`. -/
abbrev BoolLLL : LLLTy := FinLLL 2

/-- Linear 3-symbol tape alphabet `SymLLL := FinLLL 3 = 1 ⊕ (1 ⊕ 1)`. -/
abbrev SymLLL : LLLTy := FinLLL 3

/-- Canonical closed value `finValLLL n i : FinLLL n` for `i < max 1 n`. -/
def finValLLL : Nat → Nat → LLLTerm
  | 0, _ => .unitVal
  | 1, _ => .unitVal
  | n + 2, 0 => .inl (FinLLL (n + 1)) .unitVal
  | n + 2, i + 1 => .inr .one (finValLLL (n + 1) i)

/-- `finValLLL n i` is closed and well-typed of type `FinLLL n`. -/
theorem finValLLL_hasType : ∀ (n i : Nat), HasLLLType [] (finValLLL n i) (FinLLL n)
  | 0, _ => .unitI
  | 1, _ => .unitI
  | _ + 2, 0 => .oplusIL .unitI
  | n + 2, i + 1 => .oplusIR (finValLLL_hasType (n + 1) i)

private theorem tyRename_finLLL (n : Nat) (ρ : Nat → Nat) : tyRename ρ (FinLLL n) = FinLLL n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rfl
      | succ n' =>
          cases n' with
          | zero => rfl
          | succ m =>
              simp only [FinLLL, tyRename]
              exact congrArg (LLLTy.oplus .one) (ih (m + 1) (by omega))

private theorem tySubst_finLLL (n : Nat) (σ : Nat → LLLTy) : tySubst σ (FinLLL n) = FinLLL n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
      cases n with
      | zero => rfl
      | succ n' =>
          cases n' with
          | zero => rfl
          | succ m =>
              simp only [FinLLL, tySubst]
              exact congrArg (LLLTy.oplus .one) (ih (m + 1) (by omega))

/-- Closed linear eliminator `finCaseClosedLLL n br : FinLLL n ⊸ C` dispatching on `FinLLL n`. -/
def finCaseClosedLLL : Nat → (Nat → LLLTerm) → LLLTerm
  | 0, br => .lam .one (.letUnit (.var 0) (br 0))
  | 1, br => .lam .one (.letUnit (.var 0) (br 0))
  | n + 2, br =>
      .lam (FinLLL (n + 2)) (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
        (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)))

/-- `finCaseClosedLLL n br` has type `FinLLL n ⊸ C` when every branch `br i` (`i < max 1 n`) has type `C`. -/
theorem finCaseClosedLLL_hasType :
    ∀ (n : Nat) (C : LLLTy) (br : Nat → LLLTerm),
      (∀ i < max 1 n, HasLLLType [] (br i) C) →
      HasLLLType [] (finCaseClosedLLL n br) (.lolli (FinLLL n) C)
  | 0, _, br, hbr =>
      .lolliI (.unitE (.cons (.left .one) .nil) (.var rfl) (hasLLLType_closed_weaken (hbr 0 (by omega))))
  | 1, _, br, hbr =>
      .lolliI (.unitE (.cons (.left .one) .nil) (.var rfl) (hasLLLType_closed_weaken (hbr 0 (by omega))))
  | n + 2, C, br, hbr => by
      refine .lolliI (.oplusE (Bs := []) (.cons (.left (FinLLL (n + 2))) .nil)
        .nil (.var rfl) ?_ ?_)
      · exact .unitE (.cons (.left .one) .nil) (.var rfl)
          (hasLLLType_closed_weaken (hbr 0 (by omega)))
      · exact hasLLLType_closed_app
          (finCaseClosedLLL_hasType (n + 1) C (fun j => br (j + 1)) (fun j hj => hbr (j + 1) (by omega)))
          (.var rfl)

/-- `finCaseClosedLLL n br (finValLLL n i)` reduces to `br i` for every `i < max 1 n`. -/
theorem finCaseClosedLLL_red :
    ∀ (n i : Nat) (C : LLLTy) (br : Nat → LLLTerm),
      i < max 1 n →
      (∀ j < max 1 n, HasLLLType [] (br j) C) →
      ReducesTo (.app (finCaseClosedLLL n br) (finValLLL n i)) (br i)
  | 0, i, _, br, hi, hbr => by
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hbr 0 (by omega)
      have hocc : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by
        have h0z : occCount 0 (br 0) = 0 := occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero h0) (Nat.zero_le 0)
        simp [occCount, h0z]
      have hs : substTop .unitVal (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [substTop, subst, hasLLLType_closed_subst h0]
      exact reduces_trans (reduces_single (hs ▸ LLLStep.betaLolli .one _ .unitVal hocc))
        (reduces_single (.betaUnit (br 0)))
  | 1, i, _, br, hi, hbr => by
      have hi0 : i = 0 := by omega
      subst hi0
      have h0 := hbr 0 (by omega)
      have hocc : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by
        have h0z : occCount 0 (br 0) = 0 := occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero h0) (Nat.zero_le 0)
        simp [occCount, h0z]
      have hs : substTop .unitVal (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [substTop, subst, hasLLLType_closed_subst h0]
      exact reduces_trans (reduces_single (hs ▸ LLLStep.betaLolli .one _ .unitVal hocc))
        (reduces_single (.betaUnit (br 0)))
  | n + 2, 0, C, br, _, hbr => by
      have h0 := hbr 0 (by omega)
      have h0_cl : closedAt 0 (br 0) = true := hasLLLType_closed_zero h0
      have h0_occ : occCount 0 (br 0) = 0 := occCount_eq_zero_closed.1 _ h0_cl (Nat.zero_le 0)
      have hcl_lu : closedAt 1 (.letUnit (.var 0) (br 0)) = true := by
        have h1 : closedAt 1 (br 0) = true :=
          (hasLLLType_occ_closed.1 (hasLLLType_closed_weaken (Γ := [none]) h0)).2
        simp [closedAt, h1]
      have hocc_lu : occCount 0 (.letUnit (.var 0) (br 0)) ≤ 1 := by simp [occCount, h0_occ]
      have hocc_case : occCount 0 (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hs : substTop (.inl (FinLLL (n + 1)) .unitVal) (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0))) =
          .caseSum [] (.inl (FinLLL (n + 1)) .unitVal) (.letUnit (.var 0) (br 0))
            (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)) := rfl
      refine reduces_trans (reduces_single (hs ▸ LLLStep.betaLolli (FinLLL (n + 2)) _ _ hocc_case)) ?_
      refine reduces_trans (reduces_single (.betaOplusL [] (FinLLL (n + 1)) .unitVal _ _
        hocc_lu (fun _ h => by cases h) hcl_lu)) ?_
      have hsub : substPrefix [.unitVal] (.letUnit (.var 0) (br 0)) = .letUnit .unitVal (br 0) := by
        simp [substPrefix, subst, hasLLLType_closed_subst h0]
      rw [hsub]
      exact reduces_single (.betaUnit (br 0))
  | n + 2, i + 1, C, br, hi, hbr => by
      have hfc := finCaseClosedLLL_hasType (n + 1) C (fun j => br (j + 1))
        (fun j hj => hbr (j + 1) (by omega))
      have hfc_cl : closedAt 0 (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) = true :=
        hasLLLType_closed_zero hfc
      have hfc_occ : occCount 0 (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) = 0 :=
        occCount_eq_zero_closed.1 _ hfc_cl (Nat.zero_le 0)
      have hcl_app : closedAt 1 (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)) = true := by
        have h1 : closedAt 1 (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) = true :=
          (hasLLLType_occ_closed.1 (hasLLLType_closed_weaken (Γ := [none]) hfc)).2
        simp [closedAt, h1]
      have hocc_app : occCount 0 (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)) ≤ 1 := by
        simp [occCount, hfc_occ]
      have hocc_case : occCount 0 (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0))) ≤ 1 := by
        simp [occCount, occCountList]
      have hs : substTop (.inr .one (finValLLL (n + 1) i)) (.caseSum [] (.var 0) (.letUnit (.var 0) (br 0))
          (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0))) =
          .caseSum [] (.inr .one (finValLLL (n + 1) i)) (.letUnit (.var 0) (br 0))
            (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)) := rfl
      refine reduces_trans (reduces_single (hs ▸ LLLStep.betaLolli (FinLLL (n + 2)) _ _ hocc_case)) ?_
      refine reduces_trans (reduces_single (.betaOplusR [] .one (finValLLL (n + 1) i) _ _
        hocc_app (fun _ h => by cases h) hcl_app)) ?_
      have hsub : substPrefix [finValLLL (n + 1) i]
          (.app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (.var 0)) =
          .app (finCaseClosedLLL (n + 1) (fun j => br (j + 1))) (finValLLL (n + 1) i) := by
        simp [substPrefix, subst, hasLLLType_closed_subst hfc]
      rw [hsub]
      exact finCaseClosedLLL_red (n + 1) i C (fun j => br (j + 1)) (by omega)
        (fun j hj => hbr (j + 1) (by omega))

/-- Closed linear discard combinator `discardFinLLL n A : FinLLL n ⊸ (A ⊸ A)`. -/
def discardFinLLL (n : Nat) (A : LLLTy) : LLLTerm := finCaseClosedLLL n (fun _ => idLLL A)

/-- `discardFinLLL n A` has closed type `FinLLL n ⊸ (A ⊸ A)`. -/
theorem discardFinLLL_hasType (n : Nat) (A : LLLTy) :
    HasLLLType [] (discardFinLLL n A) (.lolli (FinLLL n) (.lolli A A)) :=
  finCaseClosedLLL_hasType n (.lolli A A) (fun _ => idLLL A) (fun _ _ => idLLL_hasType A)

private theorem discardFinLLL_red (n i : Nat) (hi : i < max 1 n) (A : LLLTy) (x : LLLTerm) :
    ReducesTo (.app (.app (discardFinLLL n A) (finValLLL n i)) x) x :=
  reduces_trans (reduces_appL (finCaseClosedLLL_red n i (.lolli A A) (fun _ => idLLL A) hi
    (fun _ _ => idLLL_hasType A))) (idLLL_red A x)

/-- Encode a `BinaryMachine.Symbol` into `Nat` (`none ↦ 0`, `some false ↦ 1`, `some true ↦ 2`). -/
def symToNat : BinaryMachine.Symbol → Nat
  | none => 0
  | some false => 1
  | some true => 2

/-- Decode a symbol index in `{0, 1, 2}` back into `BinaryMachine.Symbol`. -/
def natToSym : Nat → BinaryMachine.Symbol
  | 0 => none
  | 1 => some false
  | _ => some true

/-- Encode a `BinaryMachine.Symbol` into `SymLLL = FinLLL 3`. -/
def symValLLL (s : BinaryMachine.Symbol) : LLLTerm := finValLLL 3 (symToNat s)

private theorem symToNat_lt (s : BinaryMachine.Symbol) : symToNat s < 3 := by
  cases s with | none => decide | some b => cases b <;> decide

private theorem natToSym_symToNat (s : BinaryMachine.Symbol) : natToSym (symToNat s) = s := by
  cases s with | none => rfl | some b => cases b <;> rfl

private theorem symValLLL_closed (s : BinaryMachine.Symbol) : closedAt 0 (symValLLL s) = true :=
  hasLLLType_closed_zero (finValLLL_hasType 3 (symToNat s))

private theorem symValLLL_occCount (s : BinaryMachine.Symbol) (k : Nat) :
    occCount k (symValLLL s) = 0 :=
  occCount_eq_zero_closed.1 _ (symValLLL_closed s) (Nat.zero_le k)

/-! ## Section 3: Paragraph Three-Stack Kernel (`ConfigLLL`, `unpop3LLL`, `configTransLLL`) -/

/-- Step function type `StepFnTyLLL A := SymLLL ⊸ A ⊸ A` stored on each tape cell. -/
abbrev StepFnTyLLL (A : LLLTy) : LLLTy := .lolli SymLLL (.lolli A A)

/-- Cell-conserving pop accumulator type `(SymLLL ⊸ A ⊸ A) ⊗ (SymLLL ⊗ (A ⊸ A))`. -/
abbrev TapeAccLLL (A : LLLTy) : LLLTy := .tensor (StepFnTyLLL A) (.tensor SymLLL (.lolli A A))

/-- Five-argument CPS continuation type for `ConfigLLL Q`:
`(A ⊸ A) ⊸ (A ⊸ A) ⊸ (A ⊸ A) ⊸ SymLLL ⊸ FinLLL Q ⊸ B`. -/
def ContLLL (Q : Nat) (A B : LLLTy) : LLLTy :=
  .lolli (.lolli A A) (.lolli (.lolli A A) (.lolli (.lolli A A) (.lolli SymLLL (.lolli (FinLLL Q) B))))

/-- Action-fn type taking 9 unpopped stack pieces and continuation `ContLLL Q A B` to `B`. -/
def ActionFnTyLLL (Q : Nat) (A B : LLLTy) : LLLTy :=
  .lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A)
    (.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A)
      (.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A)
        (.lolli (ContLLL Q A B) B)))))))))

/-- Three-stack configuration type in `LLL2`:
`ConfigLLL Q := ∀ α β, !(SymLLL ⊸ α ⊸ α) ⊸ §(ContLLL Q α β) ⊸ §β`. -/
def ConfigLLL (Q : Nat) : LLLTy :=
  .forallTy (.forallTy
    (.lolli (.bang (StepFnTyLLL (.tvar 1)))
      (.lolli (.para (ContLLL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0)))))

/-- Three-stack configuration state `(q, L, head, R, Out)`. -/
abbrev ConfigState := PNP.SoftLinearLogic.ConfigState

/-- Seven-action transition algebra for cell-conserving 3-stack `ConfigLLL` updates. -/
abbrev ConfigAction := PNP.SoftLinearLogic.ConfigAction

/-- Exact state-transition semantics of `ConfigAction Q` on a 3-stack `ConfigState`. -/
abbrev evalConfigAction {Q : Nat} := @PNP.SoftLinearLogic.evalConfigAction Q

private theorem tyRename_contLLL (Q : Nat) (A B : LLLTy) (ρ : Nat → Nat) :
    tyRename ρ (ContLLL Q A B) = ContLLL Q (tyRename ρ A) (tyRename ρ B) := by
  simp [ContLLL, tyRename, tyRename_finLLL]

private theorem tySubst_contLLL (Q : Nat) (A B : LLLTy) (σ : Nat → LLLTy) :
    tySubst σ (ContLLL Q A B) = ContLLL Q (tySubst σ A) (tySubst σ B) := by
  simp [ContLLL, tySubst, tySubst_finLLL]

private theorem tyRename_configLLL (Q : Nat) (ρ : Nat → Nat) :
    tyRename ρ (ConfigLLL Q) = ConfigLLL Q := by
  simp [ConfigLLL, StepFnTyLLL, ContLLL, tyRename, tyRename_finLLL, liftTyRen]

private theorem tySubst_configLLL (Q : Nat) (σ : Nat → LLLTy) :
    tySubst σ (ConfigLLL Q) = ConfigLLL Q := by
  simp [ConfigLLL, StepFnTyLLL, ContLLL, tySubst, tySubst_finLLL, liftTySubst, tyShift, tyRename]

/-- Semantic invariant for a symbol stack `stk : α ⊸ α` representing `xs : List BinaryMachine.Symbol`. -/
def RepresentsStackLLL (P : List (Option Bool) → LLLTerm → Prop)
    (xs : List BinaryMachine.Symbol) (tags : List (Option Bool)) (stk : LLLTerm) : Prop :=
  ∀ (Inv : List BinaryMachine.Symbol → List (Option Bool) → LLLTerm → Prop),
    (∀ ys, TagRenInv (Inv ys)) →
    (∀ ys tags' f s y, P tags' f → TagWrap tags' y (Inv ys) →
      TagWrap tags' (.app (.app f (symValLLL s)) y) (Inv (s :: ys))) →
    ∀ (tags' : List (Option Bool)) (ρ : Nat → Nat) (x : LLLTerm),
      TagRen tags tags' ρ → TagWrap tags' x (Inv []) →
      TagWrap tags' (.app (rename ρ stk) x) (Inv xs)

/-- `RepresentsStackLLL` is preserved by tag-preserving renamings. -/
theorem representsStackLLL_rename {P : List (Option Bool) → LLLTerm → Prop}
    {xs : List BinaryMachine.Symbol} {tags tags' : List (Option Bool)} {ρ : Nat → Nat} {stk : LLLTerm}
    (hρ : TagRen tags tags' ρ) (h : RepresentsStackLLL P xs tags stk) :
    RepresentsStackLLL P xs tags' (rename ρ stk) := by
  intro Inv hI hstep tags'' ρ' x hρ' hx
  rw [rename_comp_all.1]
  exact h Inv hI hstep tags'' (ρ' ∘ ρ) x (fun i => (hρ' (ρ i)).trans (hρ i)) hx

/-- `idLLL A` represents the empty symbol stack `[]`. -/
theorem representsStackLLL_nil (P : List (Option Bool) → LLLTerm → Prop) (tags : List (Option Bool))
    (A : LLLTy) : RepresentsStackLLL P [] tags (idLLL A) := by
  intro Inv _ _ tags' ρ x _ hx
  rw [hasLLLType_closed_rename (idLLL_hasType A)]
  exact .step (idLLL_red A x) hx

/-- No-op step function `idStepLLL A : StepFnTyLLL A` discarding its symbol argument. -/
def idStepLLL (A : LLLTy) : LLLTerm :=
  .lam SymLLL (.lam A (.app (.app (discardFinLLL 3 A) (.var 1)) (.var 0)))

/-- `idStepLLL A` has closed type `StepFnTyLLL A`. -/
theorem idStepLLL_hasType (A : LLLTy) : HasLLLType [] (idStepLLL A) (StepFnTyLLL A) :=
  .lolliI (.lolliI (hasLLLType_closed_app2 (discardFinLLL_hasType 3 A)
    (.cons (.right A) (.cons (.left SymLLL) .nil)) (.var rfl) (.var rfl)))

private theorem idStepLLL_red (A : LLLTy) (s : BinaryMachine.Symbol) (y : LLLTerm) :
    ReducesTo (.app (.app (idStepLLL A) (symValLLL s)) y) y := by
  have hd := hasLLLType_closed_zero (discardFinLLL_hasType 3 A)
  have ht := idStepLLL_hasType A
  cases ht with | lolliI hb1 => cases hb1 with | lolliI hb2 =>
  have h1 := appArgs_wrapLams_red [symValLLL s, y] [SymLLL, A]
    (.app (.app (discardFinLLL 3 A) (.var 1)) (.var 0)) rfl
    (fun i _ => hasLLLType_occCount_le_one hb2 i)
  simp only [appArgs, wrapLams, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append,
    substPrefix, subst, subst_closed0 hd] at h1
  exact reduces_trans h1 (discardFinLLL_red 3 (symToNat s) (symToNat_lt s) A y)

/-- Closed stack-push combinator `pushCellLLL A : StepFnTyLLL A ⊸ SymLLL ⊸ (A ⊸ A) ⊸ (A ⊸ A)`. -/
def pushCellLLL (A : LLLTy) : LLLTerm :=
  .lam (StepFnTyLLL A) (.lam SymLLL (.lam (.lolli A A) (.lam A
    (.app (.app (.var 3) (.var 2)) (.app (.var 1) (.var 0))))))

/-- `pushCellLLL A` has closed type `StepFnTyLLL A ⊸ SymLLL ⊸ (A ⊸ A) ⊸ (A ⊸ A)`. -/
theorem pushCellLLL_hasType (A : LLLTy) :
    HasLLLType [] (pushCellLLL A) (.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A) (.lolli A A)))) :=
  .lolliI (.lolliI (.lolliI (.lolliI (.lolliE
    (.cons (.right A) (.cons (.right (.lolli A A)) (.cons (.left SymLLL) (.cons (.left (StepFnTyLLL A)) .nil))))
    (.lolliE (.cons .none (.cons .none (.cons (.right SymLLL) (.cons (.left (StepFnTyLLL A)) .nil))))
      (.var rfl) (.var rfl))
    (.lolliE (.cons (.right A) (.cons (.left (.lolli A A)) (.cons .none (.cons .none .nil))))
      (.var rfl) (.var rfl))))))

private theorem pushCellLLL_red (A : LLLTy) (f sTerm stk x : LLLTerm) :
    ReducesTo (.app (.app (.app (.app (pushCellLLL A) f) sTerm) stk) x) (.app (.app f sTerm) (.app stk x)) := by
  have ht := pushCellLLL_hasType A
  cases ht with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
  cases h3 with | lolliI h4 =>
  have ha := appArgs_wrapLams_red [f, sTerm, stk, x] [StepFnTyLLL A, SymLLL, .lolli A A, A]
    (.app (.app (.var 3) (.var 2)) (.app (.var 1) (.var 0))) rfl
    (fun i _ => hasLLLType_occCount_le_one h4 i)
  simpa [pushCellLLL, appArgs, wrapLams, substPrefix, subst] using ha

/-- `pushCellLLL A` pushes one symbol onto a stack using a `P`-satisfying step function. -/
theorem pushCellLLL_representsStack_cons (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {xs : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol}
    {tags : List (Option Bool)} {f sTerm stk : LLLTerm} (hf : P tags f) (hs : ReducesTo sTerm (symValLLL s))
    (hstk : RepresentsStackLLL P xs tags stk) :
    RepresentsStackLLL P (s :: xs) tags (.app (.app (.app (pushCellLLL A) f) sTerm) stk) := by
  intro Inv hI hstep tags' ρ x hρ hx
  simp only [rename, hasLLLType_closed_rename (pushCellLLL_hasType A)]
  have hs' : ReducesTo (rename ρ sTerm) (symValLLL s) := by
    simpa [rename_closed0 (symValLLL_closed s)] using reduces_rename ρ hs
  refine .step (reduces_trans (pushCellLLL_red A _ _ _ _)
    (reduces_appL (reduces_appR hs'))) ?_
  exact hstep xs tags' (rename ρ f) s (.app (rename ρ stk) x) (hP tags tags' ρ f hρ hf)
    (hstk Inv hI hstep tags' ρ x hρ hx)

/-- `pushCellLLL A` with `idStepLLL A` leaves a represented stack unchanged. -/
theorem pushCellLLL_representsStack_noop (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    {xs : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fTerm sTerm stk : LLLTerm} (hf : ReducesTo fTerm (idStepLLL A)) (hs : ReducesTo sTerm (symValLLL s))
    (hstk : RepresentsStackLLL P xs tags stk) :
    RepresentsStackLLL P xs tags (.app (.app (.app (pushCellLLL A) fTerm) sTerm) stk) := by
  intro Inv hI hstep tags' ρ x hρ hx
  simp only [rename, hasLLLType_closed_rename (pushCellLLL_hasType A)]
  have hf' : ReducesTo (rename ρ fTerm) (idStepLLL A) := by
    simpa [hasLLLType_closed_rename (idStepLLL_hasType A)] using reduces_rename ρ hf
  have hs' : ReducesTo (rename ρ sTerm) (symValLLL s) := by
    simpa [rename_closed0 (symValLLL_closed s)] using reduces_rename ρ hs
  refine .step (reduces_trans (pushCellLLL_red A _ _ _ _)
    (reduces_trans (reduces_appL (reduces_app hf' hs')) (idStepLLL_red A s _))) ?_
  exact hstk Inv hI hstep tags' ρ x hρ hx

/-- Blank-cell adapter `appNoneLLL A : StepFnTyLLL A ⊸ (A ⊸ A)` specializing a step function to `none`. -/
def appNoneLLL (A : LLLTy) : LLLTerm := .lam (StepFnTyLLL A) (.app (.var 0) (symValLLL none))

/-- `appNoneLLL A` has closed type `StepFnTyLLL A ⊸ (A ⊸ A)`. -/
theorem appNoneLLL_hasType (A : LLLTy) : HasLLLType [] (appNoneLLL A) (.lolli (StepFnTyLLL A) (.lolli A A)) :=
  .lolliI (.lolliE (.cons (.left (StepFnTyLLL A)) .nil) (.var rfl)
    (hasLLLType_closed_weaken (finValLLL_hasType 3 0)))

/-- Cell-conserving pop-lifted step function `liftStepLLL A : StepFnTyLLL A ⊸ StepFnTyLLL (TapeAccLLL A)`. -/
def liftStepLLL (A : LLLTy) : LLLTerm :=
  .lam (StepFnTyLLL A) (.lam SymLLL (.lam (TapeAccLLL A)
    (.letPair (.var 0) (.letPair (.var 1)
      (.pair (.var 6) (.pair (.var 5) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))))))

/-- `liftStepLLL A` has closed type `StepFnTyLLL A ⊸ StepFnTyLLL (TapeAccLLL A)`. -/
theorem liftStepLLL_hasType (A : LLLTy) :
    HasLLLType [] (liftStepLLL A) (.lolli (StepFnTyLLL A) (StepFnTyLLL (TapeAccLLL A))) := by
  refine .lolliI (.lolliI (.lolliI ?_))
  refine .tensorE (.cons (.left (TapeAccLLL A)) (.cons (.right SymLLL) (.cons (.right (StepFnTyLLL A)) .nil)))
    (.var rfl) ?_
  refine .tensorE (.cons (.right (StepFnTyLLL A)) (.cons (.left (.tensor SymLLL (.lolli A A)))
      (.cons .none (.cons (.right SymLLL) (.cons (.right (StepFnTyLLL A)) .nil)))))
    (.var rfl) ?_
  refine .tensorI
    (.cons (.right SymLLL) (.cons (.right (.lolli A A)) (.cons (.right (StepFnTyLLL A)) (.cons .none
      (.cons .none (.cons (.right SymLLL) (.cons (.left (StepFnTyLLL A)) .nil)))))))
    (.var rfl) ?_
  refine .tensorI
    (.cons (.right SymLLL) (.cons (.right (.lolli A A)) (.cons (.right (StepFnTyLLL A)) (.cons .none
      (.cons .none (.cons (.left SymLLL) (.cons .none .nil)))))))
    (.var rfl) ?_
  refine .lolliE
    (.cons (.left SymLLL) (.cons (.right (.lolli A A)) (.cons (.left (StepFnTyLLL A))
      (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
    (hasLLLType_closed_app2 (pushCellLLL_hasType A)
      (.cons (.right SymLLL) (.cons .none (.cons (.left (StepFnTyLLL A))
        (.cons .none (.cons .none (.cons .none (.cons .none .nil)))))))
      (.var rfl) (.var rfl))
    (.var rfl)

/-- Semantic invariant for an unpopped `TapeAccLLL A` pair representing stack `xs`. -/
def PoppedPairLLL (A : LLLTy) (P : List (Option Bool) → LLLTerm → Prop)
    (xs : List BinaryMachine.Symbol) (tags : List (Option Bool)) (t : LLLTerm) : Prop :=
  ∃ fTop sTop tailStk : LLLTerm,
    t = .pair fTop (.pair sTop tailStk) ∧
    (match xs with
     | [] => ReducesTo fTop (idStepLLL A) ∧ ReducesTo sTop (symValLLL none) ∧
         RepresentsStackLLL P [] tags tailStk
     | s₀ :: rest => P tags fTop ∧ ReducesTo sTop (symValLLL s₀) ∧
         RepresentsStackLLL P rest tags tailStk)

private theorem poppedPairLLL_tagRenInv (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) (xs : List BinaryMachine.Symbol) : TagRenInv (PoppedPairLLL A P xs) := by
  intro tags tags' ρ t hρ ⟨fTop, sTop, tailStk, ht, hspec⟩
  refine ⟨rename ρ fTop, rename ρ sTop, rename ρ tailStk, by rw [ht]; rfl, ?_⟩
  cases xs with
  | nil =>
      refine ⟨?_, ?_, representsStackLLL_rename hρ hspec.2.2⟩
      · simpa [hasLLLType_closed_rename (idStepLLL_hasType A)] using reduces_rename ρ hspec.1
      · simpa [rename_closed0 (symValLLL_closed none)] using reduces_rename ρ hspec.2.1
  | cons _ _ =>
      refine ⟨hP tags tags' ρ fTop hρ hspec.1, ?_, representsStackLLL_rename hρ hspec.2.2⟩
      simpa [rename_closed0 (symValLLL_closed _)] using reduces_rename ρ hspec.2.1

/-- Closed initial seed tuple `popSeedLLL A : TapeAccLLL A` for unpopping empty stacks. -/
def popSeedLLL (A : LLLTy) : LLLTerm := .pair (idStepLLL A) (.pair (symValLLL none) (idLLL A))

/-- `popSeedLLL A` has closed type `TapeAccLLL A`. -/
theorem popSeedLLL_hasType (A : LLLTy) : HasLLLType [] (popSeedLLL A) (TapeAccLLL A) :=
  .tensorI .nil (idStepLLL_hasType A) (.tensorI .nil (finValLLL_hasType 3 0) (idLLL_hasType A))

private theorem liftStepLLL_app_red (A : LLLTy) (f sTerm acc : LLLTerm) :
    ReducesTo (.app (.app (.app (liftStepLLL A) f) sTerm) acc)
      (.letPair acc (.letPair (.var 1)
        (.pair (rename (· + 4) f) (.pair (rename (· + 4) sTerm)
          (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1)))))) := by
  have hpc_cl := hasLLLType_closed_zero (pushCellLLL_hasType A)
  have ht := liftStepLLL_hasType A
  cases ht with | lolliI h1 => cases h1 with | lolliI h2 => cases h2 with | lolliI h3 =>
  have ha := appArgs_wrapLams_red [f, sTerm, acc] [StepFnTyLLL A, SymLLL, TapeAccLLL A]
    (.letPair (.var 0) (.letPair (.var 1)
      (.pair (.var 6) (.pair (.var 5) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))))
    rfl (fun i _ => hasLLLType_occCount_le_one h3 i)
  have hrev : [f, sTerm, acc].reverse = [acc, sTerm, f] := rfl
  rw [hrev] at ha
  have hsp : substPrefix [acc, sTerm, f] (.letPair (.var 0) (.letPair (.var 1)
      (.pair (.var 6) (.pair (.var 5) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1)))))) =
      .letPair acc (.letPair (.var 1) (.pair (rename (· + 4) f) (.pair (rename (· + 4) sTerm)
        (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))) := by
    simp [substPrefix, subst, liftSubst_add', subst_closed0 hpc_cl, liftSubst, rename_add_add, rename]
  rw [hsp] at ha
  exact ha

private theorem liftStepLLL_preserves_poppedPair (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) (ys : List BinaryMachine.Symbol) (tags : List (Option Bool))
    (f acc : LLLTerm) (s : BinaryMachine.Symbol)
    (hf : P tags f) (hacc : TagWrap tags acc (PoppedPairLLL A P ys)) :
    TagWrap tags (.app (.app (.app (liftStepLLL A) f) (symValLLL s)) acc)
      (PoppedPairLLL A P (s :: ys)) := by
  have hpc_cl := hasLLLType_closed_zero (pushCellLLL_hasType A)
  have hpc_occ : ∀ k, occCount k (pushCellLLL A) = 0 :=
    fun k => occCount_eq_zero_closed.1 _ hpc_cl (Nat.zero_le k)
  have hs_cl := symValLLL_closed s
  refine .step (liftStepLLL_app_red A f (symValLLL s) acc) ?_
  refine tagWrap_bind_letPair hacc fun s' ⟨fPrev, sPrev, tailPrev, hs', hspec⟩ => ?_
  rw [hs', rename_closed0 hs_cl]
  have hocc1 : occCount 0 (.letPair (.var 1) (.pair (rename (· + 4) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))) ≤ 1 ∧
      occCount 1 (.letPair (.var 1) (.pair (rename (· + 4) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))) ≤ 1 := by
    simp [occCount, occCount_ren_add_zero 4 _ 2 (by omega), occCount_ren_add_zero 4 _ 3 (by omega),
      symValLLL_occCount, hpc_occ]
  have hsub1 : substPair fPrev (.pair sPrev tailPrev) (.letPair (.var 1) (.pair (rename (· + 4) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (.var 2)) (.var 0)) (.var 1))))) =
      .letPair (.pair sPrev tailPrev) (.pair (rename (· + 2) f)
        (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) := by
    have hk : ∀ σ : Nat → LLLTerm, (∀ z, σ (z + 2) = .var z) →
        subst (liftSubst 2 σ) (rename (· + 4) f) = rename (· + 2) f := by
      intro σ hσ
      rw [subst_rename_all.1, rename_eq_subst_all.1]
      exact subst_congr_all.1 f fun z => by
        simp [liftSubst, show ¬ z + 4 < 2 by omega, hσ, rename]
    dsimp only [substPair, subst]
    rw [hk _ (fun _ => rfl), subst_closed0 hs_cl, subst_closed0 hpc_cl]
    simp [liftSubst]
  refine .step (reduces_single (hsub1 ▸ LLLStep.betaTensor _ _ _ hocc1.1 hocc1.2)) ?_
  have hocc2 : occCount 0 (.pair (rename (· + 2) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) ≤ 1 ∧
      occCount 1 (.pair (rename (· + 2) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) ≤ 1 := by
    simp [occCount, occCount_ren_add_zero 2 _ 0 (by omega), occCount_ren_add_zero 2 _ 1 (by omega),
      symValLLL_occCount, hpc_occ]
  have hsub2 : substPair sPrev tailPrev (.pair (rename (· + 2) f)
      (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) (rename (· + 2) fPrev)) (.var 0)) (.var 1)))) =
      .pair f (.pair (symValLLL s) (.app (.app (.app (pushCellLLL A) fPrev) sPrev) tailPrev)) := by
    have hk : ∀ (σ : Nat → LLLTerm), (∀ z, σ (z + 2) = .var z) → ∀ t : LLLTerm,
        subst σ (rename (· + 2) t) = t := by
      intro σ hσ t
      rw [subst_rename_all.1]
      exact (subst_congr_all.1 t hσ).trans (subst_id_all.1 t)
    dsimp only [substPair, subst]
    rw [hk _ (fun _ => rfl) f, hk _ (fun _ => rfl) fPrev, subst_closed0 hs_cl, subst_closed0 hpc_cl]
  refine .step (reduces_single (hsub2 ▸ LLLStep.betaTensor _ _ _ hocc2.1 hocc2.2)) (.base ?_)
  refine ⟨f, symValLLL s, .app (.app (.app (pushCellLLL A) fPrev) sPrev) tailPrev, rfl,
    hf, reduces_refl _, ?_⟩
  cases ys with
  | nil => exact pushCellLLL_representsStack_noop A hspec.1 hspec.2.1 hspec.2.2
  | cons _ _ => exact pushCellLLL_representsStack_cons A hP hspec.1 hspec.2.1 hspec.2.2

/-- Unpopping a pop-lifted represented stack `stk` yields a `PoppedPairLLL` matching its head/tail. -/
theorem representsStackLLL_unpop (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop} (hP : TagRenInv P)
    {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {stk : LLLTerm}
    (hstk : RepresentsStackLLL (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)) xs tags stk) :
    TagWrap tags (.app stk (popSeedLLL A)) (PoppedPairLLL A P xs) := by
  have hbase : TagWrap tags (popSeedLLL A) (PoppedPairLLL A P []) :=
    .base ⟨idStepLLL A, symValLLL none, idLLL A, rfl,
      reduces_refl _, reduces_refl _, representsStackLLL_nil P tags A⟩
  have h := hstk (PoppedPairLLL A P) (poppedPairLLL_tagRenInv A hP)
    (fun ys tg u s y ⟨f, hf, hr⟩ hy =>
      .step (reduces_appL (reduces_appL hr)) (liftStepLLL_preserves_poppedPair A hP ys tg f y s hf hy))
    tags (fun x => x) (popSeedLLL A) (fun _ => rfl) hbase
  simp only [show (fun x : Nat => x) = id from rfl, rename_id_all.1] at h
  exact h


/-- Single-stack unpop combinator `unpopOneLLL A C`: passes `(fTop, sTop, tailStk)` from
`stk (popSeedLLL A)` to continuation `k`. -/
def unpopOneLLL (A C : LLLTy) : LLLTerm :=
  .lam (.lolli (TapeAccLLL A) (TapeAccLLL A))
    (.lam (.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A) C)))
      (.letPair (.app (.var 1) (popSeedLLL A)) (.letPair (.var 1)
        (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1)))))

/-- `unpopOneLLL A C` has closed type
`(TapeAccLLL A ⊸ TapeAccLLL A) ⊸ (StepFnTyLLL A ⊸ SymLLL ⊸ (A ⊸ A) ⊸ C) ⊸ C`. -/
theorem unpopOneLLL_hasType (A C : LLLTy) :
    HasLLLType [] (unpopOneLLL A C) (.lolli (.lolli (TapeAccLLL A) (TapeAccLLL A))
      (.lolli (.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A) C))) C)) := by
  let K3 := LLLTy.lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A) C))
  refine .lolliI (.lolliI (.tensorE (.cons (.right K3) (.cons (.left (.lolli (TapeAccLLL A) (TapeAccLLL A))) .nil))
    (.lolliE (.cons .none (.cons (.left (.lolli (TapeAccLLL A) (TapeAccLLL A))) .nil))
      (.var rfl) (hasLLLType_closed_weaken (popSeedLLL_hasType A))) ?_))
  refine .tensorE (.cons (.right (StepFnTyLLL A)) (.cons (.left (.tensor SymLLL (.lolli A A)))
      (.cons (.right K3) (.cons .none .nil))))
    (.var rfl) ?_
  refine .lolliE (.cons (.left SymLLL) (.cons (.right (.lolli A A)) (.cons (.left (StepFnTyLLL A))
      (.cons .none (.cons (.left K3) (.cons .none .nil))))))
    (.lolliE (.cons (.right SymLLL) (.cons .none (.cons (.left (StepFnTyLLL A))
        (.cons .none (.cons (.left K3) (.cons .none .nil))))))
      (.lolliE (.cons .none (.cons .none (.cons (.right (StepFnTyLLL A))
          (.cons .none (.cons (.left K3) (.cons .none .nil))))))
        (.var rfl) (.var rfl))
      (.var rfl))
    (.var rfl)

/-- Semantic specification of `unpopOneLLL A C` on a pop-lifted represented stack. -/
theorem unpopOneLLL_spec (A C : LLLTy) {P Res : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {stk k : LLLTerm}
    (hstk : RepresentsStackLLL (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)) xs tags stk)
    (hk : ∀ fTop sTop tailStk : LLLTerm,
      (match xs with
       | [] => ReducesTo fTop (idStepLLL A) ∧ ReducesTo sTop (symValLLL none) ∧
           RepresentsStackLLL P [] tags tailStk
       | s₀ :: rest => P tags fTop ∧ ReducesTo sTop (symValLLL s₀) ∧
           RepresentsStackLLL P rest tags tailStk) →
      TagWrap tags (.app (.app (.app k fTop) sTop) tailStk) Res) :
    TagWrap tags (.app (.app (unpopOneLLL A C) stk) k) Res := by
  have hps_cl := hasLLLType_closed_zero (popSeedLLL_hasType A)
  have ht := unpopOneLLL_hasType A C
  cases ht with | lolliI hb1 => cases hb1 with | lolliI hb2 =>
  have h1 := appArgs_wrapLams_red [stk, k]
    [.lolli (TapeAccLLL A) (TapeAccLLL A),
     .lolli (StepFnTyLLL A) (.lolli SymLLL (.lolli (.lolli A A) C))]
    (.letPair (.app (.var 1) (popSeedLLL A)) (.letPair (.var 1)
      (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1))))
    rfl (fun i _ => hasLLLType_occCount_le_one hb2 i)
  have hrev : [stk, k].reverse = [k, stk] := rfl
  rw [hrev] at h1
  have hsp : substPrefix [k, stk] (.letPair (.app (.var 1) (popSeedLLL A)) (.letPair (.var 1)
      (.app (.app (.app (.var 4) (.var 2)) (.var 0)) (.var 1)))) =
      .letPair (.app stk (popSeedLLL A)) (.letPair (.var 1)
        (.app (.app (.app (rename (· + 4) k) (.var 2)) (.var 0)) (.var 1))) := by
    simp [substPrefix, subst, liftSubst, subst_closed0 hps_cl, rename_add_add, rename]
  rw [hsp] at h1
  refine .step h1 (tagWrap_bind_letPair (representsStackLLL_unpop A hP hstk) ?_)
  rintro s' ⟨fTop, sTop, tailStk, hs', hspec⟩
  rw [hs']
  have hocc1 : occCount 0 (.letPair (.var 1)
      (.app (.app (.app (rename (· + 4) k) (.var 2)) (.var 0)) (.var 1))) ≤ 1 ∧
      occCount 1 (.letPair (.var 1)
      (.app (.app (.app (rename (· + 4) k) (.var 2)) (.var 0)) (.var 1))) ≤ 1 := by
    simp [occCount, occCount_ren_add_zero 4 _ 2 (by omega), occCount_ren_add_zero 4 _ 3 (by omega)]
  have hsub1 : substPair fTop (.pair sTop tailStk)
      (.letPair (.var 1) (.app (.app (.app (rename (· + 4) k) (.var 2)) (.var 0)) (.var 1))) =
      .letPair (.pair sTop tailStk)
        (.app (.app (.app (rename (· + 2) k) (rename (· + 2) fTop)) (.var 0)) (.var 1)) := by
    have hk4 : ∀ σ : Nat → LLLTerm, (∀ z, σ (z + 2) = .var z) →
        subst (liftSubst 2 σ) (rename (· + 4) k) = rename (· + 2) k := by
      intro σ hσ
      rw [subst_rename_all.1, rename_eq_subst_all.1]
      exact subst_congr_all.1 k fun z => by
        simp [liftSubst, show ¬ z + 4 < 2 by omega, hσ, rename]
    dsimp only [substPair, subst]
    rw [hk4 _ (fun _ => rfl)]
    simp [liftSubst]
  refine .step (reduces_single (hsub1 ▸ LLLStep.betaTensor _ _ _ hocc1.1 hocc1.2)) ?_
  have hocc2 : occCount 0
      (.app (.app (.app (rename (· + 2) k) (rename (· + 2) fTop)) (.var 0)) (.var 1)) ≤ 1 ∧
      occCount 1
      (.app (.app (.app (rename (· + 2) k) (rename (· + 2) fTop)) (.var 0)) (.var 1)) ≤ 1 := by
    simp [occCount, occCount_ren_add_zero 2 _ 0 (by omega), occCount_ren_add_zero 2 _ 1 (by omega)]
  have hsub2 : substPair sTop tailStk
      (.app (.app (.app (rename (· + 2) k) (rename (· + 2) fTop)) (.var 0)) (.var 1)) =
      .app (.app (.app k fTop) sTop) tailStk := by
    have hk2 : ∀ (σ : Nat → LLLTerm), (∀ z, σ (z + 2) = .var z) → ∀ t : LLLTerm,
        subst σ (rename (· + 2) t) = t := by
      intro σ hσ t
      rw [subst_rename_all.1]
      exact (subst_congr_all.1 t hσ).trans (subst_id_all.1 t)
    dsimp only [substPair, subst]
    rw [hk2 _ (fun _ => rfl) k, hk2 _ (fun _ => rfl) fTop]
  refine .step (reduces_single (hsub2 ▸ LLLStep.betaTensor _ _ _ hocc2.1 hocc2.2)) ?_
  cases xs <;> exact hk fTop sTop tailStk hspec

/-- Closed `LLL2` term `applyConfigActionLLL Q A B s act : ActionFnTyLLL Q A B` implementing `act`
given the statically known head symbol `s`. -/
def applyConfigActionLLL (Q : Nat) (A B : LLLTy) (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) : LLLTerm :=
  let reL := LLLTerm.app (.app (.app (pushCellLLL A) (.var 9)) (.var 8)) (.var 7)
  let reR := LLLTerm.app (.app (.app (pushCellLLL A) (.var 6)) (.var 5)) (.var 4)
  let reO := LLLTerm.app (.app (.app (pushCellLLL A) (.var 3)) (.var 2)) (.var 1)
  let body := match act with
    | .write s' q' _ =>
        .app (.app (.app (.app (.app (.var 0) reL) reR) reO) (symValLLL s')) (finValLLL Q q')
    | .moveLeft q' _ =>
        .app (.app (.app (.app (.app (.var 0) (.var 7))
          (.app (.app (.app (pushCellLLL A) (.var 9)) (symValLLL s)) reR)) reO)
          (.var 8)) (finValLLL Q q')
    | .moveRight q' _ =>
        .app (.app (.app (.app (.app (.var 0)
          (.app (.app (.app (pushCellLLL A) (.var 6)) (symValLLL s)) reL)) (.var 4)) reO)
          (.var 5)) (finValLLL Q q')
    | .pushInput b q' _ =>
        .app (.app (discardFinLLL 3 B) (.var 8))
          (.app (.app (.app (.app (.app (.var 0) (.var 7))
            (.app (.app (.app (pushCellLLL A) (.var 9)) (symValLLL s)) reR)) reO)
            (symValLLL (some b))) (finValLLL Q q'))
    | .sweep sOut q' _ =>
        .app (.app (.app (.app (.app (.var 0) reL) (.var 4))
          (.app (.app (.app (pushCellLLL A) (.var 6)) (symValLLL sOut)) reO))
          (.var 5)) (finValLLL Q q')
    | .clearLeft q' _ =>
        .app (.app (discardFinLLL 3 B) (.var 8))
          (.app (.app (.app (.app (.app (.var 0) (.var 7))
            (.app (.app (.app (pushCellLLL A) (.var 9)) (symValLLL none)) reR)) reO)
            (symValLLL s)) (finValLLL Q q'))
    | .revOut q' _ =>
        .app (.app (.app (.app (.app (.var 0)
          (.app (.app (.app (pushCellLLL A) (.var 3)) (.var 2)) reL)) reR) (.var 1))
          (symValLLL s)) (finValLLL Q q')
  wrapLams [StepFnTyLLL A, SymLLL, .lolli A A, StepFnTyLLL A, SymLLL, .lolli A A,
    StepFnTyLLL A, SymLLL, .lolli A A, ContLLL Q A B] body

/-- `applyConfigActionLLL Q A B s act` has closed type `ActionFnTyLLL Q A B`. -/
theorem applyConfigActionLLL_hasType (Q : Nat) (A B : LLLTy) (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) :
    HasLLLType [] (applyConfigActionLLL Q A B s act) (ActionFnTyLLL Q A B) := by
  let Γ : LinCtx := [some (ContLLL Q A B), some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (.lolli A A), some SymLLL, some (StepFnTyLLL A), some (.lolli A A), some SymLLL,
    some (StepFnTyLLL A)]
  have hlen : Γ.length = 10 := rfl
  have hv := fun i C (hg : Γ[i]? = some (some C)) =>
    hasLLLType_mask_var Γ (· == i) i C hg (fun _ _ => rfl)
  have hst : ∀ (m₁ m₂ : Nat → Bool) {u v : LLLTerm} {X Y : LLLTy},
      (∀ i < 10, m₁ i = true → m₂ i = false) →
      HasLLLType (maskCtx Γ m₁) u (.lolli X Y) → HasLLLType (maskCtx Γ m₂) v X →
      HasLLLType (maskCtx Γ (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .lolliE (ctxSplit_mask Γ m₁ m₂ _ (by rw [hlen]; exact hd) (fun _ _ => rfl)) hu hv'
  have hpush : ∀ (m₁ m₂ m₃ : Nat → Bool) {u v w : LLLTerm},
      (∀ i < 10, m₁ i = true → m₂ i = false) →
      (∀ i < 10, (m₁ i || m₂ i) = true → m₃ i = false) →
      HasLLLType (maskCtx Γ m₁) u (StepFnTyLLL A) →
      HasLLLType (maskCtx Γ m₂) v SymLLL →
      HasLLLType (maskCtx Γ m₃) w (.lolli A A) →
      HasLLLType (maskCtx Γ (fun i => (m₁ i || m₂ i) || m₃ i))
        (.app (.app (.app (pushCellLLL A) u) v) w) (.lolli A A) :=
    fun m₁ m₂ m₃ _ _ _ h12 h123 hu hv' hw =>
      hst _ _ h123 (hst _ _ h12 (hasLLLType_closed_app (pushCellLLL_hasType A) hu) hv') hw
  have hsym : ∀ u : BinaryMachine.Symbol,
      HasLLLType (maskCtx Γ (fun _ => false)) (symValLLL u) SymLLL := fun u =>
    hasLLLType_closed_weaken (finValLLL_hasType 3 (symToNat u))
  have hfin : ∀ q', HasLLLType (maskCtx Γ (fun _ => false)) (finValLLL Q q') (FinLLL Q) :=
    fun q' => hasLLLType_closed_weaken (finValLLL_hasType Q q')
  have hk_app : ∀ (mL mR mO mH : Nat → Bool) {tL tR tO tH tQ : LLLTerm},
      (∀ i < 10, (i == 0) = true → mL i = false) →
      (∀ i < 10, (i == 0 || mL i) = true → mR i = false) →
      (∀ i < 10, ((i == 0 || mL i) || mR i) = true → mO i = false) →
      (∀ i < 10, (((i == 0 || mL i) || mR i) || mO i) = true → mH i = false) →
      HasLLLType (maskCtx Γ mL) tL (.lolli A A) →
      HasLLLType (maskCtx Γ mR) tR (.lolli A A) →
      HasLLLType (maskCtx Γ mO) tO (.lolli A A) →
      HasLLLType (maskCtx Γ mH) tH SymLLL →
      HasLLLType (maskCtx Γ (fun _ => false)) tQ (FinLLL Q) →
      HasLLLType (maskCtx Γ (fun i => (((i == 0 || mL i) || mR i) || mO i) || mH i))
        (.app (.app (.app (.app (.app (.var 0) tL) tR) tO) tH) tQ) B :=
    fun mL mR mO mH _ _ _ _ _ d1 d2 d3 d4 hL hR hO hH hQ => by
      have ha1 := hst _ _ d1 (hv 0 _ rfl) hL
      have ha2 := hst _ _ d2 ha1 hR
      have ha3 := hst _ _ d3 ha2 hO
      have ha4 := hst _ _ d4 ha3 hH
      have ha5 := hst _ _ (fun _ _ _ => rfl) ha4 hQ
      simpa [Bool.or_false] using ha5
  have hreL := hpush (· == 9) (· == 8) (· == 7) (by decide) (by decide)
    (hv 9 _ rfl) (hv 8 _ rfl) (hv 7 _ rfl)
  have hreR := hpush (· == 6) (· == 5) (· == 4) (by decide) (by decide)
    (hv 6 _ rfl) (hv 5 _ rfl) (hv 4 _ rfl)
  have hreO := hpush (· == 3) (· == 2) (· == 1) (by decide) (by decide)
    (hv 3 _ rfl) (hv 2 _ rfl) (hv 1 _ rfl)
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_)))))))))
  change HasLLLType Γ _ B
  rw [← maskCtx_allTrue Γ]
  have hcongr : ∀ (m₁ m₂ : Nat → Bool), (∀ i < 10, m₁ i = m₂ i) → maskCtx Γ m₁ = maskCtx Γ m₂ := by
    intro m₁ m₂ hm
    have aux : ∀ (Δ : LinCtx) (f₁ f₂ : Nat → Bool),
        (∀ i < Δ.length, f₁ i = f₂ i) → maskCtx Δ f₁ = maskCtx Δ f₂ := by
      intro Δ
      induction Δ with
      | nil => intros; rfl
      | cons o tl ih =>
          intro f₁ f₂ hfg
          simp only [maskCtx, hfg 0 (Nat.zero_lt_succ _)]
          exact congrArg (_ :: ·) (ih _ _ fun j hj => hfg (j + 1) (Nat.succ_lt_succ hj))
    exact aux Γ m₁ m₂ (by rw [hlen]; exact hm)
  cases act with
  | write s' q' _ =>
      have hbody := hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl) hreL hreR hreO (hsym s') (hfin q')
      rw [hcongr _ (fun _ => true) (by decide)] at hbody
      exact hbody
  | moveLeft q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (fun _ _ _ => rfl) (by decide) (hv 9 _ rfl) (hsym s) hreR
      have hbody := hk_app _ _ _ (· == 8) (by decide) (by decide) (by decide) (by decide)
        (hv 7 _ rfl) hR' hreO (hv 8 _ rfl) (hfin q')
      rw [hcongr _ (fun _ => true) (by decide)] at hbody
      exact hbody
  | moveRight q' _ =>
      have hL' := hpush (· == 6) (fun _ => false) (fun i => (i == 9 || i == 8) || i == 7)
        (fun _ _ _ => rfl) (by decide) (hv 6 _ rfl) (hsym s) hreL
      have hbody := hk_app _ _ _ (· == 5) (by decide) (by decide) (by decide) (by decide)
        hL' (hv 4 _ rfl) hreO (hv 5 _ rfl) (hfin q')
      rw [hcongr _ (fun _ => true) (by decide)] at hbody
      exact hbody
  | pushInput b q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (fun _ _ _ => rfl) (by decide) (hv 9 _ rfl) (hsym s) hreR
      have hbody := hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl) (hv 7 _ rfl) hR' hreO (hsym (some b)) (hfin q')
      have hdisc := hst _ _ (by decide) (hasLLLType_closed_app (discardFinLLL_hasType 3 B) (hv 8 _ rfl)) hbody
      rw [hcongr _ (fun _ => true) (by decide)] at hdisc
      exact hdisc
  | sweep sOut q' _ =>
      have hO' := hpush (· == 6) (fun _ => false) (fun i => (i == 3 || i == 2) || i == 1)
        (fun _ _ _ => rfl) (by decide) (hv 6 _ rfl) (hsym sOut) hreO
      have hbody := hk_app _ _ _ (· == 5) (by decide) (by decide) (by decide) (by decide)
        hreL (hv 4 _ rfl) hO' (hv 5 _ rfl) (hfin q')
      rw [hcongr _ (fun _ => true) (by decide)] at hbody
      exact hbody
  | clearLeft q' _ =>
      have hR' := hpush (· == 9) (fun _ => false) (fun i => (i == 6 || i == 5) || i == 4)
        (fun _ _ _ => rfl) (by decide) (hv 9 _ rfl) (hsym none) hreR
      have hbody := hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl) (hv 7 _ rfl) hR' hreO (hsym s) (hfin q')
      have hdisc := hst _ _ (by decide) (hasLLLType_closed_app (discardFinLLL_hasType 3 B) (hv 8 _ rfl)) hbody
      rw [hcongr _ (fun _ => true) (by decide)] at hdisc
      exact hdisc
  | revOut q' _ =>
      have hL' := hpush (· == 3) (· == 2) (fun i => (i == 9 || i == 8) || i == 7)
        (by decide) (by decide) (hv 3 _ rfl) (hv 2 _ rfl) hreL
      have hbody := hk_app _ _ _ (fun _ => false) (by decide) (by decide) (by decide)
        (fun _ _ _ => rfl) hL' hreR (hv 1 _ rfl) (hsym s) (hfin q')
      rw [hcongr _ (fun _ => true) (by decide)] at hbody
      exact hbody


/-- Semantic invariant for an unpopped triple `(fTop, sTop, tTail)` produced by `unpopOneLLL`. -/
abbrev IsPoppedTripleLLL (A : LLLTy) (P : List (Option Bool) → LLLTerm → Prop)
    (xs : List BinaryMachine.Symbol) (tags : List (Option Bool)) (fTop sTop tailStk : LLLTerm) : Prop :=
  match xs with
  | [] => ReducesTo fTop (idStepLLL A) ∧ ReducesTo sTop (symValLLL none) ∧
      RepresentsStackLLL P [] tags tailStk
  | s₀ :: rest => P tags fTop ∧ ReducesTo sTop (symValLLL s₀) ∧
      RepresentsStackLLL P rest tags tailStk

private theorem repush_representsStackLLL (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fTop sTop tailStk : LLLTerm} (h : IsPoppedTripleLLL A P xs tags fTop sTop tailStk) :
    RepresentsStackLLL P xs tags (.app (.app (.app (pushCellLLL A) fTop) sTop) tailStk) := by
  cases xs with
  | nil => exact pushCellLLL_representsStack_noop A h.1 h.2.1 h.2.2
  | cons _ _ => exact pushCellLLL_representsStack_cons A hP h.1 h.2.1 h.2.2

private theorem push_with_freedLLL (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {xs ys : List BinaryMachine.Symbol} {s : BinaryMachine.Symbol}
    {tags : List (Option Bool)} {fTop sTop tailStk target : LLLTerm}
    (h : IsPoppedTripleLLL A P xs tags fTop sTop tailStk)
    (htgt : RepresentsStackLLL P ys tags target) :
    RepresentsStackLLL P (match xs with | [] => ys | _ :: _ => s :: ys) tags
      (.app (.app (.app (pushCellLLL A) fTop) (symValLLL s)) target) := by
  cases xs with
  | nil => exact pushCellLLL_representsStack_noop A h.1 (reduces_refl _) htgt
  | cons _ _ => exact pushCellLLL_representsStack_cons A hP h.1 (reduces_refl _) htgt

private theorem push_with_freed_symLLL (A : LLLTy) {P : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {xs ys : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fTop sTop tailStk target : LLLTerm}
    (h : IsPoppedTripleLLL A P xs tags fTop sTop tailStk)
    (htgt : RepresentsStackLLL P ys tags target) :
    RepresentsStackLLL P (match xs with | [] => ys | s₀ :: _ => s₀ :: ys) tags
      (.app (.app (.app (pushCellLLL A) fTop) sTop) target) := by
  cases xs with
  | nil => exact pushCellLLL_representsStack_noop A h.1 h.2.1 htgt
  | cons _ _ => exact pushCellLLL_representsStack_cons A hP h.1 h.2.1 htgt

private theorem wrapLams_body_occ_le_one :
    ∀ (tys : List LLLTy) {Γ : LinCtx} {b : LLLTerm} {ret : LLLTy},
      HasLLLType Γ (wrapLams tys b) (tys.foldr .lolli ret) →
      ∀ x, occCount x b ≤ 1
  | [], _, _, _, ht, x => hasLLLType_occCount_le_one ht x
  | _ :: tys, _, _, _, ht, x => by
      cases ht with
      | lolliI ht' => exact wrapLams_body_occ_le_one tys ht' x

private theorem applyConfigActionLLL_spec (A B : LLLTy) {P Res : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {Q : Nat} {s : BinaryMachine.Symbol} {act : ConfigAction Q}
    {q : Nat} {L R Out : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {fL sL tL fR sR tR fO sO tO K : LLLTerm}
    (hL : IsPoppedTripleLLL A P L tags fL sL tL)
    (hR : IsPoppedTripleLLL A P R tags fR sR tR)
    (hO : IsPoppedTripleLLL A P Out tags fO sO tO)
    (hK : ∀ tL' tR' tO' tH' tQ',
      RepresentsStackLLL P (evalConfigAction s act (q, L, s, R, Out)).2.1 tags tL' →
      RepresentsStackLLL P (evalConfigAction s act (q, L, s, R, Out)).2.2.2.1 tags tR' →
      RepresentsStackLLL P (evalConfigAction s act (q, L, s, R, Out)).2.2.2.2 tags tO' →
      ReducesTo tH' (symValLLL (evalConfigAction s act (q, L, s, R, Out)).2.2.1) →
      ReducesTo tQ' (finValLLL Q (evalConfigAction s act (q, L, s, R, Out)).1) →
      TagWrap tags (.app (.app (.app (.app (.app K tL') tR') tO') tH') tQ') Res) :
    TagWrap tags (appArgs (applyConfigActionLLL Q A B s act)
      [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]) Res := by
  have hpc_cl := hasLLLType_closed_zero (pushCellLLL_hasType A)
  have hd3_cl := hasLLLType_closed_zero (discardFinLLL_hasType 3 B)
  have hht := applyConfigActionLLL_hasType Q A B s act
  let tys10 : List LLLTy :=
    [StepFnTyLLL A, SymLLL, .lolli A A, StepFnTyLLL A, SymLLL, .lolli A A,
     StepFnTyLLL A, SymLLL, .lolli A A, ContLLL Q A B]
  have hrev10 : [fL, sL, tL, fR, sR, tR, fO, sO, tO, K].reverse =
      [K, tO, sO, fO, tR, sR, fR, tL, sL, fL] := rfl
  have hreL := repush_representsStackLLL A hP hL
  have hreR := repush_representsStackLLL A hP hR
  have hreO := repush_representsStackLLL A hP hO
  cases act with
  | write s' q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs'_cl := symValLLL_closed s'
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      simp only [substPrefix, subst, subst_closed0 hpc_cl,
        subst_closed0 hs'_cl, subst_closed0 hq'_cl] at hred
      refine .step hred ?_
      exact hK _ _ _ (symValLLL s') (finValLLL Q q') hreL hreR hreO (reduces_refl _) (reduces_refl _)
  | moveLeft q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs_cl := symValLLL_closed s
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      simp only [substPrefix, subst, subst_closed0 hpc_cl,
        subst_closed0 hs_cl, subst_closed0 hq'_cl] at hred
      refine .step hred ?_
      have hpR := push_with_freedLLL A hP (s := s) hL hreR
      cases L with
      | nil => exact hK _ _ _ sL (finValLLL Q q') hL.2.2 hpR hreO hL.2.1 (reduces_refl _)
      | cons _ _ => exact hK _ _ _ sL (finValLLL Q q') hL.2.2 hpR hreO hL.2.1 (reduces_refl _)
  | moveRight q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs_cl := symValLLL_closed s
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      simp only [substPrefix, subst, subst_closed0 hpc_cl,
        subst_closed0 hs_cl, subst_closed0 hq'_cl] at hred
      refine .step hred ?_
      have hpL := push_with_freedLLL A hP (s := s) hR hreL
      cases R with
      | nil => exact hK _ _ _ sR (finValLLL Q q') hpL hR.2.2 hreO hR.2.1 (reduces_refl _)
      | cons _ _ => exact hK _ _ _ sR (finValLLL Q q') hpL hR.2.2 hreO hR.2.1 (reduces_refl _)
  | pushInput b q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs_cl := symValLLL_closed s
      have hb_cl := symValLLL_closed (some b)
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      let res := appArgs K [tL, .app (.app (.app (pushCellLLL A) fL) (symValLLL s))
        (.app (.app (.app (pushCellLLL A) fR) sR) tR),
        .app (.app (.app (pushCellLLL A) fO) sO) tO, symValLLL (some b), finValLLL Q q']
      simp only [substPrefix, subst, subst_closed0 hpc_cl, subst_closed0 hd3_cl,
        subst_closed0 hs_cl, subst_closed0 hb_cl, subst_closed0 hq'_cl] at hred
      have hr1 : ReducesTo (appArgs (wrapLams tys10 _) [fL, sL, tL, fR, sR, tR, fO, sO, tO, K])
          (.app (.app (discardFinLLL 3 B) sL) res) := hred
      have hpR := push_with_freedLLL A hP (s := s) hL hreR
      cases L with
      | nil =>
          refine .step (reduces_trans hr1 (reduces_trans (reduces_appL (reduces_appR hL.2.1))
            (discardFinLLL_red 3 0 (by decide) B res))) ?_
          exact hK _ _ _ (symValLLL (some b)) (finValLLL Q q') hL.2.2 hpR hreO (reduces_refl _) (reduces_refl _)
      | cons l₀ _ =>
          refine .step (reduces_trans hr1 (reduces_trans (reduces_appL (reduces_appR hL.2.1))
            (discardFinLLL_red 3 (symToNat l₀) (symToNat_lt l₀) B res))) ?_
          exact hK _ _ _ (symValLLL (some b)) (finValLLL Q q') hL.2.2 hpR hreO (reduces_refl _) (reduces_refl _)
  | sweep sOut q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hso_cl := symValLLL_closed sOut
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      simp only [substPrefix, subst, subst_closed0 hpc_cl,
        subst_closed0 hso_cl, subst_closed0 hq'_cl] at hred
      refine .step hred ?_
      have hpO := push_with_freedLLL A hP (s := sOut) hR hreO
      cases R with
      | nil => exact hK _ _ _ sR (finValLLL Q q') hreL hR.2.2 hpO hR.2.1 (reduces_refl _)
      | cons _ _ => exact hK _ _ _ sR (finValLLL Q q') hreL hR.2.2 hpO hR.2.1 (reduces_refl _)
  | clearLeft q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs_cl := symValLLL_closed s
      have hn_cl := symValLLL_closed none
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      let res := appArgs K [tL, .app (.app (.app (pushCellLLL A) fL) (symValLLL none))
        (.app (.app (.app (pushCellLLL A) fR) sR) tR),
        .app (.app (.app (pushCellLLL A) fO) sO) tO, symValLLL s, finValLLL Q q']
      simp only [substPrefix, subst, subst_closed0 hpc_cl, subst_closed0 hd3_cl,
        subst_closed0 hs_cl, subst_closed0 hn_cl, subst_closed0 hq'_cl] at hred
      have hr1 : ReducesTo (appArgs (wrapLams tys10 _) [fL, sL, tL, fR, sR, tR, fO, sO, tO, K])
          (.app (.app (discardFinLLL 3 B) sL) res) := hred
      have hpR := push_with_freedLLL A hP (s := none) hL hreR
      cases L with
      | nil =>
          refine .step (reduces_trans hr1 (reduces_trans (reduces_appL (reduces_appR hL.2.1))
            (discardFinLLL_red 3 0 (by decide) B res))) ?_
          exact hK _ _ _ (symValLLL s) (finValLLL Q q') hL.2.2 hpR hreO (reduces_refl _) (reduces_refl _)
      | cons l₀ _ =>
          refine .step (reduces_trans hr1 (reduces_trans (reduces_appL (reduces_appR hL.2.1))
            (discardFinLLL_red 3 (symToNat l₀) (symToNat_lt l₀) B res))) ?_
          exact hK _ _ _ (symValLLL s) (finValLLL Q q') hL.2.2 hpR hreO (reduces_refl _) (reduces_refl _)
  | revOut q' _ =>
      dsimp only [applyConfigActionLLL] at hht ⊢
      have hred := appArgs_wrapLams_red [fL, sL, tL, fR, sR, tR, fO, sO, tO, K]
        tys10 _ rfl (fun i _ => wrapLams_body_occ_le_one tys10 hht i)
      rw [hrev10] at hred
      have hs_cl := symValLLL_closed s
      have hq'_cl := hasLLLType_closed_zero (finValLLL_hasType Q q')
      simp only [substPrefix, subst, subst_closed0 hpc_cl,
        subst_closed0 hs_cl, subst_closed0 hq'_cl] at hred
      refine .step hred ?_
      have hpL := push_with_freed_symLLL A hP hO hreL
      cases Out with
      | nil => exact hK _ _ _ (symValLLL s) (finValLLL Q q') hpL hreR hO.2.2 (reduces_refl _) (reduces_refl _)
      | cons _ _ => exact hK _ _ _ (symValLLL s) (finValLLL Q q') hpL hreR hO.2.2 (reduces_refl _) (reduces_refl _)

/-- Three-stack unpop combinator `unpop3LLL Q A B` unpacking `tL, tR, tO` and invoking `actFn`. -/
def unpop3LLL (Q : Nat) (A B : LLLTy) : LLLTerm :=
  let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
  let S3 := [StepFnTyLLL A, SymLLL, LLLTy.lolli A A]
  wrapLams [T, T, T, ActionFnTyLLL Q A B, ContLLL Q A B]
    (.app (.app (unpopOneLLL A B) (.var 4))
      (wrapLams S3
        (.app (.app (unpopOneLLL A B) (.var 6))
          (wrapLams S3
            (.app (.app (unpopOneLLL A B) (.var 8))
              (wrapLams S3
                (appArgs (.var 10)
                  [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9])))))))

/-- `unpop3LLL Q A B` has closed type
`(TapeAccLLL A ⊸ TapeAccLLL A)^3 ⊸ ActionFnTyLLL Q A B ⊸ ContLLL Q A B ⊸ B`. -/
theorem unpop3LLL_hasType (Q : Nat) (A B : LLLTy) :
    HasLLLType [] (unpop3LLL Q A B)
      (.lolli (.lolli (TapeAccLLL A) (TapeAccLLL A))
        (.lolli (.lolli (TapeAccLLL A) (TapeAccLLL A))
          (.lolli (.lolli (TapeAccLLL A) (TapeAccLLL A))
            (.lolli (ActionFnTyLLL Q A B) (.lolli (ContLLL Q A B) B))))) := by
  let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
  let Γ5 : LinCtx := [some (ContLLL Q A B), some (ActionFnTyLLL Q A B), some T, some T, some T]
  let Γ8 : LinCtx := [some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (ContLLL Q A B), some (ActionFnTyLLL Q A B), some T, some T, none]
  let Γ11 : LinCtx := [some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (ContLLL Q A B), some (ActionFnTyLLL Q A B), some T, none, none]
  let Γ14 : LinCtx := [some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (.lolli A A), some SymLLL, some (StepFnTyLLL A),
    some (ContLLL Q A B), some (ActionFnTyLLL Q A B), none, none, none]
  have h5 : Γ5.length = 5 := rfl
  have h8 : Γ8.length = 8 := rfl
  have h11 : Γ11.length = 11 := rfl
  have h14 : Γ14.length = 14 := rfl
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
  change HasLLLType Γ5 _ B
  rw [← maskCtx_allTrue Γ5]
  refine hasLLLType_closed_app2 (unpopOneLLL_hasType A B)
    (ctxSplit_mask Γ5 (· == 4) (fun i => !(i == 4)) _ (by rw [h5]; decide) (by rw [h5]; decide))
    (hasLLLType_mask_var Γ5 _ 4 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasLLLType Γ8 _ B
  rw [← maskCtx_allTrue Γ8]
  refine hasLLLType_closed_app2 (unpopOneLLL_hasType A B)
    (ctxSplit_mask Γ8 (· == 6) (fun i => !(i == 6)) _ (by rw [h8]; decide) (by rw [h8]; decide))
    (hasLLLType_mask_var Γ8 _ 6 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasLLLType Γ11 _ B
  rw [← maskCtx_allTrue Γ11]
  refine hasLLLType_closed_app2 (unpopOneLLL_hasType A B)
    (ctxSplit_mask Γ11 (· == 8) (fun i => !(i == 8)) _ (by rw [h11]; decide) (by rw [h11]; decide))
    (hasLLLType_mask_var Γ11 _ 8 T rfl (fun _ _ => rfl)) ?_
  refine .lolliI (.lolliI (.lolliI ?_))
  change HasLLLType Γ14 _ B
  have hv := fun i C (hg : Γ14[i]? = some (some C)) =>
    hasLLLType_mask_var Γ14 (· == i) i C hg (fun _ _ => rfl)
  have hst : ∀ (m₁ m₂ : Nat → Bool) {u v : LLLTerm} {X Y : LLLTy},
      (∀ i < 14, m₁ i = true → m₂ i = false) →
      HasLLLType (maskCtx Γ14 m₁) u (.lolli X Y) → HasLLLType (maskCtx Γ14 m₂) v X →
      HasLLLType (maskCtx Γ14 (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .lolliE (ctxSplit_mask Γ14 m₁ m₂ _ (by rw [h14]; exact hd) (fun _ _ => rfl)) hu hv'
  have h1 := hst _ _ (by decide) (hv 10 _ rfl) (hv 8 _ rfl)
  have h2 := hst _ _ (by decide) h1 (hv 7 _ rfl)
  have h3 := hst _ _ (by decide) h2 (hv 6 _ rfl)
  have h4 := hst _ _ (by decide) h3 (hv 5 _ rfl)
  have h5' := hst _ _ (by decide) h4 (hv 4 _ rfl)
  have h6 := hst _ _ (by decide) h5' (hv 3 _ rfl)
  have h7 := hst _ _ (by decide) h6 (hv 2 _ rfl)
  have h8' := hst _ _ (by decide) h7 (hv 1 _ rfl)
  have h9 := hst _ _ (by decide) h8' (hv 0 _ rfl)
  have h10 := hst _ _ (by decide) h9 (hv 9 _ rfl)
  have heq : maskCtx Γ14 (fun i => ((((((((((i == 10 || i == 8) || i == 7) || i == 6) ||
      i == 5) || i == 4) || i == 3) || i == 2) || i == 1) || i == 0) || i == 9)) = Γ14 := by
    rw [← maskCtx_allTrue Γ14]
    rfl
  exact heq ▸ h10

private theorem subst_appArgs (σ : Nat → LLLTerm) (f : LLLTerm) (args : List LLLTerm) :
    subst σ (appArgs f args) = appArgs (subst σ f) (args.map (subst σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => exact ih (.app f a)

private theorem subst_pref_ren (m : Nat) (vs : List LLLTerm) (hm : vs.length = m) (u : LLLTerm) :
    subst (fun x => if h : x < vs.length then vs[x] else .var (x - vs.length))
      (rename (· + m) u) = u :=
  subst_pref_zero m vs hm u

private theorem pref_hit (i : Nat) (vs : List LLLTerm) (hi : i < vs.length) :
    (if h : i < vs.length then vs[i] else .var (i - vs.length)) = vs[i] := by
  simp [hi]

private theorem liftSubst_pref_hit (k i : Nat) (vs : List LLLTerm) (hk : k ≤ i)
    (hi : i - k < vs.length) :
    liftSubst k (fun x => if h : x < vs.length then vs[x] else .var (x - vs.length)) i =
      rename (· + k) vs[i - k] := by
  simp [liftSubst, show ¬ i < k by omega, hi]

private theorem subst_lift_pref_ren (m k : Nat) (vs : List LLLTerm) (hm : vs.length = m) (u : LLLTerm) :
    subst (liftSubst k (fun x => if h : x < vs.length then vs[x] else .var (x - vs.length)))
      (rename (· + (k + m)) u) = rename (· + k) u := by
  rw [subst_rename_all.1, rename_eq_subst_all.1]
  exact subst_congr_all.1 u fun z => by
    simp [liftSubst, hm, show ¬ z + (k + m) < k by omega,
      show ¬ z + (k + m) - k < m by omega, show z + (k + m) - k - m = z by omega, rename]

private theorem unpop3LLL_spec (Q : Nat) (A B : LLLTy) {P Res : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) {L R Out : List BinaryMachine.Symbol} {tags : List (Option Bool)}
    {tL tR tO actFn K : LLLTerm}
    (hL : RepresentsStackLLL (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)) L tags tL)
    (hR : RepresentsStackLLL (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)) R tags tR)
    (hO : RepresentsStackLLL (fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)) Out tags tO)
    (hact : ∀ fL sL tl fR sR tr fO sO tO',
      IsPoppedTripleLLL A P L tags fL sL tl →
      IsPoppedTripleLLL A P R tags fR sR tr →
      IsPoppedTripleLLL A P Out tags fO sO tO' →
      TagWrap tags (appArgs actFn [fL, sL, tl, fR, sR, tr, fO, sO, tO', K]) Res) :
    TagWrap tags (appArgs (unpop3LLL Q A B) [tL, tR, tO, actFn, K]) Res := by
  have hu1_cl := hasLLLType_closed_zero (unpopOneLLL_hasType A B)
  have hu1_occ : ∀ k, occCount k (unpopOneLLL A B) = 0 :=
    fun k => occCount_eq_zero_closed.1 _ hu1_cl (Nat.zero_le k)
  let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
  let S3 := [StepFnTyLLL A, SymLLL, LLLTy.lolli A A]
  let b3 := wrapLams S3 (appArgs (.var 10)
    [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, .var 9])
  let b2 := wrapLams S3 (.app (.app (unpopOneLLL A B) (.var 8)) b3)
  let b1 := wrapLams S3 (.app (.app (unpopOneLLL A B) (.var 6)) b2)
  let b0 : LLLTerm := .app (.app (unpopOneLLL A B) (.var 4)) b1
  have hht := unpop3LLL_hasType Q A B
  have hred0 := appArgs_wrapLams_red [tL, tR, tO, actFn, K]
    [T, T, T, ActionFnTyLLL Q A B, ContLLL Q A B] b0 rfl
    (fun i _ => wrapLams_body_occ_le_one [T, T, T, ActionFnTyLLL Q A B, ContLLL Q A B] hht i)
  have hrev5 : [tL, tR, tO, actFn, K].reverse = [K, actFn, tO, tR, tL] := rfl
  rw [hrev5] at hred0
  have hS3_len : S3.length = 3 := rfl
  simp only [b0, b1, b2, b3, substPrefix, subst, subst_wrapLams, hS3_len, liftSubst_add',
    subst_appArgs, List.map_cons, List.map_nil, subst_closed0 hu1_cl,
    pref_hit 4 [K, actFn, tO, tR, tL] (by simp),
    liftSubst_pref_hit 3 6 [K, actFn, tO, tR, tL] (by omega) (by simp),
    liftSubst_pref_hit 6 8 [K, actFn, tO, tR, tL] (by omega) (by simp),
    show (3 + 3 : Nat) = 6 from rfl, show (3 + 6 : Nat) = 9 from rfl,
    liftSubst_pref_hit 9 10 [K, actFn, tO, tR, tL] (by omega) (by simp),
    liftSubst_pref_hit 9 9 [K, actFn, tO, tR, tL] (by omega) (by simp)] at hred0
  simp [liftSubst] at hred0
  change TagWrap tags (appArgs (wrapLams [T, T, T, ActionFnTyLLL Q A B, ContLLL Q A B] b0)
    [tL, tR, tO, actFn, K]) Res
  refine .step hred0 (unpopOneLLL_spec A B hP hL fun fL sL tl hfL => ?_)
  have hred1 := appArgs_wrapLams_red [fL, sL, tl] S3
    (.app (.app (unpopOneLLL A B) (rename (· + 3) tR))
      (wrapLams S3 (.app (.app (unpopOneLLL A B) (rename (· + 6) tO))
        (wrapLams S3 (appArgs (rename (· + 9) actFn)
          [.var 8, .var 7, .var 6, .var 5, .var 4, .var 3, .var 2, .var 1, .var 0,
           rename (· + 9) K])))))
    rfl (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      simp [S3, appArgs, occCount, hu1_occ, occCount_ren_add_zero 3 _ i hi,
        occCount_wrapLams, occCount_ren_add_zero 9 _ (i + 6) (by omega),
        occCount_ren_add_zero 6 _ (i + 3) (by omega)]
      split_ifs <;> omega)
  have hrev3a : [fL, sL, tl].reverse = [tl, sL, fL] := rfl
  rw [hrev3a] at hred1
  simp only [substPrefix, subst, subst_wrapLams, hS3_len, liftSubst_add', subst_appArgs,
    List.map_cons, List.map_nil, subst_closed0 hu1_cl,
    subst_pref_ren 3 [tl, sL, fL] rfl,
    subst_lift_pref_ren 3 3 [tl, sL, fL] rfl,
    subst_lift_pref_ren 3 6 [tl, sL, fL] rfl,
    show (3 + 3 : Nat) = 6 from rfl,
    liftSubst_pref_hit 6 8 [tl, sL, fL] (by omega) (by simp),
    liftSubst_pref_hit 6 7 [tl, sL, fL] (by omega) (by simp),
    liftSubst_pref_hit 6 6 [tl, sL, fL] (by omega) (by simp)] at hred1
  simp [liftSubst] at hred1
  refine .step hred1 (unpopOneLLL_spec A B hP hR fun fR sR tr hfR => ?_)
  have hred2 := appArgs_wrapLams_red [fR, sR, tr] S3
    (.app (.app (unpopOneLLL A B) (rename (· + 3) tO))
      (wrapLams S3 (appArgs (rename (· + 6) actFn)
        [rename (· + 6) fL, rename (· + 6) sL, rename (· + 6) tl,
         .var 5, .var 4, .var 3, .var 2, .var 1, .var 0, rename (· + 6) K])))
    rfl (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      simp [S3, appArgs, occCount, hu1_occ, occCount_ren_add_zero 3 _ i hi,
        occCount_wrapLams, occCount_ren_add_zero 6 _ (i + 3) (by omega)]
      split_ifs <;> omega)
  have hrev3b : [fR, sR, tr].reverse = [tr, sR, fR] := rfl
  rw [hrev3b] at hred2
  simp only [substPrefix, subst, subst_wrapLams, hS3_len, subst_appArgs,
    List.map_cons, List.map_nil, subst_closed0 hu1_cl,
    subst_pref_ren 3 [tr, sR, fR] rfl,
    subst_lift_pref_ren 3 3 [tr, sR, fR] rfl,
    liftSubst_pref_hit 3 5 [tr, sR, fR] (by omega) (by simp),
    liftSubst_pref_hit 3 4 [tr, sR, fR] (by omega) (by simp),
    liftSubst_pref_hit 3 3 [tr, sR, fR] (by omega) (by simp)] at hred2
  simp [liftSubst] at hred2
  refine .step hred2 (unpopOneLLL_spec A B hP hO fun fO sO tO' hfO => ?_)
  have hred3 := appArgs_wrapLams_red [fO, sO, tO'] S3
    (appArgs (rename (· + 3) actFn)
      [rename (· + 3) fL, rename (· + 3) sL, rename (· + 3) tl,
       rename (· + 3) fR, rename (· + 3) sR, rename (· + 3) tr,
       .var 2, .var 1, .var 0, rename (· + 3) K])
    rfl (fun i hi => by
      simp only [List.length_cons, List.length_nil] at hi
      simp [appArgs, occCount, occCount_ren_add_zero 3 _ i hi]
      split_ifs <;> omega)
  have hrev3c : [fO, sO, tO'].reverse = [tO', sO, fO] := rfl
  rw [hrev3c] at hred3
  simp only [substPrefix, subst_appArgs, List.map_cons, List.map_nil,
    subst_pref_ren 3 [tO', sO, fO] rfl, subst,
    pref_hit 2 [tO', sO, fO] (by simp),
    pref_hit 1 [tO', sO, fO] (by simp),
    pref_hit 0 [tO', sO, fO] (by simp)] at hred3
  simp at hred3
  exact .step hred3 (hact fL sL tl fR sR tr fO sO tO'
    (by cases L <;> exact hfL) (by cases R <;> exact hfR) (by cases Out <;> exact hfO))


/-! ## Section 3c: Transition Dispatch & `RepresentsConfigLLL` (`configTransLLL`) -/

/-- Closed dispatcher `dispatchTransLLL Q A B trans : SymLLL ⊸ FinLLL Q ⊸ ActionFnTyLLL Q A B`
routing on head symbol and control state to apply `trans`. -/
def dispatchTransLLL (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : LLLTerm :=
  finCaseClosedLLL 3 fun sIdx =>
    finCaseClosedLLL Q fun qIdx =>
      applyConfigActionLLL Q A B (natToSym sIdx) (trans qIdx (natToSym sIdx))

/-- `dispatchTransLLL Q A B trans` has closed type `SymLLL ⊸ FinLLL Q ⊸ ActionFnTyLLL Q A B`. -/
theorem dispatchTransLLL_hasType (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasLLLType [] (dispatchTransLLL Q A B trans)
      (.lolli SymLLL (.lolli (FinLLL Q) (ActionFnTyLLL Q A B))) := by
  refine finCaseClosedLLL_hasType 3 (.lolli (FinLLL Q) (ActionFnTyLLL Q A B)) _ fun sIdx _ => ?_
  exact finCaseClosedLLL_hasType Q (ActionFnTyLLL Q A B) _ fun qIdx _ =>
    applyConfigActionLLL_hasType Q A B (natToSym sIdx) (trans qIdx (natToSym sIdx))

private theorem dispatchTransLLL_spec (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {s : BinaryMachine.Symbol} {q : Nat} (hq : q < max 1 Q)
    {sTerm qTerm : LLLTerm} (hs : ReducesTo sTerm (symValLLL s)) (hq' : ReducesTo qTerm (finValLLL Q q)) :
    ReducesTo (.app (.app (dispatchTransLLL Q A B trans) sTerm) qTerm)
      (applyConfigActionLLL Q A B s (trans q s)) := by
  have hr1 : ReducesTo (.app (dispatchTransLLL Q A B trans) sTerm)
      (finCaseClosedLLL Q fun qIdx => applyConfigActionLLL Q A B s (trans qIdx s)) := by
    refine reduces_trans (reduces_appR hs) ?_
    simpa [dispatchTransLLL, symValLLL, natToSym_symToNat] using
      finCaseClosedLLL_red 3 (symToNat s) (.lolli (FinLLL Q) (ActionFnTyLLL Q A B))
        (fun sIdx => finCaseClosedLLL Q fun qIdx =>
          applyConfigActionLLL Q A B (natToSym sIdx) (trans qIdx (natToSym sIdx)))
        (symToNat_lt s)
        (fun sIdx _ => finCaseClosedLLL_hasType Q (ActionFnTyLLL Q A B) _ fun qIdx _ =>
          applyConfigActionLLL_hasType Q A B (natToSym sIdx) (trans qIdx (natToSym sIdx)))
  have hr2 := finCaseClosedLLL_red Q q (ActionFnTyLLL Q A B)
    (fun qIdx => applyConfigActionLLL Q A B s (trans qIdx s)) hq
    (fun qIdx _ => applyConfigActionLLL_hasType Q A B s (trans qIdx s))
  exact reduces_trans (reduces_app hr1 hq') hr2

/-- Continuation-passing semantic invariant `RepresentsConfigLLL Q st tags cfg` asserting that
`cfg : ConfigLLL Q` simulates 3-stack configuration `st` under arbitrary stack-element invariant `P`. -/
def RepresentsConfigLLL (Q : Nat) (st : ConfigState) (tags : List (Option Bool))
    (cfg : LLLTerm) : Prop :=
  st.1 < max 1 Q ∧
  ∀ (A B : LLLTy) (P Res : List (Option Bool) → LLLTerm → Prop),
    TagRenInv P → TagRenInv Res →
    ∀ {tgk : List (Option Bool)} {ρ : Nat → Nat} {g ks : LLLTerm},
      TagRen tags tgk ρ →
      closedAt 0 g = true →
      (∀ tgk', P tgk' g) →
      TagWrap tgk ks (EvalParaL 1 (fun tg' k' => closedAt 0 k' = true ∧
        ∀ (tg'' : List (Option Bool)) (ρ'' : Nat → Nat), TagRen tg' tg'' ρ'' →
          ∀ tL tR tO : LLLTerm,
            RepresentsStackLLL P st.2.1 tg'' tL →
            RepresentsStackLLL P st.2.2.2.1 tg'' tR →
            RepresentsStackLLL P st.2.2.2.2 tg'' tO →
            TagWrap tg'' (.app (.app (.app (.app (.app k' tL) tR) tO) (symValLLL st.2.2.1))
              (finValLLL Q st.1)) Res)) →
      TagWrap tgk (.app (.app (.tApp (.tApp (rename ρ cfg) A) B) (.lightProm none g)) ks)
        (EvalParaL 1 Res)

/-- `RepresentsConfigLLL` is preserved backward along `ReducesTo`. -/
theorem representsConfigLLL_back {Q : Nat} {st : ConfigState} {tags : List (Option Bool)}
    {t t' : LLLTerm} (hr : ReducesTo t t') (h : RepresentsConfigLLL Q st tags t') :
    RepresentsConfigLLL Q st tags t := by
  refine ⟨h.1, fun A B P Res hP hRes _ ρ _ _ hρ hg hPg hks => ?_⟩
  exact .step (reduces_appL (reduces_appL (reduces_tApp (reduces_tApp (reduces_rename ρ hr)))))
    (h.2 A B P Res hP hRes hρ hg hPg hks)

/-- Depth-`d` paragraph-boxed configuration invariant `RepresentsConfigPara d Q st t`. -/
def RepresentsConfigPara (d Q : Nat) (st : ConfigState) (t : LLLTerm) : Prop :=
  EvalParaL d (fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q st [] y) [] t

/-- `RepresentsConfigPara` is preserved backward along `ReducesTo`. -/
theorem representsConfigPara_back {d Q : Nat} {st : ConfigState} {t t' : LLLTerm}
    (hr : ReducesTo t t') (h : RepresentsConfigPara d Q st t') :
    RepresentsConfigPara d Q st t :=
  evalParaL_backClosed d (fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q st [] y) [] t t' hr h

private theorem tySubstTerm_appArgs (σ : Nat → LLLTy) (f : LLLTerm) (args : List LLLTerm) :
    tySubstTerm σ (appArgs f args) = appArgs (tySubstTerm σ f) (args.map (tySubstTerm σ)) := by
  induction args generalizing f with
  | nil => rfl
  | cons a args ih => exact ih (.app f a)

private theorem tySubstTerm_wrapLams (σ : Nat → LLLTy) (tys : List LLLTy) (b : LLLTerm) :
    tySubstTerm σ (wrapLams tys b) = wrapLams (tys.map (tySubst σ)) (tySubstTerm σ b) := by
  induction tys with
  | nil => rfl
  | cons ty tys ih => simp [wrapLams, tySubstTerm, ih]

private theorem tySubstTerm_finValLLL (σ : Nat → LLLTy) :
    ∀ n i : Nat, tySubstTerm σ (finValLLL n i) = finValLLL n i
  | 0, _ => rfl
  | 1, _ => rfl
  | _ + 2, 0 => by simp [finValLLL, tySubstTerm, tySubst_finLLL]
  | n + 2, i + 1 => by
      simp [finValLLL, tySubstTerm, tySubstTerm_finValLLL σ (n + 1) i]
      rfl

private theorem tySubstTerm_symValLLL (σ : Nat → LLLTy) (s : BinaryMachine.Symbol) :
    tySubstTerm σ (symValLLL s) = symValLLL s :=
  tySubstTerm_finValLLL σ 3 (symToNat s)

private theorem tySubstTerm_finCaseClosedLLL (σ : Nat → LLLTy) :
    ∀ (n : Nat) (br : Nat → LLLTerm),
      tySubstTerm σ (finCaseClosedLLL n br) = finCaseClosedLLL n (fun i => tySubstTerm σ (br i))
  | 0, _ => rfl
  | 1, _ => rfl
  | n + 2, br => by
      simp [finCaseClosedLLL, tySubstTerm, tySubstTermList, tySubst_finLLL,
        tySubstTerm_finCaseClosedLLL σ (n + 1) (fun j => br (j + 1))]

private theorem tySubstTerm_idLLL (σ : Nat → LLLTy) (A : LLLTy) :
    tySubstTerm σ (idLLL A) = idLLL (tySubst σ A) := rfl

private theorem tySubstTerm_discardFinLLL (σ : Nat → LLLTy) (n : Nat) (A : LLLTy) :
    tySubstTerm σ (discardFinLLL n A) = discardFinLLL n (tySubst σ A) := by
  simp [discardFinLLL, tySubstTerm_finCaseClosedLLL, tySubstTerm_idLLL]

private theorem tySubstTerm_pushCellLLL (σ : Nat → LLLTy) (A : LLLTy) :
    tySubstTerm σ (pushCellLLL A) = pushCellLLL (tySubst σ A) := by
  simp [pushCellLLL, tySubstTerm, StepFnTyLLL, tySubst, tySubst_finLLL]

private theorem tySubstTerm_liftStepLLL (σ : Nat → LLLTy) (A : LLLTy) :
    tySubstTerm σ (liftStepLLL A) = liftStepLLL (tySubst σ A) := by
  simp [liftStepLLL, tySubstTerm, StepFnTyLLL, TapeAccLLL, tySubst, tySubst_finLLL,
    tySubstTerm_pushCellLLL]

private theorem tySubstTerm_popSeedLLL (σ : Nat → LLLTy) (A : LLLTy) :
    tySubstTerm σ (popSeedLLL A) = popSeedLLL (tySubst σ A) := by
  simp [popSeedLLL, idStepLLL, tySubstTerm, tySubstTerm_discardFinLLL, tySubstTerm_symValLLL,
    tySubstTerm_idLLL, tySubst_finLLL]

private theorem tySubstTerm_unpopOneLLL (σ : Nat → LLLTy) (A C : LLLTy) :
    tySubstTerm σ (unpopOneLLL A C) = unpopOneLLL (tySubst σ A) (tySubst σ C) := by
  simp [unpopOneLLL, tySubstTerm, StepFnTyLLL, TapeAccLLL, tySubst, tySubst_finLLL,
    tySubstTerm_popSeedLLL]

private theorem tySubstTerm_applyConfigActionLLL (σ : Nat → LLLTy) (Q : Nat) (A B : LLLTy)
    (s : BinaryMachine.Symbol) (act : ConfigAction Q) :
    tySubstTerm σ (applyConfigActionLLL Q A B s act) =
      applyConfigActionLLL Q (tySubst σ A) (tySubst σ B) s act := by
  cases act <;> simp [applyConfigActionLLL, tySubstTerm_wrapLams, StepFnTyLLL, ContLLL,
    tySubst, tySubst_finLLL, tySubstTerm, tySubstTerm_pushCellLLL, tySubstTerm_discardFinLLL,
    tySubstTerm_symValLLL, tySubstTerm_finValLLL]


private theorem tySubstTerm_unpop3LLL (σ : Nat → LLLTy) (Q : Nat) (A B : LLLTy) :
    tySubstTerm σ (unpop3LLL Q A B) = unpop3LLL Q (tySubst σ A) (tySubst σ B) := by
  simp [unpop3LLL, tySubstTerm_wrapLams, TapeAccLLL, ActionFnTyLLL, ContLLL, StepFnTyLLL,
    tySubst, tySubst_finLLL, tySubstTerm, tySubstTerm_unpopOneLLL, tySubstTerm_appArgs]

private theorem tySubstTerm_dispatchTransLLL (σ : Nat → LLLTy) (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    tySubstTerm σ (dispatchTransLLL Q A B trans) =
      dispatchTransLLL Q (tySubst σ A) (tySubst σ B) trans := by
  simp [dispatchTransLLL, tySubstTerm_finCaseClosedLLL, tySubstTerm_applyConfigActionLLL]

/-- Inner continuation transformer body inside `configTransLLL`, unpacking `tL, tR, tO`
via `unpop3LLL` and dispatching to `applyConfigActionLLL`. -/
def mkContBodyLLL (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : LLLTerm :=
  let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
  wrapLams [T, T, T, SymLLL, FinLLL Q]
    (appArgs (unpop3LLL Q A B)
      [.var 4, .var 3, .var 2,
       .app (.app (dispatchTransLLL Q A B trans) (.var 1)) (.var 0), .var 5])

private theorem tySubstTerm_mkContBodyLLL (σ : Nat → LLLTy) (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    tySubstTerm σ (mkContBodyLLL Q A B trans) =
      mkContBodyLLL Q (tySubst σ A) (tySubst σ B) trans := by
  simp [mkContBodyLLL, tySubstTerm_wrapLams, TapeAccLLL, StepFnTyLLL, tySubst, tySubst_finLLL,
    tySubstTerm_appArgs, tySubstTerm_unpop3LLL, tySubstTerm, tySubstTerm_dispatchTransLLL]

private theorem mkContBodyLLL_hasType (Q : Nat) (A B : LLLTy)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasLLLType [some (ContLLL Q A B)] (mkContBodyLLL Q A B trans)
      (ContLLL Q (TapeAccLLL A) B) := by
  let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
  let Γ6 : LinCtx := [some (FinLLL Q), some SymLLL, some T, some T, some T, some (ContLLL Q A B)]
  have h6 : Γ6.length = 6 := rfl
  refine .lolliI (.lolliI (.lolliI (.lolliI (.lolliI ?_))))
  change HasLLLType Γ6 _ B
  have hv := fun i C (hg : Γ6[i]? = some (some C)) =>
    hasLLLType_mask_var Γ6 (· == i) i C hg (fun _ _ => rfl)
  have hst : ∀ (m₁ m₂ : Nat → Bool) {u v : LLLTerm} {X Y : LLLTy},
      (∀ i < 6, m₁ i = true → m₂ i = false) →
      HasLLLType (maskCtx Γ6 m₁) u (.lolli X Y) → HasLLLType (maskCtx Γ6 m₂) v X →
      HasLLLType (maskCtx Γ6 (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .lolliE (ctxSplit_mask Γ6 m₁ m₂ _ (by rw [h6]; exact hd) (fun _ _ => rfl)) hu hv'
  have h0 : HasLLLType (maskCtx Γ6 (fun _ => false)) (unpop3LLL Q A B) _ :=
    hasLLLType_closed_weaken (unpop3LLL_hasType Q A B)
  have h1 := hst _ _ (by decide) h0 (hv 4 _ rfl)
  have h2 := hst _ _ (by decide) h1 (hv 3 _ rfl)
  have h3 := hst _ _ (by decide) h2 (hv 2 _ rfl)
  have hd1 := hasLLLType_closed_app (dispatchTransLLL_hasType Q A B trans) (hv 1 _ rfl)
  have hd2 := hst _ _ (by decide) hd1 (hv 0 _ rfl)
  have h4 := hst _ _ (by decide) h3 hd2
  have h5 := hst _ _ (by decide) h4 (hv 5 _ rfl)
  have heq : maskCtx Γ6 (fun i =>
      ((((false || i == 4) || i == 3) || i == 2) || ((i == 1) || i == 0)) || i == 5) = Γ6 := by
    rw [← maskCtx_allTrue Γ6]; rfl
  exact heq ▸ h5

/-- Single-step configuration transformer `configTransLLL Q trans : ConfigLLL Q ⊸ ConfigLLL Q`
applying `trans q s` cell-conserving to a three-stack `ConfigLLL Q` configuration. -/
def configTransLLL (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : LLLTerm :=
  .lam (ConfigLLL Q) (.tLam (.tLam
    (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
      (.app (.app (.tApp (.tApp (.var 2) (TapeAccLLL (.tvar 1))) (.tvar 0))
        (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0))))
        (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans)))))))

private theorem tySubst_tySubstTop_tyShift (B C : LLLTy) :
    tySubst (fun | 0 => B | k + 1 => .tvar k) (tyShift C) = C := by
  dsimp only [tyShift]
  rw [tySubst_tyRename]
  exact tySubst_id C

private theorem tySubst_tyShift_lift1 (B C : LLLTy) :
    tySubst (liftTySubst (fun | 0 => B | k + 1 => .tvar k)) (tyRename (liftTyRen Nat.succ) C) = C := by
  rw [tySubst_tyRename]
  refine (tySubst_congr C fun x => ?_).trans (tySubst_id C)
  cases x with
  | zero => rfl
  | succ _ => rfl

/-- `configTransLLL Q trans` has closed type `ConfigLLL Q ⊸ ConfigLLL Q`. -/
theorem configTransLLL_hasType (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasLLLType [] (configTransLLL Q trans) (.lolli (ConfigLLL Q) (ConfigLLL Q)) := by
  refine .lolliI (.forallI (.forallI ?_))
  have hctx : ctxTyRename Nat.succ (ctxTyRename Nat.succ [some (ConfigLLL Q)]) =
      [some (ConfigLLL Q)] := by
    simp [ctxTyRename, tyRename_configLLL]
  rw [hctx]
  refine .lolliI (.lolliI ?_)
  have hfg : HasLLLType [none, none, some (ConfigLLL Q)]
      (.tApp (.tApp (.var 2) (TapeAccLLL (.tvar 1))) (.tvar 0))
      (.lolli (.bang (StepFnTyLLL (TapeAccLLL (.tvar 1))))
        (.lolli (.para (ContLLL Q (TapeAccLLL (.tvar 1)) (.tvar 0))) (.para (.tvar 0)))) := by
    have hv2 : HasLLLType [none, none, some (ConfigLLL Q)] (.var 2) (ConfigLLL Q) := .var rfl
    have hta := HasLLLType.forallE (B := TapeAccLLL (.tvar 1)) hv2
    have hty1 : tySubstTop (.forallTy (.lolli (.bang (StepFnTyLLL (.tvar 1)))
          (.lolli (.para (ContLLL Q (.tvar 1) (.tvar 0))) (.para (.tvar 0)))))
          (TapeAccLLL (.tvar 1)) =
        .forallTy (.lolli (.bang (StepFnTyLLL (tyShift (TapeAccLLL (.tvar 1)))))
          (.lolli (.para (ContLLL Q (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0))) (.para (.tvar 0)))) := by
      simp only [tySubstTop, tySubst, liftTySubst, StepFnTyLLL, tySubst_contLLL, tySubst_finLLL]
    have htb := HasLLLType.forallE (B := .tvar 0) (hty1 ▸ hta)
    have hty_sh : tySubstTop (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0) = TapeAccLLL (.tvar 1) := by
      dsimp only [tySubstTop, tyShift]
      rw [tySubst_tyRename]
      exact tySubst_id _
    have hty2 : tySubstTop (.lolli (.bang (StepFnTyLLL (tyShift (TapeAccLLL (.tvar 1)))))
          (.lolli (.para (ContLLL Q (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0))) (.para (.tvar 0))))
          (.tvar 0) =
        .lolli (.bang (StepFnTyLLL (TapeAccLLL (.tvar 1))))
          (.lolli (.para (ContLLL Q (TapeAccLLL (.tvar 1)) (.tvar 0))) (.para (.tvar 0))) := by
      change LLLTy.lolli (.bang (.lolli (tySubstTop SymLLL (.tvar 0))
          (.lolli (tySubstTop (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0))
            (tySubstTop (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0)))))
        (.lolli (.para (tySubstTop (ContLLL Q (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0)) (.tvar 0)))
          (.para (.tvar 0))) = _
      have hcont_sub : tySubstTop (ContLLL Q (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0)) (.tvar 0) =
          ContLLL Q (TapeAccLLL (.tvar 1)) (.tvar 0) := by
        dsimp only [tySubstTop]
        rw [tySubst_contLLL]
        exact congrArg (ContLLL Q · (.tvar 0)) hty_sh
      have hsym : tySubstTop SymLLL (.tvar 0) = SymLLL := tySubst_finLLL 3 _
      change LLLTy.lolli (.bang (.lolli (tySubstTop SymLLL (.tvar 0))
          (.lolli (tySubstTop (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0))
            (tySubstTop (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0)))))
        (.lolli (.para (tySubstTop (ContLLL Q (tyShift (TapeAccLLL (.tvar 1))) (.tvar 0)) (.tvar 0)))
          (.para (.tvar 0))) = _
      rw [hcont_sub, hty_sh, hsym]
    exact hty2 ▸ htb
  have hbang : HasLLLType [none, some (.bang (StepFnTyLLL (.tvar 1))), none]
      (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0)))
      (.bang (StepFnTyLLL (TapeAccLLL (.tvar 1)))) :=
    .lightProm1 (.var rfl) (hasLLLType_closed_app (liftStepLLL_hasType (.tvar 1)) (.var rfl))
  have hpara : HasLLLType [some (.para (ContLLL Q (.tvar 1) (.tvar 0))), none, none]
      (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans))
      (.para (ContLLL Q (TapeAccLLL (.tvar 1)) (.tvar 0))) :=
    .paraProm (Bs := [(false, ContLLL Q (.tvar 1) (.tvar 0))])
      (.cons (.cons (.left _) (.cons .none (.cons .none .nil)))
        (@HasLLLType.var [some (.para (ContLLL Q (.tvar 1) (.tvar 0))), none, none] 0 _ rfl) .nil)
      (mkContBodyLLL_hasType Q (.tvar 1) (.tvar 0) trans)
  exact .lolliE (.cons (.right _) (.cons (.left _) (.cons (.left _) .nil)))
    (.lolliE (.cons .none (.cons (.right _) (.cons (.left _) .nil))) hfg hbang) hpara

private theorem evalConfigAction_fst_lt {Q : Nat} (s : BinaryMachine.Symbol)
    (act : ConfigAction Q) (st : ConfigState) :
    (evalConfigAction s act st).1 < max 1 Q := by
  rcases st with ⟨q, L, h, R, Out⟩
  cases act with
  | write _ _ hq' => exact hq'
  | moveLeft _ hq' => cases L <;> exact hq'
  | moveRight _ hq' => cases R <;> exact hq'
  | pushInput _ _ hq' => cases L <;> exact hq'
  | sweep _ _ hq' => cases R <;> exact hq'
  | clearLeft _ hq' => cases L <;> exact hq'
  | revOut _ hq' => cases Out <;> exact hq'

private theorem closedAt_mono_all :
    (∀ (t : LLLTerm) (k m : Nat), k ≤ m → closedAt k t = true → closedAt m t = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat), k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat), k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m hkm hx; simp only [closedAt, decide_eq_true_eq] at hx ⊢; omega
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih k m hkm h; exact ih (k + 1) (m + 1) (Nat.succ_le_succ hkm) h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (by omega) h.2⟩
  · intro _ _ ih k m hkm h; exact ih k m hkm h
  · intro _ _ ih k m hkm h; exact ih k m hkm h
  · intro _ _ _ _ ih1 ih2 _ _ k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ ih k m hkm h; exact ih k m hkm h
  · intro _ _ ih k m hkm h; exact ih k m hkm h
  · intro _ _ ih _ k m hkm h; exact ih k m hkm h
  · intro _ _ ih _ k m hkm h; exact ih k m hkm h
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAt, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 (k + 2) (m + 2) (by omega) h.2⟩
  · intro _ _ _ _; rfl
  · intro _ ih k m hkm h; exact ih k m hkm h
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm h
    simp only [closedAtList, Bool.and_eq_true] at h ⊢
    exact ⟨ih1 k m hkm h.1, ih2 k m hkm h.2⟩

private theorem closedAt_rename_all :
    (∀ (t : LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAt k t = true → (∀ x, x < k → ρ x < m) → closedAt m (rename ρ t) = true) ∧
    (∀ (o : Option LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtOpt k o = true → (∀ x, x < k → ρ x < m) → closedAtOpt m (renameOpt ρ o) = true) ∧
    (∀ (ts : List LLLTerm) (k m : Nat) (ρ : Nat → Nat),
      closedAtList k ts = true → (∀ x, x < k → ρ x < m) → closedAtList m (renameList ρ ts) = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m ρ hx hρ
    simp only [rename, closedAt, decide_eq_true_eq] at hx ⊢
    exact hρ x hx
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

private theorem closedAt_rename_add (t : LLLTerm) (d m : Nat) (h : closedAt m t = true) :
    closedAt (m + d) (rename (· + d) t) = true :=
  closedAt_rename_all.1 t m (m + d) (· + d) h fun _ hx => Nat.add_lt_add_right hx d

private theorem closedAt_subst_all :
    (∀ (t : LLLTerm) (k : Nat) (σ : Nat → LLLTerm),
      closedAt k t = true → (∀ x, x < k → closedAt 0 (σ x) = true) → closedAt 0 (subst σ t) = true) ∧
    (∀ (o : Option LLLTerm) (k : Nat) (σ : Nat → LLLTerm),
      closedAtOpt k o = true → (∀ x, x < k → closedAt 0 (σ x) = true) → closedAtOpt 0 (substOpt σ o) = true) ∧
    (∀ (ts : List LLLTerm) (k : Nat) (σ : Nat → LLLTerm),
      closedAtList k ts = true → (∀ x, x < k → closedAt 0 (σ x) = true) →
        closedAtList 0 (substList σ ts) = true) := by
  have aux :
      (∀ (t : LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
        closedAt k t = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAt m (subst σ t) = true) ∧
      (∀ (o : Option LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
        closedAtOpt k o = true → (∀ x, x < k → closedAt m (σ x) = true) → closedAtOpt m (substOpt σ o) = true) ∧
      (∀ (ts : List LLLTerm) (k m : Nat) (σ : Nat → LLLTerm),
        closedAtList k ts = true → (∀ x, x < k → closedAt m (σ x) = true) →
          closedAtList m (substList σ ts) = true) := by
    refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x k m σ hx hσ
      simp only [closedAt, decide_eq_true_eq] at hx
      exact hσ x hx
    · intro _ _ _ _ _; rfl
    · intro _ _ ih1 ih2 k m σ h hσ
      simp only [closedAt, Bool.and_eq_true] at h
      simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
    · intro _ b ih k m σ h hσ
      refine ih (k + 1) (m + 1) (liftSubst 1 σ) h fun x hx => ?_
      cases x with
      | zero => simp [liftSubst, closedAt]
      | succ x' =>
          simp only [liftSubst, show ¬ x' + 1 < 1 by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact Nat.add_comm m 1 ▸ closedAt_rename_add (σ x') 1 m (hσ x' (Nat.lt_of_succ_lt_succ hx))
    · intro _ _ ih1 ih2 k m σ h hσ
      simp only [closedAt, Bool.and_eq_true] at h
      simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
    · intro _ _ ih1 ih2 k m σ h hσ
      simp only [closedAt, Bool.and_eq_true] at h
      simp [subst, closedAt, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
    · intro _ b ih1 ih2 k m σ h hσ
      simp only [closedAt, Bool.and_eq_true] at h
      simp only [subst, closedAt, Bool.and_eq_true]
      refine ⟨ih1 k m σ h.1 hσ, ih2 (k + 2) (m + 2) (liftSubst 2 σ) h.2 fun x hx => ?_⟩
      by_cases hlt : x < 2
      · simp [liftSubst, hlt, closedAt]; omega
      · simp only [liftSubst, hlt, ↓reduceIte]
        exact closedAt_rename_add (σ (x - 2)) 2 m (hσ (x - 2) (by omega))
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
        exact closedAt_rename_add (σ (x - 2)) 2 m (hσ (x - 2) (by omega))
    · intro _ _ _ _ _; rfl
    · intro _ ih k m σ h hσ; exact ih k m σ h hσ
    · intro _ _ _ _ _; rfl
    · intro _ _ ih1 ih2 k m σ h hσ
      simp only [closedAtList, Bool.and_eq_true] at h
      simp [substList, closedAtList, ih1 k m σ h.1 hσ, ih2 k m σ h.2 hσ]
  exact ⟨fun t k σ h hσ => aux.1 t k 0 σ h hσ,
    fun o k σ h hσ => aux.2.1 o k 0 σ h hσ,
    fun ts k σ h hσ => aux.2.2 ts k 0 σ h hσ⟩

private theorem closedAt_substTop_0 {b c : LLLTerm}
    (hb : closedAt 1 b = true) (hc : closedAt 0 c = true) :
    closedAt 0 (substTop c b) = true :=
  closedAt_subst_all.1 b 1 _ hb fun x hx => by
    cases x with
    | zero => exact hc
    | succ _ => omega

private theorem tySubstTermTop_tyShiftTerm (t : LLLTerm) (B : LLLTy) :
    tySubstTermTop (tyShiftTerm t) B = t := by
  dsimp only [tySubstTermTop, tyShiftTerm]
  rw [tySubstTerm_comp_all.1]
  exact tySubstTerm_id_all.1 t

private theorem tySubst_substTop_tyShift (σ : Nat → LLLTy)
    (hS : ∀ k, σ (k + 1) = .tvar k) (C : LLLTy) :
    tySubst σ (tyShift C) = C := by
  dsimp only [tyShift]
  rw [tySubst_tyRename]
  exact (tySubst_congr C hS).trans (tySubst_id C)

private theorem tySubstTerm_substTop_tyShiftTerm (σ : Nat → LLLTy)
    (hS : ∀ k, σ (k + 1) = .tvar k) (t : LLLTerm) :
    tySubstTerm σ (tyShiftTerm t) = t := by
  dsimp only [tyShiftTerm]
  rw [tySubstTerm_comp_all.1]
  exact (tySubstTerm_congr_all.1 t hS).trans (tySubstTerm_id_all.1 t)

private theorem tySubstTerm_lift1_doubleShift (σ : Nat → LLLTy)
    (hS : ∀ k, σ (k + 1) = .tvar k) (t : LLLTerm) :
    tySubstTerm (liftTySubst σ) (tyShiftTerm (tyShiftTerm t)) = tyShiftTerm t := by
  dsimp only [tyShiftTerm]
  rw [tySubstTerm_comp_all.1, tySubstTerm_comp_all.1]
  exact tySubstTerm_congr_all.1 t fun x => by
    simp only [tySubst, liftTySubst, hS, tyShift, tyRename]

/-- Semantic preservation of `configTransLLL Q trans`: applying `configTransLLL Q trans` to a
configuration representing `st` yields a configuration representing
`evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st`. -/
theorem configTransLLL_spec {Q : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {st : ConfigState} {tags : List (Option Bool)} {cfg : LLLTerm}
    (hcfg : RepresentsConfigLLL Q st tags cfg) :
    RepresentsConfigLLL Q (evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st) tags
      (.app (configTransLLL Q trans) cfg) := by
  refine ⟨evalConfigAction_fst_lt _ _ _, ?_⟩
  intro A B P Res hP hRes tgk ρ g ks hρ hcg hPg hks
  have hct_cl := hasLLLType_closed_zero (configTransLLL_hasType Q trans)
  have hren_ct : rename ρ (configTransLLL Q trans) = configTransLLL Q trans := rename_closed0 hct_cl ρ
  let cfg' := rename ρ cfg
  have hc_ls := hasLLLType_closed_zero (liftStepLLL_hasType A)
  have hc_mc : closedAt 1 (mkContBodyLLL Q A B trans) = true :=
    (hasLLLType_occ_closed.1 (mkContBodyLLL_hasType Q A B trans)).2
  let shCfg := tyShiftTerm (tyShiftTerm (rename (· + 2) cfg'))
  have hsh_ren : shCfg = rename (· + 2) (tyShiftTerm (tyShiftTerm cfg')) := by
    dsimp only [shCfg, tyShiftTerm]
    rw [← tySubstTerm_rename_all.1, ← tySubstTerm_rename_all.1]
  have hb1 : ReducesTo (.app (configTransLLL Q trans) cfg')
      (.tLam (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1)))
        (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.app (.app (.tApp (.tApp shCfg (TapeAccLLL (.tvar 1))) (.tvar 0))
            (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0))))
            (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans))))))) := by
    have hht := configTransLLL_hasType Q trans
    cases hht with | lolliI hb =>
    have hocc : occCount 0 (match configTransLLL Q trans with | .lam _ body => body | _ => .unitVal) ≤ 1 :=
      hasLLLType_occCount_le_one hb 0
    have hsub : substTop cfg' (match configTransLLL Q trans with | .lam _ body => body | _ => .unitVal) =
        .tLam (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1)))
          (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
            (.app (.app (.tApp (.tApp shCfg (TapeAccLLL (.tvar 1))) (.tvar 0))
              (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0))))
              (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans)))))) := by
      have hren2 : rename (· + 1) (rename (· + 1) (tyShiftTerm (tyShiftTerm cfg'))) = shCfg := by
        rw [hsh_ren, rename_comp_all.1]
        rfl
      simp [configTransLLL, substTop, subst, substOpt, substList, liftSubst]
      exact ⟨hren2, rfl⟩
    exact hsub ▸ reduces_single (LLLStep.betaLolli (ConfigLLL Q) _ cfg' hocc)
  have hb2 : ReducesTo (.tApp (.tApp (.tLam (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1)))
        (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.app (.app (.tApp (.tApp shCfg (TapeAccLLL (.tvar 1))) (.tvar 0))
            (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0))))
            (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans))))))) A) B)
      (.lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
        (.app (.app (.tApp (.tApp (rename (· + 2) cfg') (TapeAccLLL A)) B)
          (.lightProm (some (.var 1)) (.app (liftStepLLL A) (.var 0))))
          (.paraProm [.var 0] (mkContBodyLLL Q A B trans))))) := by
    rw [hsh_ren]
    have hs1 : tySubstTermTop (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1)))
        (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.app (.app (.tApp (.tApp (rename (· + 2) (tyShiftTerm (tyShiftTerm cfg')))
            (TapeAccLLL (.tvar 1))) (.tvar 0))
            (.lightProm (some (.var 1)) (.app (liftStepLLL (.tvar 1)) (.var 0))))
            (.paraProm [.var 0] (mkContBodyLLL Q (.tvar 1) (.tvar 0) trans)))))) A =
        .tLam (.lam (.bang (StepFnTyLLL (tyShift A)))
          (.lam (.para (ContLLL Q (tyShift A) (.tvar 0)))
            (.app (.app (.tApp (.tApp (rename (· + 2) (tyShiftTerm cfg'))
              (TapeAccLLL (tyShift A))) (.tvar 0))
              (.lightProm (some (.var 1)) (.app (liftStepLLL (tyShift A)) (.var 0))))
              (.paraProm [.var 0] (mkContBodyLLL Q (tyShift A) (.tvar 0) trans))))) := by
      dsimp only [tySubstTermTop]
      simp only [tySubstTerm, tySubstTermOpt, tySubstTermList,
        tySubstTerm_liftStepLLL, tySubstTerm_mkContBodyLLL, tySubstTerm_rename_all.1]
      rw [tySubstTerm_lift1_doubleShift _ (fun _ => rfl) cfg']
      simp only [StepFnTyLLL, ContLLL, TapeAccLLL, tySubst, tySubst_finLLL, liftTySubst]
    have hs2 : tySubstTermTop (.lam (.bang (StepFnTyLLL (tyShift A)))
        (.lam (.para (ContLLL Q (tyShift A) (.tvar 0)))
          (.app (.app (.tApp (.tApp (rename (· + 2) (tyShiftTerm cfg'))
            (TapeAccLLL (tyShift A))) (.tvar 0))
            (.lightProm (some (.var 1)) (.app (liftStepLLL (tyShift A)) (.var 0))))
            (.paraProm [.var 0] (mkContBodyLLL Q (tyShift A) (.tvar 0) trans))))) B =
        .lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
          (.app (.app (.tApp (.tApp (rename (· + 2) cfg') (TapeAccLLL A)) B)
            (.lightProm (some (.var 1)) (.app (liftStepLLL A) (.var 0))))
            (.paraProm [.var 0] (mkContBodyLLL Q A B trans)))) := by
      dsimp only [tySubstTermTop]
      simp only [tySubstTerm, tySubstTermOpt, tySubstTermList, tySubst,
        tySubstTerm_liftStepLLL, tySubstTerm_mkContBodyLLL, tySubstTerm_rename_all.1]
      rw [tySubstTerm_substTop_tyShiftTerm _ (fun _ => rfl) cfg']
      simp only [StepFnTyLLL, ContLLL, TapeAccLLL, tySubst, tySubst_finLLL]
      rw [tySubst_substTop_tyShift _ (fun _ => rfl)]
    exact reduces_trans (reduces_tApp (reduces_single (hs1 ▸ LLLStep.betaForall _ A)))
      (reduces_single (hs2 ▸ LLLStep.betaForall _ B))
  have hb3 : ReducesTo (.app (.app (.lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
        (.app (.app (.tApp (.tApp (rename (· + 2) cfg') (TapeAccLLL A)) B)
          (.lightProm (some (.var 1)) (.app (liftStepLLL A) (.var 0))))
          (.paraProm [.var 0] (mkContBodyLLL Q A B trans))))) (.lightProm none g)) ks)
      (.app (.app (.tApp (.tApp cfg' (TapeAccLLL A)) B)
        (.lightProm (some (.lightProm none g)) (.app (liftStepLLL A) (.var 0))))
        (.paraProm [ks] (mkContBodyLLL Q A B trans))) := by
    have hred := appArgs_wrapLams_red [.lightProm none g, ks]
      [.bang (StepFnTyLLL A), .para (ContLLL Q A B)]
      (.app (.app (.tApp (.tApp (rename (· + 2) cfg') (TapeAccLLL A)) B)
        (.lightProm (some (.var 1)) (.app (liftStepLLL A) (.var 0))))
        (.paraProm [.var 0] (mkContBodyLLL Q A B trans)))
      rfl (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        simp [occCount, occCountOpt, occCountList, occCount_ren_add_zero 2 cfg' i hi]
        split_ifs <;> omega)
    have hrev : [.lightProm none g, ks].reverse = [ks, .lightProm none g] := rfl
    rw [hrev] at hred
    simp only [appArgs, wrapLams, substPrefix, subst, substOpt, substList,
      subst_pref_ren 2 [ks, .lightProm none g] rfl cfg',
      pref_hit 0 [ks, .lightProm none g] (by simp),
      pref_hit 1 [ks, .lightProm none g] (by simp)] at hred
    exact hred
  have hb4 : ReducesTo (.lightProm (some (.lightProm none g)) (.app (liftStepLLL A) (.var 0)))
      (.lightProm none (.app (liftStepLLL A) g)) := by
    have hocc : occCount 0 (.app (liftStepLLL A) (.var 0)) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hc_ls (Nat.zero_le 0)]
    have hcl1 : closedAt 1 (.app (liftStepLLL A) (.var 0)) = true := by
      have h1 := closedAt_mono_all.1 (liftStepLLL A) 0 1 (Nat.zero_le 1) hc_ls
      simp [closedAt, h1]
    have hsub : substTop g (.app (liftStepLLL A) (.var 0)) = .app (liftStepLLL A) g := by
      simp [substTop, subst, subst_closed0 hc_ls]
    exact hsub ▸ reduces_single (.betaLightLight0 g _ hocc hcl1 hcg)
  have hred_all : ReducesTo (.app (.app (.tApp (.tApp (rename ρ (.app (configTransLLL Q trans) cfg)) A) B)
      (.lightProm none g)) ks)
      (.app (.app (.tApp (.tApp cfg' (TapeAccLLL A)) B) (.lightProm none (.app (liftStepLLL A) g)))
        (.paraProm [ks] (mkContBodyLLL Q A B trans))) := by
    rw [rename, hren_ct]
    exact reduces_trans (reduces_appL (reduces_appL (reduces_tApp (reduces_tApp hb1))))
      (reduces_trans (reduces_appL (reduces_appL hb2))
        (reduces_trans hb3 (reduces_appL (reduces_appR hb4))))
  let P' : List (Option Bool) → LLLTerm → Prop :=
    fun tg t => ∃ f, P tg f ∧ ReducesTo t (.app (liftStepLLL A) f)
  have hP' : TagRenInv P' := fun tg₁ tg₂ ρ' t hρ'' ⟨f, hf, hrt⟩ =>
    ⟨rename ρ' f, hP tg₁ tg₂ ρ' f hρ'' hf, by
      simpa [rename, rename_closed0 hc_ls ρ'] using reduces_rename ρ' hrt⟩
  have hPg' : ∀ tgk', P' tgk' (.app (liftStepLLL A) g) := fun tgk' =>
    ⟨g, hPg tgk', reduces_refl _⟩
  have hcg' : closedAt 0 (.app (liftStepLLL A) g) = true := by simp [closedAt, hc_ls, hcg]
  have hks' : TagWrap tgk (.paraProm [ks] (mkContBodyLLL Q A B trans))
      (EvalParaL 1 (fun tg' k' => closedAt 0 k' = true ∧
        ∀ (tg'' : List (Option Bool)) (ρ'' : Nat → Nat), TagRen tg' tg'' ρ'' →
          ∀ tL tR tO : LLLTerm,
            RepresentsStackLLL P' st.2.1 tg'' tL →
            RepresentsStackLLL P' st.2.2.2.1 tg'' tR →
            RepresentsStackLLL P' st.2.2.2.2 tg'' tO →
            TagWrap tg'' (.app (.app (.app (.app (.app k' tL) tR) tO) (symValLLL st.2.2.1))
              (finValLLL Q st.1)) Res)) := by
    refine .base fun tg' ρ' hρ' => ?_
    obtain ⟨ks₀, hrks₀, hks₀⟩ := tagWrap_elim hks
    obtain ⟨k₀, hck₀, hrk₀, hk₀⟩ := hks₀ tg' ρ' hρ'
    have hrk : ReducesTo (rename ρ' ks) (.paraProm [] k₀) :=
      reduces_trans (reduces_rename ρ' hrks₀) hrk₀
    let k' := substTop k₀ (mkContBodyLLL Q A B trans)
    have hck' : closedAt 0 k' = true := closedAt_substTop_0 hc_mc hck₀
    have hrp : ReducesTo (rename ρ' (.paraProm [ks] (mkContBodyLLL Q A B trans))) (.paraProm [] k') := by
      simp only [rename, renameList]
      exact reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrk)
        (reduces_paraProm_peel_para0 hck₀ (hasLLLType_occCount_le_one (mkContBodyLLL_hasType Q A B trans) 0))
    refine ⟨k', hck', hrp, .base ⟨hck', fun tg'' ρ'' hρ'' tL tR tO htL htR htO => ?_⟩⟩
    obtain ⟨k₀', hrk₀', hck₀', hk₀'⟩ := tagWrap_elim hk₀
    let T := LLLTy.lolli (TapeAccLLL A) (TapeAccLLL A)
    have hocc_sub : ∀ i < 5, occCount i
        (appArgs (unpop3LLL Q A B) [.var 4, .var 3, .var 2,
          .app (.app (dispatchTransLLL Q A B trans) (.var 1)) (.var 0), rename (· + 5) k₀]) ≤ 1 := by
      intro i hi
      simp [appArgs, occCount, occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (unpop3LLL_hasType Q A B))
        (Nat.zero_le _), occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (dispatchTransLLL_hasType Q A B trans))
        (Nat.zero_le _), occCount_ren_add_zero 5 k₀ i hi]
      split_ifs <;> omega
    have hsub_mc : k' =
        wrapLams [T, T, T, SymLLL, FinLLL Q]
          (appArgs (unpop3LLL Q A B) [.var 4, .var 3, .var 2,
            .app (.app (dispatchTransLLL Q A B trans) (.var 1)) (.var 0), rename (· + 5) k₀]) := by
      dsimp only [k', mkContBodyLLL, substTop]
      rw [subst_wrapLams]
      simp only [subst_appArgs, List.map_cons, List.map_nil, subst,
        subst_closed0 (hasLLLType_closed_zero (unpop3LLL_hasType Q A B)),
        subst_closed0 (hasLLLType_closed_zero (dispatchTransLLL_hasType Q A B trans))]
      rfl
    have hred_k' := appArgs_wrapLams_red [tL, tR, tO, symValLLL st.2.2.1, finValLLL Q st.1]
      [T, T, T, SymLLL, FinLLL Q] _ rfl hocc_sub
    have hrev5 : [tL, tR, tO, symValLLL st.2.2.1, finValLLL Q st.1].reverse =
        [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] := rfl
    rw [hrev5] at hred_k'
    have hred_mc : ReducesTo (.app (.app (.app (.app (.app k' tL) tR) tO) (symValLLL st.2.2.1))
        (finValLLL Q st.1))
        (appArgs (unpop3LLL Q A B) [tL, tR, tO,
          .app (.app (dispatchTransLLL Q A B trans) (symValLLL st.2.2.1)) (finValLLL Q st.1), k₀]) := by
      change ReducesTo (appArgs k' [tL, tR, tO, symValLLL st.2.2.1, finValLLL Q st.1]) _
      rw [hsub_mc]
      simp only [substPrefix, subst_appArgs, List.map_cons, List.map_nil, subst,
        subst_closed0 (hasLLLType_closed_zero (unpop3LLL_hasType Q A B)),
        subst_closed0 (hasLLLType_closed_zero (dispatchTransLLL_hasType Q A B trans)),
        subst_pref_ren 5 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] rfl,
        pref_hit 4 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] (by simp),
        pref_hit 3 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] (by simp),
        pref_hit 2 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] (by simp),
        pref_hit 1 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] (by simp),
        pref_hit 0 [finValLLL Q st.1, symValLLL st.2.2.1, tO, tR, tL] (by simp)] at hred_k'
      simp at hred_k'
      exact hred_k'
    refine .step hred_mc (unpop3LLL_spec Q A B hP htL htR htO fun fL sL tl fR sR tr fO sO tO' hfL hfR hfO => ?_)
    have hdis := dispatchTransLLL_spec Q A B trans (s := st.2.2.1) (q := st.1) hcfg.1
      (reduces_refl _) (reduces_refl _)
    have hcong : ReducesTo (appArgs (.app (.app (dispatchTransLLL Q A B trans)
        (symValLLL st.2.2.1)) (finValLLL Q st.1)) [fL, sL, tl, fR, sR, tr, fO, sO, tO', k₀])
        (appArgs (applyConfigActionLLL Q A B st.2.2.1 (trans st.1 st.2.2.1))
          [fL, sL, tl, fR, sR, tr, fO, sO, tO', k₀]) := by
      have hargL : ∀ (u u' : LLLTerm) (xs : List LLLTerm), ReducesTo u u' →
          ReducesTo (appArgs u xs) (appArgs u' xs) := fun u u' xs hu => by
        induction xs generalizing u u' with
        | nil => exact hu
        | cons x xs ih => exact ih (.app u x) (.app u' x) (reduces_appL hu)
      exact hargL _ _ _ hdis
    refine .step hcong (applyConfigActionLLL_spec (q := st.1) A B hP hfL hfR hfO
      fun tL' tR' tO'' tH' tQ' htL' htR' htO'' htH' htQ' => ?_)
    have hk_tg'' := hk₀' tg'' (· + tg''.length) (fun _ => by simp) tL' tR' tO'' htL' htR' htO''
    exact .step (reduces_app (reduces_app (reduces_appL (reduces_appL (reduces_appL hrk₀'))) htH') htQ')
      (by simpa [evalConfigAction] using hk_tg'')
  exact .step hred_all (hcfg.2 (TapeAccLLL A) B P' Res hP' hRes hρ hcg' hPg' hks')


/-! ## Section 4: Config Initialization, Iterators, Word Loaders, and Boxed Composition -/

/-- Single deterministic transition step on `ConfigState` via `trans`. -/
def evalConfigStep {Q : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    (st : ConfigState) : ConfigState :=
  evalConfigAction st.2.2.1 (trans st.1 st.2.2.1) st

private theorem representsStackLLL_back {P : List (Option Bool) → LLLTerm → Prop}
    {xs : List BinaryMachine.Symbol} {tags : List (Option Bool)} {t t' : LLLTerm}
    (hr : ReducesTo t t') (h : RepresentsStackLLL P xs tags t') :
    RepresentsStackLLL P xs tags t := by
  intro Inv hI hstep tags' ρ x hρ hx
  exact .step (reduces_appL (reduces_rename ρ hr)) (h Inv hI hstep tags' ρ x hρ hx)

private theorem tyRename_natLLL_loc (ρ : Nat → Nat) (k : Nat) :
    tyRename ρ (NatLLL k) = NatLLL k := by
  simp [NatLLL, tyRename, tyRename_paraIter, liftTyRen]

private theorem tySubst_natLLL_loc (σ : Nat → LLLTy) (k : Nat) :
    tySubst σ (NatLLL k) = NatLLL k := by
  simp [NatLLL, tySubst, tySubst_paraIter, liftTySubst]

private theorem tyRename_wordLLL_loc (ρ : Nat → Nat) (k : Nat) :
    tyRename ρ (WordLLLAt k) = WordLLLAt k := by
  simp [WordLLLAt, tyRename, tyRename_bangIter, tyRename_paraIter, liftTyRen]

private theorem tySubst_wordLLL_loc (σ : Nat → LLLTy) (k : Nat) :
    tySubst σ (WordLLLAt k) = WordLLLAt k := by
  simp [WordLLLAt, tySubst, tySubst_bangIter, tySubst_paraIter, liftTySubst]

private theorem evalBangL_base {P : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {v : LLLTerm}
    (hcv : closedAt 0 v = true) (hP : ∀ tg', P tg' v) :
    EvalBangL 1 P tags (.lightProm none v) :=
  fun _ _ _ => ⟨v, hcv, reduces_refl _, .base (hP [])⟩

/-- Closed `LLL2` term `initRightPaddedConfigLLL Q : NatLLL 1 ⊸ ConfigLLL Q` constructing
the initial machine configuration `(0, [], none, List.replicate pad none, [])`. -/
def initRightPaddedConfigLLL (Q : Nat) : LLLTerm :=
  .lam (NatLLL 1) (.tLam (.tLam
    (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
      (.paraProm [.var 0,
        .app (.tApp (.var 2) (.lolli (.tvar 1) (.tvar 1)))
          (.lightProm (some (.var 1))
            (.app (.app (pushCellLLL (.tvar 1)) (.var 0)) (symValLLL none)))]
        (.app (.app (.app (.app (.app (.var 0) (idLLL (.tvar 1)))
          (.app (.var 1) (idLLL (.tvar 1)))) (idLLL (.tvar 1)))
          (symValLLL none)) (finValLLL Q 0)))))))

/-- `initRightPaddedConfigLLL Q` has closed type `NatLLL 1 ⊸ ConfigLLL Q`. -/
theorem initRightPaddedConfigLLL_hasType (Q : Nat) :
    HasLLLType [] (initRightPaddedConfigLLL Q) (.lolli (NatLLL 1) (ConfigLLL Q)) := by
  refine .lolliI (.forallI (.forallI ?_))
  have hctx : ctxTyRename Nat.succ (ctxTyRename Nat.succ [some (NatLLL 1)]) =
      [some (NatLLL 1)] := by
    simp [ctxTyRename, tyRename_natLLL_loc]
  rw [hctx]
  refine .lolliI (.lolliI ?_)
  let A := LLLTy.tvar 1
  let B := LLLTy.tvar 0
  let γ := LLLTy.lolli A A
  have ht_clk : HasLLLType [none, none, some (NatLLL 1)]
      (.tApp (.var 2) γ) (.lolli (.bang (.lolli γ γ)) (.para (.lolli γ γ))) := by
    have hv := @HasLLLType.var [none, none, some (NatLLL 1)] 2 (NatLLL 1) rfl
    exact HasLLLType.forallE (B := γ) hv
  have ht_push : HasLLLType [none, some (.bang (StepFnTyLLL A)), none]
      (.lightProm (some (.var 1)) (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)))
      (.bang (.lolli γ γ)) :=
    .lightProm1 (.var rfl) (.lolliE (.cons (.left _) .nil)
      (hasLLLType_closed_app (pushCellLLL_hasType A) (.var rfl))
      (hasLLLType_closed_weaken (finValLLL_hasType 3 0)))
  have ht_rstep : HasLLLType [none, some (.bang (StepFnTyLLL A)), some (NatLLL 1)]
      (.app (.tApp (.var 2) γ)
        (.lightProm (some (.var 1)) (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none))))
      (.para (.lolli γ γ)) :=
    .lolliE (.cons .none (.cons (.right _) (.cons (.left _) .nil))) ht_clk ht_push
  have hbody : HasLLLType [some (ContLLL Q A B), some (.lolli γ γ)]
      (.app (.app (.app (.app (.app (.var 0) (idLLL A))
        (.app (.var 1) (idLLL A))) (idLLL A)) (symValLLL none)) (finValLLL Q 0)) B := by
    have h0 : HasLLLType [some (ContLLL Q A B), none] (.app (.var 0) (idLLL A))
        (.lolli γ (.lolli γ (.lolli SymLLL (.lolli (FinLLL Q) B)))) :=
      .lolliE (.cons (.left _) (.cons .none .nil)) (.var rfl)
        (hasLLLType_closed_weaken (idLLL_hasType A))
    have h1 : HasLLLType [none, some (.lolli γ γ)] (.app (.var 1) (idLLL A)) γ :=
      .lolliE (.cons .none (.cons (.left _) .nil)) (.var rfl)
        (hasLLLType_closed_weaken (idLLL_hasType A))
    have h01 : HasLLLType [some (ContLLL Q A B), some (.lolli γ γ)]
        (.app (.app (.var 0) (idLLL A)) (.app (.var 1) (idLLL A)))
        (.lolli γ (.lolli SymLLL (.lolli (FinLLL Q) B))) :=
      .lolliE (.cons (.left _) (.cons (.right _) .nil)) h0 h1
    have h02 : HasLLLType [some (ContLLL Q A B), some (.lolli γ γ)]
        (.app (.app (.app (.var 0) (idLLL A)) (.app (.var 1) (idLLL A))) (idLLL A))
        (.lolli SymLLL (.lolli (FinLLL Q) B)) :=
      .lolliE (.cons (.left _) (.cons (.left _) .nil)) h01 (hasLLLType_closed_weaken (idLLL_hasType A))
    have h03 : HasLLLType [some (ContLLL Q A B), some (.lolli γ γ)]
        (.app (.app (.app (.app (.var 0) (idLLL A)) (.app (.var 1) (idLLL A))) (idLLL A))
          (symValLLL none)) (.lolli (FinLLL Q) B) :=
      .lolliE (.cons (.left _) (.cons (.left _) .nil)) h02 (hasLLLType_closed_weaken (finValLLL_hasType 3 0))
    exact .lolliE (.cons (.left _) (.cons (.left _) .nil)) h03 (hasLLLType_closed_weaken (finValLLL_hasType Q 0))
  exact .paraProm (Bs := [(false, ContLLL Q A B), (false, .lolli γ γ)])
    (.cons (.cons (.left _) (.cons (.right _) (.cons (.right _) .nil)))
      (@HasLLLType.var [some (.para (ContLLL Q A B)), none, none] 0 _ rfl)
      (.cons (.cons .none (.cons (.left _) (.cons (.left _) .nil))) ht_rstep .nil))
    hbody

/-- Semantic preservation of `initRightPaddedConfigLLL Q`: on a `NatLLL 1` clock `pad`, produces a
configuration representing `(0, [], none, List.replicate pad none, [])`. -/
theorem initRightPaddedConfigLLL_spec {Q pad : Nat} {clk : LLLTerm}
    (hcc : closedAt 0 clk = true) (hclk : RepresentsNatLLL 1 pad clk) :
    RepresentsConfigLLL Q (0, [], none, List.replicate pad none, []) []
      (.app (initRightPaddedConfigLLL Q) clk) := by
  refine ⟨by omega, ?_⟩
  intro A B P Res hP hRes tgk ρ g ks hρ hcg hPg hks
  have hci := hasLLLType_closed_zero (initRightPaddedConfigLLL_hasType Q)
  have hren_i : rename ρ (initRightPaddedConfigLLL Q) = initRightPaddedConfigLLL Q := rename_closed0 hci ρ
  have hren_c : rename ρ clk = clk := rename_closed0 hcc ρ
  let shClk := tyShiftTerm (tyShiftTerm clk)
  have hb1 : ReducesTo (.app (initRightPaddedConfigLLL Q) clk)
      (.tLam (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
        (.paraProm [.var 0,
          .app (.tApp shClk (.lolli (.tvar 1) (.tvar 1)))
            (.lightProm (some (.var 1))
              (.app (.app (pushCellLLL (.tvar 1)) (.var 0)) (symValLLL none)))]
          (.app (.app (.app (.app (.app (.var 0) (idLLL (.tvar 1)))
            (.app (.var 1) (idLLL (.tvar 1)))) (idLLL (.tvar 1)))
            (symValLLL none)) (finValLLL Q 0))))))) := by
    cases initRightPaddedConfigLLL_hasType Q with | lolliI hb =>
    have hocc : occCount 0 (match initRightPaddedConfigLLL Q with | .lam _ body => body | _ => .unitVal) ≤ 1 :=
      hasLLLType_occCount_le_one hb 0
    have hren_sh : rename (· + 1) (rename (· + 1) (tyShiftTerm (tyShiftTerm clk))) = shClk := by
      have hcs : closedAt 0 shClk = true := by
        dsimp only [shClk, tyShiftTerm]
        rw [closedAt_tySubstTerm_all.1, closedAt_tySubstTerm_all.1]
        exact hcc
      rw [rename_closed0 hcs, rename_closed0 hcs]
    have hsub : substTop clk (match initRightPaddedConfigLLL Q with | .lam _ body => body | _ => .unitVal) =
        .tLam (.tLam (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.paraProm [.var 0,
            .app (.tApp shClk (.lolli (.tvar 1) (.tvar 1)))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL (.tvar 1)) (.var 0)) (symValLLL none)))]
            (.app (.app (.app (.app (.app (.var 0) (idLLL (.tvar 1)))
              (.app (.var 1) (idLLL (.tvar 1)))) (idLLL (.tvar 1)))
              (symValLLL none)) (finValLLL Q 0)))))) := by
      simp [initRightPaddedConfigLLL, substTop, subst, substOpt, substList, liftSubst, shClk]
      exact ⟨hren_sh, rfl⟩
    exact hsub ▸ reduces_single (LLLStep.betaLolli (NatLLL 1) _ clk hocc)
  let bdy := (LLLTerm.app (.app (.app (.app (.app (.var 0) (idLLL A))
    (.app (.var 1) (idLLL A))) (idLLL A)) (symValLLL none)) (finValLLL Q 0))
  have hb2 : ReducesTo (.tApp (.tApp (.tLam (.tLam
        (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.paraProm [.var 0,
            .app (.tApp shClk (.lolli (.tvar 1) (.tvar 1)))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL (.tvar 1)) (.var 0)) (symValLLL none)))]
            (.app (.app (.app (.app (.app (.var 0) (idLLL (.tvar 1)))
              (.app (.var 1) (idLLL (.tvar 1)))) (idLLL (.tvar 1)))
              (symValLLL none)) (finValLLL Q 0))))))) A) B)
      (.lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
        (.paraProm [.var 0,
          .app (.tApp clk (.lolli A A))
            (.lightProm (some (.var 1))
              (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)))]
          bdy))) := by
    have hs1 : tySubstTermTop (.tLam
        (.lam (.bang (StepFnTyLLL (.tvar 1))) (.lam (.para (ContLLL Q (.tvar 1) (.tvar 0)))
          (.paraProm [.var 0,
            .app (.tApp shClk (.lolli (.tvar 1) (.tvar 1)))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL (.tvar 1)) (.var 0)) (symValLLL none)))]
            (.app (.app (.app (.app (.app (.var 0) (idLLL (.tvar 1)))
              (.app (.var 1) (idLLL (.tvar 1)))) (idLLL (.tvar 1)))
              (symValLLL none)) (finValLLL Q 0)))))) A =
        .tLam (.lam (.bang (StepFnTyLLL (tyShift A))) (.lam (.para (ContLLL Q (tyShift A) (.tvar 0)))
          (.paraProm [.var 0,
            .app (.tApp (tyShiftTerm clk) (.lolli (tyShift A) (tyShift A)))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL (tyShift A)) (.var 0)) (symValLLL none)))]
            (.app (.app (.app (.app (.app (.var 0) (idLLL (tyShift A)))
              (.app (.var 1) (idLLL (tyShift A)))) (idLLL (tyShift A)))
              (symValLLL none)) (finValLLL Q 0))))) := by
      dsimp only [tySubstTermTop, shClk]
      simp only [tySubstTerm, tySubstTermOpt, tySubstTermList]
      rw [tySubstTerm_lift1_doubleShift _ (fun _ => rfl) clk]
      simp only [StepFnTyLLL, ContLLL, tySubst, tySubst_finLLL, liftTySubst,
        tySubstTerm_pushCellLLL, tySubstTerm_idLLL, tySubstTerm_symValLLL, tySubstTerm_finValLLL]
    have hs2 : tySubstTermTop (.lam (.bang (StepFnTyLLL (tyShift A)))
        (.lam (.para (ContLLL Q (tyShift A) (.tvar 0)))
          (.paraProm [.var 0,
            .app (.tApp (tyShiftTerm clk) (.lolli (tyShift A) (tyShift A)))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL (tyShift A)) (.var 0)) (symValLLL none)))]
            (.app (.app (.app (.app (.app (.var 0) (idLLL (tyShift A)))
              (.app (.var 1) (idLLL (tyShift A)))) (idLLL (tyShift A)))
              (symValLLL none)) (finValLLL Q 0))))) B =
        .lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
          (.paraProm [.var 0,
            .app (.tApp clk (.lolli A A))
              (.lightProm (some (.var 1))
                (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)))]
            bdy)) := by
      dsimp only [tySubstTermTop, bdy]
      simp only [tySubstTerm, tySubstTermOpt, tySubstTermList]
      rw [tySubstTerm_substTop_tyShiftTerm _ (fun _ => rfl) clk]
      simp only [StepFnTyLLL, ContLLL, tySubst, tySubst_finLLL,
        tySubstTerm_pushCellLLL, tySubstTerm_idLLL, tySubstTerm_symValLLL, tySubstTerm_finValLLL]
      rw [tySubst_substTop_tyShift _ (fun _ => rfl)]
    exact reduces_trans (reduces_tApp (reduces_single (hs1 ▸ LLLStep.betaForall _ A)))
      (reduces_single (hs2 ▸ LLLStep.betaForall _ B))
  let gTerm := LLLTerm.app (.app (pushCellLLL A) g) (symValLLL none)
  let stepTerm := LLLTerm.app (.tApp clk (.lolli A A)) (.lightProm none gTerm)
  have hb34 : ReducesTo (.app (.app (.lam (.bang (StepFnTyLLL A)) (.lam (.para (ContLLL Q A B))
        (.paraProm [.var 0,
          .app (.tApp clk (.lolli A A))
            (.lightProm (some (.var 1))
              (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)))]
          bdy))) (.lightProm none g)) ks)
      (.paraProm [ks, stepTerm] bdy) := by
    have hred := appArgs_wrapLams_red [.lightProm none g, ks]
      [.bang (StepFnTyLLL A), .para (ContLLL Q A B)]
      (.paraProm [.var 0,
        .app (.tApp clk (.lolli A A))
          (.lightProm (some (.var 1))
            (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)))]
        bdy)
      rfl (fun i hi => by
        simp only [List.length_cons, List.length_nil] at hi
        simp [occCount, occCountOpt, occCountList, occCount_eq_zero_closed.1 _ hcc (Nat.zero_le _)]
        split_ifs <;> omega)
    have hrev : [.lightProm none g, ks].reverse = [ks, .lightProm none g] := rfl
    rw [hrev] at hred
    simp only [appArgs, wrapLams, substPrefix, subst, substOpt, substList,
      subst_closed0 hcc, pref_hit 0 [ks, .lightProm none g] (by simp),
      pref_hit 1 [ks, .lightProm none g] (by simp)] at hred
    have hpc_cl := hasLLLType_closed_zero (pushCellLLL_hasType A)
    have hocc_lt : occCount 0 (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hpc_cl (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ (symValLLL_closed none) (Nat.zero_le _)]
    have hcl_lt : closedAt 1 (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)) = true := by
      have hp1 := closedAt_mono_all.1 (pushCellLLL A) 0 1 (Nat.zero_le 1) hpc_cl
      have hs1 := closedAt_mono_all.1 (symValLLL none) 0 1 (Nat.zero_le 1) (symValLLL_closed none)
      simp [closedAt, hp1, hs1]
    have hsub_lt : substTop g (.app (.app (pushCellLLL A) (.var 0)) (symValLLL none)) = gTerm := by
      simp [gTerm, substTop, subst, subst_closed0 hpc_cl, subst_closed0 (symValLLL_closed none)]
    have hb4 := hsub_lt ▸ reduces_single (LLLStep.betaLightLight0 g _ hocc_lt hcl_lt hcg)
    exact reduces_trans hred (reduces_paraPromHead (vs₁ := [ks]) (vs₂ := []) (reduces_appR hb4))
  let Q_step : List (Option Bool) → LLLTerm → Prop := fun tg f =>
    closedAt 0 f = true ∧ ∃ g', P tg g' ∧ f = .app (.app (pushCellLLL A) g') (symValLLL none)
  have hQ_inv : TagRenInv Q_step := by
    intro tg₁ tg₂ ρ' f hρ'' ⟨hcf, g', hg', hfeq⟩
    subst hfeq
    refine ⟨closedAt_rename_all.1 _ 0 0 ρ' hcf (fun _ hx => by omega), rename ρ' g',
      hP _ _ ρ' g' hρ'' hg', ?_⟩
    simp [rename, hasLLLType_closed_rename (pushCellLLL_hasType A),
      rename_closed0 (symValLLL_closed none) ρ']
  let I_stk : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i tg stk => RepresentsStackLLL P (List.replicate i none) tg stk
  have hI_inv : ∀ i, TagRenInv (I_stk i) :=
    fun i tg₁ tg₂ ρ' stk hρ'' h => representsStackLLL_rename hρ'' h
  have hstep_nat : ∀ i tg f₀ y, Q_step tg f₀ → TagWrap tg y (I_stk i) →
      TagWrap tg (.app f₀ y) (I_stk (i + 1)) := by
    intro i tg f₀ y ⟨_, g', hg', hfeq⟩ hy
    subst hfeq
    obtain ⟨y', hry, hy'⟩ := tagWrap_elim hy
    exact .base (representsStackLLL_back (reduces_appR hry)
      (by simpa [I_stk, List.replicate] using
        pushCellLLL_representsStack_cons A hP hg' (reduces_refl _) hy'))
  have hcgTerm : closedAt 0 gTerm = true := by
    simp [gTerm, closedAt, hasLLLType_closed_zero (pushCellLLL_hasType A), hcg, symValLLL_closed none]
  have hnat := hclk (fun x => .tvar x) (.lolli A A) Q_step I_stk hQ_inv hI_inv hstep_nat []
    (.lightProm none gTerm) (evalBangL_base hcgTerm fun tg' => ⟨hcgTerm, g, hPg tg', rfl⟩)
  rw [tySubstTerm_id_all.1] at hnat
  have h_top : ReducesTo (.app (.app (.tApp (.tApp (rename ρ (.app (initRightPaddedConfigLLL Q) clk)) A) B)
      (.lightProm none g)) ks) (.paraProm [ks, stepTerm] bdy) := by
    rw [rename, hren_i, hren_c]
    exact reduces_trans (reduces_appL (reduces_appL (reduces_tApp (reduces_tApp hb1))))
      (reduces_trans (reduces_appL (reduces_appL hb2)) hb34)
  refine .step h_top (.base fun tg' ρ' hρ' => ?_)
  obtain ⟨ks₀, hrks₀, hks₀⟩ := tagWrap_elim hks
  obtain ⟨k₀, hck₀, hrk₀, hk₀⟩ := hks₀ tg' ρ' hρ'
  have hrk : ReducesTo (rename ρ' ks) (.paraProm [] k₀) :=
    reduces_trans (reduces_rename ρ' hrks₀) hrk₀
  obtain ⟨fnR, hcfnR, hrfnR, hfnR⟩ := hnat [] (fun i => i) (fun _ => rfl)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hrfnR
  have hc_st : closedAt 0 stepTerm = true := by
    simp [stepTerm, closedAt, closedAtOpt, hcc]
  have hrfnR' : ReducesTo (rename ρ' stepTerm) (.paraProm [] fnR) := by
    simpa [rename_closed0 hc_st] using hrfnR
  have h_idA_cl := hasLLLType_closed_zero (idLLL_hasType A)
  have h_bdy_occ0 : occCount 0 bdy ≤ 1 := by
    simp [bdy, occCount, occCount_eq_zero_closed.1 _ h_idA_cl (Nat.zero_le _),
      occCount_eq_zero_closed.1 _ (symValLLL_closed none) (Nat.zero_le _),
      occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (finValLLL_hasType Q 0)) (Nat.zero_le _)]
  have h_bdy_occ1 : occCount 1 bdy ≤ 1 := by
    simp [bdy, occCount, occCount_eq_zero_closed.1 _ h_idA_cl (Nat.zero_le _),
      occCount_eq_zero_closed.1 _ (symValLLL_closed none) (Nat.zero_le _),
      occCount_eq_zero_closed.1 _ (hasLLLType_closed_zero (finValLLL_hasType Q 0)) (Nat.zero_le _)]
  let bdy' := substTop fnR (substTop k₀ bdy)
  have hsub_bdy' : bdy' =
      .app (.app (.app (.app (.app k₀ (idLLL A)) (.app fnR (idLLL A))) (idLLL A))
        (symValLLL none)) (finValLLL Q 0) := by
    simp [bdy', bdy, substTop, subst, subst_closed0 h_idA_cl, subst_closed0 (symValLLL_closed none),
      subst_closed0 (hasLLLType_closed_zero (finValLLL_hasType Q 0)), subst_closed0 hck₀]
  have hcb' : closedAt 0 bdy' = true := by
    rw [hsub_bdy']
    simp [closedAt, hck₀, h_idA_cl, hcfnR, symValLLL_closed none,
      hasLLLType_closed_zero (finValLLL_hasType Q 0)]
  have hr_para : ReducesTo (rename ρ' (.paraProm [ks, stepTerm] bdy)) (.paraProm [] bdy') := by
    simp only [rename, renameList]
    exact reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := [rename ρ' stepTerm]) hrk)
      (reduces_trans (reduces_paraPromHead (vs₁ := [.paraProm [] k₀]) (vs₂ := []) hrfnR')
        (reduces_paraProm_peel_para2 hck₀ hcfnR h_bdy_occ0 h_bdy_occ1))
  refine ⟨bdy', hcb', hr_para, ?_⟩
  obtain ⟨fnR', hrfnR'', hfnR'⟩ := tagWrap_elim hfnR
  have h_app_fnR : TagWrap [] (.app fnR' (idLLL A)) (I_stk pad) := by
    have htr := hfnR' [] (fun i => i) (idLLL A) (fun _ => rfl)
      (.base (representsStackLLL_nil P [] A))
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using htr
  obtain ⟨stkR, hr_stkR, hstkR⟩ := tagWrap_elim h_app_fnR
  obtain ⟨k₀', hrk₀', _, hk₀'⟩ := tagWrap_elim hk₀
  have hk_call := hk₀' [] (fun i => i) (fun _ => rfl) (idLLL A) stkR (idLLL A)
    (representsStackLLL_nil P [] A) hstkR (representsStackLLL_nil P [] A)
  rw [hsub_bdy']
  exact .step (reduces_appL (reduces_appL (reduces_appL
    (reduces_app (reduces_appL hrk₀') (reduces_trans (reduces_appL hrfnR'') hr_stkR))))) hk_call

/-- Closed `LLL2` term `composeEndoLLL C f : (C ⊸ C) ⊸ (C ⊸ C)` post-composing a linear
endomorphism with a closed endomorphism `f : C ⊸ C`. -/
def composeEndoLLL (C : LLLTy) (f : LLLTerm) : LLLTerm :=
  .lam (.lolli C C) (.lam C (.app (rename (· + 2) f) (.app (.var 1) (.var 0))))

/-- `composeEndoLLL C f` has closed type `(C ⊸ C) ⊸ (C ⊸ C)` when `f : C ⊸ C` is closed. -/
theorem composeEndoLLL_hasType {C : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli C C)) :
    HasLLLType [] (composeEndoLLL C f) (.lolli (.lolli C C) (.lolli C C)) := by
  refine .lolliI (.lolliI ?_)
  rw [rename_closed0 (hasLLLType_closed_zero hf)]
  exact hasLLLType_closed_app hf
    (.lolliE (.cons (.right _) (.cons (.left _) .nil)) (.var rfl) (.var rfl))

private theorem composeEndoLLL_red {C : LLLTy} {f g : LLLTerm}
    (hcf : closedAt 0 f = true) (hcg : closedAt 0 g = true) :
    ReducesTo (.app (composeEndoLLL C f) g) (.lam C (.app f (.app g (.var 0)))) := by
  have hocc : occCount 0 (.lam C (.app (rename (· + 2) f) (.app (.var 1) (.var 0)))) ≤ 1 := by
    rw [rename_closed0 hcf]
    simp [occCount, occCount_eq_zero_closed.1 _ hcf (Nat.zero_le _)]
  have hsub : substTop g (.lam C (.app (rename (· + 2) f) (.app (.var 1) (.var 0)))) =
      .lam C (.app f (.app g (.var 0))) := by
    simp [substTop, subst, liftSubst, subst_closed0 hcf, rename_closed0 hcf, rename_closed0 hcg]
  exact hsub ▸ reduces_single (LLLStep.betaLolli (.lolli C C) _ g hocc)

/-- Semantic invariant for depth-`1` configuration transformer functions `fn : ConfigLLL Q ⊸ ConfigLLL Q`
implementing pure `ConfigState` transformation `step`. -/
def ConfigFnSem (Q : Nat) (step : ConfigState → ConfigState) : List (Option Bool) → LLLTerm → Prop :=
  fun _ fn => closedAt 0 fn = true ∧
    ∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
      RepresentsConfigLLL Q (step st) [] (.app fn cfg)

private theorem configFnSem_tagRenInv (Q : Nat) (step : ConfigState → ConfigState) :
    TagRenInv (ConfigFnSem Q step) := by
  intro _ _ ρ fn _ ⟨hcf, hspec⟩
  rw [rename_closed0 hcf ρ]
  exact ⟨hcf, hspec⟩

/-- Closed `LLL2` term `clockToConfigFnLLL Q trans : NatLLL 1 ⊸ §(ConfigLLL Q ⊸ ConfigLLL Q)`
turning a unary clock `n : NatLLL 1` into a boxed `n`-fold iterate of `configTransLLL Q trans`. -/
def clockToConfigFnLLL (Q : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : LLLTerm :=
  .lam (NatLLL 1)
    (.paraProm
      [.app (.tApp (.var 0) (.lolli (ConfigLLL Q) (ConfigLLL Q)))
        (.lightProm none (composeEndoLLL (ConfigLLL Q) (configTransLLL Q trans)))]
      (.app (.var 0) (idLLL (ConfigLLL Q))))

/-- `clockToConfigFnLLL Q trans` has closed type `NatLLL 1 ⊸ §(ConfigLLL Q ⊸ ConfigLLL Q)`. -/
theorem clockToConfigFnLLL_hasType (Q : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasLLLType [] (clockToConfigFnLLL Q trans)
      (.lolli (NatLLL 1) (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))) := by
  let C := ConfigLLL Q
  let stepE := composeEndoLLL C (configTransLLL Q trans)
  have hstepE := composeEndoLLL_hasType (configTransLLL_hasType Q trans)
  have h_tapp : HasLLLType [some (NatLLL 1)] (.tApp (.var 0) (.lolli C C))
      (.lolli (.bang (.lolli (.lolli C C) (.lolli C C)))
        (.para (.lolli (.lolli C C) (.lolli C C)))) := by
    have ht := HasLLLType.forallE (B := .lolli C C)
      (@HasLLLType.var [some (NatLLL 1)] 0 (NatLLL 1) rfl)
    simpa [NatLLL, paraIter, tySubstTop, tySubst] using ht
  have h_app : HasLLLType [some (NatLLL 1)]
      (.app (.tApp (.var 0) (.lolli C C)) (.lightProm none stepE))
      (.para (.lolli (.lolli C C) (.lolli C C))) :=
    .lolliE (.cons (.left _) .nil) h_tapp (.lightProm0 hstepE)
  exact .lolliI (.paraProm (Bs := [(false, .lolli (.lolli C C) (.lolli C C))])
    (.cons (.cons (.left _) .nil) h_app .nil)
    (.lolliE (.cons (.left _) .nil) (.var rfl) (hasLLLType_closed_weaken (idLLL_hasType C))))

/-- Semantic preservation of `clockToConfigFnLLL Q trans`: on clock `n : NatLLL 1`, yields
`EvalParaL 1 (ConfigFnSem Q (Nat.iterate (evalConfigStep trans) n))`. -/
theorem clockToConfigFnLLL_spec {Q n : Nat} (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {clk : LLLTerm} (_hcc : closedAt 0 clk = true) (hclk : RepresentsNatLLL 1 n clk) :
    EvalParaL 1 (ConfigFnSem Q (Nat.iterate (evalConfigStep trans) n)) []
      (.app (clockToConfigFnLLL Q trans) clk) := by
  let C := ConfigLLL Q
  let stepE := composeEndoLLL C (configTransLLL Q trans)
  have hct_cl := hasLLLType_closed_zero (configTransLLL_hasType Q trans)
  have hcs_cl := hasLLLType_closed_zero (composeEndoLLL_hasType (configTransLLL_hasType Q trans))
  let stepTerm := LLLTerm.app (.tApp clk (.lolli C C)) (.lightProm none stepE)
  have hb : ReducesTo (.app (clockToConfigFnLLL Q trans) clk)
      (.paraProm [stepTerm] (.app (.var 0) (idLLL C))) := by
    cases clockToConfigFnLLL_hasType Q trans with | lolliI hb0 =>
    have hocc := hasLLLType_occCount_le_one hb0 0
    have hsub : substTop clk (match clockToConfigFnLLL Q trans with | .lam _ b => b | _ => .unitVal) =
        .paraProm [stepTerm] (.app (.var 0) (idLLL C)) := by
      simp [clockToConfigFnLLL, substTop, subst, substOpt, substList, stepTerm, C, stepE]
    exact hsub ▸ reduces_single (LLLStep.betaLolli (NatLLL 1) _ clk hocc)
  let P_step : List (Option Bool) → LLLTerm → Prop := fun _ u => u = stepE
  have hP_inv : TagRenInv P_step := fun _ _ ρ u _ hu => by
    subst hu; exact rename_closed0 hcs_cl ρ
  let I : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i => ConfigFnSem Q (Nat.iterate (evalConfigStep trans) i)
  have hI_inv : ∀ i, TagRenInv (I i) := fun i => configFnSem_tagRenInv Q _
  have hstep : ∀ i tg f₀ y, P_step tg f₀ → TagWrap tg y (I i) → TagWrap tg (.app f₀ y) (I (i + 1)) := by
    intro i tg f₀ y hf₀ hy
    subst hf₀
    obtain ⟨y', hry, hcy', hy'⟩ := tagWrap_elim hy
    let g_next := LLLTerm.lam C (.app (configTransLLL Q trans) (.app y' (.var 0)))
    have hred1 : ReducesTo (.app stepE y) g_next :=
      reduces_trans (reduces_appR hry) (composeEndoLLL_red hct_cl hcy')
    have hcg_next : closedAt 0 g_next = true := by
      have hct1 := closedAt_mono_all.1 (configTransLLL Q trans) 0 1 (Nat.zero_le 1) hct_cl
      have hcy1 := closedAt_mono_all.1 y' 0 1 (Nat.zero_le 1) hcy'
      simp [g_next, closedAt, hct1, hcy1]
    refine .step hred1 (.base ⟨hcg_next, fun st cfg hccfg hcfg => ?_⟩)
    have hocc_g : occCount 0 (.app (configTransLLL Q trans) (.app y' (.var 0))) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hct_cl (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ hcy' (Nat.zero_le _)]
    have hsub_g : substTop cfg (.app (configTransLLL Q trans) (.app y' (.var 0))) =
        .app (configTransLLL Q trans) (.app y' cfg) := by
      simp [substTop, subst, subst_closed0 hct_cl, subst_closed0 hcy']
    have hred_g : ReducesTo (.app g_next cfg) (.app (configTransLLL Q trans) (.app y' cfg)) :=
      hsub_g ▸ reduces_single (LLLStep.betaLolli C _ cfg hocc_g)
    refine representsConfigLLL_back hred_g ?_
    rw [Function.iterate_succ_apply']
    exact configTransLLL_spec trans (hy' st cfg hccfg hcfg)
  have hnat := hclk (fun x => .tvar x) (.lolli C C) P_step I hP_inv hI_inv hstep [] (.lightProm none stepE)
    (evalBangL_base hcs_cl fun _ => rfl)
  rw [tySubstTerm_id_all.1] at hnat
  obtain ⟨fnO, hcfnO, hrfnO, hfnO⟩ := hnat [] (fun i => i) (fun _ => rfl)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hrfnO
  have hid_cl := hasLLLType_closed_zero (idLLL_hasType C)
  have hI0 : I 0 [] (idLLL C) := ⟨hid_cl, fun st cfg _ hcfg =>
    representsConfigLLL_back (idLLL_red C cfg) hcfg⟩
  obtain ⟨fnO', hrfnO', hfnO'⟩ := tagWrap_elim hfnO
  have hcall := hfnO' [] (fun i => i) (idLLL C) (fun _ => rfl) (.base hI0)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hcall
  obtain ⟨fnRes, hrfnRes, hc_res, hspec_res⟩ := tagWrap_elim hcall
  have hocc_p : occCount 0 (.app (.var 0) (idLLL C)) ≤ 1 := by
    simp [occCount, occCount_eq_zero_closed.1 _ hid_cl (Nat.zero_le _)]
  have hsub_p : substTop fnO (.app (.var 0) (idLLL C)) = .app fnO (idLLL C) := by
    simp [substTop, subst, subst_closed0 hid_cl]
  have hr_outer : ReducesTo (.paraProm [stepTerm] (.app (.var 0) (idLLL C))) (.paraProm [] fnRes) :=
    reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrfnO)
      (reduces_trans (hsub_p ▸ reduces_paraProm_peel_para0 hcfnO hocc_p)
        (reduces_paraPromBody (reduces_trans (reduces_appL hrfnO') hrfnRes)))
  refine evalParaL_backClosed 1 (ConfigFnSem Q _) [] _ (.paraProm [] fnRes)
    (reduces_trans hb hr_outer) ?_
  intro _ _ _
  refine ⟨fnRes, hc_res, ?_, .base ⟨hc_res, hspec_res⟩⟩
  simp only [rename, renameList]
  exact reduces_refl _

/-- Closed `LLL2` term `wordToConfigFnLLL Q f0 f1 : WordLLL ⊸ §(ConfigLLL Q ⊸ ConfigLLL Q)`
folding two closed endomorphisms `f0, f1 : ConfigLLL Q ⊸ ConfigLLL Q` across a Church word. -/
def wordToConfigFnLLL (Q : Nat) (f0 f1 : LLLTerm) : LLLTerm :=
  .lam WordLLL
    (.paraProm
      [.app (.app (.tApp (.var 0) (.lolli (ConfigLLL Q) (ConfigLLL Q)))
          (.lightProm none (composeEndoLLL (ConfigLLL Q) f0)))
        (.lightProm none (composeEndoLLL (ConfigLLL Q) f1))]
      (.app (.var 0) (idLLL (ConfigLLL Q))))

/-- `wordToConfigFnLLL Q f0 f1` has closed type `WordLLL ⊸ §(ConfigLLL Q ⊸ ConfigLLL Q)`. -/
theorem wordToConfigFnLLL_hasType {Q : Nat} {f0 f1 : LLLTerm}
    (hf0 : HasLLLType [] f0 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf1 : HasLLLType [] f1 (.lolli (ConfigLLL Q) (ConfigLLL Q))) :
    HasLLLType [] (wordToConfigFnLLL Q f0 f1)
      (.lolli WordLLL (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))) := by
  let C := ConfigLLL Q
  have hE0 := composeEndoLLL_hasType hf0
  have hE1 := composeEndoLLL_hasType hf1
  have h_tapp : HasLLLType [some WordLLL] (.tApp (.var 0) (.lolli C C))
      (.lolli (.bang (.lolli (.lolli C C) (.lolli C C)))
        (.lolli (.bang (.lolli (.lolli C C) (.lolli C C)))
          (.para (.lolli (.lolli C C) (.lolli C C))))) := by
    have ht := HasLLLType.forallE (B := .lolli C C)
      (@HasLLLType.var [some WordLLL] 0 WordLLL rfl)
    simpa [WordLLL, WordLLLAt, bangIter, paraIter, tySubstTop, tySubst] using ht
  have h_app : HasLLLType [some WordLLL]
      (.app (.app (.tApp (.var 0) (.lolli C C)) (.lightProm none (composeEndoLLL C f0)))
        (.lightProm none (composeEndoLLL C f1)))
      (.para (.lolli (.lolli C C) (.lolli C C))) :=
    .lolliE (.cons (.left _) .nil)
      (.lolliE (.cons (.left _) .nil) h_tapp (.lightProm0 hE0))
      (.lightProm0 hE1)
  exact .lolliI (.paraProm (Bs := [(false, .lolli (.lolli C C) (.lolli C C))])
    (.cons (.cons (.left _) .nil) h_app .nil)
    (.lolliE (.cons (.left _) .nil) (.var rfl) (hasLLLType_closed_weaken (idLLL_hasType C))))

/-- Semantic preservation of `wordToConfigFnLLL Q f0 f1`: folds `step0` and `step1` via
`List.foldr` over the bits of `w`. -/
theorem wordToConfigFnLLL_spec {Q : Nat} {f0 f1 : LLLTerm}
    {step0 step1 : ConfigState → ConfigState}
    (hf0 : HasLLLType [] f0 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf1 : HasLLLType [] f1 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf0_spec : ∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
      RepresentsConfigLLL Q (step0 st) [] (.app f0 cfg))
    (hf1_spec : ∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
      RepresentsConfigLLL Q (step1 st) [] (.app f1 cfg))
    {w : LLLWord} {tw : LLLTerm} (_hct : closedAt 0 tw = true) (htw : RepresentsWordLLL w [] tw) :
    EvalParaL 1 (ConfigFnSem Q (fun st => w.foldr (fun b s => cond b (step1 s) (step0 s)) st)) []
      (.app (wordToConfigFnLLL Q f0 f1) tw) := by
  let C := ConfigLLL Q
  let E0 := composeEndoLLL C f0
  let E1 := composeEndoLLL C f1
  have hcf0 := hasLLLType_closed_zero hf0
  have hcf1 := hasLLLType_closed_zero hf1
  have hcE0 := hasLLLType_closed_zero (composeEndoLLL_hasType hf0)
  have hcE1 := hasLLLType_closed_zero (composeEndoLLL_hasType hf1)
  let stepTerm := LLLTerm.app (.app (.tApp tw (.lolli C C)) (.lightProm none E0)) (.lightProm none E1)
  have hb : ReducesTo (.app (wordToConfigFnLLL Q f0 f1) tw)
      (.paraProm [stepTerm] (.app (.var 0) (idLLL C))) := by
    cases wordToConfigFnLLL_hasType hf0 hf1 with | lolliI hb0 =>
    have hocc := hasLLLType_occCount_le_one hb0 0
    have hsub : substTop tw (match wordToConfigFnLLL Q f0 f1 with | .lam _ b => b | _ => .unitVal) =
        .paraProm [stepTerm] (.app (.var 0) (idLLL C)) := by
      simp [wordToConfigFnLLL, substTop, subst, substOpt, substList, stepTerm, C, E0, E1]
    exact hsub ▸ reduces_single (LLLStep.betaLolli WordLLL _ tw hocc)
  let P0 : List (Option Bool) → LLLTerm → Prop := fun _ u => u = E0
  let P1 : List (Option Bool) → LLLTerm → Prop := fun _ u => u = E1
  have hP0_inv : TagRenInv P0 := fun _ _ ρ u _ hu => by subst hu; exact rename_closed0 hcE0 ρ
  have hP1_inv : TagRenInv P1 := fun _ _ ρ u _ hu => by subst hu; exact rename_closed0 hcE1 ρ
  let I : LLLWord → List (Option Bool) → LLLTerm → Prop :=
    fun u => ConfigFnSem Q (fun st => u.foldr (fun b s => cond b (step1 s) (step0 s)) st)
  have hI_inv : ∀ u, TagRenInv (I u) := fun u => configFnSem_tagRenInv Q _
  have mk_step : ∀ (f : LLLTerm) (step : ConfigState → ConfigState),
      closedAt 0 f = true →
      (∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
        RepresentsConfigLLL Q (step st) [] (.app f cfg)) →
      ∀ (u : LLLWord) tg g y, g = composeEndoLLL C f → TagWrap tg y (I u) →
        TagWrap tg (.app g y)
          (ConfigFnSem Q (fun st => step (u.foldr (fun b s => cond b (step1 s) (step0 s)) st))) := by
    intro f step hcf hfs u tg g y rfl hy
    obtain ⟨y', hry, hcy', hy'⟩ := tagWrap_elim hy
    let g_next := LLLTerm.lam C (.app f (.app y' (.var 0)))
    have hred1 : ReducesTo (.app (composeEndoLLL C f) y) g_next :=
      reduces_trans (reduces_appR hry) (composeEndoLLL_red hcf hcy')
    have hcg_next : closedAt 0 g_next = true := by
      have hcf1 := closedAt_mono_all.1 f 0 1 (Nat.zero_le 1) hcf
      have hcy1 := closedAt_mono_all.1 y' 0 1 (Nat.zero_le 1) hcy'
      simp [g_next, closedAt, hcf1, hcy1]
    refine .step hred1 (.base ⟨hcg_next, fun st cfg hccfg hcfg => ?_⟩)
    have hocc_g : occCount 0 (.app f (.app y' (.var 0))) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hcf (Nat.zero_le _),
        occCount_eq_zero_closed.1 _ hcy' (Nat.zero_le _)]
    have hsub_g : substTop cfg (.app f (.app y' (.var 0))) = .app f (.app y' cfg) := by
      simp [substTop, subst, subst_closed0 hcf, subst_closed0 hcy']
    exact representsConfigLLL_back (hsub_g ▸ reduces_single (LLLStep.betaLolli C _ cfg hocc_g))
      (hfs _ (.app y' cfg) (by simp [closedAt, hcy', hccfg]) (hy' st cfg hccfg hcfg))
  have hstep0 : ∀ u tg g y, P0 tg g → TagWrap tg y (I u) → TagWrap tg (.app g y) (I (false :: u)) :=
    fun u tg g y hg hy => mk_step f0 step0 hcf0 hf0_spec u tg g y hg hy
  have hstep1 : ∀ u tg g y, P1 tg g → TagWrap tg y (I u) → TagWrap tg (.app g y) (I (true :: u)) :=
    fun u tg g y hg hy => mk_step f1 step1 hcf1 hf1_spec u tg g y hg hy
  have hword := htw (fun x => .tvar x) (.lolli C C) P0 P1 I hP0_inv hP1_inv hI_inv hstep0 hstep1 []
    (fun i => i) (.lightProm none E0) (.lightProm none E1) (fun _ => rfl)
    (evalBangL_base hcE0 fun _ => rfl) (evalBangL_base hcE1 fun _ => rfl)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1, tySubstTerm_id_all.1] at hword
  obtain ⟨fnO, hcfnO, hrfnO, hfnO⟩ := hword [] (fun i => i) (fun _ => rfl)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hrfnO
  have hid_cl := hasLLLType_closed_zero (idLLL_hasType C)
  have hI0 : I [] [] (idLLL C) := ⟨hid_cl, fun st cfg _ hcfg =>
    representsConfigLLL_back (idLLL_red C cfg) hcfg⟩
  obtain ⟨fnO', hrfnO', hfnO'⟩ := tagWrap_elim hfnO
  have hcall := hfnO' [] (fun i => i) (idLLL C) (fun _ => rfl) (.base hI0)
  simp only [show (fun i : Nat => i) = id from rfl, rename_id_all.1] at hcall
  obtain ⟨fnRes, hrfnRes, hc_res, hspec_res⟩ := tagWrap_elim hcall
  have hocc_p : occCount 0 (.app (.var 0) (idLLL C)) ≤ 1 := by
    simp [occCount, occCount_eq_zero_closed.1 _ hid_cl (Nat.zero_le _)]
  have hsub_p : substTop fnO (.app (.var 0) (idLLL C)) = .app fnO (idLLL C) := by
    simp [substTop, subst, subst_closed0 hid_cl]
  have hr_outer : ReducesTo (.paraProm [stepTerm] (.app (.var 0) (idLLL C))) (.paraProm [] fnRes) :=
    reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrfnO)
      (reduces_trans (hsub_p ▸ reduces_paraProm_peel_para0 hcfnO hocc_p)
        (reduces_paraPromBody (reduces_trans (reduces_appL hrfnO') hrfnRes)))
  refine evalParaL_backClosed 1 (ConfigFnSem Q _) [] _ (.paraProm [] fnRes)
    (reduces_trans hb hr_outer) ?_
  intro _ _ _
  refine ⟨fnRes, hc_res, ?_, .base ⟨hc_res, hspec_res⟩⟩
  simp only [rename, renameList]
  exact reduces_refl _

/-- Closed `LLL2` term `appEndoLLL C : (C ⊸ C) ⊸ C ⊸ C` applying a linear endomorphism. -/
def appEndoLLL (C : LLLTy) : LLLTerm :=
  .lam (.lolli C C) (.lam C (.app (.var 1) (.var 0)))

/-- `appEndoLLL C` has closed type `(C ⊸ C) ⊸ C ⊸ C`. -/
theorem appEndoLLL_hasType (C : LLLTy) :
    HasLLLType [] (appEndoLLL C) (.lolli (.lolli C C) (.lolli C C)) :=
  .lolliI (.lolliI (.lolliE (.cons (.right _) (.cons (.left _) .nil)) (.var rfl) (.var rfl)))

/-- Closed `LLL2` term `seqConfigParaLLL Q d` applying a depth-`d` boxed configuration transformer
to a depth-`d` boxed configuration without increasing modal `§`-depth. -/
def seqConfigParaLLL (Q d : Nat) : LLLTerm :=
  liftParaFun2 (.lolli (ConfigLLL Q) (ConfigLLL Q)) (ConfigLLL Q) (ConfigLLL Q)
    (appEndoLLL (ConfigLLL Q)) d

/-- `seqConfigParaLLL Q d` has closed type
`§^d (ConfigLLL Q ⊸ ConfigLLL Q) ⊸ §^d (ConfigLLL Q) ⊸ §^d (ConfigLLL Q)`. -/
theorem seqConfigParaLLL_hasType (Q d : Nat) :
    HasLLLType [] (seqConfigParaLLL Q d)
      (.lolli (paraIter d (.lolli (ConfigLLL Q) (ConfigLLL Q)))
        (.lolli (paraIter d (ConfigLLL Q)) (paraIter d (ConfigLLL Q)))) :=
  liftParaFun2_hasType (appEndoLLL_hasType (ConfigLLL Q)) d

/-- Semantic preservation of `seqConfigParaLLL Q d`. -/
theorem seqConfigParaLLL_eval {Q d : Nat} {step : ConfigState → ConfigState} {st : ConfigState}
    {fnTerm cfgTerm : LLLTerm}
    (hcf : closedAt 0 fnTerm = true) (hcc : closedAt 0 cfgTerm = true)
    (hfn : EvalParaL d (ConfigFnSem Q step) [] fnTerm)
    (hcfg : RepresentsConfigPara d Q st cfgTerm) :
    RepresentsConfigPara d Q (step st) (.app (.app (seqConfigParaLLL Q d) fnTerm) cfgTerm) := by
  let C := ConfigLLL Q
  have h_app : ∀ tg t₁ t₂, closedAt 0 t₁ = true → closedAt 0 t₂ = true →
      TagWrap tg t₁ (ConfigFnSem Q step) →
      TagWrap tg t₂ (fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q st [] y) →
      TagWrap tg (.app (.app (appEndoLLL C) t₁) t₂)
        (fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q (step st) [] y) := by
    intro tg t₁ t₂ hct1 hct2 ht1 ht2
    obtain ⟨fn, hr1, hc_fn, hspec⟩ := tagWrap_elim ht1
    obtain ⟨y, hr2, hc_y, hy⟩ := tagWrap_elim ht2
    have hocc0 : occCount 0 (.lam C (.app (.var 1) (.var 0))) ≤ 1 := by simp [occCount]
    have hsub1 : substTop fn (.lam C (.app (.var 1) (.var 0))) =
        .lam C (.app (rename (· + 1) fn) (.var 0)) := by
      simp [substTop, subst, liftSubst]
    have hb1 : ReducesTo (.app (appEndoLLL C) fn) (.lam C (.app fn (.var 0))) := by
      rw [rename_closed0 hc_fn] at hsub1
      exact hsub1 ▸ reduces_single (LLLStep.betaLolli (.lolli C C) _ fn hocc0)
    have hocc1 : occCount 0 (.app fn (.var 0)) ≤ 1 := by
      simp [occCount, occCount_eq_zero_closed.1 _ hc_fn (Nat.zero_le _)]
    have hsub2 : substTop y (.app fn (.var 0)) = .app fn y := by
      simp [substTop, subst, subst_closed0 hc_fn]
    have hb2 : ReducesTo (.app (.lam C (.app fn (.var 0))) y) (.app fn y) :=
      hsub2 ▸ reduces_single (LLLStep.betaLolli C _ y hocc1)
    have hred : ReducesTo (.app (.app (appEndoLLL C) t₁) t₂) (.app fn y) :=
      reduces_trans (reduces_app (reduces_appR hr1) hr2) (reduces_trans (reduces_appL hb1) hb2)
    exact .step hred (.base ⟨by simp [closedAt, hc_fn, hc_y], hspec st y hc_y hy⟩)
  exact liftParaFun2_eval (appEndoLLL_hasType C) (configFnSem_tagRenInv Q step)
    (fun _ _ ρ y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ]; exact ⟨hcy, hy⟩)
    h_app d [] fnTerm cfgTerm hcf hcc hfn hcfg

/-- Lift a depth-`1` configuration transformer producer `f : A ⊸ §(ConfigLLL Q ⊸ ConfigLLL Q)`
across `d` paragraph boxes via `liftParaFun` and `evalParaL_flatten`. -/
theorem evalParaL_lift_configFn {A : LLLTy} {Q d : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    {step : ConfigState → ConfigState} {f t : LLLTerm}
    (hf : HasLLLType [] f (.lolli A (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))))
    (hct : closedAt 0 t = true)
    (hf_spec : ∀ x, closedAt 0 x = true → P [] x → EvalParaL 1 (ConfigFnSem Q step) [] (.app f x))
    (ht : EvalParaL d (fun _ x => closedAt 0 x = true ∧ P [] x) [] t) :
    EvalParaL (d + 1) (ConfigFnSem Q step) []
      (.app (liftParaFun A (.para (.lolli (ConfigLLL Q) (ConfigLLL Q))) f d) t) := by
  have hP' : TagRenInv (fun _ x => closedAt 0 x = true ∧ P [] x) :=
    fun _ _ ρ x _ ⟨hcx, hx⟩ => by rw [rename_closed0 hcx ρ]; exact ⟨hcx, hx⟩
  have hl := liftParaFun_eval hf hP'
    (Q := fun _ u => closedAt 0 u = true ∧ EvalParaL 1 (ConfigFnSem Q step) [] u)
    (fun tg x hcx hx => by
      obtain ⟨x', hr, hcx', hx'⟩ := tagWrap_elim hx
      have hfc := hasLLLType_closed_zero hf
      exact .step (reduces_appR hr)
        (.base ⟨by simp [closedAt, hfc, hcx'], hf_spec x' hcx' hx'⟩))
    d [] t hct ht
  exact evalParaL_flatten (configFnSem_tagRenInv Q step) d 1 hl
