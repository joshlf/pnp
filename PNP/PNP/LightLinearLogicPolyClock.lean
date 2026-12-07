/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicComplete

/-!
# Intuitionistic Light Linear Logic (`LLL2`): Storage Operators and Polynomial Clocks

This file constructs the modal lifting, Church storage operators, word-length projection,
quadratic degree-squaring combinator, and closed polynomial clocks for `LLL2`, bridging
`PNP.LightLinearLogicComplete` to the binary-machine compilation in
`PNP.LightLinearLogicFPEquiv` (following Girard 1998 and Asperti–Roversi 2002):

1. **Paragraph Lifting (`liftParaFun`, `liftParaFun2`) & `RepresentsNatPara` / `RepresentsWordPara`:**
   Functorial lifting of closed linear maps `A ⊸ B` and `A ⊸ B ⊸ C` inside `§^d`, with
   exact `EvalParaL` tag preservation and `paraIter` composition helpers.
2. **Word Length & Bang Storage Operators (`wordLenLLL`, `storeWord`, `storeNat`, `raise*Para`):**
   `wordLenLLL : WordLLL ⊸ NatLLL 1` and `wordLenPlusOneLLL`, together with Church storage
   operators `storeWord k : WordLLL ⊸ §(!^k WordLLL)` and `storeNat k : NatLLL 1 ⊸ §(!^k (NatLLL 1))`
   plus modal depth raisers `raiseWordPara` / `raiseNatPara` matching arbitrary `§`-depths.
3. **Degree Squaring & Polynomial Clocks (`quadSuccNat`, `mulConstNatLLL`, `polyClockLLL`):**
   `quadSuccNat : NatLLL 1 ⊸ §^2 (NatLLL 1)` mapping `n ↦ (n + 1)^2` without `!`-dereliction,
   iterated `d` times and scaled by `c` to yield `polyClockLLL c d : !WordLLL ⊸ §^{2d+2} (NatLLL 1)`
   satisfying `c * (w.length + 1)^d ≤ M` for all inputs `w`.
-/

namespace PNP.LightLinearLogic

open PNP.BinaryMachine

/-! ## Section 1: Reduction, Context, and `paraIter` Utilities -/

private theorem reduces_refl (t : LLLTerm) : ReducesTo t t := ⟨0, .refl t⟩

private theorem reduces_single {t t' : LLLTerm} (h : LLLStep t t') : ReducesTo t t' :=
  ⟨1, .step h (.refl t')⟩

private theorem reduces_trans {a b c : LLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) :
    ReducesTo a c := by
  rcases h₁ with ⟨n₁, h₁⟩
  rcases h₂ with ⟨n₂, h₂⟩
  exact ⟨n₁ + n₂, lllSteps_trans h₁ h₂⟩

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

private theorem reduces_pair {u u' v v' : LLLTerm} (hu : ReducesTo u u') (hv : ReducesTo v v') :
    ReducesTo (.pair u v) (.pair u' v') :=
  reduces_trans (reduces_cong (·.pair v) .stepPairL hu) (reduces_cong (u'.pair ·) .stepPairR hv)

private theorem reduces_paraPromHead {a a' : LLLTerm} {vs₁ vs₂ : List LLLTerm} {b : LLLTerm}
    (h : ReducesTo a a') :
    ReducesTo (.paraProm (vs₁ ++ a :: vs₂) b) (.paraProm (vs₁ ++ a' :: vs₂) b) := by
  have hstep : ∀ {u u' : LLLTerm} (pre : List LLLTerm),
      LLLStep u u' → LLLStepList (pre ++ u :: vs₂) (pre ++ u' :: vs₂) := by
    intro u u' pre hs
    induction pre with
    | nil => exact .head hs
    | cons x xs ih => exact .tail ih
  exact reduces_cong (fun t => .paraProm (vs₁ ++ t :: vs₂) b)
    (fun hs => .stepParaPromArgs (hstep vs₁ hs)) h

private theorem reduces_paraPromBody {args : List LLLTerm} {b b' : LLLTerm} (h : ReducesTo b b') :
    ReducesTo (.paraProm args b) (.paraProm args b') :=
  reduces_cong (.paraProm args) (fun hs => .stepParaPromBody hs) h

private theorem occCount_eq_zero_closed_local :
    (∀ (t : LLLTerm) {k x : Nat}, closedAt k t = true → k ≤ x → occCount x t = 0) ∧
    (∀ (o : Option LLLTerm) {k x : Nat}, closedAtOpt k o = true → k ≤ x → occCountOpt x o = 0) ∧
    (∀ (ts : List LLLTerm) {k x : Nat}, closedAtList k ts = true → k ≤ x → occCountList x ts = 0) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro y k x hk hx; simp only [closedAt, decide_eq_true_eq] at hk
    have hne : x ≠ y := Nat.ne_of_gt (Nat.lt_of_lt_of_le hk hx)
    simp [occCount, hne]
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih k x hk hx; exact ih hk (Nat.succ_le_succ hx)
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (Nat.succ_le_succ (Nat.succ_le_succ hx))]
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _ ih1 ih2 _ _ k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih _ k x hk hx; exact ih hk hx
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 hx]
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAt, Bool.and_eq_true] at hk
    simp [occCount, ih1 hk.1 hx, ih2 hk.2 (Nat.succ_le_succ (Nat.succ_le_succ hx))]
  · intro _ _ _ _; rfl
  · intro _ ih k x hk hx; exact ih hk hx
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k x hk hx; simp only [closedAtList, Bool.and_eq_true] at hk
    simp [occCountList, ih1 hk.1 hx, ih2 hk.2 hx]

private theorem closedAt_mono_local :
    (∀ (t : LLLTerm) {k m : Nat}, k ≤ m → closedAt k t = true → closedAt m t = true) ∧
    (∀ (o : Option LLLTerm) {k m : Nat}, k ≤ m → closedAtOpt k o = true → closedAtOpt m o = true) ∧
    (∀ (ts : List LLLTerm) {k m : Nat}, k ≤ m → closedAtList k ts = true → closedAtList m ts = true) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x k m hkm hk; simp only [closedAt, decide_eq_true_eq] at hk ⊢
    exact Nat.lt_of_lt_of_le hk hkm
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih (Nat.succ_le_succ hkm) hk
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (Nat.succ_le_succ (Nat.succ_le_succ hkm)) hk.2⟩
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ _ ih1 ih2 _ _ k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih _ k m hkm hk; exact ih hkm hk
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAt, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 (Nat.succ_le_succ (Nat.succ_le_succ hkm)) hk.2⟩
  · intro _ _ _ _; rfl
  · intro _ ih k m hkm hk; exact ih hkm hk
  · intro _ _ _ _; rfl
  · intro _ _ ih1 ih2 k m hkm hk; simp only [closedAtList, Bool.and_eq_true] at hk ⊢
    exact ⟨ih1 hkm hk.1, ih2 hkm hk.2⟩

private theorem hasLLLType_closed_zero {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    closedAt 0 t = true :=
  (hasLLLType_occ_closed.1 ht).2

private theorem hasLLLType_closed_weaken {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) : HasLLLType Γ t A := by
  have hr := rename_closed0 (hasLLLType_closed_zero ht) (· + Γ.length)
  simpa [List.append_nil, hr] using ht.padPrefix Γ

private theorem ctxSplit_none_left_local : ∀ Γ : LinCtx, CtxSplit (Γ.map (fun _ => none)) Γ Γ
  | [] => .nil
  | o :: rest => .cons (match o with | none => .none | some ty => .right ty) (ctxSplit_none_left_local rest)

private theorem hasLLLType_closed_app {Γ : LinCtx} {f a : LLLTerm} {A B : LLLTy}
    (hf : HasLLLType [] f (.lolli A B)) (ha : HasLLLType Γ a A) :
    HasLLLType Γ (.app f a) B :=
  .lolliE (ctxSplit_none_left_local Γ) (hasLLLType_closed_weaken hf) ha

private theorem hasLLLType_closed_app2 {Γ : LinCtx} {f a b : LLLTerm} {A B C : LLLTy}
    (hf : HasLLLType [] f (.lolli A (.lolli B C)))
    {Γ₁ Γ₂ : LinCtx} (hs : CtxSplit Γ₁ Γ₂ Γ)
    (ha : HasLLLType Γ₁ a A) (hb : HasLLLType Γ₂ b B) :
    HasLLLType Γ (.app (.app f a) b) C :=
  .lolliE hs (hasLLLType_closed_app hf ha) hb

private theorem tagWrap_elim {tg : List (Option Bool)} {t : LLLTerm}
    {P : List (Option Bool) → LLLTerm → Prop} (h : TagWrap tg t P) :
    ∃ v, ReducesTo t v ∧ P tg v := by
  induction h with
  | base hp => exact ⟨_, reduces_refl _, hp⟩
  | step hr _ ih =>
      rcases ih with ⟨v, hrv, hp⟩
      exact ⟨v, reduces_trans hr hrv, hp⟩

private theorem evalParaL_back {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (h : EvalParaL k P tags t₂) :
    EvalParaL k P tags t₁ :=
  evalParaL_backClosed k P tags t₁ t₂ hr h

private theorem evalBangL_back {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (h : EvalBangL k P tags t₂) :
    EvalBangL k P tags t₁ :=
  evalBangL_backClosed k P tags t₁ t₂ hr h

private theorem evalBangL_promoteClosed : ∀ (k : Nat) {P : List (Option Bool) → LLLTerm → Prop}
    {t : LLLTerm}, closedAt 0 t = true → P [] t → EvalBangL k P [] (promoteClosed k t)
  | 0, _, _, _, h => .base h
  | k + 1, _, t, hc, h => by
      intro tags' ρ _
      have hpc : closedAt 0 (promoteClosed k t) = true := by
        induction k with
        | zero => exact hc
        | succ m _ => rfl
      dsimp only [promoteClosed]
      have hren : rename ρ (.lightProm none (promoteClosed k t)) = .lightProm none (promoteClosed k t) := rfl
      rw [hren]
      exact ⟨promoteClosed k t, hpc, reduces_refl _, evalBangL_promoteClosed k hc h⟩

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
    have ha0z : occCount 0 a₀ = 0 := occCount_eq_zero_closed_local.1 a₀ ha0 (Nat.zero_le 0)
    rw [ha0z, Nat.mul_zero, Nat.zero_add] at h
    exact Nat.le_trans h ho1
  have h2 := reduces_paraProm_peel_para0 (vs := []) ha1 hocc_sub
  exact reduces_trans h1 h2

/-- Iterated `paraIter a (paraIter b A)` equals `paraIter (a + b) A`. -/
theorem paraIter_add (a b : Nat) (A : LLLTy) : paraIter a (paraIter b A) = paraIter (a + b) A := by
  induction a with
  | zero => simp [paraIter]
  | succ k ih =>
      simp only [paraIter, Nat.succ_add]
      exact congrArg LLLTy.para ih

/-- Semantic predicate stating that `t` evaluates inside `d` `§`-boxes to a `RepresentsNatLLL 1 n` value. -/
def RepresentsNatPara (d n : Nat) (t : LLLTerm) : Prop :=
  EvalParaL d (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 n u) [] t

/-- Semantic predicate stating that `t` evaluates inside `d` `§`-boxes to a `RepresentsWordLLL w []` value. -/
def RepresentsWordPara (d : Nat) (w : LLLWord) (t : LLLTerm) : Prop :=
  EvalParaL d (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] t

/-- `RepresentsNatPara` is backward-closed under `ReducesTo`. -/
theorem representsNatPara_back {d n : Nat} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (h : RepresentsNatPara d n t₂) : RepresentsNatPara d n t₁ :=
  evalParaL_back hr h

/-- `RepresentsWordPara` is backward-closed under `ReducesTo`. -/
theorem representsWordPara_back {d : Nat} {w : LLLWord} {t₁ t₂ : LLLTerm}
    (hr : ReducesTo t₁ t₂) (h : RepresentsWordPara d w t₂) : RepresentsWordPara d w t₁ :=
  evalParaL_back hr h

/-! ## Section 2: Functorial Paragraph Lifting (`liftParaFun`, `liftParaFun2`) -/

/-- Single-`§` functorial lift `liftParaFun1 A B f : §A ⊸ §B` for closed `f : A ⊸ B`. -/
def liftParaFun1 (A _B : LLLTy) (f : LLLTerm) : LLLTerm :=
  .lam (.para A) (.paraProm [.var 0] (.app f (.var 0)))

/-- `liftParaFun1 A B f` has closed type `§A ⊸ §B`. -/
theorem liftParaFun1_hasType {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B)) :
    HasLLLType [] (liftParaFun1 A B f) (.lolli (.para A) (.para B)) :=
  .lolliI (.paraProm (Bs := [(false, A)]) (.cons (.cons (.left (.para A)) .nil) (.var rfl) .nil)
    (hasLLLType_closed_app hf (.var rfl)))

/-- Semantic preservation of `liftParaFun1 A B f` across `EvalParaL (k + 1)`. -/
theorem liftParaFun1_eval {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B))
    {k : Nat} {P Q : List (Option Bool) → LLLTerm → Prop} (hP : TagRenInv P)
    (hf_spec : ∀ tg t, closedAt 0 t = true → EvalParaL k P tg t → EvalParaL k Q tg (.app f t)) :
    ∀ tg s, EvalParaL (k + 1) P tg s → EvalParaL (k + 1) Q tg (.app (liftParaFun1 A B f) s) := by
  intro tg s hs tg' ρ' hρ'
  have hs' := evalParaL_tagRenInv (k + 1) hP tg tg' ρ' s hρ' hs
  obtain ⟨vs, hcvs, hrs, hvs⟩ := hs' tg' (fun i => i) (fun _ => rfl)
  have hrs' : ReducesTo (rename ρ' s) (.paraProm [] vs) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrs
  have hcf : closedAt 0 f = true := hasLLLType_closed_zero hf
  have hcm : closedAt 0 (liftParaFun1 A B f) = true := hasLLLType_closed_zero (liftParaFun1_hasType hf)
  have hren : rename ρ' (.app (liftParaFun1 A B f) s) = .app (liftParaFun1 A B f) (rename ρ' s) := by
    simp only [rename, rename_closed0 hcm ρ']
  have hb1 : ReducesTo (.app (liftParaFun1 A B f) (.paraProm [] vs))
      (.paraProm [.paraProm [] vs] (.app f (.var 0))) := by
    have hs1 : substTop (.paraProm [] vs) (.paraProm [.var 0] (.app f (.var 0))) =
        .paraProm [.paraProm [] vs] (.app f (.var 0)) := rfl
    rw [← hs1]
    exact reduces_single (.betaLolli (.para A) (.paraProm [.var 0] (.app f (.var 0)))
      (.paraProm [] vs) (by simp [occCount, occCountList]))
  have hb2 : ReducesTo (.paraProm [.paraProm [] vs] (.app f (.var 0)))
      (.paraProm [] (.app f vs)) := by
    have hocc_f : occCount 0 f = 0 := occCount_eq_zero_closed_local.1 f hcf (Nat.zero_le 0)
    have h0 := reduces_paraProm_peel_para0 (b := .app f (.var 0)) (vs := []) hcvs
      (by simp [occCount, hocc_f])
    simpa [substTop, subst, subst_closed0 hcf] using h0
  have hca : closedAt 0 (.app f vs) = true := by simp [closedAt, hcf, hcvs]
  refine ⟨.app f vs, hca, ?_, hf_spec [] vs hcvs hvs⟩
  rw [hren]
  exact reduces_trans (reduces_appR hrs') (reduces_trans hb1 hb2)

/-- Iterated `§^d`-functorial lift `liftParaFun A B f d : §^d A ⊸ §^d B`. -/
def liftParaFun (A B : LLLTy) (f : LLLTerm) : Nat → LLLTerm
  | 0 => f
  | d + 1 => liftParaFun1 (paraIter d A) (paraIter d B) (liftParaFun A B f d)

/-- `liftParaFun A B f d` has closed type `§^d A ⊸ §^d B`. -/
theorem liftParaFun_hasType {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B)) :
    ∀ d : Nat, HasLLLType [] (liftParaFun A B f d) (.lolli (paraIter d A) (paraIter d B))
  | 0 => hf
  | d + 1 => liftParaFun1_hasType (liftParaFun_hasType hf d)

/-- Semantic preservation of `liftParaFun A B f d` across `EvalParaL d`. -/
theorem liftParaFun_eval {A B : LLLTy} {f : LLLTerm} (hf : HasLLLType [] f (.lolli A B))
    {P Q : List (Option Bool) → LLLTerm → Prop} (hP : TagRenInv P)
    (hf_spec : ∀ tg t, closedAt 0 t = true → TagWrap tg t P → TagWrap tg (.app f t) Q) :
    ∀ (d : Nat) (tg : List (Option Bool)) (t : LLLTerm),
      closedAt 0 t = true → EvalParaL d P tg t → EvalParaL d Q tg (.app (liftParaFun A B f d) t)
  | 0, tg, t, hct, ht => hf_spec tg t hct ht
  | d + 1, tg, t, _, ht =>
      liftParaFun1_eval (liftParaFun_hasType hf d) hP
        (fun tg' u hcu hu => liftParaFun_eval hf hP hf_spec d tg' u hcu hu) tg t ht

/-- Single-`§` binary functorial lift `liftParaFun2_1 A B C f : §A ⊸ §B ⊸ §C`. -/
def liftParaFun2_1 (A B _C : LLLTy) (f : LLLTerm) : LLLTerm :=
  .lam (.para A) (.lam (.para B) (.paraProm [.var 1, .var 0] (.app (.app f (.var 0)) (.var 1))))

/-- `liftParaFun2_1 A B C f` has closed type `§A ⊸ §B ⊸ §C`. -/
theorem liftParaFun2_1_hasType {A B C : LLLTy} {f : LLLTerm}
    (hf : HasLLLType [] f (.lolli A (.lolli B C))) :
    HasLLLType [] (liftParaFun2_1 A B C f) (.lolli (.para A) (.lolli (.para B) (.para C))) := by
  refine .lolliI (.lolliI (.paraProm (Bs := [(false, A), (false, B)]) ?_ ?_))
  · refine .cons (.cons (.right (.para B)) (.cons (.left (.para A)) .nil)) (.var rfl) ?_
    exact .cons (.cons (.left (.para B)) (.cons .none .nil)) (.var rfl) .nil
  · exact hasLLLType_closed_app2 hf (.cons (.left A) (.cons (.right B) .nil)) (.var rfl) (.var rfl)

/-- Semantic preservation of `liftParaFun2_1 A B C f` across `EvalParaL (k + 1)`. -/
theorem liftParaFun2_1_eval {A B C : LLLTy} {f : LLLTerm}
    (hf : HasLLLType [] f (.lolli A (.lolli B C)))
    {k : Nat} {P Q R : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) (hQ : TagRenInv Q)
    (hf_spec : ∀ tg t₁ t₂, closedAt 0 t₁ = true → closedAt 0 t₂ = true →
      EvalParaL k P tg t₁ → EvalParaL k Q tg t₂ → EvalParaL k R tg (.app (.app f t₁) t₂)) :
    ∀ tg s₁ s₂, EvalParaL (k + 1) P tg s₁ → EvalParaL (k + 1) Q tg s₂ →
      EvalParaL (k + 1) R tg (.app (.app (liftParaFun2_1 A B C f) s₁) s₂) := by
  intro tg s₁ s₂ hs₁ hs₂ tg' ρ' hρ'
  have hs₁' := evalParaL_tagRenInv (k + 1) hP tg tg' ρ' s₁ hρ' hs₁
  have hs₂' := evalParaL_tagRenInv (k + 1) hQ tg tg' ρ' s₂ hρ' hs₂
  obtain ⟨v₁, hcv₁, hrs₁, hv₁⟩ := hs₁' tg' (fun i => i) (fun _ => rfl)
  obtain ⟨v₂, hcv₂, hrs₂, hv₂⟩ := hs₂' tg' (fun i => i) (fun _ => rfl)
  have hrs₁' : ReducesTo (rename ρ' s₁) (.paraProm [] v₁) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrs₁
  have hrs₂' : ReducesTo (rename ρ' s₂) (.paraProm [] v₂) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrs₂
  have hcf : closedAt 0 f = true := hasLLLType_closed_zero hf
  have hcl_l : closedAt 0 (liftParaFun2_1 A B C f) = true :=
    hasLLLType_closed_zero (liftParaFun2_1_hasType hf)
  have hren : rename ρ' (.app (.app (liftParaFun2_1 A B C f) s₁) s₂) =
      .app (.app (liftParaFun2_1 A B C f) (rename ρ' s₁)) (rename ρ' s₂) := by
    simp only [rename, rename_closed0 hcl_l ρ']
  have hocf : ∀ x, occCount x f = 0 := fun x => occCount_eq_zero_closed_local.1 f hcf (Nat.zero_le x)
  have hcl_pv1 : closedAt 0 (.paraProm [] v₁) = true := by simp [closedAt, closedAtList]
  have hb1 : ReducesTo (.app (liftParaFun2_1 A B C f) (.paraProm [] v₁))
      (.lam (.para B) (.paraProm [.paraProm [] v₁, .var 0] (.app (.app f (.var 0)) (.var 1)))) := by
    have hs_b1 : substTop (.paraProm [] v₁)
        (.lam (.para B) (.paraProm [.var 1, .var 0] (.app (.app f (.var 0)) (.var 1)))) =
        .lam (.para B) (.paraProm [.paraProm [] v₁, .var 0] (.app (.app f (.var 0)) (.var 1))) := by
      simp [substTop, subst, substList, liftSubst, rename_closed0 hcl_pv1]
    rw [← hs_b1]
    exact reduces_single (.betaLolli (.para A) _ _ (by simp [occCount, occCountList]))
  have hb2 : ReducesTo (.app (.lam (.para B)
        (.paraProm [.paraProm [] v₁, .var 0] (.app (.app f (.var 0)) (.var 1)))) (.paraProm [] v₂))
      (.paraProm [.paraProm [] v₁, .paraProm [] v₂] (.app (.app f (.var 0)) (.var 1))) := by
    have hs_b2 : substTop (.paraProm [] v₂)
        (.paraProm [.paraProm [] v₁, .var 0] (.app (.app f (.var 0)) (.var 1))) =
        .paraProm [.paraProm [] v₁, .paraProm [] v₂] (.app (.app f (.var 0)) (.var 1)) := by
      simp [substTop, subst, substList]
    rw [← hs_b2]
    exact reduces_single (.betaLolli (.para B) _ _ (by simp [occCount, occCountList]))
  have hb3 : ReducesTo (.paraProm [.paraProm [] v₁, .paraProm [] v₂] (.app (.app f (.var 0)) (.var 1)))
      (.paraProm [] (.app (.app f v₁) v₂)) := by
    have hp := reduces_paraProm_peel_para2 (b := .app (.app f (.var 0)) (.var 1))
      hcv₁ hcv₂ (by simp [occCount, hocf]) (by simp [occCount, hocf])
    simpa [substTop, subst, subst_closed0 hcf, subst_closed0 hcv₁] using hp
  have hca : closedAt 0 (.app (.app f v₁) v₂) = true := by simp [closedAt, hcf, hcv₁, hcv₂]
  refine ⟨.app (.app f v₁) v₂, hca, ?_, hf_spec [] v₁ v₂ hcv₁ hcv₂ hv₁ hv₂⟩
  rw [hren]
  exact reduces_trans (reduces_app (reduces_appR hrs₁') hrs₂')
    (reduces_trans (reduces_appL hb1) (reduces_trans hb2 hb3))

/-- Iterated `§^d`-binary lift `liftParaFun2 A B C f d : §^d A ⊸ §^d B ⊸ §^d C`. -/
def liftParaFun2 (A B C : LLLTy) (f : LLLTerm) : Nat → LLLTerm
  | 0 => f
  | d + 1 => liftParaFun2_1 (paraIter d A) (paraIter d B) (paraIter d C) (liftParaFun2 A B C f d)

/-- `liftParaFun2 A B C f d` has closed type `§^d A ⊸ §^d B ⊸ §^d C`. -/
theorem liftParaFun2_hasType {A B C : LLLTy} {f : LLLTerm}
    (hf : HasLLLType [] f (.lolli A (.lolli B C))) :
    ∀ d : Nat, HasLLLType [] (liftParaFun2 A B C f d)
      (.lolli (paraIter d A) (.lolli (paraIter d B) (paraIter d C)))
  | 0 => hf
  | d + 1 => liftParaFun2_1_hasType (liftParaFun2_hasType hf d)

/-- Semantic preservation of `liftParaFun2 A B C f d` across `EvalParaL d`. -/
theorem liftParaFun2_eval {A B C : LLLTy} {f : LLLTerm}
    (hf : HasLLLType [] f (.lolli A (.lolli B C)))
    {P Q R : List (Option Bool) → LLLTerm → Prop}
    (hP : TagRenInv P) (hQ : TagRenInv Q)
    (hf_spec : ∀ tg t₁ t₂, closedAt 0 t₁ = true → closedAt 0 t₂ = true →
      TagWrap tg t₁ P → TagWrap tg t₂ Q → TagWrap tg (.app (.app f t₁) t₂) R) :
    ∀ (d : Nat) (tg : List (Option Bool)) (t₁ t₂ : LLLTerm),
      closedAt 0 t₁ = true → closedAt 0 t₂ = true →
      EvalParaL d P tg t₁ → EvalParaL d Q tg t₂ →
      EvalParaL d R tg (.app (.app (liftParaFun2 A B C f d) t₁) t₂)
  | 0, tg, t₁, t₂, hc₁, hc₂, h₁, h₂ => hf_spec tg t₁ t₂ hc₁ hc₂ h₁ h₂
  | d + 1, tg, t₁, t₂, _, _, h₁, h₂ =>
      liftParaFun2_1_eval (liftParaFun2_hasType hf d) hP hQ
        (fun tg' u₁ u₂ hu₁ hu₂ h1' h2' => liftParaFun2_eval hf hP hQ hf_spec d tg' u₁ u₂ hu₁ hu₂ h1' h2')
        tg t₁ t₂ h₁ h₂

/-! ## Section 3: Word Length (`wordLenLLL`) and Bang Storage Operators (`storeWord`, `storeNat`) -/

/-- Length projection `wordLenLLL : WordLLL ⊸ NatLLL 1` mapping a binary word `w` to `w.length`. -/
def wordLenLLL : LLLTerm :=
  .lam WordLLL (.tLam (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
    (.contractBang (.var 0) (.app (.app (.tApp (.var 3) (.tvar 0)) (.var 1)) (.var 0)))))

/-- `wordLenLLL` has closed type `WordLLL ⊸ NatLLL 1`. -/
theorem wordLenLLL_hasType : HasLLLType [] wordLenLLL (.lolli WordLLL (NatLLL 1)) := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  refine .lolliI (.forallI (.lolliI ?_))
  simp only [WordLLL, WordLLLAt, bangIter, paraIter, ctxTyRename, List.map, Option.map,
    tyRename, liftTyRen]
  refine .contract (Γ := [some (.bang F), some WordLLL]) (Γ₁ := [some (.bang F), none])
    (Γ₂ := [none, some WordLLL]) (.cons (.left (.bang F)) (.cons (.right WordLLL) .nil))
    (.var (i := 0) rfl) ?_
  have hw : HasLLLType [none, none, none, some WordLLL] (.tApp (.var 3) (.tvar 0))
      (.lolli (.bang F) (.lolli (.bang F) (.para F))) := by
    have h := HasLLLType.forallE (B := .tvar 0)
      (.var (Γ := [none, none, none, some WordLLL]) (i := 3) rfl)
    simpa [WordLLL, WordLLLAt, bangIter, paraIter, tySubstTop, tySubst, F] using h
  refine .lolliE (.cons (.right _) (.cons (.left _) (.cons .none (.cons (.left _) .nil))))
    (.lolliE (.cons .none (.cons (.right _) (.cons .none (.cons (.left _) .nil)))) hw
      (.var (i := 1) rfl))
    (.var (i := 0) rfl)

private theorem tySubst_wordLLL_local (d : Nat) (σ : Nat → LLLTy) :
    tySubst σ (WordLLLAt d) = WordLLLAt d := by
  let F := LLLTy.lolli (.tvar 0) (.tvar 0)
  have hF : tySubst (liftTySubst σ) F = F := rfl
  have hb : ∀ k, tySubst (liftTySubst σ) (bangIter k F) = bangIter k F := by
    intro k; induction k with
    | zero => exact hF
    | succ k ih => simpa [bangIter, tySubst] using ih
  have hp : ∀ k, tySubst (liftTySubst σ) (paraIter k F) = paraIter k F := by
    intro k; induction k with
    | zero => exact hF
    | succ k ih => simpa [paraIter, tySubst] using ih
  simp only [WordLLLAt, tySubst]
  rw [hb d, hp d]

private theorem tySubstTermTop_tyShiftTerm_local (t : LLLTerm) (A : LLLTy) :
    tySubstTermTop (tyShiftTerm t) A = t := by
  simp only [tySubstTermTop, tyShiftTerm, tySubstTerm_comp_all.1]
  rw [tySubstTerm_congr_all.1 t (fun _ => rfl)]
  exact tySubstTerm_id_all.1 t

/-- `wordLenLLL` transforms any representation of `w` into a `NatLLL 1` representation of `w.length`. -/
theorem wordLenLLL_spec {w : LLLWord} {tw : LLLTerm}
    (hct : closedAt 0 tw = true) (htw : RepresentsWordLLL w [] tw) :
    RepresentsNatLLL 1 w.length (.app wordLenLLL tw) := by
  intro σ A P I hP hI hstep tags f hf tags' ρ hρ
  have hcw : closedAt 0 wordLenLLL = true := hasLLLType_closed_zero wordLenLLL_hasType
  have hts_w : tySubstTerm σ wordLenLLL = wordLenLLL := by
    have hW : tySubst σ WordLLL = WordLLL := tySubst_wordLLL_local 1 σ
    simp only [wordLenLLL, tySubstTerm, hW, tySubst, liftTySubst]
  let tw' := tySubstTerm σ tw
  have hctw' : closedAt 0 tw' = true := (closedAt_tySubstTerm_all.1 tw 0 σ).trans hct
  have htw_ren : rename ρ tw' = tw' := rename_closed0 hctw' ρ
  have hf' : EvalBangL 1 P tags' (rename ρ f) := evalBangL_tagRenInv 1 hP tags tags' ρ f hρ hf
  obtain ⟨vf, hcvf, hrf, hvf⟩ := hf' tags' (fun i => i) (fun _ => rfl)
  have hrf' : ReducesTo (rename ρ f) (.lightProm none vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrf
  have hren_all : rename ρ (.app (.tApp (tySubstTerm σ (.app wordLenLLL tw)) A) f) =
      .app (.tApp (.app wordLenLLL tw') A) (rename ρ f) := by
    simp only [tySubstTerm, hts_w, rename, rename_closed0 hcw ρ, htw_ren, tw']
  have hoc_tw' : ∀ k, occCount k tw' = 0 := fun k => occCount_eq_zero_closed_local.1 tw' hctw' (Nat.zero_le k)
  have hb1 : ReducesTo (.app wordLenLLL tw')
      (.tLam (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.app (.app (.tApp (tyShiftTerm tw') (.tvar 0)) (.var 1)) (.var 0))))) := by
    have hcty : closedAt 0 (tyShiftTerm tw') = true :=
      (closedAt_tySubstTerm_all.1 tw' 0 (fun x => .tvar (x + 1))).trans hctw'
    have hs1 : substTop tw' (.tLam (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.app (.app (.tApp (.var 3) (.tvar 0)) (.var 1)) (.var 0))))) =
        .tLam (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.contractBang (.var 0) (.app (.app (.tApp (tyShiftTerm tw') (.tvar 0)) (.var 1)) (.var 0)))) := by
      simp [substTop, subst, liftSubst, rename_closed0 hcty]
    rw [← hs1]
    exact reduces_single (.betaLolli WordLLL _ tw' (by simp [occCount]))
  have hb2 : ReducesTo (.tApp (.tLam (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
        (.contractBang (.var 0) (.app (.app (.tApp (tyShiftTerm tw') (.tvar 0)) (.var 1)) (.var 0))))) A)
      (.lam (.bang (.lolli A A))
        (.contractBang (.var 0) (.app (.app (.tApp tw' A) (.var 1)) (.var 0)))) := by
      have hs2 : tySubstTermTop (.lam (.bang (.lolli (.tvar 0) (.tvar 0)))
          (.contractBang (.var 0) (.app (.app (.tApp (tyShiftTerm tw') (.tvar 0)) (.var 1)) (.var 0)))) A =
          .lam (.bang (.lolli A A))
            (.contractBang (.var 0) (.app (.app (.tApp tw' A) (.var 1)) (.var 0))) := by
        simp only [tySubstTermTop, tySubstTerm, tySubst]
        exact congrArg (LLLTerm.lam (.bang (.lolli A A)))
          (congrArg (LLLTerm.contractBang (.var 0))
            (congrArg (fun z => LLLTerm.app (.app (.tApp z A) (.var 1)) (.var 0))
              (tySubstTermTop_tyShiftTerm_local tw' A)))
      rw [← hs2]
      exact reduces_single (.betaForall _ A)
  have hcl_pvf : closedAt 0 (.lightProm none vf) = true := by simp [closedAt, closedAtOpt]
  have hb3 : ReducesTo (.app (.lam (.bang (.lolli A A))
        (.contractBang (.var 0) (.app (.app (.tApp tw' A) (.var 1)) (.var 0)))) (.lightProm none vf))
      (.contractBang (.lightProm none vf) (.app (.app (.tApp tw' A) (.var 1)) (.var 0))) := by
    have hs3 : substTop (.lightProm none vf)
        (.contractBang (.var 0) (.app (.app (.tApp tw' A) (.var 1)) (.var 0))) =
        .contractBang (.lightProm none vf) (.app (.app (.tApp tw' A) (.var 1)) (.var 0)) := by
      simp [substTop, subst, liftSubst, subst_closed0 hctw']
    rw [← hs3]
    exact reduces_single (.betaLolli (.bang (.lolli A A)) _ _ (by simp [occCount, hoc_tw']))
  have hb4 : ReducesTo (.contractBang (.lightProm none vf) (.app (.app (.tApp tw' A) (.var 1)) (.var 0)))
      (.app (.app (.tApp tw' A) (.lightProm none vf)) (.lightProm none vf)) := by
    have hs4 : substPair (.lightProm none vf) (.lightProm none vf)
        (.app (.app (.tApp tw' A) (.var 1)) (.var 0)) =
        .app (.app (.tApp tw' A) (.lightProm none vf)) (.lightProm none vf) := by
      simp [substPair, subst, subst_closed0 hctw']
    rw [← hs4]
    exact reduces_single (.betaContract0 vf _ (by simp [occCount, hoc_tw']) (by simp [occCount, hoc_tw']) hcvf)
  have hred : ReducesTo (rename ρ (.app (.tApp (tySubstTerm σ (.app wordLenLLL tw)) A) f))
      (.app (.app (.tApp tw' A) (.lightProm none vf)) (.lightProm none vf)) := by
    rw [hren_all]
    exact reduces_trans (reduces_app (reduces_tApp hb1) hrf')
      (reduces_trans (reduces_appL hb2) (reduces_trans hb3 hb4))
  have hvf_ev : EvalBangL 1 P [] (.lightProm none vf) := by
    intro tg'' ρ'' _
    refine ⟨vf, hcvf, ?_, hvf⟩
    rw [rename_closed0 hcl_pvf ρ'']
    exact reduces_refl _
  have hev0 := htw σ A P P (fun u tg y => I u.length tg y) hP hP (fun u => hI u.length)
    (fun u tg g y hp hy => hstep u.length tg g y hp hy)
    (fun u tg g y hp hy => hstep u.length tg g y hp hy)
    [] (fun i => i) (.lightProm none vf) (.lightProm none vf) (fun _ => rfl) hvf_ev hvf_ev
    [] (fun i => i) (fun _ => rfl)
  obtain ⟨vp, hcvp, hrvp, hev_vp⟩ := hev0
  have hrvp' : ReducesTo (.app (.app (.tApp tw' A) (.lightProm none vf)) (.lightProm none vf))
      (.paraProm [] vp) := by
    simpa [tw', show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrvp
  exact ⟨vp, hcvp, reduces_trans hred hrvp', hev_vp⟩

/-- Successor word-length projection `wordLenPlusOneLLL : WordLLL ⊸ NatLLL 1` (`w ↦ w.length + 1`). -/
def wordLenPlusOneLLL : LLLTerm :=
  .lam WordLLL (.app succNatLLL (.app wordLenLLL (.var 0)))

/-- `wordLenPlusOneLLL` has closed type `WordLLL ⊸ NatLLL 1`. -/
theorem wordLenPlusOneLLL_hasType : HasLLLType [] wordLenPlusOneLLL (.lolli WordLLL (NatLLL 1)) :=
  .lolliI (hasLLLType_closed_app succNatLLL_hasType (hasLLLType_closed_app wordLenLLL_hasType (.var rfl)))

/-- `wordLenPlusOneLLL` represents `w.length + 1` at `NatLLL 1`. -/
theorem wordLenPlusOneLLL_spec {w : LLLWord} {tw : LLLTerm}
    (hct : closedAt 0 tw = true) (htw : RepresentsWordLLL w [] tw) :
    RepresentsNatLLL 1 (w.length + 1) (.app wordLenPlusOneLLL tw) := by
  have hcw : closedAt 0 wordLenLLL = true := hasLLLType_closed_zero wordLenLLL_hasType
  have hcs : closedAt 0 succNatLLL = true := hasLLLType_closed_zero succNatLLL_hasType
  have hoc_s : occCount 0 succNatLLL = 0 := occCount_eq_zero_closed_local.1 _ hcs (Nat.zero_le 0)
  have hoc_w : occCount 0 wordLenLLL = 0 := occCount_eq_zero_closed_local.1 _ hcw (Nat.zero_le 0)
  have hb : ReducesTo (.app wordLenPlusOneLLL tw) (.app succNatLLL (.app wordLenLLL tw)) := by
    have hs : substTop tw (.app succNatLLL (.app wordLenLLL (.var 0))) =
        .app succNatLLL (.app wordLenLLL tw) := by
      simp [substTop, subst, subst_closed0 hcs, subst_closed0 hcw]
    rw [← hs]
    exact reduces_single (.betaLolli WordLLL _ tw (by simp [occCount, hoc_s, hoc_w]))
  have hcw_t : closedAt 0 (.app wordLenLLL tw) = true := by simp [closedAt, hcw, hct]
  exact representsNatLLL_back hb (succNatLLL_spec hcw_t (wordLenLLL_spec hct htw))

/-- Church storage operator `storeWord k : WordLLL ⊸ §(!^k WordLLL)` copying `w` into `k` `!`-boxes. -/
def storeWord (k : Nat) : LLLTerm :=
  let Wk := bangIter k WordLLL
  .lam WordLLL (.paraProm
    [.app (.app (.tApp (.var 0) Wk)
      (.lightProm none (mapBangLLL WordLLL WordLLL (consBitLLL false) k)))
      (.lightProm none (mapBangLLL WordLLL WordLLL (consBitLLL true) k))]
    (.app (.var 0) (promoteWordLLL k [])))

/-- `storeWord k` has closed type `WordLLL ⊸ §(!^k WordLLL)`. -/
theorem storeWord_hasType (k : Nat) :
    HasLLLType [] (storeWord k) (.lolli WordLLL (.para (bangIter k WordLLL))) := by
  let Wk := bangIter k WordLLL
  let F := LLLTy.lolli Wk Wk
  refine .lolliI (.paraProm (Bs := [(false, F)]) ?_ ?_)
  · refine .cons (.cons (.left _) .nil) ?_ .nil
    have hw : HasLLLType [some WordLLL] (.tApp (.var 0) Wk) (.lolli (.bang F) (.lolli (.bang F) (.para F))) := by
      have h := HasLLLType.forallE (B := Wk) (.var (Γ := [some WordLLL]) (i := 0) rfl)
      simpa [WordLLL, WordLLLAt, bangIter, paraIter, tySubstTop, tySubst, F] using h
    refine .lolliE (.cons (.left _) .nil) (.lolliE (.cons (.left _) .nil) hw ?_) ?_
    · exact .lightProm0 (mapBangLLL_hasType (consBitLLL_hasType false) k)
    · exact .lightProm0 (mapBangLLL_hasType (consBitLLL_hasType true) k)
  · exact .lolliE (.cons (.left _) .nil) (.var (i := 0) rfl)
      (hasLLLType_closed_weaken (promoteWordLLL_hasType k []))

/-- Semantic specification of `storeWord k` producing `§(!^k WordLLL)`. -/
theorem storeWord_spec (k : Nat) {w : LLLWord} {tw : LLLTerm}
    (hct : closedAt 0 tw = true) (htw : RepresentsWordLLL w [] tw) :
    EvalParaL 1 (fun _ u => closedAt 0 u = true ∧
      EvalBangL k (fun _ z => closedAt 0 z = true ∧ RepresentsWordLLL w [] z) [] u) []
      (.app (storeWord k) tw) := by
  let Wk := bangIter k WordLLL
  let m0 := mapBangLLL WordLLL WordLLL (consBitLLL false) k
  let m1 := mapBangLLL WordLLL WordLLL (consBitLLL true) k
  have hm0_ty := mapBangLLL_hasType (consBitLLL_hasType false) k
  have hm1_ty := mapBangLLL_hasType (consBitLLL_hasType true) k
  have hcm0 : closedAt 0 m0 = true := hasLLLType_closed_zero hm0_ty
  have hcm1 : closedAt 0 m1 = true := hasLLLType_closed_zero hm1_ty
  have hcp0 : closedAt 0 (promoteWordLLL k []) = true := hasLLLType_closed_zero (promoteWordLLL_hasType k [])
  let P₀ : List (Option Bool) → LLLTerm → Prop := fun _ g => g = m0
  let P₁ : List (Option Bool) → LLLTerm → Prop := fun _ g => g = m1
  let Q : LLLWord → List (Option Bool) → LLLTerm → Prop :=
    fun u _ y => closedAt 0 y = true ∧
      EvalBangL k (fun _ z => closedAt 0 z = true ∧ RepresentsWordLLL u [] z) [] y
  have hP₀ : TagRenInv P₀ := fun _ tg' ρ' g _ hg => by simp [P₀, hg, rename_closed0 hcm0 ρ']
  have hP₁ : TagRenInv P₁ := fun _ tg' ρ' g _ hg => by simp [P₁, hg, rename_closed0 hcm1 ρ']
  have hQ : ∀ u, TagRenInv (Q u) := fun u tg tg' ρ' y _ ⟨hcy, hevy⟩ => by
    rw [rename_closed0 hcy ρ']; exact ⟨hcy, hevy⟩
  have hstep_bit : ∀ (b : Bool) (m : LLLTerm)
      (hm : m = mapBangLLL WordLLL WordLLL (consBitLLL b) k)
      (u : LLLWord) (tg : List (Option Bool)) (g y : LLLTerm),
      (fun _ x => x = m) tg g → TagWrap tg y (Q u) → TagWrap tg (.app g y) (Q (b :: u)) := by
    intro b m hm u tg g y hg hy
    rw [hg]
    obtain ⟨vy, hrvy, hcvy, hevy⟩ := tagWrap_elim hy
    have hcm_b : closedAt 0 (mapBangLLL WordLLL WordLLL (consBitLLL b) k) = true :=
      hasLLLType_closed_zero (mapBangLLL_hasType (consBitLLL_hasType b) k)
    have hca : closedAt 0 (.app m vy) = true := by rw [hm]; simp [closedAt, hcm_b, hcvy]
    refine .step (reduces_appR hrvy) (.base ⟨hca, ?_⟩)
    rw [hm]
    refine mapBangLLL_eval (consBitLLL_hasType b) (P := fun _ z => closedAt 0 z = true ∧ RepresentsWordLLL u [] z)
      (fun _ _ ρ' z _ ⟨hcz, hwz⟩ => by rw [rename_closed0 hcz ρ']; exact ⟨hcz, hwz⟩) ?_ k [] vy hcvy hevy
    intro tg' t hct' ht'
    obtain ⟨vt, hrvt, hcvt, hwt⟩ := tagWrap_elim ht'
    have hcc : closedAt 0 (consBitLLL b) = true := hasLLLType_closed_zero (consBitLLL_hasType b)
    exact .step (reduces_appR hrvt) (.base ⟨by simp [closedAt, hcc, hcvt], consBitLLL_spec b hcvt hwt⟩)
  have hev0 : EvalBangL 1 P₀ [] (.lightProm none m0) := by
    intro tg'' ρ'' _
    refine ⟨m0, hcm0, ?_, .base rfl⟩
    rw [rename_closed0 (by simp [closedAt, closedAtOpt]) ρ'']
    exact reduces_refl _
  have hev1 : EvalBangL 1 P₁ [] (.lightProm none m1) := by
    intro tg'' ρ'' _
    refine ⟨m1, hcm1, ?_, .base rfl⟩
    rw [rename_closed0 (by simp [closedAt, closedAtOpt]) ρ'']
    exact reduces_refl _
  have hev_tw := htw LLLTy.tvar Wk P₀ P₁ Q hP₀ hP₁ hQ
    (hstep_bit false m0 rfl) (hstep_bit true m1 rfl)
    [] (fun i => i) (.lightProm none m0) (.lightProm none m1) (fun _ => rfl) hev0 hev1
  have htw_id : tySubstTerm LLLTy.tvar (rename (fun i => i) tw) = tw := by
    rw [show (fun i : Nat => i) = id from rfl, rename_id_all.1, tySubstTerm_id_all.1]
  rw [htw_id] at hev_tw
  obtain ⟨vf, hcvf, hrvf, hvfb⟩ := hev_tw [] (fun i => i) (fun _ => rfl)
  have hrvf' : ReducesTo (.app (.app (.tApp tw Wk) (.lightProm none m0)) (.lightProm none m1))
      (.paraProm [] vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrvf
  obtain ⟨vf', hrvf_fn, hvf_fn⟩ := tagWrap_elim hvfb
  have hbase_eval := hvf_fn [] (fun i => i) (promoteWordLLL k []) (fun _ => rfl)
    (.base ⟨hcp0, evalBangL_promoteClosed k (hasLLLType_closed_zero (encodeWordLLL_hasType []))
      ⟨hasLLLType_closed_zero (encodeWordLLL_hasType []), encodeWordLLL_spec []⟩⟩)
  have hbase_eval' : TagWrap [] (.app vf' (promoteWordLLL k [])) (Q w) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hbase_eval
  obtain ⟨vres, hr_vres, hcvres, hvres⟩ := tagWrap_elim hbase_eval'
  have hcw_app : closedAt 0 (.app (storeWord k) tw) = true := by
    simp [closedAt, hasLLLType_closed_zero (storeWord_hasType k), hct]
  have hb1 : ReducesTo (.app (storeWord k) tw)
      (.paraProm [.app (.app (.tApp tw Wk) (.lightProm none m0)) (.lightProm none m1)]
        (.app (.var 0) (promoteWordLLL k []))) := by
    have hs : substTop tw (.paraProm
        [.app (.app (.tApp (.var 0) Wk) (.lightProm none m0)) (.lightProm none m1)]
        (.app (.var 0) (promoteWordLLL k []))) =
        .paraProm [.app (.app (.tApp tw Wk) (.lightProm none m0)) (.lightProm none m1)]
          (.app (.var 0) (promoteWordLLL k [])) := rfl
    rw [← hs]
    exact reduces_single (.betaLolli WordLLL _ tw (by
      simp only [occCount, occCountList, occCountOpt]; exact Nat.le_refl 1))
  have hpeel : ReducesTo
      (.paraProm [.paraProm [] vf] (.app (.var 0) (promoteWordLLL k [])))
      (.paraProm [] (.app vf (promoteWordLLL k []))) := by
    have hoc_p0 : occCount 0 (promoteWordLLL k []) = 0 :=
      occCount_eq_zero_closed_local.1 (promoteWordLLL k []) hcp0 (Nat.zero_le 0)
    have hp := reduces_paraProm_peel_para0 (b := .app (.var 0) (promoteWordLLL k [])) (vs := [])
      hcvf (by simp only [occCount, hoc_p0]; exact Nat.le_refl 1)
    have hsp : substTop vf (.app (.var 0) (promoteWordLLL k [])) = .app vf (promoteWordLLL k []) := by
      simp only [substTop, subst]; rw [subst_closed0 hcp0]
    rwa [hsp] at hp
  have hred_all : ReducesTo (.app (storeWord k) tw) (.paraProm [] (.app vf (promoteWordLLL k []))) :=
    reduces_trans hb1 (reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrvf') hpeel)
  intro tg' ρ' _
  refine ⟨.app vf (promoteWordLLL k []), by simp [closedAt, hcvf, hcp0], ?_, ?_⟩
  · rw [rename_closed0 hcw_app ρ']
    exact hred_all
  · exact .step (reduces_appL hrvf_fn) (.step hr_vres (.base ⟨hcvres, hvres⟩))

/-- Church storage operator `storeNat k : NatLLL 1 ⊸ §(!^k (NatLLL 1))` copying `n` into `k` `!`-boxes. -/
def storeNat (k : Nat) : LLLTerm :=
  let Nk := bangIter k (NatLLL 1)
  .lam (NatLLL 1) (.paraProm
    [.app (.tApp (.var 0) Nk) (.lightProm none (mapBangLLL (NatLLL 1) (NatLLL 1) succNatLLL k))]
    (.app (.var 0) (promoteClosed k (natConstLLL 0))))

/-- `storeNat k` has closed type `NatLLL 1 ⊸ §(!^k (NatLLL 1))`. -/
theorem storeNat_hasType (k : Nat) :
    HasLLLType [] (storeNat k) (.lolli (NatLLL 1) (.para (bangIter k (NatLLL 1)))) := by
  let Nk := bangIter k (NatLLL 1)
  let F := LLLTy.lolli Nk Nk
  refine .lolliI (.paraProm (Bs := [(false, F)]) ?_ ?_)
  · refine .cons (.cons (.left _) .nil) ?_ .nil
    have hn : HasLLLType [some (NatLLL 1)] (.tApp (.var 0) Nk) (.lolli (.bang F) (.para F)) := by
      have h := HasLLLType.forallE (B := Nk) (.var (Γ := [some (NatLLL 1)]) (i := 0) rfl)
      simpa [NatLLL, bangIter, paraIter, tySubstTop, tySubst, F] using h
    exact .lolliE (.cons (.left _) .nil) hn (.lightProm0 (mapBangLLL_hasType succNatLLL_hasType k))
  · exact .lolliE (.cons (.left _) .nil) (.var (i := 0) rfl)
      (hasLLLType_closed_weaken (promoteClosed_hasType k (natConstLLL_hasType 0)))

/-- Semantic specification of `storeNat k` producing `§(!^k (NatLLL 1))`. -/
theorem storeNat_spec (k n : Nat) {tn : LLLTerm}
    (hct : closedAt 0 tn = true) (htn : RepresentsNatLLL 1 n tn) :
    EvalParaL 1 (fun _ u => closedAt 0 u = true ∧
      EvalBangL k (fun _ z => closedAt 0 z = true ∧ RepresentsNatLLL 1 n z) [] u) []
      (.app (storeNat k) tn) := by
  let Nk := bangIter k (NatLLL 1)
  let ms := mapBangLLL (NatLLL 1) (NatLLL 1) succNatLLL k
  have hms_ty := mapBangLLL_hasType succNatLLL_hasType k
  have hcms : closedAt 0 ms = true := hasLLLType_closed_zero hms_ty
  have hcp0 : closedAt 0 (promoteClosed k (natConstLLL 0)) = true :=
    hasLLLType_closed_zero (promoteClosed_hasType k (natConstLLL_hasType 0))
  let P₀ : List (Option Bool) → LLLTerm → Prop := fun _ g => g = ms
  let Q : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i _ y => closedAt 0 y = true ∧
      EvalBangL k (fun _ z => closedAt 0 z = true ∧ RepresentsNatLLL 1 i z) [] y
  have hP₀ : TagRenInv P₀ := fun _ _ ρ' g _ hg => by simp [P₀, hg, rename_closed0 hcms ρ']
  have hQ : ∀ i, TagRenInv (Q i) := fun _ _ _ ρ' y _ ⟨hcy, hevy⟩ => by
    rw [rename_closed0 hcy ρ']; exact ⟨hcy, hevy⟩
  have hstep_s : ∀ (i : Nat) (tg : List (Option Bool)) (g y : LLLTerm),
      P₀ tg g → TagWrap tg y (Q i) → TagWrap tg (.app g y) (Q (i + 1)) := by
    intro i tg g y hg hy
    rw [hg]
    obtain ⟨vy, hrvy, hcvy, hevy⟩ := tagWrap_elim hy
    refine .step (reduces_appR hrvy) (.base ⟨by simp [closedAt, hcms, hcvy], ?_⟩)
    refine mapBangLLL_eval succNatLLL_hasType (P := fun _ z => closedAt 0 z = true ∧ RepresentsNatLLL 1 i z)
      (fun _ _ ρ' z _ ⟨hcz, hnz⟩ => by rw [rename_closed0 hcz ρ']; exact ⟨hcz, hnz⟩) ?_ k [] vy hcvy hevy
    intro tg' t hct' ht'
    obtain ⟨vt, hrvt, hcvt, hnt⟩ := tagWrap_elim ht'
    have hcs : closedAt 0 succNatLLL = true := hasLLLType_closed_zero succNatLLL_hasType
    exact .step (reduces_appR hrvt) (.base ⟨by simp [closedAt, hcs, hcvt], succNatLLL_spec hcvt hnt⟩)
  have hev0 : EvalBangL 1 P₀ [] (.lightProm none ms) := by
    intro tg'' ρ'' _
    refine ⟨ms, hcms, ?_, .base rfl⟩
    rw [rename_closed0 (by simp [closedAt, closedAtOpt]) ρ'']
    exact reduces_refl _
  have hev_tn := htn LLLTy.tvar Nk P₀ Q hP₀ hQ hstep_s [] (.lightProm none ms) hev0
  have htn_id : tySubstTerm LLLTy.tvar tn = tn := tySubstTerm_id_all.1 tn
  rw [htn_id] at hev_tn
  obtain ⟨vf, hcvf, hrvf, hvfb⟩ := hev_tn [] (fun i => i) (fun _ => rfl)
  have hrvf' : ReducesTo (.app (.tApp tn Nk) (.lightProm none ms)) (.paraProm [] vf) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hrvf
  obtain ⟨vf', hrvf_fn, hvf_fn⟩ := tagWrap_elim hvfb
  have hbase_eval := hvf_fn [] (fun i => i) (promoteClosed k (natConstLLL 0)) (fun _ => rfl)
    (.base ⟨hcp0, evalBangL_promoteClosed k (hasLLLType_closed_zero (natConstLLL_hasType 0))
      ⟨hasLLLType_closed_zero (natConstLLL_hasType 0), natConstLLL_spec 0⟩⟩)
  have hbase_eval' : TagWrap [] (.app vf' (promoteClosed k (natConstLLL 0))) (Q n) := by
    simpa [show (fun i : Nat => i) = id from rfl, rename_id_all.1] using hbase_eval
  obtain ⟨vres, hr_vres, hcvres, hvres⟩ := tagWrap_elim hbase_eval'
  have hcn_app : closedAt 0 (.app (storeNat k) tn) = true := by
    simp [closedAt, hasLLLType_closed_zero (storeNat_hasType k), hct]
  have hb1 : ReducesTo (.app (storeNat k) tn)
      (.paraProm [.app (.tApp tn Nk) (.lightProm none ms)]
        (.app (.var 0) (promoteClosed k (natConstLLL 0)))) := by
    have hs : substTop tn (.paraProm [.app (.tApp (.var 0) Nk) (.lightProm none ms)]
        (.app (.var 0) (promoteClosed k (natConstLLL 0)))) =
        .paraProm [.app (.tApp tn Nk) (.lightProm none ms)]
          (.app (.var 0) (promoteClosed k (natConstLLL 0))) := rfl
    rw [← hs]
    exact reduces_single (.betaLolli (NatLLL 1) _ tn (by
      simp only [occCount, occCountList, occCountOpt]; exact Nat.le_refl 1))
  have hpeel : ReducesTo (.paraProm [.paraProm [] vf] (.app (.var 0) (promoteClosed k (natConstLLL 0))))
      (.paraProm [] (.app vf (promoteClosed k (natConstLLL 0)))) := by
    have hoc_p0 : occCount 0 (promoteClosed k (natConstLLL 0)) = 0 :=
      occCount_eq_zero_closed_local.1 (promoteClosed k (natConstLLL 0)) hcp0 (Nat.zero_le 0)
    have hp := reduces_paraProm_peel_para0 (b := .app (.var 0) (promoteClosed k (natConstLLL 0))) (vs := [])
      hcvf (by simp only [occCount, hoc_p0]; exact Nat.le_refl 1)
    have hsp : substTop vf (.app (.var 0) (promoteClosed k (natConstLLL 0))) =
        .app vf (promoteClosed k (natConstLLL 0)) := by
      simp only [substTop, subst]; rw [subst_closed0 hcp0]
    rwa [hsp] at hp
  have hred_all : ReducesTo (.app (storeNat k) tn) (.paraProm [] (.app vf (promoteClosed k (natConstLLL 0)))) :=
    reduces_trans hb1 (reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrvf') hpeel)
  intro tg' ρ' _
  refine ⟨.app vf (promoteClosed k (natConstLLL 0)), by simp [closedAt, hcvf, hcp0], ?_, ?_⟩
  · rw [rename_closed0 hcn_app ρ']
    exact hred_all
  · exact .step (reduces_appL hrvf_fn) (.step hr_vres (.base ⟨hcvres, hvres⟩))

/-- Coerce `§(!^k A)` downward into `§^{k + 1} A` using `coerceBangToPara` at each `!` layer. -/
def unwrapStoredPara (A : LLLTy) : Nat → LLLTerm
  | 0 => .lam (.para A) (.var 0)
  | k + 1 =>
      .lam (.para (bangIter (k + 1) A))
        (.app (liftParaFun (.para (bangIter k A)) (paraIter (k + 1) A) (unwrapStoredPara A k) 1)
          (.app (liftParaFun (.bang (bangIter k A)) (.para (bangIter k A))
            (coerceBangToPara (bangIter k A)) 1) (.var 0)))

/-- `unwrapStoredPara A k` has closed type `§(!^k A) ⊸ §^{k + 1} A`. -/
theorem unwrapStoredPara_hasType (A : LLLTy) :
    ∀ k : Nat, HasLLLType [] (unwrapStoredPara A k) (.lolli (.para (bangIter k A)) (paraIter (k + 1) A))
  | 0 => .lolliI (.var rfl)
  | k + 1 => by
      refine .lolliI ?_
      have hc := liftParaFun_hasType (coerceBangToPara_hasType (bangIter k A)) 1
      have hu := liftParaFun_hasType (unwrapStoredPara_hasType A k) 1
      have h1 := hasLLLType_closed_app hc
        (.var (Γ := [some (.para (.bang (bangIter k A)))]) (i := 0) rfl)
      have h2 := hasLLLType_closed_app hu h1
      change HasLLLType [some (.para (.bang (bangIter k A)))] _ (paraIter 1 (paraIter (k + 1) A)) at h2
      rw [paraIter_add, Nat.add_comm 1 (k + 1)] at h2
      exact h2

private theorem evalParaL_flatten {Q : List (Option Bool) → LLLTerm → Prop} :
    ∀ (a b : Nat) {t : LLLTerm},
      EvalParaL a (fun _ z => closedAt 0 z = true ∧ EvalParaL b Q [] z) [] t →
      EvalParaL (a + b) Q [] t
  | 0, b, t, ht => by
      obtain ⟨z, hrz, _, hz⟩ := tagWrap_elim ht
      simpa [Nat.zero_add] using evalParaL_back hrz hz
  | a + 1, b, t, ht => by
      rw [Nat.succ_add]
      intro tg' ρ' hρ'
      obtain ⟨v, hcv, hrv, hv⟩ := ht tg' ρ' hρ'
      exact ⟨v, hcv, hrv, evalParaL_flatten a b hv⟩

private theorem evalBangL_succ_to_one {k : Nat} {P : List (Option Bool) → LLLTerm → Prop}
    {tags : List (Option Bool)} {t : LLLTerm} (h : EvalBangL (k + 1) P tags t) :
    EvalBangL 1 (EvalBangL k P) tags t := by
  intro tg' ρ' hρ'
  obtain ⟨v, hcv, hrv, hv⟩ := h tg' ρ' hρ'
  exact ⟨v, hcv, hrv, .base hv⟩

/-- `unwrapStoredPara A k` preserves semantic predicates from `§(!^k A)` to `§^{k + 1} A`. -/
theorem unwrapStoredPara_eval (A : LLLTy) (P : List (Option Bool) → LLLTerm → Prop) (hP : TagRenInv P) :
    ∀ (k : Nat) (t : LLLTerm), closedAt 0 t = true →
      EvalParaL 1 (fun _ u => closedAt 0 u = true ∧ EvalBangL k P [] u) [] t →
      EvalParaL (k + 1) P [] (.app (unwrapStoredPara A k) t)
  | 0, t, hct, ht => by
      have hc : occCount 0 (LLLTerm.var 0) ≤ 1 := by simp [occCount]
      have hb : ReducesTo (.app (unwrapStoredPara A 0) t) t := by
        simpa [unwrapStoredPara, substTop, subst] using reduces_single (.betaLolli (.para A) (.var 0) t hc)
      refine evalParaL_back hb ?_
      intro tg' ρ' hρ'
      obtain ⟨v, hcv, hrv, htv⟩ := ht tg' ρ' hρ'
      obtain ⟨u, hru, hcu, hu⟩ := tagWrap_elim htv
      exact ⟨v, hcv, hrv, .step hru hu⟩
  | k + 1, t, hct, ht => by
      let c1 := liftParaFun (.bang (bangIter k A)) (.para (bangIter k A))
        (coerceBangToPara (bangIter k A)) 1
      let u1 := liftParaFun (.para (bangIter k A)) (paraIter (k + 1) A) (unwrapStoredPara A k) 1
      have hcc1 : closedAt 0 c1 = true :=
        hasLLLType_closed_zero (liftParaFun_hasType (coerceBangToPara_hasType (bangIter k A)) 1)
      have hcu1 : closedAt 0 u1 = true :=
        hasLLLType_closed_zero (liftParaFun_hasType (unwrapStoredPara_hasType A k) 1)
      have hb : ReducesTo (.app (unwrapStoredPara A (k + 1)) t) (.app u1 (.app c1 t)) := by
        have hou : occCount 0 (liftParaFun (.para (bangIter k A)) (paraIter (k + 1) A)
            (unwrapStoredPara A k) 1) = 0 :=
          occCount_eq_zero_closed_local.1 u1 hcu1 (Nat.zero_le 0)
        have hoc : occCount 0 (liftParaFun (.bang (bangIter k A)) (.para (bangIter k A))
            (coerceBangToPara (bangIter k A)) 1) = 0 :=
          occCount_eq_zero_closed_local.1 c1 hcc1 (Nat.zero_le 0)
        have hs : substTop t (.app u1 (.app c1 (.var 0))) = .app u1 (.app c1 t) := by
          simp only [substTop, subst]; rw [subst_closed0 hcu1, subst_closed0 hcc1]
        rw [← hs]
        exact reduces_single (.betaLolli _ _ t (by simp only [occCount, hou, hoc]; exact Nat.le_refl 1))
      refine evalParaL_back hb ?_
      have hc1_eval : EvalParaL 1 (fun _ z => closedAt 0 z = true ∧
          EvalParaL 1 (fun _ u => closedAt 0 u = true ∧ EvalBangL k P [] u) [] z) [] (.app c1 t) := by
        refine liftParaFun_eval (coerceBangToPara_hasType (bangIter k A))
          (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_ 1 [] t hct ht
        intro tg u hcu hu
        obtain ⟨v, hrv, hcv, hv⟩ := tagWrap_elim hu
        have hcv_app : closedAt 0 (.app (coerceBangToPara (bangIter k A)) v) = true := by
          simp [closedAt, hasLLLType_closed_zero (coerceBangToPara_hasType (bangIter k A)), hcv]
        refine .step (reduces_appR hrv) (.base ⟨hcv_app, ?_⟩)
        have hce := coerceBangToPara_eval (A := bangIter k A) (P := EvalBangL k P)
          (evalBangL_tagRenInv k hP) (evalBangL_succ_to_one hv)
        intro tg'' ρ'' hρ''
        obtain ⟨vx, hcvx, hrx, hvx⟩ := hce tg'' ρ'' hρ''
        obtain ⟨vx', hrx', hvx'⟩ := tagWrap_elim hvx
        exact ⟨vx, hcvx, hrx, .base ⟨hcvx, evalBangL_back hrx' hvx'⟩⟩
      have hu1_eval : EvalParaL 1 (fun _ z => closedAt 0 z = true ∧ EvalParaL (k + 1) P [] z)
          [] (.app u1 (.app c1 t)) := by
        refine liftParaFun_eval (unwrapStoredPara_hasType A k)
          (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_ 1 []
          (.app c1 t) (by simp [closedAt, hcc1, hct]) hc1_eval
        intro tg u hcu hu
        obtain ⟨v, hrv, hcv, hv⟩ := tagWrap_elim hu
        have hcu_app : closedAt 0 (.app (unwrapStoredPara A k) v) = true := by
          simp [closedAt, hasLLLType_closed_zero (unwrapStoredPara_hasType A k), hcv]
        exact .step (reduces_appR hrv) (.base ⟨hcu_app,
          unwrapStoredPara_eval A P hP k v hcv hv⟩)
      have hflat := evalParaL_flatten 1 (k + 1) hu1_eval
      simpa [Nat.add_comm] using hflat

/-- Depth-raising coercion `raiseWordPara a k : §^a WordLLL ⊸ §^{a + k + 1} WordLLL`. -/
def raiseWordPara (a k : Nat) : LLLTerm :=
  .lam (paraIter a WordLLL)
    (.app (liftParaFun (.para (bangIter k WordLLL)) (paraIter (k + 1) WordLLL)
      (unwrapStoredPara WordLLL k) a)
      (.app (liftParaFun WordLLL (.para (bangIter k WordLLL)) (storeWord k) a) (.var 0)))

/-- `raiseWordPara a k` has closed type `§^a WordLLL ⊸ §^{a + k + 1} WordLLL`. -/
theorem raiseWordPara_hasType (a k : Nat) :
    HasLLLType [] (raiseWordPara a k) (.lolli (paraIter a WordLLL) (paraIter (a + (k + 1)) WordLLL)) := by
  refine .lolliI ?_
  have h1 := liftParaFun_hasType (storeWord_hasType k) a
  have h2 := liftParaFun_hasType (unwrapStoredPara_hasType WordLLL k) a
  have hres := hasLLLType_closed_app h2
    (hasLLLType_closed_app h1 (.var (Γ := [some (paraIter a WordLLL)]) (i := 0) rfl))
  rwa [paraIter_add] at hres

/-- Semantic preservation of `raiseWordPara a k` on `RepresentsWordPara`. -/
theorem raiseWordPara_spec (a k : Nat) {w : LLLWord} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsWordPara a w t) :
    RepresentsWordPara (a + (k + 1)) w (.app (raiseWordPara a k) t) := by
  let s1 := liftParaFun WordLLL (.para (bangIter k WordLLL)) (storeWord k) a
  let u1 := liftParaFun (.para (bangIter k WordLLL)) (paraIter (k + 1) WordLLL)
    (unwrapStoredPara WordLLL k) a
  have hcs1 : closedAt 0 s1 = true := hasLLLType_closed_zero (liftParaFun_hasType (storeWord_hasType k) a)
  have hcu1 : closedAt 0 u1 = true :=
    hasLLLType_closed_zero (liftParaFun_hasType (unwrapStoredPara_hasType WordLLL k) a)
  have hb : ReducesTo (.app (raiseWordPara a k) t) (.app u1 (.app s1 t)) := by
    have hou : occCount 0 (liftParaFun (.para (bangIter k WordLLL)) (paraIter (k + 1) WordLLL)
        (unwrapStoredPara WordLLL k) a) = 0 :=
      occCount_eq_zero_closed_local.1 u1 hcu1 (Nat.zero_le 0)
    have hos : occCount 0 (liftParaFun WordLLL (.para (bangIter k WordLLL)) (storeWord k) a) = 0 :=
      occCount_eq_zero_closed_local.1 s1 hcs1 (Nat.zero_le 0)
    have hs : substTop t (.app u1 (.app s1 (.var 0))) = .app u1 (.app s1 t) := by
      simp only [substTop, subst]; rw [subst_closed0 hcu1, subst_closed0 hcs1]
    rw [← hs]
    exact reduces_single (.betaLolli _ _ t (by simp only [occCount, hou, hos]; exact Nat.le_refl 1))
  refine representsWordPara_back hb ?_
  have hs_eval : EvalParaL a (fun _ u => closedAt 0 u = true ∧
      EvalParaL 1 (fun _ z => closedAt 0 z = true ∧
        EvalBangL k (fun _ y => closedAt 0 y = true ∧ RepresentsWordLLL w [] y) [] z) [] u)
      [] (.app s1 t) := by
    refine liftParaFun_eval (storeWord_hasType k)
      (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_ a [] t hct ht
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hvw⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (storeWord k) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (storeWord_hasType k), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp, storeWord_spec k hcv hvw⟩)
  have hu_eval : EvalParaL a (fun _ u => closedAt 0 u = true ∧
      EvalParaL (k + 1) (fun _ y => closedAt 0 y = true ∧ RepresentsWordLLL w [] y) [] u)
      [] (.app u1 (.app s1 t)) := by
    refine liftParaFun_eval (unwrapStoredPara_hasType WordLLL k)
      (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_
      a [] (.app s1 t) (by simp [closedAt, hcs1, hct]) hs_eval
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hv⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (unwrapStoredPara WordLLL k) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (unwrapStoredPara_hasType WordLLL k), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp,
      unwrapStoredPara_eval WordLLL _
        (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) k v hcv hv⟩)
  exact evalParaL_flatten a (k + 1) hu_eval

/-- Depth-raising coercion `raiseNatPara a k : §^a (NatLLL 1) ⊸ §^{a + k + 1} (NatLLL 1)`. -/
def raiseNatPara (a k : Nat) : LLLTerm :=
  .lam (paraIter a (NatLLL 1))
    (.app (liftParaFun (.para (bangIter k (NatLLL 1))) (paraIter (k + 1) (NatLLL 1))
      (unwrapStoredPara (NatLLL 1) k) a)
      (.app (liftParaFun (NatLLL 1) (.para (bangIter k (NatLLL 1))) (storeNat k) a) (.var 0)))

/-- `raiseNatPara a k` has closed type `§^a (NatLLL 1) ⊸ §^{a + k + 1} (NatLLL 1)`. -/
theorem raiseNatPara_hasType (a k : Nat) :
    HasLLLType [] (raiseNatPara a k) (.lolli (paraIter a (NatLLL 1)) (paraIter (a + (k + 1)) (NatLLL 1))) := by
  refine .lolliI ?_
  have h1 := liftParaFun_hasType (storeNat_hasType k) a
  have h2 := liftParaFun_hasType (unwrapStoredPara_hasType (NatLLL 1) k) a
  have hres := hasLLLType_closed_app h2
    (hasLLLType_closed_app h1 (.var (Γ := [some (paraIter a (NatLLL 1))]) (i := 0) rfl))
  rwa [paraIter_add] at hres

/-- Semantic preservation of `raiseNatPara a k` on `RepresentsNatPara`. -/
theorem raiseNatPara_spec (a k n : Nat) {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsNatPara a n t) :
    RepresentsNatPara (a + (k + 1)) n (.app (raiseNatPara a k) t) := by
  let s1 := liftParaFun (NatLLL 1) (.para (bangIter k (NatLLL 1))) (storeNat k) a
  let u1 := liftParaFun (.para (bangIter k (NatLLL 1))) (paraIter (k + 1) (NatLLL 1))
    (unwrapStoredPara (NatLLL 1) k) a
  have hcs1 : closedAt 0 s1 = true := hasLLLType_closed_zero (liftParaFun_hasType (storeNat_hasType k) a)
  have hcu1 : closedAt 0 u1 = true :=
    hasLLLType_closed_zero (liftParaFun_hasType (unwrapStoredPara_hasType (NatLLL 1) k) a)
  have hb : ReducesTo (.app (raiseNatPara a k) t) (.app u1 (.app s1 t)) := by
    have hou : occCount 0 (liftParaFun (.para (bangIter k (NatLLL 1))) (paraIter (k + 1) (NatLLL 1))
        (unwrapStoredPara (NatLLL 1) k) a) = 0 :=
      occCount_eq_zero_closed_local.1 u1 hcu1 (Nat.zero_le 0)
    have hos : occCount 0 (liftParaFun (NatLLL 1) (.para (bangIter k (NatLLL 1))) (storeNat k) a) = 0 :=
      occCount_eq_zero_closed_local.1 s1 hcs1 (Nat.zero_le 0)
    have hs : substTop t (.app u1 (.app s1 (.var 0))) = .app u1 (.app s1 t) := by
      simp only [substTop, subst]; rw [subst_closed0 hcu1, subst_closed0 hcs1]
    rw [← hs]
    exact reduces_single (.betaLolli _ _ t (by simp only [occCount, hou, hos]; exact Nat.le_refl 1))
  refine representsNatPara_back hb ?_
  have hs_eval : EvalParaL a (fun _ u => closedAt 0 u = true ∧
      EvalParaL 1 (fun _ z => closedAt 0 z = true ∧
        EvalBangL k (fun _ y => closedAt 0 y = true ∧ RepresentsNatLLL 1 n y) [] z) [] u)
      [] (.app s1 t) := by
    refine liftParaFun_eval (storeNat_hasType k)
      (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_ a [] t hct ht
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hvn⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (storeNat k) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (storeNat_hasType k), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp, storeNat_spec k n hcv hvn⟩)
  have hu_eval : EvalParaL a (fun _ u => closedAt 0 u = true ∧
      EvalParaL (k + 1) (fun _ y => closedAt 0 y = true ∧ RepresentsNatLLL 1 n y) [] u)
      [] (.app u1 (.app s1 t)) := by
    refine liftParaFun_eval (unwrapStoredPara_hasType (NatLLL 1) k)
      (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) ?_
      a [] (.app s1 t) (by simp [closedAt, hcs1, hct]) hs_eval
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hv⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (unwrapStoredPara (NatLLL 1) k) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (unwrapStoredPara_hasType (NatLLL 1) k), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp,
      unwrapStoredPara_eval (NatLLL 1) _
        (fun _ _ ρ' y _ ⟨hcy, hy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hy⟩) k v hcv hv⟩)
  exact evalParaL_flatten a (k + 1) hu_eval

/-! ## Section 4: Degree Squaring (`quadSuccNat`) and Closed Polynomial Clock (`polyClockLLL`) -/

/-- Step function `quadStep : !NatLLL 1 ⊗ §NatLLL 1 ⊸ !NatLLL 1 ⊗ §NatLLL 1` updating
`(x, acc) ↦ (x + 2, acc + x)` via `contractBang`, `lightProm1`, `coerceBangToPara`, and `liftParaFun2`. -/
def quadStep : LLLTerm :=
  let N1 := NatLLL 1
  let B := LLLTy.tensor (.bang N1) (.para N1)
  .lam B (.letPair (.var 0) (.contractBang (.var 0)
    (.pair
      (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
      (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3)))))

/-- `quadStep` has closed type `!NatLLL 1 ⊗ §NatLLL 1 ⊸ !NatLLL 1 ⊗ §NatLLL 1`. -/
theorem quadStep_hasType :
    HasLLLType [] quadStep
      (.lolli (.tensor (.bang (NatLLL 1)) (.para (NatLLL 1)))
              (.tensor (.bang (NatLLL 1)) (.para (NatLLL 1)))) := by
  let N1 := NatLLL 1
  refine .lolliI (.tensorE (.cons (.left _) .nil) (.var rfl) (.contract
    (Γ := [some (.bang N1), some (.para N1), none])
    (Γ₁ := [some (.bang N1), none, none])
    (Γ₂ := [none, some (.para N1), none])
    (.cons (.left (.bang N1)) (.cons (.right (.para N1)) (.cons .none .nil))) (.var rfl) ?_))
  have h1 : HasLLLType [some (.bang N1), none, none, none, none]
      (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0)))) (.bang N1) :=
    .lightProm1 (.var rfl) (hasLLLType_closed_app succNatLLL_hasType
      (hasLLLType_closed_app succNatLLL_hasType (.var rfl)))
  have h2 : HasLLLType [none, some (.bang N1), none, some (.para N1), none]
      (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3))
      (.para N1) := by
    have hcb : HasLLLType [none, some (.bang N1), none, none, none]
        (.app (coerceBangToPara N1) (.var 1)) (.para N1) :=
      hasLLLType_closed_app (coerceBangToPara_hasType N1) (.var rfl)
    exact hasLLLType_closed_app2 (liftParaFun2_hasType addNatLLL_hasType 1)
      (.cons .none (.cons (.left _) (.cons .none (.cons (.right _) (.cons .none .nil)))))
      hcb (.var rfl)
  exact .tensorI (.cons (.left _) (.cons (.right _) (.cons .none (.cons (.right _) (.cons .none .nil))))) h1 h2

/-- Projection `quadProj : §(!NatLLL 1 ⊗ §NatLLL 1) ⊸ §^2 (NatLLL 1)`. -/
def quadProj : LLLTerm :=
  let N1 := NatLLL 1
  let B := LLLTy.tensor (.bang N1) (.para N1)
  .lam (.para B) (.paraProm [.var 0] (.letPair (.var 0) (.weakenBang (.var 0) (.var 1))))

/-- `quadProj` has closed type `§(!NatLLL 1 ⊗ §NatLLL 1) ⊸ §^2 (NatLLL 1)`. -/
theorem quadProj_hasType :
    HasLLLType [] quadProj
      (.lolli (.para (.tensor (.bang (NatLLL 1)) (.para (NatLLL 1)))) (paraIter 2 (NatLLL 1))) := by
  let N1 := NatLLL 1
  refine .lolliI (.paraProm (Bs := [(false, .tensor (.bang N1) (.para N1))])
    (.cons (.cons (.left _) .nil) (.var rfl) .nil) ?_)
  exact .tensorE (.cons (.left _) .nil) (.var rfl)
    (.weaken (.cons (.left (.bang N1)) (.cons (.right (.para N1)) (.cons .none .nil)))
      (.var (i := 0) rfl) (.var (i := 1) rfl))

/-- Base tuple `(3, 1)` of type `!NatLLL 1 ⊗ §NatLLL 1`. -/
def quadBase : LLLTerm :=
  .pair (promoteClosed 1 (natConstLLL 3)) (.paraProm [] (natConstLLL 1))

/-- `quadBase` has closed type `!NatLLL 1 ⊗ §NatLLL 1`. -/
theorem quadBase_hasType :
    HasLLLType [] quadBase (.tensor (.bang (NatLLL 1)) (.para (NatLLL 1))) :=
  .tensorI .nil (promoteClosed_hasType 1 (natConstLLL_hasType 3))
    (.paraProm (Bs := []) .nil (natConstLLL_hasType 1))

/-- Quadratic successor `quadSuccNat : NatLLL 1 ⊸ §^2 (NatLLL 1)` sending `n ↦ (n + 1)^2`. -/
def quadSuccNat : LLLTerm :=
  let N1 := NatLLL 1
  let B := LLLTy.tensor (.bang N1) (.para N1)
  .lam N1 (.app quadProj (.paraProm [.app (.tApp (.var 0) B) (.lightProm none quadStep)]
    (.app (.var 0) quadBase)))

/-- `quadSuccNat` has closed type `NatLLL 1 ⊸ §^2 (NatLLL 1)`. -/
theorem quadSuccNat_hasType : HasLLLType [] quadSuccNat (.lolli (NatLLL 1) (paraIter 2 (NatLLL 1))) := by
  let N1 := NatLLL 1
  let B := LLLTy.tensor (.bang N1) (.para N1)
  let F := LLLTy.lolli B B
  refine .lolliI (hasLLLType_closed_app quadProj_hasType (.paraProm (Bs := [(false, F)]) ?_ ?_))
  · refine .cons (.cons (.left _) .nil) ?_ .nil
    have hn : HasLLLType [some N1] (.tApp (.var 0) B) (.lolli (.bang F) (.para F)) := by
      have h := HasLLLType.forallE (B := B) (.var (Γ := [some N1]) (i := 0) rfl)
      simpa [N1, NatLLL, paraIter, tySubstTop, tySubst, F] using h
    exact .lolliE (.cons (.left _) .nil) hn (.lightProm0 quadStep_hasType)
  · exact .lolliE (.cons (.left _) .nil) (.var (i := 0) rfl)
      (hasLLLType_closed_weaken quadBase_hasType)

/-- `quadSuccNat` computes `(n + 1) * (n + 1)` at `§^2 (NatLLL 1)`. -/
theorem quadSuccNat_spec (n : Nat) {tn : LLLTerm}
    (hct : closedAt 0 tn = true) (htn : RepresentsNatLLL 1 n tn) :
    RepresentsNatPara 2 ((n + 1) * (n + 1)) (.app quadSuccNat tn) := by
  let N1 := NatLLL 1
  let B := LLLTy.tensor (.bang N1) (.para N1)
  have hcqs : closedAt 0 quadStep = true := hasLLLType_closed_zero quadStep_hasType
  have hcqp : closedAt 0 quadProj = true := hasLLLType_closed_zero quadProj_hasType
  have hcqb : closedAt 0 quadBase = true := hasLLLType_closed_zero quadBase_hasType
  have hcl_addp : closedAt 0 (liftParaFun2 N1 N1 N1 addNatLLL 1) = true :=
    hasLLLType_closed_zero (liftParaFun2_hasType addNatLLL_hasType 1)
  have hcl_cb : closedAt 0 (coerceBangToPara N1) = true :=
    hasLLLType_closed_zero (coerceBangToPara_hasType N1)
  have hcl_succ : closedAt 0 succNatLLL = true := hasLLLType_closed_zero succNatLLL_hasType
  let P₀ : List (Option Bool) → LLLTerm → Prop := fun _ g => g = quadStep
  let Q : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i _ y => closedAt 0 y = true ∧ ∃ a b, closedAt 0 a = true ∧ closedAt 0 b = true ∧
      ReducesTo y (.pair a b) ∧
      EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (2 * i + 3) u) [] a ∧
      RepresentsNatPara 1 ((i + 1) * (i + 1)) b
  have hP₀ : TagRenInv P₀ := fun _ _ ρ' g _ hg => by simp [P₀, hg, rename_closed0 hcqs ρ']
  have hQ : ∀ i, TagRenInv (Q i) := fun _ _ _ ρ' y _ ⟨hcy, rest⟩ => by
    rw [rename_closed0 hcy ρ']; exact ⟨hcy, rest⟩
  have hstep_q : ∀ (i : Nat) (tg : List (Option Bool)) (g y : LLLTerm),
      P₀ tg g → TagWrap tg y (Q i) → TagWrap tg (.app g y) (Q (i + 1)) := by
    intro i tg g y hg hy
    rw [hg]
    obtain ⟨vy, hrvy, hcvy, a, b, hca, hcb, hry, ha, hb⟩ := tagWrap_elim hy
    have ha_ev : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (2 * i + 3) u)
        [] a := ha
    obtain ⟨va, hcva, hra, hva⟩ := ha_ev [] (fun k => k) (fun _ => rfl)
    obtain ⟨va', hrva', hcva', hva'⟩ := tagWrap_elim hva
    have hra' : ReducesTo a (.lightProm none va) := by
      simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hra
    have hb1 : ReducesTo (.app quadStep (.pair (.lightProm none va) b))
        (.letPair (.pair (.lightProm none va) b) (.contractBang (.var 0)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3))))) := by
      have ho_sub : substTop (.pair (.lightProm none va) b)
          (.letPair (.var 0) (.contractBang (.var 0)
            (.pair
              (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
              (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3))))) =
          (.letPair (.pair (.lightProm none va) b) (.contractBang (.var 0)
            (.pair
              (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
              (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3))))) := by
        simp [substTop, subst, substOpt, liftSubst, rename, subst_closed0 hcl_addp, subst_closed0 hcl_cb]
      rw [← ho_sub]
      exact reduces_single (.betaLolli B _ _ (by
        simp only [occCount, occCountOpt]
        rw [occCount_eq_zero_closed_local.1 _ hcl_addp (Nat.zero_le 4),
            occCount_eq_zero_closed_local.1 _ hcl_cb (Nat.zero_le 4)]
        simp))
    have hb2 : ReducesTo (.letPair (.pair (.lightProm none va) b) (.contractBang (.var 0)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3)))))
        (.contractBang (.lightProm none va)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) b))) := by
      have hs2 : substPair (.lightProm none va) b (.contractBang (.var 0)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) (.var 3)))) =
          (.contractBang (.lightProm none va)
            (.pair
              (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
              (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) b))) := by
        simp [substPair, subst, substOpt, liftSubst, rename_closed0 hcb, subst_closed0 hcl_addp, subst_closed0 hcl_cb]
      rw [← hs2]
      exact reduces_single (.betaTensor _ _ _
        (by
          simp only [occCount, occCountOpt]
          rw [occCount_eq_zero_closed_local.1 _ hcl_addp (Nat.zero_le 2),
              occCount_eq_zero_closed_local.1 _ hcl_cb (Nat.zero_le 2)]
          simp)
        (by
          simp only [occCount, occCountOpt]
          rw [occCount_eq_zero_closed_local.1 _ hcl_addp (Nat.zero_le 3),
              occCount_eq_zero_closed_local.1 _ hcl_cb (Nat.zero_le 3)]
          simp))
    have hcl_pva : closedAt 0 (.lightProm none va) = true := rfl
    have hb3 : ReducesTo (.contractBang (.lightProm none va)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) b)))
        (.pair
          (.lightProm (some (.lightProm none va)) (.app succNatLLL (.app succNatLLL (.var 0))))
          (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.lightProm none va))) b)) := by
      have hs3 : substPair (.lightProm none va) (.lightProm none va)
          (.pair
            (.lightProm (some (.var 0)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.var 1))) b)) =
          (.pair
            (.lightProm (some (.lightProm none va)) (.app succNatLLL (.app succNatLLL (.var 0))))
            (.app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.lightProm none va))) b)) := by
        simp [substPair, subst, substOpt, subst_closed0 hcl_addp, subst_closed0 hcl_cb, subst_closed0 hcb]
      rw [← hs3]
      exact reduces_single (.betaContract0 va _
        (by simp [occCount, occCountOpt,
          occCount_eq_zero_closed_local.1 _ hcl_addp (Nat.zero_le 0),
          occCount_eq_zero_closed_local.1 _ hcl_cb (Nat.zero_le 0),
          occCount_eq_zero_closed_local.1 _ hcb (Nat.zero_le 0)])
        (by
          simp only [occCount, occCountOpt]
          rw [occCount_eq_zero_closed_local.1 _ hcl_addp (Nat.zero_le 1),
              occCount_eq_zero_closed_local.1 _ hcl_cb (Nat.zero_le 1),
              occCount_eq_zero_closed_local.1 _ hcb (Nat.zero_le 1)]
          simp)
        hcva)
    have hstep_fst : ReducesTo
        (.lightProm (some (.lightProm none va)) (.app succNatLLL (.app succNatLLL (.var 0))))
        (.lightProm none (.app succNatLLL (.app succNatLLL va))) := by
      have hs4 : substTop va (.app succNatLLL (.app succNatLLL (.var 0))) =
          .app succNatLLL (.app succNatLLL va) := by
        simp [substTop, subst, subst_closed0 hcl_succ]
      rw [← hs4]
      exact reduces_single (.betaLightLight0 va _
        (by simp [occCount, occCount_eq_zero_closed_local.1 _ hcl_succ (Nat.zero_le 0)])
        (by simp [closedAt, closedAt_mono_local.1 _ (Nat.zero_le 1) hcl_succ]) hcva)
    let a' : LLLTerm := .lightProm none (.app succNatLLL (.app succNatLLL va'))
    let b' : LLLTerm :=
      .app (.app (liftParaFun2 N1 N1 N1 addNatLLL 1) (.app (coerceBangToPara N1) (.lightProm none va))) b
    have hca' : closedAt 0 a' = true := rfl
    have hcb' : closedAt 0 b' = true := by simp [b', closedAt, closedAtOpt, hcl_addp, hcl_cb, hcb]
    have hcl_app_vy : closedAt 0 (.app quadStep vy) = true := by simp [closedAt, hcqs, hcvy]
    have hred_vy : ReducesTo (.app quadStep vy) (.pair a' b') :=
      reduces_trans (reduces_appR hry)
        (reduces_trans (reduces_appR (reduces_pair hra' (reduces_refl b)))
          (reduces_trans hb1 (reduces_trans hb2 (reduces_trans hb3
            (reduces_pair
              (reduces_trans hstep_fst
                (reduces_cong (.lightProm none) .stepLightPromBody
                  (reduces_appR (reduces_appR hrva'))))
              (reduces_refl b'))))))
    have ha'_spec : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (2 * (i + 1) + 3) u)
        [] a' := by
      intro tg'' ρ'' _
      have h213 : 2 * (i + 1) + 3 = (2 * i + 3) + 1 + 1 := by
        calc 2 * (i + 1) + 3 = 2 * i + 2 + 3 := by rw [Nat.mul_add, Nat.mul_one]
          _ = (2 * i + 3) + 1 + 1 := by simp only [Nat.add_assoc]
      have hss : RepresentsNatLLL 1 (2 * (i + 1) + 3) (.app succNatLLL (.app succNatLLL va')) := by
        rw [h213]
        exact succNatLLL_spec (by simp [closedAt, hcl_succ, hcva']) (succNatLLL_spec hcva' hva')
      refine ⟨.app succNatLLL (.app succNatLLL va'), by simp [closedAt, hcl_succ, hcva'], ?_, ?_⟩
      · rw [rename_closed0 hca' ρ'']; exact reduces_refl _
      · exact .base ⟨by simp [closedAt, hcl_succ, hcva'], hss⟩
    have hb'_spec : RepresentsNatPara 1 ((i + 1 + 1) * (i + 1 + 1)) b' := by
      have harg1 : RepresentsNatPara 1 (2 * i + 3) (.app (coerceBangToPara N1) (.lightProm none va)) := by
        refine coerceBangToPara_eval
          (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩) ?_
        intro tg'' ρ'' _
        refine ⟨va, hcva, ?_, hva⟩
        rw [rename_closed0 hcl_pva ρ'']; exact reduces_refl _
      have hsum : (2 * i + 3) + (i + 1) * (i + 1) = (i + 1 + 1) * (i + 1 + 1) := by
        simp only [Nat.two_mul, show (3 : Nat) = 1 + 1 + 1 from rfl,
          Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.add_assoc]
        ac_rfl
      rw [← hsum]
      refine liftParaFun2_eval addNatLLL_hasType
        (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩)
        (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩) ?_ 1 []
        (.app (coerceBangToPara N1) (.lightProm none va)) b
        (by simp [closedAt, closedAtOpt, hcl_cb]) hcb harg1 hb
      intro tg'' t₁ t₂ hct₁ hct₂ ht₁ ht₂
      obtain ⟨u₁, hru₁, hcu₁, hnu₁⟩ := tagWrap_elim ht₁
      obtain ⟨u₂, hru₂, hcu₂, hnu₂⟩ := tagWrap_elim ht₂
      have hcadd : closedAt 0 addNatLLL = true := hasLLLType_closed_zero addNatLLL_hasType
      exact .step (reduces_app (reduces_appR hru₁) hru₂)
        (.base ⟨by simp [closedAt, hcadd, hcu₁, hcu₂], addNatLLL_spec hcu₁ hcu₂ hnu₁ hnu₂⟩)
    exact .step (reduces_appR hrvy)
      (.base ⟨hcl_app_vy, a', b', hca', hcb', hred_vy, ha'_spec, hb'_spec⟩)
  have hev0 : EvalBangL 1 P₀ [] (.lightProm none quadStep) := by
    intro tg'' ρ'' _
    refine ⟨quadStep, hcqs, ?_, .base rfl⟩
    rw [rename_closed0 (by simp [closedAt, closedAtOpt]) ρ'']
    exact reduces_refl _
  have hev_tn := htn LLLTy.tvar B P₀ Q hP₀ hQ hstep_q [] (.lightProm none quadStep) hev0
  have htn_id : tySubstTerm LLLTy.tvar tn = tn := tySubstTerm_id_all.1 tn
  rw [htn_id] at hev_tn
  obtain ⟨vf, hcvf, hrvf, hvfb⟩ := hev_tn [] (fun k => k) (fun _ => rfl)
  have hrvf' : ReducesTo (.app (.tApp tn B) (.lightProm none quadStep)) (.paraProm [] vf) := by
    simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hrvf
  obtain ⟨vf', hrvf_fn, hvf_fn⟩ := tagWrap_elim hvfb
  have hbase_ok : TagWrap [] quadBase (Q 0) := by
    have ha0 : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsNatLLL 1 (2 * 0 + 3) u)
        [] (promoteClosed 1 (natConstLLL 3)) :=
      evalBangL_promoteClosed 1 (hasLLLType_closed_zero (natConstLLL_hasType 3))
        ⟨hasLLLType_closed_zero (natConstLLL_hasType 3), natConstLLL_spec 3⟩
    have hb0 : RepresentsNatPara 1 ((0 + 1) * (0 + 1)) (.paraProm [] (natConstLLL 1)) := by
      intro tg'' ρ'' _
      refine ⟨natConstLLL 1, hasLLLType_closed_zero (natConstLLL_hasType 1), ?_,
        .base ⟨hasLLLType_closed_zero (natConstLLL_hasType 1), natConstLLL_spec 1⟩⟩
      rw [rename_closed0 (by simp [closedAt, closedAtList]) ρ'']
      exact reduces_refl _
    exact .base ⟨hcqb, promoteClosed 1 (natConstLLL 3), .paraProm [] (natConstLLL 1),
      rfl, by simp [closedAt, closedAtList], reduces_refl _, ha0, hb0⟩
  have hbase_eval := hvf_fn [] (fun k => k) quadBase (fun _ => rfl) hbase_ok
  have hbase_eval' : TagWrap [] (.app vf' quadBase) (Q n) := by
    simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hbase_eval
  obtain ⟨vres, hr_vres, _, a, b, hca, hcb, hrv_res, ha_res, hb_res⟩ := tagWrap_elim hbase_eval'
  obtain ⟨va_res, _, hra_res, _⟩ := ha_res [] (fun k => k) (fun _ => rfl)
  have hra_res' : ReducesTo a (.lightProm none va_res) := by
    simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hra_res
  have hproj_red : ReducesTo (.app quadProj (.paraProm [] (.pair a b))) (.paraProm [] b) := by
    have hb_p1 : ReducesTo (.app quadProj (.paraProm [] (.pair a b)))
        (.paraProm [.paraProm [] (.pair a b)] (.letPair (.var 0) (.weakenBang (.var 0) (.var 1)))) :=
      reduces_single (.betaLolli (.para B) (.paraProm [.var 0] (.letPair (.var 0) (.weakenBang (.var 0) (.var 1))))
        (.paraProm [] (.pair a b)) (by simp [occCount, occCountList]))
    have hb_p2 : ReducesTo
        (.paraProm [.paraProm [] (.pair a b)] (.letPair (.var 0) (.weakenBang (.var 0) (.var 1))))
        (.paraProm [] (.letPair (.pair a b) (.weakenBang (.var 0) (.var 1)))) := by
      have hp := reduces_paraProm_peel_para0 (vs := []) (b₀ := .pair a b)
        (b := .letPair (.var 0) (.weakenBang (.var 0) (.var 1)))
        (by simp [closedAt, hca, hcb]) (by simp [occCount])
      simpa [substTop, subst, liftSubst] using hp
    have hba0 : ReducesTo (.letPair (.pair a b) (.weakenBang (.var 0) (.var 1))) (.weakenBang a b) := by
      have hs3 : substPair a b (.weakenBang (.var 0) (.var 1)) = .weakenBang a b := by
        simp [substPair, subst]
      rw [← hs3]
      exact reduces_single (.betaTensor a b (.weakenBang (.var 0) (.var 1)) (by simp [occCount]) (by simp [occCount]))
    have hwk1 : ReducesTo (.weakenBang a b) (.weakenBang (.lightProm none va_res) b) :=
      reduces_cong (·.weakenBang b) .stepWeakenScrut hra_res'
    have hwk2 : ReducesTo (.weakenBang (.lightProm none va_res) b) b :=
      reduces_single (.betaWeaken0 va_res b)
    exact reduces_trans hb_p1 (reduces_trans hb_p2
      (reduces_paraPromBody (reduces_trans hba0 (reduces_trans hwk1 hwk2))))
  have hqc : closedAt 0 quadSuccNat = true := hasLLLType_closed_zero quadSuccNat_hasType
  have hoc_qp : occCount 0 quadProj = 0 := occCount_eq_zero_closed_local.1 quadProj hcqp (Nat.zero_le 0)
  have hb_top : ReducesTo (.app quadSuccNat tn)
      (.app quadProj (.paraProm [.app (.tApp tn B) (.lightProm none quadStep)] (.app (.var 0) quadBase))) := by
    have hs_top : substTop tn (.app quadProj
        (.paraProm [.app (.tApp (.var 0) B) (.lightProm none quadStep)] (.app (.var 0) quadBase))) =
        .app quadProj (.paraProm [.app (.tApp tn B) (.lightProm none quadStep)] (.app (.var 0) quadBase)) := by
      simp only [substTop, subst, substList, substOpt]
      rw [subst_closed0 hcqp]
    rw [← hs_top]
    exact reduces_single (.betaLolli N1 _ tn (by
      simp only [occCount, occCountList, occCountOpt, hoc_qp]; exact Nat.le_refl 1))
  have hpeel_top : ReducesTo (.paraProm [.paraProm [] vf] (.app (.var 0) quadBase))
      (.paraProm [] (.app vf quadBase)) := by
    have hoc_qb : occCount 0 quadBase = 0 := occCount_eq_zero_closed_local.1 quadBase hcqb (Nat.zero_le 0)
    have hp := reduces_paraProm_peel_para0 (b := .app (.var 0) quadBase) (vs := [])
      hcvf (by simp only [occCount, hoc_qb]; exact Nat.le_refl 1)
    have hsp : substTop vf (.app (.var 0) quadBase) = .app vf quadBase := by
      simp only [substTop, subst]; rw [subst_closed0 hcqb]
    rwa [hsp] at hp
  have hred_all : ReducesTo (.app quadSuccNat tn) (.paraProm [] b) :=
    reduces_trans hb_top (reduces_trans (reduces_appR
      (reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrvf')
        (reduces_trans hpeel_top (reduces_paraPromBody
          (reduces_trans (reduces_appL hrvf_fn) (reduces_trans hr_vres hrv_res)))))) hproj_red)
  intro tg' ρ' _
  refine ⟨b, hcb, ?_, hb_res⟩
  rw [rename_closed0 (by simp [closedAt, hqc, hct]) ρ']
  exact hred_all

/-- Scalar multiplication `mulConstNatLLL c : NatLLL 1 ⊸ §(NatLLL 1)` sending `n ↦ c * n`. -/
def mulConstNatLLL (c : Nat) : LLLTerm :=
  .lam (NatLLL 1) (.paraProm [.app (.tApp (.var 0) (NatLLL 1)) (.lightProm none (addConstNatLLL c))]
    (.app (.var 0) (natConstLLL 0)))

/-- `mulConstNatLLL c` has closed type `NatLLL 1 ⊸ §(NatLLL 1)`. -/
theorem mulConstNatLLL_hasType (c : Nat) :
    HasLLLType [] (mulConstNatLLL c) (.lolli (NatLLL 1) (.para (NatLLL 1))) := by
  let N1 := NatLLL 1
  let F := LLLTy.lolli N1 N1
  refine .lolliI (.paraProm (Bs := [(false, F)]) ?_ ?_)
  · refine .cons (.cons (.left _) .nil) ?_ .nil
    have hn : HasLLLType [some N1] (.tApp (.var 0) N1) (.lolli (.bang F) (.para F)) := by
      have h := HasLLLType.forallE (B := N1) (.var (Γ := [some N1]) (i := 0) rfl)
      simpa [N1, NatLLL, paraIter, tySubstTop, tySubst, F] using h
    exact .lolliE (.cons (.left _) .nil) hn (.lightProm0 (addConstNatLLL_hasType c))
  · exact .lolliE (.cons (.left _) .nil) (.var (i := 0) rfl)
      (hasLLLType_closed_weaken (natConstLLL_hasType 0))

/-- `mulConstNatLLL c` computes `c * n` at `§(NatLLL 1)`. -/
theorem mulConstNatLLL_spec (c n : Nat) {tn : LLLTerm}
    (hct : closedAt 0 tn = true) (htn : RepresentsNatLLL 1 n tn) :
    RepresentsNatPara 1 (c * n) (.app (mulConstNatLLL c) tn) := by
  let N1 := NatLLL 1
  have hca : closedAt 0 (addConstNatLLL c) = true := hasLLLType_closed_zero (addConstNatLLL_hasType c)
  have hc0 : closedAt 0 (natConstLLL 0) = true := hasLLLType_closed_zero (natConstLLL_hasType 0)
  let P₀ : List (Option Bool) → LLLTerm → Prop := fun _ g => g = addConstNatLLL c
  let Q : Nat → List (Option Bool) → LLLTerm → Prop :=
    fun i _ y => closedAt 0 y = true ∧ RepresentsNatLLL 1 (c * i) y
  have hP₀ : TagRenInv P₀ := fun _ _ ρ' g _ hg => by simp [P₀, hg, rename_closed0 hca ρ']
  have hQ : ∀ i, TagRenInv (Q i) := fun _ _ _ ρ' y _ ⟨hcy, hny⟩ => by
    rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩
  have hstep_m : ∀ (i : Nat) (tg : List (Option Bool)) (g y : LLLTerm),
      P₀ tg g → TagWrap tg y (Q i) → TagWrap tg (.app g y) (Q (i + 1)) := by
    intro i tg g y hg hy
    rw [hg]
    obtain ⟨vy, hrvy, hcvy, hny⟩ := tagWrap_elim hy
    refine .step (reduces_appR hrvy) (.base ⟨by simp [closedAt, hca, hcvy], ?_⟩)
    rw [show c * (i + 1) = c * i + c by rw [Nat.mul_add, Nat.mul_one]]
    exact addConstNatLLL_spec c hcvy hny
  have hev0 : EvalBangL 1 P₀ [] (.lightProm none (addConstNatLLL c)) := by
    intro tg'' ρ'' _
    refine ⟨addConstNatLLL c, hca, ?_, .base rfl⟩
    rw [rename_closed0 (by simp [closedAt, closedAtOpt]) ρ'']; exact reduces_refl _
  have hev_tn := htn LLLTy.tvar N1 P₀ Q hP₀ hQ hstep_m [] (.lightProm none (addConstNatLLL c)) hev0
  have htn_id : tySubstTerm LLLTy.tvar tn = tn := tySubstTerm_id_all.1 tn
  rw [htn_id] at hev_tn
  obtain ⟨vf, hcvf, hrvf, hvfb⟩ := hev_tn [] (fun k => k) (fun _ => rfl)
  have hrvf' : ReducesTo (.app (.tApp tn N1) (.lightProm none (addConstNatLLL c))) (.paraProm [] vf) := by
    simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hrvf
  obtain ⟨vf', hrvf_fn, hvf_fn⟩ := tagWrap_elim hvfb
  have hbase_eval := hvf_fn [] (fun k => k) (natConstLLL 0) (fun _ => rfl)
    (.base ⟨hc0, by rw [Nat.mul_zero]; exact natConstLLL_spec 0⟩)
  have hbase_eval' : TagWrap [] (.app vf' (natConstLLL 0)) (Q n) := by
    simpa [show (fun k : Nat => k) = id from rfl, rename_id_all.1] using hbase_eval
  obtain ⟨vres, hr_vres, hcvres, hvres⟩ := tagWrap_elim hbase_eval'
  have hoc_c0 : occCount 0 (natConstLLL 0) = 0 :=
    occCount_eq_zero_closed_local.1 (natConstLLL 0) hc0 (Nat.zero_le 0)
  have hb1 : ReducesTo (.app (mulConstNatLLL c) tn)
      (.paraProm [.app (.tApp tn N1) (.lightProm none (addConstNatLLL c))] (.app (.var 0) (natConstLLL 0))) := by
    have hs : substTop tn (.paraProm [.app (.tApp (.var 0) N1) (.lightProm none (addConstNatLLL c))]
        (.app (.var 0) (natConstLLL 0))) =
        .paraProm [.app (.tApp tn N1) (.lightProm none (addConstNatLLL c))]
          (.app (.var 0) (natConstLLL 0)) := rfl
    rw [← hs]
    exact reduces_single (.betaLolli N1 _ tn (by
      simp only [occCount, occCountList, occCountOpt]; exact Nat.le_refl 1))
  have hpeel : ReducesTo (.paraProm [.paraProm [] vf] (.app (.var 0) (natConstLLL 0)))
      (.paraProm [] (.app vf (natConstLLL 0))) := by
    have hp := reduces_paraProm_peel_para0 (b := .app (.var 0) (natConstLLL 0)) (vs := [])
      hcvf (by simp only [occCount, hoc_c0]; exact Nat.le_refl 1)
    have hsp : substTop vf (.app (.var 0) (natConstLLL 0)) = .app vf (natConstLLL 0) := by
      simp only [substTop, subst]; rw [subst_closed0 hc0]
    rwa [hsp] at hp
  have hred_all : ReducesTo (.app (mulConstNatLLL c) tn) (.paraProm [] (.app vf (natConstLLL 0))) :=
    reduces_trans hb1 (reduces_trans (reduces_paraPromHead (vs₁ := []) (vs₂ := []) hrvf') hpeel)
  intro tg' ρ' _
  refine ⟨.app vf (natConstLLL 0), by simp [closedAt, hcvf, hc0], ?_,
    .step (reduces_appL hrvf_fn) (.step hr_vres (.base ⟨hcvres, hvres⟩))⟩
  rw [rename_closed0 (by simp [closedAt, hasLLLType_closed_zero (mulConstNatLLL_hasType c), hct]) ρ']
  exact hred_all

/-- Iterated quadratic growth function `pow2iter d x` (`0 ↦ x`, `d + 1 ↦ (pow2iter d x + 1)^2`),
satisfying `x ^ d ≤ pow2iter d x` for all `x ≥ 1`. -/
def pow2iter : Nat → Nat → Nat
  | 0, x => x
  | d + 1, x => (pow2iter d x + 1) * (pow2iter d x + 1)

/-- Monotonicity lower bound `x ≤ pow2iter d x`. -/
theorem id_le_pow2iter (d x : Nat) : x ≤ pow2iter d x := by
  induction d with
  | zero => exact Nat.le_refl x
  | succ k ih =>
      have h1 : x ≤ pow2iter k x + 1 := Nat.le_trans ih (Nat.le_succ _)
      have hpos : 1 ≤ pow2iter k x + 1 := Nat.succ_le_succ (Nat.zero_le _)
      exact Nat.le_trans h1 (Nat.le_mul_of_pos_right _ hpos)

/-- Polynomial dominance `x ^ d ≤ pow2iter d x` whenever `1 ≤ x`. -/
theorem pow_le_pow2iter (d x : Nat) (hx : 1 ≤ x) : x ^ d ≤ pow2iter d x := by
  induction d with
  | zero => simpa [pow2iter] using hx
  | succ k ih =>
      have hle : x ≤ pow2iter k x + 1 := Nat.le_trans (id_le_pow2iter k x) (Nat.le_succ _)
      have hkl : x ^ k ≤ pow2iter k x + 1 := Nat.le_trans ih (Nat.le_succ _)
      rw [Nat.pow_succ]
      exact Nat.mul_le_mul hkl hle

/-- Iterated quadratic-degree chain `polyClockChain d : NatLLL 1 ⊸ §^{2d} (NatLLL 1)`. -/
def polyClockChain : Nat → LLLTerm
  | 0 => .lam (NatLLL 1) (.var 0)
  | d + 1 =>
      .lam (NatLLL 1) (.app (liftParaFun (NatLLL 1) (paraIter 2 (NatLLL 1)) quadSuccNat (2 * d))
        (.app (polyClockChain d) (.var 0)))

/-- `polyClockChain d` has closed type `NatLLL 1 ⊸ §^{2d} (NatLLL 1)`. -/
theorem polyClockChain_hasType :
    ∀ d : Nat, HasLLLType [] (polyClockChain d) (.lolli (NatLLL 1) (paraIter (2 * d) (NatLLL 1)))
  | 0 => .lolliI (.var (i := 0) rfl)
  | d + 1 => by
      refine .lolliI ?_
      have hq := liftParaFun_hasType quadSuccNat_hasType (2 * d)
      have h1 := hasLLLType_closed_app (polyClockChain_hasType d) (.var (Γ := [some (NatLLL 1)]) (i := 0) rfl)
      have h2 := hasLLLType_closed_app hq h1
      rw [paraIter_add, show 2 * d + 2 = 2 * (d + 1) by rfl] at h2
      exact h2

/-- `polyClockChain d` computes `pow2iter d n` at `§^{2d} (NatLLL 1)`. -/
theorem polyClockChain_spec :
    ∀ (d n : Nat) {tn : LLLTerm}, closedAt 0 tn = true → RepresentsNatLLL 1 n tn →
      RepresentsNatPara (2 * d) (pow2iter d n) (.app (polyClockChain d) tn)
  | 0, n, tn, hct, htn => by
      have hb : ReducesTo (.app (polyClockChain 0) tn) tn := by
        simpa [polyClockChain, substTop, subst] using
          reduces_single (.betaLolli (NatLLL 1) (.var 0) tn (by simp [occCount]))
      exact representsNatPara_back hb (.base ⟨hct, htn⟩)
  | d + 1, n, tn, hct, htn => by
      let q2d := liftParaFun (NatLLL 1) (paraIter 2 (NatLLL 1)) quadSuccNat (2 * d)
      have hcq : closedAt 0 q2d = true :=
        hasLLLType_closed_zero (liftParaFun_hasType quadSuccNat_hasType (2 * d))
      have hcp : closedAt 0 (polyClockChain d) = true :=
        hasLLLType_closed_zero (polyClockChain_hasType d)
      have hb : ReducesTo (.app (polyClockChain (d + 1)) tn) (.app q2d (.app (polyClockChain d) tn)) := by
        have hs : substTop tn (.app q2d (.app (polyClockChain d) (.var 0))) =
            .app q2d (.app (polyClockChain d) tn) := by
          simp only [substTop, subst]
          rw [subst_closed0 hcq, subst_closed0 hcp]
        rw [← hs]
        have hoc_q : occCount 0 (liftParaFun (NatLLL 1) (paraIter 2 (NatLLL 1)) quadSuccNat (2 * d)) = 0 :=
          occCount_eq_zero_closed_local.1 q2d hcq (Nat.zero_le 0)
        have hoc_p : occCount 0 (polyClockChain d) = 0 :=
          occCount_eq_zero_closed_local.1 (polyClockChain d) hcp (Nat.zero_le 0)
        exact reduces_single (.betaLolli (NatLLL 1) _ tn (by simp [occCount, hoc_q, hoc_p]))
      refine representsNatPara_back hb ?_
      have ih := polyClockChain_spec d n hct htn
      have hlift : EvalParaL (2 * d) (fun _ u => closedAt 0 u = true ∧
          RepresentsNatPara 2 (pow2iter (d + 1) n) u) [] (.app q2d (.app (polyClockChain d) tn)) := by
        refine liftParaFun_eval quadSuccNat_hasType
          (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩) ?_ (2 * d) []
          (.app (polyClockChain d) tn) (by simp [closedAt, hcp, hct]) ih
        intro tg u hcu hu
        obtain ⟨v, hrv, hcv, hvn⟩ := tagWrap_elim hu
        have hcapp : closedAt 0 (.app quadSuccNat v) = true := by
          simp [closedAt, hasLLLType_closed_zero quadSuccNat_hasType, hcv]
        exact .step (reduces_appR hrv) (.base ⟨hcapp, quadSuccNat_spec (pow2iter d n) hcv hvn⟩)
      exact evalParaL_flatten (2 * d) 2 hlift

/-- Closed base polynomial clock `polyClockBase c d : WordLLL ⊸ §^{2d + 1} (NatLLL 1)`. -/
def polyClockBase (c d : Nat) : LLLTerm :=
  .lam WordLLL
    (.app (liftParaFun (NatLLL 1) (.para (NatLLL 1)) (mulConstNatLLL c) (2 * d))
      (.app (polyClockChain d) (.app wordLenPlusOneLLL (.var 0))))

/-- `polyClockBase c d` has closed type `WordLLL ⊸ §^{2d + 1} (NatLLL 1)`. -/
theorem polyClockBase_hasType (c d : Nat) :
    HasLLLType [] (polyClockBase c d) (.lolli WordLLL (paraIter (2 * d + 1) (NatLLL 1))) := by
  refine .lolliI ?_
  have hw := hasLLLType_closed_app wordLenPlusOneLLL_hasType (.var (Γ := [some WordLLL]) (i := 0) rfl)
  have hc := hasLLLType_closed_app (polyClockChain_hasType d) hw
  have hm := hasLLLType_closed_app (liftParaFun_hasType (mulConstNatLLL_hasType c) (2 * d)) hc
  change HasLLLType [some WordLLL] _ (paraIter (2 * d) (paraIter 1 (NatLLL 1))) at hm
  rw [paraIter_add] at hm
  exact hm

/-- `polyClockBase c d` computes `c * pow2iter d (w.length + 1)` at `§^{2d + 1} (NatLLL 1)`. -/
theorem polyClockBase_spec (c d : Nat) {w : LLLWord} {tw : LLLTerm}
    (hct : closedAt 0 tw = true) (htw : RepresentsWordLLL w [] tw) :
    RepresentsNatPara (2 * d + 1) (c * pow2iter d (w.length + 1)) (.app (polyClockBase c d) tw) := by
  let mc := liftParaFun (NatLLL 1) (.para (NatLLL 1)) (mulConstNatLLL c) (2 * d)
  have hcmc : closedAt 0 mc = true :=
    hasLLLType_closed_zero (liftParaFun_hasType (mulConstNatLLL_hasType c) (2 * d))
  have hcpc : closedAt 0 (polyClockChain d) = true := hasLLLType_closed_zero (polyClockChain_hasType d)
  have hcw1 : closedAt 0 wordLenPlusOneLLL = true := hasLLLType_closed_zero wordLenPlusOneLLL_hasType
  have hb : ReducesTo (.app (polyClockBase c d) tw)
      (.app mc (.app (polyClockChain d) (.app wordLenPlusOneLLL tw))) := by
    have hs : substTop tw (.app mc (.app (polyClockChain d) (.app wordLenPlusOneLLL (.var 0)))) =
        .app mc (.app (polyClockChain d) (.app wordLenPlusOneLLL tw)) := by
      simp only [substTop, subst]
      rw [subst_closed0 hcmc, subst_closed0 hcpc, subst_closed0 hcw1]
    rw [← hs]
    have hoc_mc : occCount 0 (liftParaFun (NatLLL 1) (.para (NatLLL 1)) (mulConstNatLLL c) (2 * d)) = 0 :=
      occCount_eq_zero_closed_local.1 mc hcmc (Nat.zero_le 0)
    have hoc_pc : occCount 0 (polyClockChain d) = 0 :=
      occCount_eq_zero_closed_local.1 (polyClockChain d) hcpc (Nat.zero_le 0)
    have hoc_w1 : occCount 0 wordLenPlusOneLLL = 0 :=
      occCount_eq_zero_closed_local.1 wordLenPlusOneLLL hcw1 (Nat.zero_le 0)
    exact reduces_single (.betaLolli WordLLL _ tw (by simp [occCount, hoc_mc, hoc_pc, hoc_w1]))
  refine representsNatPara_back hb ?_
  have hw1 := wordLenPlusOneLLL_spec hct htw
  have hc1 := polyClockChain_spec d (w.length + 1) (by simp [closedAt, hcw1, hct]) hw1
  have hm_eval : EvalParaL (2 * d) (fun _ u => closedAt 0 u = true ∧
      RepresentsNatPara 1 (c * pow2iter d (w.length + 1)) u) []
      (.app mc (.app (polyClockChain d) (.app wordLenPlusOneLLL tw))) := by
    refine liftParaFun_eval (mulConstNatLLL_hasType c)
      (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩)
      ?_ (2 * d) [] (.app (polyClockChain d) (.app wordLenPlusOneLLL tw))
      (by simp [closedAt, hcpc, hcw1, hct]) hc1
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hvn⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (mulConstNatLLL c) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (mulConstNatLLL_hasType c), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp, mulConstNatLLL_spec c (pow2iter d (w.length + 1)) hcv hvn⟩)
  exact evalParaL_flatten (2 * d) 1 hm_eval

/-- Closed polynomial clock `polyClockLLL c d : !WordLLL ⊸ §^{2d + 2} (NatLLL 1)` dominating
`c * (w.length + 1)^d` for every `w`. -/
def polyClockLLL (c d : Nat) : LLLTerm :=
  .lam (.bang WordLLL)
    (.app (liftParaFun WordLLL (paraIter (2 * d + 1) (NatLLL 1)) (polyClockBase c d) 1)
      (.app (coerceBangToPara WordLLL) (.var 0)))

/-- `polyClockLLL c d` has closed type `!WordLLL ⊸ §^{2d + 2} (NatLLL 1)`. -/
theorem polyClockLLL_hasType (c d : Nat) :
    HasLLLType [] (polyClockLLL c d) (.lolli (.bang WordLLL) (paraIter (2 * d + 2) (NatLLL 1))) := by
  refine .lolliI ?_
  have hcb := hasLLLType_closed_app (coerceBangToPara_hasType WordLLL)
    (.var (Γ := [some (.bang WordLLL)]) (i := 0) rfl)
  have hpb := hasLLLType_closed_app (liftParaFun_hasType (polyClockBase_hasType c d) 1) hcb
  rwa [paraIter_add, Nat.add_comm 1 (2 * d + 1)] at hpb

/-- `polyClockLLL c d` computes `M = c * pow2iter d (w.length + 1) ≥ c * (w.length + 1)^d`
at `§^{2d + 2} (NatLLL 1)` on any promoted word `pw : !WordLLL`. -/
theorem polyClockLLL_spec (c d : Nat) {w : LLLWord} {pw : LLLTerm}
    (hcp : closedAt 0 pw = true)
    (hpw : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] pw) :
    c * (w.length + 1) ^ d ≤ c * pow2iter d (w.length + 1) ∧
    RepresentsNatPara (2 * d + 2) (c * pow2iter d (w.length + 1)) (.app (polyClockLLL c d) pw) := by
  refine ⟨Nat.mul_le_mul_left c (pow_le_pow2iter d (w.length + 1) (Nat.succ_le_succ (Nat.zero_le _))), ?_⟩
  let pb1 := liftParaFun WordLLL (paraIter (2 * d + 1) (NatLLL 1)) (polyClockBase c d) 1
  have hcpb1 : closedAt 0 pb1 = true :=
    hasLLLType_closed_zero (liftParaFun_hasType (polyClockBase_hasType c d) 1)
  have hccb : closedAt 0 (coerceBangToPara WordLLL) = true :=
    hasLLLType_closed_zero (coerceBangToPara_hasType WordLLL)
  have hb : ReducesTo (.app (polyClockLLL c d) pw) (.app pb1 (.app (coerceBangToPara WordLLL) pw)) := by
    have hs : substTop pw (.app pb1 (.app (coerceBangToPara WordLLL) (.var 0))) =
        .app pb1 (.app (coerceBangToPara WordLLL) pw) := by
      simp only [substTop, subst]
      rw [subst_closed0 hcpb1, subst_closed0 hccb]
    rw [← hs]
    have hoc_pb1 : occCount 0 (liftParaFun WordLLL (paraIter (2 * d + 1) (NatLLL 1)) (polyClockBase c d) 1) = 0 :=
      occCount_eq_zero_closed_local.1 pb1 hcpb1 (Nat.zero_le 0)
    have hoc_ccb : occCount 0 (coerceBangToPara WordLLL) = 0 :=
      occCount_eq_zero_closed_local.1 (coerceBangToPara WordLLL) hccb (Nat.zero_le 0)
    exact reduces_single (.betaLolli (.bang WordLLL) _ pw (by simp [occCount, hoc_pb1, hoc_ccb]))
  refine representsNatPara_back hb ?_
  have hcb_eval : EvalParaL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u)
      [] (.app (coerceBangToPara WordLLL) pw) :=
    coerceBangToPara_eval (fun _ _ ρ' y _ ⟨hcy, hwy⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hwy⟩) hpw
  have hpb_eval : EvalParaL 1 (fun _ u => closedAt 0 u = true ∧
      RepresentsNatPara (2 * d + 1) (c * pow2iter d (w.length + 1)) u) []
      (.app pb1 (.app (coerceBangToPara WordLLL) pw)) := by
    refine liftParaFun_eval (polyClockBase_hasType c d)
      (fun _ _ ρ' y _ ⟨hcy, hny⟩ => by rw [rename_closed0 hcy ρ']; exact ⟨hcy, hny⟩) ?_ 1 []
      (.app (coerceBangToPara WordLLL) pw) (by simp [closedAt, hccb, hcp]) hcb_eval
    intro tg u hcu hu
    obtain ⟨v, hrv, hcv, hvw⟩ := tagWrap_elim hu
    have hcapp : closedAt 0 (.app (polyClockBase c d) v) = true := by
      simp [closedAt, hasLLLType_closed_zero (polyClockBase_hasType c d), hcv]
    exact .step (reduces_appR hrv) (.base ⟨hcapp, polyClockBase_spec c d hcv hvw⟩)
  have hflat := evalParaL_flatten 1 (2 * d + 1) hpb_eval
  rwa [Nat.add_comm 1 (2 * d + 1)] at hflat

end PNP.LightLinearLogic

