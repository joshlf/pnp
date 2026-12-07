/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.LightLinearLogicExtract
import PNP.LightLinearLogicSoundBridge
import PNP.LightLinearLogicBound
import PNP.LightLinearLogicExpSep
import PNP.LightLinearLogicConfluence
import PNP.SoftLinearLogicFPEquiv

/-!
# Completeness and Three-Way Equivalence (`LLL2 = SLL2 = FP`)

This module proves the completeness direction (`BMPolyTimeFn F → InLLLComputable F`) for
second-order Light Linear / Light Affine Logic (`LLL2`) and assembles the exact three-way
characterization with Yves Lafont's (2004) Soft Linear Logic (`SLL2`) and deterministic
polynomial-time `BinaryMachine` transducers (`FP`):

- `bmPolyTimeFn_to_inLLLComputable`: every `BMPolyTimeFn F` is computable by a closed `LLL2`
  proof term `bmProgramLLL p c d : !WordLLL ⊸ WordLLLAt (2 * d + 8)` (`d_in = 1`). Because
  `wordToConfigFnLLL` folds `WordLLL` via `List.foldr`, a single `pushInput` pass places the input
  directly in forward order on the right tape stack, eliminating the reverse-sweep loader loop.
- `girard_light_linear_logic_iff_fp`: `InLLLComputable F ↔ BMPolyTimeFn F`.
- `lll2_sll2_fp_three_way_equiv`: `(InLLLComputable F ↔ InSLLComputable F) ∧
  (InSLLComputable F ↔ BMPolyTimeFn F) ∧ (InLLLComputable F ↔ BMPolyTimeFn F)`.
- `girard_lll2_fp_synthesis`: combines the three-way equivalence, confluence (`lllSteps_confluent`),
  Girard's contraction-rank-independent `(2 * S) ^ (2 ^ (d + 1))` polynomial normalization bound,
  and the `2`-premise `!`-promotion separation (`LLL2` vs `ELL2`).
-/

namespace PNP.LightLinearLogic

open PNP.HeytingFPBinaryBridge

/-! ## Section 1: Reduction, Linear Context Masking, and Contraction Combinators -/

private theorem reduces_refl (t : LLLTerm) : ReducesTo t t := ⟨0, .refl t⟩

private theorem reduces_single {t t' : LLLTerm} (h : LLLStep t t') : ReducesTo t t' :=
  ⟨1, .step h (.refl t')⟩

private theorem reduces_trans {a b c : LLLTerm} (h₁ : ReducesTo a b) (h₂ : ReducesTo b c) :
    ReducesTo a c := by
  obtain ⟨k₁, hs₁⟩ := h₁
  obtain ⟨k₂, hs₂⟩ := h₂
  exact ⟨k₁ + k₂, lllSteps_trans hs₁ hs₂⟩

private theorem reduces_appL {u u' v : LLLTerm} (h : ReducesTo u u') :
    ReducesTo (.app u v) (.app u' v) := by
  obtain ⟨k, hs⟩ := h
  refine ⟨k, ?_⟩
  induction hs with
  | refl u => exact .refl (.app u v)
  | step h1 _ ih => exact .step (.stepAppL h1) ih

private theorem reduces_appR {u v v' : LLLTerm} (h : ReducesTo v v') :
    ReducesTo (.app u v) (.app u v') := by
  obtain ⟨k, hs⟩ := h
  refine ⟨k, ?_⟩
  induction hs with
  | refl v => exact .refl (.app u v)
  | step h1 _ ih => exact .step (.stepAppR h1) ih

private theorem hasLLLType_closed_zero {t : LLLTerm} {A : LLLTy} (ht : HasLLLType [] t A) :
    closedAt 0 t = true :=
  (hasLLLType_occ_closed.1 ht).2

private theorem closedAt_app {u v : LLLTerm} (hu : closedAt 0 u = true) (hv : closedAt 0 v = true) :
    closedAt 0 (.app u v) = true := by
  simp [closedAt, hu, hv]

private theorem tagWrap_elim {tags : List (Option Bool)} {t : LLLTerm}
    {R : List (Option Bool) → LLLTerm → Prop} (hw : TagWrap tags t R) :
    ∃ v, ReducesTo t v ∧ R tags v := by
  induction hw with
  | base h => exact ⟨_, reduces_refl _, h⟩
  | step hr _ ih =>
      obtain ⟨v, hv1, hv2⟩ := ih
      exact ⟨v, reduces_trans hr hv1, hv2⟩

private theorem occCount_eq_zero_closed_zero {t : LLLTerm} (hc : closedAt 0 t = true) (x : Nat) :
    occCount x t = 0 := by
  have aux :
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
  exact aux.1 t hc (Nat.zero_le x)

private theorem hasLLLType_closed_weaken_loc {Γ : LinCtx} {t : LLLTerm} {A : LLLTy}
    (ht : HasLLLType [] t A) : HasLLLType Γ t A := by
  have hr := rename_closed0 (hasLLLType_closed_zero ht) (· + Γ.length)
  simpa [List.append_nil, hr] using ht.padPrefix Γ

private theorem hasLLLType_closed_app_loc {Γ : LinCtx} {f a : LLLTerm} {A B : LLLTy}
    (hf : HasLLLType [] f (.lolli A B)) (ha : HasLLLType Γ a A) :
    HasLLLType Γ (.app f a) B :=
  .lolliE (ctxSplit_none_left Γ) (hasLLLType_closed_weaken_loc hf) ha

private theorem hasLLLType_mask_var_loc :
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
      have ih := hasLLLType_mask_var_loc rest (fun j => m (j + 1)) i A hget fun j hj => by
        simpa using hm (j + 1) (Nat.succ_lt_succ hj)
      have hm0 : m 0 = false := by simpa using hm 0 (Nat.zero_lt_succ _)
      simpa [maskCtx, hm0, rename] using ih.padPrefix [none]

private theorem ctxSplit_mask_loc :
    ∀ (Γ : LinCtx) (m₁ m₂ m : Nat → Bool),
      (∀ i < Γ.length, m₁ i = true → m₂ i = false) →
      (∀ i < Γ.length, m i = (m₁ i || m₂ i)) →
      CtxSplit (maskCtx Γ m₁) (maskCtx Γ m₂) (maskCtx Γ m)
  | [], _, _, _, _, _ => .nil
  | o :: rest, m₁, m₂, m, hdisj, hunion => by
      have h0d := hdisj 0 (Nat.zero_lt_succ _)
      have h0u := hunion 0 (Nat.zero_lt_succ _)
      have htl := ctxSplit_mask_loc rest (fun i => m₁ (i + 1)) (fun i => m₂ (i + 1)) (fun i => m (i + 1))
        (fun i hi => hdisj (i + 1) (Nat.succ_lt_succ hi))
        (fun i hi => hunion (i + 1) (Nat.succ_lt_succ hi))
      refine .cons ?_ htl
      cases o with
      | none => simp only [ite_self]; exact .none
      | some A =>
          cases hm1 : m₁ 0 <;> cases hm2 : m₂ 0
          · simp only [hm1, hm2, Bool.false_or] at h0u; simp [h0u]; exact .none
          · simp only [hm1, hm2, Bool.false_or] at h0u; simp [h0u]; exact .right A
          · simp only [hm1, hm2, Bool.true_or] at h0u; simp [h0u]; exact .left A
          · exact absurd (h0d hm1) (by simp [hm2])

private theorem maskCtx_allTrue_loc : ∀ Γ : LinCtx, maskCtx Γ (fun _ => true) = Γ
  | [] => rfl
  | a :: Γ => by simp [maskCtx, maskCtx_allTrue_loc Γ]

/-- Right-associated linear function type `iterLolli n A B := A ⊸ ... ⊸ B`. -/
def iterLolli : Nat → LLLTy → LLLTy → LLLTy
  | 0, _, B => B
  | n + 1, A, B => .lolli A (iterLolli n A B)

/-- Closed `LLL2` combinator `dupBangAppN A B n : (iterLolli (n + 1) (!A) B) ⊸ !A ⊸ B`
contracting `n` times to supply `n + 1` copies of an `LLL2` exponential `!A` linearly. -/
def dupBangAppN (A B : LLLTy) : Nat → LLLTerm
  | 0 => .lam (iterLolli 1 (.bang A) B) (.lam (.bang A) (.app (.var 1) (.var 0)))
  | n + 1 =>
      let F := iterLolli (n + 2) (.bang A) B
      .lam F (.lam (.bang A) (.contractBang (.var 0)
        (.app (.app (dupBangAppN A B n) (.app (.var 3) (.var 1))) (.var 0))))

/-- `dupBangAppN A B n` has closed type `(iterLolli (n + 1) (!A) B) ⊸ !A ⊸ B`. -/
theorem dupBangAppN_hasType (A B : LLLTy) :
    ∀ n : Nat, HasLLLType [] (dupBangAppN A B n) (.lolli (iterLolli (n + 1) (.bang A) B) (.lolli (.bang A) B))
  | 0 => .lolliI (.lolliI (.lolliE (.cons (.right _) (.cons (.left _) .nil)) (.var rfl) (.var rfl)))
  | n + 1 => by
      let F := iterLolli (n + 2) (.bang A) B
      refine .lolliI (.lolliI ?_)
      refine .contract (.cons (.left _) (.cons (.right _) .nil)) (.var rfl) ?_
      have harg : HasLLLType [none, some (.bang A), none, some F] (.app (.var 3) (.var 1))
          (iterLolli (n + 1) (.bang A) B) :=
        .lolliE (.cons .none (.cons (.right _) (.cons .none (.cons (.left _) .nil)))) (.var rfl) (.var rfl)
      have h1 : HasLLLType [none, some (.bang A), none, some F]
          (.app (dupBangAppN A B n) (.app (.var 3) (.var 1))) (.lolli (.bang A) B) :=
        hasLLLType_closed_app_loc (dupBangAppN_hasType A B n) harg
      exact .lolliE (.cons (.right _) (.cons (.left _) (.cons .none (.cons (.left _) .nil)))) h1 (.var rfl)

private theorem dupBangAppN_red (A B : LLLTy) :
    ∀ (n : Nat) (f v : LLLTerm),
      closedAt 0 f = true → closedAt 0 v = true →
      ReducesTo (.app (.app (dupBangAppN A B n) f) (.lightProm none v))
        (appArgs f (List.replicate (n + 1) (.lightProm none v)))
  | 0, f, v, hcf, _ => by
      let u := LLLTerm.lightProm none v
      have hocc1 : occCount 0 (.lam (.bang A) (.app (.var 1) (.var 0))) ≤ 1 := by simp [occCount]
      have hb1 : ReducesTo (.app (dupBangAppN A B 0) f) (.lam (.bang A) (.app f (.var 0))) := by
        have h := reduces_single (LLLStep.betaLolli (iterLolli 1 (.bang A) B) _ f hocc1)
        have hsub1 : substTop f (.lam (.bang A) (.app (.var 1) (.var 0))) =
            .lam (.bang A) (.app f (.var 0)) := by
          simp [substTop, subst, liftSubst, rename_closed0 hcf]
        exact hsub1 ▸ h
      have hocc2 : occCount 0 (.app f (.var 0)) ≤ 1 := by
        simp [occCount, occCount_eq_zero_closed_zero hcf]
      have hb2 : ReducesTo (.app (.lam (.bang A) (.app f (.var 0))) u) (.app f u) := by
        have h := reduces_single (LLLStep.betaLolli (.bang A) (.app f (.var 0)) u hocc2)
        have hsub2 : substTop u (.app f (.var 0)) = .app f u := by
          simp [substTop, subst, subst_closed0 hcf]
        exact hsub2 ▸ h
      simpa [u, appArgs] using reduces_trans (reduces_appL hb1) hb2
  | n + 1, f, v, hcf, hcv => by
      let u := LLLTerm.lightProm none v
      let F := iterLolli (n + 2) (.bang A) B
      let inner := LLLTerm.contractBang (.var 0)
        (.app (.app (dupBangAppN A B n) (.app (.var 3) (.var 1))) (.var 0))
      have hdn_cl := hasLLLType_closed_zero (dupBangAppN_hasType A B n)
      have hdn_occ : ∀ i, occCount i (dupBangAppN A B n) = 0 := occCount_eq_zero_closed_zero hdn_cl
      have hocc1 : occCount 0 (.lam (.bang A) inner) ≤ 1 := by
        simp [inner, occCount, hdn_occ]
      have hb1 : ReducesTo (.app (dupBangAppN A B (n + 1)) f)
          (.lam (.bang A) (.contractBang (.var 0)
            (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)))) := by
        have h := reduces_single (LLLStep.betaLolli F _ f hocc1)
        have hsub1 : substTop f (.lam (.bang A) inner) =
            .lam (.bang A) (.contractBang (.var 0)
              (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0))) := by
          simp [inner, substTop, subst, liftSubst, subst_closed0 hdn_cl, rename_closed0 hcf]
        exact hsub1 ▸ h
      have hocc2 : occCount 0 (.contractBang (.var 0)
          (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0))) ≤ 1 := by
        simp [occCount, hdn_occ, occCount_eq_zero_closed_zero hcf]
      have hb2 : ReducesTo (.app (.lam (.bang A) (.contractBang (.var 0)
            (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)))) u)
          (.contractBang u (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0))) := by
        have h := reduces_single (LLLStep.betaLolli (.bang A) _ u hocc2)
        have hsub2 : substTop u (.contractBang (.var 0)
            (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0))) =
            .contractBang u (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)) := by
          simp [substTop, subst, liftSubst, subst_closed0 hdn_cl, subst_closed0 hcf]
        exact hsub2 ▸ h
      have hocc3_0 : occCount 0 (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)) ≤ 1 := by
        simp [occCount, hdn_occ, occCount_eq_zero_closed_zero hcf]
      have hocc3_1 : occCount 1 (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)) ≤ 1 := by
        simp [occCount, hdn_occ, occCount_eq_zero_closed_zero hcf]
      have hb3 : ReducesTo (.contractBang u (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)))
          (.app (.app (dupBangAppN A B n) (.app f u)) u) := by
        have h := reduces_single (LLLStep.betaContract0 v
          (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)) hocc3_0 hocc3_1 hcv)
        have hsub3 : substPair u u (.app (.app (dupBangAppN A B n) (.app f (.var 1))) (.var 0)) =
            .app (.app (dupBangAppN A B n) (.app f u)) u := by
          simp [substPair, subst, subst_closed0 hdn_cl, subst_closed0 hcf, u]
        exact hsub3 ▸ h
      have hf_cl : closedAt 0 (.app f u) = true := by
        simp [closedAt, hcf, u, closedAtOpt]
      have ih := dupBangAppN_red A B n (.app f u) v hf_cl hcv
      have hr_pre := reduces_trans (reduces_appL hb1) (reduces_trans hb2 hb3)
      have hr_all := reduces_trans hr_pre ih
      simpa [u, List.replicate_succ, appArgs] using hr_all

private theorem hasLLLType_wrapLams_bangWord_ctx :
    ∀ (n : Nat) (Γ : LinCtx) (b : LLLTerm) (C : LLLTy),
      HasLLLType (List.replicate n (some (.bang WordLLL)) ++ Γ) b C →
      HasLLLType Γ (wrapLams (List.replicate n (.bang WordLLL)) b) (iterLolli n (.bang WordLLL) C)
  | 0, _, _, _, hb => hb
  | n + 1, Γ, b, C, hb => by
      refine .lolliI ?_
      have hb' : HasLLLType (List.replicate n (some (.bang WordLLL)) ++ (some (.bang WordLLL) :: Γ)) b C := by
        simpa [List.replicate_succ', List.append_assoc] using hb
      exact hasLLLType_wrapLams_bangWord_ctx n (some (.bang WordLLL) :: Γ) b C hb'

private theorem evalBangL1_promoteWordLLL1 (w : LLLWord) :
    EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] (promoteWordLLL 1 w) := by
  intro tg' ρ' _
  have hcw := hasLLLType_closed_zero (encodeWordLLL_hasType w)
  refine ⟨encodeWordLLL w, hcw, ?_, .base ⟨hcw, encodeWordLLL_spec w⟩⟩
  simp [promoteWordLLL, promoteClosed]
  exact reduces_refl _


/-! ## Section 2: Phase Combinators and Transition Tables -/

private def transMoveRight (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .moveRight 0 (by omega)

private def transPushInput (Q : Nat) (b : Bool) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .pushInput b 0 (by omega)

private def transBMStep (p : BinaryMachine.Program) :
    Nat → BinaryMachine.Symbol → ConfigAction (max 1 p.length + 2) :=
  fun q s =>
    let qKeep := if q < max 1 p.length + 2 then q else 0
    have hqKeep : qKeep < max 1 (max 1 p.length + 2) := by
      dsimp only [qKeep]
      split_ifs <;> omega
    match BinaryMachine.lookup p q s with
    | some (q', op) =>
        if hq' : q' < p.length then
          if op = 1 then .moveLeft q' (by omega)
          else if op = 2 then .moveRight q' (by omega)
          else if op = 3 then .write none q' (by omega)
          else if op = 4 then .write (some false) q' (by omega)
          else if op = 5 then .write (some true) q' (by omega)
          else .write s qKeep hqKeep
        else .write s qKeep hqKeep
    | none => .write s qKeep hqKeep

private def transStartSweep (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction (Q + 2) :=
  fun _ s => .write s Q (by omega)

private def transSweepOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction (Q + 2) :=
  fun q s =>
    if q = Q then
      match s with
      | none => .sweep none (Q + 1) (by omega)
      | some b => .sweep (some b) Q (by omega)
    else .sweep none (Q + 1) (by omega)

private def transClearLeft (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .clearLeft 0 (by omega)

private def transRevOut (Q : Nat) : Nat → BinaryMachine.Symbol → ConfigAction Q :=
  fun _ _ => .revOut 0 (by omega)

/-- Closed `LLL2` phase-0 initializer `phaseInitLLL Q c d : !WordLLL ⊸ §^{2*d+5} (ConfigLLL Q)`. -/
def phaseInitLLL (Q c d : Nat) : LLLTerm :=
  .lam (.bang WordLLL)
    (.app (liftParaFun (NatLLL 1) (ConfigLLL Q) (initRightPaddedConfigLLL Q) (2 * d + 5))
      (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) (.var 0))))

/-- `phaseInitLLL Q c d` has closed type `!WordLLL ⊸ §^{2 * d + 5} (ConfigLLL Q)`. -/
theorem phaseInitLLL_hasType (Q c d : Nat) :
    HasLLLType [] (phaseInitLLL Q c d) (.lolli (.bang WordLLL) (paraIter (2 * d + 5) (ConfigLLL Q))) := by
  refine .lolliI ?_
  have hd24 : 2 * (d + 1) + 2 = 2 * d + 4 := by omega
  have h1 : HasLLLType [some (.bang WordLLL)] (.app (polyClockLLL (2 * c + 4) (d + 1)) (.var 0))
      (paraIter (2 * d + 4) (NatLLL 1)) := by
    have h := hasLLLType_closed_app_loc (polyClockLLL_hasType (2 * c + 4) (d + 1))
      (.var (Γ := [some (.bang WordLLL)]) (i := 0) rfl)
    rwa [hd24] at h
  have h2 : HasLLLType [some (.bang WordLLL)]
      (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) (.var 0)))
      (paraIter (2 * d + 5) (NatLLL 1)) := by
    have h := hasLLLType_closed_app_loc (raiseNatPara_hasType (2 * d + 4) 0) h1
    simpa [show 2 * d + 4 + (0 + 1) = 2 * d + 5 by omega] using h
  exact hasLLLType_closed_app_loc (liftParaFun_hasType (initRightPaddedConfigLLL_hasType Q) (2 * d + 5)) h2

private theorem phaseInitLLL_spec (Q c d : Nat) {w : LLLWord} {pw : LLLTerm}
    (hcp : closedAt 0 pw = true)
    (hpw : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] pw) :
    RepresentsConfigPara (2 * d + 5) Q
      (0, [], none, List.replicate ((2 * c + 4) * pow2iter (d + 1) (w.length + 1)) none, [])
      (.app (phaseInitLLL Q c d) pw) := by
  have hd24 : 2 * (d + 1) + 2 = 2 * d + 4 := by omega
  let nPad2 := (2 * c + 4) * pow2iter (d + 1) (w.length + 1)
  have hb_cl : closedAt 0 (phaseInitLLL Q c d) = true := hasLLLType_closed_zero (phaseInitLLL_hasType Q c d)
  have hclk1 : RepresentsNatPara (2 * d + 4) nPad2 (.app (polyClockLLL (2 * c + 4) (d + 1)) pw) := by
    have h := (polyClockLLL_spec (2 * c + 4) (d + 1) hcp hpw).2
    rwa [hd24] at h
  have hcl1 : closedAt 0 (.app (polyClockLLL (2 * c + 4) (d + 1)) pw) = true :=
    closedAt_app (hasLLLType_closed_zero (polyClockLLL_hasType (2 * c + 4) (d + 1))) hcp
  have hclk2 : RepresentsNatPara (2 * d + 5) nPad2
      (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) pw)) := by
    have h := raiseNatPara_spec (2 * d + 4) 0 nPad2 hcl1 hclk1
    simpa [show 2 * d + 4 + (0 + 1) = 2 * d + 5 by omega] using h
  have hcl_2 : closedAt 0 (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) pw)) = true :=
    closedAt_app (hasLLLType_closed_zero (raiseNatPara_hasType (2 * d + 4) 0)) hcl1
  have hP_inv : TagRenInv (fun _ x => closedAt 0 x = true ∧ RepresentsNatLLL 1 nPad2 x) :=
    fun _ _ ρ x _ ⟨hcx, hx⟩ => by rw [rename_closed0 hcx ρ]; exact ⟨hcx, hx⟩
  have hl := liftParaFun_eval (initRightPaddedConfigLLL_hasType Q) hP_inv
    (Q := fun _ y => closedAt 0 y = true ∧
      RepresentsConfigLLL Q (0, [], none, List.replicate nPad2 none, []) [] y)
    (fun tg x hcx hx => by
      obtain ⟨x', hrx, hcx', hx'⟩ := tagWrap_elim hx
      have hi_cl := hasLLLType_closed_zero (initRightPaddedConfigLLL_hasType Q)
      exact .step (reduces_appR hrx) (.base ⟨by simp [closedAt, hi_cl, hcx'],
        initRightPaddedConfigLLL_spec hcx' hx'⟩))
    (2 * d + 5) [] _ hcl_2 hclk2
  have hsub : substTop pw (match phaseInitLLL Q c d with | .lam _ b => b | _ => .unitVal) =
      .app (liftParaFun (NatLLL 1) (ConfigLLL Q) (initRightPaddedConfigLLL Q) (2 * d + 5))
        (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) pw)) := by
    have hbody : (match phaseInitLLL Q c d with | .lam _ b => b | _ => .unitVal) =
        .app (liftParaFun (NatLLL 1) (ConfigLLL Q) (initRightPaddedConfigLLL Q) (2 * d + 5))
          (.app (raiseNatPara (2 * d + 4) 0) (.app (polyClockLLL (2 * c + 4) (d + 1)) (.var 0))) := rfl
    rw [hbody]
    simp [substTop, subst,
      subst_closed0 (hasLLLType_closed_zero (liftParaFun_hasType (initRightPaddedConfigLLL_hasType Q) (2 * d + 5))),
      subst_closed0 (hasLLLType_closed_zero (raiseNatPara_hasType (2 * d + 4) 0)),
      subst_closed0 (hasLLLType_closed_zero (polyClockLLL_hasType (2 * c + 4) (d + 1)))]
  have hocc : occCount 0 (match phaseInitLLL Q c d with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
    simp [phaseInitLLL, occCount,
      occCount_eq_zero_closed_zero (hasLLLType_closed_zero
        (liftParaFun_hasType (initRightPaddedConfigLLL_hasType Q) (2 * d + 5))),
      occCount_eq_zero_closed_zero (hasLLLType_closed_zero (raiseNatPara_hasType (2 * d + 4) 0)),
      occCount_eq_zero_closed_zero (hasLLLType_closed_zero (polyClockLLL_hasType (2 * c + 4) (d + 1)))]
  exact representsConfigPara_back (hsub ▸ reduces_single (LLLStep.betaLolli (.bang WordLLL) _ pw hocc)) hl

/-- Closed `LLL2` clocked-iteration combinator
`phaseClockStepLLL Q c d trans : !WordLLL ⊸ §^{2 * d + 3} (ConfigLLL Q ⊸ ConfigLLL Q)`. -/
def phaseClockStepLLL (Q c d : Nat) (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) : LLLTerm :=
  .lam (.bang WordLLL)
    (.app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
        (clockToConfigFnLLL Q trans) (2 * d + 2))
      (.app (polyClockLLL c d) (.var 0)))

/-- `phaseClockStepLLL Q c d trans` has closed type
`!WordLLL ⊸ §^{2 * d + 3} (ConfigLLL Q ⊸ ConfigLLL Q)`. -/
theorem phaseClockStepLLL_hasType (Q c d : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) :
    HasLLLType [] (phaseClockStepLLL Q c d trans)
      (.lolli (.bang WordLLL) (paraIter (2 * d + 3) (.lolli (ConfigLLL Q) (ConfigLLL Q)))) := by
  refine .lolliI ?_
  have h1 := hasLLLType_closed_app_loc (polyClockLLL_hasType c d) (.var (Γ := [some (.bang WordLLL)]) (i := 0) rfl)
  have h2 := hasLLLType_closed_app_loc
    (liftParaFun_hasType (clockToConfigFnLLL_hasType Q trans) (2 * d + 2)) h1
  change HasLLLType [some (.bang WordLLL)] _
    (paraIter (2 * d + 2) (paraIter 1 (.lolli (ConfigLLL Q) (ConfigLLL Q)))) at h2
  rwa [paraIter_add, show 2 * d + 2 + 1 = 2 * d + 3 by omega] at h2

private theorem phaseClockStepLLL_spec (Q c d : Nat)
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q) {w : LLLWord} {pw : LLLTerm}
    (hcp : closedAt 0 pw = true)
    (hpw : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] pw) :
    EvalParaL (2 * d + 3) (ConfigFnSem Q (Nat.iterate (evalConfigStep trans) (c * pow2iter d (w.length + 1)))) []
      (.app (phaseClockStepLLL Q c d trans) pw) := by
  have hclk : EvalParaL (2 * d + 2)
      (fun _ x => closedAt 0 x = true ∧ RepresentsNatLLL 1 (c * pow2iter d (w.length + 1)) x)
      [] (.app (polyClockLLL c d) pw) := (polyClockLLL_spec c d hcp hpw).2
  have hcl_clk : closedAt 0 (.app (polyClockLLL c d) pw) = true :=
    closedAt_app (hasLLLType_closed_zero (polyClockLLL_hasType c d)) hcp
  have hl := evalParaL_lift_configFn (P := fun _ x => RepresentsNatLLL 1 (c * pow2iter d (w.length + 1)) x)
    (clockToConfigFnLLL_hasType Q trans) hcl_clk (fun x hcx hx => clockToConfigFnLLL_spec trans hcx hx) hclk
  have hcf_cl := hasLLLType_closed_zero
    (liftParaFun_hasType (clockToConfigFnLLL_hasType Q trans) (2 * d + 2))
  have hpc_cl := hasLLLType_closed_zero (polyClockLLL_hasType c d)
  have hsub : substTop pw (match phaseClockStepLLL Q c d trans with | .lam _ b => b | _ => .unitVal) =
      .app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
          (clockToConfigFnLLL Q trans) (2 * d + 2))
        (.app (polyClockLLL c d) pw) := by
    have hbody : (match phaseClockStepLLL Q c d trans with | .lam _ b => b | _ => .unitVal) =
        .app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
            (clockToConfigFnLLL Q trans) (2 * d + 2))
          (.app (polyClockLLL c d) (.var 0)) := rfl
    rw [hbody]
    simp [substTop, subst, subst_closed0 hcf_cl, subst_closed0 hpc_cl]
  have hocc : occCount 0 (match phaseClockStepLLL Q c d trans with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
    simp [phaseClockStepLLL, occCount, occCount_eq_zero_closed_zero hcf_cl, occCount_eq_zero_closed_zero hpc_cl]
  exact evalParaL_backClosed (2 * d + 3) _ [] _ _
    (hsub ▸ reduces_single (LLLStep.betaLolli (.bang WordLLL) _ pw hocc)) hl

/-- Closed `LLL2` BM-step combinator
`phaseBMStepLLL p c d : !WordLLL ⊸ §^{2 * d + 5} (ConfigLLL (max 1 p.length + 2) ⊸ ConfigLLL (max 1 p.length + 2))`. -/
def phaseBMStepLLL (p : BinaryMachine.Program) (c d : Nat) : LLLTerm :=
  let Qt := max 1 p.length + 2
  .lam (.bang WordLLL)
    (.app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Qt) (ConfigLLL Qt)))
        (clockToConfigFnLLL Qt (transBMStep p)) (2 * d + 4))
      (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) (.var 0))))

/-- `phaseBMStepLLL p c d` has closed type
`!WordLLL ⊸ §^{2 * d + 5} (ConfigLLL (max 1 p.length + 2) ⊸ ConfigLLL (max 1 p.length + 2))`. -/
theorem phaseBMStepLLL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasLLLType [] (phaseBMStepLLL p c d)
      (.lolli (.bang WordLLL)
        (paraIter (2 * d + 5) (.lolli (ConfigLLL (max 1 p.length + 2)) (ConfigLLL (max 1 p.length + 2))))) := by
  let Qt := max 1 p.length + 2
  refine .lolliI ?_
  have h1 := hasLLLType_closed_app_loc (polyClockLLL_hasType c d) (.var (Γ := [some (.bang WordLLL)]) (i := 0) rfl)
  have h2 := hasLLLType_closed_app_loc (raiseNatPara_hasType (2 * d + 2) 1) h1
  have h2' : HasLLLType [some (.bang WordLLL)]
      (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) (.var 0)))
      (paraIter (2 * d + 4) (NatLLL 1)) := by
    simpa [show 2 * d + 2 + (1 + 1) = 2 * d + 4 by omega] using h2
  have h3 := hasLLLType_closed_app_loc
    (liftParaFun_hasType (clockToConfigFnLLL_hasType Qt (transBMStep p)) (2 * d + 4)) h2'
  change HasLLLType [some (.bang WordLLL)] _
    (paraIter (2 * d + 4) (paraIter 1 (.lolli (ConfigLLL Qt) (ConfigLLL Qt)))) at h3
  rwa [paraIter_add, show 2 * d + 4 + 1 = 2 * d + 5 by omega] at h3

private theorem phaseBMStepLLL_spec (p : BinaryMachine.Program) (c d : Nat) {w : LLLWord} {pw : LLLTerm}
    (hcp : closedAt 0 pw = true)
    (hpw : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] pw) :
    EvalParaL (2 * d + 5)
      (ConfigFnSem (max 1 p.length + 2)
        (Nat.iterate (evalConfigStep (transBMStep p)) (c * pow2iter d (w.length + 1)))) []
      (.app (phaseBMStepLLL p c d) pw) := by
  let Qt := max 1 p.length + 2
  have hclk1 := (polyClockLLL_spec c d hcp hpw).2
  have hcl1 : closedAt 0 (.app (polyClockLLL c d) pw) = true :=
    closedAt_app (hasLLLType_closed_zero (polyClockLLL_hasType c d)) hcp
  have hclk2 : EvalParaL (2 * d + 4)
      (fun _ x => closedAt 0 x = true ∧ RepresentsNatLLL 1 (c * pow2iter d (w.length + 1)) x) []
      (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) pw)) := by
    simpa [RepresentsNatPara, show 2 * d + 2 + (1 + 1) = 2 * d + 4 by omega] using
      raiseNatPara_spec (2 * d + 2) 1 (c * pow2iter d (w.length + 1)) hcl1 hclk1
  have hcl2 : closedAt 0 (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) pw)) = true :=
    closedAt_app (hasLLLType_closed_zero (raiseNatPara_hasType (2 * d + 2) 1)) hcl1
  have hl := evalParaL_lift_configFn (P := fun _ x => RepresentsNatLLL 1 (c * pow2iter d (w.length + 1)) x)
    (clockToConfigFnLLL_hasType Qt (transBMStep p)) hcl2
    (fun x hcx hx => clockToConfigFnLLL_spec (transBMStep p) hcx hx) hclk2
  have hcf_cl := hasLLLType_closed_zero
    (liftParaFun_hasType (clockToConfigFnLLL_hasType (max 1 p.length + 2) (transBMStep p)) (2 * d + 4))
  have hrp_cl := hasLLLType_closed_zero (raiseNatPara_hasType (2 * d + 2) 1)
  have hpc_cl := hasLLLType_closed_zero (polyClockLLL_hasType c d)
  have hsub : substTop pw (match phaseBMStepLLL p c d with | .lam _ b => b | _ => .unitVal) =
      .app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Qt) (ConfigLLL Qt)))
          (clockToConfigFnLLL Qt (transBMStep p)) (2 * d + 4))
        (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) pw)) := by
    have hbody : (match phaseBMStepLLL p c d with | .lam _ b => b | _ => .unitVal) =
        .app (liftParaFun (NatLLL 1) (.para (.lolli (ConfigLLL Qt) (ConfigLLL Qt)))
            (clockToConfigFnLLL Qt (transBMStep p)) (2 * d + 4))
          (.app (raiseNatPara (2 * d + 2) 1) (.app (polyClockLLL c d) (.var 0))) := rfl
    rw [hbody]
    dsimp only [Qt]
    simp [substTop, subst, subst_closed0 hcf_cl, subst_closed0 hrp_cl, subst_closed0 hpc_cl]
  have hocc : occCount 0 (match phaseBMStepLLL p c d with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
    simp [phaseBMStepLLL, occCount, occCount_eq_zero_closed_zero hcf_cl,
      occCount_eq_zero_closed_zero hrp_cl, occCount_eq_zero_closed_zero hpc_cl]
  exact evalParaL_backClosed (2 * d + 5) _ [] _ _
    (hsub ▸ reduces_single (LLLStep.betaLolli (.bang WordLLL) _ pw hocc)) hl

/-- Closed `LLL2` word-fold combinator
`phaseWordStepLLL Q d f0 f1 : !WordLLL ⊸ §^{2 * d + 5} (ConfigLLL Q ⊸ ConfigLLL Q)`. -/
def phaseWordStepLLL (Q d : Nat) (f0 f1 : LLLTerm) : LLLTerm :=
  .lam (.bang WordLLL)
    (.app (liftParaFun WordLLL (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
        (wordToConfigFnLLL Q f0 f1) (2 * d + 4))
      (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) (.var 0))))

/-- `phaseWordStepLLL Q d f0 f1` has closed type
`!WordLLL ⊸ §^{2 * d + 5} (ConfigLLL Q ⊸ ConfigLLL Q)`. -/
theorem phaseWordStepLLL_hasType {Q : Nat} (d : Nat) {f0 f1 : LLLTerm}
    (hf0 : HasLLLType [] f0 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf1 : HasLLLType [] f1 (.lolli (ConfigLLL Q) (ConfigLLL Q))) :
    HasLLLType [] (phaseWordStepLLL Q d f0 f1)
      (.lolli (.bang WordLLL) (paraIter (2 * d + 5) (.lolli (ConfigLLL Q) (ConfigLLL Q)))) := by
  refine .lolliI ?_
  have h1 : HasLLLType [some (.bang WordLLL)] (.app (coerceBangToPara WordLLL) (.var 0))
      (paraIter 1 WordLLL) :=
    hasLLLType_closed_app_loc (coerceBangToPara_hasType WordLLL) (.var rfl)
  have h2 := hasLLLType_closed_app_loc (raiseWordPara_hasType 1 (2 * d + 2)) h1
  have h2' : HasLLLType [some (.bang WordLLL)]
      (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) (.var 0)))
      (paraIter (2 * d + 4) WordLLL) := by
    simpa [show 1 + (2 * d + 2 + 1) = 2 * d + 4 by omega] using h2
  have h3 := hasLLLType_closed_app_loc
    (liftParaFun_hasType (wordToConfigFnLLL_hasType hf0 hf1) (2 * d + 4)) h2'
  change HasLLLType [some (.bang WordLLL)] _
    (paraIter (2 * d + 4) (paraIter 1 (.lolli (ConfigLLL Q) (ConfigLLL Q)))) at h3
  rwa [paraIter_add, show 2 * d + 4 + 1 = 2 * d + 5 by omega] at h3

private theorem phaseWordStepLLL_spec {Q : Nat} (d : Nat) {f0 f1 : LLLTerm}
    {step0 step1 : ConfigState → ConfigState}
    (hf0 : HasLLLType [] f0 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf1 : HasLLLType [] f1 (.lolli (ConfigLLL Q) (ConfigLLL Q)))
    (hf0_spec : ∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
      RepresentsConfigLLL Q (step0 st) [] (.app f0 cfg))
    (hf1_spec : ∀ st cfg, closedAt 0 cfg = true → RepresentsConfigLLL Q st [] cfg →
      RepresentsConfigLLL Q (step1 st) [] (.app f1 cfg))
    {w : LLLWord} {pw : LLLTerm} (hcp : closedAt 0 pw = true)
    (hpw : EvalBangL 1 (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) [] pw) :
    EvalParaL (2 * d + 5)
      (ConfigFnSem Q (fun st => w.foldr (fun b s => cond b (step1 s) (step0 s)) st)) []
      (.app (phaseWordStepLLL Q d f0 f1) pw) := by
  have hP_inv : TagRenInv (fun _ u => closedAt 0 u = true ∧ RepresentsWordLLL w [] u) :=
    fun _ _ ρ u _ ⟨hcu, hu⟩ => by rw [rename_closed0 hcu ρ]; exact ⟨hcu, hu⟩
  have hpw1 : RepresentsWordPara 1 w (.app (coerceBangToPara WordLLL) pw) :=
    coerceBangToPara_eval hP_inv hpw
  have hcl1 : closedAt 0 (.app (coerceBangToPara WordLLL) pw) = true :=
    closedAt_app (hasLLLType_closed_zero (coerceBangToPara_hasType WordLLL)) hcp
  have hpw2 : EvalParaL (2 * d + 4) (fun _ x => closedAt 0 x = true ∧ RepresentsWordLLL w [] x) []
      (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) pw)) := by
    simpa [RepresentsWordPara, show 1 + (2 * d + 2 + 1) = 2 * d + 4 by omega] using
      raiseWordPara_spec 1 (2 * d + 2) hcl1 hpw1
  have hcl2 : closedAt 0 (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) pw)) = true :=
    closedAt_app (hasLLLType_closed_zero (raiseWordPara_hasType 1 (2 * d + 2))) hcl1
  have hl := evalParaL_lift_configFn (wordToConfigFnLLL_hasType hf0 hf1) hcl2
    (fun x hcx hx => wordToConfigFnLLL_spec hf0 hf1 hf0_spec hf1_spec hcx hx) hpw2
  have hcf_cl := hasLLLType_closed_zero
    (liftParaFun_hasType (wordToConfigFnLLL_hasType hf0 hf1) (2 * d + 4))
  have hrw_cl := hasLLLType_closed_zero (raiseWordPara_hasType 1 (2 * d + 2))
  have hcb_cl := hasLLLType_closed_zero (coerceBangToPara_hasType WordLLL)
  have hsub : substTop pw (match phaseWordStepLLL Q d f0 f1 with | .lam _ b => b | _ => .unitVal) =
      .app (liftParaFun WordLLL (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
          (wordToConfigFnLLL Q f0 f1) (2 * d + 4))
        (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) pw)) := by
    have hbody : (match phaseWordStepLLL Q d f0 f1 with | .lam _ b => b | _ => .unitVal) =
        .app (liftParaFun WordLLL (.para (.lolli (ConfigLLL Q) (ConfigLLL Q)))
            (wordToConfigFnLLL Q f0 f1) (2 * d + 4))
          (.app (raiseWordPara 1 (2 * d + 2)) (.app (coerceBangToPara WordLLL) (.var 0))) := rfl
    rw [hbody]
    simp [substTop, subst, subst_closed0 hcf_cl, subst_closed0 hrw_cl, subst_closed0 hcb_cl]
  have hocc : occCount 0 (match phaseWordStepLLL Q d f0 f1 with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
    simp [phaseWordStepLLL, occCount, occCount_eq_zero_closed_zero hcf_cl,
      occCount_eq_zero_closed_zero hrw_cl, occCount_eq_zero_closed_zero hcb_cl]
  exact evalParaL_backClosed (2 * d + 5) _ [] _ _
    (hsub ▸ reduces_single (LLLStep.betaLolli (.bang WordLLL) _ pw hocc)) hl

private theorem liftParaFun_configTrans {Q d : Nat}
    (trans : Nat → BinaryMachine.Symbol → ConfigAction Q)
    {st : ConfigState} {t : LLLTerm}
    (hct : closedAt 0 t = true) (ht : RepresentsConfigPara d Q st t) :
    RepresentsConfigPara d Q (evalConfigStep trans st)
      (.app (liftParaFun (ConfigLLL Q) (ConfigLLL Q) (configTransLLL Q trans) d) t) := by
  have hP : TagRenInv (fun _ x => closedAt 0 x = true ∧ RepresentsConfigLLL Q st [] x) :=
    fun _ _ ρ x _ ⟨hcx, hx⟩ => by rw [rename_closed0 hcx ρ]; exact ⟨hcx, hx⟩
  have hct_cl := hasLLLType_closed_zero (configTransLLL_hasType Q trans)
  exact liftParaFun_eval (configTransLLL_hasType Q trans) hP
    (Q := fun _ y => closedAt 0 y = true ∧ RepresentsConfigLLL Q (evalConfigStep trans st) [] y)
    (fun tg x _ hx => by
      obtain ⟨x', hrx, hcx', hx'⟩ := tagWrap_elim hx
      exact .step (reduces_appR hrx) (.base ⟨by simp [closedAt, hct_cl, hcx'],
        configTransLLL_spec trans hx'⟩))
    d [] t hct ht

/-- Closed `LLL2` normalizing extractor
`phaseExtractLLL Q d : §^{2 * d + 5} (ConfigLLL Q) ⊸ WordLLLAt (2 * d + 8)`. -/
def phaseExtractLLL (Q d : Nat) : LLLTerm :=
  .lam (paraIter (2 * d + 5) (ConfigLLL Q))
    (.app (wordParaToAtClean (2 * d + 6))
      (.app (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) (2 * d + 5)) (.var 0)))

/-- `phaseExtractLLL Q d` has closed type
`§^{2 * d + 5} (ConfigLLL Q) ⊸ WordLLLAt (2 * d + 8)`. -/
theorem phaseExtractLLL_hasType (Q d : Nat) :
    HasLLLType [] (phaseExtractLLL Q d) (.lolli (paraIter (2 * d + 5) (ConfigLLL Q)) (WordLLLAt (2 * d + 8))) := by
  refine .lolliI ?_
  have h1 := hasLLLType_closed_app_loc
    (liftParaFun_hasType (extractWordConfigLLL_hasType Q) (2 * d + 5))
    (.var (Γ := [some (paraIter (2 * d + 5) (ConfigLLL Q))]) (i := 0) rfl)
  change HasLLLType [some (paraIter (2 * d + 5) (ConfigLLL Q))] _
    (paraIter (2 * d + 5) (paraIter 1 WordLLL)) at h1
  rw [paraIter_add, show 2 * d + 5 + 1 = 2 * d + 6 by omega] at h1
  have h2 := hasLLLType_closed_app_loc (wordParaToAtClean_hasType (2 * d + 6)) h1
  simpa [show 2 * d + 6 + 2 = 2 * d + 8 by omega] using h2

private theorem phaseExtractLLL_spec {Q d : Nat} {st : ConfigState} {cTerm : LLLTerm}
    (hcc : closedAt 0 cTerm = true) (hc : RepresentsConfigPara (2 * d + 5) Q st cTerm) :
    ∃ nf, ReducesTo (.app (phaseExtractLLL Q d) cTerm) nf ∧ NormalForm LLLStep nf ∧
      decodeWordLLL nf = extractConfigBits st := by
  have hew := extractWordConfigPara_eval hcc hc
  have hcl_l : closedAt 0 (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) (2 * d + 5)) = true :=
    hasLLLType_closed_zero (liftParaFun_hasType (extractWordConfigLLL_hasType Q) (2 * d + 5))
  have hcl_w : closedAt 0 (wordParaToAtClean (2 * d + 6)) = true :=
    hasLLLType_closed_zero (wordParaToAtClean_hasType (2 * d + 6))
  have hcl_arg : closedAt 0
      (.app (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) (2 * d + 5)) cTerm) = true :=
    closedAt_app hcl_l hcc
  obtain ⟨nf, hr, hnf, hdec⟩ := wordParaToAtClean_decode (2 * d + 6) hcl_arg hew
  have hsub : substTop cTerm (match phaseExtractLLL Q d with | .lam _ b => b | _ => .unitVal) =
      .app (wordParaToAtClean (2 * d + 6))
        (.app (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) (2 * d + 5)) cTerm) := by
    have hbody : (match phaseExtractLLL Q d with | .lam _ b => b | _ => .unitVal) =
        .app (wordParaToAtClean (2 * d + 6))
          (.app (liftParaFun (ConfigLLL Q) (.para WordLLL) (extractWordConfigLLL Q) (2 * d + 5)) (.var 0)) := rfl
    rw [hbody]
    simp [substTop, subst, subst_closed0 hcl_w, subst_closed0 hcl_l]
  have hocc : occCount 0 (match phaseExtractLLL Q d with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
    simp [phaseExtractLLL, occCount, occCount_eq_zero_closed_zero hcl_w, occCount_eq_zero_closed_zero hcl_l]
  exact ⟨nf, reduces_trans (hsub ▸ reduces_single (LLLStep.betaLolli _ _ cTerm hocc)) hr, hnf, hdec⟩


/-! ## Section 3: Pure Three-Stack `BinaryMachine` Simulation Invariants -/

private theorem iter_moveRight_blanks (Q : Nat) :
    ∀ (n a b : Nat),
      Nat.iterate (evalConfigStep (transMoveRight Q)) n
        (0, List.replicate a none, none, List.replicate (b + n) none, []) =
      (0, List.replicate (a + n) none, none, List.replicate b none, [])
  | 0, a, b => by simp
  | n + 1, a, b => by
      rw [Function.iterate_succ_apply]
      have h1 : b + (n + 1) = (b + n) + 1 := by omega
      rw [h1, List.replicate_succ]
      change Nat.iterate (evalConfigStep (transMoveRight Q)) n
        (0, none :: List.replicate a none, none, List.replicate (b + n) none, []) = _
      have h2 := iter_moveRight_blanks Q n (a + 1) b
      simpa [List.replicate_succ, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using h2

private theorem foldr_pushInput (Q : Nat) (w : LLLWord) :
    ∀ (nL nR : Nat) (h : BinaryMachine.Symbol),
      w.length ≤ nL →
      w.foldr (fun b st => cond b (evalConfigStep (transPushInput Q true) st)
          (evalConfigStep (transPushInput Q false) st))
        (0, List.replicate nL none, h, List.replicate nR none, []) =
      match w with
      | [] => (0, List.replicate nL none, h, List.replicate nR none, [])
      | b₀ :: ws =>
          (0, List.replicate (nL - w.length) none, some b₀,
            ws.map some ++ h :: List.replicate nR none, []) := by
  induction w with
  | nil => intro _ _ _ _; rfl
  | cons b₀ ws ih =>
      intro nL nR h hlen
      simp only [List.length_cons] at hlen
      rw [List.foldr_cons, ih nL nR h (by omega)]
      have hsub : nL - ws.length = (nL - (ws.length + 1)) + 1 := by omega
      cases ws with
      | nil =>
          simp only [List.length_nil, Nat.sub_zero] at hsub
          rw [hsub, List.replicate_succ]
          cases b₀ <;> rfl
      | cons b₁ ws' =>
          simp only [List.length_cons] at hsub ⊢
          rw [hsub, List.replicate_succ]
          cases b₀ <;> rfl

private theorem bmStep_simulates (p : BinaryMachine.Program) :
    ∀ (t : Nat) (st : ConfigState) (bmc : BinaryMachine.Config),
      st.1 < max 1 p.length →
      st.2.2.2.2 = [] →
      t < st.2.1.length →
      (∃ R₀, st.2.2.2.1 = R₀ ++ List.replicate (t + 2) none) →
      BinaryMachine.toConfig (st.1, st.2.1, st.2.2.1, st.2.2.2.1) = BinaryMachine.toConfig bmc →
      let st' := Nat.iterate (evalConfigStep (transBMStep p)) t st
      let bmc' := (BinaryMachine.boundedRun p t bmc).1
      st'.1 < max 1 p.length ∧
      st'.2.2.2.2 = [] ∧
      st'.2.1.length + st'.2.2.2.1.length = st.2.1.length + st.2.2.2.1.length ∧
      (∃ R₀', st'.2.2.2.1 = R₀' ++ List.replicate 2 none) ∧
      BinaryMachine.toConfig (st'.1, st'.2.1, st'.2.2.1, st'.2.2.2.1) = BinaryMachine.toConfig bmc' := by
  intro t
  induction t with
  | zero =>
      intro st bmc hq hO _ ⟨R₀, hR⟩ hcfg
      refine ⟨hq, hO, rfl, ⟨R₀, hR⟩, ?_⟩
      simpa [BinaryMachine.boundedRun] using hcfg
  | succ t ih =>
      intro st bmc hq hO hL ⟨R₀, hR⟩ hcfg
      rcases st with ⟨q, L, h, R, Out⟩
      simp only at hq hO hL hR hcfg
      subst hO
      have hR_shift : R = (R₀ ++ [none]) ++ List.replicate (t + 2) none := by
        rw [hR, List.append_assoc, List.singleton_append, ← List.replicate_succ]
      have hq_lt2 : q < max 1 p.length + 2 := by omega
      have hL_lt : t < L.length := by omega
      let st1 := evalConfigStep (transBMStep p) (q, L, h, R, [])
      have hstep_eq :
          st1.1 < max 1 p.length ∧ st1.2.2.2.2 = [] ∧
          st1.2.1.length + st1.2.2.2.1.length = L.length + R.length ∧
          t < st1.2.1.length ∧ (∃ R₁, st1.2.2.2.1 = R₁ ++ List.replicate (t + 2) none) ∧
          BinaryMachine.toConfig (st1.1, st1.2.1, st1.2.2.1, st1.2.2.2.1) =
            BinaryMachine.toConfig (match BinaryMachine.step p bmc with | some c' => c' | none => bmc) := by
        have hstep_cfg : (BinaryMachine.step p (q, L, h, R)).map BinaryMachine.toConfig =
            (BinaryMachine.step p bmc).map BinaryMachine.toConfig := by
          rw [BinaryMachine.step_corresponds, BinaryMachine.step_corresponds, hcfg]
        dsimp only [st1, evalConfigStep, transBMStep]
        cases hlu : BinaryMachine.lookup p q h with
        | none =>
            have hsn : BinaryMachine.step p (q, L, h, R) = none := by simp [BinaryMachine.step, hlu]
            have hsn2 : BinaryMachine.step p bmc = none := by
              rw [hsn] at hstep_cfg
              cases hsb : BinaryMachine.step p bmc with
              | none => rfl
              | some _ => simp [hsb] at hstep_cfg
            rw [hsn2]
            refine ⟨by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2, hq],
              rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩, ?_⟩
            simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2] using hcfg
        | some ins =>
            rcases ins with ⟨q', op⟩
            by_cases hq' : q' < p.length
            · have hq'_m : q' < max 1 p.length := by omega
              simp only [hq', ↓reduceDIte]
              by_cases ho1 : op = 1
              · subst ho1
                simp only [↓reduceIte]
                cases L with
                | nil => simp at hL
                | cons l₀ L' =>
                    have hs1 : BinaryMachine.step p (q, l₀ :: L', h, R) = some (q', L', l₀, h :: R) := by
                      simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.left]
                    rw [hs1] at hstep_cfg
                    cases hsb : BinaryMachine.step p bmc with
                    | none => simp [hsb] at hstep_cfg
                    | some bmc1 =>
                        simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                        refine ⟨hq'_m, rfl, by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction]; omega,
                          by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] at hL ⊢; omega,
                          ⟨h :: (R₀ ++ [none]), ?_⟩, ?_⟩
                        · simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using
                            congrArg (h :: ·) hR_shift
                        · simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using hstep_cfg
              · by_cases ho2 : op = 2
                · subst ho2
                  simp only [ho1, ↓reduceIte]
                  have hR_ne : ∃ r₀ R', R = r₀ :: R' ∧ ∃ R₁, R' = R₁ ++ List.replicate (t + 2) none := by
                    cases R₀ with
                    | nil =>
                        refine ⟨none, List.replicate (t + 2) none, ?_, [], by simp⟩
                        simpa [List.replicate_succ] using hR
                    | cons r₀ R₀' =>
                        refine ⟨r₀, R₀' ++ List.replicate (t + 3) none, by simpa using hR, R₀' ++ [none], ?_⟩
                        rw [List.append_assoc, List.singleton_append, ← List.replicate_succ]
                  rcases hR_ne with ⟨r₀, R', rfl, R₁, hR₁⟩
                  have hs2 : BinaryMachine.step p (q, L, h, r₀ :: R') = some (q', h :: L, r₀, R') := by
                    simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.right]
                  rw [hs2] at hstep_cfg
                  cases hsb : BinaryMachine.step p bmc with
                  | none => simp [hsb] at hstep_cfg
                  | some bmc1 =>
                      simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                      refine ⟨hq'_m, rfl, by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction]; omega,
                        by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction]; omega,
                        ⟨R₁, hR₁⟩, by simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using hstep_cfg⟩
                · by_cases ho3 : op = 3
                  · subst ho3
                    simp only [ho1, ho2, ↓reduceIte]
                    have hs3 : BinaryMachine.step p (q, L, h, R) = some (q', L, none, R) := by
                      simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                    rw [hs3] at hstep_cfg
                    cases hsb : BinaryMachine.step p bmc with
                    | none => simp [hsb] at hstep_cfg
                    | some bmc1 =>
                        simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                        refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                          by simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using hstep_cfg⟩
                  · by_cases ho4 : op = 4
                    · subst ho4
                      simp only [ho1, ho2, ho3, ↓reduceIte]
                      have hs4 : BinaryMachine.step p (q, L, h, R) = some (q', L, some false, R) := by
                        simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                      rw [hs4] at hstep_cfg
                      cases hsb : BinaryMachine.step p bmc with
                      | none => simp [hsb] at hstep_cfg
                      | some bmc1 =>
                          simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                          refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                            by simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using hstep_cfg⟩
                    · by_cases ho5 : op = 5
                      · subst ho5
                        simp only [ho1, ho2, ho3, ho4, ↓reduceIte]
                        have hs5 : BinaryMachine.step p (q, L, h, R) = some (q', L, some true, R) := by
                          simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, BinaryMachine.write]
                        rw [hs5] at hstep_cfg
                        cases hsb : BinaryMachine.step p bmc with
                        | none => simp [hsb] at hstep_cfg
                        | some bmc1 =>
                            simp only [hsb, Option.map_some, Option.some.injEq] at hstep_cfg
                            refine ⟨hq'_m, rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩,
                              by simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction] using hstep_cfg⟩
                      · simp only [ho1, ho2, ho3, ho4, ho5, ↓reduceIte]
                        have hsn : BinaryMachine.step p (q, L, h, R) = none := by
                          simp [BinaryMachine.step, hlu, hq', BinaryMachine.action, ho1, ho2, ho3, ho4, ho5]
                        have hsn2 : BinaryMachine.step p bmc = none := by
                          rw [hsn] at hstep_cfg
                          cases hsb : BinaryMachine.step p bmc with
                          | none => rfl
                          | some _ => simp [hsb] at hstep_cfg
                        rw [hsn2]
                        refine ⟨by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2, hq],
                          rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩, ?_⟩
                        simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2] using hcfg
            · simp only [hq', ↓reduceDIte]
              have hsn : BinaryMachine.step p (q, L, h, R) = none := by simp [BinaryMachine.step, hlu, hq']
              have hsn2 : BinaryMachine.step p bmc = none := by
                rw [hsn] at hstep_cfg
                cases hsb : BinaryMachine.step p bmc with
                | none => rfl
                | some _ => simp [hsb] at hstep_cfg
              rw [hsn2]
              refine ⟨by simp [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2, hq],
                rfl, rfl, hL_lt, ⟨R₀ ++ [none], hR_shift⟩, ?_⟩
              simpa [evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, hq_lt2] using hcfg
      rcases hstep_eq with ⟨hq1, hO1, hlen1, hL1, hR1, hcfg1⟩
      rw [Function.iterate_succ_apply]
      have hbr_succ : (BinaryMachine.boundedRun p (t + 1) bmc).1 =
          (BinaryMachine.boundedRun p t
            (match BinaryMachine.step p bmc with | some c' => c' | none => bmc)).1 := by
        rw [BinaryMachine.boundedRun_eq, BinaryMachine.boundedRun_eq]
        simp only [ClockedSearch.run]
        cases hsb : BinaryMachine.step p bmc with
        | none =>
            have hst : ∀ m, (ClockedSearch.run (BinaryMachine.step p) m bmc).1 = bmc := by
              intro m
              induction m with
              | zero => rfl
              | succ m' _ => simp [ClockedSearch.run, hsb]
            rw [hst t]
        | some c' => rfl
      rw [hbr_succ]
      have hih := ih st1 (match BinaryMachine.step p bmc with | some c' => c' | none => bmc)
        hq1 hO1 hL1 hR1 hcfg1
      refine ⟨hih.1, hih.2.1, hih.2.2.1.trans hlen1, hih.2.2.2.1, hih.2.2.2.2⟩

private theorem evalTransducer_mono (p : BinaryMachine.Program) (w res : LLLWord) :
    ∀ fuel k : Nat, evalTransducer p w fuel = some res → evalTransducer p w (fuel + k) = some res
  | _, 0, h => h
  | fuel, k + 1, h => by
      have ih := evalTransducer_mono p w res fuel k h
      unfold evalTransducer at ih ⊢
      have hs : BinaryMachine.step p (BinaryMachine.boundedRun p (fuel + k) (BinaryMachine.initial w)).1 = none :=
        haltWordOutput_halts p _ ih
      rw [← Nat.add_assoc, BinaryMachine.boundedRun_succ]
      simp only [BinaryMachine.tick, hs]
      exact ih

private theorem iter_sweepOut_blank_exact (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol),
      R.length < m →
      Nat.iterate (evalConfigStep (transSweepOut Q)) m (Q + 1, L, h, R, Out) =
        (Q + 1, L, none, [], List.replicate R.length none ++ Out) := by
  intro m
  induction m with
  | zero => intro _ _ _ _ hm; omega
  | succ m ih =>
      intro L R Out h hm
      rw [Function.iterate_succ_apply]
      cases R with
      | nil =>
          have hst : evalConfigStep (transSweepOut Q) (Q + 1, L, h, [], Out) = (Q + 1, L, none, [], Out) := by
            simp [evalConfigStep, evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, transSweepOut]
          rw [hst]
          cases m with
          | zero => simp
          | succ m' => simpa using ih L [] Out none (by simp)
      | cons r₀ R' =>
          have hst : evalConfigStep (transSweepOut Q) (Q + 1, L, h, r₀ :: R', Out) =
              (Q + 1, L, r₀, R', none :: Out) := by
            simp [evalConfigStep, evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, transSweepOut]
          rw [hst]
          have h1 := ih L R' (none :: Out) r₀ (by simpa using hm)
          rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]
          rfl

private theorem iter_sweepOut_copy (Q : Nat) (out : LLLWord) :
    ∀ (m : Nat) (L rest Out : List BinaryMachine.Symbol) (h : BinaryMachine.Symbol) (R : List BinaryMachine.Symbol),
      h :: R = out.map some ++ none :: rest →
      R.length < m →
      Nat.iterate (evalConfigStep (transSweepOut Q)) m (Q, L, h, R, Out) =
        (Q + 1, L, none, [], List.replicate rest.length none ++ out.reverse.map some ++ Out) := by
  induction out with
  | nil =>
      intro m L rest Out h R hEq hm
      simp only [List.map_nil, List.nil_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      cases m with
      | zero => omega
      | succ m' =>
          rw [Function.iterate_succ_apply]
          cases R with
          | nil =>
              have hst : evalConfigStep (transSweepOut Q) (Q, L, none, [], Out) = (Q + 1, L, none, [], Out) := by
                simp [evalConfigStep, evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, transSweepOut]
              rw [hst]
              cases m' with
              | zero => simp
              | succ m'' => simpa using iter_sweepOut_blank_exact Q (m'' + 1) L [] Out none (by simp)
          | cons r₀ rest' =>
              have hst : evalConfigStep (transSweepOut Q) (Q, L, none, r₀ :: rest', Out) =
                  (Q + 1, L, r₀, rest', none :: Out) := by
                simp [evalConfigStep, evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, transSweepOut]
              rw [hst]
              have h1 := iter_sweepOut_blank_exact Q m' L rest' (none :: Out) r₀ (by simpa using hm)
              rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]
              simp
  | cons b bs ih =>
      intro m L rest Out h R hEq hm
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hEq
      rcases hEq with ⟨rfl, rfl⟩
      cases m with
      | zero => omega
      | succ m' =>
          rw [Function.iterate_succ_apply]
          cases htail : bs.map some ++ none :: rest with
          | nil => simp at htail
          | cons r₀ R' =>
              have hst : evalConfigStep (transSweepOut Q) (Q, L, some b, r₀ :: R', Out) =
                  (Q, L, r₀, R', some b :: Out) := by
                simp [evalConfigStep, evalConfigAction, PNP.SoftLinearLogic.evalConfigAction, transSweepOut]
              rw [hst]
              have hlen : R'.length < m' := by
                have := congrArg List.length htail
                simp at this hm
                omega
              have hrec := ih m' L rest (some b :: Out) r₀ R' htail.symm hlen
              simpa [List.reverse_cons, List.map_append, List.append_assoc] using hrec

private theorem iter_clearLeft_exact (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (q : Nat),
      L.length ≤ m →
      Nat.iterate (evalConfigStep (transClearLeft Q)) m (q, L, none, R, Out) =
        (if m = 0 then q else 0, [], none, List.replicate L.length none ++ R, Out) := by
  intro m
  induction m with
  | zero =>
      intro L R Out q hL
      have : L = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp
  | succ m ih =>
      intro L R Out q hL
      rw [Function.iterate_succ_apply]
      cases L with
      | nil =>
          have hst : evalConfigStep (transClearLeft Q) (q, [], none, R, Out) = (0, [], none, R, Out) := rfl
          rw [hst]
          have h1 := ih [] R Out 0 (by simp)
          cases m with
          | zero => simp [h1]
          | succ m' => simpa using h1
      | cons l₀ L' =>
          have hst : evalConfigStep (transClearLeft Q) (q, l₀ :: L', none, R, Out) =
              (0, L', none, none :: R, Out) := rfl
          rw [hst]
          have h1 := ih L' (none :: R) Out 0 (by simpa using hL)
          rw [h1, List.length_cons, List.replicate_succ', List.append_assoc]
          cases m <;> rfl

private theorem iter_revOut_all (Q : Nat) :
    ∀ (m : Nat) (L R Out : List BinaryMachine.Symbol) (q : Nat),
      Out.length ≤ m →
      Nat.iterate (evalConfigStep (transRevOut Q)) m (q, L, none, R, Out) =
        (if m = 0 then q else 0, Out.reverse ++ L, none, R, []) := by
  intro m
  induction m with
  | zero =>
      intro L R Out q hO
      have : Out = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst this
      simp
  | succ m ih =>
      intro L R Out q hO
      rw [Function.iterate_succ_apply]
      cases Out with
      | nil =>
          have hst : evalConfigStep (transRevOut Q) (q, L, none, R, []) = (0, L, none, R, []) := rfl
          rw [hst]
          have h1 := ih L R [] 0 (by simp)
          cases m with
          | zero => simp [h1]
          | succ m' => simpa using h1
      | cons o₀ Out' =>
          have hst : evalConfigStep (transRevOut Q) (q, L, none, R, o₀ :: Out') =
              (0, o₀ :: L, none, R, Out') := rfl
          rw [hst]
          have h1 := ih (o₀ :: L) R Out' 0 (by simpa using hO)
          rw [h1, List.reverse_cons, List.append_assoc]
          cases m <;> rfl

private theorem readTapePrefix_eq_split :
    ∀ (xs : List BinaryMachine.Symbol), none ∈ xs →
      ∃ rest, xs = (readTapePrefix xs).map some ++ none :: rest
  | [], h => by simp at h
  | none :: rest, _ => ⟨rest, by simp [readTapePrefix]⟩
  | some b :: xs, h => by
      have hmem : none ∈ xs := by
        simp only [List.mem_cons] at h
        rcases h with h | h
        · cases h
        · exact h
      obtain ⟨rest, hr⟩ := readTapePrefix_eq_split xs hmem
      refine ⟨rest, ?_⟩
      simp only [readTapePrefix, List.map_cons, List.cons_append, List.cons.injEq, true_and]
      exact hr

private theorem getI_replicate_none (m i : Nat) :
    (List.replicate m (none : BinaryMachine.Symbol)).getI i = none := by
  induction m generalizing i with
  | zero => rfl
  | succ m ih => cases i with | zero => rfl | succ i => exact ih i

private theorem getI_append_replicate_none (xs : List BinaryMachine.Symbol) (m i : Nat) :
    (xs ++ List.replicate m none).getI i = xs.getI i := by
  induction xs generalizing i with
  | nil => exact getI_replicate_none m i
  | cons x xs ih => cases i with | zero => rfl | succ i => exact ih i

private theorem listBlank_mk_append_replicate_none (xs : List BinaryMachine.Symbol) (m : Nat) :
    Turing.ListBlank.mk (xs ++ List.replicate m none) = Turing.ListBlank.mk xs := by
  apply Turing.ListBlank.ext
  intro i
  simp only [Turing.ListBlank.nth_mk]
  exact getI_append_replicate_none xs m i

private theorem filterMap_id_replicate_none (n : Nat) :
    (List.replicate n (none : BinaryMachine.Symbol)).filterMap id = [] := by
  induction n with
  | zero => rfl
  | succ n ih => simp

private theorem filterMap_id_map_some (w : LLLWord) :
    (w.map (some : Bool → BinaryMachine.Symbol)).filterMap id = w := by
  induction w with
  | nil => rfl
  | cons b ws ih => simp

private theorem pushInput_init_props (Q Qt N_pad P_sim : Nat) (w : LLLWord)
    (hQ : 0 < Q) (hP : P_sim + w.length + 2 ≤ N_pad) :
    let st2 := w.foldr (fun b st => cond b (evalConfigStep (transPushInput Qt true) st)
        (evalConfigStep (transPushInput Qt false) st))
      (0, List.replicate N_pad none, none, List.replicate N_pad none, [])
    st2.1 < Q ∧ st2.2.2.2.2 = [] ∧ st2.2.1.length + st2.2.2.2.1.length = 2 * N_pad ∧
    P_sim < st2.2.1.length ∧ (∃ R₀, st2.2.2.2.1 = R₀ ++ List.replicate N_pad none) ∧
    BinaryMachine.toConfig (st2.1, st2.2.1, st2.2.2.1, st2.2.2.2.1) =
      BinaryMachine.toConfig (BinaryMachine.initial w) := by
  intro st2
  have hfold := foldr_pushInput Qt w N_pad N_pad none (by omega)
  dsimp only [st2]
  rw [hfold]
  cases w with
  | nil =>
      refine ⟨hQ, rfl, by simp [List.length_replicate]; omega, by simp; omega, ⟨[], by simp⟩, ?_⟩
      have hL0 : Turing.ListBlank.mk (List.replicate N_pad (none : BinaryMachine.Symbol)) =
          Turing.ListBlank.mk [] := by simpa using listBlank_mk_append_replicate_none [] N_pad
      simp [BinaryMachine.toConfig, BinaryMachine.initial, BinaryMachine.toTape, hL0]
  | cons b₀ ws =>
      simp only [List.length_cons] at hP
      refine ⟨hQ, rfl,
        by simp only [List.length_replicate, List.length_append, List.length_map, List.length_cons]; omega,
        by simp only [List.length_replicate, List.length_cons]; omega,
        ⟨ws.map some ++ [none], by simp [List.append_assoc]⟩, ?_⟩
      have hL0 : Turing.ListBlank.mk (List.replicate (N_pad - (ws.length + 1)) (none : BinaryMachine.Symbol)) =
          Turing.ListBlank.mk [] := by
        simpa using listBlank_mk_append_replicate_none [] (N_pad - (ws.length + 1))
      have hR0 : Turing.ListBlank.mk (ws.map some ++ none :: List.replicate N_pad none) =
          Turing.ListBlank.mk (ws.map some) := by
        rw [← List.replicate_succ]
        exact listBlank_mk_append_replicate_none (ws.map some) (N_pad + 1)
      simp [BinaryMachine.toConfig, BinaryMachine.initial, BinaryMachine.toTape, hL0, hR0]


/-! ## Section 4: `bmProgramLLL` Compilation and Completeness (`FP → LLL2`) -/

private def bmInnerBodyLLL (p : BinaryMachine.Program) (c d : Nat) : LLLTerm :=
  let Q := max 1 p.length
  let Qt := Q + 2
  let D := 2 * d + 5
  let sMR := phaseClockStepLLL Qt (c + 2) (d + 1) (transMoveRight Qt)
  let sPI := phaseWordStepLLL Qt d
    (configTransLLL Qt (transPushInput Qt false))
    (configTransLLL Qt (transPushInput Qt true))
  let sBM := phaseBMStepLLL p c d
  let sSS := liftParaFun (ConfigLLL Qt) (ConfigLLL Qt) (configTransLLL Qt (transStartSweep Q)) D
  let sSW := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transSweepOut Q)
  let sCL := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transClearLeft Qt)
  let sRO := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transRevOut Qt)
  let c0 := LLLTerm.app (phaseInitLLL Qt c d) (.var 6)
  let c1 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sMR (.var 5))) c0
  let c2 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sPI (.var 4))) c1
  let c3 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sBM (.var 3))) c2
  let c4 := LLLTerm.app sSS c3
  let c5 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sSW (.var 2))) c4
  let c6 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sCL (.var 1))) c5
  let c7 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sRO (.var 0))) c6
  .app (phaseExtractLLL Qt d) c7

/-- Seven-input curried compiler body `bmInnerLLL p c d : (!WordLLL)^7 ⊸ WordLLLAt (2 * d + 8)`
implementing all phases of a polynomial-time `BinaryMachine` transducer at uniform `§`-depth
`2 * d + 5`. -/
def bmInnerLLL (p : BinaryMachine.Program) (c d : Nat) : LLLTerm :=
  wrapLams (List.replicate 7 (.bang WordLLL)) (bmInnerBodyLLL p c d)

private theorem bmInnerBodyLLL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasLLLType (List.replicate 7 (some (.bang WordLLL))) (bmInnerBodyLLL p c d) (WordLLLAt (2 * d + 8)) := by
  let Q := max 1 p.length
  let Qt := Q + 2
  let D := 2 * d + 5
  let W1 := LLLTy.bang WordLLL
  let C := ConfigLLL Qt
  let CF := paraIter D (.lolli C C)
  let CP := paraIter D C
  have hd25 : 2 * (d + 1) + 3 = D := by omega
  let Γ : LinCtx := List.replicate 7 (some W1)
  have hlen : Γ.length = 7 := rfl
  have hv := fun i (hi : i < 7) => hasLLLType_mask_var_loc Γ (· == i) i W1
    (by
      dsimp only [Γ]
      rw [List.getElem?_replicate]
      simp [hi]) (fun _ _ => rfl)
  have hstep : ∀ (m₁ m₂ : Nat → Bool) {u v : LLLTerm} {X Y : LLLTy},
      (∀ i < 7, m₁ i = true → m₂ i = false) →
      HasLLLType (maskCtx Γ m₁) u (.lolli X Y) → HasLLLType (maskCtx Γ m₂) v X →
      HasLLLType (maskCtx Γ (fun i => m₁ i || m₂ i)) (.app u v) Y :=
    fun m₁ m₂ _ _ _ _ hd hu hv' =>
      .lolliE (ctxSplit_mask_loc Γ m₁ m₂ _ (by rw [hlen]; exact hd) (fun _ _ => rfl)) hu hv'
  have hsMR : HasLLLType [] (phaseClockStepLLL Qt (c + 2) (d + 1) (transMoveRight Qt)) (.lolli W1 CF) := by
    simpa [W1, CF, hd25] using phaseClockStepLLL_hasType Qt (c + 2) (d + 1) (transMoveRight Qt)
  have hsPI : HasLLLType [] (phaseWordStepLLL Qt d (configTransLLL Qt (transPushInput Qt false))
      (configTransLLL Qt (transPushInput Qt true))) (.lolli W1 CF) :=
    phaseWordStepLLL_hasType d (configTransLLL_hasType Qt (transPushInput Qt false))
      (configTransLLL_hasType Qt (transPushInput Qt true))
  have hsBM : HasLLLType [] (phaseBMStepLLL p c d) (.lolli W1 CF) := phaseBMStepLLL_hasType p c d
  have hsSS : HasLLLType [] (liftParaFun C C (configTransLLL Qt (transStartSweep Q)) D) (.lolli CP CP) :=
    liftParaFun_hasType (configTransLLL_hasType Qt (transStartSweep Q)) D
  have hsSW : HasLLLType [] (phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transSweepOut Q)) (.lolli W1 CF) := by
    simpa [W1, CF, hd25] using phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transSweepOut Q)
  have hsCL : HasLLLType [] (phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transClearLeft Qt)) (.lolli W1 CF) := by
    simpa [W1, CF, hd25] using phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transClearLeft Qt)
  have hsRO : HasLLLType [] (phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transRevOut Qt)) (.lolli W1 CF) := by
    simpa [W1, CF, hd25] using phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transRevOut Qt)
  have hseq := seqConfigParaLLL_hasType Qt D
  have hc0 : HasLLLType (maskCtx Γ (· == 6)) _ CP :=
    hasLLLType_closed_app_loc (phaseInitLLL_hasType Qt c d) (hv 6 (by decide))
  have hc1 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsMR (hv 5 (by decide)))) hc0
  have hc2 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsPI (hv 4 (by decide)))) hc1
  have hc3 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsBM (hv 3 (by decide)))) hc2
  have hc4 := hasLLLType_closed_app_loc hsSS hc3
  have hc5 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsSW (hv 2 (by decide)))) hc4
  have hc6 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsCL (hv 1 (by decide)))) hc5
  have hc7 := hstep _ _ (by decide)
    (hasLLLType_closed_app_loc hseq (hasLLLType_closed_app_loc hsRO (hv 0 (by decide)))) hc6
  have hext := hasLLLType_closed_app_loc (phaseExtractLLL_hasType Qt d) hc7
  have heq : maskCtx Γ (fun i => i == 0 || (i == 1 || (i == 2 || (i == 3 ||
      (i == 4 || (i == 5 || i == 6)))))) = Γ := by
    rw [← maskCtx_allTrue_loc Γ]
    rfl
  rw [heq] at hext
  exact hext

/-- `bmInnerLLL p c d` has closed curried linear type `iterLolli 7 (!WordLLL) (WordLLLAt (2 * d + 8))`. -/
theorem bmInnerLLL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasLLLType [] (bmInnerLLL p c d) (iterLolli 7 (.bang WordLLL) (WordLLLAt (2 * d + 8))) :=
  hasLLLType_wrapLams_bangWord_ctx 7 [] (bmInnerBodyLLL p c d) (WordLLLAt (2 * d + 8))
    (by simpa [List.append_nil] using bmInnerBodyLLL_hasType p c d)

/-- Full `LLL2` compiler for a clocked `BinaryMachine` transducer `(p, c, d)`:
`bmProgramLLL p c d : !WordLLL ⊸ WordLLLAt (2 * d + 8)` (`d_in = 1`). -/
def bmProgramLLL (p : BinaryMachine.Program) (c d : Nat) : LLLTerm :=
  .lam (.bang WordLLL)
    (.app (.app (dupBangAppN WordLLL (WordLLLAt (2 * d + 8)) 6) (bmInnerLLL p c d)) (.var 0))

/-- `bmProgramLLL p c d` has closed linear type `!WordLLL ⊸ WordLLLAt (2 * d + 8)`. -/
theorem bmProgramLLL_hasType (p : BinaryMachine.Program) (c d : Nat) :
    HasLLLType [] (bmProgramLLL p c d) (.lolli (bangIter 1 WordLLL) (WordLLLAt (2 * d + 8))) :=
  .lolliI (hasLLLType_closed_app_loc
    (hasLLLType_closed_app_loc (dupBangAppN_hasType WordLLL (WordLLLAt (2 * d + 8)) 6) (bmInnerLLL_hasType p c d))
    (.var rfl))

/-- **Completeness (`FP → LLL2`, Girard 1998 / Asperti–Roversi 2002):**
Every deterministic polynomial-time `BinaryMachine` transducer function `F` (`BMPolyTimeFn F`)
is computable by a closed `LLL2` proof term at input depth `d_in = 1` (`InLLLComputable F`). -/
theorem bmPolyTimeFn_to_inLLLComputable (F : LLLWord → LLLWord) (hF : BMPolyTimeFn F) :
    InLLLComputable F := by
  rcases hF with ⟨⟨p, c, d, hspec⟩⟩
  let Q := max 1 p.length
  let Qt := Q + 2
  let D := 2 * d + 5
  refine ⟨1, 2 * d + 8, bmProgramLLL p c d, bmProgramLLL_hasType p c d, fun w => ?_⟩
  let u := LLLTerm.lightProm none (encodeWordLLL w)
  have hcw : closedAt 0 (encodeWordLLL w) = true := hasLLLType_closed_zero (encodeWordLLL_hasType w)
  have hcu : closedAt 0 u = true := by simp [u, closedAt, closedAtOpt]
  have hpw : EvalBangL 1 (fun _ x => closedAt 0 x = true ∧ RepresentsWordLLL w [] x) [] u :=
    evalBangL1_promoteWordLLL1 w
  let sMR := phaseClockStepLLL Qt (c + 2) (d + 1) (transMoveRight Qt)
  let sPI := phaseWordStepLLL Qt d
    (configTransLLL Qt (transPushInput Qt false))
    (configTransLLL Qt (transPushInput Qt true))
  let sBM := phaseBMStepLLL p c d
  let sSS := liftParaFun (ConfigLLL Qt) (ConfigLLL Qt) (configTransLLL Qt (transStartSweep Q)) D
  let sSW := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transSweepOut Q)
  let sCL := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transClearLeft Qt)
  let sRO := phaseClockStepLLL Qt (2 * c + 5) (d + 1) (transRevOut Qt)
  let c0 := LLLTerm.app (phaseInitLLL Qt c d) u
  let c1 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sMR u)) c0
  let c2 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sPI u)) c1
  let c3 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sBM u)) c2
  let c4 := LLLTerm.app sSS c3
  let c5 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sSW u)) c4
  let c6 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sCL u)) c5
  let c7 := LLLTerm.app (.app (seqConfigParaLLL Qt D) (.app sRO u)) c6
  -- Closedness of phase combinators
  have hbi_cl : closedAt 0 (bmInnerLLL p c d) = true := hasLLLType_closed_zero (bmInnerLLL_hasType p c d)
  have hinit_cl := hasLLLType_closed_zero (phaseInitLLL_hasType Qt c d)
  have hsMR_cl := hasLLLType_closed_zero (phaseClockStepLLL_hasType Qt (c + 2) (d + 1) (transMoveRight Qt))
  have hsPI_cl := hasLLLType_closed_zero (phaseWordStepLLL_hasType d
    (configTransLLL_hasType Qt (transPushInput Qt false))
    (configTransLLL_hasType Qt (transPushInput Qt true)))
  have hsBM_cl := hasLLLType_closed_zero (phaseBMStepLLL_hasType p c d)
  have hsSS_cl := hasLLLType_closed_zero (liftParaFun_hasType (configTransLLL_hasType Qt (transStartSweep Q)) D)
  have hsSW_cl := hasLLLType_closed_zero (phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transSweepOut Q))
  have hsCL_cl := hasLLLType_closed_zero (phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transClearLeft Qt))
  have hsRO_cl := hasLLLType_closed_zero (phaseClockStepLLL_hasType Qt (2 * c + 5) (d + 1) (transRevOut Qt))
  have hseq_cl := hasLLLType_closed_zero (seqConfigParaLLL_hasType Qt D)
  have hext_cl := hasLLLType_closed_zero (phaseExtractLLL_hasType Qt d)
  -- Top-level reduction to `.app (phaseExtractLLL Qt d) c7`
  have hr_top : ReducesTo (.app (bmProgramLLL p c d) (promoteWordLLL 1 w)) (.app (phaseExtractLLL Qt d) c7) := by
    have hdba_cl := hasLLLType_closed_zero (dupBangAppN_hasType WordLLL (WordLLLAt (2 * d + 8)) 6)
    have hocc_bm : occCount 0 (match bmProgramLLL p c d with | .lam _ b => b | _ => .unitVal) ≤ 1 := by
      simp [bmProgramLLL, occCount, occCount_eq_zero_closed_zero hdba_cl, occCount_eq_zero_closed_zero hbi_cl]
    have hsub_bm : substTop u (match bmProgramLLL p c d with | .lam _ b => b | _ => .unitVal) =
        .app (.app (dupBangAppN WordLLL (WordLLLAt (2 * d + 8)) 6) (bmInnerLLL p c d)) u := by
      have hbody : (match bmProgramLLL p c d with | .lam _ b => b | _ => .unitVal) =
          .app (.app (dupBangAppN WordLLL (WordLLLAt (2 * d + 8)) 6) (bmInnerLLL p c d)) (.var 0) := rfl
      rw [hbody]
      simp [substTop, subst, subst_closed0 hdba_cl, subst_closed0 hbi_cl]
    have hb1 := hsub_bm ▸ reduces_single (LLLStep.betaLolli (.bang WordLLL) _ u hocc_bm)
    have hb2 := dupBangAppN_red WordLLL (WordLLLAt (2 * d + 8)) 6 (bmInnerLLL p c d) (encodeWordLLL w) hbi_cl hcw
    have hb3 := appArgs_wrapLams_red (List.replicate 7 u) (List.replicate 7 (.bang WordLLL))
      (bmInnerBodyLLL p c d) (by simp) fun i hi => by
        have hocc := (hasLLLType_occ_closed.1 (bmInnerBodyLLL_hasType p c d)).1 i
        have hi7 : i < 7 := by simpa using hi
        simp only [List.getElem?_replicate, hi7, ↓reduceIte, lllSlotWt] at hocc
        exact hocc
    have hsub_all : substPrefix (List.replicate 7 u).reverse (bmInnerBodyLLL p c d) =
        .app (phaseExtractLLL Qt d) c7 := by
      simp only [List.reverse_replicate]
      simp only [bmInnerBodyLLL, substPrefix, subst, subst_closed0 hsBM_cl, List.length_replicate]
      simp only [show (0 : Nat) < 7 by omega, show (1 : Nat) < 7 by omega, show (2 : Nat) < 7 by omega,
        show (3 : Nat) < 7 by omega, show (4 : Nat) < 7 by omega, show (5 : Nat) < 7 by omega,
        show (6 : Nat) < 7 by omega, ↓reduceDIte, List.getElem_replicate]
      rfl
    exact reduces_trans (reduces_trans hb1 hb2) (hsub_all ▸ hb3)
  -- Closedness of intermediate terms `c0..c7`
  have hc0_cl : closedAt 0 c0 = true := closedAt_app hinit_cl hcu
  have hsMR_u_cl : closedAt 0 (.app sMR u) = true := closedAt_app hsMR_cl hcu
  have hc1_cl : closedAt 0 c1 = true := closedAt_app (closedAt_app hseq_cl hsMR_u_cl) hc0_cl
  have hsPI_u_cl : closedAt 0 (.app sPI u) = true := closedAt_app hsPI_cl hcu
  have hc2_cl : closedAt 0 c2 = true := closedAt_app (closedAt_app hseq_cl hsPI_u_cl) hc1_cl
  have hsBM_u_cl : closedAt 0 (.app sBM u) = true := closedAt_app hsBM_cl hcu
  have hc3_cl : closedAt 0 c3 = true := closedAt_app (closedAt_app hseq_cl hsBM_u_cl) hc2_cl
  have hc4_cl : closedAt 0 c4 = true := closedAt_app hsSS_cl hc3_cl
  have hsSW_u_cl : closedAt 0 (.app sSW u) = true := closedAt_app hsSW_cl hcu
  have hc5_cl : closedAt 0 c5 = true := closedAt_app (closedAt_app hseq_cl hsSW_u_cl) hc4_cl
  have hsCL_u_cl : closedAt 0 (.app sCL u) = true := closedAt_app hsCL_cl hcu
  have hc6_cl : closedAt 0 c6 = true := closedAt_app (closedAt_app hseq_cl hsCL_u_cl) hc5_cl
  have hsRO_u_cl : closedAt 0 (.app sRO u) = true := closedAt_app hsRO_cl hcu
  have hc7_cl : closedAt 0 c7 = true := closedAt_app (closedAt_app hseq_cl hsRO_u_cl) hc6_cl
  -- Arithmetic size bounds
  let X := pow2iter d (w.length + 1)
  let Y := pow2iter (d + 1) (w.length + 1)
  let N_sim := c * (w.length + 1) ^ d
  let P_sim := c * X
  let N_pad := (c + 2) * Y
  let M_sw := (2 * c + 5) * Y
  have hX_ge_len : w.length + 1 ≤ X := id_le_pow2iter d (w.length + 1)
  have hY_eq : Y = (X + 1) * (X + 1) := rfl
  have hP_pad_ge : P_sim + w.length + 2 ≤ N_pad := by
    have h1 : X + 1 ≤ Y := by rw [hY_eq]; nlinarith
    have h2 : X ≤ Y := by omega
    have h3 : c * X ≤ c * Y := Nat.mul_le_mul_left c h2
    dsimp only [P_sim, N_pad]
    nlinarith
  have hM_sw_ge : 2 * N_pad + 1 ≤ M_sw := by
    dsimp only [M_sw, N_pad]
    nlinarith
  have hN_le_P : N_sim ≤ P_sim := (polyClockLLL_spec c d hcu hpw).1
  have h0_lt : 0 < max 1 Qt := by dsimp only [Qt]; omega
  have hd25 : 2 * (d + 1) + 3 = D := by omega
  -- Phase 0: initRightPaddedConfigLLL
  have hr_c0 : RepresentsConfigPara D Qt (0, [], none, List.replicate (N_pad + N_pad) none, []) c0 := by
    have h := phaseInitLLL_spec Qt c d hcu hpw
    have hmul : (2 * c + 4) * Y = N_pad + N_pad := by dsimp only [N_pad]; ring
    rwa [show (2 * c + 4) * pow2iter (d + 1) (w.length + 1) = (2 * c + 4) * Y by rfl, hmul] at h
  -- Phase 1: moveRight × N_pad
  have hr_c1 : RepresentsConfigPara D Qt (0, List.replicate N_pad none, none, List.replicate N_pad none, []) c1 := by
    have hfn := phaseClockStepLLL_spec Qt (c + 2) (d + 1) (transMoveRight Qt) hcu hpw
    rw [hd25] at hfn
    have hres := seqConfigParaLLL_eval hsMR_u_cl hc0_cl hfn hr_c0
    have hst := iter_moveRight_blanks Qt N_pad 0 N_pad
    simp only [Nat.zero_add] at hst
    exact hst ▸ hres
  -- Phase 2: pushInput via foldr
  let st2 := w.foldr (fun b st => cond b (evalConfigStep (transPushInput Qt true) st)
      (evalConfigStep (transPushInput Qt false) st))
    (0, List.replicate N_pad none, none, List.replicate N_pad none, [])
  have hr_c2 : RepresentsConfigPara D Qt st2 c2 := by
    have hfn := phaseWordStepLLL_spec d
      (configTransLLL_hasType Qt (transPushInput Qt false))
      (configTransLLL_hasType Qt (transPushInput Qt true))
      (fun st cfg _ hcfg => configTransLLL_spec (transPushInput Qt false) hcfg)
      (fun st cfg _ hcfg => configTransLLL_spec (transPushInput Qt true) hcfg)
      hcu hpw
    exact seqConfigParaLLL_eval hsPI_u_cl hc1_cl hfn hr_c1
  rcases pushInput_init_props Q Qt N_pad P_sim w (by dsimp only [Q]; omega) hP_pad_ge with
    ⟨hst2_q, hst2_out, hst2_len, hst2_L, ⟨R₀_in, hst2_R⟩, hst2_cfg⟩
  -- Phase 3: BinaryMachine simulation × P_sim
  let st3 := Nat.iterate (evalConfigStep (transBMStep p)) P_sim st2
  have hr_c3 : RepresentsConfigPara D Qt st3 c3 := by
    have hfn := phaseBMStepLLL_spec p c d hcu hpw
    exact seqConfigParaLLL_eval hsBM_u_cl hc2_cl hfn hr_c2
  have hbm3 := bmStep_simulates p P_sim st2 (BinaryMachine.initial w)
    hst2_q hst2_out hst2_L
    ⟨R₀_in ++ List.replicate (N_pad - (P_sim + 2)) none, by
      rw [hst2_R, List.append_assoc, ← List.replicate_add, Nat.sub_add_cancel (by omega)]⟩
    hst2_cfg
  rcases hbm3 with ⟨hq_sim, hO_sim, hlen_sim, ⟨R₀_sim, hR_sim⟩, hcfg_sim⟩
  have hev_p : evalTransducer p w P_sim = some (F w) := by
    have h1 := evalTransducer_mono p w (F w) N_sim (P_sim - N_sim) (hspec w)
    rwa [Nat.add_sub_of_le hN_le_P] at h1
  have htw_eq : tapeWord (st3.2.1, st3.2.2.1, st3.2.2.2.1) = F w := by
    unfold evalTransducer haltWordOutput at hev_p
    have htw1 := tapeWord_of_toConfig_eq hcfg_sim
    cases hih : isHaltConfig p (BinaryMachine.boundedRun p P_sim (BinaryMachine.initial w)).1 with
    | false => simp [hih] at hev_p
    | true =>
        simp only [hih, ↓reduceIte, Option.some.injEq] at hev_p
        exact htw1.trans hev_p
  have hmem_none : none ∈ st3.2.2.1 :: st3.2.2.2.1 := by
    rw [hR_sim]
    simp [List.replicate_succ]
  obtain ⟨rest_sw, hsplit_sw⟩ := readTapePrefix_eq_split (st3.2.2.1 :: st3.2.2.2.1) hmem_none
  have hrtp : readTapePrefix (st3.2.2.1 :: st3.2.2.2.1) = F w := htw_eq
  rw [hrtp] at hsplit_sw
  -- Phase 4: startSweep
  have hr_c4 : RepresentsConfigPara D Qt (Q, st3.2.1, st3.2.2.1, st3.2.2.2.1, []) c4 := by
    have h := liftParaFun_configTrans (transStartSweep Q) hc3_cl hr_c3
    have heq : evalConfigStep (transStartSweep Q) st3 = (Q, st3.2.1, st3.2.2.1, st3.2.2.2.1, []) := by
      change (Q, st3.2.1, st3.2.2.1, st3.2.2.2.1, st3.2.2.2.2) = _
      rw [hO_sim]
    exact heq ▸ h
  -- Phase 5: sweepOut × M_sw
  have hsim_sum : st3.2.1.length + st3.2.2.2.1.length = 2 * N_pad := hlen_sim.trans hst2_len
  have hR_lt : st3.2.2.2.1.length < M_sw := by omega
  let st5 : ConfigState :=
    (Q + 1, st3.2.1, none, [], List.replicate rest_sw.length none ++ (F w).reverse.map some)
  have hr_c5 : RepresentsConfigPara D Qt st5 c5 := by
    have hfn := phaseClockStepLLL_spec Qt (2 * c + 5) (d + 1) (transSweepOut Q) hcu hpw
    rw [hd25] at hfn
    have hres := seqConfigParaLLL_eval hsSW_u_cl hc4_cl hfn hr_c4
    have hsw := iter_sweepOut_copy Q (F w) M_sw st3.2.1 rest_sw [] st3.2.2.1 st3.2.2.2.1 hsplit_sw hR_lt
    simp only [List.append_nil] at hsw
    dsimp only [st5]
    exact hsw ▸ hres
  -- Phase 6: clearLeft × M_sw
  have hL_le : st3.2.1.length ≤ M_sw := by omega
  let st6 : ConfigState :=
    (0, [], none, List.replicate st3.2.1.length none,
      List.replicate rest_sw.length none ++ (F w).reverse.map some)
  have hr_c6 : RepresentsConfigPara D Qt st6 c6 := by
    have hfn := phaseClockStepLLL_spec Qt (2 * c + 5) (d + 1) (transClearLeft Qt) hcu hpw
    rw [hd25] at hfn
    have hres : RepresentsConfigPara D Qt ((evalConfigStep (transClearLeft Qt))^[M_sw]
        (Q + 1, st3.2.1, none, [], List.replicate rest_sw.length none ++ (F w).reverse.map some)) c6 :=
      seqConfigParaLLL_eval hsCL_u_cl hc5_cl hfn hr_c5
    have hcl := iter_clearLeft_exact Qt M_sw st3.2.1 []
      (List.replicate rest_sw.length none ++ (F w).reverse.map some) (Q + 1) hL_le
    simp only [show M_sw ≠ 0 by omega, ↓reduceIte, List.append_nil] at hcl
    dsimp only [st6]
    exact hcl ▸ hres
  -- Phase 7: revOut × M_sw
  have hOut_le : (List.replicate rest_sw.length none ++ (F w).reverse.map some).length ≤ M_sw := by
    have hlen_sp := congrArg List.length hsplit_sw
    simp only [List.length_cons, List.length_append, List.length_map, List.length_replicate,
      List.length_reverse] at hlen_sp ⊢
    omega
  let st7 : ConfigState :=
    (0, (F w).map some ++ List.replicate rest_sw.length none, none, List.replicate st3.2.1.length none, [])
  have hr_c7 : RepresentsConfigPara D Qt st7 c7 := by
    have hfn := phaseClockStepLLL_spec Qt (2 * c + 5) (d + 1) (transRevOut Qt) hcu hpw
    rw [hd25] at hfn
    have hres : RepresentsConfigPara D Qt ((evalConfigStep (transRevOut Qt))^[M_sw]
        (0, [], none, List.replicate st3.2.1.length none,
          List.replicate rest_sw.length none ++ (F w).reverse.map some)) c7 :=
      seqConfigParaLLL_eval hsRO_u_cl hc6_cl hfn hr_c6
    have hro := iter_revOut_all Qt M_sw [] (List.replicate st3.2.1.length none)
      (List.replicate rest_sw.length none ++ (F w).reverse.map some) 0 hOut_le
    simp only [show M_sw ≠ 0 by omega, ↓reduceIte, List.append_nil, List.reverse_append,
      ← List.map_reverse, List.reverse_reverse, List.reverse_replicate] at hro
    dsimp only [st7]
    exact hro ▸ hres
  -- Normalize extractor on `c7` and decode `extractConfigBits st7 = F w`
  obtain ⟨nf, hr_ext, hnf, hdec⟩ := phaseExtractLLL_spec hc7_cl hr_c7
  obtain ⟨k, hsteps⟩ := reduces_trans hr_top hr_ext
  have hbits : extractConfigBits st7 = F w := by
    simp only [extractConfigBits, st7, List.filterMap_append, filterMap_id_map_some,
      filterMap_id_replicate_none, List.filterMap_nil, List.append_nil]
  exact ⟨nf, k, hsteps, hnf, hdec.trans hbits⟩


/-! ## Section 5: `LLL2 = SLL2 = FP` Three-Way Equivalence and Girard Synthesis -/

/-- **Girard's Light Linear Logic Characterization of Polynomial Time (`LLL2 = FP`,
Girard 1998, Information & Computation 143(2); Asperti–Roversi 2002, TOCL 3(1)):**
A binary word function `F : LLLWord → LLLWord` is computable by a closed second-order Light
Linear / Light Affine Logic (`LLL2`) proof term if and only if it is computable in deterministic
polynomial time by a physical `BinaryMachine` (`BMPolyTimeFn F`). -/
theorem girard_light_linear_logic_iff_fp (F : LLLWord → LLLWord) :
    InLLLComputable F ↔ BMPolyTimeFn F :=
  ⟨inLLLComputable_to_bmPolyTimeFn F, bmPolyTimeFn_to_inLLLComputable F⟩

/-- Exact equivalence between second-order Light Linear Logic (`LLL2`) and Yves Lafont's (2004)
second-order Soft Linear Logic (`SLL2`): `InLLLComputable F ↔ InSLLComputable F`. -/
theorem lll2_iff_sll2 (F : LLLWord → LLLWord) :
    InLLLComputable F ↔ PNP.SoftLinearLogic.InSLLComputable F :=
  (girard_light_linear_logic_iff_fp F).trans (PNP.SoftLinearLogic.lafont_soft_linear_logic_iff_fp F).symm

/-- Exact three-way characterization `LLL2 = SLL2 = FP` for binary word functions
`F : LLLWord → LLLWord`. -/
theorem lll2_sll2_fp_three_way_equiv (F : LLLWord → LLLWord) :
    (InLLLComputable F ↔ PNP.SoftLinearLogic.InSLLComputable F) ∧
    (PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
    (InLLLComputable F ↔ BMPolyTimeFn F) :=
  ⟨lll2_iff_sll2 F, PNP.SoftLinearLogic.lafont_soft_linear_logic_iff_fp F,
    girard_light_linear_logic_iff_fp F⟩

/-- **Combined Girard (1998) & Asperti–Roversi (2002) `LLL2 = SLL2 = FP` Synthesis Theorem:**
1. Exact three-way equivalence `InLLLComputable F ↔ InSLLComputable F` and
   `InLLLComputable F ↔ BMPolyTimeFn F` (plus `InSLLComputable F ↔ BMPolyTimeFn F`) across all
   binary word functions `F : LLLWord → LLLWord`;
2. Confluence (`lllSteps_confluent`) of `LLL2` reduction;
3. Girard's contraction-rank-independent `(2 * S) ^ (2 ^ (d + 1))` polynomial strong
   normalization bound for every well-typed `LLL2` term;
4. Exponential separation between `LLL2` (`≤ 1`-premise `!`-promotion) and `ELL2`
   (multi-premise `!`-promotion): `twoPremiseBangTy` is uninhabited in `LLL2` yet inhabited in
   `ELL2`, and multi-premise `!`-promotion yields `2 ^ n` reduction steps from size `≤ 13 * n + 20`
   and box depth `≤ 1`. -/
theorem girard_lll2_fp_synthesis :
    (∀ F : LLLWord → LLLWord,
      (InLLLComputable F ↔ PNP.SoftLinearLogic.InSLLComputable F) ∧
      (PNP.SoftLinearLogic.InSLLComputable F ↔ BMPolyTimeFn F) ∧
      (InLLLComputable F ↔ BMPolyTimeFn F)) ∧
    Confluent LLLSteps ∧
    (∀ {Γ : LinCtx} {t : LLLTerm} {A : LLLTy},
      HasLLLType Γ t A →
        ∃ nf n, LLLSteps t n nf ∧ NormalForm LLLStep nf ∧
          n ≤ (2 * termSize t) ^ (2 ^ (boxDepth t + 1))) ∧
    ((¬ ∃ t : LLLTerm, HasLLLType [] t twoPremiseBangTy) ∧
      HasELLType [] ellTwoPremiseBang twoPremiseBangTy ∧
      ∀ n : Nat,
        ellBoxDepth (ellRunExp n) ≤ 1 ∧
        ellTermSize (ellRunExp n) ≤ 13 * n + 20 ∧
        HasELLType [] (ellRunExp n) (.bang expBitTy) ∧
        (∃ nf m, ELLSteps (ellRunExp n) m nf ∧ NormalForm ELLStep nf) ∧
        (∀ nf m, ELLSteps (ellRunExp n) m nf → NormalForm ELLStep nf → 2 ^ n ≤ m)) :=
  ⟨lll2_sll2_fp_three_way_equiv, lllSteps_confluent,
   fun ht => lll_poly_normalization_bound ht,
   ⟨lll_cannot_type_twoPremiseBang, ell_types_twoPremiseBang,
    multiPremise_bang_yields_exponential_blowup⟩⟩

end PNP.LightLinearLogic
