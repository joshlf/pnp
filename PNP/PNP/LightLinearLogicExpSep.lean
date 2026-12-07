/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicBound

/-!
# Intuitionistic Light Linear Logic (`LLL2`): `ELL2` Exponential Step Lower Bound

This file proves the strict semantic step lower bound for `ELL2` (`HasStrictELL` + `SemRel`),
establishing that multi-premise `!`-promotion yields constant-depth (`ellBoxDepth ≤ 1`),
linear-size (`O(n)`) witnesses `ellRunExp n` taking `≥ 2^n` `ELLStep` reductions to every
normal form (`multiPremise_bang_yields_exponential_blowup`, completing the `LLL2` vs `ELL2`
exponential separation alongside Girard 1998, Asperti–Roversi 2002, and Lafont 2004).
-/

namespace PNP.LightLinearLogic

section ExpSeparation

private theorem allNone_split_ell {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    AllNone Γ → AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h
      cases he with
      | none => exact ih h
      | left _ => exact False.elim h
      | right _ => exact False.elim h

private theorem allNone_getElem?_ell {Γ : LinCtx} (hn : AllNone Γ) :
    ∀ {i : Nat} {A : LLLTy}, Γ[i]? ≠ some (some A) := by
  induction Γ with
  | nil => intro i A h; simp at h
  | cons x xs ih =>
      intro i A h
      cases x with
      | none => cases i with | zero => simp at h | succ n => exact ih hn h
      | some _ => exact False.elim hn


private inductive StrictSingleton : LinCtx → Nat → LLLTy → Prop where
  | head {Γ : LinCtx} {A : LLLTy} : AllNone Γ → StrictSingleton (some A :: Γ) 0 A
  | tail {Γ : LinCtx} {i : Nat} {A : LLLTy} :
      StrictSingleton Γ i A → StrictSingleton (none :: Γ) (i + 1) A

@[reducible] private def Sem : LLLTy → Type
  | .lolli A B => Sem A → Sem B
  | .bang A => Sem A
  | .tvar _ | .one | .tensor _ _ | .oplus _ _ | .para _ | .forallTy _ => Nat

private abbrev SemEnv := Nat → ∀ T : LLLTy, Sem T

@[reducible] private def semZero : ∀ A : LLLTy, Sem A
  | .lolli _ B => fun _ => semZero B
  | .bang A => semZero A
  | .tvar _ | .one | .tensor _ _ | .oplus _ _ | .para _ | .forallTy _ => 0

@[reducible] private def semNat : ∀ A : LLLTy, Sem A → Nat
  | .one, n => n
  | .oplus _ _, n => n
  | _, _ => 0

private def envCons {A : LLLTy} (u : Sem A) (ρ : SemEnv) : SemEnv
  | 0, T => if h : T = A then h ▸ u else semZero T
  | n + 1, T => ρ n T

private def envInsert (k : Nat) {A : LLLTy} (u : Sem A) (ρ : SemEnv) (x : Nat) (T : LLLTy) : Sem T :=
  if x < k then ρ x T
  else if _ : x = k then if hT : T = A then hT ▸ u else semZero T
  else ρ (x - 1) T

private def isBangTy : LLLTy → Bool
  | .bang _ => true
  | _ => false

private def AllBangCtx : LinCtx → Prop
  | [] => True
  | none :: Γ => AllBangCtx Γ
  | some (.bang _) :: Γ => AllBangCtx Γ
  | some _ :: _ => False

private def noOneResult : LLLTy → Bool
  | .one => false
  | .lolli _ B => noOneResult B
  | _ => true

private def NoOneCtx : LinCtx → Prop
  | [] => True
  | none :: Γ => NoOneCtx Γ
  | some A :: Γ => noOneResult A = true ∧ NoOneCtx Γ

mutual
  private def hasUnit : ELLTerm → Bool
    | .unitVal => true
    | .letUnit s b | .app s b | .pair s b | .letPair s b | .weakenBang s b | .contractBang s b =>
        hasUnit s || hasUnit b
    | .lam _ b | .inl _ b | .inr _ b | .tLam b | .tApp b _ => hasUnit b
    | .caseSum env s u₁ u₂ => hasUnitList env || hasUnit s || hasUnit u₁ || hasUnit u₂
    | .ellBang args b => hasUnitList args || hasUnit b
    | .var _ => false

  private def hasUnitList : List ELLTerm → Bool
    | [] => false
    | t :: ts => hasUnit t || hasUnitList ts
end

mutual
  private inductive HasStrictELL : LinCtx → ELLTerm → (A : LLLTy) → (SemEnv → Sem A) → Prop where
    | var {Γ : LinCtx} {i : Nat} {A : LLLTy} :
        StrictSingleton Γ i A → HasStrictELL Γ (.var i) A (fun ρ => ρ i A)
    | unitI {Γ : LinCtx} : AllNone Γ → HasStrictELL Γ .unitVal .one (fun _ => 0)
    | lam {Γ : LinCtx} {A B : LLLTy} {b : ELLTerm} {vb : SemEnv → Sem B} :
        noOneResult A = true →
        HasStrictELL (some A :: Γ) b B vb →
        HasStrictELL Γ (.lam A b) (.lolli A B) (fun ρ x => vb (envCons x ρ))
    | app {Γ₁ Γ₂ Γ : LinCtx} {A B : LLLTy} {f a : ELLTerm}
        {vf : SemEnv → Sem (.lolli A B)} {va : SemEnv → Sem A} :
        CtxSplit Γ₁ Γ₂ Γ → HasStrictELL Γ₁ f (.lolli A B) vf → HasStrictELL Γ₂ a A va →
        (isBangTy B = true → AllBangCtx Γ) →
        (isBangTy A = true → AllBangCtx Γ₂ ∧ hasUnit a = false) →
        HasStrictELL Γ (.app f a) B (fun ρ => vf ρ (va ρ))
    | inl {Γ : LinCtx} {A B : LLLTy} {v : ELLTerm} {vv : SemEnv → Sem A} :
        HasStrictELL Γ v A vv → HasStrictELL Γ (.inl B v) (.oplus A B) (fun ρ => semNat A (vv ρ))
    | inr {Γ : LinCtx} {A B : LLLTy} {v : ELLTerm} {vv : SemEnv → Sem B} :
        HasStrictELL Γ v B vv → HasStrictELL Γ (.inr A v) (.oplus A B) (fun ρ => semNat B (vv ρ))
    | caseId {Γ : LinCtx} {s : ELLTerm} {vs : SemEnv → Sem (.oplus .one .one)} :
        HasStrictELL Γ s (.oplus .one .one) vs →
        HasStrictELL Γ (.caseSum [] s (.inl .one (.var 0)) (.inr .one (.var 0))) (.oplus .one .one) (fun ρ => vs ρ + 1)
    | bangI {Γ : LinCtx} {As : List LLLTy} {B : LLLTy} {args : List ELLTerm} {b : ELLTerm}
        {vargs : SemEnv → SemEnv} {vb : SemEnv → Sem B} :
        AllBangCtx Γ → HasStrictELLList Γ args As vargs →
        HasStrictELL (As.map some) b B vb → NoOneCtx (As.map some) →
        hasUnitList args = false →
        HasStrictELL Γ (.ellBang args b) (.bang B) (fun ρ => vb (vargs ρ))
    | contract {Γ₁ Γ₂ Γ : LinCtx} {A C : LLLTy} {s b : ELLTerm}
        {vs : SemEnv → Sem (.bang A)} {vb : SemEnv → Sem C} :
        CtxSplit Γ₁ Γ₂ Γ → AllBangCtx Γ₁ → HasStrictELL Γ₁ s (.bang A) vs →
        HasStrictELL (some (.bang A) :: some (.bang A) :: Γ₂) b C vb →
        hasUnit s = false →
        HasStrictELL Γ (.contractBang s b) C
          (fun ρ => vb (envCons (A := .bang A) (vs ρ) (envCons (A := .bang A) (vs ρ) ρ)))

  private inductive HasStrictELLList : LinCtx → List ELLTerm → List LLLTy → (SemEnv → SemEnv) → Prop where
    | nil {Γ : LinCtx} : AllNone Γ → HasStrictELLList Γ [] [] (fun _ _ T => semZero T)
    | cons {Γ₁ Γ₂ Γ : LinCtx} {t : ELLTerm} {ts : List ELLTerm} {A : LLLTy} {As : List LLLTy}
        {vt : SemEnv → Sem (.bang A)} {vts : SemEnv → SemEnv} :
        CtxSplit Γ₁ Γ₂ Γ → HasStrictELL Γ₁ t (.bang A) vt → HasStrictELLList Γ₂ ts As vts →
        HasStrictELLList Γ (t :: ts) (A :: As) (fun ρ => envCons (A := A) (vt ρ) (vts ρ))
end

private def strictSlotWt : Option (Option LLLTy) → Nat
  | some (some _) => 1
  | _ => 0

private theorem strictSlotWt_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) (x : Nat) :
    strictSlotWt (Γ₁[x]?) + strictSlotWt (Γ₂[x]?) = strictSlotWt (Γ[x]?) := by
  induction hsp generalizing x with
  | nil => simp [strictSlotWt]
  | cons he _ ih => cases x with
    | zero => cases he <;> simp [strictSlotWt]
    | succ n => simpa using ih n

private theorem strictSingleton_occ {Γ : LinCtx} {i : Nat} {A : LLLTy}
    (h : StrictSingleton Γ i A) :
    (∀ x, (if x == i then 1 else 0) = strictSlotWt (Γ[x]?)) ∧ i < Γ.length := by
  induction h with
  | head hn =>
      refine ⟨fun x => ?_, Nat.zero_lt_succ _⟩
      cases x with
      | zero => simp [strictSlotWt]
      | succ n =>
          simp only [List.getElem?_cons_succ, beq_iff_eq, Nat.add_one_ne_zero, ↓reduceIte]
          cases hg : (_ : LinCtx)[n]? with
          | none => rfl
          | some o => cases o with
            | none => rfl | some B => exact False.elim (allNone_getElem?_ell hn hg)
  | tail _ ih =>
      refine ⟨fun x => ?_, Nat.succ_lt_succ ih.2⟩
      cases x with | zero => simp [strictSlotWt] | succ n => simpa using ih.1 n

mutual
  private theorem hasStrictELL_occ_closed :
      ∀ {Γ : LinCtx} {t : ELLTerm} {A : LLLTy} {vt : SemEnv → Sem A},
        HasStrictELL Γ t A vt →
        (∀ x, ellOccCount x t = strictSlotWt (Γ[x]?)) ∧ ellClosedAt Γ.length t = true
    | _, _, _, _, .var h =>
        let hi := strictSingleton_occ h
        ⟨fun x => by simpa [ellOccCount] using hi.1 x, by simp [ellClosedAt, hi.2]⟩
    | Γ, _, _, _, .unitI hn => ⟨fun x => by
        cases hg : Γ[x]? with
        | none => rfl | some o => cases o with | none => rfl | some B => exact False.elim (allNone_getElem?_ell hn hg),
      rfl⟩
    | _, _, _, _, .lam _ hb => by
        have ihb := hasStrictELL_occ_closed hb
        exact ⟨fun x => by simpa [ellOccCount] using ihb.1 (x + 1), by simpa [ellClosedAt] using ihb.2⟩
    | _, _, _, _, .app hsp hf ha _ _ => by
        have ihf := hasStrictELL_occ_closed hf; have iha := hasStrictELL_occ_closed ha; have hl := hsp.length_eq
        exact ⟨fun x => by
            have := ihf.1 x; have := iha.1 x; have := strictSlotWt_split hsp x
            simp only [ellOccCount]; omega,
          by simp only [ellClosedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihf.2, hl.2 ▸ iha.2⟩⟩
    | _, _, _, _, .inl hv => by simpa [ellOccCount, ellClosedAt] using hasStrictELL_occ_closed hv
    | _, _, _, _, .inr hv => by simpa [ellOccCount, ellClosedAt] using hasStrictELL_occ_closed hv
    | _, _, _, _, .caseId hs => by
        simpa [ellOccCount, ellOccCountList, ellClosedAt, ellClosedAtList] using hasStrictELL_occ_closed hs
    | _, _, _, _, .bangI _ hargs _ _ _ => hasStrictELLList_occ_closed hargs
    | _, _, _, _, .contract hsp _ hs hb _ => by
        have ihs := hasStrictELL_occ_closed hs; have ihb := hasStrictELL_occ_closed hb; have hl := hsp.length_eq
        refine ⟨fun x => ?_,
          by simp only [ellClosedAt, Bool.and_eq_true]; exact ⟨hl.1 ▸ ihs.2, by simpa [hl.2] using ihb.2⟩⟩
        have := ihs.1 x; have hb' := ihb.1 (x + 2); simp only [List.getElem?_cons_succ] at hb'
        have := strictSlotWt_split hsp x; simp only [ellOccCount]; omega

  private theorem hasStrictELLList_occ_closed :
      ∀ {Γ : LinCtx} {ts : List ELLTerm} {As : List LLLTy} {vts : SemEnv → SemEnv},
        HasStrictELLList Γ ts As vts →
        (∀ x, ellOccCountList x ts = strictSlotWt (Γ[x]?)) ∧ ellClosedAtList Γ.length ts = true
    | Γ, _, _, _, .nil hn => ⟨fun x => by
        cases hg : Γ[x]? with
        | none => rfl | some o => cases o with | none => rfl | some B => exact False.elim (allNone_getElem?_ell hn hg),
      rfl⟩
    | _, _, _, _, .cons hsp ht hts => by
        have hlt := hasStrictELL_occ_closed ht; have ih := hasStrictELLList_occ_closed hts; have hl := hsp.length_eq
        refine ⟨fun x => ?_, by simp only [ellClosedAtList, Bool.and_eq_true]; exact ⟨hl.1 ▸ hlt.2, hl.2 ▸ ih.2⟩⟩
        have := hlt.1 x; have := ih.1 x; have := strictSlotWt_split hsp x; simp only [ellOccCountList]; omega
end

private def ctxInsertNone : Nat → LinCtx → LinCtx
  | 0, Γ => none :: Γ
  | _ + 1, [] => [none]
  | k + 1, x :: Γ => x :: ctxInsertNone k Γ

private def insertRen (k x : Nat) : Nat := if x < k then x else x + 1

private theorem allNone_ctxInsertNone : ∀ (k : Nat) {Γ : LinCtx}, AllNone Γ → AllNone (ctxInsertNone k Γ)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, none :: _, h => allNone_ctxInsertNone k h
  | _ + 1, some _ :: _, h => False.elim h

private theorem allBangCtx_ctxInsertNone : ∀ (k : Nat) {Γ : LinCtx}, AllBangCtx Γ → AllBangCtx (ctxInsertNone k Γ)
  | 0, _, h => h
  | _ + 1, [], _ => trivial
  | k + 1, none :: _, h => allBangCtx_ctxInsertNone k h
  | k + 1, some A :: _, h => by cases A with | bang _ => exact allBangCtx_ctxInsertNone k h | _ => exact False.elim h

private theorem ctxSplit_ctxInsertNone : ∀ (k : Nat) {Γ₁ Γ₂ Γ : LinCtx},
    CtxSplit Γ₁ Γ₂ Γ → CtxSplit (ctxInsertNone k Γ₁) (ctxInsertNone k Γ₂) (ctxInsertNone k Γ)
  | 0, _, _, _, h => .cons .none h
  | _ + 1, _, _, _, .nil => .cons .none .nil
  | k + 1, _, _, _, .cons he h => .cons he (ctxSplit_ctxInsertNone k h)

private theorem strictSingleton_ctxInsertNone : ∀ (k : Nat) {Γ : LinCtx} {i : Nat} {A : LLLTy},
    StrictSingleton Γ i A → StrictSingleton (ctxInsertNone k Γ) (insertRen k i) A
  | 0, _, _, _, h => .tail h
  | _ + 1, _ :: _, 0, _, .head hn => .head (allNone_ctxInsertNone _ hn)
  | k + 1, none :: _, i + 1, _, .tail h => by
      have hih := strictSingleton_ctxInsertNone k h
      have heq : insertRen (k + 1) (i + 1) = insertRen k i + 1 := by
        simp only [insertRen]; by_cases hi : i < k <;> simp [hi]
      rw [heq]; exact .tail hih

mutual
  private theorem hasUnit_ellRename : ∀ (ρ : Nat → Nat) (t : ELLTerm), hasUnit (ellRename ρ t) = hasUnit t
    | _, .var _ => rfl
    | _, .unitVal => rfl
    | ρ, .letUnit s b | ρ, .app s b | ρ, .pair s b | ρ, .letPair s b | ρ, .weakenBang s b | ρ, .contractBang s b => by
        simp [ellRename, hasUnit, hasUnit_ellRename _ s, hasUnit_ellRename _ b]
    | ρ, .lam _ b | ρ, .inl _ b | ρ, .inr _ b | ρ, .tLam b | ρ, .tApp b _ => by
        simp [ellRename, hasUnit, hasUnit_ellRename _ b]
    | ρ, .caseSum env s u₁ u₂ => by simp [ellRename, hasUnit, hasUnitList_ellRename ρ env, hasUnit_ellRename ρ s]
    | ρ, .ellBang args b => by simp [ellRename, hasUnit, hasUnitList_ellRename ρ args]

  private theorem hasUnitList_ellRename : ∀ (ρ : Nat → Nat) (ts : List ELLTerm),
      hasUnitList (ellRenameList ρ ts) = hasUnitList ts
    | _, [] => rfl
    | ρ, t :: ts => by simp [ellRenameList, hasUnitList, hasUnit_ellRename ρ t, hasUnitList_ellRename ρ ts]
end

mutual
  private theorem ellRename_congr : ∀ (ρ₁ ρ₂ : Nat → Nat), (∀ x, ρ₁ x = ρ₂ x) →
      ∀ t : ELLTerm, ellRename ρ₁ t = ellRename ρ₂ t
    | _, _, h, .var _ => congrArg ELLTerm.var (h _)
    | _, _, _, .unitVal => rfl
    | ρ₁, ρ₂, h, .letUnit s b => by simp [ellRename, ellRename_congr ρ₁ ρ₂ h s, ellRename_congr ρ₁ ρ₂ h b]
    | ρ₁, ρ₂, h, .lam _ b =>
        congrArg (ELLTerm.lam _) (ellRename_congr (liftRen 1 ρ₁) (liftRen 1 ρ₂)
          (fun | 0 => rfl | n + 1 => congrArg (· + 1) (h n)) b)
    | ρ₁, ρ₂, h, .app f a => by simp [ellRename, ellRename_congr ρ₁ ρ₂ h f, ellRename_congr ρ₁ ρ₂ h a]
    | ρ₁, ρ₂, h, .pair a b => by simp [ellRename, ellRename_congr ρ₁ ρ₂ h a, ellRename_congr ρ₁ ρ₂ h b]
    | ρ₁, ρ₂, h, .letPair s b => by
        simp only [ellRename, ellRename_congr ρ₁ ρ₂ h s]
        exact congrArg (ELLTerm.letPair _) (ellRename_congr (liftRen 2 ρ₁) (liftRen 2 ρ₂)
          (fun x => by by_cases hx : x < 2 <;> simp [liftRen, hx, h]) b)
    | ρ₁, ρ₂, h, .inl _ v => congrArg (ELLTerm.inl _) (ellRename_congr ρ₁ ρ₂ h v)
    | ρ₁, ρ₂, h, .inr _ v => congrArg (ELLTerm.inr _) (ellRename_congr ρ₁ ρ₂ h v)
    | ρ₁, ρ₂, h, .caseSum env s _ _ => by simp [ellRename, ellRenameList_congr ρ₁ ρ₂ h env, ellRename_congr ρ₁ ρ₂ h s]
    | ρ₁, ρ₂, h, .tLam b => congrArg ELLTerm.tLam (ellRename_congr ρ₁ ρ₂ h b)
    | ρ₁, ρ₂, h, .tApp f _ => congrArg (ELLTerm.tApp · _) (ellRename_congr ρ₁ ρ₂ h f)
    | ρ₁, ρ₂, h, .ellBang args _ => by simp [ellRename, ellRenameList_congr ρ₁ ρ₂ h args]
    | ρ₁, ρ₂, h, .weakenBang s b => by simp [ellRename, ellRename_congr ρ₁ ρ₂ h s, ellRename_congr ρ₁ ρ₂ h b]
    | ρ₁, ρ₂, h, .contractBang s b => by
        simp only [ellRename, ellRename_congr ρ₁ ρ₂ h s]
        exact congrArg (ELLTerm.contractBang _) (ellRename_congr (liftRen 2 ρ₁) (liftRen 2 ρ₂)
          (fun x => by by_cases hx : x < 2 <;> simp [liftRen, hx, h]) b)

  private theorem ellRenameList_congr : ∀ (ρ₁ ρ₂ : Nat → Nat), (∀ x, ρ₁ x = ρ₂ x) →
      ∀ ts : List ELLTerm, ellRenameList ρ₁ ts = ellRenameList ρ₂ ts
    | _, _, _, [] => rfl
    | ρ₁, ρ₂, h, t :: ts => by simp [ellRenameList, ellRename_congr ρ₁ ρ₂ h t, ellRenameList_congr ρ₁ ρ₂ h ts]
end

private theorem envCons_ren {A : LLLTy} (u : Sem A) (ρ : SemEnv) (k : Nat) :
    (fun x T => envCons u ρ (insertRen (k + 1) x) T) = envCons u (fun x T => ρ (insertRen k x) T) := by
  funext x T
  cases x with
  | zero => rfl
  | succ n =>
      simp only [insertRen]
      by_cases hn : n < k <;> simp [hn, show (n + 1 < k + 1) ↔ n < k by omega, envCons]

private theorem envCons_ren2 {A B : LLLTy} (u₁ : Sem A) (u₂ : Sem B) (ρ : SemEnv) (k : Nat) :
    (fun x T => envCons u₁ (envCons u₂ ρ) (insertRen (k + 2) x) T) =
    envCons u₁ (envCons u₂ (fun x T => ρ (insertRen k x) T)) := by
  rw [envCons_ren u₁ _ (k + 1), envCons_ren u₂ ρ k]

mutual
  private theorem hasStrictELL_insertNone :
      ∀ {Γ : LinCtx} {t : ELLTerm} {A : LLLTy} {vt : SemEnv → Sem A} (k : Nat),
        HasStrictELL Γ t A vt →
        HasStrictELL (ctxInsertNone k Γ) (ellRename (insertRen k) t) A (fun ρ => vt (fun x T => ρ (insertRen k x) T))
    | _, _, _, _, k, .var h => .var (strictSingleton_ctxInsertNone k h)
    | _, _, _, _, k, .unitI hn => .unitI (allNone_ctxInsertNone k hn)
    | _, _, _, _, k, @HasStrictELL.lam _ A B b vb ho hb => by
        have hr := ellRename_congr (liftRen 1 (insertRen k)) (insertRen (k + 1)) (fun
          | 0 => rfl
          | n + 1 => by simp only [liftRen, insertRen]; by_cases hn : n < k <;> simp [hn, Nat.succ_lt_succ_iff]) b
        have hfn : (fun ρ (x : Sem A) => vb (envCons x (fun y T => ρ (insertRen k y) T))) =
            (fun ρ (x : Sem A) => vb (fun y T => envCons x ρ (insertRen (k + 1) y) T)) :=
          funext fun ρ => funext fun x => congrArg vb (envCons_ren x ρ k).symm
        rw [ellRename, hr, hfn]
        exact .lam ho (hasStrictELL_insertNone (k + 1) hb)
    | _, _, _, _, k, .app hsp hf ha h1 h2 =>
        .app (ctxSplit_ctxInsertNone k hsp) (hasStrictELL_insertNone k hf) (hasStrictELL_insertNone k ha)
          (fun hb => allBangCtx_ctxInsertNone k (h1 hb))
          (fun ha' => ⟨allBangCtx_ctxInsertNone k (h2 ha').1, by rw [hasUnit_ellRename]; exact (h2 ha').2⟩)
    | _, _, _, _, k, .inl hv => .inl (hasStrictELL_insertNone k hv)
    | _, _, _, _, k, .inr hv => .inr (hasStrictELL_insertNone k hv)
    | _, _, _, _, k, .caseId hs => .caseId (hasStrictELL_insertNone k hs)
    | _, _, _, _, k, .bangI hba hargs hb hno hu =>
        .bangI (allBangCtx_ctxInsertNone k hba) (hasStrictELLList_insertNone k hargs) hb hno
          (by rw [hasUnitList_ellRename]; exact hu)
    | _, _, _, _, k, @HasStrictELL.contract _ _ _ A _ _ b vs vb hsp hba hs hb hu => by
        have hr := ellRename_congr (liftRen 2 (insertRen k)) (insertRen (k + 2)) (fun x => by
          simp only [liftRen, insertRen]
          by_cases hx2 : x < 2
          · simp [hx2, show x < k + 2 by omega]
          · by_cases hxk : x - 2 < k
            · simp [hx2, hxk, show x < k + 2 by omega]; omega
            · simp [hx2, hxk, show ¬ x < k + 2 by omega]; omega) b
        have hfn : (fun ρ => vb (envCons (A := .bang A) (vs (fun y T => ρ (insertRen k y) T))
              (envCons (A := .bang A) (vs (fun y T => ρ (insertRen k y) T)) (fun y T => ρ (insertRen k y) T)))) =
            (fun ρ => vb (fun y T => envCons (A := .bang A) (vs (fun y T => ρ (insertRen k y) T))
              (envCons (A := .bang A) (vs (fun y T => ρ (insertRen k y) T)) ρ) (insertRen (k + 2) y) T)) :=
          funext fun ρ => congrArg vb (envCons_ren2 _ _ ρ k).symm
        rw [ellRename, hr, hfn]
        exact .contract (ctxSplit_ctxInsertNone k hsp) (allBangCtx_ctxInsertNone k hba)
          (hasStrictELL_insertNone k hs) (hasStrictELL_insertNone (k + 2) hb) (by rw [hasUnit_ellRename]; exact hu)

  private theorem hasStrictELLList_insertNone :
      ∀ {Γ : LinCtx} {ts : List ELLTerm} {As : List LLLTy} {vts : SemEnv → SemEnv} (k : Nat),
        HasStrictELLList Γ ts As vts →
        HasStrictELLList (ctxInsertNone k Γ) (ellRenameList (insertRen k) ts) As
          (fun ρ => vts (fun x T => ρ (insertRen k x) T))
    | _, _, _, _, k, .nil hn => .nil (allNone_ctxInsertNone k hn)
    | _, _, _, _, k, .cons hsp ht hts =>
        .cons (ctxSplit_ctxInsertNone k hsp) (hasStrictELL_insertNone k ht) (hasStrictELLList_insertNone k hts)
end

private theorem allNone_allBangCtx : ∀ {Γ : LinCtx}, AllNone Γ → AllBangCtx Γ
  | [], _ => trivial
  | none :: Γ, h => allNone_allBangCtx (Γ := Γ) h
  | some _ :: _, h => False.elim h

private theorem allBangCtx_of_strictSingleton_bang {Γ : LinCtx} {i : Nat} {T : LLLTy}
    (h : StrictSingleton Γ i T) : isBangTy T = true → AllBangCtx Γ := by
  induction h with
  | @head Γ' A' hn =>
      intro hT; cases A' with
      | bang B => show AllBangCtx Γ'; exact allNone_allBangCtx hn
      | _ => simp [isBangTy] at hT
  | tail _ ih => exact ih

private theorem allBangCtx_of_strictSingleton {Γ : LinCtx} {i : Nat} {B : LLLTy}
    (h : StrictSingleton Γ i (.bang B)) : AllBangCtx Γ :=
  allBangCtx_of_strictSingleton_bang h rfl

private theorem allBangCtx_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    AllBangCtx Γ → AllBangCtx Γ₁ ∧ AllBangCtx Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h; cases he with
      | none => exact ih h
      | left A | right A => cases A with | bang _ => exact ih h | _ => exact False.elim h

private theorem allBangCtx_merge {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    AllBangCtx Γ₁ → AllBangCtx Γ₂ → AllBangCtx Γ := by
  induction hsp with
  | nil => intro h _; exact h
  | cons he _ ih =>
      intro h1 h2; cases he with
      | none => exact ih h1 h2
      | left A => cases A with | bang _ => exact ih h1 h2 | _ => exact False.elim h1
      | right A => cases A with | bang _ => exact ih h1 h2 | _ => exact False.elim h2

private theorem allBangCtx_noOneCtx : ∀ (Γ : LinCtx), AllBangCtx Γ → NoOneCtx Γ := by
  intro Γ; induction Γ with
  | nil => intro _; trivial
  | cons x _ ih =>
      intro h; cases x with
      | none => exact ih h
      | some A => cases A with | bang _ => exact ⟨rfl, ih h⟩ | _ => exact False.elim h

private theorem noOneCtx_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    NoOneCtx Γ → NoOneCtx Γ₁ ∧ NoOneCtx Γ₂ := by
  induction hsp with
  | nil => intro h; exact ⟨h, h⟩
  | cons he _ ih =>
      intro h; cases he with
      | none => exact ih h
      | left _ => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩
      | right _ => exact ⟨(ih h.2).1, ⟨h.1, (ih h.2).2⟩⟩

private theorem noOneCtx_lookup {Γ : LinCtx} {i : Nat} {A : LLLTy}
    (h : NoOneCtx Γ) (hs : StrictSingleton Γ i A) : noOneResult A = true := by
  induction hs with
  | head _ => exact h.1
  | tail _ ih => exact ih h

private theorem noOneResult_of_hasStrictELL {Γ : LinCtx} {t : ELLTerm} {A : LLLTy} {vt : SemEnv → Sem A}
    (ht : HasStrictELL Γ t A vt) : NoOneCtx Γ → hasUnit t = false → noOneResult A = true :=
  HasStrictELL.rec
    (motive_1 := fun Γ t A _ _ => NoOneCtx Γ → hasUnit t = false → noOneResult A = true)
    (motive_2 := fun _ _ _ _ _ => True)
    (fun hs hno _ => noOneCtx_lookup hno hs)
    (fun _ _ hu => by simp [hasUnit] at hu)
    (fun ho _ ih hno hu => ih ⟨ho, hno⟩ hu)
    (fun hsp _ _ _ _ ihf _ hno hu => by
      simp only [hasUnit, Bool.or_eq_false_iff] at hu
      exact ihf (noOneCtx_split hsp hno).1 hu.1)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ => rfl)
    (fun hsp _ _ _ _ _ ihb hno hu => by
      simp only [hasUnit, Bool.or_eq_false_iff] at hu
      exact ihb ⟨rfl, rfl, (noOneCtx_split hsp hno).2⟩ hu.2)
    (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) ht

private def SemRel : (A : LLLTy) → Nat → Sem A → Sem A → Prop
  | .lolli (.bang X) B, d, f, g => ∀ x y, SemRel (.bang X) 0 x y → SemRel B d (f x) (g y)
  | .lolli A B, d, f, g => ∀ d' x y, SemRel A d' x y → SemRel B (d + d') (f x) (g y)
  | .bang A, d, x, y => SemRel A d x y
  | .tvar _, d, x, y | .one, d, x, y | .tensor _ _, d, x, y
  | .oplus _ _, d, x, y | .para _, d, x, y | .forallTy _, d, x, y => x ≤ y + d

private theorem semRel_mono : ∀ (A : LLLTy) {d₁ d₂ : Nat} {x y : Sem A},
    d₁ ≤ d₂ → SemRel A d₁ x y → SemRel A d₂ x y
  | .lolli A B, _, _, _, _, hd, h => by
      cases A with
      | bang X => intro a b hab; exact semRel_mono B hd (h a b hab)
      | _ => intro d' a b hab; exact semRel_mono B (Nat.add_le_add_right hd d') (h d' a b hab)
  | .bang A, _, _, _, _, hd, h => semRel_mono A hd h
  | .tvar _, _, _, _, _, hd, h | .one, _, _, _, _, hd, h | .tensor _ _, _, _, _, _, hd, h
  | .oplus _ _, _, _, _, _, hd, h | .para _, _, _, _, _, hd, h | .forallTy _, _, _, _, _, hd, h =>
      Nat.le_trans h (Nat.add_le_add_left hd _)

private def sumLinear : LinCtx → (Nat → Nat) → Nat
  | [], _ => 0
  | none :: Γ, dm => sumLinear Γ (fun i => dm (i + 1))
  | some (.bang _) :: Γ, dm => sumLinear Γ (fun i => dm (i + 1))
  | some _ :: Γ, dm => dm 0 + sumLinear Γ (fun i => dm (i + 1))

private def EnvRel (Γ : LinCtx) (dm : Nat → Nat) (ρ₁ ρ₂ : SemEnv) : Prop :=
  ∀ x A, Γ[x]? = some (some A) → SemRel A (dm x) (ρ₁ x A) (ρ₂ x A) ∧ (isBangTy A = true → dm x = 0)

private theorem allBangCtx_sumLinear : ∀ {Γ : LinCtx} (dm : Nat → Nat), AllBangCtx Γ → sumLinear Γ dm = 0
  | [], _, _ => rfl
  | none :: _, dm, h => allBangCtx_sumLinear (fun i => dm (i + 1)) h
  | some (.bang _) :: _, dm, h => allBangCtx_sumLinear (fun i => dm (i + 1)) h

private theorem sumLinear_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    ∀ dm, sumLinear Γ₁ dm + sumLinear Γ₂ dm = sumLinear Γ dm := by
  induction hsp with
  | nil => intro _; rfl
  | cons he _ ih =>
      intro dm; cases he with
      | none => exact ih _
      | left A => cases A <;> simp only [sumLinear] <;> have := ih (fun i => dm (i + 1)) <;> omega
      | right A => cases A <;> simp only [sumLinear] <;> have := ih (fun i => dm (i + 1)) <;> omega

private theorem strictSingleton_sumLinear {Γ : LinCtx} {i : Nat} {A : LLLTy} (dm : Nat → Nat)
    (h : StrictSingleton Γ i A) : (isBangTy A = true → dm i = 0) → dm i ≤ sumLinear Γ dm := by
  induction h generalizing dm with
  | @head Γ' A' _ =>
      intro hb; cases A' with
      | bang _ => rw [hb rfl]; exact Nat.zero_le _
      | _ => simp [sumLinear]
  | tail _ ih => intro hb; exact ih (fun j => dm (j + 1)) hb

private theorem envRel_split {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) {dm ρ₁ ρ₂}
    (hr : EnvRel Γ dm ρ₁ ρ₂) : EnvRel Γ₁ dm ρ₁ ρ₂ ∧ EnvRel Γ₂ dm ρ₁ ρ₂ := by
  induction hsp generalizing dm ρ₁ ρ₂ with
  | nil => exact ⟨hr, hr⟩
  | cons he _ ih =>
      have ⟨h1, h2⟩ := ih (fun x A hx => hr (x + 1) A hx)
      refine ⟨fun x A hx => ?_, fun x A hx => ?_⟩
      · cases x with
        | zero => cases he with
          | none | right _ => simp at hx
          | left B => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact hr 0 B rfl
        | succ n => exact h1 n A hx
      · cases x with
        | zero => cases he with
          | none | left _ => simp at hx
          | right B => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx; subst hx; exact hr 0 B rfl
        | succ n => exact h2 n A hx

private theorem strictSingleton_getElem? {Γ : LinCtx} {i : Nat} {A : LLLTy}
    (h : StrictSingleton Γ i A) : Γ[i]? = some (some A) := by
  induction h with | head _ => rfl | tail _ ih => exact ih

private theorem envRel_cons {A : LLLTy} {Γ : LinCtx} {dm d' ρ₁ ρ₂ x y}
    (hr : EnvRel Γ dm ρ₁ ρ₂) (hxy : SemRel A d' x y) (hb : isBangTy A = true → d' = 0) :
    EnvRel (some A :: Γ) (fun | 0 => d' | n + 1 => dm n) (envCons x ρ₁) (envCons y ρ₂) := by
  intro i B hi; cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      exact ⟨by simpa [envCons] using hxy, hb⟩
  | succ n => exact hr n B hi

private theorem semNat_semRel : ∀ (A : LLLTy) {d : Nat} {x y : Sem A}, SemRel A d x y → semNat A x ≤ semNat A y + d
  | .one, _, _, _, h | .oplus _ _, _, _, _, h => h
  | .tvar _, _, _, _, _ | .lolli _ _, _, _, _, _ | .tensor _ _, _, _, _, _
  | .bang _, _, _, _, _ | .para _, _, _, _, _ | .forallTy _, _, _, _, _ => Nat.zero_le _

private theorem envRel_zero_cons {A : LLLTy} {Γ : LinCtx} {ρ₁ ρ₂ x y}
    (hr : EnvRel Γ (fun _ => 0) ρ₁ ρ₂) (hxy : SemRel A 0 x y) :
    EnvRel (some A :: Γ) (fun _ => 0) (envCons x ρ₁) (envCons y ρ₂) := by
  intro i B hi; cases i with
  | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi
      exact ⟨by simpa [envCons] using hxy, fun _ => rfl⟩
  | succ n => exact hr n B hi

private theorem sumLinear_bangCons (A : LLLTy) (Γ : LinCtx) (dm : Nat → Nat) :
    sumLinear (some (.bang A) :: Γ) (fun | 0 => 0 | n + 1 => dm n) = sumLinear Γ dm := rfl

private theorem sumLinear_zero : ∀ (Γ : LinCtx), sumLinear Γ (fun _ => 0) = 0
  | [] => rfl
  | none :: Γ => sumLinear_zero Γ
  | some A :: Γ => by cases A <;> simp [sumLinear, sumLinear_zero Γ]

mutual
  private theorem hasStrictELL_semRel : ∀ {Γ t A vt}, HasStrictELL Γ t A vt →
      ∀ {dm ρ₁ ρ₂}, EnvRel Γ dm ρ₁ ρ₂ → SemRel A (sumLinear Γ dm) (vt ρ₁) (vt ρ₂)
    | _, _, _, _, .var h, dm, ρ₁, ρ₂, hr =>
        let hg := hr _ _ (strictSingleton_getElem? h)
        semRel_mono _ (strictSingleton_sumLinear dm h hg.2) hg.1
    | _, _, _, _, .unitI _, _, _, _, _ => Nat.zero_le _
    | _, _, _, _, .lam (A := A) _ hb, dm, ρ₁, ρ₂, hr => by
        cases A with
        | bang X => intro x y hxy; exact hasStrictELL_semRel hb (envRel_cons hr hxy fun _ => rfl)
        | _ =>
            intro d' x y hxy
            simpa [sumLinear, Nat.add_comm d'] using
              hasStrictELL_semRel hb (envRel_cons hr hxy (by simp [isBangTy]))
    | _, _, _, _, .app (A := A) hsp hf ha _ h2, dm, ρ₁, ρ₂, hr => by
        have ⟨hr1, hr2⟩ := envRel_split hsp hr
        have ihf := hasStrictELL_semRel hf hr1; have iha := hasStrictELL_semRel ha hr2
        have hsp_sum := sumLinear_split hsp dm
        cases A with
        | bang X =>
            have h0 : sumLinear _ dm = 0 := allBangCtx_sumLinear dm (h2 rfl).1
            rw [h0] at iha; exact semRel_mono _ (by omega) (ihf _ _ iha)
        | _ => simpa [hsp_sum] using ihf _ _ _ iha
    | _, _, _, _, .inl hv, _, _, _, hr => semNat_semRel _ (hasStrictELL_semRel hv hr)
    | _, _, _, _, .inr hv, _, _, _, hr => semNat_semRel _ (hasStrictELL_semRel hv hr)
    | _, _, _, _, .caseId hs, dm, _, _, hr => by
        have ih := hasStrictELL_semRel hs hr
        change _ ≤ _ + sumLinear _ dm at ih; change _ + 1 ≤ _ + 1 + sumLinear _ dm; omega
    | _, _, _, _, .bangI hba hargs hb _ _, dm, ρ₁, ρ₂, hr => by
        have ih := hasStrictELL_semRel hb (hasStrictELLList_semRel hargs hba hr)
        rw [sumLinear_zero] at ih
        exact semRel_mono _ (Nat.zero_le _) ih
    | _, _, _, _, .contract (Γ₂ := Γ₂) (A := A) hsp hba hs hb _, dm, ρ₁, ρ₂, hr => by
        have ⟨hr1, hr2⟩ := envRel_split hsp hr
        have ihs := hasStrictELL_semRel hs hr1
        have h0 : sumLinear _ dm = 0 := allBangCtx_sumLinear dm hba
        rw [h0] at ihs
        have ihb := hasStrictELL_semRel hb (envRel_cons (envRel_cons hr2 ihs fun _ => rfl) ihs fun _ => rfl)
        rw [sumLinear_bangCons A (some (.bang A) :: Γ₂), sumLinear_bangCons A Γ₂] at ihb
        have hsp_sum := sumLinear_split hsp dm
        exact semRel_mono _ (by omega) ihb

  private theorem hasStrictELLList_semRel : ∀ {Γ ts As vts}, HasStrictELLList Γ ts As vts →
      AllBangCtx Γ → ∀ {dm ρ₁ ρ₂}, EnvRel Γ dm ρ₁ ρ₂ →
      EnvRel (As.map some) (fun _ => 0) (vts ρ₁) (vts ρ₂)
    | _, _, _, _, .nil _, _, _, _, _, _ => fun _ _ hx => by simp at hx
    | _, _, _, _, .cons hsp ht hts, hba, dm, ρ₁, ρ₂, hr => by
        have ⟨hb1, hb2⟩ := allBangCtx_split hsp hba; have ⟨hr1, hr2⟩ := envRel_split hsp hr
        have iht := hasStrictELL_semRel ht hr1
        rw [allBangCtx_sumLinear dm hb1] at iht
        exact envRel_zero_cons (hasStrictELLList_semRel hts hb2 hr2) iht
end

private theorem ctxSplit_allNone_left {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₁) : Γ₂ = Γ := by
  induction hsp with
  | nil => rfl
  | cons he _ ih => cases he with
    | none => exact congrArg (none :: ·) (ih hn)
    | left _ => exact False.elim hn
    | right A => exact congrArg (some A :: ·) (ih hn)

private theorem ctxSplit_allNone_right {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ)
    (hn : AllNone Γ₂) : Γ₁ = Γ := ctxSplit_allNone_left hsp.symm hn

private theorem allNone_noOneCtx : ∀ {Γ : LinCtx}, AllNone Γ → NoOneCtx Γ
  | [], _ => trivial
  | none :: Γ, h => allNone_noOneCtx (Γ := Γ) h
  | some _ :: _, h => False.elim h

mutual
  private theorem hasUnit_ellSubst_false (k : Nat) {s : ELLTerm} (hs : hasUnit s = false) :
      ∀ t : ELLTerm, hasUnit t = false → hasUnit (ellSubst k s t) = false
    | .var x, _ => by
        simp only [ellSubst]
        split
        · rfl
        · split
          · exact hs
          · rfl
    | .unitVal, ht => by simp [hasUnit] at ht
    | .letUnit a b, ht | .app a b, ht | .pair a b, ht | .weakenBang a b, ht => by
        simp only [ellSubst, hasUnit, Bool.or_eq_false_iff] at ht ⊢
        exact ⟨hasUnit_ellSubst_false k hs a ht.1, hasUnit_ellSubst_false k hs b ht.2⟩
    | .lam _ b, ht => hasUnit_ellSubst_false (k + 1) (by rw [hasUnit_ellRename]; exact hs) b ht
    | .inl _ b, ht | .inr _ b, ht | .tLam b, ht | .tApp b _, ht => hasUnit_ellSubst_false k hs b ht
    | .letPair a b, ht | .contractBang a b, ht => by
        simp only [ellSubst, hasUnit, Bool.or_eq_false_iff] at ht ⊢
        exact ⟨hasUnit_ellSubst_false k hs a ht.1,
          hasUnit_ellSubst_false (k + 2) (by rw [hasUnit_ellRename]; exact hs) b ht.2⟩
    | .caseSum env a _ _, ht => by
        simp only [ellSubst, hasUnit, Bool.or_eq_false_iff] at ht ⊢
        exact ⟨⟨⟨hasUnitList_ellSubst_false k hs env ht.1.1.1,
          hasUnit_ellSubst_false k hs a ht.1.1.2⟩, ht.1.2⟩, ht.2⟩
    | .ellBang args _, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨hasUnitList_ellSubst_false k hs args h1, h2⟩

  private theorem hasUnitList_ellSubst_false (k : Nat) {s : ELLTerm} (hs : hasUnit s = false) :
      ∀ ts : List ELLTerm, hasUnitList ts = false → hasUnitList (ellSubstList k s ts) = false
    | [], _ => rfl
    | t :: ts, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨hasUnit_ellSubst_false k hs t h1, hasUnitList_ellSubst_false k hs ts h2⟩
end

mutual
  private theorem ellRename_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ t : ELLTerm, ellRename ρ₁ (ellRename ρ₂ t) = ellRename (fun x => ρ₁ (ρ₂ x)) t
    | .var _ | .unitVal => rfl
    | .letUnit s b | .app s b | .pair s b | .weakenBang s b => by
        simp [ellRename, ellRename_comp ρ₁ ρ₂ s, ellRename_comp ρ₁ ρ₂ b]
    | .lam A b => congrArg (ELLTerm.lam A) (by
        rw [ellRename_comp (liftRen 1 ρ₁) (liftRen 1 ρ₂) b]
        exact ellRename_congr (fun x => liftRen 1 ρ₁ (liftRen 1 ρ₂ x)) (liftRen 1 fun x => ρ₁ (ρ₂ x))
          (fun | 0 => rfl | _ + 1 => rfl) b)
    | .letPair s b => by
        simp only [ellRename, ellRename_comp ρ₁ ρ₂ s]
        refine congrArg (ELLTerm.letPair _) ?_
        rw [ellRename_comp (liftRen 2 ρ₁) (liftRen 2 ρ₂) b]
        exact ellRename_congr (fun x => liftRen 2 ρ₁ (liftRen 2 ρ₂ x)) (liftRen 2 fun x => ρ₁ (ρ₂ x))
          (fun x => by by_cases hx : x < 2 <;> simp [liftRen, hx]; omega) b
    | .contractBang s b => by
        simp only [ellRename, ellRename_comp ρ₁ ρ₂ s]
        refine congrArg (ELLTerm.contractBang _) ?_
        rw [ellRename_comp (liftRen 2 ρ₁) (liftRen 2 ρ₂) b]
        exact ellRename_congr (fun x => liftRen 2 ρ₁ (liftRen 2 ρ₂ x)) (liftRen 2 fun x => ρ₁ (ρ₂ x))
          (fun x => by by_cases hx : x < 2 <;> simp [liftRen, hx]; omega) b
    | .inl _ v | .inr _ v | .tLam v | .tApp v _ => by simp [ellRename, ellRename_comp ρ₁ ρ₂ v]
    | .caseSum env s _ _ => by simp [ellRename, ellRenameList_comp ρ₁ ρ₂ env, ellRename_comp ρ₁ ρ₂ s]
    | .ellBang args _ => by simp [ellRename, ellRenameList_comp ρ₁ ρ₂ args]

  private theorem ellRenameList_comp (ρ₁ ρ₂ : Nat → Nat) :
      ∀ ts : List ELLTerm, ellRenameList ρ₁ (ellRenameList ρ₂ ts) = ellRenameList (fun x => ρ₁ (ρ₂ x)) ts
    | [] => rfl
    | t :: ts => by simp [ellRenameList, ellRename_comp ρ₁ ρ₂ t, ellRenameList_comp ρ₁ ρ₂ ts]
end

private inductive CtxIns : Nat → Option LLLTy → LinCtx → LinCtx → Prop where
  | zero {o : Option LLLTy} {Γ : LinCtx} : CtxIns 0 o Γ (o :: Γ)
  | succ {k : Nat} {o x : Option LLLTy} {Γ Γ' : LinCtx} :
      CtxIns k o Γ Γ' → CtxIns (k + 1) o (x :: Γ) (x :: Γ')

private theorem ctxIns_split_some : ∀ {k X Γ₁ Γb Γb₁ Γb₂},
    CtxIns k (some X) Γ₁ Γb → CtxSplit Γb₁ Γb₂ Γb →
    (∃ Δ₁ Δ₂, CtxIns k (some X) Δ₁ Γb₁ ∧ CtxIns k none Δ₂ Γb₂ ∧ CtxSplit Δ₁ Δ₂ Γ₁) ∨
    (∃ Δ₁ Δ₂, CtxIns k none Δ₁ Γb₁ ∧ CtxIns k (some X) Δ₂ Γb₂ ∧ CtxSplit Δ₁ Δ₂ Γ₁)
  | _, _, _, _, _, _, .zero, .cons he hsp => by
      cases he with
      | left _ => exact Or.inl ⟨_, _, .zero, .zero, hsp⟩
      | right _ => exact Or.inr ⟨_, _, .zero, .zero, hsp⟩
  | _, _, _, _, _, _, .succ hci, .cons he hsp => by
      rcases ctxIns_split_some hci hsp with ⟨Δ₁, Δ₂, h1, h2, hs⟩ | ⟨Δ₁, Δ₂, h1, h2, hs⟩
      · exact Or.inl ⟨_, _, .succ h1, .succ h2, .cons he hs⟩
      · exact Or.inr ⟨_, _, .succ h1, .succ h2, .cons he hs⟩

private theorem ctxIns_split_none : ∀ {k Γ' Γ Γ₁ Γ₂},
    CtxIns k none Γ' Γ → CtxSplit Γ₁ Γ₂ Γ →
    ∃ Δ₁ Δ₂, CtxIns k none Δ₁ Γ₁ ∧ CtxIns k none Δ₂ Γ₂ ∧ CtxSplit Δ₁ Δ₂ Γ'
  | _, _, _, _, _, .zero, .cons he hsp => by cases he with | none => exact ⟨_, _, .zero, .zero, hsp⟩
  | _, _, _, _, _, .succ hci, .cons he hsp => by
      obtain ⟨Δ₁, Δ₂, h1, h2, hs⟩ := ctxIns_split_none hci hsp
      exact ⟨_, _, .succ h1, .succ h2, .cons he hs⟩

private theorem ctxIns_getElem? {k o Γ' Γ} (h : CtxIns k o Γ' Γ) : Γ[k]? = some o := by
  induction h with | zero => rfl | succ _ ih => exact ih

private theorem ctxIns_allBangCtx : ∀ {k o Γ' Γ}, CtxIns k o Γ' Γ → AllBangCtx Γ →
    AllBangCtx Γ' ∧ (∀ X, o = some X → isBangTy X = true)
  | _, _, _, _, .zero, h => by
      rename_i o _
      cases o with
      | none => exact ⟨h, fun _ h' => by cases h'⟩
      | some A => cases A with | bang _ => exact ⟨h, fun _ h' => by cases h'; rfl⟩ | _ => exact False.elim h
  | _, _, _, _, .succ hci, h => by
      rename_i x _ _
      have ih := ctxIns_allBangCtx hci
      cases x with
      | none => exact ih h
      | some A => cases A with | bang _ => exact ih h | _ => exact False.elim h

private theorem ctxIns_noOneCtx : ∀ {k o Γ' Γ}, CtxIns k o Γ' Γ → NoOneCtx Γ → NoOneCtx Γ'
  | _, _, _, _, .zero, h => by rename_i o _; cases o with | none => exact h | some _ => exact h.2
  | _, _, _, _, .succ hci, h => by
      rename_i x _ _
      have ih := ctxIns_noOneCtx hci
      cases x with | none => exact ih h | some _ => exact ⟨h.1, ih h.2⟩

private theorem ctxIns_allNone : ∀ {k Γ' Γ}, CtxIns k none Γ' Γ → AllNone Γ → AllNone Γ'
  | _, _, _, .zero, h => h
  | _, _, _, .succ hci, h => by
      rename_i x _ _
      have ih := ctxIns_allNone hci
      cases x with | none => exact ih h | some _ => exact False.elim h

private theorem ctxIns_some_allNone_false : ∀ {k X Γ' Γ}, CtxIns k (some X) Γ' Γ → AllNone Γ → False
  | _, _, _, _, .zero, h => h
  | _, _, _, _, .succ hci, h => by
      rename_i x _ _
      have ih := ctxIns_some_allNone_false hci
      cases x with | none => exact ih h | some _ => exact h

private theorem strictSingleton_ctxIns_some : ∀ {k X Γ₁ Γb i B},
    StrictSingleton Γb i B → CtxIns k (some X) Γ₁ Γb → i = k ∧ B = X ∧ AllNone Γ₁
  | _, _, _, _, _, _, .head hn, .zero => ⟨rfl, rfl, hn⟩
  | _, _, _, _, _, _, .head hn, .succ hci => False.elim (ctxIns_some_allNone_false hci hn)
  | _, _, _, _, _, _, .tail hs, .succ hci =>
      let h := strictSingleton_ctxIns_some hs hci; ⟨congrArg (· + 1) h.1, h.2.1, h.2.2⟩

private def dropRen (k x : Nat) : Nat := if x < k then x else x - 1

private theorem strictSingleton_ctxIns_none : ∀ {k Γ' Γ i A},
    CtxIns k none Γ' Γ → StrictSingleton Γ i A → i ≠ k ∧ StrictSingleton Γ' (dropRen k i) A
  | 0, _, _, _, _, .zero, hs => by
      cases hs with | tail h => exact ⟨Nat.add_one_ne_zero _, h⟩
  | k + 1, _, _, _, _, .succ hci, hs => by
      cases hs with
      | head hn => exact ⟨Nat.zero_ne_add_one _, .head (ctxIns_allNone hci hn)⟩
      | tail h =>
          rename_i i'
          have ih := strictSingleton_ctxIns_none hci h
          refine ⟨fun heq => ih.1 (Nat.succ.inj heq), ?_⟩
          by_cases hik : i' < k
          · simp [dropRen, show i' + 1 < k + 1 by omega]; exact .tail (by simpa [dropRen, hik] using ih.2)
          · have hi1 : 1 ≤ i' := by have := ih.1; omega
            have heq : dropRen (k + 1) (i' + 1) = dropRen k i' + 1 := by
              simp [dropRen, show ¬ i' + 1 < k + 1 by omega, hik]; omega
            rw [heq]; exact .tail ih.2

private theorem envInsert_var_ne {k i : Nat} (hne : i ≠ k) {X : LLLTy} (u : Sem X) (ρ : SemEnv) (T : LLLTy) :
    envInsert k u ρ i T = ρ (dropRen k i) T := by
  simp only [envInsert, dropRen]; by_cases hlt : i < k <;> simp [hlt, hne]

private theorem envInsert_zero {X : LLLTy} (u : Sem X) (ρ : SemEnv) : envInsert 0 u ρ = envCons u ρ := by
  funext x T; cases x with | zero => simp [envInsert, envCons] | succ n => simp [envInsert, envCons]

private theorem envInsert_succ_cons {k : Nat} {X A : LLLTy} (u : Sem X) (x : Sem A) (ρ : SemEnv) :
    envInsert (k + 1) u (envCons x ρ) = envCons x (envInsert k u ρ) := by
  funext i T; cases i with
  | zero => rfl
  | succ n =>
      simp only [envInsert, envCons]
      by_cases hlt : n < k
      · simp [hlt, show n + 1 < k + 1 by omega]
      · by_cases heq : n = k
        · subst heq; simp [show ¬ n + 1 < n + 1 by omega]
        · cases n with
          | zero => omega
          | succ m =>
              have hm1 : ¬ m + 1 + 1 < k + 1 := by omega
              have hne : m + 1 + 1 ≠ k + 1 := by omega
              simp only [hlt, heq, hm1, hne, ↓reduceDIte, ↓reduceIte]; rfl

mutual
  private theorem hasUnit_ellSubst_occ0 : ∀ (t : ELLTerm) {k : Nat} {s : ELLTerm},
      ellOccCount k t = 0 → hasUnit (ellSubst k s t) = hasUnit t
    | .var x, k, s, hc => by
        simp only [ellOccCount] at hc
        have hx : x ≠ k := fun e => by subst e; simp at hc
        simp only [ellSubst]; by_cases hlt : x < k <;> simp [hlt, hx, hasUnit]
    | .unitVal, _, _, _ => rfl
    | .letUnit a b, k, s, hc | .app a b, k, s, hc | .pair a b, k, s, hc | .weakenBang a b, k, s, hc => by
        simp only [ellOccCount, Nat.add_eq_zero_iff] at hc
        simp [ellSubst, hasUnit, hasUnit_ellSubst_occ0 a hc.1, hasUnit_ellSubst_occ0 b hc.2]
    | .lam _ b, k, s, hc => hasUnit_ellSubst_occ0 b (k := k + 1) hc
    | .inl _ v, _, _, hc | .inr _ v, _, _, hc | .tLam v, _, _, hc | .tApp v _, _, _, hc =>
        hasUnit_ellSubst_occ0 v hc
    | .letPair a b, k, s, hc | .contractBang a b, k, s, hc => by
        simp only [ellOccCount, Nat.add_eq_zero_iff] at hc
        simp [ellSubst, hasUnit, hasUnit_ellSubst_occ0 a hc.1, hasUnit_ellSubst_occ0 b (k := k + 2) hc.2]
    | .caseSum env a _ _, k, s, hc => by
        simp only [ellOccCount, Nat.add_eq_zero_iff] at hc
        simp [ellSubst, hasUnit, hasUnitList_ellSubst_occ0 env hc.1, hasUnit_ellSubst_occ0 a hc.2]
    | .ellBang args _, k, s, hc => by
        simp [ellSubst, hasUnit, hasUnitList_ellSubst_occ0 args hc]

  private theorem hasUnitList_ellSubst_occ0 : ∀ (ts : List ELLTerm) {k : Nat} {s : ELLTerm},
      ellOccCountList k ts = 0 → hasUnitList (ellSubstList k s ts) = hasUnitList ts
    | [], _, _, _ => rfl
    | t :: ts, k, s, hc => by
        simp only [ellOccCountList, Nat.add_eq_zero_iff] at hc
        simp [ellSubstList, hasUnitList, hasUnit_ellSubst_occ0 t hc.1, hasUnitList_ellSubst_occ0 ts hc.2]
end

mutual
  private theorem hasStrictELL_dropNone : ∀ {Γ t A vt}, HasStrictELL Γ t A vt →
      ∀ {k Γ'} (s : ELLTerm) {X : LLLTy} (u : SemEnv → Sem X), CtxIns k none Γ' Γ →
      HasStrictELL Γ' (ellSubst k s t) A (fun ρ => vt (envInsert k (u ρ) ρ))
    | _, .var i, T, _, .var hs, k, Γ', s, X, u, hci => by
        have ⟨hne, hs'⟩ := strictSingleton_ctxIns_none hci hs
        have hsub : ellSubst k s (.var i) = .var (dropRen k i) := by
          simp only [ellSubst, dropRen]; by_cases hlt : i < k <;> simp [hlt, hne]
        have hfn : (fun ρ => envInsert k (u ρ) ρ i T) = (fun ρ => ρ (dropRen k i) T) :=
          funext fun ρ => envInsert_var_ne hne (u ρ) ρ T
        dsimp only; rw [hsub, hfn]; exact .var hs'
    | _, _, _, _, .unitI hn, _, _, _, _, _, hci => .unitI (ctxIns_allNone hci hn)
    | _, _, _, _, .lam (A := A) (vb := vb) ho hb, k, _, s, X, u, hci => by
        have ih := hasStrictELL_dropNone hb (ellRename Nat.succ s) (fun ρ => u (fun y T => ρ (y + 1) T)) (.succ hci)
        have hfn : (fun ρ (x : Sem A) => vb (envInsert (k + 1) (u ρ) (envCons (A := A) x ρ))) =
            (fun ρ (x : Sem A) => vb (envCons (A := A) x (envInsert k (u ρ) ρ))) :=
          funext fun ρ => funext fun x => congrArg vb (envInsert_succ_cons (u ρ) x ρ)
        dsimp only; rw [ellSubst, ← hfn]; exact ih |> .lam ho
    | _, _, _, _, .app (A := A) (B := B) (f := f) (a := a) (vf := vf) (va := va) hsp hf ha h1 h2,
        k, _, s, X, u, hci => by
        obtain ⟨Δ₁, Δ₂, h1', h2', hsp'⟩ := ctxIns_split_none hci hsp
        have hocca : ellOccCount k a = 0 := by
          simpa [ctxIns_getElem? h2', strictSlotWt] using (hasStrictELL_occ_closed ha).1 k
        exact .app hsp' (hasStrictELL_dropNone hf s u h1') (hasStrictELL_dropNone ha s u h2')
          (fun hb => (ctxIns_allBangCtx hci (h1 hb)).1)
          (fun ha' => ⟨(ctxIns_allBangCtx h2' (h2 ha').1).1, by rw [hasUnit_ellSubst_occ0 _ hocca]; exact (h2 ha').2⟩)
    | _, _, _, _, .inl hv, _, _, s, _, u, hci => .inl (hasStrictELL_dropNone hv s u hci)
    | _, _, _, _, .inr hv, _, _, s, _, u, hci => .inr (hasStrictELL_dropNone hv s u hci)
    | _, _, _, _, .caseId hs, _, _, s, _, u, hci => by
        simpa [ellSubst, ellSubstList] using HasStrictELL.caseId (hasStrictELL_dropNone hs s u hci)
    | _, _, _, _, .bangI (args := args) (vargs := vargs) (vb := vb) hba hargs hb hno hu, k, _, s, _, u, hci => by
        have hocc : ellOccCountList k args = 0 := by
          simpa [ctxIns_getElem? hci, strictSlotWt] using (hasStrictELLList_occ_closed hargs).1 k
        dsimp only [ellSubst]
        exact .bangI (ctxIns_allBangCtx hci hba).1 (hasStrictELLList_dropNone hargs s u hci) hb hno
          (by rw [hasUnitList_ellSubst_occ0 _ hocc]; exact hu)
    | _, _, _, _, .contract (A := A) (s := s₀) (vs := vs) (vb := vb) hsp hba hs hb hus,
        k, _, s, _, u, hci => by
        obtain ⟨Δ₁, Δ₂, h1', h2', hsp'⟩ := ctxIns_split_none hci hsp
        have hoccs : ellOccCount k s₀ = 0 := by
          simpa [ctxIns_getElem? h1', strictSlotWt] using (hasStrictELL_occ_closed hs).1 k
        have ihb := hasStrictELL_dropNone hb (ellRename (· + 2) s) (fun ρ => u (fun y T => ρ (y + 2) T))
          (.succ (.succ h2'))
        have hfn : (fun ρ => vb (envInsert (k + 2) (u ρ) (envCons (A := .bang A) (vs (envInsert k (u ρ) ρ))
            (envCons (A := .bang A) (vs (envInsert k (u ρ) ρ)) ρ)))) =
            (fun ρ => vb (envCons (A := .bang A) (vs (envInsert k (u ρ) ρ))
            (envCons (A := .bang A) (vs (envInsert k (u ρ) ρ)) (envInsert k (u ρ) ρ)))) :=
          funext fun ρ => congrArg vb (by rw [envInsert_succ_cons, envInsert_succ_cons])
        dsimp only; rw [ellSubst, ← hfn]
        exact .contract hsp' (ctxIns_allBangCtx h1' hba).1 (hasStrictELL_dropNone hs s u h1') ihb
          (by rw [hasUnit_ellSubst_occ0 _ hoccs]; exact hus)

  private theorem hasStrictELLList_dropNone : ∀ {Γ ts As vts}, HasStrictELLList Γ ts As vts →
      ∀ {k Γ'} (s : ELLTerm) {X : LLLTy} (u : SemEnv → Sem X), CtxIns k none Γ' Γ →
      HasStrictELLList Γ' (ellSubstList k s ts) As (fun ρ => vts (envInsert k (u ρ) ρ))
    | _, _, _, _, .nil hn, _, _, _, _, _, hci => .nil (ctxIns_allNone hci hn)
    | _, _, _, _, .cons hsp ht hts, _, _, s, _, u, hci => by
        obtain ⟨Δ₁, Δ₂, h1', h2', hsp'⟩ := ctxIns_split_none hci hsp
        exact .cons hsp' (hasStrictELL_dropNone ht s u h1') (hasStrictELLList_dropNone hts s u h2')
end

mutual
  private theorem hasStrictELL_subst : ∀ {Γb b B vb}, HasStrictELL Γb b B vb →
      ∀ {k X Γ₁ Γ₂ Γ s vs}, CtxIns k (some X) Γ₁ Γb → CtxSplit Γ₁ Γ₂ Γ →
      HasStrictELL Γ₂ s X vs → (isBangTy X = true → AllBangCtx Γ₂ ∧ hasUnit s = false) →
      HasStrictELL Γ (ellSubst k s b) B (fun ρ => vb (envInsert k (vs ρ) ρ))
    | _, .var i, B, _, .var h, k, X, _, _, _, s, vs, hci, hsp, hs, _ => by
        obtain ⟨rfl, rfl, hn⟩ := strictSingleton_ctxIns_some h hci
        obtain rfl := ctxSplit_allNone_left hsp hn
        have hsub : ellSubst i s (.var i) = s := by simp [ellSubst]
        have hfn : (fun ρ => envInsert i (vs ρ) ρ i B) = vs := funext fun ρ => by simp [envInsert]
        dsimp only; rw [hsub, hfn]; exact hs
    | _, _, _, _, .unitI hn, _, _, _, _, _, _, _, hci, _, _, _ => False.elim (ctxIns_some_allNone_false hci hn)
    | _, _, _, _, .lam (A := A) (vb := vb) ho hb, k, _, _, _, _, s, vs, hci, hsp, hs, hX => by
        have hs' := hasStrictELL_insertNone 0 hs
        have ih := hasStrictELL_subst hb (.succ hci) (.cons (.left A) hsp) hs'
          (fun hx => ⟨(hX hx).1, by rw [hasUnit_ellRename]; exact (hX hx).2⟩)
        have hfn : (fun ρ (x : Sem A) => vb (envInsert (k + 1) (vs (fun y T => envCons (A := A) x ρ (insertRen 0 y) T))
            (envCons (A := A) x ρ))) =
            (fun ρ (x : Sem A) => vb (envCons (A := A) x (envInsert k (vs ρ) ρ))) :=
          funext fun ρ => funext fun x => congrArg vb (by rw [envInsert_succ_cons]; rfl)
        dsimp only; rw [ellSubst, ← hfn]; exact .lam ho ih
    | _, _, _, _, .app (A := A) (B := B) (f := f) (a := a) (vf := vf) (va := va) hspb hf ha h1 h2,
        k, X, _, _, _, s, vs, hci, hsp, hs, hX => by
        rcases ctxIns_split_some hci hspb with ⟨Δ₁, Δ₂, h1', h2', hΔ⟩ | ⟨Δ₁, Δ₂, h1', h2', hΔ⟩
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ.symm hsp
          have hocca : ellOccCount k a = 0 := by
            simpa [ctxIns_getElem? h2', strictSlotWt] using (hasStrictELL_occ_closed ha).1 k
          have hbg : isBangTy B = true → AllBangCtx _ := fun hb =>
            let hx := ctxIns_allBangCtx hci (h1 hb)
            allBangCtx_merge hsp hx.1 (hX (hx.2 X rfl)).1
          refine .app hsp2.symm (hasStrictELL_subst hf h1' hsp1 hs hX)
            (hasStrictELL_dropNone ha s vs h2') hbg
            (fun ha' => ⟨(ctxIns_allBangCtx h2' (h2 ha').1).1, by rw [hasUnit_ellSubst_occ0 _ hocca]; exact (h2 ha').2⟩)
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ hsp
          have hbg : isBangTy B = true → AllBangCtx _ := fun hb =>
            let hx := ctxIns_allBangCtx hci (h1 hb)
            allBangCtx_merge hsp hx.1 (hX (hx.2 X rfl)).1
          refine .app hsp2 (hasStrictELL_dropNone hf s vs h1')
            (hasStrictELL_subst ha h2' hsp1 hs hX) hbg (fun ha' => ?_)
          have hx2 := ctxIns_allBangCtx h2' (h2 ha').1
          have hX2 := hX (hx2.2 X rfl)
          exact ⟨allBangCtx_merge hsp1 hx2.1 hX2.1, hasUnit_ellSubst_false k hX2.2 _ (h2 ha').2⟩
    | _, _, _, _, .inl hv, _, _, _, _, _, _, _, hci, hsp, hs, hX => .inl (hasStrictELL_subst hv hci hsp hs hX)
    | _, _, _, _, .inr hv, _, _, _, _, _, _, _, hci, hsp, hs, hX => .inr (hasStrictELL_subst hv hci hsp hs hX)
    | _, _, _, _, .caseId hsc, _, _, _, _, _, _, _, hci, hsp, hs, hX => by
        simpa [ellSubst, ellSubstList] using HasStrictELL.caseId (hasStrictELL_subst hsc hci hsp hs hX)
    | _, _, _, _, .bangI hba hargs hb hno hu, k, X, _, _, _, s, _, hci, hsp, hs, hX => by
        have hx := ctxIns_allBangCtx hci hba
        have hX2 := hX (hx.2 X rfl)
        exact .bangI (allBangCtx_merge hsp hx.1 hX2.1) (hasStrictELLList_subst hargs hci hsp hs hX) hb hno
          (hasUnitList_ellSubst_false k hX2.2 _ hu)
    | _, _, _, _, .contract (A := A) (s := s₀) (vs := vs₀) (vb := vb) hspb hba hs₀ hb hus,
        k, X, _, _, _, s, vs, hci, hsp, hs, hX => by
        rcases ctxIns_split_some hci hspb with ⟨Δ₁, Δ₂, h1', h2', hΔ⟩ | ⟨Δ₁, Δ₂, h1', h2', hΔ⟩
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ.symm hsp
          have hx := ctxIns_allBangCtx h1' hba; have hX2 := hX (hx.2 X rfl)
          have ihb := hasStrictELL_dropNone hb (ellRename (· + 2) s) (fun ρ => vs (fun y T => ρ (y + 2) T))
            (.succ (.succ h2'))
          have hfn : (fun ρ => vb (envInsert (k + 2) (vs ρ) (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ)) ρ)))) =
              (fun ρ => vb (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ)) (envInsert k (vs ρ) ρ)))) :=
            funext fun ρ => congrArg vb (by rw [envInsert_succ_cons, envInsert_succ_cons])
          dsimp only; rw [ellSubst, ← hfn]
          exact .contract hsp2.symm (allBangCtx_merge hsp1 hx.1 hX2.1)
            (hasStrictELL_subst hs₀ h1' hsp1 hs hX) ihb (hasUnit_ellSubst_false k hX2.2 _ hus)
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ hsp
          have hoccs : ellOccCount k s₀ = 0 := by
            simpa [ctxIns_getElem? h1', strictSlotWt] using (hasStrictELL_occ_closed hs₀).1 k
          have hs1 := hasStrictELL_insertNone 0 hs
          have hs2 := by
            have h2 := hasStrictELL_insertNone 0 hs1
            have hc : ellRename (insertRen 0) (ellRename (insertRen 0) s) = ellRename (· + 2) s := by
              rw [ellRename_comp]; exact ellRename_congr _ _ (fun _ => rfl) s
            rw [hc] at h2
            exact h2
          have hsp' := CtxSplit.cons (.left (.bang A)) (CtxSplit.cons (.left (.bang A)) hsp1)
          have ihb := hasStrictELL_subst hb (.succ (.succ h2')) hsp' hs2
            (fun hx => ⟨(hX hx).1, by rw [hasUnit_ellRename]; exact (hX hx).2⟩)
          have hfn : (fun ρ => vb (envInsert (k + 2) (vs (fun x T => envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ)) ρ) (insertRen 0 (insertRen 0 x)) T))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ)) ρ)))) =
              (fun ρ => vb (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ))
              (envCons (A := .bang A) (vs₀ (envInsert k (vs ρ) ρ)) (envInsert k (vs ρ) ρ)))) :=
            funext fun ρ => congrArg vb (by rw [envInsert_succ_cons, envInsert_succ_cons]; rfl)
          dsimp only; rw [ellSubst, ← hfn]
          exact .contract hsp2 (ctxIns_allBangCtx h1' hba).1 (hasStrictELL_dropNone hs₀ s vs h1') ihb
            (by rw [hasUnit_ellSubst_occ0 _ hoccs]; exact hus)

  private theorem hasStrictELLList_subst : ∀ {Γb ts As vts}, HasStrictELLList Γb ts As vts →
      ∀ {k X Γ₁ Γ₂ Γ s vs}, CtxIns k (some X) Γ₁ Γb → CtxSplit Γ₁ Γ₂ Γ →
      HasStrictELL Γ₂ s X vs → (isBangTy X = true → AllBangCtx Γ₂ ∧ hasUnit s = false) →
      HasStrictELLList Γ (ellSubstList k s ts) As (fun ρ => vts (envInsert k (vs ρ) ρ))
    | _, _, _, _, .nil hn, _, _, _, _, _, _, _, hci, _, _, _ => False.elim (ctxIns_some_allNone_false hci hn)
    | _, _, _, _, .cons hspb ht hts, k, X, _, _, _, s, vs, hci, hsp, hs, hX => by
        rcases ctxIns_split_some hci hspb with ⟨Δ₁, Δ₂, h1', h2', hΔ⟩ | ⟨Δ₁, Δ₂, h1', h2', hΔ⟩
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ.symm hsp
          exact .cons hsp2.symm (hasStrictELL_subst ht h1' hsp1 hs hX)
            (hasStrictELLList_dropNone hts s vs h2')
        · obtain ⟨Γ', hsp1, hsp2⟩ := CtxSplit.assoc_right hΔ hsp
          exact .cons hsp2 (hasStrictELL_dropNone ht s vs h1')
            (hasStrictELLList_subst hts h2' hsp1 hs hX)
end

mutual
  private theorem hasUnit_ellPSubst_false : ∀ (t : ELLTerm) {σ : Nat → ELLTerm},
      (∀ x, hasUnit (σ x) = false) → hasUnit t = false → hasUnit (ellPSubst σ t) = false
    | .var x, _, hσ, _ => hσ x
    | .unitVal, _, _, ht => by simp [hasUnit] at ht
    | .letUnit a b, σ, hσ, ht | .app a b, σ, hσ, ht | .pair a b, σ, hσ, ht
    | .weakenBang a b, σ, hσ, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨hasUnit_ellPSubst_false a hσ h1, hasUnit_ellPSubst_false b hσ h2⟩
    | .lam _ b, σ, hσ, ht => hasUnit_ellPSubst_false b (fun x => by
        simp only [liftELLSubst]; split
        · rfl
        · rw [hasUnit_ellRename]; exact hσ _) ht
    | .letPair a b, σ, hσ, ht | .contractBang a b, σ, hσ, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        refine Bool.or_eq_false_iff.mpr ⟨hasUnit_ellPSubst_false a hσ h1, hasUnit_ellPSubst_false b (fun x => by
          simp only [liftELLSubst]; split
          · rfl
          · rw [hasUnit_ellRename]; exact hσ _) h2⟩
    | .inl _ v, _, hσ, ht | .inr _ v, _, hσ, ht | .tLam v, _, hσ, ht | .tApp v _, _, hσ, ht =>
        hasUnit_ellPSubst_false v hσ ht
    | .caseSum env a _ _, σ, hσ, ht => by
        simp only [hasUnit, Bool.or_eq_false_iff] at ht
        simp only [ellPSubst, hasUnit, Bool.or_eq_false_iff]
        exact ⟨⟨⟨hasUnitList_ellPSubst_false env hσ ht.1.1.1, hasUnit_ellPSubst_false a hσ ht.1.1.2⟩,
          ht.1.2⟩, ht.2⟩
    | .ellBang args _, σ, hσ, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨hasUnitList_ellPSubst_false args hσ h1, h2⟩

  private theorem hasUnitList_ellPSubst_false : ∀ (ts : List ELLTerm) {σ : Nat → ELLTerm},
      (∀ x, hasUnit (σ x) = false) → hasUnitList ts = false → hasUnitList (ellPSubstList σ ts) = false
    | [], _, _, _ => rfl
    | t :: ts, σ, hσ, ht => by
        rcases Bool.or_eq_false_iff.mp ht with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨hasUnit_ellPSubst_false t hσ h1, hasUnitList_ellPSubst_false ts hσ h2⟩
end

mutual
  private theorem hasUnit_ellTySubstTerm : ∀ (σ : Nat → LLLTy) (t : ELLTerm),
      hasUnit (ellTySubstTerm σ t) = hasUnit t
    | _, .var _ | _, .unitVal => rfl
    | σ, .letUnit a b | σ, .app a b | σ, .pair a b | σ, .letPair a b
    | σ, .weakenBang a b | σ, .contractBang a b => by
        simp [ellTySubstTerm, hasUnit, hasUnit_ellTySubstTerm σ a, hasUnit_ellTySubstTerm σ b]
    | σ, .lam _ b | σ, .inl _ b | σ, .inr _ b | σ, .tApp b _ => hasUnit_ellTySubstTerm σ b
    | σ, .tLam b => hasUnit_ellTySubstTerm (liftTySubst σ) b
    | σ, .caseSum env s u₁ u₂ => by
        simp [ellTySubstTerm, hasUnit, hasUnitList_ellTySubstTerm σ env, hasUnit_ellTySubstTerm σ s,
          hasUnit_ellTySubstTerm σ u₁, hasUnit_ellTySubstTerm σ u₂]
    | σ, .ellBang args b => by
        simp [ellTySubstTerm, hasUnit, hasUnitList_ellTySubstTerm σ args, hasUnit_ellTySubstTerm σ b]

  private theorem hasUnitList_ellTySubstTerm : ∀ (σ : Nat → LLLTy) (ts : List ELLTerm),
      hasUnitList (ellTySubstTermList σ ts) = hasUnitList ts
    | _, [] => rfl
    | σ, t :: ts => by
        simp [ellTySubstTermList, hasUnitList, hasUnit_ellTySubstTerm σ t, hasUnitList_ellTySubstTerm σ ts]
end

mutual
  private theorem ellStep_hasUnit_false : ∀ {t t' : ELLTerm}, ELLStep t t' → hasUnit t = false → hasUnit t' = false
    | _, _, .betaUnit _, hu => by simp [hasUnit] at hu
    | _, _, .betaLolli _ _ _ _, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨hb, ha⟩
        exact hasUnit_ellSubst_false 0 ha _ hb
    | _, _, .betaTensor _ _ _ _ _, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨hab, hc⟩
        rcases Bool.or_eq_false_iff.mp hab with ⟨ha, hb⟩
        exact hasUnit_ellSubst_false 0 ha _ (hasUnit_ellSubst_false 1 hb _ hc)
    | _, _, .betaOplusL _ v u₁ _ env _ _ _, hu | _, _, .betaOplusR _ v _ u₁ env _ _ _, hu => by
        simp only [hasUnit, Bool.or_eq_false_iff] at hu
        have he := hu.1.1.1; have hv := hu.1.1.2; have h1 := hu.1.2; have h2 := hu.2
        have hall : ∀ xs, hasUnitList xs = false → ∀ i, hasUnit ((xs[i]?).getD (.var i)) = false := by
          intro xs; induction xs with
          | nil => intro _ _; rfl
          | cons x xs ih =>
              intro hxs i; rcases Bool.or_eq_false_iff.mp hxs with ⟨hx, hxs'⟩
              cases i with
              | zero => exact hx
              | succ j =>
                  cases hget : xs[j]? with
                  | none => simp [hget, hasUnit]
                  | some t => simpa [hget] using ih hxs' j
        have hσ : ∀ x, hasUnit (match x with | 0 => v | i + 1 => (env[i]?).getD (.var i)) = false := by
          intro x; cases x with | zero => exact hv | succ i => exact hall env he i
        exact hasUnit_ellPSubst_false u₁ hσ (by first | exact h1 | exact h2)
    | _, _, .betaForall _ _, hu => by simpa [hasUnit, hasUnit_ellTySubstTerm] using hu
    | _, _, .betaBang vs₁ vs₂ b₀ b _ _, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨ha, hb⟩
        have hsp : ∀ xs ys : List ELLTerm, ∀ u, hasUnitList (xs ++ u :: ys) = false →
            hasUnitList (xs ++ ys) = false ∧ hasUnit u = false := by
          intro xs ys u h; induction xs with
          | nil => rcases Bool.or_eq_false_iff.mp h with ⟨hu', hys⟩; exact ⟨hys, hu'⟩
          | cons x xs ih =>
              rcases Bool.or_eq_false_iff.mp h with ⟨hx, hrest⟩
              have ⟨hxy, hu'⟩ := ih hrest
              exact ⟨Bool.or_eq_false_iff.mpr ⟨hx, hxy⟩, hu'⟩
        have ⟨hargs', hb0'⟩ := hsp vs₁ vs₂ (.ellBang [] b₀) ha
        have hb0'' : hasUnit b₀ = false := (Bool.or_eq_false_iff.mp hb0').2
        exact Bool.or_eq_false_iff.mpr ⟨hargs', hasUnit_ellSubst_false vs₁.length hb0'' b hb⟩
    | _, _, .betaWeaken0 _ _, hu => (Bool.or_eq_false_iff.mp hu).2
    | _, _, .betaContract0 b₀ c _ _ _, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨hb0, hc⟩
        exact hasUnit_ellSubst_false 0 hb0 _ (hasUnit_ellSubst_false 1 hb0 _ hc)
    | _, _, .stepLetUnitL h, hu | _, _, .stepAppL h, hu | _, _, .stepPairL h, hu
    | _, _, .stepLetPairL h, hu | _, _, .stepWeakenScrut h, hu | _, _, .stepContractScrut h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨ellStep_hasUnit_false h h1, h2⟩
    | _, _, .stepLetUnitR h, hu | _, _, .stepAppR h, hu | _, _, .stepPairR h, hu
    | _, _, .stepLetPairR h, hu | _, _, .stepWeakenBody h, hu | _, _, .stepContractBody h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨h1, ellStep_hasUnit_false h h2⟩
    | _, _, .stepLam h, hu => by simpa [hasUnit] using ellStep_hasUnit_false h hu
    | _, _, .stepInl h, hu => by simpa [hasUnit] using ellStep_hasUnit_false h hu
    | _, _, .stepInr h, hu => by simpa [hasUnit] using ellStep_hasUnit_false h hu
    | _, _, .stepTLam h, hu => by simpa [hasUnit] using ellStep_hasUnit_false h hu
    | _, _, .stepTApp h, hu => by simpa [hasUnit] using ellStep_hasUnit_false h hu
    | _, _, .stepCaseEnv h, hu => by
        simp only [hasUnit, Bool.or_eq_false_iff] at hu ⊢
        exact ⟨⟨⟨ellStepList_hasUnit_false h hu.1.1.1, hu.1.1.2⟩, hu.1.2⟩, hu.2⟩
    | _, _, .stepCaseScrut h, hu => by
        simp only [hasUnit, Bool.or_eq_false_iff] at hu ⊢
        exact ⟨⟨⟨hu.1.1.1, ellStep_hasUnit_false h hu.1.1.2⟩, hu.1.2⟩, hu.2⟩
    | _, _, .stepCaseL h, hu => by
        simp only [hasUnit, Bool.or_eq_false_iff] at hu ⊢
        exact ⟨⟨⟨hu.1.1.1, hu.1.1.2⟩, ellStep_hasUnit_false h hu.1.2⟩, hu.2⟩
    | _, _, .stepCaseR h, hu => by
        simp only [hasUnit, Bool.or_eq_false_iff] at hu ⊢
        exact ⟨⟨⟨hu.1.1.1, hu.1.1.2⟩, hu.1.2⟩, ellStep_hasUnit_false h hu.2⟩
    | _, _, .stepBangArgs h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨ellStepList_hasUnit_false h h1, h2⟩
    | _, _, .stepBangBody h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨h1, ellStep_hasUnit_false h h2⟩

  private theorem ellStepList_hasUnit_false : ∀ {ts ts' : List ELLTerm},
      ELLStepList ts ts' → hasUnitList ts = false → hasUnitList ts' = false
    | _, _, .head h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨ellStep_hasUnit_false h h1, h2⟩
    | _, _, .tail h, hu => by
        rcases Bool.or_eq_false_iff.mp hu with ⟨h1, h2⟩
        exact Bool.or_eq_false_iff.mpr ⟨h1, ellStepList_hasUnit_false h h2⟩
end

private theorem hasStrictELLList_nil_allNone : ∀ {Γ vts}, HasStrictELLList Γ [] [] vts → AllNone Γ
  | _, _, .nil hn => hn

private theorem hasStrictELLList_split_append : ∀ (vs₁ : List ELLTerm) {Γ u vs₂ As vts},
    HasStrictELLList Γ (vs₁ ++ u :: vs₂) As vts →
    ∃ Γu Γrest As₁ A₀ As₂ vt_u vrest,
      CtxSplit Γu Γrest Γ ∧ As = As₁ ++ A₀ :: As₂ ∧ As₁.length = vs₁.length ∧
      HasStrictELL Γu u (.bang A₀) vt_u ∧ HasStrictELLList Γrest (vs₁ ++ vs₂) (As₁ ++ As₂) vrest ∧
      ∀ ρ, vts ρ = envInsert vs₁.length (A := A₀) (vt_u ρ) (vrest ρ)
  | [], _, _, _, _, _, .cons (A := A₀) (vt := vt_u) (vts := vrest) hsp ht hts =>
      ⟨_, _, [], A₀, _, vt_u, vrest, hsp, rfl, rfl, ht, hts,
        fun ρ => (envInsert_zero (X := A₀) (vt_u ρ) (vrest ρ)).symm⟩
  | v :: vs₁, _, u, vs₂, _, _, .cons (A := Av) (vt := vt) (vts := vts_tail) hsp hv hts => by
      obtain ⟨Γu, Γrest, As₁, A₀, As₂, vt_u, vrest, hsp_rest, rfl, hlen, hu, hrest, hvts⟩ :=
        hasStrictELLList_split_append vs₁ hts
      obtain ⟨Γv', hsp1, hsp2⟩ := CtxSplit.assoc_right hsp_rest hsp.symm
      refine ⟨Γu, Γv', Av :: As₁, A₀, As₂, vt_u, fun ρ => envCons (A := Av) (vt ρ) (vrest ρ),
        hsp2, rfl, congrArg (· + 1) hlen, hu, .cons hsp1.symm hv hrest, fun ρ => ?_⟩
      dsimp only [List.length_cons]
      rw [hvts ρ, envInsert_succ_cons]

private theorem ctxIns_map_some : ∀ (As₁ : List LLLTy) (A₀ : LLLTy) (As₂ : List LLLTy),
    CtxIns As₁.length (some A₀) ((As₁ ++ As₂).map some) ((As₁ ++ A₀ :: As₂).map some)
  | [], _, _ => .zero
  | _ :: As₁, A₀, As₂ => .succ (ctxIns_map_some As₁ A₀ As₂)

private theorem allNone_replicate_ell (n : Nat) : AllNone (List.replicate n none) := by
  induction n with | zero => trivial | succ n ih => exact ih

private theorem hasUnit_ellSubst_bangArgs_false {s : ELLTerm} (_hs : hasUnit s = false)
    {vs₁ vs₂ : List ELLTerm} : hasUnitList (vs₁ ++ s :: vs₂) = false → hasUnitList (vs₁ ++ vs₂) = false := by
  intro h; induction vs₁ with
  | nil => exact (Bool.or_eq_false_iff.mp h).2
  | cons _ _ ih => rcases Bool.or_eq_false_iff.mp h with ⟨h1, h2⟩; exact Bool.or_eq_false_iff.mpr ⟨h1, ih h2⟩

private theorem hasUnit_mem_bangArgs_false {s : ELLTerm} :
    ∀ {vs₁ vs₂ : List ELLTerm}, hasUnitList (vs₁ ++ s :: vs₂) = false → hasUnit s = false
  | [], _, h => (Bool.or_eq_false_iff.mp h).1
  | _ :: _, _, h => hasUnit_mem_bangArgs_false (Bool.or_eq_false_iff.mp h).2

mutual
  private theorem ellRename_closedAt : ∀ (k : Nat) (ρ : Nat → Nat), (∀ x, x < k → ρ x = x) →
      ∀ t : ELLTerm, ellClosedAt k t = true → ellRename ρ t = t
    | k, ρ, hρ, .var y, hc => by
        simp only [ellClosedAt, decide_eq_true_eq] at hc
        simp [ellRename, hρ y hc]
    | _, _, _, .unitVal, _ => rfl
    | k, ρ, hρ, .letUnit s b, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        simp [ellRename, ellRename_closedAt k ρ hρ s hc.1, ellRename_closedAt k ρ hρ b hc.2]
    | k, ρ, hρ, .app f a, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        simp [ellRename, ellRename_closedAt k ρ hρ f hc.1, ellRename_closedAt k ρ hρ a hc.2]
    | k, ρ, hρ, .pair a b, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        simp [ellRename, ellRename_closedAt k ρ hρ a hc.1, ellRename_closedAt k ρ hρ b hc.2]
    | k, ρ, hρ, .weakenBang s b, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        simp [ellRename, ellRename_closedAt k ρ hρ s hc.1, ellRename_closedAt k ρ hρ b hc.2]
    | k, ρ, hρ, .lam A b, hc => by
        simp only [ellClosedAt] at hc
        have ih := ellRename_closedAt (k + 1) (liftRen 1 ρ)
          (fun | 0, _ => rfl | x + 1, hx => congrArg (· + 1) (hρ x (Nat.lt_of_succ_lt_succ hx))) b hc
        simp [ellRename, ih]
    | k, ρ, hρ, .letPair s b, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        have ihb := ellRename_closedAt (k + 2) (liftRen 2 ρ) (fun x hx => by
          by_cases h2 : x < 2
          · simp [liftRen, h2]
          · simp only [liftRen, h2, ↓reduceIte]; have := hρ (x - 2) (by omega); omega) b hc.2
        simp [ellRename, ellRename_closedAt k ρ hρ s hc.1, ihb]
    | k, ρ, hρ, .contractBang s b, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        have ihb := ellRename_closedAt (k + 2) (liftRen 2 ρ) (fun x hx => by
          by_cases h2 : x < 2
          · simp [liftRen, h2]
          · simp only [liftRen, h2, ↓reduceIte]; have := hρ (x - 2) (by omega); omega) b hc.2
        simp [ellRename, ellRename_closedAt k ρ hρ s hc.1, ihb]
    | k, ρ, hρ, .inl _ v, hc => congrArg (ELLTerm.inl _) (ellRename_closedAt k ρ hρ v hc)
    | k, ρ, hρ, .inr _ v, hc => congrArg (ELLTerm.inr _) (ellRename_closedAt k ρ hρ v hc)
    | k, ρ, hρ, .tLam b, hc => congrArg ELLTerm.tLam (ellRename_closedAt k ρ hρ b hc)
    | k, ρ, hρ, .tApp f _, hc => congrArg (ELLTerm.tApp · _) (ellRename_closedAt k ρ hρ f hc)
    | k, ρ, hρ, .caseSum env s _ _, hc => by
        simp only [ellClosedAt, Bool.and_eq_true] at hc
        simp [ellRename, ellRenameList_closedAt k ρ hρ env hc.1, ellRename_closedAt k ρ hρ s hc.2]
    | k, ρ, hρ, .ellBang args _, hc => by
        simp only [ellClosedAt] at hc
        simp [ellRename, ellRenameList_closedAt k ρ hρ args hc]

  private theorem ellRenameList_closedAt : ∀ (k : Nat) (ρ : Nat → Nat), (∀ x, x < k → ρ x = x) →
      ∀ ts : List ELLTerm, ellClosedAtList k ts = true → ellRenameList ρ ts = ts
    | _, _, _, [], _ => rfl
    | k, ρ, hρ, t :: ts, hc => by
        simp only [ellClosedAtList, Bool.and_eq_true] at hc
        simp [ellRenameList, ellRename_closedAt k ρ hρ t hc.1, ellRenameList_closedAt k ρ hρ ts hc.2]
end

private theorem ctxSplit_getElem?_some {Γ₁ Γ₂ Γ : LinCtx} (hsp : CtxSplit Γ₁ Γ₂ Γ) :
    (∀ (x : Nat) (A : LLLTy), Γ₁[x]? = some (some A) → Γ[x]? = some (some A)) ∧
    (∀ (x : Nat) (A : LLLTy), Γ₂[x]? = some (some A) → Γ[x]? = some (some A)) := by
  induction hsp with
  | nil => exact ⟨fun _ _ h => h, fun _ _ h => h⟩
  | cons he _ ih =>
      refine ⟨fun x A hx => ?_, fun x A hx => ?_⟩
      · cases x with
        | zero => cases he <;> simp at hx ⊢; subst hx; rfl
        | succ n => exact ih.1 n A hx
      · cases x with
        | zero => cases he <;> simp at hx ⊢; subst hx; rfl
        | succ n => exact ih.2 n A hx

mutual
  private theorem hasStrictELL_ext : ∀ {Γ t A vt}, HasStrictELL Γ t A vt →
      ∀ ρ₁ ρ₂, (∀ x B, Γ[x]? = some (some B) → ρ₁ x B = ρ₂ x B) → vt ρ₁ = vt ρ₂
    | _, _, _, _, .var hs, ρ₁, ρ₂, h => h _ _ (strictSingleton_getElem? hs)
    | _, _, _, _, .unitI _, _, _, _ => rfl
    | _, _, _, _, .lam (A := A) _ hb, ρ₁, ρ₂, h => by
        funext (x : Sem A)
        exact hasStrictELL_ext hb (envCons x ρ₁) (envCons x ρ₂) fun i B hi => by
          cases i with
          | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
          | succ n => exact h n B hi
    | _, _, _, _, .app hsp hf ha _ _, ρ₁, ρ₂, h => by
        have hsp' := ctxSplit_getElem?_some hsp
        have h1 := hasStrictELL_ext hf ρ₁ ρ₂ fun x B hx => h x B (hsp'.1 x B hx)
        have h2 := hasStrictELL_ext ha ρ₁ ρ₂ fun x B hx => h x B (hsp'.2 x B hx)
        dsimp only; rw [h1, h2]
    | _, _, _, _, .inl (A := A) hv, ρ₁, ρ₂, h => congrArg (semNat A) (hasStrictELL_ext hv ρ₁ ρ₂ h)
    | _, _, _, _, .inr (B := B) hv, ρ₁, ρ₂, h => congrArg (semNat B) (hasStrictELL_ext hv ρ₁ ρ₂ h)
    | _, _, _, _, .caseId hs, ρ₁, ρ₂, h => congrArg (· + 1) (hasStrictELL_ext hs ρ₁ ρ₂ h)
    | _, _, _, _, .bangI _ hargs hb _ _, ρ₁, ρ₂, h =>
        congrArg _ (hasStrictELLList_ext hargs ρ₁ ρ₂ h)
    | _, _, _, _, .contract (A := A) hsp _ hs hb _, ρ₁, ρ₂, h => by
        have hsp' := ctxSplit_getElem?_some hsp
        have ihs := hasStrictELL_ext hs ρ₁ ρ₂ fun x B hx => h x B (hsp'.1 x B hx)
        dsimp only; rw [ihs]
        refine hasStrictELL_ext hb _ _ fun i B hi => ?_
        cases i with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
        | succ j => cases j with
          | zero => simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hi; subst hi; rfl
          | succ m => exact h m B (hsp'.2 m B hi)

  private theorem hasStrictELLList_ext : ∀ {Γ ts As vts}, HasStrictELLList Γ ts As vts →
      ∀ ρ₁ ρ₂, (∀ x B, Γ[x]? = some (some B) → ρ₁ x B = ρ₂ x B) → vts ρ₁ = vts ρ₂
    | _, _, _, _, .nil _, _, _, _ => rfl
    | _, _, _, _, .cons (A := A) hsp ht hts, ρ₁, ρ₂, h => by
        have hsp' := ctxSplit_getElem?_some hsp
        have h1 := hasStrictELL_ext ht ρ₁ ρ₂ fun x B hx => h x B (hsp'.1 x B hx)
        have h2 := hasStrictELLList_ext hts ρ₁ ρ₂ fun x B hx => h x B (hsp'.2 x B hx)
        dsimp only; rw [h1, h2]
end

private theorem strictCtxSplit_none_right : ∀ (Γ : LinCtx), CtxSplit Γ (List.replicate Γ.length none) Γ
  | [] => .nil
  | none :: Γ => .cons .none (strictCtxSplit_none_right Γ)
  | some A :: Γ => .cons (.left A) (strictCtxSplit_none_right Γ)

private theorem hasStrictELL_replicateNone : ∀ (n : Nat) {t A vt},
    HasStrictELL [] t A vt → ellClosedAt 0 t = true →
    HasStrictELL (List.replicate n none) t A (fun _ => vt (fun _ T => semZero T))
  | 0, _, _, vt, ht, _ => by
      have hfn : vt = (fun _ => vt (fun _ T => semZero T)) :=
        funext fun ρ => hasStrictELL_ext ht ρ _ fun x _ hx => by simp at hx
      simpa [← hfn] using ht
  | n + 1, t, A, vt, ht, hc => by
      have ih := hasStrictELL_replicateNone n ht hc
      have h1 := hasStrictELL_insertNone 0 ih
      have hr : ellRename (insertRen 0) t = t := ellRename_closedAt 0 (insertRen 0) (fun _ h => by cases h) t hc
      simpa [ctxInsertNone, hr, List.replicate_succ] using h1

private theorem sumLinear_nonBangCons {A : LLLTy} (h : isBangTy A = false) (Γ : LinCtx) (d' : Nat)
    (dm : Nat → Nat) : sumLinear (some A :: Γ) (fun | 0 => d' | n + 1 => dm n) = d' + sumLinear Γ dm := by
  cases A <;> simp [isBangTy] at h <;> rfl

private theorem strict_bang0_inv : ∀ {Γ b₀ B vs}, HasStrictELL Γ (.ellBang [] b₀) (.bang B) vs →
    ∃ vb₀ : SemEnv → Sem B, AllNone Γ ∧ HasStrictELL [] b₀ B vb₀ ∧ ∀ ρ, vs ρ = vb₀ (fun _ T => semZero T)
  | _, _, _, _, .bangI _ (.nil hn) hb₀ _ _ => ⟨_, hn, hb₀, fun _ => rfl⟩

mutual
  private theorem hasStrictELL_step : ∀ {Γ t A vt}, HasStrictELL Γ t A vt →
      ∀ {t' : ELLTerm}, ELLStep t t' →
      ∃ vt', HasStrictELL Γ t' A vt' ∧
        ∀ dm ρ₁ ρ₂, EnvRel Γ dm ρ₁ ρ₂ →
          SemRel A (sumLinear Γ dm + 1) (vt ρ₁) (vt' ρ₂) ∧
          (NoOneCtx Γ → hasUnit t = false → SemRel A (sumLinear Γ dm) (vt ρ₁) (vt' ρ₂))
    | _, _, _, _, .var _, _, hs => by cases hs
    | _, _, _, _, .unitI _, _, hs => by cases hs
    | _, _, _, _, .lam (A := A) (B := B) ho hb, _, hstep => by
        cases hstep with
        | stepLam hs =>
            obtain ⟨vb', hb', hrel⟩ := hasStrictELL_step hb hs
            refine ⟨fun ρ x => vb' (envCons x ρ), .lam ho hb', fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · cases A with
              | bang _ =>
                  intro x y hxy
                  exact (hrel _ (envCons x ρ₁) (envCons y ρ₂) (envRel_cons hr hxy fun _ => rfl)).1
              | _ =>
                  intro d' x y hxy
                  have h1 := (hrel _ (envCons x ρ₁) (envCons y ρ₂)
                    (envRel_cons hr hxy (by simp [isBangTy]))).1
                  rw [sumLinear_nonBangCons (by rfl)] at h1
                  exact semRel_mono B (by omega) h1
            · cases A with
              | bang _ =>
                  intro x y hxy
                  exact (hrel _ (envCons x ρ₁) (envCons y ρ₂) (envRel_cons hr hxy fun _ => rfl)).2 ⟨rfl, hno⟩ hu
              | _ =>
                  intro d' x y hxy
                  have h0 := (hrel _ (envCons x ρ₁) (envCons y ρ₂)
                    (envRel_cons hr hxy (by simp [isBangTy]))).2 ⟨ho, hno⟩ hu
                  rw [sumLinear_nonBangCons (by rfl)] at h0
                  exact semRel_mono B (by omega) h0
    | _, _, _, _, .app (Γ₁ := Γ₁) (Γ₂ := Γ₂) (Γ := Γ) (A := A) (B := B) (vf := vf) (va := va)
        hsp hf ha h1 h2, _, hstep => by
        cases hstep with
        | betaLolli _ _ _ _ =>
            cases hf with
            | lam ho hb =>
                have ht' := hasStrictELL_subst hb .zero hsp ha h2
                have heq (ρ : SemEnv) : envInsert 0 (va ρ) ρ = envCons (va ρ) ρ := envInsert_zero (va ρ) ρ
                simp only [heq] at ht'
                refine ⟨_, ht', fun dm ρ₁ ρ₂ hr => ?_⟩
                have hsem := hasStrictELL_semRel (.app hsp (.lam ho hb) ha h1 h2) hr
                exact ⟨semRel_mono B (Nat.le_succ _) hsem, fun _ _ => hsem⟩
        | stepAppL hsf =>
            obtain ⟨vf', hf', hrelf⟩ := hasStrictELL_step hf hsf
            refine ⟨fun ρ => vf' ρ (va ρ), .app hsp hf' ha h1 h2, fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihf := (hrelf dm ρ₁ ρ₂ hr1).1; have iha := hasStrictELL_semRel ha hr2
              have hsp_sum := sumLinear_split hsp dm
              cases A with
              | bang _ =>
                  have h0 : sumLinear Γ₂ dm = 0 := allBangCtx_sumLinear dm (h2 rfl).1
                  rw [h0] at iha
                  have hres := ihf _ _ iha
                  exact semRel_mono B (by omega) hres
              | _ =>
                  have hres := ihf (sumLinear Γ₂ dm) _ _ iha
                  exact semRel_mono B (by omega) hres
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihf := (hrelf dm ρ₁ ρ₂ hr1).2 (noOneCtx_split hsp hno).1 (Bool.or_eq_false_iff.mp hu).1
              have iha := hasStrictELL_semRel ha hr2; have hsp_sum := sumLinear_split hsp dm
              cases A with
              | bang _ =>
                  have h0 : sumLinear Γ₂ dm = 0 := allBangCtx_sumLinear dm (h2 rfl).1
                  rw [h0] at iha
                  have hres := ihf _ _ iha
                  exact semRel_mono B (by omega) hres
              | _ =>
                  have hres := ihf (sumLinear Γ₂ dm) _ _ iha
                  exact semRel_mono B (by omega) hres
        | stepAppR hsa =>
            obtain ⟨va', ha', hrela⟩ := hasStrictELL_step ha hsa
            have h2' : isBangTy A = true → AllBangCtx Γ₂ ∧ hasUnit _ = false := fun hx =>
              ⟨(h2 hx).1, ellStep_hasUnit_false hsa (h2 hx).2⟩
            refine ⟨fun ρ => vf ρ (va' ρ), .app hsp hf ha' h1 h2', fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihf := hasStrictELL_semRel hf hr1; have hsp_sum := sumLinear_split hsp dm
              cases A with
              | bang _ =>
                  have hba := (h2 rfl).1
                  have iha := (hrela dm ρ₁ ρ₂ hr2).2 (allBangCtx_noOneCtx _ hba) (h2 rfl).2
                  rw [allBangCtx_sumLinear dm hba] at iha
                  have hres := ihf _ _ iha
                  exact semRel_mono B (by omega) hres
              | _ =>
                  have iha := (hrela dm ρ₁ ρ₂ hr2).1
                  have hres := ihf (sumLinear Γ₂ dm + 1) _ _ iha
                  exact semRel_mono B (by omega) hres
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihf := hasStrictELL_semRel hf hr1
              have iha := (hrela dm ρ₁ ρ₂ hr2).2 (noOneCtx_split hsp hno).2 (Bool.or_eq_false_iff.mp hu).2
              have hsp_sum := sumLinear_split hsp dm
              cases A with
              | bang _ =>
                  rw [allBangCtx_sumLinear dm (h2 rfl).1] at iha
                  have hres := ihf _ _ iha
                  exact semRel_mono B (by omega) hres
              | _ =>
                  have hres := ihf (sumLinear Γ₂ dm) _ _ iha
                  exact semRel_mono B (by omega) hres
    | _, _, _, _, .inl hv, _, hstep => by
        cases hstep with | stepInl h =>
        obtain ⟨vv', hv', hrel⟩ := hasStrictELL_step hv h
        exact ⟨_, .inl hv', fun dm ρ₁ ρ₂ hr =>
          ⟨semNat_semRel _ (hrel dm ρ₁ ρ₂ hr).1, fun hno hu => semNat_semRel _ ((hrel dm ρ₁ ρ₂ hr).2 hno hu)⟩⟩
    | _, _, _, _, .inr hv, _, hstep => by
        cases hstep with | stepInr h =>
        obtain ⟨vv', hv', hrel⟩ := hasStrictELL_step hv h
        exact ⟨_, .inr hv', fun dm ρ₁ ρ₂ hr =>
          ⟨semNat_semRel _ (hrel dm ρ₁ ρ₂ hr).1, fun hno hu => semNat_semRel _ ((hrel dm ρ₁ ρ₂ hr).2 hno hu)⟩⟩
    | _, _, _, _, .caseId (s := s) hs, _, hstep => by
        cases hstep with
        | betaOplusL _ _ _ _ _ _ _ _ =>
            cases hs with | inl hv =>
            refine ⟨_, .inl hv, fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have hsem := hasStrictELL_semRel (.inl (B := .one) hv) hr
              dsimp only at hsem ⊢
              change _ ≤ _ + sumLinear _ dm at hsem; change _ + 1 ≤ _ + (sumLinear _ dm + 1); omega
            · simp only [hasUnit, Bool.or_eq_false_iff] at hu
              have hno_one : noOneResult .one = true := noOneResult_of_hasStrictELL hv hno hu.1.1.2
              simp [noOneResult] at hno_one
        | betaOplusR _ _ _ _ _ _ _ _ =>
            cases hs with | inr hv =>
            refine ⟨_, .inr hv, fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have hsem := hasStrictELL_semRel (.inr (A := .one) hv) hr
              dsimp only at hsem ⊢
              change _ ≤ _ + sumLinear _ dm at hsem; change _ + 1 ≤ _ + (sumLinear _ dm + 1); omega
            · simp only [hasUnit, Bool.or_eq_false_iff] at hu
              have hno_one : noOneResult .one = true := noOneResult_of_hasStrictELL hv hno hu.1.1.2
              simp [noOneResult] at hno_one
        | stepCaseEnv he => cases he
        | stepCaseL hl => cases hl with | stepInl hl' => cases hl'
        | stepCaseR hr' => cases hr' with | stepInr hr'' => cases hr''
        | stepCaseScrut hsc =>
            obtain ⟨vs', hs', hrel⟩ := hasStrictELL_step hs hsc
            refine ⟨fun ρ => vs' ρ + 1, .caseId hs', fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have h1 := (hrel dm ρ₁ ρ₂ hr).1
              change _ ≤ _ + (sumLinear _ dm + 1) at h1; change _ + 1 ≤ _ + 1 + (sumLinear _ dm + 1); omega
            · simp only [hasUnit, Bool.or_eq_false_iff] at hu
              have h0 := (hrel dm ρ₁ ρ₂ hr).2 hno hu.1.1.2
              change _ ≤ _ + sumLinear _ dm at h0; change _ + 1 ≤ _ + 1 + sumLinear _ dm; omega
    | _, _, _, _, .bangI (As := As) (b := b) (vargs := vargs) (vb := vb) hba hargs hb hno hu, _, hstep => by
        cases hstep with
        | betaBang vs₁ vs₂ b₀ _ _ hc =>
            obtain ⟨Γu, Γrest, As₁, A₀, As₂, vt_u, vrest, hsp_u, rfl, hlen1, hu_ty, hrest_ty, hvargs⟩ :=
              hasStrictELLList_split_append vs₁ hargs
            obtain ⟨vb₀, hn_u, hb₀, hvs₀⟩ := strict_bang0_inv hu_ty
            obtain rfl := ctxSplit_allNone_left hsp_u hn_u
            have hu_mem : hasUnit (.ellBang [] b₀) = false := hasUnit_mem_bangArgs_false hu
            have hu_b0 : hasUnit b₀ = false := (Bool.or_eq_false_iff.mp hu_mem).2
            have hu_rest : hasUnitList (vs₁ ++ vs₂) = false := hasUnit_ellSubst_bangArgs_false hu_mem hu
            have hno' : NoOneCtx ((As₁ ++ As₂).map some) :=
              ctxIns_noOneCtx (ctxIns_map_some As₁ A₀ As₂) hno
            have hci : CtxIns vs₁.length (some A₀) ((As₁ ++ As₂).map some)
                ((As₁ ++ A₀ :: As₂).map some) := by
              rw [← hlen1]; exact ctxIns_map_some As₁ A₀ As₂
            have hb0_weak := hasStrictELL_replicateNone ((As₁ ++ As₂).map some).length hb₀ hc
            have hb' := hasStrictELL_subst hb hci (strictCtxSplit_none_right _) hb0_weak
              (fun _ => ⟨allNone_allBangCtx (allNone_replicate_ell _), hu_b0⟩)
            refine ⟨_, .bangI hba hrest_ty hb' hno' hu_rest, fun dm ρ₁ ρ₂ hr => ?_⟩
            dsimp only; rw [← hvs₀ ρ₂, ← hvargs ρ₂]
            have hsem := hasStrictELL_semRel (.bangI hba hargs hb hno hu) hr
            exact ⟨semRel_mono _ (Nat.le_succ _) hsem, fun _ _ => hsem⟩
        | stepBangArgs ha =>
            obtain ⟨vargs', hargs', hrel_args⟩ := hasStrictELLList_step hargs hba hu ha
            refine ⟨fun ρ => vb (vargs' ρ), .bangI hba hargs' hb hno (ellStepList_hasUnit_false ha hu),
              fun dm ρ₁ ρ₂ hr => ?_⟩
            have hsem := hasStrictELL_semRel hb (hrel_args dm ρ₁ ρ₂ hr)
            rw [sumLinear_zero] at hsem
            exact ⟨semRel_mono _ (Nat.zero_le _) hsem, fun _ _ => semRel_mono _ (Nat.zero_le _) hsem⟩
        | stepBangBody hb' =>
            obtain ⟨vb', hb_new, hrel_b⟩ := hasStrictELL_step hb hb'
            refine ⟨fun ρ => vb' (vargs ρ), .bangI hba hargs hb_new hno hu, fun dm ρ₁ ρ₂ hr => ⟨?_, fun _ hu_t => ?_⟩⟩
            · have ihr := hasStrictELLList_semRel hargs hba hr
              have hsem := (hrel_b _ (vargs ρ₁) (vargs ρ₂) ihr).1
              rw [sumLinear_zero] at hsem
              exact semRel_mono _ (by omega) hsem
            · have ihr := hasStrictELLList_semRel hargs hba hr
              have hsem := (hrel_b _ (vargs ρ₁) (vargs ρ₂) ihr).2 hno (Bool.or_eq_false_iff.mp hu_t).2
              rw [sumLinear_zero] at hsem
              exact semRel_mono _ (Nat.zero_le _) hsem
    | _, _, _, _, .contract (Γ := Γ) (A := A) (C := C) (vs := vs) (vb := vb) hsp hba hs hb hus, _, hstep => by
        cases hstep with
        | betaContract0 b₀ c hc _ _ =>
            obtain ⟨vb₀, hn_s, hb₀, hvs₀⟩ := strict_bang0_inv hs
            obtain rfl := ctxSplit_allNone_left hsp hn_s
            let v₀ : Sem (.bang A) := vb₀ (fun _ T => semZero T)
            let e₀ : ELLTerm := .ellBang [] b₀
            have hce0 : ellClosedAt 0 e₀ = true := by simp [e₀, ellClosedAt, ellClosedAtList]
            have he₀ : HasStrictELL [] e₀ (.bang A) (fun _ => v₀) :=
              .bangI trivial (.nil trivial) hb₀ trivial rfl
            have hc1 := hasStrictELL_subst hb (.succ .zero) (strictCtxSplit_none_right (some (.bang A) :: _))
              (hasStrictELL_replicateNone (_ + 1) he₀ hce0)
              (fun _ => ⟨allNone_allBangCtx (allNone_replicate_ell _), hus⟩)
            have hc0 := hasStrictELL_subst hc1 .zero (strictCtxSplit_none_right _)
              (hasStrictELL_replicateNone _ he₀ hce0)
              (fun _ => ⟨allNone_allBangCtx (allNone_replicate_ell _), hus⟩)
            have hfn (ρ : SemEnv) : vb (envCons (A := .bang A) (vs ρ) (envCons (A := .bang A) (vs ρ) ρ)) =
                vb (envInsert (0 + 1) v₀ (envInsert 0 v₀ ρ)) :=
              congrArg vb (by rw [hvs₀ ρ, envInsert_zero, envInsert_succ_cons, envInsert_zero])
            refine ⟨_, hc0, fun dm ρ₁ ρ₂ hr => ?_⟩
            dsimp only; rw [hfn ρ₁]
            have hsem := hasStrictELL_semRel hc0 hr
            exact ⟨semRel_mono C (Nat.le_succ _) hsem, fun _ _ => hsem⟩
        | stepContractScrut hs' =>
            obtain ⟨vs', hsn, hrel_s⟩ := hasStrictELL_step hs hs'
            refine ⟨fun ρ => vb (envCons (A := .bang A) (vs' ρ) (envCons (A := .bang A) (vs' ρ) ρ)),
              .contract hsp hba hsn hb (ellStep_hasUnit_false hs' hus), fun dm ρ₁ ρ₂ hr => ?_⟩
            have ⟨hr1, hr2⟩ := envRel_split hsp hr
            have ihs := (hrel_s dm ρ₁ ρ₂ hr1).2 (allBangCtx_noOneCtx _ hba) hus
            rw [allBangCtx_sumLinear dm hba] at ihs
            have ihb := hasStrictELL_semRel hb (envRel_cons (envRel_cons hr2 ihs fun _ => rfl) ihs fun _ => rfl)
            rw [sumLinear_bangCons A (some (.bang A) :: _), sumLinear_bangCons A _] at ihb
            have hsp_sum := sumLinear_split hsp dm
            have h0 : SemRel C (sumLinear Γ dm) _ _ := semRel_mono C (by omega) ihb
            exact ⟨semRel_mono C (Nat.le_succ _) h0, fun _ _ => h0⟩
        | stepContractBody hb' =>
            obtain ⟨vb', hbn, hrel_b⟩ := hasStrictELL_step hb hb'
            refine ⟨fun ρ => vb' (envCons (A := .bang A) (vs ρ) (envCons (A := .bang A) (vs ρ) ρ)),
              .contract hsp hba hs hbn hus, fun dm ρ₁ ρ₂ hr => ⟨?_, fun hno hu => ?_⟩⟩
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihs := hasStrictELL_semRel hs hr1
              rw [allBangCtx_sumLinear dm hba] at ihs
              have ihb := (hrel_b _ _ _ (envRel_cons (envRel_cons hr2 ihs fun _ => rfl) ihs fun _ => rfl)).1
              rw [sumLinear_bangCons A (some (.bang A) :: _), sumLinear_bangCons A _] at ihb
              have hsp_sum := sumLinear_split hsp dm
              exact semRel_mono C (by omega) ihb
            · have ⟨hr1, hr2⟩ := envRel_split hsp hr
              have ihs := hasStrictELL_semRel hs hr1
              rw [allBangCtx_sumLinear dm hba] at ihs
              have ihb := (hrel_b _ _ _ (envRel_cons (envRel_cons hr2 ihs fun _ => rfl) ihs fun _ => rfl)).2
                ⟨rfl, rfl, (noOneCtx_split hsp hno).2⟩ (Bool.or_eq_false_iff.mp hu).2
              rw [sumLinear_bangCons A (some (.bang A) :: _), sumLinear_bangCons A _] at ihb
              have hsp_sum := sumLinear_split hsp dm
              exact semRel_mono C (by omega) ihb

  private theorem hasStrictELLList_step : ∀ {Γ ts As vts}, HasStrictELLList Γ ts As vts →
      AllBangCtx Γ → hasUnitList ts = false → ∀ {ts' : List ELLTerm}, ELLStepList ts ts' →
      ∃ vts', HasStrictELLList Γ ts' As vts' ∧
        ∀ dm ρ₁ ρ₂, EnvRel Γ dm ρ₁ ρ₂ →
          EnvRel (As.map some) (fun _ => 0) (vts ρ₁) (vts' ρ₂)
    | _, _, _, _, .nil _, _, _, _, hs => by cases hs
    | _, _, _, _, .cons (A := A) (vt := vt) (vts := vts) hsp ht hts, hba, hu, _, hs => by
        have ⟨hb1, hb2⟩ := allBangCtx_split hsp hba
        rcases Bool.or_eq_false_iff.mp hu with ⟨hut, huts⟩
        cases hs with
        | head h =>
            obtain ⟨vt', ht', hrelt⟩ := hasStrictELL_step ht h
            refine ⟨fun ρ => envCons (A := A) (vt' ρ) (vts ρ), .cons hsp ht' hts, fun dm ρ₁ ρ₂ hr => ?_⟩
            have ⟨hr1, hr2⟩ := envRel_split hsp hr
            have iht := (hrelt dm ρ₁ ρ₂ hr1).2 (allBangCtx_noOneCtx _ hb1) hut
            rw [allBangCtx_sumLinear dm hb1] at iht
            exact envRel_zero_cons (hasStrictELLList_semRel hts hb2 hr2) iht
        | tail h =>
            obtain ⟨vts', hts', hrelts⟩ := hasStrictELLList_step hts hb2 huts h
            refine ⟨fun ρ => envCons (A := A) (vt ρ) (vts' ρ), .cons hsp ht hts', fun dm ρ₁ ρ₂ hr => ?_⟩
            have ⟨hr1, hr2⟩ := envRel_split hsp hr
            have iht := hasStrictELL_semRel ht hr1
            rw [allBangCtx_sumLinear dm hb1] at iht
            exact envRel_zero_cons (hrelts dm ρ₁ ρ₂ hr2) iht
end

private def StrictNFProp (t : ELLTerm) : (A : LLLTy) → (SemEnv → Sem A) → Prop
  | .one, vt => ∀ ρ, vt ρ = 0
  | .oplus .one .one, vt => (∃ v, t = .inl .one v ∨ t = .inr .one v) ∧ ∀ ρ, vt ρ = 0
  | .lolli _ _, _ => ∃ X b, t = .lam X b
  | .bang B, vt =>
      (∃ b, t = .ellBang [] b) ∧
      match B with | .oplus .one .one => ∀ ρ, vt ρ = 0 | _ => True
  | _, _ => True

private theorem strict_nf_prop : ∀ {Γ t A vt}, HasStrictELL Γ t A vt →
    Γ = [] → NormalForm ELLStep t → StrictNFProp t A vt
  | _, _, _, _, .var hs, rfl, _ => by cases hs
  | _, _, _, _, .unitI _, _, _ => fun _ => rfl
  | _, _, _, _, .lam _ _, _, _ => ⟨_, _, rfl⟩
  | _, _, _, _, .app (A := A) hsp hf ha _ _, rfl, hnf => by
      cases hsp
      have hnf_f : NormalForm ELLStep _ := fun _ hs => hnf _ (.stepAppL hs)
      obtain ⟨_, b', hlam⟩ := strict_nf_prop hf rfl hnf_f
      subst hlam
      cases hf with
      | lam _ hb' =>
          have hocc : ellOccCount 0 b' ≤ 1 := by
            have := (hasStrictELL_occ_closed hb').1 0
            simp only [List.getElem?_cons_zero, strictSlotWt] at this
            omega
          exact False.elim (hnf _ (.betaLolli A b' _ hocc))
  | _, _, _, _, .inl (A := X) (B := Y) hv, rfl, hnf => by
      have hnf_v : NormalForm ELLStep _ := fun _ hs => hnf _ (.stepInl hs)
      have ih := strict_nf_prop hv rfl hnf_v
      cases X with
      | one => cases Y with
        | one => exact ⟨⟨_, Or.inl rfl⟩, ih⟩
        | _ => trivial
      | _ => trivial
  | _, _, _, _, .inr (A := X) (B := Y) hv, rfl, hnf => by
      have hnf_v : NormalForm ELLStep _ := fun _ hs => hnf _ (.stepInr hs)
      have ih := strict_nf_prop hv rfl hnf_v
      cases X with
      | one => cases Y with
        | one => exact ⟨⟨_, Or.inr rfl⟩, ih⟩
        | _ => trivial
      | _ => trivial
  | _, _, _, _, .caseId hs, rfl, hnf => by
      have hnf_s : NormalForm ELLStep _ := fun _ hs' => hnf _ (.stepCaseScrut hs')
      obtain ⟨⟨v, rfl | rfl⟩, _⟩ := strict_nf_prop hs rfl hnf_s
      · exact False.elim (hnf _ (.betaOplusL .one v (.inl .one (.var 0)) (.inr .one (.var 0)) []
          (by decide) (fun _ h => by cases h) rfl))
      · exact False.elim (hnf _ (.betaOplusR .one v (.inl .one (.var 0)) (.inr .one (.var 0)) []
          (by decide) (fun _ h => by cases h) rfl))
  | _, _, _, _, .bangI (B := B) (b := b) _ hargs hb _ _, rfl, hnf => by
      cases hargs with
      | nil _ =>
          have hnf_b : NormalForm ELLStep _ := fun _ hs => hnf _ (.stepBangBody hs)
          have ih := strict_nf_prop hb rfl hnf_b
          refine ⟨⟨_, rfl⟩, ?_⟩
          cases B with
          | oplus X Y => cases X with
            | one => cases Y with
              | one => exact fun _ => ih.2 _
              | _ => trivial
            | _ => trivial
          | _ => trivial
      | cons hsp ht hts =>
          cases hsp
          have hnfa : NormalForm ELLStep _ := fun _ hs => hnf _ (.stepBangArgs (.head hs))
          obtain ⟨b₀, rfl⟩ := (strict_nf_prop ht rfl hnfa).1
          obtain ⟨_, _, hb₀, _⟩ := strict_bang0_inv ht
          have hc : ellClosedAt 0 b₀ = true := (hasStrictELL_occ_closed hb₀).2
          have hocc : ellOccCount 0 b ≤ 1 := by
            have := (hasStrictELL_occ_closed hb).1 0
            simp only [List.map_cons, List.getElem?_cons_zero, strictSlotWt] at this
            omega
          exact False.elim (hnf _ (.betaBang [] _ b₀ b hocc hc))
  | _, _, _, _, .contract (b := b) hsp _ hs hb _, rfl, hnf => by
      cases hsp
      have hnf_s : NormalForm ELLStep _ := fun _ hs' => hnf _ (.stepContractScrut hs')
      obtain ⟨b₀, rfl⟩ := (strict_nf_prop hs rfl hnf_s).1
      obtain ⟨_, _, hb₀, _⟩ := strict_bang0_inv hs
      have hc : ellClosedAt 0 b₀ = true := (hasStrictELL_occ_closed hb₀).2
      have hocc0 : ellOccCount 0 b ≤ 1 := by
        have := (hasStrictELL_occ_closed hb).1 0
        simp only [List.getElem?_cons_zero, strictSlotWt] at this
        omega
      have hocc1 : ellOccCount 1 b ≤ 1 := by
        have := (hasStrictELL_occ_closed hb).1 1
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, strictSlotWt] at this
        omega
      exact False.elim (hnf _ (.betaContract0 b₀ b hc hocc0 hocc1))

private theorem hasStrictELL_steps : ∀ {t m nf}, ELLSteps t m nf →
    ∀ {vt : SemEnv → Sem (.bang (.oplus .one .one))}, HasStrictELL [] t (.bang (.oplus .one .one)) vt →
    ∀ ρ, ∃ vt', HasStrictELL [] nf (.bang (.oplus .one .one)) vt' ∧ vt ρ ≤ vt' ρ + m
  | t, 0, _, .refl _, vt, ht, _ => ⟨vt, ht, Nat.le_add_right _ _⟩
  | t, m + 1, nf, .step hs hrest, vt, ht, ρ => by
      obtain ⟨vt₁, ht₁, hrel⟩ := hasStrictELL_step ht hs
      have hle1 : vt ρ ≤ vt₁ ρ + 1 :=
        (hrel (fun _ => 0) ρ ρ (fun _ _ hx => by simp at hx)).1
      obtain ⟨vt', ht', hle2⟩ := hasStrictELL_steps hrest ht₁ ρ
      exact ⟨vt', ht', Nat.le_trans hle1 (Nat.le_trans (Nat.add_le_add_right hle2 1) (by omega))⟩

private theorem ellBase_strict :
    HasStrictELL [] ellBase (.bang expFnTy) (fun _ (x : Nat) => Nat.add x 1) := by
  have hb : HasStrictELL [some expBitTy]
      (.caseSum [] (.var 0) (.inl .one (.var 0)) (.inr .one (.var 0))) expBitTy
      (fun ρ => Nat.add (ρ 0 expBitTy) 1) := .caseId (.var (.head trivial))
  have hl : HasStrictELL [] ellBaseBody expFnTy (fun _ (x : Nat) => Nat.add x 1) := by
    have hfn : (fun (ρ : SemEnv) (x : Sem expBitTy) => Nat.add (envCons (A := expBitTy) x ρ 0 expBitTy) 1) =
        (fun _ (x : Nat) => Nat.add x 1) := by
      funext ρ x; simp [envCons]
    dsimp only [ellBaseBody]; rw [← hfn]; exact .lam (A := expBitTy) rfl hb
  exact .bangI (Γ := []) (As := []) trivial (.nil trivial) hl trivial rfl

private theorem ellDup_strict :
    HasStrictELL [] ellDup (.lolli (.bang expFnTy) (.bang expFnTy)) (fun _ f x => f (f x)) := by
  have hv1 : HasStrictELL [none, some expFnTy, none] (.var 1) expFnTy (fun ρ => ρ 1 expFnTy) :=
    .var (.tail (.head trivial))
  have hv2 : HasStrictELL [none, none, some expFnTy] (.var 2) expFnTy (fun ρ => ρ 2 expFnTy) :=
    .var (.tail (.tail (.head trivial)))
  have hv0 : HasStrictELL [some expBitTy, none, none] (.var 0) expBitTy (fun ρ => ρ 0 expBitTy) :=
    .var (.head trivial)
  have hsp_in : CtxSplit [none, none, some expFnTy] [some expBitTy, none, none] [some expBitTy, none, some expFnTy] :=
    .cons (.right expBitTy) (.cons .none (.cons (.left expFnTy) .nil))
  have happ_in := HasStrictELL.app hsp_in hv2 hv0 (fun h => by cases h) (fun h => by cases h)
  have hsp_out : CtxSplit [none, some expFnTy, none] [some expBitTy, none, some expFnTy]
      [some expBitTy, some expFnTy, some expFnTy] :=
    .cons (.right expBitTy) (.cons (.left expFnTy) (.cons (.right expFnTy) .nil))
  have happ_out := HasStrictELL.app hsp_out hv1 happ_in (fun h => by cases h) (fun h => by cases h)
  have hlam := HasStrictELL.lam (A := expBitTy) rfl happ_out
  have hsp_args2 : CtxSplit [none, some (.bang expFnTy), none] [none, none, none] [none, some (.bang expFnTy), none] :=
    .cons .none (.cons (.left (.bang expFnTy)) (.cons .none .nil))
  have hargs2 := HasStrictELLList.cons hsp_args2 (.var (.tail (.head trivial))) (.nil trivial)
  have hsp_args1 : CtxSplit [some (.bang expFnTy), none, none] [none, some (.bang expFnTy), none]
      [some (.bang expFnTy), some (.bang expFnTy), none] :=
    .cons (.left (.bang expFnTy)) (.cons (.right (.bang expFnTy)) (.cons .none .nil))
  have hargs1 := HasStrictELLList.cons hsp_args1 (.var (.head trivial)) hargs2
  have hbang := HasStrictELL.bangI (Γ := [some (.bang expFnTy), some (.bang expFnTy), none])
    trivial hargs1 hlam ⟨rfl, rfl, trivial⟩ rfl
  have hsp_c : CtxSplit [some (.bang expFnTy)] [none] [some (.bang expFnTy)] :=
    .cons (.left (.bang expFnTy)) .nil
  have hcon := HasStrictELL.contract hsp_c trivial (.var (.head trivial)) hbang rfl
  have houter := HasStrictELL.lam (A := .bang expFnTy) rfl hcon
  have hfn : (fun (_ : SemEnv) (f : Sem (.bang expFnTy)) (x : Sem expBitTy) =>
      envCons (A := expBitTy) x (envCons (A := expFnTy) f (envCons (A := expFnTy) f
        (fun _ T => semZero T))) 1 expFnTy
      (envCons (A := expBitTy) x (envCons (A := expFnTy) f (envCons (A := expFnTy) f
        (fun _ T => semZero T))) 2 expFnTy
      (envCons (A := expBitTy) x (envCons (A := expFnTy) f (envCons (A := expFnTy) f
        (fun _ T => semZero T))) 0 expBitTy))) = (fun _ f x => f (f x)) := by
    funext ρ f x; simp [envCons]
  dsimp only [ellDup]; rw [← hfn]; exact houter

private theorem ellExpTerm_hasUnit : ∀ n : Nat, hasUnit (ellExpTerm n) = false
  | 0 => rfl
  | n + 1 => by simp [ellExpTerm, hasUnit, hasUnitList, ellExpTerm_hasUnit n, ellDup]

private theorem ellExpTerm_strict : ∀ n : Nat,
    HasStrictELL [] (ellExpTerm n) (.bang expFnTy) (fun _ (x : Nat) => Nat.add x (2 ^ n))
  | 0 => ellBase_strict
  | n + 1 => by
      have ih := ellExpTerm_strict n
      have hfn : (fun (_ : SemEnv) (x : Nat) => Nat.add (Nat.add x (2 ^ n)) (2 ^ n)) =
          (fun _ (x : Nat) => Nat.add x (2 ^ (n + 1))) := by
        funext _ x; simp [Nat.add_assoc, Nat.pow_succ, Nat.mul_two]
      dsimp only [ellExpTerm]; rw [← hfn]
      exact HasStrictELL.app .nil ellDup_strict ih (fun _ => trivial) (fun _ => ⟨trivial, ellExpTerm_hasUnit n⟩)

private theorem ellRunExp_strict (n : Nat) :
    HasStrictELL [] (ellRunExp n) (.bang expBitTy) (fun _ => (2 ^ n : Nat)) := by
  have hsp : CtxSplit [some expFnTy] [none] [some expFnTy] :=
    .cons (.left expFnTy) .nil
  have happ := HasStrictELL.app hsp (.var (.head trivial))
    (.inl (A := .one) (B := .one) (.unitI trivial)) (fun h => by cases h) (fun h => by cases h)
  have hargs := HasStrictELLList.cons (.cons (.left (.bang expFnTy)) .nil) (.var (.head trivial)) (.nil trivial)
  have hbang := HasStrictELL.bangI (Γ := [some (.bang expFnTy)]) trivial hargs happ ⟨rfl, trivial⟩ rfl
  have hlam := HasStrictELL.lam (A := .bang expFnTy) rfl hbang
  have hfn : (fun (_ : SemEnv) =>
      envCons (A := expFnTy) (fun (x : Nat) => Nat.add x (2 ^ n))
        (fun _ T => semZero T) 0 expFnTy (semNat .one 0)) =
      (fun _ => (2 ^ n : Nat)) := by
    funext _; simp only [envCons, semNat, ↓reduceDIte]; change 0 + 2 ^ n = 2 ^ n; exact Nat.zero_add _
  dsimp only [ellRunExp]; rw [← hfn]
  exact HasStrictELL.app .nil hlam (ellExpTerm_strict n) (fun _ => trivial) (fun _ => ⟨trivial, ellExpTerm_hasUnit n⟩)

/-- Adding unconstrained `2`-premise `!`-promotion to `LLL2` yields an exponential step lower bound:
`ellRunExp n` has box depth `≤ 1`, AST size `≤ 13 * n + 20`, and an `ELL2` derivation, yet every
normalizing `ELL2` reduction trace requires at least `2 ^ n` steps (in contrast to `LLL2`'s
`(2 * S)^{2^{d + 1}}` polynomial normalization bound `lll_poly_normalization_bound`). -/
theorem multiPremise_bang_yields_exponential_blowup (n : Nat) :
    ellBoxDepth (ellRunExp n) ≤ 1 ∧
    ellTermSize (ellRunExp n) ≤ 13 * n + 20 ∧
    HasELLType [] (ellRunExp n) (.bang expBitTy) ∧
    (∃ nf m, ELLSteps (ellRunExp n) m nf ∧ NormalForm ELLStep nf) ∧
    (∀ nf m, ELLSteps (ellRunExp n) m nf → NormalForm ELLStep nf → 2 ^ n ≤ m) := by
  refine ⟨ellRunExp_boxDepth n, ellRunExp_termSize n, ellRunExp_typed n,
    ellRunExp_reaches_normalForm n, fun nf m hsteps hnf => ?_⟩
  let ρ₀ : SemEnv := fun _ T => semZero T
  obtain ⟨vt', hvt', hle⟩ := hasStrictELL_steps hsteps (ellRunExp_strict n) ρ₀
  let x : Nat := vt' ρ₀
  have hx : x = 0 := (strict_nf_prop hvt' rfl hnf).2 ρ₀
  have hle' : 2 ^ n ≤ x + m := hle
  omega

end ExpSeparation

end PNP.LightLinearLogic

