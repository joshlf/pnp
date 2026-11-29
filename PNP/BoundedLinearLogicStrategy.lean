/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/

import PNP.BoundedLinearLogicNorm
import PNP.SoftLinearLogicTokens

/-!
# Deterministic Reduction Strategy for Bounded Linear Logic (`PNP.BoundedLinearLogicStrategy`)

This module justifies, on well-typed `BLL2` proof terms, the unchecked deterministic
leftmost-outermost reduction strategy that the polynomial-time token evaluator of
`PNP.BoundedLinearLogicSound` executes: first the structural reducer `bllStructNext`
(contraction, digging, head merging), and otherwise the published soft reducer `rawNextStep`.

## Main Components

1. **Ranks Are Bounded by Size (`hasBLLType_maxRank_le_termSize`):**
   In a well-typed term every multiplexing rank is at most the node count, because each of the
   `r` variables bound by `letBang r` occurs exactly once.
2. **Structural Strategy (`bllStructNext_sound`, `bllStructNext_ne_none`):**
   On typed terms every result of `bllStructNext` is a genuine structural step, and
   `bllStructNext` finds a redex whenever a structural step exists.
3. **Soft Strategy (`rawNextStep_sound_bll`):**
   On `BLL2`-typed terms every result of the published unchecked soft reducer `rawNextStep` is
   a genuine `SLLStep`.

Prior art and the exact formalized `BLL2` fragment are documented in
`PNP.BoundedLinearLogicCore`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.BoundedLinearLogic

open PNP.SoftLinearLogic

/-! ## Section 1: Multiplexing Ranks Are Bounded by Size -/

/-- Prefix sums are additive. -/
theorem sumBelow_add (f g : Nat → Nat) :
    ∀ n : Nat, ResPoly.sumBelow (fun x => f x + g x) n =
      ResPoly.sumBelow f n + ResPoly.sumBelow g n
  | 0 => rfl
  | n + 1 => by
      simp only [ResPoly.sumBelow, sumBelow_add f g n]
      omega

/-- Prefix sums are monotone in their length. -/
theorem sumBelow_le_succ (f : Nat → Nat) (n : Nat) :
    ResPoly.sumBelow f n ≤ ResPoly.sumBelow f (n + 1) :=
  Nat.le_add_right _ _

/-- A prefix sum of a shifted function is bounded by the longer unshifted prefix sum. -/
theorem sumBelow_shift_le (f : Nat → Nat) (k : Nat) :
    ∀ n : Nat, ResPoly.sumBelow (fun x => f (x + k)) n ≤ ResPoly.sumBelow f (n + k)
  | 0 => Nat.zero_le _
  | n + 1 => by
      have ih := sumBelow_shift_le f k n
      simp only [ResPoly.sumBelow, Nat.add_right_comm n 1 k]
      omega

/-- Prefix sums only depend on the values below their length. -/
theorem sumBelow_congr {f g : Nat → Nat} :
    ∀ n : Nat, (∀ x, x < n → f x = g x) → ResPoly.sumBelow f n = ResPoly.sumBelow g n
  | 0, _ => rfl
  | n + 1, h => by
      have ih := sumBelow_congr n (fun x hx => h x (Nat.lt_succ_of_lt hx))
      simp only [ResPoly.sumBelow, ih, h n (Nat.lt_succ_self n)]

/-- A prefix sum of a point indicator is at most `1`. -/
theorem sumBelow_indicator_le (y : Nat) :
    ∀ n : Nat, ResPoly.sumBelow (fun x => if (x == y) = true then 1 else 0) n ≤
      if y < n then 1 else 0
  | 0 => by
      simp [ResPoly.sumBelow]
  | n + 1 => by
      have ih := sumBelow_indicator_le y n
      simp only [ResPoly.sumBelow]
      by_cases h1 : y < n
      · have hne : (n == y) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          omega
        simp only [h1, ↓reduceIte] at ih
        simp only [hne, show y < n + 1 by omega]
        simp only [Bool.false_eq_true, ↓reduceIte]
        omega
      · simp only [h1, ↓reduceIte] at ih
        by_cases h2 : n = y
        · subst h2
          simp only [beq_self_eq_true, ↓reduceIte, show n < n + 1 by omega]
          omega
        · have hne : (n == y) = false := by
            simp only [beq_eq_false_iff_ne, ne_eq]
            exact h2
          simp only [hne, Bool.false_eq_true, ↓reduceIte]
          split <;> omega

/-- The total number of occurrences of the variables below `n` is bounded by the node count. -/
theorem occSum_le_termSize :
    (∀ (t : SLLTerm) (n : Nat), ResPoly.sumBelow (fun x => occCount x t) n ≤ termSize t) ∧
    (∀ (ts : List SLLTerm) (n : Nat),
      ResPoly.sumBelow (fun x => occCountList x ts) n ≤ termSizeList ts) := by
  apply SLLTerm.inductWithList
  · intro y n
    have h := sumBelow_indicator_le y n
    simp only [occCount, termSize]
    split at h <;> omega
  · intro n
    simp only [occCount, termSize, ResPoly.sumBelow_const 0 n]
    omega
  · intro t u iht ihu n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := iht n
    have h2 := ihu n
    omega
  · intro u ihu n
    simp only [occCount, termSize]
    have h1 := sumBelow_shift_le (fun x => occCount x u) 1 n
    have h2 := ihu (n + 1)
    omega
  · intro u v ihu ihv n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := ihu n
    have h2 := ihv n
    omega
  · intro u v ihu ihv n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := ihu n
    have h2 := ihv n
    omega
  · intro t u iht ihu n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := iht n
    have h2 := sumBelow_shift_le (fun x => occCount x u) 2 n
    have h3 := ihu (n + 2)
    omega
  · intro t iht n
    simp only [occCount, termSize]
    have h1 := iht n
    omega
  · intro t iht n
    simp only [occCount, termSize]
    have h1 := iht n
    omega
  · intro env t u₁ u₂ ihe iht _ _ n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := ihe n
    have h2 := iht n
    omega
  · intro u ihu n
    simp only [occCount, termSize]
    have h1 := ihu n
    omega
  · intro u ihu n
    simp only [occCount, termSize]
    have h1 := ihu n
    omega
  · intro args v iha _ n
    simp only [occCount, termSize]
    have h1 := iha n
    omega
  · intro r z u ihz ihu n
    simp only [occCount, termSize, sumBelow_add]
    have h1 := ihz n
    have h2 := sumBelow_shift_le (fun x => occCount x u) r n
    have h3 := ihu (n + r)
    omega
  · intro n
    simp only [occCountList, termSizeList, ResPoly.sumBelow_const 0 n]
    omega
  · intro t ts iht ihts n
    simp only [occCountList, termSizeList, sumBelow_add]
    have h1 := iht n
    have h2 := ihts n
    omega

/-- The first `r` slots of a context starting with `r` active entries have slot weight `1`. -/
theorem ctxSlotWeight_replicate_lt (A : BLLTy) (Γ : BLLCtx) :
    ∀ (r x : Nat), x < r → ctxSlotWeight (List.replicate r (some A) ++ Γ) x = 1
  | 0, _, h => (Nat.not_lt_zero _ h).elim
  | _ + 1, 0, _ => rfl
  | r + 1, x + 1, h => ctxSlotWeight_replicate_lt A Γ r x (Nat.lt_of_succ_lt_succ h)

/-- Both arguments of a bounded `Nat.max` are bounded, and conversely. -/
theorem natMax_le_iff {a b K : Nat} : Nat.max a b ≤ K ↔ a ≤ K ∧ b ≤ K :=
  Nat.max_le

/-- **Ranks Are Bounded by Size:** in a well-typed `BLL2` proof term, every multiplexing rank
is at most the node count of the term. -/
theorem hasBLLType_maxRank_le_termSize :
    (∀ {Γ t A w}, HasBLLType Γ t A w → maxRank t ≤ termSize t) ∧
    (∀ {Γ ts As w}, HasBLLTypeList Γ ts As w → maxRankList ts ≤ termSizeList ts) := by
  apply HasBLLType.inductWithList
  · intro Γ i A w _
    simp only [maxRank, termSize]
    omega
  · intro Γ w _ _
    simp only [maxRank, termSize]
    omega
  · intro Γ₁ Γ₂ Γ t u C w₁ w₂ w _ _ _ _ iht ihu
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ A B u w₁ w _ _ ihu
    simp only [maxRank, termSize]
    omega
  · intro Γ₁ Γ₂ Γ A B u v w₁ w₂ w _ _ _ _ ihu ihv
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ₁ Γ₂ Γ A B u v w₁ w₂ w _ _ _ _ ihu ihv
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ₁ Γ₂ Γ A B C t u w₁ w₂ w _ _ _ _ iht ihu
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ A B t w₁ w _ _ iht
    simp only [maxRank, termSize]
    omega
  · intro Γ A B t w₁ w _ _ iht
    simp only [maxRank, termSize]
    omega
  · intro Γ₁ Γ₂ Γ As A B C env t u₁ u₂ w₀ wₑ w₁ w₂ w _ _ _ _ _ _ iht ihenv ihu₁ ihu₂
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ A u w₁ w _ _ ihu
    simp only [maxRank, termSize]
    omega
  · intro Γ A S u w₁ w _ _ ihu
    simp only [maxRank, termSize]
    omega
  · intro Γ As B p args v wₐ wᵥ w _ _ _ _ ihargs ihv
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ₁ Γ₂ Γ A C p r z u w₁ w₂ w _ _ _ hu _ ihz ihu
    have hocc := (hasBLLType_occCount_and_closed.1 hu).1
    have hsum : ResPoly.sumBelow (fun x => occCount x u) r = r := by
      rw [sumBelow_congr r (fun x hx => by
        rw [hocc x, ctxSlotWeight_replicate_lt A Γ₂ r x hx])]
      rw [ResPoly.sumBelow_const 1 r, Nat.mul_one]
    have hr := occSum_le_termSize.1 u r
    rw [hsum] at hr
    simp only [maxRank, termSize, natMax_le_iff]
    omega
  · intro Γ A P' p q z w₁ w _ _ _ _ _ ihz
    simp only [maxRank, termSize]
    omega
  · intro Γ A P' p q z w₁ w _ _ _ _ _ ihz
    simp only [maxRank, termSize]
    omega
  · intro Γ w _
    simp only [maxRankList, termSizeList]
    omega
  · intro Γ₁ Γ₂ Γ t ts A As w₁ w₂ w _ _ _ _ iht ihts
    simp only [maxRankList, termSizeList, natMax_le_iff]
    omega

/-! ## Section 2: Soundness and Completeness of the Structural Strategy -/

/-- Linearity facts for the sealed body of a typed promoted box. -/
theorem hasBLLType_promote_body {Γ : BLLCtx} {args : List BLLTerm} {v : BLLTerm} {T : BLLTy}
    {w : ResPoly} (ht : HasBLLType Γ (.promote args v) T w) :
    closedAt args.length v = true ∧ ∀ i, occCount i v ≤ 1 := by
  cases ht with
  | promote hp hargs hv hw =>
      have hlen : args.length = _ := hargs.length_eq
      simp only [List.length_map] at hlen
      have hcl := (hasBLLType_occCount_and_closed.1 hv).2
      simp only [List.length_map] at hcl
      rw [← hlen] at hcl
      exact ⟨hcl, fun i => hasBLLType_occCount_le_one hv i⟩

/-- The head argument of a typed promoted box is typed. -/
theorem hasBLLType_promote_head {Γ : BLLCtx} {a : BLLTerm} {rest : List BLLTerm} {v : BLLTerm}
    {T : BLLTy} {w : ResPoly} (ht : HasBLLType Γ (.promote (a :: rest) v) T w) :
    ∃ Γ' T' w', HasBLLType Γ' a T' w' := by
  cases ht with
  | @promote _ As _ _ _ _ _ _ _ hp hargs hv hw =>
      cases As with
      | nil => cases hargs
      | cons A₀ Rs =>
          cases hargs with
          | cons _ hhead _ _ => exact ⟨_, _, _, hhead⟩

/-- The argument of a typed contraction is typed at a storage type. -/
theorem hasBLLType_bllContr_inv {Γ : BLLCtx} {z : BLLTerm} {T : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ (bllContr z) T w) : ∃ P A w₁, HasBLLType Γ z (.bang P A) w₁ := by
  cases ht with
  | forallE S hu hw => cases hu
  | contr p q hz _ _ _ _ => exact ⟨_, _, _, hz⟩

/-- The argument of a typed digging is typed at a storage type. -/
theorem hasBLLType_bllDig_inv {Γ : BLLCtx} {z : BLLTerm} {T : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ (bllDig z) T w) : ∃ P A w₁, HasBLLType Γ z (.bang P A) w₁ := by
  cases ht with
  | forallE S hu hw => cases hu
  | dig p q hz _ _ _ _ => exact ⟨_, _, _, hz⟩

/-- On typed terms, every unchecked structural root contraction is a `BLLStructRoot`. -/
theorem bllStructContract_sound {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h : bllStructContract? t = some t') : BLLStructRoot t t' := by
  unfold bllStructContract? at h
  split at h
  · cases h
    obtain ⟨_, _, _, hz⟩ := hasBLLType_bllContr_inv ht
    exact .contrBox (hasBLLType_promote_body hz).1
  · cases h
    obtain ⟨_, _, _, hz⟩ := hasBLLType_bllDig_inv ht
    exact .digBox (hasBLLType_promote_body hz).1
  · cases h
    obtain ⟨_, _, _, hz⟩ := hasBLLType_bllContr_inv ht
    obtain ⟨_, _, _, hhead⟩ := hasBLLType_promote_head hz
    have hv := hasBLLType_promote_body hz
    exact .mergeContr (hasBLLType_promote_body hhead).1 hv.1 (hv.2 0)
  · cases h
    obtain ⟨_, _, _, hz⟩ := hasBLLType_bllDig_inv ht
    obtain ⟨_, _, _, hhead⟩ := hasBLLType_promote_head hz
    have hv := hasBLLType_promote_body hz
    exact .mergeDig (hasBLLType_promote_body hhead).1 hv.1 (hv.2 0)
  · cases h

/-- Case analysis of a successful `bllStepOr2`. -/
theorem bllStepOr2_eq_some {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α}
    {ob : Option β} {z : γ} (h : bllStepOr2 f g oa ob = some z) :
    (∃ a, oa = some a ∧ z = f a) ∨ (∃ b, ob = some b ∧ z = g b) := by
  cases oa with
  | some a =>
      simp only [bllStepOr2, Option.some.injEq] at h
      exact .inl ⟨a, rfl, h.symm⟩
  | none =>
      simp only [bllStepOr2, Option.map_eq_some_iff] at h
      obtain ⟨b, hb, rfl⟩ := h
      exact .inr ⟨b, hb, rfl⟩

/-- `bllStepOr2` succeeds when its left argument does. -/
theorem bllStepOr2_ne_none_left {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α}
    {ob : Option β} (h : oa ≠ none) : bllStepOr2 f g oa ob ≠ none := by
  cases oa with
  | some a => simp [bllStepOr2]
  | none => exact (h rfl).elim

/-- `bllStepOr2` succeeds when its right argument does. -/
theorem bllStepOr2_ne_none_right {α β γ : Type} {f : α → γ} {g : β → γ} {oa : Option α}
    {ob : Option β} (h : ob ≠ none) : bllStepOr2 f g oa ob ≠ none := by
  cases oa with
  | some a => simp [bllStepOr2]
  | none =>
      cases ob with
      | some b => simp [bllStepOr2]
      | none => exact (h rfl).elim

/-- **Soundness of the Structural Strategy:** on typed terms, every result of `bllStructNext`
is a genuine structural step, and every result of `bllStructNextList` rewrites exactly one list
position by a structural step. -/
theorem bllStructNext_sound :
    (∀ t, ∀ {Γ t' A w}, HasBLLType Γ t A w → bllStructNext t = some t' → BLLStructStep t t') ∧
    (∀ ts, ∀ {Γ ts' As w}, HasBLLTypeList Γ ts As w → bllStructNextList ts = some ts' →
      ∃ pre e e' post, ts = pre ++ e :: post ∧ ts' = pre ++ e' :: post ∧
        BLLStructStep e e') := by
  refine SLLTerm.inductWithList
    (P := fun t => ∀ {Γ t' A w}, HasBLLType Γ t A w → bllStructNext t = some t' →
      BLLStructStep t t')
    (Q := fun ts => ∀ {Γ ts' As w}, HasBLLTypeList Γ ts As w →
      bllStructNextList ts = some ts' →
      ∃ pre e e' post, ts = pre ++ e :: post ∧ ts' = pre ++ e' :: post ∧ BLLStructStep e e')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x Γ t' A w _ h
    rw [bllStructNext] at h
    simp [bllStructContract?] at h
  · intro Γ t' A w _ h
    rw [bllStructNext] at h
    simp [bllStructContract?] at h
  · intro a b iha ihb Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | unitE _ ha hb _ =>
        rcases bllStepOr2_eq_some h with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · exact .stepLetUnitL (iha ha ha')
        · exact .stepLetUnitR (ihb hb hb')
  · intro u ihu Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | lolliI hu _ => exact .stepLam (ihu hu hu')
  · intro u v ihu ihv Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | lolliE _ hu hv _ =>
        rcases bllStepOr2_eq_some h with ⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩
        · exact .stepAppL (ihu hu hu')
        · exact .stepAppR (ihv hv hv')
  · intro u v ihu ihv Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | tensorI _ hu hv _ =>
        rcases bllStepOr2_eq_some h with ⟨u', hu', rfl⟩ | ⟨v', hv', rfl⟩
        · exact .stepPairL (ihu hu hu')
        · exact .stepPairR (ihv hv hv')
  · intro a b iha ihb Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | tensorE _ ha hb _ =>
        rcases bllStepOr2_eq_some h with ⟨a', ha', rfl⟩ | ⟨b', hb', rfl⟩
        · exact .stepLetPairL (iha ha ha')
        · exact .stepLetPairR (ihb hb hb')
  · intro u ihu Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | oplusIL hu _ => exact .stepInl (ihu hu hu')
  · intro u ihu Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | oplusIR hu _ => exact .stepInr (ihu hu hu')
  · intro env s u₁ u₂ ihe ihs ih1 ih2 Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | oplusE _ hs henv hu₁ hu₂ _ =>
        cases hs' : bllStructNext s with
        | some s' =>
            simp only [hs', Option.some.injEq] at h
            subst h
            exact .stepCaseScrut (ihs hs hs')
        | none =>
            simp only [hs'] at h
            cases he' : bllStructNextList env with
            | some env' =>
                simp only [he', Option.some.injEq] at h
                subst h
                obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := ihe henv he'
                exact .stepCaseEnv he
            | none =>
                simp only [he'] at h
                rcases bllStepOr2_eq_some h with ⟨u₁', h1', rfl⟩ | ⟨u₂', h2', rfl⟩
                · exact .stepCaseL (ih1 hu₁ h1')
                · exact .stepCaseR (ih2 hu₂ h2')
  · intro u ihu Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | forallI hu _ => exact .stepTLam (ihu hu hu')
  · intro u ihu Γ t' A w ht h
    rw [bllStructNext] at h
    cases hr : bllStructContract? (.tApp u) with
    | some r =>
        simp only [hr, Option.some.injEq] at h
        subst h
        exact .root (bllStructContract_sound ht hr)
    | none =>
        simp only [hr, Option.map_eq_some_iff] at h
        obtain ⟨u', hu', rfl⟩ := h
        cases ht with
        | forallE S hu _ => exact .stepTApp (ihu hu hu')
        | contr p q hz _ _ _ _ =>
            exact .stepTApp (ihu (HasBLLType.oplusIR (A := .one) hz (ResPolyLe.refl _)) hu')
        | dig p q hz _ _ _ _ =>
            exact .stepTApp (ihu (HasBLLType.oplusIL (B := .one) hz (ResPolyLe.refl _)) hu')
  · intro args v iha ihv Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | promote _ hargs hv _ =>
        rcases bllStepOr2_eq_some h with ⟨args', ha', rfl⟩ | ⟨v', hv', rfl⟩
        · obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := iha hargs ha'
          exact .stepPromoteArgs he
        · exact .stepPromoteBody (ihv hv hv')
  · intro r z u ihz ihu Γ t' A w ht h
    rw [bllStructNext] at h
    simp only [bllStructContract?] at h
    cases ht with
    | multiplex _ _ hz _ hu _ =>
        rcases bllStepOr2_eq_some h with ⟨z', hz', rfl⟩ | ⟨u', hu', rfl⟩
        · exact .stepBangScrut (ihz hz hz')
        · exact .stepBangBody (ihu hu hu')
  · intro Γ ts' As w _ h
    simp [bllStructNextList] at h
  · intro t ts iht ihts Γ ts' As w ht h
    rw [bllStructNextList] at h
    cases ht with
    | cons _ h1 h2 _ =>
        rcases bllStepOr2_eq_some h with ⟨t', ht', rfl⟩ | ⟨ts'', hts'', rfl⟩
        · exact ⟨[], t, t', ts, rfl, rfl, iht h1 ht'⟩
        · obtain ⟨pre, e, e', post, rfl, rfl, he⟩ := ihts h2 hts''
          exact ⟨t :: pre, e, e', post, rfl, rfl, he⟩

/-- `bllStructNextList` finds a redex at any list position whose element has one. -/
theorem bllStructNextList_ne_none {e : BLLTerm} (he : bllStructNext e ≠ none)
    (post : List BLLTerm) : ∀ pre : List BLLTerm, bllStructNextList (pre ++ e :: post) ≠ none
  | [] => by
      rw [List.nil_append, bllStructNextList]
      exact bllStepOr2_ne_none_left he
  | _ :: pre => by
      rw [List.cons_append, bllStructNextList]
      exact bllStepOr2_ne_none_right (bllStructNextList_ne_none he post pre)

/-- **Completeness of the Structural Strategy:** whenever a structural step exists,
`bllStructNext` finds a structural redex. -/
theorem bllStructNext_ne_none {t t' : BLLTerm} (hs : BLLStructStep t t') :
    bllStructNext t ≠ none := by
  induction hs with
  | root hr =>
      cases hr with
      | contrBox _ => simp [bllStructNext, bllStructContract?]
      | digBox _ => simp [bllStructNext, bllStructContract?]
      | mergeContr _ _ _ => simp [bllStructNext, bllStructContract?]
      | mergeDig _ _ _ => simp [bllStructNext, bllStructContract?]
  | stepLetUnitL _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left ih
  | stepLetUnitR _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih
  | stepLam _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?, ne_eq, Option.map_eq_none_iff]
      exact ih
  | stepAppL _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left ih
  | stepAppR _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih
  | stepPairL _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left ih
  | stepPairR _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih
  | stepLetPairL _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left ih
  | stepLetPairR _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih
  | stepInl _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?, ne_eq, Option.map_eq_none_iff]
      exact ih
  | stepInr _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?, ne_eq, Option.map_eq_none_iff]
      exact ih
  | @stepCaseEnv pre post e e' s u₁ u₂ _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      cases hs' : bllStructNext s with
      | some s' => simp
      | none =>
          have hne := bllStructNextList_ne_none ih post pre
          cases he' : bllStructNextList (pre ++ e :: post) with
          | some env' => simp
          | none => exact (hne he').elim
  | @stepCaseScrut env s s' u₁ u₂ _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      cases hs' : bllStructNext s with
      | some s'' => simp
      | none => exact (ih hs').elim
  | @stepCaseL env s u₁ u₁' u₂ _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      cases hs' : bllStructNext s with
      | some s' => simp
      | none =>
          cases he' : bllStructNextList env with
          | some env' => simp
          | none => exact bllStepOr2_ne_none_left ih
  | @stepCaseR env s u₁ u₂ u₂' _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      cases hs' : bllStructNext s with
      | some s' => simp
      | none =>
          cases he' : bllStructNextList env with
          | some env' => simp
          | none => exact bllStepOr2_ne_none_right ih
  | stepTLam _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?, ne_eq, Option.map_eq_none_iff]
      exact ih
  | @stepTApp u u' _ ih =>
      rw [bllStructNext]
      cases hr : bllStructContract? (.tApp u) with
      | some r => simp
      | none =>
          simp only [ne_eq, Option.map_eq_none_iff]
          exact ih
  | @stepPromoteArgs pre post a a' v _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left (bllStructNextList_ne_none ih post pre)
  | stepPromoteBody _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih
  | stepBangScrut _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_left ih
  | stepBangBody _ ih =>
      rw [bllStructNext]
      simp only [bllStructContract?]
      exact bllStepOr2_ne_none_right ih

/-! ## Section 3: Typing Soundness of Published `rawNextStep` on `BLL2` Terms -/

/-- Root contractions of `SoftLinearLogic.rawContractRoot?` are genuine `SLLStep` steps on any
`BLL2`-typed term. -/
theorem rawContractRoot_sound_bll {Γ : BLLCtx} {t t' : BLLTerm} {A : BLLTy} {w : ResPoly}
    (ht : HasBLLType Γ t A w) (h : rawContractRoot? t = some t') : SLLStep t t' := by
  cases t with
  | letUnit a u =>
      cases a <;> simp [rawContractRoot?] at h
      subst h
      exact .betaUnit
  | app u v =>
      cases u <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with
        | lolliE _ hlam _ _ =>
            cases hlam with
            | lolliI hu _ => exact .betaLam (hasBLLType_occCount_le_one hu 0)
      · subst h
        exact .commBangApp
  | letPair a u =>
      cases a <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with
        | tensorE _ _ hu _ =>
            exact .betaPair (hasBLLType_occCount_le_one hu 0) (hasBLLType_occCount_le_one hu 1)
      · subst h
        exact .commBangPair
  | caseSum env s u₁ u₂ =>
      cases s <;> simp [rawContractRoot?] at h
      · subst h
        cases ht with
        | oplusE _ _ henv hu₁ _ _ =>
            have hcl := (hasBLLType_occCount_and_closed.1 hu₁).2
            simp only [List.length_cons, List.length_map] at hcl
            rw [← HasBLLTypeList.length_eq henv] at hcl
            exact .betaInl (hasBLLType_occCount_le_one hu₁ 0)
              (fun i _ => hasBLLType_occCount_le_one hu₁ (i + 1)) hcl
      · subst h
        cases ht with
        | oplusE _ _ henv _ hu₂ _ =>
            have hcl := (hasBLLType_occCount_and_closed.1 hu₂).2
            simp only [List.length_cons, List.length_map] at hcl
            rw [← HasBLLTypeList.length_eq henv] at hcl
            exact .betaInr (hasBLLType_occCount_le_one hu₂ 0)
              (fun i _ => hasBLLType_occCount_le_one hu₂ (i + 1)) hcl
  | tApp u =>
      cases u <;> simp [rawContractRoot?] at h
      subst h
      exact .betaTy
  | letBang r z u =>
      cases z <;> simp [rawContractRoot?] at h
      subst h
      cases ht with
      | multiplex _ _ hprom _ hu _ =>
          cases hprom with
          | promote _ hargs hv _ =>
              have hlen := HasBLLTypeList.length_eq hargs
              simp only [List.length_map] at hlen
              have hcl := (hasBLLType_occCount_and_closed.1 hv).2
              simp only [List.length_map] at hcl
              rw [← hlen] at hcl
              exact .betaBang (fun j _ => hasBLLType_occCount_le_one hu j) hcl
  | var _ | unitVal | lam _ | pair _ _ | inl _ | inr _ | tLam _ | promote _ _ =>
      simp [rawContractRoot?] at h

/-- On any `BLL2`-typed term `HasBLLType Γ t A w`, the published unchecked soft reducer
`rawNextStep t = some t'` witnesses a genuine `SLLStep t t'` (and `rawNextStepList` witnesses
`SLLStepList`). -/
theorem rawNextStep_sound_bll :
    (∀ t, ∀ {Γ t' A w}, HasBLLType Γ t A w → rawNextStep t = some t' → SLLStep t t') ∧
    (∀ ts, ∀ {Γ ts' As w}, HasBLLTypeList Γ ts As w → rawNextStepList ts = some ts' →
      SLLStepList ts ts') := by
  refine SLLTerm.inductWithList
    (P := fun t => ∀ {Γ t' A w}, HasBLLType Γ t A w → rawNextStep t = some t' → SLLStep t t')
    (Q := fun ts => ∀ {Γ ts' As w}, HasBLLTypeList Γ ts As w → rawNextStepList ts = some ts' →
      SLLStepList ts ts')
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _ _ _ h
    simp [rawNextStep, rawContractRoot?] at h
  · intro _ _ _ _ _ h
    simp [rawNextStep, rawContractRoot?] at h
  · intro a b iha ihb Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letUnit a b) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr] at h
        cases ht with
        | unitE _ ha hb _ =>
            cases ha' : rawNextStep a with
            | some a' =>
                rw [ha'] at h
                change some (.letUnit a' b) = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepLetUnitL (iha ha ha')
            | none =>
                cases hb' : rawNextStep b with
                | some b' =>
                    rw [ha', hb'] at h
                    change some (.letUnit a b') = some t' at h
                    simp only [Option.some.injEq] at h
                    subst h
                    exact .stepLetUnitR (ihb hb hb')
                | none =>
                    rw [ha', hb'] at h
                    change none = some t' at h
                    cases h
  · intro u ihu Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | lolliI hu _ => exact .stepLam (ihu hu hu')
  · intro u v ihu ihv Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.app u v) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr] at h
        cases ht with
        | lolliE _ hu hv _ =>
            cases hu' : rawNextStep u with
            | some u' =>
                rw [hu'] at h
                change some (.app u' v) = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepAppL (ihu hu hu')
            | none =>
                cases hv' : rawNextStep v with
                | some v' =>
                    rw [hu', hv'] at h
                    change some (.app u v') = some t' at h
                    simp only [Option.some.injEq] at h
                    subst h
                    exact .stepAppR (ihv hv hv')
                | none =>
                    rw [hu', hv'] at h
                    change none = some t' at h
                    cases h
  · intro u v ihu ihv Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?] at h
    cases ht with
    | tensorI _ hu hv _ =>
        cases hu' : rawNextStep u with
        | some u' =>
            rw [hu'] at h
            change some (.pair u' v) = some t' at h
            simp only [Option.some.injEq] at h
            subst h
            exact .stepPairL (ihu hu hu')
        | none =>
            cases hv' : rawNextStep v with
            | some v' =>
                rw [hu', hv'] at h
                change some (.pair u v') = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepPairR (ihv hv hv')
            | none =>
                rw [hu', hv'] at h
                change none = some t' at h
                cases h
  · intro a b iha ihb Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letPair a b) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr] at h
        cases ht with
        | tensorE _ ha hb _ =>
            cases ha' : rawNextStep a with
            | some a' =>
                rw [ha'] at h
                change some (.letPair a' b) = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepLetPairL (iha ha ha')
            | none =>
                cases hb' : rawNextStep b with
                | some b' =>
                    rw [ha', hb'] at h
                    change some (.letPair a b') = some t' at h
                    simp only [Option.some.injEq] at h
                    subst h
                    exact .stepLetPairR (ihb hb hb')
                | none =>
                    rw [ha', hb'] at h
                    change none = some t' at h
                    cases h
  · intro u ihu Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | oplusIL hu _ => exact .stepInl (ihu hu hu')
  · intro u ihu Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | oplusIR hu _ => exact .stepInr (ihu hu hu')
  · intro env s u₁ u₂ ihe ihs ih1 ih2 Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.caseSum env s u₁ u₂) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr] at h
        cases ht with
        | oplusE _ hs henv hu₁ hu₂ _ =>
            cases hs' : rawNextStep s with
            | some s' => simp [hs'] at h; subst h; exact .stepCaseScrut (ihs hs hs')
            | none =>
                simp only [hs'] at h
                cases he' : rawNextStepList env with
                | some env' => simp [he'] at h; subst h; exact .stepCaseEnv (ihe henv he')
                | none =>
                    simp only [he'] at h
                    cases h1' : rawNextStep u₁ with
                    | some u₁' =>
                        rw [h1'] at h
                        change some (.caseSum env s u₁' u₂) = some t' at h
                        simp only [Option.some.injEq] at h
                        subst h
                        exact .stepCaseL (ih1 hu₁ h1')
                    | none =>
                        cases h2' : rawNextStep u₂ with
                        | some u₂' =>
                            rw [h1', h2'] at h
                            change some (.caseSum env s u₁ u₂') = some t' at h
                            simp only [Option.some.injEq] at h
                            subst h
                            exact .stepCaseR (ih2 hu₂ h2')
                        | none =>
                            rw [h1', h2'] at h
                            change none = some t' at h
                            cases h
  · intro u ihu Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?, Option.map_eq_some_iff] at h
    obtain ⟨u', hu', rfl⟩ := h
    cases ht with
    | forallI hu _ => exact .stepTLam (ihu hu hu')
  · intro u ihu Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.tApp u) with
    | some r => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr, Option.map_eq_some_iff] at h
        obtain ⟨u', hu', rfl⟩ := h
        cases ht with
        | forallE S hu _ => exact .stepTApp (ihu hu hu')
        | contr p q hz _ _ _ _ =>
            exact .stepTApp (ihu (HasBLLType.oplusIR (A := .one) hz (ResPolyLe.refl _)) hu')
        | dig p q hz _ _ _ _ =>
            exact .stepTApp (ihu (HasBLLType.oplusIL (B := .one) hz (ResPolyLe.refl _)) hu')
  · intro args v iha ihv Γ t' A w ht h
    rw [rawNextStep] at h
    simp only [rawContractRoot?] at h
    cases ht with
    | promote _ hargs hv _ =>
        cases ha' : rawNextStepList args with
        | some args' =>
            rw [ha'] at h
            change some (.promote args' v) = some t' at h
            simp only [Option.some.injEq] at h
            subst h
            exact .stepPromoteArgs (iha hargs ha')
        | none =>
            cases hv' : rawNextStep v with
            | some v' =>
                rw [ha', hv'] at h
                change some (.promote args v') = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepPromoteBody (ihv hv hv')
            | none =>
                rw [ha', hv'] at h
                change none = some t' at h
                cases h
  · intro r z u ihz ihu Γ t' A w ht h
    rw [rawNextStep] at h
    cases hr : rawContractRoot? (.letBang r z u) with
    | some r' => simp [hr] at h; subst h; exact rawContractRoot_sound_bll ht hr
    | none =>
        simp only [hr] at h
        cases ht with
        | multiplex _ _ hz _ hu _ =>
            cases hz' : rawNextStep z with
            | some z' =>
                rw [hz'] at h
                change some (.letBang r z' u) = some t' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .stepBangScrut (ihz hz hz')
            | none =>
                cases hu' : rawNextStep u with
                | some u' =>
                    rw [hz', hu'] at h
                    change some (.letBang r z u') = some t' at h
                    simp only [Option.some.injEq] at h
                    subst h
                    exact .stepBangBody (ihu hu hu')
                | none =>
                    rw [hz', hu'] at h
                    change none = some t' at h
                    cases h
  · intro Γ ts' As w _ h
    simp [rawNextStepList] at h
  · intro t ts iht ihts Γ ts' As w ht h
    rw [rawNextStepList] at h
    cases ht with
    | cons _ h1 h2 _ =>
        cases ht' : rawNextStep t with
        | some t'' =>
            rw [ht'] at h
            change some (t'' :: ts) = some ts' at h
            simp only [Option.some.injEq] at h
            subst h
            exact .head (iht h1 ht')
        | none =>
            cases hts'' : rawNextStepList ts with
            | some ts'' =>
                rw [ht', hts''] at h
                change some (t :: ts'') = some ts' at h
                simp only [Option.some.injEq] at h
                subst h
                exact .tail (ihts h2 hts'')
            | none =>
                rw [ht', hts''] at h
                change none = some ts' at h
                cases h

end PNP.BoundedLinearLogic
