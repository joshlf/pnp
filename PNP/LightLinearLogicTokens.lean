/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/

import PNP.LightLinearLogicStrat

/-!
# Light Linear Logic (`LLL2`) Preorder Polish Token Calculus & Exact Simulations

This module serializes `LLL2` terms cleanly into flat preorder Polish `LLLTok` streams and proves
exact deterministic simulation of `rawStep0`, `mapDepth1Boxes`, `normAtDepthOf`, and
`decodeWordLLL` directly on token lists, following Girard (1998), Asperti–Roversi (2002), Olivier
Laurent's Coq `Yalla` conventions, and Yves Lafont (2004).
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.LightLinearLogic

/-! ## Section 3: Preorder Polish Token Calculus and Exact Simulations -/

/-- Preorder Polish token alphabet for `LLL2` terms (17 constructors; `caseSum` places its
scrutinee immediately after the token so every `LLLStep` depth-`0` redex is local). -/
inductive LLLTok where
  | var (i : Nat)
  | unitVal
  | letUnit
  | lam
  | app
  | pair
  | letPair
  | inl
  | inr
  | caseSum (m : Nat)
  | tLam
  | tApp
  | lightProm0
  | lightProm1
  | paraProm (m : Nat)
  | weakenBang
  | contractBang
  deriving DecidableEq

/-- Number of immediate child subterms following `tok` in preorder Polish serialization. -/
def LLLTok.arity : LLLTok → Nat
  | .var _ | .unitVal => 0
  | .lam | .inl | .inr | .tLam | .tApp | .lightProm0 => 1
  | .letUnit | .app | .pair | .letPair | .lightProm1 | .weakenBang | .contractBang => 2
  | .paraProm m => m + 1
  | .caseSum m => m + 3

/-- Natural-number payload of a token (`0` for payload-free constructors). -/
def LLLTok.payload : LLLTok → Nat
  | .var i => i
  | .caseSum m => m
  | .paraProm m => m
  | _ => 0

mutual
  /-- Preorder Polish serialization of an `LLL2` term (`caseSum` serializes `s` first). -/
  def toToks : LLLTerm → List LLLTok
    | .var i => [.var i]
    | .unitVal => [.unitVal]
    | .letUnit s b => .letUnit :: (toToks s ++ toToks b)
    | .lam _ b => .lam :: toToks b
    | .app f a => .app :: (toToks f ++ toToks a)
    | .pair a b => .pair :: (toToks a ++ toToks b)
    | .letPair s b => .letPair :: (toToks s ++ toToks b)
    | .inl _ v => .inl :: toToks v
    | .inr _ v => .inr :: toToks v
    | .caseSum env s u₁ u₂ => .caseSum env.length :: (toToks s ++ toToksList env ++ toToks u₁ ++ toToks u₂)
    | .tLam b => .tLam :: toToks b
    | .tApp f _ => .tApp :: toToks f
    | .lightProm none b => .lightProm0 :: toToks b
    | .lightProm (some s) b => .lightProm1 :: (toToks s ++ toToks b)
    | .paraProm args b => .paraProm args.length :: (toToksList args ++ toToks b)
    | .weakenBang s b => .weakenBang :: (toToks s ++ toToks b)
    | .contractBang s b => .contractBang :: (toToks s ++ toToks b)

  /-- Preorder Polish serialization of an optional `LLL2` term. -/
  def toToksOpt : Option LLLTerm → List LLLTok
    | none => []
    | some t => toToks t

  /-- Concatenated preorder Polish serialization of a list of `LLL2` terms. -/
  def toToksList : List LLLTerm → List LLLTok
    | [] => []
    | t :: ts => toToks t ++ toToksList ts
end

/-- `toToksList` distributes across append. -/
theorem toToksList_append (xs ys : List LLLTerm) :
    toToksList (xs ++ ys) = toToksList xs ++ toToksList ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [toToksList, ih, List.append_assoc]

/-- Preorder token length equals `termSize` (resp. `termSizeOpt`, `termSizeList`). -/
theorem toToks_length_all :
    (∀ t : LLLTerm, (toToks t).length = termSize t) ∧
    (∀ o : Option LLLTerm, (toToksOpt o).length = termSizeOpt o) ∧
    (∀ ts : List LLLTerm, (toToksList ts).length = termSizeList ts) := by
  refine lllTerm_inductWithList
    (P := fun t => (toToks t).length = termSize t)
    (Popt := fun o => (toToksOpt o).length = termSizeOpt o)
    (Plist := fun ts => (toToksList ts).length = termSizeList ts)
    (fun _ => rfl) rfl
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    (fun _ _ h1 => by simp [toToks, termSize, h1]; omega)
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    (fun _ _ h1 => by simp [toToks, termSize, h1]; omega)
    (fun _ _ h1 => by simp [toToks, termSize, h1]; omega)
    (fun _ _ _ _ he hs h1 h2 => by simp [toToks, termSize, he, hs, h1, h2]; omega)
    (fun _ h1 => by simp [toToks, termSize, h1]; omega)
    (fun _ _ h1 => by simp [toToks, termSize, h1]; omega)
    (fun arg? _ ha hb => by cases arg? <;> simp [toToks, toToksOpt, termSize, termSizeOpt] at ha hb ⊢ <;> omega)
    (fun _ _ ha hb => by simp [toToks, termSize, ha, hb]; omega)
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    (fun _ _ h1 h2 => by simp [toToks, termSize, h1, h2]; omega)
    rfl (fun _ h => h) rfl (fun _ _ h1 h2 => by simp [toToksList, termSizeList, h1, h2])

/-- Every token payload in `toToks t` is bounded by `maxNat t`. -/
theorem toToks_payload_le_all :
    (∀ t : LLLTerm, ∀ tok ∈ toToks t, tok.payload ≤ maxNat t) ∧
    (∀ o : Option LLLTerm, ∀ tok ∈ toToksOpt o, tok.payload ≤ maxNatOpt o) ∧
    (∀ ts : List LLLTerm, ∀ tok ∈ toToksList ts, tok.payload ≤ maxNatList ts) := by
  have hun : ∀ {m : Nat} {ts : List LLLTok} {tok0 : LLLTok}, tok0.payload = 0 →
      (∀ tok ∈ ts, tok.payload ≤ m) → ∀ tok ∈ tok0 :: ts, tok.payload ≤ m := fun h0 h tok hm => by
    rcases List.mem_cons.mp hm with rfl | hm; simp [h0]; exact h tok hm
  have hbin : ∀ {m₁ m₂ : Nat} {t₁ t₂ : List LLLTok} {tok0 : LLLTok}, tok0.payload = 0 →
      (∀ tok ∈ t₁, tok.payload ≤ m₁) → (∀ tok ∈ t₂, tok.payload ≤ m₂) →
      ∀ tok ∈ tok0 :: (t₁ ++ t₂), tok.payload ≤ Nat.max m₁ m₂ := fun h0 h1 h2 tok hm => by
    simp only [List.mem_cons, List.mem_append] at hm
    rcases hm with rfl | h | h
    · simp [h0]
    · exact Nat.le_trans (h1 _ h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (h2 _ h) (Nat.le_max_right _ _)
  refine lllTerm_inductWithList
    (P := fun t => ∀ tok ∈ toToks t, tok.payload ≤ maxNat t)
    (Popt := fun o => ∀ tok ∈ toToksOpt o, tok.payload ≤ maxNatOpt o)
    (Plist := fun ts => ∀ tok ∈ toToksList ts, tok.payload ≤ maxNatList ts)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x tok h; simp [toToks] at h; subst h; exact Nat.le_refl _
  · intro tok h; simp [toToks] at h; subst h; exact Nat.le_refl _
  · exact fun _ _ ha hb => hbin rfl ha hb
  · exact fun _ _ hu => hun rfl hu
  · exact fun _ _ hu hv => hbin rfl hu hv
  · exact fun _ _ hu hv => hbin rfl hu hv
  · exact fun _ _ ha hb => hbin rfl ha hb
  · exact fun _ _ hu => hun rfl hu
  · exact fun _ _ hu => hun rfl hu
  · intro env s u₁ u₂ he hs h1 h2 tok h; simp only [toToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | (((h | h) | h) | h)
    · simp [LLLTok.payload, maxNat]
    · have := hs _ h; simp [maxNat]; omega
    · have := he _ h; simp [maxNat]; omega
    · have := h1 _ h; simp [maxNat]; omega
    · have := h2 _ h; simp [maxNat]; omega
  · exact fun _ hu => hun rfl hu
  · exact fun _ _ hu => hun rfl hu
  · intro arg? b ha hb tok h
    cases arg? with
    | none => exact hun rfl hb tok h
    | some s =>
        simp only [toToks, List.mem_cons, List.mem_append] at h
        rcases h with rfl | h | h
        · simp [LLLTok.payload]
        · exact Nat.le_trans (ha _ h) (Nat.le_max_left _ _)
        · exact Nat.le_trans (hb _ h) (Nat.le_max_right _ _)
  · intro args b ha hb tok h; simp only [toToks, List.mem_cons, List.mem_append] at h
    rcases h with rfl | h | h
    · simp [LLLTok.payload, maxNat]
    · have := ha _ h; simp [maxNat]; omega
    · have := hb _ h; simp [maxNat]; omega
  · exact fun _ _ hs hb => hbin rfl hs hb
  · exact fun _ _ hs hb => hbin rfl hs hb
  · intro _ h; simp [toToksOpt] at h
  · exact fun _ ht => ht
  · intro _ h; simp [toToksList] at h
  · intro t ts ht hts tok h; simp only [toToksList, List.mem_append] at h
    rcases h with h | h
    · exact Nat.le_trans (ht _ h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (hts _ h) (Nat.le_max_right _ _)

/-- Type substitution on terms does not change their erased Polish token stream. -/
theorem toToks_tySubstTerm_all :
    (∀ t : LLLTerm, ∀ σ, toToks (tySubstTerm σ t) = toToks t) ∧
    (∀ o : Option LLLTerm, ∀ σ, toToksOpt (tySubstTermOpt σ o) = toToksOpt o) ∧
    (∀ ts : List LLLTerm, ∀ σ, (tySubstTermList σ ts).length = ts.length ∧
      toToksList (tySubstTermList σ ts) = toToksList ts) := by
  refine lllTerm_inductWithList
    (P := fun t => ∀ σ, toToks (tySubstTerm σ t) = toToks t)
    (Popt := fun o => ∀ σ, toToksOpt (tySubstTermOpt σ o) = toToksOpt o)
    (Plist := fun ts => ∀ σ, (tySubstTermList σ ts).length = ts.length ∧
      toToksList (tySubstTermList σ ts) = toToksList ts)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ _ h1 σ => by simp [tySubstTerm, toToks, h1])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ _ h1 σ => by simp [tySubstTerm, toToks, h1])
    (fun _ _ h1 σ => by simp [tySubstTerm, toToks, h1])
    (fun _ _ _ _ he hs h1 h2 σ => by simp [tySubstTerm, toToks, he, hs, h1, h2])
    (fun _ h1 σ => by simp [tySubstTerm, toToks, h1])
    (fun _ _ h1 σ => by simp [tySubstTerm, toToks, h1])
    (fun arg? _ ha hb σ => by
      cases arg? <;> simp [tySubstTerm, tySubstTermOpt, toToks, toToksOpt] at ha hb ⊢ <;> simp [ha, hb])
    (fun _ _ ha hb σ => by simp [tySubstTerm, toToks, ha, hb])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, toToks, h1, h2])
    (fun _ => rfl) (fun _ h σ => h σ)
    (fun _ => ⟨rfl, rfl⟩)
    (fun _ _ h1 h2 σ => by simp [tySubstTermList, toToksList, h1, h2])

mutual
  /-- Type-erasure normalization mapping all type annotations to `.one`, preserving `toToks`. -/
  private def eraseTy : LLLTerm → LLLTerm
    | .var i => .var i
    | .unitVal => .unitVal
    | .letUnit s b => .letUnit (eraseTy s) (eraseTy b)
    | .lam _ b => .lam .one (eraseTy b)
    | .app f a => .app (eraseTy f) (eraseTy a)
    | .pair a b => .pair (eraseTy a) (eraseTy b)
    | .letPair s b => .letPair (eraseTy s) (eraseTy b)
    | .inl _ v => .inl .one (eraseTy v)
    | .inr _ v => .inr .one (eraseTy v)
    | .caseSum env s u₁ u₂ => .caseSum (eraseTyList env) (eraseTy s) (eraseTy u₁) (eraseTy u₂)
    | .tLam b => .tLam (eraseTy b)
    | .tApp f _ => .tApp (eraseTy f) .one
    | .lightProm arg? b => .lightProm (eraseTyOpt arg?) (eraseTy b)
    | .paraProm args b => .paraProm (eraseTyList args) (eraseTy b)
    | .weakenBang s b => .weakenBang (eraseTy s) (eraseTy b)
    | .contractBang s b => .contractBang (eraseTy s) (eraseTy b)

  private def eraseTyOpt : Option LLLTerm → Option LLLTerm
    | none => none
    | some t => some (eraseTy t)

  private def eraseTyList : List LLLTerm → List LLLTerm
    | [] => []
    | t :: ts => eraseTy t :: eraseTyList ts
end

private theorem toToks_eraseTy_all :
    (∀ t : LLLTerm, toToks (eraseTy t) = toToks t) ∧
    (∀ o : Option LLLTerm, toToksOpt (eraseTyOpt o) = toToksOpt o) ∧
    (∀ ts : List LLLTerm, (eraseTyList ts).length = ts.length ∧ toToksList (eraseTyList ts) = toToksList ts) := by
  refine lllTerm_inductWithList
    (P := fun t => toToks (eraseTy t) = toToks t)
    (Popt := fun o => toToksOpt (eraseTyOpt o) = toToksOpt o)
    (Plist := fun ts => (eraseTyList ts).length = ts.length ∧ toToksList (eraseTyList ts) = toToksList ts)
    (fun _ => rfl) rfl
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    (fun _ _ h1 => by simp [eraseTy, toToks, h1])
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    (fun _ _ h1 => by simp [eraseTy, toToks, h1])
    (fun _ _ h1 => by simp [eraseTy, toToks, h1])
    (fun _ _ _ _ he hs h1 h2 => by simp [eraseTy, toToks, he, hs, h1, h2])
    (fun _ h1 => by simp [eraseTy, toToks, h1])
    (fun _ _ h1 => by simp [eraseTy, toToks, h1])
    (fun arg? _ ha hb => by cases arg? <;> simp [eraseTy, eraseTyOpt, toToks, toToksOpt] at ha hb ⊢ <;> simp [ha, hb])
    (fun _ _ ha hb => by simp [eraseTy, toToks, ha, hb])
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    (fun _ _ h1 h2 => by simp [eraseTy, toToks, h1, h2])
    rfl (fun _ h => h) ⟨rfl, rfl⟩
    (fun _ _ h1 h2 => by simp [eraseTyList, toToksList, h1, h2])

private theorem eraseTy_tySubstTerm_all :
    (∀ t : LLLTerm, ∀ σ, eraseTy (tySubstTerm σ t) = eraseTy t) ∧
    (∀ o : Option LLLTerm, ∀ σ, eraseTyOpt (tySubstTermOpt σ o) = eraseTyOpt o) ∧
    (∀ ts : List LLLTerm, ∀ σ, eraseTyList (tySubstTermList σ ts) = eraseTyList ts) := by
  refine lllTerm_inductWithList
    (P := fun t => ∀ σ, eraseTy (tySubstTerm σ t) = eraseTy t)
    (Popt := fun o => ∀ σ, eraseTyOpt (tySubstTermOpt σ o) = eraseTyOpt o)
    (Plist := fun ts => ∀ σ, eraseTyList (tySubstTermList σ ts) = eraseTyList ts)
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ _ h1 σ => by simp [tySubstTerm, eraseTy, h1])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ _ h1 σ => by simp [tySubstTerm, eraseTy, h1])
    (fun _ _ h1 σ => by simp [tySubstTerm, eraseTy, h1])
    (fun _ _ _ _ he hs h1 h2 σ => by simp [tySubstTerm, eraseTy, he, hs, h1, h2])
    (fun _ h1 σ => by simp [tySubstTerm, eraseTy, h1])
    (fun _ _ h1 σ => by simp [tySubstTerm, eraseTy, h1])
    (fun arg? _ ha hb σ => by
      cases arg? <;> simp [tySubstTerm, tySubstTermOpt, eraseTy, eraseTyOpt] at ha hb ⊢ <;> simp [ha, hb])
    (fun _ _ ha hb σ => by simp [tySubstTerm, eraseTy, ha, hb])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by simp [tySubstTerm, eraseTy, h1, h2])
    (fun _ => rfl) (fun _ h σ => by simp [tySubstTermOpt, eraseTyOpt, h])
    (fun _ => rfl) (fun _ _ h1 h2 σ => by simp [tySubstTermList, eraseTyList, h1, h2])

private theorem eraseTy_rename_all :
    (∀ t : LLLTerm, ∀ ρ, eraseTy (rename ρ t) = rename ρ (eraseTy t)) ∧
    (∀ o : Option LLLTerm, ∀ ρ, eraseTyOpt (renameOpt ρ o) = renameOpt ρ (eraseTyOpt o)) ∧
    (∀ ts : List LLLTerm, ∀ ρ, eraseTyList (renameList ρ ts) = renameList ρ (eraseTyList ts)) := by
  refine lllTerm_inductWithList
    (P := fun t => ∀ ρ, eraseTy (rename ρ t) = rename ρ (eraseTy t))
    (Popt := fun o => ∀ ρ, eraseTyOpt (renameOpt ρ o) = renameOpt ρ (eraseTyOpt o))
    (Plist := fun ts => ∀ ρ, eraseTyList (renameList ρ ts) = renameList ρ (eraseTyList ts))
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ _ h1 ρ => by simp [rename, eraseTy, h1])
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ _ h1 ρ => by simp [rename, eraseTy, h1])
    (fun _ _ h1 ρ => by simp [rename, eraseTy, h1])
    (fun _ _ _ _ he hs _ _ ρ => by simp [rename, eraseTy, he, hs])
    (fun _ h1 ρ => by simp [rename, eraseTy, h1])
    (fun _ _ h1 ρ => by simp [rename, eraseTy, h1])
    (fun _ _ ha _ ρ => by simp [rename, eraseTy, ha])
    (fun _ _ ha _ ρ => by simp [rename, eraseTy, ha])
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ _ h1 h2 ρ => by simp [rename, eraseTy, h1, h2])
    (fun _ => rfl) (fun _ h ρ => by simp [renameOpt, eraseTyOpt, h])
    (fun _ => rfl) (fun _ _ h1 h2 ρ => by simp [renameList, eraseTyList, h1, h2])

private theorem eraseTy_subst_all :
    (∀ t : LLLTerm, ∀ σ, eraseTy (subst σ t) = subst (fun x => eraseTy (σ x)) (eraseTy t)) ∧
    (∀ o : Option LLLTerm, ∀ σ, eraseTyOpt (substOpt σ o) = substOpt (fun x => eraseTy (σ x)) (eraseTyOpt o)) ∧
    (∀ ts : List LLLTerm, ∀ σ, eraseTyList (substList σ ts) = substList (fun x => eraseTy (σ x)) (eraseTyList ts)) := by
  have hlift : ∀ (k : Nat) (σ : Nat → LLLTerm) (x : Nat),
      eraseTy (liftSubst k σ x) = liftSubst k (fun y => eraseTy (σ y)) x := by
    intro k σ x; simp only [liftSubst]
    by_cases hx : x < k
    · simp [hx, eraseTy]
    · simp only [hx, ↓reduceIte]; exact eraseTy_rename_all.1 _ _
  refine lllTerm_inductWithList
    (P := fun t => ∀ σ, eraseTy (subst σ t) = subst (fun x => eraseTy (σ x)) (eraseTy t))
    (Popt := fun o => ∀ σ, eraseTyOpt (substOpt σ o) = substOpt (fun x => eraseTy (σ x)) (eraseTyOpt o))
    (Plist := fun ts => ∀ σ, eraseTyList (substList σ ts) = substList (fun x => eraseTy (σ x)) (eraseTyList ts))
    (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ h1 h2 σ => by simp [subst, eraseTy, h1, h2])
    (fun _ _ h1 σ => by
      simp only [subst, eraseTy, h1]
      exact congrArg (LLLTerm.lam .one) (subst_congr_all.1 _ fun x => hlift 1 σ x))
    (fun _ _ h1 h2 σ => by simp [subst, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by simp [subst, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by
      simp only [subst, eraseTy, h1, h2]
      exact congrArg (LLLTerm.letPair _) (subst_congr_all.1 _ fun x => hlift 2 σ x))
    (fun _ _ h1 σ => by simp [subst, eraseTy, h1])
    (fun _ _ h1 σ => by simp [subst, eraseTy, h1])
    (fun _ _ _ _ he hs _ _ σ => by simp [subst, eraseTy, he, hs])
    (fun b ih σ => by
      simp only [subst, eraseTy, ih]
      refine congrArg LLLTerm.tLam (subst_congr_all.1 _ fun x => ?_)
      have hts : ∀ u τ, tySubstTerm τ (eraseTy u) = eraseTy u := by
        intro u
        refine (lllTerm_inductWithList
          (P := fun w => ∀ τ, tySubstTerm τ (eraseTy w) = eraseTy w)
          (Popt := fun o => ∀ τ, tySubstTermOpt τ (eraseTyOpt o) = eraseTyOpt o)
          (Plist := fun ws => ∀ τ, tySubstTermList τ (eraseTyList ws) = eraseTyList ws)
          (fun _ _ => rfl) (fun _ => rfl)
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ _ h1 τ => by simp [eraseTy, tySubstTerm, h1]; rfl)
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ _ h1 τ => by simp [eraseTy, tySubstTerm, h1]; rfl)
          (fun _ _ h1 τ => by simp [eraseTy, tySubstTerm, h1]; rfl)
          (fun _ _ _ _ he hs h1 h2 τ => by simp [eraseTy, tySubstTerm, he, hs, h1, h2])
          (fun _ h1 τ => by simp [eraseTy, tySubstTerm, h1])
          (fun _ _ h1 τ => by simp [eraseTy, tySubstTerm, h1]; rfl)
          (fun arg? _ ha hb τ => by
            cases arg? <;> simp [eraseTy, eraseTyOpt, tySubstTerm, tySubstTermOpt] at ha hb ⊢ <;>
              simp [ha, hb])
          (fun _ _ ha hb τ => by simp [eraseTy, tySubstTerm, ha, hb])
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ _ h1 h2 τ => by simp [eraseTy, tySubstTerm, h1, h2])
          (fun _ => rfl) (fun _ h τ => by simp [eraseTyOpt, tySubstTermOpt, h])
          (fun _ => rfl) (fun _ _ h1 h2 τ => by simp [eraseTyList, tySubstTermList, h1, h2])).1 u
      unfold tyShiftTerm
      rw [eraseTy_tySubstTerm_all.1, hts])
    (fun _ _ h1 σ => by simp [subst, eraseTy, h1])
    (fun _ _ ha _ σ => by simp [subst, eraseTy, ha])
    (fun _ _ ha _ σ => by simp [subst, eraseTy, ha])
    (fun _ _ h1 h2 σ => by simp [subst, eraseTy, h1, h2])
    (fun _ _ h1 h2 σ => by
      simp only [subst, eraseTy, h1, h2]
      exact congrArg (LLLTerm.contractBang _) (subst_congr_all.1 _ fun x => hlift 2 σ x))
    (fun _ => rfl) (fun _ h σ => by simp [substOpt, eraseTyOpt, h])
    (fun _ => rfl) (fun _ _ h1 h2 σ => by simp [substList, eraseTyList, h1, h2])

private theorem toToks_subst_tLam_body (σ : Nat → LLLTerm) (b : LLLTerm) :
    toToks (subst (fun x => tyShiftTerm (σ x)) b) = toToks (subst σ b) := by
  rw [← toToks_eraseTy_all.1 (subst (fun x => tyShiftTerm (σ x)) b),
      ← toToks_eraseTy_all.1 (subst σ b), eraseTy_subst_all.1, eraseTy_subst_all.1]
  congr 1; refine subst_congr_all.1 _ fun x => eraseTy_tySubstTerm_all.1 _ _

/-- Fuel-bounded single-step state transition for splitting `need` complete preorder subtrees. -/
def splitTokStep (st : Nat × List LLLTok × List LLLTok) : Nat × List LLLTok × List LLLTok :=
  match st.1, st.2.2 with
  | 0, _ => st
  | _ + 1, [] => st
  | need + 1, tok :: rem => (need + tok.arity, tok :: st.2.1, rem)

/-- Split one complete preorder subtree from `ts`, returning `(subtree, remainder)`. -/
def splitSubtree (ts : List LLLTok) : List LLLTok × List LLLTok :=
  let res := Nat.iterate splitTokStep ts.length (1, [], ts)
  (res.2.1.reverse, res.2.2)

/-- `splitTokStep` is a no-op once the required subtree counter reaches `0`. -/
theorem splitTokStep_zero (revAcc rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate splitTokStep n (0, revAcc, rem) = (0, revAcc, rem)
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply]; exact splitTokStep_zero revAcc rem n

/-- Exact subtree-splitting invariant for `splitTokStep` on `toToks t` and `toToksList ts`. -/
theorem splitTokStep_iter_toToks_all :
    (∀ t : LLLTerm, ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks t).length (need + 1, revAcc, toToks t ++ suf) =
        (need, (toToks t).reverse ++ revAcc, suf)) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks s).length (need + 1, revAcc, toToks s ++ suf) =
        (need, (toToks s).reverse ++ revAcc, suf)) ∧
    (∀ ts : List LLLTerm, ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToksList ts).length (need + ts.length, revAcc, toToksList ts ++ suf) =
        (need, (toToksList ts).reverse ++ revAcc, suf)) := by
  have hun : ∀ (tok : LLLTok) {body : List LLLTok}, tok.arity = 1 →
      (∀ need revAcc suf, Nat.iterate splitTokStep body.length (need + 1, revAcc, body ++ suf) =
        (need, body.reverse ++ revAcc, suf)) →
      ∀ need revAcc suf, Nat.iterate splitTokStep (tok :: body).length
        (need + 1, revAcc, (tok :: body) ++ suf) = (need, (tok :: body).reverse ++ revAcc, suf) := by
    intro tok body har ih need revAcc suf
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep]; rw [har, ih need (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : LLLTok) {ta tb : List LLLTok}, tok.arity = 2 →
      (∀ need revAcc suf, Nat.iterate splitTokStep ta.length (need + 1, revAcc, ta ++ suf) =
        (need, ta.reverse ++ revAcc, suf)) →
      (∀ need revAcc suf, Nat.iterate splitTokStep tb.length (need + 1, revAcc, tb ++ suf) =
        (need, tb.reverse ++ revAcc, suf)) →
      ∀ need revAcc suf, Nat.iterate splitTokStep (tok :: (ta ++ tb)).length
        (need + 1, revAcc, (tok :: (ta ++ tb)) ++ suf) = (need, (tok :: (ta ++ tb)).reverse ++ revAcc, suf) := by
    intro tok ta tb har iha ihb need revAcc suf
    simp only [List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep]; rw [har, Nat.add_comm ta.length,
      Function.iterate_add_apply, show need + 2 = (need + 1) + 1 by omega,
      iha (need + 1) (tok :: revAcc) (tb ++ suf), ihb need (ta.reverse ++ tok :: revAcc) suf]; simp
  refine lllTerm_inductWithList
    (P := fun t => ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks t).length (need + 1, revAcc, toToks t ++ suf) =
        (need, (toToks t).reverse ++ revAcc, suf))
    (Popt := fun o => ∀ s, o = some s → ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToks s).length (need + 1, revAcc, toToks s ++ suf) =
        (need, (toToks s).reverse ++ revAcc, suf))
    (Plist := fun ts => ∀ need revAcc suf,
      Nat.iterate splitTokStep (toToksList ts).length (need + ts.length, revAcc, toToksList ts ++ suf) =
        (need, (toToksList ts).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · exact fun _ _ ihs ihb => hbin .letUnit rfl ihs ihb
  · exact fun _ _ ihb => hun .lam rfl ihb
  · exact fun _ _ ihf iha => hbin .app rfl ihf iha
  · exact fun _ _ iha ihb => hbin .pair rfl iha ihb
  · exact fun _ _ ihs ihb => hbin .letPair rfl ihs ihb
  · exact fun _ _ ihv => hun .inl rfl ihv
  · exact fun _ _ ihv => hun .inr rfl ihv
  · intro env s u₁ u₂ ihe ihs ih1 ih2 need revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep, LLLTok.arity]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply]
    rw [show need + (env.length + 3) = (need + 2 + env.length) + 1 by omega, ihs, ihe,
      show need + 2 = (need + 1) + 1 by omega, ih1, ih2]; simp
  · exact fun _ ihb => hun .tLam rfl ihb
  · exact fun _ _ ihf => hun .tApp rfl ihf
  · intro arg? b iha ihb need revAcc suf
    cases arg? with
    | none => exact hun .lightProm0 rfl ihb need revAcc suf
    | some s => exact hbin .lightProm1 rfl (iha s rfl) ihb need revAcc suf
  · intro args b iha ihb need revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [splitTokStep, LLLTok.arity]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply,
      show need + (args.length + 1) = (need + 1) + args.length by omega,
      iha (need + 1) (.paraProm args.length :: revAcc) (toToks b ++ suf),
      ihb need ((toToksList args).reverse ++ .paraProm args.length :: revAcc) suf]; simp
  · exact fun _ _ ihs ihb => hbin .weakenBang rfl ihs ihb
  · exact fun _ _ ihs ihb => hbin .contractBang rfl ihs ihb
  · intro _ h; cases h
  · intro t iht s hs; cases hs; exact iht
  · intro _ _ _; simp [toToksList]
  · intro t ts iht ihts need revAcc suf
    simp only [toToksList, List.length_append, List.length_cons, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply,
      show need + (ts.length + 1) = (need + ts.length) + 1 by omega,
      iht (need + ts.length) revAcc (toToksList ts ++ suf),
      ihts need ((toToks t).reverse ++ revAcc) suf]

/-- `splitSubtree (toToks t ++ suf) = (toToks t, suf)` for every term `t` and suffix `suf`. -/
theorem splitSubtree_toToks (t : LLLTerm) (suf : List LLLTok) :
    splitSubtree (toToks t ++ suf) = (toToks t, suf) := by
  unfold splitSubtree
  rw [List.length_append, Nat.add_comm, Function.iterate_add_apply,
    splitTokStep_iter_toToks_all.1 t 0 [] suf, splitTokStep_zero]
  simp

/-- Split `m` consecutive preorder subtrees into a list of `m` token lists plus the remaining suffix. -/
def splitManySubtrees : Nat → List LLLTok → List (List LLLTok) × List LLLTok
  | 0, rem => ([], rem)
  | m + 1, rem =>
      let (hd, rem₁) := splitSubtree rem
      let (tl, rem₂) := splitManySubtrees m rem₁
      (hd :: tl, rem₂)

/-- `splitManySubtrees ts.length (toToksList ts ++ suf) = (ts.map toToks, suf)`. -/
theorem splitManySubtrees_toToksList :
    ∀ (ts : List LLLTerm) (suf : List LLLTok),
      splitManySubtrees ts.length (toToksList ts ++ suf) = (ts.map toToks, suf)
  | [], suf => rfl
  | t :: ts, suf => by
      simp only [List.length_cons, toToksList, List.append_assoc, splitManySubtrees,
        splitSubtree_toToks, splitManySubtrees_toToksList ts suf, List.map_cons]

/-- Depth-stack child-frame expansion for preorder variable traversal (freezing `caseSum` branches,
`lightProm` bodies, and `paraProm` bodies identically to `rename` and `subst`). -/
def pushChildDepths (d : Option Nat) : LLLTok → List (Option Nat) → List (Option Nat)
  | .var _, stk => stk
  | .unitVal, stk => stk
  | .letUnit, stk => d :: d :: stk
  | .lam, stk => d.map (· + 1) :: stk
  | .app, stk => d :: d :: stk
  | .pair, stk => d :: d :: stk
  | .letPair, stk => d :: d.map (· + 2) :: stk
  | .inl, stk => d :: stk
  | .inr, stk => d :: stk
  | .caseSum m, stk => d :: (List.replicate m d ++ (none :: none :: stk))
  | .tLam, stk => d :: stk
  | .tApp, stk => d :: stk
  | .lightProm0, stk => none :: stk
  | .lightProm1, stk => d :: none :: stk
  | .paraProm m, stk => List.replicate m d ++ (none :: stk)
  | .weakenBang, stk => d :: d :: stk
  | .contractBang, stk => d :: d.map (· + 2) :: stk

/-- Single-step preorder variable-map state transition parameterized by a variable replacement
callback `onVar (d i : Nat) : List LLLTok`. -/
def mapVarTokStep (onVar : Nat → Nat → List LLLTok)
    (st : List (Option Nat) × List LLLTok × List LLLTok) :
    List (Option Nat) × List LLLTok × List LLLTok :=
  match st.1, st.2.2 with
  | d :: stk, tok :: rem =>
      let outToks := match d, tok with
        | some b, .var i => (onVar b i).reverse
        | _, _ => [tok]
      (pushChildDepths d tok stk, outToks ++ st.2.1, rem)
  | _, _ => st

/-- Preorder variable-map driver on a token stream starting at initial depth `d₀`. -/
def mapVarToks (onVar : Nat → Nat → List LLLTok) (d₀ : Nat) (ts : List LLLTok) : List LLLTok :=
  (Nat.iterate (mapVarTokStep onVar) ts.length ([some d₀], [], ts)).2.1.reverse

private theorem mapVarTokStep_none_all (onVar : Nat → Nat → List LLLTok) :
    (∀ t : LLLTerm, ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (none :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks t).reverse ++ revAcc, suf)) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks s).length (none :: stk, revAcc, toToks s ++ suf) =
        (stk, (toToks s).reverse ++ revAcc, suf)) ∧
    (∀ ts : List LLLTerm, ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length none ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList ts).reverse ++ revAcc, suf)) := by
  have hun : ∀ (tok : LLLTok) {body : List LLLTok}, (∀ stk, pushChildDepths none tok stk = none :: stk) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) body.length (none :: stk, revAcc, body ++ suf) =
        (stk, body.reverse ++ revAcc, suf)) →
      ∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (tok :: body).length
        (none :: stk, revAcc, (tok :: body) ++ suf) = (stk, (tok :: body).reverse ++ revAcc, suf) := by
    intro tok body hp ih stk revAcc suf
    simp only [List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [mapVarTokStep]
    rw [hp, List.singleton_append, ih stk (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : LLLTok) {ta tb : List LLLTok},
      (∀ stk, pushChildDepths none tok stk = none :: none :: stk) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) ta.length (none :: stk, revAcc, ta ++ suf) =
        (stk, ta.reverse ++ revAcc, suf)) →
      (∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) tb.length (none :: stk, revAcc, tb ++ suf) =
        (stk, tb.reverse ++ revAcc, suf)) →
      ∀ stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (tok :: (ta ++ tb)).length
        (none :: stk, revAcc, (tok :: (ta ++ tb)) ++ suf) =
        (stk, (tok :: (ta ++ tb)).reverse ++ revAcc, suf) := by
    intro tok ta tb hp iha ihb stk revAcc suf
    simp only [List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]; dsimp only [mapVarTokStep]
    rw [hp, List.singleton_append, Nat.add_comm ta.length, Function.iterate_add_apply, iha, ihb]; simp
  refine lllTerm_inductWithList
    (P := fun t => ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (none :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks t).reverse ++ revAcc, suf))
    (Popt := fun o => ∀ s, o = some s → ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks s).length (none :: stk, revAcc, toToks s ++ suf) =
        (stk, (toToks s).reverse ++ revAcc, suf))
    (Plist := fun ts => ∀ stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length none ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList ts).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro _ _ _ _; rfl
  · intro _ _ _; rfl
  · exact fun _ _ ihs ihb => hbin .letUnit (fun _ => rfl) ihs ihb
  · exact fun _ _ ihb => hun .lam (fun _ => rfl) ihb
  · exact fun _ _ ihf iha => hbin .app (fun _ => rfl) ihf iha
  · exact fun _ _ iha ihb => hbin .pair (fun _ => rfl) iha ihb
  · exact fun _ _ ihs ihb => hbin .letPair (fun _ => rfl) ihs ihb
  · exact fun _ _ ihv => hun .inl (fun _ => rfl) ihv
  · exact fun _ _ ihv => hun .inr (fun _ => rfl) ihv
  · intro env s u₁ u₂ ihe ihs ih1 ih2 stk revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      ihs, ihe, ih1, ih2]; simp
  · exact fun _ ihb => hun .tLam (fun _ => rfl) ihb
  · exact fun _ _ ihf => hun .tApp (fun _ => rfl) ihf
  · intro arg? b iha ihb stk revAcc suf
    cases arg? with
    | none => exact hun .lightProm0 (fun _ => rfl) ihb stk revAcc suf
    | some s => exact hbin .lightProm1 (fun _ => rfl) (iha s rfl) ihb stk revAcc suf
  · intro args b iha ihb stk revAcc suf
    simp only [toToks, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, List.singleton_append]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply, iha, ihb]; simp
  · exact fun _ _ ihs ihb => hbin .weakenBang (fun _ => rfl) ihs ihb
  · exact fun _ _ ihs ihb => hbin .contractBang (fun _ => rfl) ihs ihb
  · intro _ h; cases h
  · intro t iht s hs; cases hs; exact iht
  · intro _ _ _; simp [toToksList]
  · intro t ts iht ihts stk revAcc suf
    simp only [toToksList, List.length_append, List.length_cons, List.replicate_succ,
      List.cons_append, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply, iht, ihts]

private theorem liftSubst_add_eq (a b : Nat) (σ : Nat → LLLTerm) :
    ∀ x, liftSubst b (liftSubst a σ) x = liftSubst (b + a) σ x := by
  intro x
  simp only [liftSubst]
  by_cases h1 : x < b
  · have h1' : x < b + a := by omega
    simp only [h1, h1', ↓reduceIte]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : x - b < a
    · have h2' : x < b + a := by omega
      simp only [h2, h2', ↓reduceIte, rename]
      exact congrArg LLLTerm.var (by omega)
    · have h2' : ¬ x < b + a := by omega
      simp only [h2, h2', ↓reduceIte]
      rw [rename_comp_all.1, show x - b - a = x - (b + a) by omega]
      apply rename_congr_all.1; intro y; dsimp only [Function.comp_def]; omega

/-- Exact binder-depth-tracking substitution simulation for `mapVarTokStep`. -/
theorem mapVarTokStep_subst_all (σ : Nat → LLLTerm) (onVar : Nat → Nat → List LLLTok)
    (hon : ∀ b x, onVar b x = toToks (liftSubst b σ x)) :
    (∀ t : LLLTerm, ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (some b :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) t)).reverse ++ revAcc, suf)) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks s).length (some b :: stk, revAcc, toToks s ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) s)).reverse ++ revAcc, suf)) ∧
    (∀ ts : List LLLTerm, ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length (some b) ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList (substList (liftSubst b σ) ts)).reverse ++ revAcc, suf)) := by
  have hnone := mapVarTokStep_none_all onVar
  have hun : ∀ (tok : LLLTok) (mk : LLLTerm → LLLTerm) (u : LLLTerm),
      (∀ x, toToks (mk x) = tok :: toToks x) → (∀ ρ x, subst ρ (mk x) = mk (subst ρ x)) →
      (∀ b stk revAcc rem, mapVarTokStep onVar (some b :: stk, revAcc, tok :: rem) =
        (some b :: stk, tok :: revAcc, rem)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks u).length
        (some b :: stk, revAcc, toToks u ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) u)).reverse ++ revAcc, suf)) →
      ∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks (mk u)).length
        (some b :: stk, revAcc, toToks (mk u) ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) (mk u))).reverse ++ revAcc, suf) := by
    intro tok mk u hmk hsub hst ih b stk revAcc suf
    simp only [hmk, hsub, List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply, hst, ih b stk (tok :: revAcc) suf]; simp
  have hbin : ∀ (tok : LLLTok) (mk : LLLTerm → LLLTerm → LLLTerm) (a c : LLLTerm),
      (∀ x y, toToks (mk x y) = tok :: (toToks x ++ toToks y)) →
      (∀ ρ x y, subst ρ (mk x y) = mk (subst ρ x) (subst ρ y)) →
      (∀ b stk revAcc rem, mapVarTokStep onVar (some b :: stk, revAcc, tok :: rem) =
        (some b :: some b :: stk, tok :: revAcc, rem)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks a).length
        (some b :: stk, revAcc, toToks a ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) a)).reverse ++ revAcc, suf)) →
      (∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks c).length
        (some b :: stk, revAcc, toToks c ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) c)).reverse ++ revAcc, suf)) →
      ∀ b stk revAcc suf, Nat.iterate (mapVarTokStep onVar) (toToks (mk a c)).length
        (some b :: stk, revAcc, toToks (mk a c) ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) (mk a c))).reverse ++ revAcc, suf) := by
    intro tok mk a c hmk hsub hst iha ihc b stk revAcc suf
    simp only [hmk, hsub, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply, hst, Nat.add_comm (toToks a).length,
      Function.iterate_add_apply, iha, ihc]; simp
  refine lllTerm_inductWithList
    (P := fun t => ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks t).length (some b :: stk, revAcc, toToks t ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) t)).reverse ++ revAcc, suf))
    (Popt := fun o => ∀ s, o = some s → ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToks s).length (some b :: stk, revAcc, toToks s ++ suf) =
        (stk, (toToks (subst (liftSubst b σ) s)).reverse ++ revAcc, suf))
    (Plist := fun ts => ∀ b stk revAcc suf,
      Nat.iterate (mapVarTokStep onVar) (toToksList ts).length
        (List.replicate ts.length (some b) ++ stk, revAcc, toToksList ts ++ suf) =
        (stk, (toToksList (substList (liftSubst b σ) ts)).reverse ++ revAcc, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x b stk revAcc suf; simp [toToks, mapVarTokStep, pushChildDepths, subst, hon]
  · intro _ _ _ _; rfl
  · exact fun s b ihs ihb => hbin .letUnit .letUnit s b (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) ihs ihb
  · intro ty u ihu b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_some, List.singleton_append]
    rw [ihu (b + 1), subst_congr_all.1 (σ₁ := liftSubst (b + 1) σ)
      (σ₂ := liftSubst 1 (liftSubst b σ)) u (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · exact fun f a ihf iha => hbin .app .app f a (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) ihf iha
  · exact fun a b iha ihb => hbin .pair .pair a b (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) iha ihb
  · intro s c ihs ihc b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Option.map_some, Nat.add_comm (toToks s).length, Function.iterate_add_apply, ihs, ihc (b + 2),
      subst_congr_all.1 (σ₁ := liftSubst (b + 2) σ) (σ₂ := liftSubst 2 (liftSubst b σ)) c
        (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · exact fun ty v ihv => hun .inl (.inl ty) v (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) ihv
  · exact fun ty v ihv => hun .inr (.inr ty) v (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) ihv
  · intro env s u₁ u₂ ihe ihs _ _ b stk revAcc suf
    have hlen_sub : (substList (liftSubst b σ) env).length = env.length := by
      clear * -; induction env with | nil => rfl | cons _ _ ih => simp [substList, ih]
    simp only [toToks, subst, hlen_sub, List.cons_append, List.length_cons, List.length_append,
      List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [show (toToks s).length + ((toToksList env).length + ((toToks u₁).length + (toToks u₂).length)) =
      (toToks u₂).length + ((toToks u₁).length + ((toToksList env).length + (toToks s).length)) by omega]
    rw [Function.iterate_add_apply, Function.iterate_add_apply, Function.iterate_add_apply,
      ihs, ihe, hnone.1 u₁, hnone.1 u₂]; simp
  · intro u ihu b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.reverse_cons, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, List.singleton_append]
    rw [ihu b, toToks_subst_tLam_body]; simp
  · exact fun f ty ihf => hun .tApp (fun x => .tApp x ty) f (fun _ => rfl) (fun _ _ => rfl)
      (fun _ _ _ _ => rfl) ihf
  · intro arg? u iha _ b stk revAcc suf
    cases arg? with
    | none =>
        simp only [toToks, subst, substOpt, List.cons_append, List.length_cons, List.reverse_cons,
          List.append_assoc]
        rw [Function.iterate_succ_apply]
        dsimp only [mapVarTokStep, pushChildDepths, List.singleton_append]
        rw [hnone.1 u]; simp
    | some s =>
        simp only [toToks, subst, substOpt, List.cons_append, List.length_cons, List.length_append,
          List.reverse_cons, List.reverse_append, List.append_assoc]
        rw [Function.iterate_succ_apply]
        dsimp only [mapVarTokStep, pushChildDepths, List.singleton_append]
        rw [Nat.add_comm (toToks s).length, Function.iterate_add_apply, iha s rfl b, hnone.1 u]; simp
  · intro args v iha _ b stk revAcc suf
    have hlen_sub : (substList (liftSubst b σ) args).length = args.length := by
      clear * -; induction args with | nil => rfl | cons _ _ ih => simp [substList, ih]
    simp only [toToks, subst, hlen_sub, List.cons_append, List.length_cons, List.length_append,
      List.reverse_cons, List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Nat.add_comm (toToksList args).length, Function.iterate_add_apply, iha, hnone.1 v]; simp
  · exact fun s u ihs ihu => hbin .weakenBang .weakenBang s u (fun _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ _ => rfl) ihs ihu
  · intro s c ihs ihc b stk revAcc suf
    simp only [toToks, subst, List.cons_append, List.length_cons, List.length_append, List.reverse_cons,
      List.reverse_append, List.append_assoc]
    rw [Function.iterate_succ_apply]
    dsimp only [mapVarTokStep, pushChildDepths, Option.map_none, List.singleton_append]
    rw [Option.map_some, Nat.add_comm (toToks s).length, Function.iterate_add_apply, ihs, ihc (b + 2),
      subst_congr_all.1 (σ₁ := liftSubst (b + 2) σ) (σ₂ := liftSubst 2 (liftSubst b σ)) c
        (fun x => by rw [liftSubst_add_eq, Nat.add_comm])]; simp
  · intro _ h; cases h
  · intro t iht s hs; cases hs; exact iht
  · intro _ _ _ _; simp [toToksList, substList]
  · intro t ts iht ihts b stk revAcc suf
    simp only [toToksList, substList, List.length_append, List.length_cons, List.replicate_succ,
      List.cons_append, List.reverse_append, List.append_assoc]
    rw [Nat.add_comm (toToks t).length, Function.iterate_add_apply, iht, ihts]

private theorem rename_eq_subst_var (ρ : Nat → Nat) :
    ∀ t : LLLTerm, rename ρ t = subst (fun x => .var (ρ x)) t := by
  have hall : (∀ t, ∀ ρ, rename ρ t = subst (fun x => .var (ρ x)) t) ∧
      (∀ o, ∀ ρ, renameOpt ρ o = substOpt (fun x => .var (ρ x)) o) ∧
      (∀ ts, ∀ ρ, renameList ρ ts = substList (fun x => .var (ρ x)) ts) := by
    refine lllTerm_inductWithList
      (P := fun t => ∀ ρ, rename ρ t = subst (fun x => .var (ρ x)) t)
      (Popt := fun o => ∀ ρ, renameOpt ρ o = substOpt (fun x => .var (ρ x)) o)
      (Plist := fun ts => ∀ ρ, renameList ρ ts = substList (fun x => .var (ρ x)) ts)
      (fun _ _ => rfl) (fun _ => rfl)
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun ty u h1 ρ => by
        simp only [rename, subst, h1]
        refine congrArg (LLLTerm.lam ty) (subst_congr_all.1 u fun x => ?_)
        by_cases hx : x = 0
        · simp [liftRen, liftSubst, rename, hx]
        · simp [liftRen, liftSubst, rename, hx, Nat.add_comm])
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun _ u h1 h2 ρ => by
        simp only [rename, subst, h1, h2]
        refine congrArg (LLLTerm.letPair _) (subst_congr_all.1 u fun x => ?_)
        by_cases hx : x < 2
        · simp [liftRen, liftSubst, rename, hx]
        · simp [liftRen, liftSubst, rename, hx, Nat.add_comm])
      (fun _ _ h1 ρ => by simp [rename, subst, h1])
      (fun _ _ h1 ρ => by simp [rename, subst, h1])
      (fun _ _ _ _ he hs _ _ ρ => by simp [rename, subst, he, hs])
      (fun _ h1 ρ => by
        simp [rename, subst, h1]
        exact subst_congr_all.1 (σ₁ := fun x => .var (ρ x))
          (σ₂ := fun x => tyShiftTerm (.var (ρ x))) _ fun _ => rfl)
      (fun _ _ h1 ρ => by simp [rename, subst, h1])
      (fun _ _ ha _ ρ => by simp [rename, subst, ha])
      (fun _ _ ha _ ρ => by simp [rename, subst, ha])
      (fun _ _ h1 h2 ρ => by simp [rename, subst, h1, h2])
      (fun _ u hz hu ρ => by
        simp only [rename, subst, hz, hu]
        refine congrArg (LLLTerm.contractBang _) (subst_congr_all.1 u fun x => ?_)
        by_cases hx : x < 2
        · simp [liftRen, liftSubst, rename, hx]
        · simp [liftRen, liftSubst, rename, hx, Nat.add_comm])
      (fun _ => rfl) (fun _ h ρ => by simp [renameOpt, substOpt, h])
      (fun _ => rfl) (fun _ _ h1 h2 ρ => by simp [renameList, substList, h1, h2])
  exact fun t => hall.1 t ρ

/-- Shift all free variables at or above `d₀` by `+shift` in a preorder token stream. -/
def shiftToks (d₀ shift : Nat) (ts : List LLLTok) : List LLLTok :=
  mapVarToks (fun b x => [.var (if x < b then x else x + shift)]) d₀ ts

/-- `shiftToks d₀ shift (toToks t) = toToks (rename (liftRen d₀ (· + shift)) t)`. -/
theorem shiftToks_toToks (d₀ shift : Nat) (t : LLLTerm) :
    shiftToks d₀ shift (toToks t) = toToks (rename (liftRen d₀ (· + shift)) t) := by
  unfold shiftToks mapVarToks
  have h := (mapVarTokStep_subst_all (fun x => .var (x + shift))
    (fun b x => [.var (if x < b then x else x + shift)]) fun b x => by
      simp only [liftSubst, rename]
      by_cases hx : x < b
      · simp [hx, toToks]
      · simp only [hx, ↓reduceIte, toToks]; congr 2; omega).1 t d₀ [] [] []
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse, rename_eq_subst_var]
  congr 1
  exact subst_congr_all.1 t fun x => by
    simp only [liftSubst, liftRen, rename]
    by_cases hx : x < d₀
    · simp [hx]
    · simp only [hx, ↓reduceIte]

/-- Generalized parallel substitution on preorder token streams, covering `substTop`, `substPair`,
`substContract1`, `substPrefix`, and `substSplice` uniformly. -/
def substGenToks (vals : List (List LLLTok)) (drop shiftOut : Nat) (ts : List LLLTok) : List LLLTok :=
  mapVarToks (fun b x =>
    if x < b then [.var x]
    else if x - b < drop then shiftToks 0 b (vals[x - b]?.getD [.var 0])
    else [.var (b + shiftOut + ((x - b) - drop))]) 0 ts

/-- `substGenToks` realizes `subst` for any prefix-list substitution map. -/
theorem substGenToks_toToks (vs : List LLLTerm) (shiftOut : Nat) (u : LLLTerm) :
    substGenToks (vs.map toToks) vs.length shiftOut (toToks u) =
      toToks (subst (fun x =>
        if x < vs.length then vs[x]?.getD (.var 0)
        else .var (shiftOut + (x - vs.length))) u) := by
  let σ : Nat → LLLTerm := fun x =>
    if x < vs.length then vs[x]?.getD (.var 0)
    else .var (shiftOut + (x - vs.length))
  let vsT : List (List LLLTok) := vs.map toToks
  have hon : ∀ b x,
      (if x < b then [.var x]
       else if x - b < vs.length then shiftToks 0 b (vsT[x - b]?.getD [.var 0])
       else [.var (b + shiftOut + ((x - b) - vs.length))]) = toToks (liftSubst b σ x) := by
    intro b x
    simp only [liftSubst, σ]
    by_cases hx : x < b
    · simp [hx, toToks]
    · simp only [hx, ↓reduceIte]
      by_cases hd : x - b < vs.length
      · simp only [hd, ↓reduceIte, vsT, List.getElem?_map]
        have hget : vs[x - b]? = some vs[x - b] := List.getElem?_eq_getElem hd
        rw [hget]; simp only [Option.map_some, Option.getD_some]
        rw [shiftToks_toToks 0 b]
        exact congrArg toToks (rename_congr_all.1 _ fun y => by
          simp only [liftRen, Nat.not_lt_zero, ↓reduceIte, Nat.zero_add, Nat.sub_zero, Nat.add_zero])
      · simp only [hd, ↓reduceIte, rename, toToks]
        congr 2; omega
  unfold substGenToks mapVarToks
  have h := (mapVarTokStep_subst_all σ _ hon).1 u 0 [] [] []
  simp only [List.append_nil] at h
  rw [h, List.reverse_reverse]
  congr 1; exact subst_congr_all.1 u fun x => by
    simp only [liftSubst, Nat.not_lt_zero, ↓reduceIte, Nat.sub_zero, Nat.add_zero]
    exact rename_id_all.1 (σ x)

/-- Scan split argument subtrees `pfx` + `args` for the first `lightProm0`, `lightProm1`, or
`paraProm` box to splice into `paraProm` body `b`. -/
def findParaBoxToks (b : List LLLTok) :
    List (List LLLTok) → List (List LLLTok) → Option (List LLLTok)
  | _, [] => none
  | pfx, a :: rest =>
      match a with
      | .lightProm0 :: b₀ =>
          let vals := (List.range pfx.length).map (fun k => [LLLTok.var k]) ++
            [shiftToks 0 pfx.length b₀]
          let body' := substGenToks vals (pfx.length + 1) pfx.length b
          some (.paraProm (pfx.length + rest.length) :: (pfx.flatten ++ rest.flatten ++ body'))
      | .lightProm1 :: rem_a =>
          let (s, b₀) := splitSubtree rem_a
          let vals := (List.range pfx.length).map (fun k => [LLLTok.var k]) ++
            [shiftToks 0 pfx.length b₀]
          let body' := substGenToks vals (pfx.length + 1) (pfx.length + 1) b
          some (.paraProm (pfx.length + 1 + rest.length) ::
            (pfx.flatten ++ s ++ rest.flatten ++ body'))
      | .paraProm k :: rem_a =>
          let (iargs, b₀) := splitManySubtrees k rem_a
          let vals := (List.range pfx.length).map (fun j => [LLLTok.var j]) ++
            [shiftToks 0 pfx.length b₀]
          let body' := substGenToks vals (pfx.length + 1) (pfx.length + k) b
          some (.paraProm (pfx.length + k + rest.length) ::
            (pfx.flatten ++ iargs.flatten ++ rest.flatten ++ body'))
      | _ => findParaBoxToks b (pfx ++ [a]) rest

private theorem flatten_map_toToks (xs : List LLLTerm) : (xs.map toToks).flatten = toToksList xs := by
  induction xs with | nil => rfl | cons x xs ih => simp [toToksList, ih]

private theorem findParaBoxToks_toToks (b : LLLTerm) :
    ∀ (pfx rest : List LLLTerm),
      findParaBoxToks (toToks b) (pfx.map toToks) (rest.map toToks) =
        (rawFindParaBox? b pfx rest).map toToks
  | _, [] => rfl
  | pfx, a :: rest => by
      have hsplice : ∀ (m : Nat) (v : LLLTerm),
          substGenToks ((List.range pfx.length).map (fun k => [LLLTok.var k]) ++
            [shiftToks 0 pfx.length (toToks v)]) (pfx.length + 1) (pfx.length + m) (toToks b) =
            toToks (substSplice pfx.length m v b) := by
        intro m v
        let vs : List LLLTerm := (List.range pfx.length).map LLLTerm.var ++ [rename (· + pfx.length) v]
        have hlen : vs.length = pfx.length + 1 := by simp [vs]
        have hmap : vs.map toToks = (List.range pfx.length).map (fun k => [LLLTok.var k]) ++
            [shiftToks 0 pfx.length (toToks v)] := by
          simp only [vs, List.map_append, List.map_map, List.map_cons, List.map_nil]
          have hmap_var : (toToks ∘ LLLTerm.var) = (fun k => [LLLTok.var k]) := rfl
          have hren : rename (liftRen 0 (· + pfx.length)) v = rename (· + pfx.length) v :=
            rename_congr_all.1 _ fun y => by simp [liftRen]
          rw [hmap_var, shiftToks_toToks, hren]
        have hgen := substGenToks_toToks vs (pfx.length + m) b
        rw [hlen, hmap] at hgen
        rw [hgen]
        congr 1
        refine subst_congr_all.1 b fun x => ?_
        by_cases hx1 : x < pfx.length + 1
        · simp only [hx1, ↓reduceIte, vs]
          by_cases hx0 : x < pfx.length
          · have hneq : (x == pfx.length) = false := beq_false_of_ne (Nat.ne_of_lt hx0)
            have hlt_r : x < ((List.range pfx.length).map LLLTerm.var).length := by simp [hx0]
            rw [List.getElem?_append_left hlt_r, List.getElem?_eq_getElem hlt_r]
            simp [hx0, hneq]
          · have heq : x = pfx.length := by omega
            subst heq
            have hlen_r : ((List.range pfx.length).map LLLTerm.var).length ≤ pfx.length := by
              simp [List.length_map, List.length_range]
            rw [List.getElem?_append_right hlen_r]
            simp [Nat.lt_irrefl]
        · have hx0 : ¬ x < pfx.length := by omega
          have hneq : (x == pfx.length) = false := beq_false_of_ne (by omega)
          simp only [hx1, ↓reduceIte, hx0, hneq]
          congr 1; omega
      have hother : ∀ c : LLLTerm,
          (match c with | .lightProm _ _ | .paraProm _ _ => False | _ => True) →
          findParaBoxToks (toToks b) (pfx.map toToks) (toToks c :: rest.map toToks) =
            (rawFindParaBox? b pfx (c :: rest)).map toToks := by
        intro c hc
        have h := findParaBoxToks_toToks b (pfx ++ [c]) rest
        rw [List.map_append, List.map_cons, List.map_nil] at h
        cases c <;> first
          | exact False.elim hc
          | (simp only [findParaBoxToks, rawFindParaBox?, toToks] at h ⊢; exact h)
      by_cases hlp : (match a with | .lightProm _ _ | .paraProm _ _ => true | _ => false)
      · cases a with
        | lightProm arg? b₀ =>
            cases arg? with
            | none =>
                simp only [List.map_cons, findParaBoxToks, rawFindParaBox?, Option.map_some, toToks,
                  List.length_map, List.length_append, toToksList_append, flatten_map_toToks, List.append_assoc]
                have hs0 := hsplice 0 b₀
                simp only [Nat.add_zero] at hs0
                rw [hs0]
            | some s =>
                simp only [List.map_cons, findParaBoxToks, rawFindParaBox?, Option.map_some, toToks,
                  List.length_map, List.length_append, List.length_cons, List.length_nil, Nat.zero_add,
                  List.nil_append, toToksList_append, toToksList, flatten_map_toToks, List.append_assoc,
                  splitSubtree_toToks]
                rw [hsplice 1 b₀, Nat.add_assoc]
        | paraProm iargs b₀ =>
            simp only [List.map_cons, findParaBoxToks, rawFindParaBox?, Option.map_some, toToks,
              List.length_map, List.length_append, toToksList_append, flatten_map_toToks, List.append_assoc,
              splitManySubtrees_toToksList]
            rw [hsplice iargs.length b₀, Nat.add_assoc]
        | _ => simp at hlp
      · exact hother a (by cases a <;> simp at hlp <;> trivial)

/-- Attempt a root depth-`0` contraction at the head of `rem`, returning `some (contracted ++ rest)`
matching `rawContractRoot0? hasA hasB`. -/
def contractHead0Toks (hasA hasB : Bool) : List LLLTok → Option (List LLLTok)
  | .letUnit :: .unitVal :: rest => if hasA then some rest else none
  | .letUnit :: .weakenBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (a, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        some (.weakenBang :: (sc ++ (.letUnit :: (a ++ b))) ++ rest₃)
      else none
  | .letUnit :: .contractBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (a, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        some (.contractBang :: (sc ++ (.letUnit :: (a ++ shiftToks 0 2 b))) ++ rest₃)
      else none
  | .app :: .lam :: rest =>
      if hasA then
        let (b, rest₁) := splitSubtree rest
        let (a, rest₂) := splitSubtree rest₁
        some (substGenToks [a] 1 0 b ++ rest₂)
      else none
  | .app :: .weakenBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (fn, rest₂) := splitSubtree rest₁
        let (a, rest₃) := splitSubtree rest₂
        some (.weakenBang :: (sc ++ (.app :: (fn ++ a))) ++ rest₃)
      else none
  | .app :: .contractBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (fn, rest₂) := splitSubtree rest₁
        let (a, rest₃) := splitSubtree rest₂
        some (.contractBang :: (sc ++ (.app :: (fn ++ shiftToks 0 2 a))) ++ rest₃)
      else none
  | .letPair :: .pair :: rest =>
      if hasA then
        let (x, rest₁) := splitSubtree rest
        let (y, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        some (substGenToks [x, y] 2 0 b ++ rest₃)
      else none
  | .letPair :: .weakenBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (p, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        some (.weakenBang :: (sc ++ (.letPair :: (p ++ b))) ++ rest₃)
      else none
  | .letPair :: .contractBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (p, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        some (.contractBang :: (sc ++ (.letPair :: (p ++ shiftToks 2 2 b))) ++ rest₃)
      else none
  | .caseSum m :: .inl :: rest =>
      if hasA then
        let (v, rest₁) := splitSubtree rest
        let (env, rest₂) := splitManySubtrees m rest₁
        let (u₁, rest₃) := splitSubtree rest₂
        let (_, rest₄) := splitSubtree rest₃
        some (substGenToks (v :: env) (m + 1) 0 u₁ ++ rest₄)
      else none
  | .caseSum m :: .inr :: rest =>
      if hasA then
        let (v, rest₁) := splitSubtree rest
        let (env, rest₂) := splitManySubtrees m rest₁
        let (_, rest₃) := splitSubtree rest₂
        let (u₂, rest₄) := splitSubtree rest₃
        some (substGenToks (v :: env) (m + 1) 0 u₂ ++ rest₄)
      else none
  | .caseSum m :: .weakenBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (scr, rest₂) := splitSubtree rest₁
        let (env, rest₃) := splitManySubtrees m rest₂
        let (u₁, rest₄) := splitSubtree rest₃
        let (u₂, rest₅) := splitSubtree rest₄
        some (.weakenBang :: (sc ++ (.caseSum m :: (scr ++ env.flatten ++ u₁ ++ u₂))) ++ rest₅)
      else none
  | .caseSum m :: .contractBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (scr, rest₂) := splitSubtree rest₁
        let (env, rest₃) := splitManySubtrees m rest₂
        let (u₁, rest₄) := splitSubtree rest₃
        let (u₂, rest₅) := splitSubtree rest₄
        let env' := (env.map (shiftToks 0 2)).flatten
        some (.contractBang :: (sc ++ (.caseSum m :: (scr ++ env' ++ u₁ ++ u₂))) ++ rest₅)
      else none
  | .tApp :: .tLam :: rest => if hasA then some rest else none
  | .tApp :: .weakenBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (fn, rest₂) := splitSubtree rest₁
        some (.weakenBang :: (sc ++ (.tApp :: fn)) ++ rest₂)
      else none
  | .tApp :: .contractBang :: rest =>
      if hasA then
        let (sc, rest₁) := splitSubtree rest
        let (fn, rest₂) := splitSubtree rest₁
        some (.contractBang :: (sc ++ (.tApp :: fn)) ++ rest₂)
      else none
  | .lightProm1 :: .lightProm0 :: rest =>
      let (b₀, rest₁) := splitSubtree rest
      let (b, rest₂) := splitSubtree rest₁
      some (.lightProm0 :: substGenToks [b₀] 1 0 b ++ rest₂)
  | .lightProm1 :: .lightProm1 :: rest =>
      let (s₀, rest₁) := splitSubtree rest
      let (b₀, rest₂) := splitSubtree rest₁
      let (b, rest₃) := splitSubtree rest₂
      some (.lightProm1 :: (s₀ ++ substGenToks [b₀] 1 0 b) ++ rest₃)
  | .paraProm m :: rest =>
      let (args, rest₁) := splitManySubtrees m rest
      let (b, rest₂) := splitSubtree rest₁
      (findParaBoxToks b [] args).map (· ++ rest₂)
  | .weakenBang :: .lightProm0 :: rest =>
      let (_, rest₁) := splitSubtree rest
      some rest₁
  | .weakenBang :: .lightProm1 :: rest =>
      let (s₀, rest₁) := splitSubtree rest
      let (_, rest₂) := splitSubtree rest₁
      some (.weakenBang :: s₀ ++ rest₂)
  | .weakenBang :: .weakenBang :: rest =>
      let (sc, rest₁) := splitSubtree rest
      let (s₁, rest₂) := splitSubtree rest₁
      let (b, rest₃) := splitSubtree rest₂
      some (.weakenBang :: (sc ++ (.weakenBang :: (s₁ ++ b))) ++ rest₃)
  | .weakenBang :: .contractBang :: rest =>
      let (sc, rest₁) := splitSubtree rest
      let (s₁, rest₂) := splitSubtree rest₁
      let (b, rest₃) := splitSubtree rest₂
      some (.contractBang :: (sc ++ (.weakenBang :: (s₁ ++ shiftToks 0 2 b))) ++ rest₃)
  | .contractBang :: .lightProm0 :: rest =>
      if hasB then
        let (b₀, rest₁) := splitSubtree rest
        let (b, rest₂) := splitSubtree rest₁
        let box := .lightProm0 :: b₀
        some (substGenToks [box, box] 2 0 b ++ rest₂)
      else none
  | .contractBang :: .lightProm1 :: rest =>
      if hasB then
        let (s₀, rest₁) := splitSubtree rest
        let (b₀, rest₂) := splitSubtree rest₁
        let (b, rest₃) := splitSubtree rest₂
        let vals := [.lightProm1 :: (.var 0 :: b₀), .lightProm1 :: (.var 1 :: b₀)]
        some (.contractBang :: (s₀ ++ substGenToks vals 2 2 b) ++ rest₃)
      else none
  | .contractBang :: .weakenBang :: rest =>
      let (sc, rest₁) := splitSubtree rest
      let (s₁, rest₂) := splitSubtree rest₁
      let (b, rest₃) := splitSubtree rest₂
      some (.weakenBang :: (sc ++ (.contractBang :: (s₁ ++ b))) ++ rest₃)
  | .contractBang :: .contractBang :: rest =>
      let (sc, rest₁) := splitSubtree rest
      let (s₁, rest₂) := splitSubtree rest₁
      let (b, rest₃) := splitSubtree rest₂
      some (.contractBang :: (sc ++ (.contractBang :: (s₁ ++ shiftToks 2 2 b))) ++ rest₃)
  | _ => none

private theorem substTop_eq_substGen (v body : LLLTerm) :
    substGenToks [toToks v] 1 0 (toToks body) = toToks (substTop v body) := by
  have h := substGenToks_toToks [v] 0 body
  simp only [List.map_cons, List.map_nil, List.length_singleton] at h
  rw [h]; congr 1; unfold substTop
  exact subst_congr_all.1 body fun x => by cases x with | zero => simp | succ n => simp

private theorem substPair_eq_substGen (v₀ v₁ body : LLLTerm) :
    substGenToks [toToks v₀, toToks v₁] 2 0 (toToks body) = toToks (substPair v₀ v₁ body) := by
  have h := substGenToks_toToks [v₀, v₁] 0 body
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
  rw [h]; congr 1; unfold substPair
  exact subst_congr_all.1 body fun x => by
    cases x with
    | zero => simp
    | succ n => cases n with | zero => simp | succ m => simp [Nat.add_comm 2 m]

private theorem substContract1_eq_substGen (v₀ v₁ body : LLLTerm) :
    substGenToks [toToks v₀, toToks v₁] 2 2 (toToks body) = toToks (substContract1 v₀ v₁ body) := by
  have h := substGenToks_toToks [v₀, v₁] 2 body
  simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at h
  rw [h]; congr 1; unfold substContract1
  exact subst_congr_all.1 body fun x => by
    cases x with
    | zero => simp
    | succ n => cases n with | zero => simp | succ m => simp [Nat.add_comm 2 m]

private theorem substPrefix_eq_substGen (v : LLLTerm) (env : List LLLTerm) (body : LLLTerm) :
    substGenToks (toToks v :: env.map toToks) (env.length + 1) 0 (toToks body) =
      toToks (substPrefix (v :: env) body) := by
  have h := substGenToks_toToks (v :: env) 0 body
  simp only [List.map_cons, List.length_cons] at h
  rw [h]; congr 1; unfold substPrefix
  exact subst_congr_all.1 body fun x => by
    cases x with
    | zero => simp
    | succ n =>
        simp only [List.length_cons, Nat.succ_lt_succ_iff]
        by_cases hn : n < env.length
        · simp [hn]
        · simp [hn]

private theorem shiftToks0_id (k : Nat) (t : LLLTerm) :
    shiftToks 0 k (toToks t) = toToks (rename (· + k) t) := by
  rw [shiftToks_toToks]
  exact congrArg toToks (rename_congr_all.1 t fun x => by simp [liftRen])

/-- `contractHead0Toks` matches `rawContractRoot0?` on serialized terms. -/
theorem contractHead0Toks_toToks (hasA hasB : Bool) (t : LLLTerm) (suf : List LLLTok) :
    contractHead0Toks hasA hasB (toToks t ++ suf) =
      (rawContractRoot0? hasA hasB t).map (fun t' => toToks t' ++ suf) := by
  cases t with
  | letUnit s b =>
      cases s with
      | unitVal => cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | weakenBang sc a =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc a =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks, shiftToks0_id]
      | lightProm o _ => cases o <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | app f a =>
      cases f with
      | lam _ b =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            substTop_eq_substGen]
      | weakenBang sc fn =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc fn =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks, shiftToks0_id]
      | lightProm o _ => cases o <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | letPair s b =>
      cases s with
      | pair x y =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            substPair_eq_substGen]
      | weakenBang sc p =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc p =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks, shiftToks_toToks]
      | lightProm o _ => cases o <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | caseSum env s u₁ u₂ =>
      cases s with
      | inl _ v =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            splitManySubtrees_toToksList, substPrefix_eq_substGen]
      | inr _ v =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            splitManySubtrees_toToksList, substPrefix_eq_substGen]
      | weakenBang sc scr =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            splitManySubtrees_toToksList, flatten_map_toToks]
      | contractBang sc scr =>
          have hfl : (List.map (shiftToks 0 2 ∘ toToks) env).flatten =
              toToksList (renameList (· + 2) env) := by
            induction env with
            | nil => rfl
            | cons e es ih => simp [renameList, toToksList, shiftToks0_id, ih]
          have hlen : (renameList (· + 2) env).length = env.length := by
            clear hfl
            induction env with
            | nil => rfl
            | cons _ _ ih => simp [renameList, ih]
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
            splitManySubtrees_toToksList, hfl, hlen]
      | lightProm o _ => cases o <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | tApp f ty =>
      cases f with
      | tLam b =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?,
            tySubstTermTop, toToks_tySubstTerm_all.1]
      | weakenBang sc fn =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc fn =>
          cases hasA <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | lightProm o _ => cases o <;> simp [toToks, contractHead0Toks, rawContractRoot0?]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | lightProm arg? b =>
      cases arg? with
      | none => simp [toToks, contractHead0Toks, rawContractRoot0?]
      | some s =>
          cases s with
          | lightProm o₀ b₀ =>
              cases o₀ with
              | none =>
                  simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
                    substTop_eq_substGen]
              | some s₀ =>
                  simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks,
                    substTop_eq_substGen]
          | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | paraProm args b =>
      simp only [toToks, List.cons_append, List.append_assoc, contractHead0Toks, rawContractRoot0?,
        splitManySubtrees_toToksList, splitSubtree_toToks]
      have hfp := findParaBoxToks_toToks b [] args
      simp only [List.map_nil] at hfp
      rw [hfp]
      cases rawFindParaBox? b [] args <;> simp
  | weakenBang s b =>
      cases s with
      | lightProm o₀ b₀ =>
          cases o₀ with
          | none => simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
          | some s₀ => simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | weakenBang sc s₁ => simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc s₁ =>
          simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks, shiftToks0_id]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | contractBang s b =>
      cases s with
      | lightProm o₀ b₀ =>
          cases o₀ with
          | none =>
              have hc := substPair_eq_substGen (.lightProm none b₀) (.lightProm none b₀) b
              cases hasB
              · simp [toToks, contractHead0Toks, rawContractRoot0?]
              · simp only [toToks, List.cons_append, List.append_assoc, contractHead0Toks,
                  rawContractRoot0?, splitSubtree_toToks, ↓reduceIte]
                simpa [toToks] using hc
          | some s₀ =>
              cases hasB <;> simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
              have hc := substContract1_eq_substGen (.lightProm (some (.var 0)) b₀)
                (.lightProm (some (.var 1)) b₀) b
              simpa [toToks] using hc
      | weakenBang sc s₁ => simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks]
      | contractBang sc s₁ =>
          simp [toToks, contractHead0Toks, rawContractRoot0?, splitSubtree_toToks, shiftToks_toToks]
      | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]
  | _ => simp [toToks, contractHead0Toks, rawContractRoot0?]

/-- Push child depth-`0`/`1` traversal flags (`true` = modal box body at depth `1`, `false` =
subterm at depth `0`) onto stack `stk` for the immediate preorder children of `tok`. -/
def pushDepth1Flags (tok : LLLTok) (stk : List Bool) : List Bool :=
  match tok with
  | .var _ | .unitVal => stk
  | .lam | .inl | .inr | .tLam | .tApp => false :: stk
  | .letUnit | .app | .pair | .letPair | .weakenBang | .contractBang => false :: false :: stk
  | .caseSum m => List.replicate (m + 3) false ++ stk
  | .lightProm0 => true :: stk
  | .lightProm1 => false :: true :: stk
  | .paraProm m => List.replicate m false ++ true :: stk

private theorem pushDepth1Flags_caseSum (m : Nat) (stk : List Bool) :
    pushDepth1Flags (.caseSum m) stk =
      false :: (List.replicate m false ++ (false :: false :: stk)) := by
  dsimp only [pushDepth1Flags]
  induction m with
  | zero => rfl
  | succ k ih =>
      rw [show (k + 1) + 3 = (k + 3) + 1 from Nat.succ_add k 3, List.replicate_succ, List.cons_append, ih]
      rfl

/-- Single-step depth-`0` scan transition: `(skip, done, stk, revPref, rem)`. Modal box bodies
flagged `true` on `stk` are skipped atomically via `splitSubtree` + `skip` countdown. -/
def scanTok0Step (hasA hasB : Bool)
    (st : Nat × Bool × List Bool × List LLLTok × List LLLTok) :
    Nat × Bool × List Bool × List LLLTok × List LLLTok :=
  match st with
  | (skip + 1, done, stk, revPref, rem) => (skip, done, stk, revPref, rem)
  | (0, true, stk, revPref, rem) => (0, true, stk, revPref, rem)
  | (0, false, [], revPref, rem) => (0, true, [], revPref, rem)
  | (0, false, true :: stk', revPref, rem) =>
      let (box, suf) := splitSubtree rem
      (box.length - 1, false, stk', box.reverse ++ revPref, suf)
  | (0, false, false :: stk', revPref, rem) =>
      match contractHead0Toks hasA hasB rem with
      | some contracted => (0, true, [], revPref, contracted)
      | none =>
          match rem with
          | [] => (0, true, [], revPref, [])
          | tok :: rest => (0, false, pushDepth1Flags tok stk', tok :: revPref, rest)

private theorem scanTok0Step_skip (hasA hasB : Bool) (d : Bool) (stk : List Bool)
    (revPref rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate (scanTok0Step hasA hasB) n (n, d, stk, revPref, rem) =
      (0, d, stk, revPref, rem)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact scanTok0Step_skip hasA hasB d stk revPref rem n

private theorem scanTok0Step_done (hasA hasB : Bool) (stk : List Bool)
    (revPref rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate (scanTok0Step hasA hasB) n (0, true, stk, revPref, rem) =
      (0, true, stk, revPref, rem)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact scanTok0Step_done hasA hasB stk revPref rem n

/-- Single-step depth-`0` token reducer realizing `rawStep0 hasA hasB`. -/
def step0Toks (hasA hasB : Bool) (ts : List LLLTok) : List LLLTok :=
  let res := Nat.iterate (scanTok0Step hasA hasB) ts.length (0, false, [false], [], ts)
  res.2.2.2.1.reverse ++ res.2.2.2.2

private theorem toToks_len_pos (t : LLLTerm) : 1 ≤ (toToks t).length := by
  rw [toToks_length_all.1]
  exact termSize_pos t

private theorem rawFindStep0List_length {hasA hasB : Bool} :
    ∀ {xs xs' : List LLLTerm}, rawFindStep0List? hasA hasB xs = some xs' → xs'.length = xs.length
  | [], _, h => by simp [rawFindStep0List?] at h
  | x :: xs, ys, h => by
      rw [rawFindStep0List?] at h
      cases hx : rawFindStep0? hasA hasB x with
      | some x' =>
          rw [hx] at h
          change some (x' :: xs) = some ys at h
          cases h; rfl
      | none =>
          rw [hx] at h
          change (rawFindStep0List? hasA hasB xs).map (x :: ·) = some ys at h
          cases hxs : rawFindStep0List? hasA hasB xs with
          | none => simp [hxs] at h
          | some xs' =>
              simp only [hxs, Option.map_some, Option.some.injEq] at h
              subst h; simp [rawFindStep0List_length hxs]

/-- Mutual correctness of `scanTok0Step` matching `rawFindStep0?` / `rawFindStep0List?`. -/
theorem scanTok0Step_toToks_all (hasA hasB : Bool) :
    (∀ t : LLLTerm, ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, revPref, toToks t ++ suf)
      match rawFindStep0? hasA hasB t with
      | some t' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (0, false, stk, (toToks t).reverse ++ revPref, suf)) ∧
    (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks s).length
        (0, false, false :: stk, revPref, toToks s ++ suf)
      match rawFindStep0? hasA hasB s with
      | some s' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks s' ++ suf
      | none => res = (0, false, stk, (toToks s).reverse ++ revPref, suf)) ∧
    (∀ ts : List LLLTerm, ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToksList ts).length
        (0, false, List.replicate ts.length false ++ stk, revPref, toToksList ts ++ suf)
      match rawFindStep0List? hasA hasB ts with
      | some ts' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToksList ts' ++ suf
      | none => res = (0, false, stk, (toToksList ts).reverse ++ revPref, suf)) := by
  have hdone : ∀ {n : Nat} {st : Nat × Bool × List Bool × List LLLTok × List LLLTok},
      st.1 = 0 → st.2.1 = true → Nat.iterate (scanTok0Step hasA hasB) n st = st := by
    intro n st h1 h2
    rcases st with ⟨s, d, stk, rp, rm⟩
    simp only at h1 h2
    subst h1
    subst h2
    exact scanTok0Step_done hasA hasB stk rp rm n
  have hiter_add : ∀ a b st,
      Nat.iterate (scanTok0Step hasA hasB) (a + b) st =
        Nat.iterate (scanTok0Step hasA hasB) b (Nat.iterate (scanTok0Step hasA hasB) a st) := by
    intro a b st
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hskip_box : ∀ (b : LLLTerm) (stk : List Bool) (revPref suf : List LLLTok),
      Nat.iterate (scanTok0Step hasA hasB) (toToks b).length
        (0, false, true :: stk, revPref, toToks b ++ suf) =
      (0, false, stk, (toToks b).reverse ++ revPref, suf) := by
    intro b stk revPref suf
    have hpos : 1 ≤ (toToks b).length := toToks_len_pos b
    have hlen : (toToks b).length = ((toToks b).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hlen, Function.iterate_add_apply]
    have h1 : scanTok0Step hasA hasB (0, false, true :: stk, revPref, toToks b ++ suf) =
        ((toToks b).length - 1, false, stk, (toToks b).reverse ++ revPref, suf) := by
      simp [scanTok0Step, splitSubtree_toToks]
    change Nat.iterate (scanTok0Step hasA hasB) ((toToks b).length - 1)
      (scanTok0Step hasA hasB (0, false, true :: stk, revPref, toToks b ++ suf)) = _
    rw [h1]
    exact scanTok0Step_skip hasA hasB false stk ((toToks b).reverse ++ revPref) suf _
  have hscan_root : ∀ (t r : LLLTerm) (stk : List Bool) (revPref suf : List LLLTok),
      rawContractRoot0? hasA hasB t = some r →
      rawFindStep0? hasA hasB t = some r →
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, revPref, toToks t ++ suf)
      match rawFindStep0? hasA hasB t with
      | some t' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (0, false, stk, (toToks t).reverse ++ revPref, suf) := by
    intro t r stk revPref suf hr hfind
    have hpos : 1 ≤ (toToks t).length := toToks_len_pos t
    have hlen : (toToks t).length = ((toToks t).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    have hch : contractHead0Toks hasA hasB (toToks t ++ suf) = some (toToks r ++ suf) := by
      rw [contractHead0Toks_toToks, hr]
      rfl
    have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref, toToks t ++ suf) =
        (0, true, [], revPref, toToks r ++ suf) := by
      dsimp only [scanTok0Step]
      rw [hch]
    have hres : Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, revPref, toToks t ++ suf) =
        (0, true, [], revPref, toToks r ++ suf) := by
      rw [hlen, Function.iterate_add_apply, Function.iterate_one, h1]
      exact hdone rfl rfl
    rw [hfind]
    dsimp only
    rw [hres]
    simp [List.append_assoc]
  have hscan_un : ∀ (tok : LLLTok) (ctor : LLLTerm → LLLTerm) (c : LLLTerm)
      (stk : List Bool) (revPref suf : List LLLTok),
      (∀ stk' rp' sf',
        let res := Nat.iterate (scanTok0Step hasA hasB) (toToks c).length
          (0, false, false :: stk', rp', toToks c ++ sf')
        match rawFindStep0? hasA hasB c with
        | some c' => res.1 = 0 ∧ res.2.1 = true ∧
            res.2.2.2.1.reverse ++ res.2.2.2.2 = rp'.reverse ++ toToks c' ++ sf'
        | none => res = (0, false, stk', (toToks c).reverse ++ rp', sf')) →
      (∀ u, toToks (ctor u) = tok :: toToks u) →
      contractHead0Toks hasA hasB (tok :: toToks c ++ suf) = none →
      rawFindStep0? hasA hasB (ctor c) = (rawFindStep0? hasA hasB c).map ctor →
      pushDepth1Flags tok stk = false :: stk →
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks (ctor c)).length
        (0, false, false :: stk, revPref, toToks (ctor c) ++ suf)
      match rawFindStep0? hasA hasB (ctor c) with
      | some t' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (0, false, stk, (toToks (ctor c)).reverse ++ revPref, suf) := by
    intro tok ctor c stk revPref suf ihc htoks hch hraw hstk
    dsimp only
    rw [htoks c, hraw, List.length_cons, Function.iterate_add_apply, Function.iterate_one]
    have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref, (tok :: toToks c) ++ suf) =
        (0, false, false :: stk, tok :: revPref, toToks c ++ suf) := by
      dsimp only [scanTok0Step]
      simp only [List.cons_append] at hch ⊢
      rw [hch, hstk]
    rw [h1]
    have hc := ihc stk (tok :: revPref) suf
    cases hfc : rawFindStep0? hasA hasB c with
    | some c' =>
        simp only [hfc] at hc
        simpa [htoks, List.append_assoc] using hc
    | none =>
        simp only [hfc] at hc
        rw [hc]
        simp [htoks, List.append_assoc]
  have hscan_bin : ∀ (tok : LLLTok) (ctor : LLLTerm → LLLTerm → LLLTerm) (a b : LLLTerm)
      (stk : List Bool) (revPref suf : List LLLTok),
      (∀ stk' rp' sf',
        let res := Nat.iterate (scanTok0Step hasA hasB) (toToks a).length
          (0, false, false :: stk', rp', toToks a ++ sf')
        match rawFindStep0? hasA hasB a with
        | some a' => res.1 = 0 ∧ res.2.1 = true ∧
            res.2.2.2.1.reverse ++ res.2.2.2.2 = rp'.reverse ++ toToks a' ++ sf'
        | none => res = (0, false, stk', (toToks a).reverse ++ rp', sf')) →
      (∀ stk' rp' sf',
        let res := Nat.iterate (scanTok0Step hasA hasB) (toToks b).length
          (0, false, false :: stk', rp', toToks b ++ sf')
        match rawFindStep0? hasA hasB b with
        | some b' => res.1 = 0 ∧ res.2.1 = true ∧
            res.2.2.2.1.reverse ++ res.2.2.2.2 = rp'.reverse ++ toToks b' ++ sf'
        | none => res = (0, false, stk', (toToks b).reverse ++ rp', sf')) →
      (∀ u v, toToks (ctor u v) = tok :: (toToks u ++ toToks v)) →
      contractHead0Toks hasA hasB (tok :: (toToks a ++ toToks b) ++ suf) = none →
      rawFindStep0? hasA hasB (ctor a b) =
        (match rawFindStep0? hasA hasB a with
         | some a' => some (ctor a' b)
         | none => (rawFindStep0? hasA hasB b).map (fun b' => ctor a b')) →
      pushDepth1Flags tok stk = false :: false :: stk →
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks (ctor a b)).length
        (0, false, false :: stk, revPref, toToks (ctor a b) ++ suf)
      match rawFindStep0? hasA hasB (ctor a b) with
      | some t' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (0, false, stk, (toToks (ctor a b)).reverse ++ revPref, suf) := by
    intro tok ctor a b stk revPref suf iha ihb htoks hch hraw hstk
    dsimp only
    rw [htoks a b, hraw, List.length_cons, List.length_append, Function.iterate_add_apply,
      Function.iterate_one]
    have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref,
          (tok :: (toToks a ++ toToks b)) ++ suf) =
        (0, false, false :: false :: stk, tok :: revPref, toToks a ++ (toToks b ++ suf)) := by
      dsimp only [scanTok0Step]
      simp only [List.cons_append, List.append_assoc] at hch ⊢
      rw [hch, hstk]
    rw [h1, hiter_add]
    have ha := iha (false :: stk) (tok :: revPref) (toToks b ++ suf)
    cases hfa : rawFindStep0? hasA hasB a with
    | some a' =>
        simp only [hfa] at ha
        rw [hdone ha.1 ha.2.1]
        simp only [true_and, ha.1, ha.2.1]
        rw [ha.2.2]
        simp [htoks, List.append_assoc]
    | none =>
        simp only [hfa] at ha
        rw [ha]
        have hb := ihb stk ((toToks a).reverse ++ tok :: revPref) suf
        cases hfb : rawFindStep0? hasA hasB b with
        | some b' =>
            simp only [hfb] at hb
            simpa [htoks, List.append_assoc] using hb
        | none =>
            simp only [hfb] at hb
            rw [hb]
            simp [htoks, List.append_assoc]
  refine lllTerm_inductWithList
    (P := fun t => ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks t).length
        (0, false, false :: stk, revPref, toToks t ++ suf)
      match rawFindStep0? hasA hasB t with
      | some t' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks t' ++ suf
      | none => res = (0, false, stk, (toToks t).reverse ++ revPref, suf))
    (Popt := fun o => ∀ s, o = some s → ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToks s).length
        (0, false, false :: stk, revPref, toToks s ++ suf)
      match rawFindStep0? hasA hasB s with
      | some s' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToks s' ++ suf
      | none => res = (0, false, stk, (toToks s).reverse ++ revPref, suf))
    (Plist := fun ts => ∀ stk revPref suf,
      let res := Nat.iterate (scanTok0Step hasA hasB) (toToksList ts).length
        (0, false, List.replicate ts.length false ++ stk, revPref, toToksList ts ++ suf)
      match rawFindStep0List? hasA hasB ts with
      | some ts' => res.1 = 0 ∧ res.2.1 = true ∧
          res.2.2.2.1.reverse ++ res.2.2.2.2 = revPref.reverse ++ toToksList ts' ++ suf
      | none => res = (0, false, stk, (toToksList ts).reverse ++ revPref, suf))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i stk revPref suf
    have hch : contractHead0Toks hasA hasB (.var i :: suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB (.var i) suf
    simp [toToks, rawFindStep0?, scanTok0Step, hch, pushDepth1Flags]
  · intro stk revPref suf
    have hch : contractHead0Toks hasA hasB (.unitVal :: suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB .unitVal suf
    simp [toToks, rawFindStep0?, scanTok0Step, hch, pushDepth1Flags]
  · intro s b ihs ihb stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.letUnit s b) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.letUnit :: (toToks s ++ toToks b) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using contractHead0Toks_toToks hasA hasB (.letUnit s b) suf
        exact hscan_bin .letUnit LLLTerm.letUnit s b stk revPref suf ihs ihb (fun _ _ => rfl)
          hch (by rw [rawFindStep0?, hr]; cases rawFindStep0? hasA hasB s <;> rfl) rfl
  · intro ty b ihb stk revPref suf
    have hch : contractHead0Toks hasA hasB (.lam :: toToks b ++ suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB (.lam ty b) suf
    exact hscan_un .lam (LLLTerm.lam ty) b stk revPref suf ihb (fun _ => rfl)
      hch (by rw [rawFindStep0?]) rfl
  · intro f a ihf iha stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.app f a) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.app :: (toToks f ++ toToks a) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using contractHead0Toks_toToks hasA hasB (.app f a) suf
        exact hscan_bin .app LLLTerm.app f a stk revPref suf ihf iha (fun _ _ => rfl)
          hch (by rw [rawFindStep0?, hr]; cases rawFindStep0? hasA hasB f <;> rfl) rfl
  · intro a b iha ihb stk revPref suf
    have hch : contractHead0Toks hasA hasB (.pair :: (toToks a ++ toToks b) ++ suf) = none := by
      simpa [toToks, List.append_assoc, rawContractRoot0?] using
        contractHead0Toks_toToks hasA hasB (.pair a b) suf
    exact hscan_bin .pair LLLTerm.pair a b stk revPref suf iha ihb (fun _ _ => rfl)
      hch (by rw [rawFindStep0?]; cases rawFindStep0? hasA hasB a <;> rfl) rfl
  · intro s b ihs ihb stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.letPair s b) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.letPair :: (toToks s ++ toToks b) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using contractHead0Toks_toToks hasA hasB (.letPair s b) suf
        exact hscan_bin .letPair LLLTerm.letPair s b stk revPref suf ihs ihb (fun _ _ => rfl)
          hch (by rw [rawFindStep0?, hr]; cases rawFindStep0? hasA hasB s <;> rfl) rfl
  · intro ty v ihv stk revPref suf
    have hch : contractHead0Toks hasA hasB (.inl :: toToks v ++ suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB (.inl ty v) suf
    exact hscan_un .inl (LLLTerm.inl ty) v stk revPref suf ihv (fun _ => rfl)
      hch (by rw [rawFindStep0?]) rfl
  · intro ty v ihv stk revPref suf
    have hch : contractHead0Toks hasA hasB (.inr :: toToks v ++ suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB (.inr ty v) suf
    exact hscan_un .inr (LLLTerm.inr ty) v stk revPref suf ihv (fun _ => rfl)
      hch (by rw [rawFindStep0?]) rfl
  · intro env s u₁ u₂ ihe ihs ih1 ih2 stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.caseSum env s u₁ u₂) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        dsimp only
        rw [toToks]
        simp only [List.length_cons, List.length_append]
        have hch : contractHead0Toks hasA hasB
            (.caseSum env.length :: (toToks s ++ toToksList env ++ toToks u₁ ++ toToks u₂) ++ suf) =
            none := by
          simpa [toToks, List.append_assoc, hr] using
            contractHead0Toks_toToks hasA hasB (.caseSum env s u₁ u₂) suf
        have hstk := pushDepth1Flags_caseSum env.length stk
        rw [Function.iterate_add_apply, Function.iterate_one]
        have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref,
            .caseSum env.length :: (toToks s ++ toToksList env ++ toToks u₁ ++ toToks u₂) ++ suf) =
            (0, false, false :: (List.replicate env.length false ++ (false :: false :: stk)),
              .caseSum env.length :: revPref,
              toToks s ++ (toToksList env ++ (toToks u₁ ++ (toToks u₂ ++ suf)))) := by
          dsimp only [scanTok0Step]
          rw [hch]
          rw [List.cons_append]
          dsimp only
          rw [hstk]
          simp [List.append_assoc]
        rw [h1]
        simp only [Nat.add_assoc]
        rw [hiter_add ((toToks s).length)]
        have hs := ihs (List.replicate env.length false ++ (false :: false :: stk))
          (.caseSum env.length :: revPref) (toToksList env ++ (toToks u₁ ++ (toToks u₂ ++ suf)))
        cases hfs : rawFindStep0? hasA hasB s with
        | some s' =>
            simp only [hfs] at hs
            rw [hdone hs.1 hs.2.1]
            have hor : rawFindStep0? hasA hasB (.caseSum env s u₁ u₂) =
                some (.caseSum env s' u₁ u₂) := by
              rw [rawFindStep0?, hr, hfs]
            simp only [hor, true_and, hs.1, hs.2.1]
            rw [hs.2.2]
            simp [toToks, List.append_assoc]
        | none =>
            simp only [hfs] at hs
            rw [hs, hiter_add ((toToksList env).length)]
            have he := ihe (false :: false :: stk)
              ((toToks s).reverse ++ .caseSum env.length :: revPref) (toToks u₁ ++ (toToks u₂ ++ suf))
            cases hfe : rawFindStep0List? hasA hasB env with
            | some env' =>
                simp only [hfe] at he
                rw [hdone he.1 he.2.1]
                have hor : rawFindStep0? hasA hasB (.caseSum env s u₁ u₂) =
                    some (.caseSum env' s u₁ u₂) := by
                  rw [rawFindStep0?, hr, hfs, hfe]
                simp only [hor, true_and, he.1, he.2.1]
                rw [he.2.2]
                simp [toToks, rawFindStep0List_length hfe, List.append_assoc]
            | none =>
                simp only [hfe] at he
                rw [he, hiter_add ((toToks u₁).length)]
                have h1p := ih1 (false :: stk)
                  ((toToksList env).reverse ++ ((toToks s).reverse ++ .caseSum env.length :: revPref))
                  (toToks u₂ ++ suf)
                cases hf1 : rawFindStep0? hasA hasB u₁ with
                | some u₁' =>
                    simp only [hf1] at h1p
                    rw [hdone h1p.1 h1p.2.1]
                    have hor : rawFindStep0? hasA hasB (.caseSum env s u₁ u₂) =
                        some (.caseSum env s u₁' u₂) := by
                      rw [rawFindStep0?, hr, hfs, hfe, hf1]; rfl
                    simp only [hor, true_and, h1p.1, h1p.2.1]
                    rw [h1p.2.2]
                    simp [toToks, List.append_assoc]
                | none =>
                    simp only [hf1] at h1p
                    rw [h1p]
                    have h2p := ih2 stk
                      ((toToks u₁).reverse ++ ((toToksList env).reverse ++
                        ((toToks s).reverse ++ .caseSum env.length :: revPref))) suf
                    cases hf2 : rawFindStep0? hasA hasB u₂ with
                    | some u₂' =>
                        simp only [hf2] at h2p
                        have hor : rawFindStep0? hasA hasB (.caseSum env s u₁ u₂) =
                            some (.caseSum env s u₁ u₂') := by
                          rw [rawFindStep0?, hr, hfs, hfe, hf1, hf2]; rfl
                        rw [hor]
                        simpa [toToks, List.append_assoc] using h2p
                    | none =>
                        simp only [hf2] at h2p
                        have hor : rawFindStep0? hasA hasB (.caseSum env s u₁ u₂) = none := by
                          rw [rawFindStep0?, hr, hfs, hfe, hf1, hf2]; rfl
                        rw [hor, h2p]
                        simp [toToks, List.append_assoc]
  · intro b ihb stk revPref suf
    have hch : contractHead0Toks hasA hasB (.tLam :: toToks b ++ suf) = none := by
      simpa [toToks, rawContractRoot0?] using contractHead0Toks_toToks hasA hasB (.tLam b) suf
    exact hscan_un .tLam LLLTerm.tLam b stk revPref suf ihb (fun _ => rfl)
      hch (by rw [rawFindStep0?]) rfl
  · intro f ty ihf stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.tApp f ty) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.tApp :: toToks f ++ suf) = none := by
          simpa [toToks, hr] using contractHead0Toks_toToks hasA hasB (.tApp f ty) suf
        exact hscan_un .tApp (fun u => LLLTerm.tApp u ty) f stk revPref suf ihf (fun _ => rfl)
          hch (by rw [rawFindStep0?, hr]) rfl
  · intro arg? b iha _ stk revPref suf
    cases arg? with
    | none =>
        dsimp only
        rw [toToks, List.length_cons, rawFindStep0?, Function.iterate_add_apply]
        have hch : contractHead0Toks hasA hasB (.lightProm0 :: toToks b ++ suf) = none := by
          simpa [toToks, rawContractRoot0?] using
            contractHead0Toks_toToks hasA hasB (.lightProm none b) suf
        change Nat.iterate (scanTok0Step hasA hasB) (toToks b).length
          (scanTok0Step hasA hasB (0, false, false :: stk, revPref,
            .lightProm0 :: toToks b ++ suf)) = _
        have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref,
            .lightProm0 :: toToks b ++ suf) =
            (0, false, true :: stk, .lightProm0 :: revPref, toToks b ++ suf) := by
          dsimp only [scanTok0Step]; rw [hch]; rfl
        rw [h1, hskip_box]; simp [toToks]
    | some s =>
        cases hr : rawContractRoot0? hasA hasB (.lightProm (some s) b) with
        | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
        | none =>
            dsimp only
            rw [toToks]
            simp only [List.length_cons, List.length_append]
            rw [rawFindStep0?, hr]
            have hch : contractHead0Toks hasA hasB
                (.lightProm1 :: (toToks s ++ toToks b) ++ suf) = none := by
              simpa [toToks, List.append_assoc, hr] using
                contractHead0Toks_toToks hasA hasB (.lightProm (some s) b) suf
            rw [Function.iterate_add_apply, Function.iterate_one]
            have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref,
                .lightProm1 :: (toToks s ++ toToks b) ++ suf) =
                (0, false, false :: true :: stk, .lightProm1 :: revPref,
                  toToks s ++ (toToks b ++ suf)) := by
              dsimp only [scanTok0Step]; rw [hch]; simp [pushDepth1Flags, List.append_assoc]
            rw [h1, hiter_add]
            have hs := iha s rfl (true :: stk) (.lightProm1 :: revPref) (toToks b ++ suf)
            cases hfs : rawFindStep0? hasA hasB s with
            | some s' =>
                simp only [hfs] at hs
                rw [hdone hs.1 hs.2.1]
                simp only [Option.map_some, true_and, hs.1, hs.2.1]
                rw [hs.2.2]
                simp [toToks, List.append_assoc]
            | none =>
                simp only [hfs] at hs
                rw [hs, hskip_box]
                simp [toToks, List.append_assoc]
  · intro args b iha _ stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.paraProm args b) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        dsimp only
        rw [toToks]
        simp only [List.length_cons, List.length_append]
        rw [rawFindStep0?, hr]
        have hch : contractHead0Toks hasA hasB
            (.paraProm args.length :: (toToksList args ++ toToks b) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using
            contractHead0Toks_toToks hasA hasB (.paraProm args b) suf
        rw [Function.iterate_add_apply, Function.iterate_one]
        have h1 : scanTok0Step hasA hasB (0, false, false :: stk, revPref,
            .paraProm args.length :: (toToksList args ++ toToks b) ++ suf) =
            (0, false, List.replicate args.length false ++ true :: stk,
              .paraProm args.length :: revPref, toToksList args ++ (toToks b ++ suf)) := by
          dsimp only [scanTok0Step]; rw [hch]; simp [pushDepth1Flags, List.append_assoc]
        rw [h1, hiter_add]
        have ha := iha (true :: stk) (.paraProm args.length :: revPref) (toToks b ++ suf)
        cases hfa : rawFindStep0List? hasA hasB args with
        | some args' =>
            simp only [hfa] at ha
            rw [hdone ha.1 ha.2.1]
            simp only [Option.map_some, true_and, ha.1, ha.2.1]
            rw [ha.2.2]
            simp [toToks, rawFindStep0List_length hfa, List.append_assoc]
        | none =>
            simp only [hfa] at ha
            rw [ha, hskip_box]
            simp [toToks, List.append_assoc]
  · intro s b ihs ihb stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.weakenBang s b) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.weakenBang :: (toToks s ++ toToks b) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using
            contractHead0Toks_toToks hasA hasB (.weakenBang s b) suf
        exact hscan_bin .weakenBang LLLTerm.weakenBang s b stk revPref suf ihs ihb (fun _ _ => rfl)
          hch (by rw [rawFindStep0?, hr]; cases rawFindStep0? hasA hasB s <;> rfl) rfl
  · intro s b ihs ihb stk revPref suf
    cases hr : rawContractRoot0? hasA hasB (.contractBang s b) with
    | some r => exact hscan_root _ r stk revPref suf hr (by rw [rawFindStep0?, hr])
    | none =>
        have hch : contractHead0Toks hasA hasB (.contractBang :: (toToks s ++ toToks b) ++ suf) = none := by
          simpa [toToks, List.append_assoc, hr] using
            contractHead0Toks_toToks hasA hasB (.contractBang s b) suf
        exact hscan_bin .contractBang LLLTerm.contractBang s b stk revPref suf ihs ihb (fun _ _ => rfl)
          hch (by rw [rawFindStep0?, hr]; cases rawFindStep0? hasA hasB s <;> rfl) rfl
  · intro s hs; cases hs
  · intro t iht s he; cases he; exact iht
  · intro stk revPref suf; simp [toToksList, rawFindStep0List?]
  · intro t ts iht ihts stk revPref suf
    dsimp only
    rw [toToksList, List.length_append, hiter_add]
    simp only [List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc]
    have ht := iht (List.replicate ts.length false ++ stk) revPref (toToksList ts ++ suf)
    cases hft : rawFindStep0? hasA hasB t with
    | some t' =>
        simp only [hft] at ht
        rw [hdone ht.1 ht.2.1]
        have hor : rawFindStep0List? hasA hasB (t :: ts) = some (t' :: ts) := by
          rw [rawFindStep0List?, hft]; rfl
        simp only [hor, true_and, ht.1, ht.2.1]
        rw [ht.2.2]
        simp [toToksList, List.append_assoc]
    | none =>
        simp only [hft] at ht
        rw [ht]
        have hts := ihts stk ((toToks t).reverse ++ revPref) suf
        cases hfts : rawFindStep0List? hasA hasB ts with
        | some ts' =>
            simp only [hfts] at hts
            have hor : rawFindStep0List? hasA hasB (t :: ts) = some (t :: ts') := by
              rw [rawFindStep0List?, hft, hfts]; rfl
            rw [hor]
            simpa [toToksList, List.append_assoc] using hts
        | none =>
            simp only [hfts] at hts
            have hor : rawFindStep0List? hasA hasB (t :: ts) = none := by
              rw [rawFindStep0List?, hft, hfts]; rfl
            rw [hor, hts]
            simp [toToksList, List.append_assoc]

/-- `step0Toks` simulates `rawStep0` on serialized token streams. -/
theorem step0Toks_toToks (hasA hasB : Bool) (t : LLLTerm) :
    step0Toks hasA hasB (toToks t) = toToks (rawStep0 hasA hasB t) := by
  unfold step0Toks rawStep0
  have h := (scanTok0Step_toToks_all hasA hasB).1 t [] [] []
  simp only [List.append_nil] at h
  cases hf : rawFindStep0? hasA hasB t with
  | some t' =>
      simp only [hf] at h
      simpa [Option.getD_some, List.reverse_nil] using h.2.2
  | none =>
      simp only [hf] at h
      simp [h, Option.getD_none]

/-- Single-step depth-`1` modal-box transformation transition: `(skip, stk, revPref, rem)`. -/
def mapDepth1Step (fTok : List LLLTok → List LLLTok)
    (st : Nat × List Bool × List LLLTok × List LLLTok) :
    Nat × List Bool × List LLLTok × List LLLTok :=
  match st with
  | (skip + 1, stk, revPref, rem) => (skip, stk, revPref, rem)
  | (0, [], revPref, rem) => (0, [], revPref, rem)
  | (0, true :: stk', revPref, rem) =>
      let (box, suf) := splitSubtree rem
      let box' := fTok box
      (box.length - 1, stk', box'.reverse ++ revPref, suf)
  | (0, false :: stk', revPref, rem) =>
      match rem with
      | [] => (0, [], revPref, [])
      | tok :: rest => (0, pushDepth1Flags tok stk', tok :: revPref, rest)

private theorem mapDepth1Step_skip (fTok : List LLLTok → List LLLTok) (stk : List Bool)
    (revPref rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate (mapDepth1Step fTok) n (n, stk, revPref, rem) = (0, stk, revPref, rem)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact mapDepth1Step_skip fTok stk revPref rem n

/-- Apply `fTok` to every depth-`1` box body (`lightProm _ b`, `paraProm _ b`) in a preorder
token stream. -/
def mapDepth1BoxesToks (fTok : List LLLTok → List LLLTok) (ts : List LLLTok) : List LLLTok :=
  let res := Nat.iterate (mapDepth1Step fTok) ts.length (0, [false], [], ts)
  res.2.2.1.reverse

/-- `mapDepth1BoxesToks` realizes `mapDepth1Boxes` whenever `fTok` realizes `f`. -/
theorem mapDepth1BoxesToks_toToks (fTok : List LLLTok → List LLLTok) (f : LLLTerm → LLLTerm)
    (hf : ∀ b, fTok (toToks b) = toToks (f b)) :
    ∀ t : LLLTerm, mapDepth1BoxesToks fTok (toToks t) = toToks (mapDepth1Boxes f t) := by
  have hiter_add : ∀ a b st,
      Nat.iterate (mapDepth1Step fTok) (a + b) st =
        Nat.iterate (mapDepth1Step fTok) b (Nat.iterate (mapDepth1Step fTok) a st) := by
    intro a b st
    rw [Nat.add_comm a b, Function.iterate_add_apply]
  have hbox : ∀ (b : LLLTerm) (stk : List Bool) (revPref suf : List LLLTok),
      Nat.iterate (mapDepth1Step fTok) (toToks b).length
        (0, true :: stk, revPref, toToks b ++ suf) =
      (0, stk, (toToks (f b)).reverse ++ revPref, suf) := by
    intro b stk revPref suf
    have hpos : 1 ≤ (toToks b).length := toToks_len_pos b
    have hlen : (toToks b).length = ((toToks b).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
    rw [hlen, Function.iterate_add_apply]
    change Nat.iterate (mapDepth1Step fTok) ((toToks b).length - 1)
      (mapDepth1Step fTok (0, true :: stk, revPref, toToks b ++ suf)) = _
    have h1 : mapDepth1Step fTok (0, true :: stk, revPref, toToks b ++ suf) =
        ((toToks b).length - 1, stk, (toToks (f b)).reverse ++ revPref, suf) := by
      simp [mapDepth1Step, splitSubtree_toToks, hf b]
    rw [h1]
    exact mapDepth1Step_skip fTok stk ((toToks (f b)).reverse ++ revPref) suf _
  have hmap_un : ∀ (tok : LLLTok) (ctor : LLLTerm → LLLTerm) (c : LLLTerm)
      (stk : List Bool) (revPref suf : List LLLTok),
      (∀ stk' rp' sf',
        Nat.iterate (mapDepth1Step fTok) (toToks c).length
          (0, false :: stk', rp', toToks c ++ sf') =
        (0, stk', (toToks (mapDepth1Boxes f c)).reverse ++ rp', sf')) →
      toToks (ctor c) = tok :: toToks c →
      toToks (mapDepth1Boxes f (ctor c)) = tok :: toToks (mapDepth1Boxes f c) →
      pushDepth1Flags tok stk = false :: stk →
      Nat.iterate (mapDepth1Step fTok) (toToks (ctor c)).length
        (0, false :: stk, revPref, toToks (ctor c) ++ suf) =
      (0, stk, (toToks (mapDepth1Boxes f (ctor c))).reverse ++ revPref, suf) := by
    intro tok ctor c stk revPref suf ihc h1 h2 hstk
    rw [h1, h2, List.length_cons, Function.iterate_add_apply, Function.iterate_one]
    have hs1 : mapDepth1Step fTok (0, false :: stk, revPref, (tok :: toToks c) ++ suf) =
        (0, pushDepth1Flags tok stk, tok :: revPref, toToks c ++ suf) := by
      simp [mapDepth1Step]
    rw [hs1, hstk, ihc stk (tok :: revPref) suf]
    simp [List.append_assoc]
  have hmap_bin : ∀ (tok : LLLTok) (ctor : LLLTerm → LLLTerm → LLLTerm) (a b : LLLTerm)
      (stk : List Bool) (revPref suf : List LLLTok),
      (∀ stk' rp' sf',
        Nat.iterate (mapDepth1Step fTok) (toToks a).length
          (0, false :: stk', rp', toToks a ++ sf') =
        (0, stk', (toToks (mapDepth1Boxes f a)).reverse ++ rp', sf')) →
      (∀ stk' rp' sf',
        Nat.iterate (mapDepth1Step fTok) (toToks b).length
          (0, false :: stk', rp', toToks b ++ sf') =
        (0, stk', (toToks (mapDepth1Boxes f b)).reverse ++ rp', sf')) →
      toToks (ctor a b) = tok :: (toToks a ++ toToks b) →
      toToks (mapDepth1Boxes f (ctor a b)) =
        tok :: (toToks (mapDepth1Boxes f a) ++ toToks (mapDepth1Boxes f b)) →
      pushDepth1Flags tok stk = false :: false :: stk →
      Nat.iterate (mapDepth1Step fTok) (toToks (ctor a b)).length
        (0, false :: stk, revPref, toToks (ctor a b) ++ suf) =
      (0, stk, (toToks (mapDepth1Boxes f (ctor a b))).reverse ++ revPref, suf) := by
    intro tok ctor a b stk revPref suf iha ihb h1 h2 hstk
    rw [h1, h2, List.length_cons, List.length_append, Function.iterate_add_apply, Function.iterate_one]
    have hs1 : mapDepth1Step fTok (0, false :: stk, revPref, (tok :: (toToks a ++ toToks b)) ++ suf) =
        (0, pushDepth1Flags tok stk, tok :: revPref, toToks a ++ (toToks b ++ suf)) := by
      simp [mapDepth1Step, List.append_assoc]
    rw [hs1, hstk, hiter_add, iha (false :: stk) (tok :: revPref) (toToks b ++ suf),
      ihb stk ((toToks (mapDepth1Boxes f a)).reverse ++ tok :: revPref) suf]
    simp [List.append_assoc]
  have hall : (∀ t : LLLTerm, ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToks t).length
          (0, false :: stk, revPref, toToks t ++ suf) =
        (0, stk, (toToks (mapDepth1Boxes f t)).reverse ++ revPref, suf)) ∧
      (∀ o : Option LLLTerm, ∀ s, o = some s → ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToks s).length
          (0, false :: stk, revPref, toToks s ++ suf) =
        (0, stk, (toToks (mapDepth1Boxes f s)).reverse ++ revPref, suf)) ∧
      (∀ ts : List LLLTerm, ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToksList ts).length
          (0, List.replicate ts.length false ++ stk, revPref, toToksList ts ++ suf) =
        (0, stk, (toToksList (mapDepth1BoxesList f ts)).reverse ++ revPref, suf)) := by
    refine lllTerm_inductWithList
      (P := fun t => ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToks t).length
          (0, false :: stk, revPref, toToks t ++ suf) =
        (0, stk, (toToks (mapDepth1Boxes f t)).reverse ++ revPref, suf))
      (Popt := fun o => ∀ s, o = some s → ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToks s).length
          (0, false :: stk, revPref, toToks s ++ suf) =
        (0, stk, (toToks (mapDepth1Boxes f s)).reverse ++ revPref, suf))
      (Plist := fun ts => ∀ stk revPref suf,
        Nat.iterate (mapDepth1Step fTok) (toToksList ts).length
          (0, List.replicate ts.length false ++ stk, revPref, toToksList ts ++ suf) =
        (0, stk, (toToksList (mapDepth1BoxesList f ts)).reverse ++ revPref, suf))
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro i stk revPref suf; simp [toToks, mapDepth1Boxes, mapDepth1Step, pushDepth1Flags]
    · intro stk revPref suf; simp [toToks, mapDepth1Boxes, mapDepth1Step, pushDepth1Flags]
    · exact fun s b ihs ihb stk rp sf =>
        hmap_bin .letUnit LLLTerm.letUnit s b stk rp sf ihs ihb rfl rfl rfl
    · exact fun ty b ihb stk rp sf =>
        hmap_un .lam (LLLTerm.lam ty) b stk rp sf ihb rfl rfl rfl
    · exact fun g a ihg iha stk rp sf =>
        hmap_bin .app LLLTerm.app g a stk rp sf ihg iha rfl rfl rfl
    · exact fun a b iha ihb stk rp sf =>
        hmap_bin .pair LLLTerm.pair a b stk rp sf iha ihb rfl rfl rfl
    · exact fun s b ihs ihb stk rp sf =>
        hmap_bin .letPair LLLTerm.letPair s b stk rp sf ihs ihb rfl rfl rfl
    · exact fun ty v ihv stk rp sf =>
        hmap_un .inl (LLLTerm.inl ty) v stk rp sf ihv rfl rfl rfl
    · exact fun ty v ihv stk rp sf =>
        hmap_un .inr (LLLTerm.inr ty) v stk rp sf ihv rfl rfl rfl
    · intro env s u₁ u₂ ihe ihs ih1 ih2 stk revPref suf
      rw [toToks, List.length_cons, Function.iterate_add_apply, Function.iterate_one]
      have hstk := pushDepth1Flags_caseSum env.length stk
      have h1 : mapDepth1Step fTok (0, false :: stk, revPref,
            .caseSum env.length :: (toToks s ++ toToksList env ++ toToks u₁ ++ toToks u₂) ++ suf) =
          (0, false :: (List.replicate env.length false ++ (false :: false :: stk)),
            .caseSum env.length :: revPref,
            toToks s ++ (toToksList env ++ (toToks u₁ ++ (toToks u₂ ++ suf)))) := by
        simp [mapDepth1Step, hstk, List.append_assoc]
      rw [h1]
      simp only [List.length_append, Nat.add_assoc]
      rw [hiter_add ((toToks s).length),
        ihs (List.replicate env.length false ++ (false :: false :: stk))
          (.caseSum env.length :: revPref) (toToksList env ++ (toToks u₁ ++ (toToks u₂ ++ suf))),
        hiter_add ((toToksList env).length),
        ihe (false :: false :: stk)
          ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: revPref)
          (toToks u₁ ++ (toToks u₂ ++ suf)),
        hiter_add ((toToks u₁).length),
        ih1 (false :: stk)
          ((toToksList (mapDepth1BoxesList f env)).reverse ++
            ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: revPref))
          (toToks u₂ ++ suf),
        ih2 stk
          ((toToks (mapDepth1Boxes f u₁)).reverse ++
            ((toToksList (mapDepth1BoxesList f env)).reverse ++
            ((toToks (mapDepth1Boxes f s)).reverse ++ .caseSum env.length :: revPref))) suf]
      have hlen_e : (mapDepth1BoxesList f env).length = env.length := by
        clear * -; induction env with | nil => rfl | cons _ _ ih => simp [mapDepth1BoxesList, ih]
      simp [mapDepth1Boxes, toToks, hlen_e, List.append_assoc]
    · exact fun b ihb stk rp sf =>
        hmap_un .tLam LLLTerm.tLam b stk rp sf ihb rfl rfl rfl
    · exact fun g ty ihg stk rp sf =>
        hmap_un .tApp (fun u => LLLTerm.tApp u ty) g stk rp sf ihg rfl rfl rfl
    · intro arg? b iha _ stk revPref suf
      cases arg? with
      | none =>
          rw [toToks, List.length_cons, Function.iterate_add_apply, Function.iterate_one]
          change Nat.iterate (mapDepth1Step fTok) (toToks b).length
            (0, true :: stk, .lightProm0 :: revPref, toToks b ++ suf) = _
          rw [hbox]
          simp [mapDepth1Boxes, mapDepth1BoxesOpt, toToks, List.append_assoc]
      | some s =>
          rw [toToks, List.length_cons, List.length_append, Function.iterate_add_apply, Function.iterate_one]
          have h1 : mapDepth1Step fTok (0, false :: stk, revPref,
                .lightProm1 :: (toToks s ++ toToks b) ++ suf) =
              (0, false :: true :: stk, .lightProm1 :: revPref, toToks s ++ (toToks b ++ suf)) := by
            simp [mapDepth1Step, pushDepth1Flags, List.append_assoc]
          rw [h1, hiter_add, iha s rfl (true :: stk) (.lightProm1 :: revPref) (toToks b ++ suf), hbox]
          simp [mapDepth1Boxes, mapDepth1BoxesOpt, toToks, List.append_assoc]
    · intro args b iha _ stk revPref suf
      rw [toToks, List.length_cons, List.length_append, Function.iterate_add_apply, Function.iterate_one]
      have h1 : mapDepth1Step fTok (0, false :: stk, revPref,
            .paraProm args.length :: (toToksList args ++ toToks b) ++ suf) =
          (0, List.replicate args.length false ++ true :: stk, .paraProm args.length :: revPref,
            toToksList args ++ (toToks b ++ suf)) := by
        simp [mapDepth1Step, pushDepth1Flags, List.append_assoc]
      rw [h1, hiter_add, iha (true :: stk) (.paraProm args.length :: revPref) (toToks b ++ suf), hbox]
      have hlen_a : (mapDepth1BoxesList f args).length = args.length := by
        clear * -; induction args with | nil => rfl | cons _ _ ih => simp [mapDepth1BoxesList, ih]
      simp [mapDepth1Boxes, toToks, hlen_a, List.append_assoc]
    · exact fun s b ihs ihb stk rp sf =>
        hmap_bin .weakenBang LLLTerm.weakenBang s b stk rp sf ihs ihb rfl rfl rfl
    · exact fun s b ihs ihb stk rp sf =>
        hmap_bin .contractBang LLLTerm.contractBang s b stk rp sf ihs ihb rfl rfl rfl
    · intro s hs; cases hs
    · intro t iht s he; cases he; exact iht
    · intro stk revPref suf; simp [toToksList, mapDepth1BoxesList]
    · intro t ts iht ihts stk revPref suf
      rw [toToksList, List.length_append, hiter_add]
      simp only [List.length_cons, List.replicate_succ, List.cons_append, List.append_assoc]
      rw [iht (List.replicate ts.length false ++ stk) revPref (toToksList ts ++ suf),
        ihts stk ((toToks (mapDepth1Boxes f t)).reverse ++ revPref) suf]
      simp [mapDepth1BoxesList, toToksList, List.append_assoc]
  intro t
  unfold mapDepth1BoxesToks
  have h := hall.1 t [] [] []
  simp only [List.append_nil] at h
  rw [h]
  simp

/-- Token-level iterative `Phase 0a` followed by `Phase 0b` depth-`0` normalizer. -/
def normDepth0Toks (gas : Nat) (ts : List LLLTok) : List LLLTok :=
  Nat.iterate (step0Toks false true) gas (Nat.iterate (step0Toks true false) gas ts)

/-- `normDepth0Toks` simulates `normDepth0Of` on serialized token streams. -/
theorem normDepth0Toks_toToks (gas : Nat) (t : LLLTerm) :
    normDepth0Toks gas (toToks t) = toToks (normDepth0Of gas t) := by
  have hiter : ∀ hasA hasB n u,
      Nat.iterate (step0Toks hasA hasB) n (toToks u) = toToks (Nat.iterate (rawStep0 hasA hasB) n u) := by
    intro hasA hasB n u
    induction n generalizing u with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply, Function.iterate_succ_apply, step0Toks_toToks, ih]
  unfold normDepth0Toks normDepth0Of
  rw [hiter true false gas t, hiter false true gas]

/-- Stratified token-level normalizer at box depth `d` with phase step budget `gas`. -/
def normAtDepthToks (gas : Nat) : Nat → List LLLTok → List LLLTok
  | 0, ts => normDepth0Toks gas ts
  | d + 1, ts => mapDepth1BoxesToks (normAtDepthToks gas d) (normDepth0Toks gas ts)

/-- `normAtDepthToks` simulates `normAtDepthOf` on serialized token streams. -/
theorem normAtDepthToks_toToks (gas : Nat) :
    ∀ (d : Nat) (t : LLLTerm), normAtDepthToks gas d (toToks t) = toToks (normAtDepthOf gas d t)
  | 0, t => normDepth0Toks_toToks gas t
  | d + 1, t => by
      unfold normAtDepthToks normAtDepthOf
      rw [normDepth0Toks_toToks,
        mapDepth1BoxesToks_toToks (normAtDepthToks gas d) (normAtDepthOf gas d)
          (normAtDepthToks_toToks gas d)]

/-- Single-step preorder token decoder transition: `(skip, done, inBody, tags, revOut, rem)`. -/
def decodeTokStep
    (st : Nat × Bool × Bool × List (Option Bool) × LLLWord × List LLLTok) :
    Nat × Bool × Bool × List (Option Bool) × LLLWord × List LLLTok :=
  match st with
  | (skip + 1, done, inBody, tags, revOut, rem) => (skip, done, inBody, tags, revOut, rem)
  | (0, true, inBody, tags, revOut, rem) => (0, true, inBody, tags, revOut, rem)
  | (0, false, false, tags, revOut, .weakenBang :: rest) =>
      let (sc, b) := splitSubtree rest
      (sc.length, false, false, tags, revOut, b)
  | (0, false, false, tags, revOut, .contractBang :: .var i :: rest) =>
      let tg := (tags[i]?).join
      (1, false, false, tg :: tg :: tags, revOut, rest)
  | (0, false, false, tags, revOut, .lam :: rest) =>
      (0, false, true, some true :: tags, revOut, rest)
  | (0, false, true, tags, revOut, .app :: .var i :: rest) =>
      match (tags[i]?).join with
      | some b => (1, false, true, tags, b :: revOut, rest)
      | none => (0, true, true, tags, revOut, [])
  | (0, false, true, tags, revOut, .lam :: rest) =>
      (0, false, true, none :: tags, revOut, rest)
  | (0, false, true, tags, revOut, .weakenBang :: rest) =>
      let (sc, b) := splitSubtree rest
      (sc.length, false, true, tags, revOut, b)
  | (0, false, true, tags, revOut, .contractBang :: .var i :: rest) =>
      let tg := (tags[i]?).join
      (1, false, true, tg :: tg :: tags, revOut, rest)
  | (0, false, true, tags, revOut, .paraProm m :: rest) =>
      let (args, b) := splitManySubtrees m rest
      let tags' := args.map fun a => match a with | [.var j] => (tags[j]?).join | _ => none
      (args.flatten.length, false, true, tags', revOut, b)
  | (0, false, inBody, tags, revOut, _) => (0, true, inBody, tags, revOut, [])

private theorem decodeTokStep_skip (d inBody : Bool) (tags : List (Option Bool))
    (revOut : LLLWord) (rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate decodeTokStep n (n, d, inBody, tags, revOut, rem) =
      (0, d, inBody, tags, revOut, rem)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact decodeTokStep_skip d inBody tags revOut rem n

private theorem decodeTokStep_done (inBody : Bool) (tags : List (Option Bool))
    (revOut : LLLWord) (rem : List LLLTok) :
    ∀ n : Nat, Nat.iterate decodeTokStep n (0, true, inBody, tags, revOut, rem) =
      (0, true, inBody, tags, revOut, rem)
  | 0 => rfl
  | n + 1 => by
      rw [Function.iterate_succ_apply]
      exact decodeTokStep_done inBody tags revOut rem n

/-- Token-level word decoder realizing `decodeWordLLL` on serialized normal forms. -/
def decodeWordToks (ts : List LLLTok) : LLLWord :=
  match ts with
  | .tLam :: .lam :: rem =>
      let res := Nat.iterate decodeTokStep rem.length (0, false, false, [some false], [], rem)
      res.2.2.2.2.1.reverse
  | _ => []

private def isBodyStepTerm : LLLTerm → Bool
  | .var _ | .lam _ _ | .weakenBang _ _ | .paraProm _ _ => true
  | .app (.var _) _ | .contractBang (.var _) _ => true
  | _ => false

private theorem decodeWordBody_of_not_step (tags : List (Option Bool)) :
    ∀ u : LLLTerm, isBodyStepTerm u = false → decodeWordBody tags u = []
  | .app f _, h => by
      cases f with
      | var _ => simp [isBodyStepTerm] at h
      | _ => rfl
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isBodyStepTerm] at h
      | _ => rfl
  | .unitVal, _ | .letUnit _ _, _ | .pair _ _, _ | .letPair _ _, _
  | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .lightProm _ _, _ => rfl

private theorem decodeTokStep_body_halt_step (tags : List (Option Bool)) (revOut : LLLWord) :
    ∀ u : LLLTerm, isBodyStepTerm u = false →
      decodeTokStep (0, false, true, tags, revOut, toToks u) = (0, true, true, tags, revOut, [])
  | .app f _, h => by
      cases f with
      | var _ => simp [isBodyStepTerm] at h
      | lightProm o _ => cases o <;> rfl
      | _ => rfl
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isBodyStepTerm] at h
      | lightProm o _ => cases o <;> rfl
      | _ => rfl
  | .lightProm o _, _ => by cases o <;> rfl
  | .unitVal, _ | .letUnit _ _, _ | .pair _ _, _ | .letPair _ _, _
  | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ => rfl

private theorem decodeTokStep_body_halt {u : LLLTerm} (hu : isBodyStepTerm u = false)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    (Nat.iterate decodeTokStep (toToks u).length (0, false, true, tags, revOut, toToks u)).2.2.2.2.1 =
      (decodeWordBody tags u).reverse ++ revOut := by
  have hpos : 1 ≤ (toToks u).length := toToks_len_pos u
  have hlen : (toToks u).length = ((toToks u).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [hlen, Function.iterate_add_apply]
  change (Nat.iterate decodeTokStep ((toToks u).length - 1)
    (decodeTokStep (0, false, true, tags, revOut, toToks u))).2.2.2.2.1 = _
  rw [decodeTokStep_body_halt_step tags revOut u hu, decodeTokStep_done,
    decodeWordBody_of_not_step tags u hu]
  rfl

private theorem decodeTokStep_body_toToks :
    ∀ (u : LLLTerm) (tags : List (Option Bool)) (revOut : LLLWord),
      (Nat.iterate decodeTokStep (toToks u).length (0, false, true, tags, revOut, toToks u)).2.2.2.2.1 =
        (decodeWordBody tags u).reverse ++ revOut
  | .var i, tags, revOut => by
      simp [toToks, decodeWordBody, decodeTokStep]
  | .app f rest, tags, revOut => by
      cases f with
      | var i =>
          simp only [toToks, List.cons_append, List.length_cons, decodeWordBody]
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
          cases htg : (tags[i]?).join with
          | none =>
              simp only [htg]
              have h1 : decodeTokStep (0, false, true, tags, revOut, .app :: .var i :: toToks rest) =
                  (0, true, true, tags, revOut, []) := by
                simp [decodeTokStep, htg]
              change (Nat.iterate decodeTokStep (toToks rest).length (decodeTokStep (decodeTokStep
                (0, false, true, tags, revOut, .app :: .var i :: toToks rest)))).2.2.2.2.1 = _
              rw [h1]
              have h2 : decodeTokStep (0, true, true, tags, revOut, []) = (0, true, true, tags, revOut, []) := rfl
              rw [h2, decodeTokStep_done]
              simp
          | some b =>
              simp only [htg]
              have h1 : decodeTokStep (0, false, true, tags, revOut, .app :: .var i :: toToks rest) =
                  (1, false, true, tags, b :: revOut, toToks rest) := by
                simp [decodeTokStep, htg]
              change (Nat.iterate decodeTokStep (toToks rest).length (decodeTokStep (decodeTokStep
                (0, false, true, tags, revOut, .app :: .var i :: toToks rest)))).2.2.2.2.1 = _
              rw [h1]
              have h2 : decodeTokStep (1, false, true, tags, b :: revOut, toToks rest) =
                  (0, false, true, tags, b :: revOut, toToks rest) := rfl
              rw [h2, decodeTokStep_body_toToks rest tags (b :: revOut)]
              simp [List.append_assoc]
      | _ => exact decodeTokStep_body_halt rfl tags revOut
  | .lam _ b, tags, revOut => by
      simp only [toToks, List.length_cons, decodeWordBody]
      rw [Function.iterate_add_apply]
      change (Nat.iterate decodeTokStep (toToks b).length
        (decodeTokStep (0, false, true, tags, revOut, .lam :: toToks b))).2.2.2.2.1 = _
      have h1 : decodeTokStep (0, false, true, tags, revOut, .lam :: toToks b) =
          (0, false, true, none :: tags, revOut, toToks b) := rfl
      rw [h1]
      exact decodeTokStep_body_toToks b (none :: tags) revOut
  | .weakenBang s b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordBody]
      rw [Function.iterate_add_apply, Nat.add_comm (toToks s).length, Function.iterate_add_apply]
      change (Nat.iterate decodeTokStep (toToks b).length (Nat.iterate decodeTokStep (toToks s).length
        (decodeTokStep (0, false, true, tags, revOut, .weakenBang :: (toToks s ++ toToks b))))).2.2.2.2.1 = _
      have h1 : decodeTokStep (0, false, true, tags, revOut, .weakenBang :: (toToks s ++ toToks b)) =
          ((toToks s).length, false, true, tags, revOut, toToks b) := by
        simp [decodeTokStep, splitSubtree_toToks]
      rw [h1, decodeTokStep_skip]
      exact decodeTokStep_body_toToks b tags revOut
  | .contractBang s b, tags, revOut => by
      cases s with
      | var i =>
          simp only [toToks, List.cons_append, List.length_cons, decodeWordBody]
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
          change (Nat.iterate decodeTokStep (toToks b).length (decodeTokStep (decodeTokStep
            (0, false, true, tags, revOut, .contractBang :: .var i :: toToks b)))).2.2.2.2.1 = _
          have h1 : decodeTokStep (0, false, true, tags, revOut, .contractBang :: .var i :: toToks b) =
              (1, false, true, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := rfl
          rw [h1]
          have h2 : decodeTokStep (1, false, true, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) =
              (0, false, true, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := rfl
          rw [h2]
          exact decodeTokStep_body_toToks b ((tags[i]?).join :: (tags[i]?).join :: tags) revOut
      | _ => exact decodeTokStep_body_halt rfl tags revOut
  | .paraProm args b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordBody]
      rw [Function.iterate_add_apply,
        Nat.add_comm (toToksList args).length, Function.iterate_add_apply]
      have htags : List.map (fun a => match a with | [.var j] => (tags[j]?).join | _ => none)
            (args.map toToks) =
          List.map (fun a => match a with | .var j => (tags[j]?).join | _ => none) args := by
        rw [List.map_map]
        congr 1
        funext a
        cases a with
        | var j => simp [toToks]
        | lightProm o _ => cases o <;> simp [toToks]
        | _ => simp [toToks]
      have h1 : decodeTokStep (0, false, true, tags, revOut,
            .paraProm args.length :: (toToksList args ++ toToks b)) =
          ((toToksList args).length, false, true,
            args.map (fun a => match a with | .var j => (tags[j]?).join | _ => none),
            revOut, toToks b) := by
        simp [decodeTokStep, splitManySubtrees_toToksList, flatten_map_toToks, htags]
      change (Nat.iterate decodeTokStep (toToks b).length (Nat.iterate decodeTokStep (toToksList args).length
        (decodeTokStep (0, false, true, tags, revOut,
          .paraProm args.length :: (toToksList args ++ toToks b))))).2.2.2.2.1 = _
      rw [h1, decodeTokStep_skip]
      exact decodeTokStep_body_toToks b _ revOut
  | .unitVal, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .letUnit _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .pair _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .letPair _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .inl _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .inr _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .caseSum _ _ _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .tLam _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .tApp _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut
  | .lightProm _ _, tags, revOut => decodeTokStep_body_halt rfl tags revOut

private def isLam1StepTerm : LLLTerm → Bool
  | .weakenBang _ _ | .lam _ _ => true
  | .contractBang (.var _) _ => true
  | _ => false

private theorem decodeWordLam1_of_not_step (tags : List (Option Bool)) :
    ∀ u : LLLTerm, isLam1StepTerm u = false → decodeWordLam1 tags u = []
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isLam1StepTerm] at h
      | _ => rfl
  | .var _, _ | .unitVal, _ | .letUnit _ _, _ | .app _ _, _ | .pair _ _, _
  | .letPair _ _, _ | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .lightProm _ _, _ | .paraProm _ _, _ => rfl

private theorem decodeTokStep_lam1_halt_step (tags : List (Option Bool)) (revOut : LLLWord) :
    ∀ u : LLLTerm, isLam1StepTerm u = false →
      decodeTokStep (0, false, false, tags, revOut, toToks u) = (0, true, false, tags, revOut, [])
  | .contractBang s _, h => by
      cases s with
      | var _ => simp [isLam1StepTerm] at h
      | lightProm o _ => cases o <;> rfl
      | _ => rfl
  | .lightProm o _, _ => by cases o <;> rfl
  | .var _, _ | .unitVal, _ | .letUnit _ _, _ | .app _ _, _ | .pair _ _, _
  | .letPair _ _, _ | .inl _ _, _ | .inr _ _, _ | .caseSum _ _ _ _, _ | .tLam _, _
  | .tApp _ _, _ | .paraProm _ _, _ => rfl

private theorem decodeTokStep_lam1_halt {u : LLLTerm} (hu : isLam1StepTerm u = false)
    (tags : List (Option Bool)) (revOut : LLLWord) :
    (Nat.iterate decodeTokStep (toToks u).length (0, false, false, tags, revOut, toToks u)).2.2.2.2.1 =
      (decodeWordLam1 tags u).reverse ++ revOut := by
  have hpos : 1 ≤ (toToks u).length := toToks_len_pos u
  have hlen : (toToks u).length = ((toToks u).length - 1) + 1 := (Nat.sub_add_cancel hpos).symm
  rw [hlen, Function.iterate_add_apply]
  change (Nat.iterate decodeTokStep ((toToks u).length - 1)
    (decodeTokStep (0, false, false, tags, revOut, toToks u))).2.2.2.2.1 = _
  rw [decodeTokStep_lam1_halt_step tags revOut u hu, decodeTokStep_done,
    decodeWordLam1_of_not_step tags u hu]
  rfl

private theorem decodeTokStep_lam1_toToks :
    ∀ (u : LLLTerm) (tags : List (Option Bool)) (revOut : LLLWord),
      (Nat.iterate decodeTokStep (toToks u).length (0, false, false, tags, revOut, toToks u)).2.2.2.2.1 =
        (decodeWordLam1 tags u).reverse ++ revOut
  | .weakenBang s b, tags, revOut => by
      simp only [toToks, List.length_cons, List.length_append, decodeWordLam1]
      rw [Function.iterate_add_apply, Nat.add_comm (toToks s).length, Function.iterate_add_apply]
      change (Nat.iterate decodeTokStep (toToks b).length (Nat.iterate decodeTokStep (toToks s).length
        (decodeTokStep (0, false, false, tags, revOut, .weakenBang :: (toToks s ++ toToks b))))).2.2.2.2.1 = _
      have h1 : decodeTokStep (0, false, false, tags, revOut, .weakenBang :: (toToks s ++ toToks b)) =
          ((toToks s).length, false, false, tags, revOut, toToks b) := by
        simp [decodeTokStep, splitSubtree_toToks]
      rw [h1, decodeTokStep_skip]
      exact decodeTokStep_lam1_toToks b tags revOut
  | .contractBang s b, tags, revOut => by
      cases s with
      | var i =>
          simp only [toToks, List.cons_append, List.length_cons, decodeWordLam1]
          rw [Function.iterate_add_apply, Function.iterate_add_apply]
          change (Nat.iterate decodeTokStep (toToks b).length (decodeTokStep (decodeTokStep
            (0, false, false, tags, revOut, .contractBang :: .var i :: toToks b)))).2.2.2.2.1 = _
          have h1 : decodeTokStep (0, false, false, tags, revOut, .contractBang :: .var i :: toToks b) =
              (1, false, false, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := rfl
          rw [h1]
          have h2 : decodeTokStep (1, false, false, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) =
              (0, false, false, (tags[i]?).join :: (tags[i]?).join :: tags, revOut, toToks b) := rfl
          rw [h2]
          exact decodeTokStep_lam1_toToks b ((tags[i]?).join :: (tags[i]?).join :: tags) revOut
      | _ => exact decodeTokStep_lam1_halt rfl tags revOut
  | .lam _ b, tags, revOut => by
      simp only [toToks, List.length_cons, decodeWordLam1]
      rw [Function.iterate_add_apply]
      change (Nat.iterate decodeTokStep (toToks b).length
        (decodeTokStep (0, false, false, tags, revOut, .lam :: toToks b))).2.2.2.2.1 = _
      have h1 : decodeTokStep (0, false, false, tags, revOut, .lam :: toToks b) =
          (0, false, true, some true :: tags, revOut, toToks b) := rfl
      rw [h1]
      exact decodeTokStep_body_toToks b (some true :: tags) revOut
  | .var _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .unitVal, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .letUnit _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .app _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .pair _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .letPair _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .inl _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .inr _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .caseSum _ _ _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .tLam _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .tApp _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .lightProm _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut
  | .paraProm _ _, tags, revOut => decodeTokStep_lam1_halt rfl tags revOut

/-- `decodeWordToks` matches `decodeWordLLL` on any serialized `LLL2` term. -/
theorem decodeWordToks_toToks (t : LLLTerm) :
    decodeWordToks (toToks t) = decodeWordLLL t := by
  cases t with
  | tLam b =>
      cases b with
      | lam _ body =>
          unfold decodeWordToks decodeWordLLL
          simp only [toToks, decodeTokStep_lam1_toToks body [some false] [], List.append_nil,
            List.reverse_reverse]
      | lightProm o _ => cases o <;> simp [toToks, decodeWordToks, decodeWordLLL]
      | _ => simp [toToks, decodeWordToks, decodeWordLLL]
  | lightProm o _ => cases o <;> simp [toToks, decodeWordToks, decodeWordLLL]
  | _ => simp [toToks, decodeWordToks, decodeWordLLL]

end PNP.LightLinearLogic
