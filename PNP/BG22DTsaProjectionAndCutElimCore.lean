/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.BG22SubatomicDecisionTreeCore

/-!
# Barrett–Guglielmi Section 5: Projections and Cut Admissibility in `DTsa`

This module formalizes Section 5 of Barrett and Guglielmi (*A Subatomic Proof System for Decision
Trees*), providing constructive `DTsa` derivations and cut-elimination machinery:

1. **General Contraction and Co-contraction (Lemma 5.1):** cut-free and identity-free derivations
   `A α A ⊢ A` (`α ∈ {∨, a}`) and `A ⊢ A β A` (`β ∈ {∧, a}`) with linear width `O(|A|)` and
   depth-bounded height `O(depth A)`.
2. **Repaired Deep Context Pushing/Pulling (Lemma 5.3 & `[BG22-E1]`):** cut-free and identity-free
   `pushAndCtx : K{A} ∧ B ⊢ K{A ∧ B}` and dual `pullOrCtx`, branching on `dtNorm B = 0` so zero-unit
   arguments never create atomic cuts, together with an explicit negative control witnessing the
   cut created by the unguarded step.
3. **Subatomic Weakening Inside Decision Trees (Lemma 5.4 & `[BG22-E7]`):** cut-free `dtWeakL` and
   `dtWeakR` deriving `K{A} a C ⊢ K{A a B} a C` and `C a K{A} ⊢ C a K{B a A}`.
4. **Complete Atomic Projections (Definition 5.6 & `[BG22-E4]`):** `lproj` / `rproj` on formulas
   and `projL` / `projR` across all 18 subatomic rules, including the non-identity `∨∧ˇ` steps
   for `a ∨^` and `∧ aˇ` under `r_a` and exact identities for all remaining `a`-rules.
5. **Cut-Free Merge (Lemma 5.8 & `[BG22-E5]`):** `(l_a A) a (r_a A) ⊢ A`, including nested `a`
   via Lemma 5.4 and a fast `height ≤ depth A + 1` branch when `a` is non-nested in `A`.
6. **Top-Down Cut Elimination (Theorem 5.9 & `[BG22-E8]`):** constructive `elimCuts` over
   `DTsaDeriv .one A` terminating on `|atomsDeriv d|`, paired with a witness showing that naive
   bottom-up projection of a cut-free `b ∧^` step can create new cuts on `b`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace PNP.BG22DTsaProjectionAndCutElimCore

open PNP.BG22SubatomicDecisionTreeCore

/-! ## Section 1: Atom-Occurrence Helpers, Cut Discovery, and List Measure -/

private def ruleHasAtom (a : Nat) : DTRuleKind → Bool
  | .up α β | .down α β => (α == .atom a) || (β == .atom a)

/-- Transport a derivation `d : DTDeriv S A₁ B₁` along endpoint equalities `h₁ : A₁ = A₂`,
`h₂ : B₁ = B₂` (argument order elaborates `d` before `h₁` and `h₂`). -/
def castFrom {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) : DTDeriv S A₂ B₂ :=
  DTDeriv.castDeriv h₁ h₂ d

/-- Transport the conclusion endpoint of `d : DTDeriv S A B₁` along `h₂ : B₁ = B₂`. -/
def castEqRight {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : DTDeriv S A B₂ :=
  DTDeriv.castDeriv rfl h₂ d

/-- `hasCut` is preserved identically by `castEqRight`. -/
@[simp] theorem hasCut_castEqRight {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : (castEqRight d h₂).hasCut = d.hasCut := by
  cases h₂; rfl

/-- `hasCutOn a` is preserved identically by `castEqRight`. -/
@[simp] theorem hasCutOn_castEqRight (a : Nat) {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : (castEqRight d h₂).hasCutOn a = d.hasCutOn a := by
  cases h₂; rfl

/-- `hasId` is preserved identically by `castEqRight`. -/
@[simp] theorem hasId_castEqRight {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : (castEqRight d h₂).hasId = d.hasId := by
  cases h₂; rfl

/-- `width` is preserved identically by `castEqRight`. -/
@[simp] theorem width_castEqRight {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : (castEqRight d h₂).width = d.width := by
  cases h₂; rfl

/-- `height` is preserved identically by `castEqRight`. -/
@[simp] theorem height_castEqRight {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) : (castEqRight d h₂).height = d.height := by
  cases h₂; rfl

/-- `hasAtomDeriv a` is preserved identically by `castEqRight`. -/
@[simp] theorem hasAtomDeriv_castEqRight (a : Nat) {S : DTRuleKind → Bool} {A B₁ B₂ : DTForm}
    (d : DTDeriv S A B₁) (h₂ : B₁ = B₂) :
    (castEqRight d h₂).hasAtomDeriv a = d.hasAtomDeriv a := by
  cases h₂; rfl

/-- `hasCut` is preserved identically by `castFrom`. -/
@[simp] theorem hasCut_castFrom {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).hasCut = d.hasCut := by
  cases h₁; cases h₂; rfl

/-- `hasCutOn a` is preserved identically by `castFrom`. -/
@[simp] theorem hasCutOn_castFrom (a : Nat) {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).hasCutOn a = d.hasCutOn a := by
  cases h₁; cases h₂; rfl

/-- `hasId` is preserved identically by `castFrom`. -/
@[simp] theorem hasId_castFrom {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).hasId = d.hasId := by
  cases h₁; cases h₂; rfl

/-- `width` is preserved identically by `castFrom`. -/
@[simp] theorem width_castFrom {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).width = d.width := by
  cases h₁; cases h₂; rfl

/-- `height` is preserved identically by `castFrom`. -/
@[simp] theorem height_castFrom {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).height = d.height := by
  cases h₁; cases h₂; rfl

/-- `hasAtomDeriv a` is preserved identically by `castFrom`. -/
@[simp] theorem hasAtomDeriv_castFrom (a : Nat) {S : DTRuleKind → Bool} {A₁ A₂ B₁ B₂ : DTForm}
    (d : DTDeriv S A₁ B₁) (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) :
    (castFrom d h₁ h₂).hasAtomDeriv a = d.hasAtomDeriv a := by
  cases h₁; cases h₂; rfl

/-- `hasAtomDeriv a` is preserved identically by `DTDeriv.castDeriv`. -/
@[simp] theorem hasAtomDeriv_castDeriv (a : Nat) {S : DTRuleKind → Bool}
    {A₁ A₂ B₁ B₂ : DTForm} (h₁ : A₁ = A₂) (h₂ : B₁ = B₂) (d : DTDeriv S A₁ B₁) :
    (DTDeriv.castDeriv h₁ h₂ d).hasAtomDeriv a = d.hasAtomDeriv a := by
  cases h₁; cases h₂; rfl

private theorem hasAtomDeriv_inferRule_eq (x : Nat) {S : DTRuleKind → Bool}
    {A B : DTForm} (r : DTRuleKind) (hr : S r = true) (P Q R T : DTForm)
    (ψ : DTDeriv S A (r.prem P Q R T)) (χ : DTDeriv S (r.concl P Q R T) B) :
    (DTDeriv.inferRule r hr P Q R T ψ χ).hasAtomDeriv x =
      (ruleHasAtom x r || P.hasAtom x || Q.hasAtom x || R.hasAtom x || T.hasAtom x ||
        ψ.hasAtomDeriv x || χ.hasAtomDeriv x) := by
  cases r with
  | up α β | down α β => cases α <;> cases β <;> rfl

/-- Right identity law for sequential composition with `.form B`. -/
@[simp] theorem syncComp_form_right {S : DTRuleKind → Bool} :
    {A B : DTForm} → (d : DTDeriv S A B) → (d ≫ᵥ .form B) = d
  | _, _, .form _ => by simp [DTDeriv.syncComp]
  | _, _, .inferEq ψ e χ => by simp [DTDeriv.syncComp, syncComp_form_right χ]
  | _, _, .inferRule r hr P Q R T ψ χ => by simp [DTDeriv.syncComp, syncComp_form_right χ]
  | _, _, .hcompOr _ _ => by simp [DTDeriv.syncComp]
  | _, _, .hcompAnd _ _ => by simp [DTDeriv.syncComp]
  | _, _, .hcompAtom _ _ _ => by simp [DTDeriv.syncComp]

/-- Any atom occurring in `ψ ≫ᵥ χ` already occurs in `ψ` or in `χ`. -/
theorem hasAtomDeriv_syncComp_imp (a : Nat) {S : DTRuleKind → Bool} :
    {A B C : DTForm} → (ψ : DTDeriv S A B) → (χ : DTDeriv S B C) →
    (ψ ≫ᵥ χ).hasAtomDeriv a = true → ψ.hasAtomDeriv a = true ∨ χ.hasAtomDeriv a = true
  | _, _, _, .form _, _ => fun h => by
      simp only [DTDeriv.syncComp] at h
      exact Or.inr h
  | _, _, _, .inferEq _ _ ψ₂, χ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro (h1 | h2)
      · exact Or.inl (Or.inl h1)
      · rcases hasAtomDeriv_syncComp_imp a ψ₂ χ h2 with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | _, _, _, .inferRule _ _ _ _ _ _ _ ψ₂, χ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro ((((((h0 | hP) | hQ) | hR) | hT) | h1) | h2)
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hQ)))))
      · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hR))))
      · exact Or.inl (Or.inl (Or.inl (Or.inr hT)))
      · exact Or.inl (Or.inl (Or.inr h1))
      · rcases hasAtomDeriv_syncComp_imp a ψ₂ χ h2 with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
  | _, _, _, .hcompOr _ _, .form _
  | _, _, _, .hcompAnd _ _, .form _
  | _, _, _, .hcompAtom _ _ _, .form _ => fun h => by
      simp only [DTDeriv.syncComp] at h
      exact Or.inl h
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro (h1 | h2)
      · rcases hasAtomDeriv_syncComp_imp a (.hcompOr ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro (h1 | h2)
      · rcases hasAtomDeriv_syncComp_imp a (.hcompAnd ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompAtom b ψ₁ ψ₂, .inferEq χ₁ _ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro (h1 | h2)
      · rcases hasAtomDeriv_syncComp_imp a (.hcompAtom b ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompOr ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro ((((((h0 | hP) | hQ) | hR) | hT) | h1) | h2)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hQ)))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hR))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hT)))
      · rcases hasAtomDeriv_syncComp_imp a (.hcompOr ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompAnd ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro ((((((h0 | hP) | hQ) | hR) | hT) | h1) | h2)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hQ)))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hR))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hT)))
      · rcases hasAtomDeriv_syncComp_imp a (.hcompAnd ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompAtom b ψ₁ ψ₂, .inferRule _ _ _ _ _ _ χ₁ _ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro ((((((h0 | hP) | hQ) | hR) | hT) | h1) | h2)
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl h0))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hP))))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hQ)))))
      · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hR))))
      · exact Or.inr (Or.inl (Or.inl (Or.inr hT)))
      · rcases hasAtomDeriv_syncComp_imp a (.hcompAtom b ψ₁ ψ₂) χ₁ h1 with h | h
        · exact Or.inl (by simpa [DTDeriv.hasAtomDeriv] using h)
        · exact Or.inr (Or.inl (Or.inr h))
      · exact Or.inr (Or.inr h2)
  | _, _, _, .hcompOr ψ₁ ψ₂, .hcompOr χ₁ χ₂
  | _, _, _, .hcompAnd ψ₁ ψ₂, .hcompAnd χ₁ χ₂ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro (h1 | h2)
      · rcases hasAtomDeriv_syncComp_imp a ψ₁ χ₁ h1 with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · rcases hasAtomDeriv_syncComp_imp a ψ₂ χ₂ h2 with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
  | _, _, _, .hcompAtom b ψ₁ ψ₂, .hcompAtom .(b) χ₁ χ₂ => by
      simp only [DTDeriv.syncComp, DTDeriv.hasAtomDeriv, Bool.or_eq_true]
      rintro ((hb | h1) | h2)
      · exact Or.inl (Or.inl (Or.inl hb))
      · rcases hasAtomDeriv_syncComp_imp a ψ₁ χ₁ h1 with h | h
        · exact Or.inl (Or.inl (Or.inr h))
        · exact Or.inr (Or.inl (Or.inr h))
      · rcases hasAtomDeriv_syncComp_imp a ψ₂ χ₂ h2 with h | h
        · exact Or.inl (Or.inr h)
        · exact Or.inr (Or.inr h)
termination_by _ _ _ ψ χ => ψ.nodeCount + χ.nodeCount
decreasing_by
  all_goals simp only [DTDeriv.nodeCount]
  all_goals omega

private def eraseNat (a : Nat) : List Nat → List Nat
  | [] => []
  | x :: xs => if x = a then eraseNat a xs else x :: eraseNat a xs

private theorem mem_eraseNat_of_ne {a x : Nat} {xs : List Nat} (hx : x ∈ xs) (hne : x ≠ a) :
    x ∈ eraseNat a xs := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
      simp only [List.mem_cons] at hx
      dsimp only [eraseNat]
      split
      · rcases hx with rfl | h
        · rename_i heq; exact absurd heq hne
        · exact ih h
      · rcases hx with rfl | h
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (ih h)

private theorem length_eraseNat_le (a : Nat) (xs : List Nat) : (eraseNat a xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
      dsimp only [eraseNat]
      split <;> simp only [List.length] <;> omega

private theorem length_eraseNat_lt_of_mem {a : Nat} {xs : List Nat} (ha : a ∈ xs) :
    (eraseNat a xs).length < xs.length := by
  induction xs with
  | nil => simp at ha
  | cons y ys ih =>
      simp only [List.mem_cons] at ha
      dsimp only [eraseNat]
      split
      · exact Nat.lt_of_le_of_lt (length_eraseNat_le a ys) (Nat.lt_succ_self _)
      · rcases ha with rfl | h
        · contradiction
        · simp only [List.length]; exact Nat.succ_lt_succ (ih h)

private theorem length_le_of_nodup_subset :
    {ys xs : List Nat} → ys.Nodup → (∀ y ∈ ys, y ∈ xs) → ys.length ≤ xs.length
  | [], _, _, _ => Nat.zero_le _
  | y :: ys, xs, hnd, hsub => by
      have hy : y ∈ xs := hsub y List.mem_cons_self
      have hnd_list := List.nodup_cons.mp hnd
      have hys_sub : ∀ z ∈ ys, z ∈ eraseNat y xs := fun z hz =>
        mem_eraseNat_of_ne (hsub z (List.mem_cons_of_mem _ hz)) (fun heq => hnd_list.1 (heq ▸ hz))
      have ih := length_le_of_nodup_subset hnd_list.2 hys_sub
      have hlt := length_eraseNat_lt_of_mem hy
      simp only [List.length]
      omega

/-- Strictly smaller length for a duplicate-free sublist excluding an element `a ∈ xs`. -/
theorem length_lt_of_nodup_subset_ne {a : Nat} {ys xs : List Nat}
    (hnd : ys.Nodup) (hsub : ∀ y ∈ ys, y ∈ xs ∧ y ≠ a) (ha : a ∈ xs) :
    ys.length < xs.length := by
  have hsub' : ∀ y ∈ ys, y ∈ eraseNat a xs := fun y hy =>
    let h := hsub y hy
    mem_eraseNat_of_ne h.1 h.2
  exact Nat.lt_of_le_of_lt (length_le_of_nodup_subset hnd hsub') (length_eraseNat_lt_of_mem ha)

/-- Constructively extract an atom carrying a cut in derivation `d`, if any cut exists. -/
def firstCutAtom? {S : DTRuleKind → Bool} : {A B : DTForm} → DTDeriv S A B → Option Nat
  | _, _, .form _ => none
  | _, _, .inferEq ψ _ χ => firstCutAtom? ψ <|> firstCutAtom? χ
  | _, _, .inferRule r _ P Q R T ψ χ =>
      (match r with
       | .up .and (.atom a) => if DTRuleKind.isCutTuple P Q R T then some a else none
       | _ => none) <|> firstCutAtom? ψ <|> firstCutAtom? χ
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ =>
      firstCutAtom? ψ <|> firstCutAtom? χ

private theorem option_orElse_eq_none {α : Type} (o₁ o₂ : Option α) :
    ((o₁ <|> o₂) = none) ↔ (o₁ = none ∧ o₂ = none) := by
  cases o₁ <;> cases o₂ <;> simp [Option.orElse, HOrElse.hOrElse, OrElse.orElse]

/-- `d.firstCutAtom? = none` iff `d` is cut-free (`d.hasCut = false`). -/
theorem firstCutAtom?_eq_none_iff {S : DTRuleKind → Bool} :
    {A B : DTForm} → (d : DTDeriv S A B) → (firstCutAtom? d = none ↔ d.hasCut = false)
  | _, _, .form _ => by simp [firstCutAtom?, DTDeriv.hasCut]
  | _, _, .inferEq ψ _ χ => by
      have ih₁ := firstCutAtom?_eq_none_iff ψ
      have ih₂ := firstCutAtom?_eq_none_iff χ
      simp only [firstCutAtom?, option_orElse_eq_none, DTDeriv.hasCut, Bool.or_eq_false_iff,
        ih₁, ih₂]
  | _, _, .inferRule r _ P Q R T ψ χ => by
      have ih₁ := firstCutAtom?_eq_none_iff ψ
      have ih₂ := firstCutAtom?_eq_none_iff χ
      simp only [firstCutAtom?, option_orElse_eq_none, DTDeriv.hasCut, Bool.or_eq_false_iff,
        ih₁, ih₂]
      cases r with
      | up α β =>
          cases α <;> cases β <;> simp [DTRuleKind.isCut]
          cases DTRuleKind.isCutTuple P Q R T <;> simp
      | down _ _ => simp [DTRuleKind.isCut]
  | _, _, .hcompOr ψ χ | _, _, .hcompAnd ψ χ | _, _, .hcompAtom _ ψ χ => by
      have ih₁ := firstCutAtom?_eq_none_iff ψ
      have ih₂ := firstCutAtom?_eq_none_iff χ
      simp only [firstCutAtom?, option_orElse_eq_none, DTDeriv.hasCut, Bool.or_eq_false_iff,
        ih₁, ih₂]

private theorem option_orElse_eq_some {α : Type} {x : α} (o₁ o₂ : Option α) :
    ((o₁ <|> o₂) = some x) → o₁ = some x ∨ o₂ = some x := by
  cases o₁ with
  | none =>
      simp only [Option.orElse, HOrElse.hOrElse, OrElse.orElse]
      exact Or.inr
  | some _ =>
      simp only [Option.orElse, HOrElse.hOrElse, OrElse.orElse]
      exact Or.inl

/-- If `firstCutAtom? d = some a`, then `d.hasCutOn a = true`. -/
theorem hasCutOn_of_firstCutAtom?_eq_some {S : DTRuleKind → Bool} (a : Nat) :
    {A B : DTForm} → (d : DTDeriv S A B) → firstCutAtom? d = some a → d.hasCutOn a = true
  | _, _, .form _, h => by simp [firstCutAtom?] at h
  | _, _, .inferEq ψ _ χ, h => by
      simp only [firstCutAtom?] at h
      simp only [DTDeriv.hasCutOn, Bool.or_eq_true]
      rcases option_orElse_eq_some _ _ h with h1 | h2
      · exact Or.inl (hasCutOn_of_firstCutAtom?_eq_some a ψ h1)
      · exact Or.inr (hasCutOn_of_firstCutAtom?_eq_some a χ h2)
  | _, _, .inferRule r _ P Q R T ψ χ, h => by
      simp only [firstCutAtom?] at h
      simp only [DTDeriv.hasCutOn, Bool.or_eq_true]
      rcases option_orElse_eq_some _ _ h with h0 | h12
      · cases r with
        | up α β =>
            cases α <;> cases β <;> simp at h0
            cases hc : DTRuleKind.isCutTuple P Q R T <;> simp [hc] at h0
            subst h0
            exact Or.inl (Or.inl (by simp [DTRuleKind.isCutOn, hc]))
        | down _ _ => simp at h0
      · rcases option_orElse_eq_some _ _ h12 with h1 | h2
        · exact Or.inl (Or.inr (hasCutOn_of_firstCutAtom?_eq_some a ψ h1))
        · exact Or.inr (hasCutOn_of_firstCutAtom?_eq_some a χ h2)
  | _, _, .hcompOr ψ χ, h | _, _, .hcompAnd ψ χ, h | _, _, .hcompAtom _ ψ χ, h => by
      simp only [firstCutAtom?] at h
      simp only [DTDeriv.hasCutOn, Bool.or_eq_true]
      rcases option_orElse_eq_some _ _ h with h1 | h2
      · exact Or.inl (hasCutOn_of_firstCutAtom?_eq_some a ψ h1)
      · exact Or.inr (hasCutOn_of_firstCutAtom?_eq_some a χ h2)

/-! ## Section 2: General Contraction and Co-contraction (Lemma 5.1) -/

private theorem isCutTuple_idem (B C : DTForm) :
    DTRuleKind.isCutTuple B C B C = false := by
  simp only [DTRuleKind.isCutTuple]
  cases dtNorm B <;> simp

/-- **Lemma 5.1 (Disjunctive Contraction `A ∨ A ⊢ A`):** cut-free, identity-free derivation
of width `≤ 2 * A.unitSize` and height `≤ A.astDepth + 1`. -/
def contractOr : (A : DTForm) → DTsaDeriv (.or A A) A
  | .zero => .eqStep (.orZeroR .zero)
  | .one => .eqStep .orOne
  | .or B C => dtRuleStep (.down .or .or) B C B C ≫ᵥ .hcompOr (contractOr B) (contractOr C)
  | .and B C => dtRuleStep (.down .and .or) B C B C ≫ᵥ .hcompAnd (contractOr B) (contractOr C)
  | .atom b B C =>
      dtRuleStep (.down (.atom b) .or) B C B C ≫ᵥ .hcompAtom b (contractOr B) (contractOr C)

/-- `contractOr` is cut-free (`hasCut = false`). -/
theorem hasCut_contractOr : ∀ A : DTForm, (contractOr A).hasCut = false
  | .zero | .one => rfl
  | .or B C | .and B C | .atom _ B C => by
      simp [contractOr, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_contractOr B, hasCut_contractOr C]

/-- `contractOr` is identity-free (`hasId = false`). -/
theorem hasId_contractOr : ∀ A : DTForm, (contractOr A).hasId = false
  | .zero | .one => rfl
  | .or B C | .and B C | .atom _ B C => by
      simp [contractOr, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_contractOr B, hasId_contractOr C]

/-- Width bound for `contractOr`: `≤ 2 * A.unitSize`. -/
theorem width_contractOr : ∀ A : DTForm, (contractOr A).width ≤ 2 * A.unitSize
  | .zero => by decide
  | .one => by decide
  | .or B C | .and B C | .atom _ B C => by
      have ihB := width_contractOr B
      have ihC := width_contractOr C
      simp only [contractOr, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, DTDeriv.width,
        DTForm.unitSize]
      omega

/-- Height bound for `contractOr`: `≤ A.astDepth + 1`. -/
theorem height_contractOr : ∀ A : DTForm, (contractOr A).height ≤ A.astDepth + 1
  | .zero => by decide
  | .one => by decide
  | .or B C | .and B C | .atom _ B C => by
      have ihB := height_contractOr B
      have ihC := height_contractOr C
      simp only [contractOr, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, DTDeriv.height,
        DTForm.astDepth]
      omega

/-- **Lemma 5.1 (Atomic Contraction `A a A ⊢ A`):** cut-free, identity-free derivation
of width `≤ 2 * A.unitSize` and height `≤ A.astDepth + 1`. -/
def contractAtom (a : Nat) : (A : DTForm) → DTsaDeriv (.atom a A A) A
  | .zero => .eqStep (.atomZero a)
  | .one => .eqStep (.atomOne a)
  | .or B C =>
      dtRuleStep (.down .or (.atom a)) B C B C ≫ᵥ .hcompOr (contractAtom a B) (contractAtom a C)
  | .and B C =>
      dtRuleStep (.down .and (.atom a)) B C B C ≫ᵥ .hcompAnd (contractAtom a B) (contractAtom a C)
  | .atom b B C =>
      dtRuleStep (.down (.atom b) (.atom a)) B C B C ≫ᵥ
        .hcompAtom b (contractAtom a B) (contractAtom a C)

/-- `contractAtom` is cut-free (`hasCut = false`). -/
theorem hasCut_contractAtom (a : Nat) : ∀ A : DTForm, (contractAtom a A).hasCut = false
  | .zero | .one => rfl
  | .or B C | .and B C | .atom _ B C => by
      simp [contractAtom, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_contractAtom a B, hasCut_contractAtom a C]

/-- `contractAtom` is identity-free (`hasId = false`). -/
theorem hasId_contractAtom (a : Nat) : ∀ A : DTForm, (contractAtom a A).hasId = false
  | .zero | .one => rfl
  | .or B C => by
      simp [contractAtom, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        isCutTuple_idem, hasId_contractAtom a B, hasId_contractAtom a C]
  | .and B C | .atom _ B C => by
      simp [contractAtom, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_contractAtom a B, hasId_contractAtom a C]

/-- Width bound for `contractAtom`: `≤ 2 * A.unitSize`. -/
theorem width_contractAtom (a : Nat) : ∀ A : DTForm, (contractAtom a A).width ≤ 2 * A.unitSize
  | .zero => by simp [contractAtom, DTDeriv.eqStep, DTDeriv.width, DTForm.unitSize]
  | .one => by simp [contractAtom, DTDeriv.eqStep, DTDeriv.width, DTForm.unitSize]
  | .or B C | .and B C | .atom _ B C => by
      have ihB := width_contractAtom a B
      have ihC := width_contractAtom a C
      simp only [contractAtom, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, DTDeriv.width,
        DTForm.unitSize]
      omega

/-- Height bound for `contractAtom`: `≤ A.astDepth + 1`. -/
theorem height_contractAtom (a : Nat) : ∀ A : DTForm, (contractAtom a A).height ≤ A.astDepth + 1
  | .zero => by simp [contractAtom, DTDeriv.eqStep, DTDeriv.height]
  | .one => by simp [contractAtom, DTDeriv.eqStep, DTDeriv.height]
  | .or B C | .and B C | .atom _ B C => by
      have ihB := height_contractAtom a B
      have ihC := height_contractAtom a C
      simp only [contractAtom, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, DTDeriv.height,
        DTForm.astDepth]
      omega

/-- **Lemma 5.1 (General Contraction `A α A ⊢ A` for `α ∈ {∨} ∪ atoms`):** unified wrapper
combining `contractOr` and `contractAtom`. -/
def contractConn (α : DTConn) (hα : α = .or ∨ ∃ a, α = .atom a) (A : DTForm) :
    DTsaDeriv (DTForm.conn α A A) A :=
  match α, hα with
  | .or, _ => contractOr A
  | .atom a, _ => contractAtom a A
  | .and, h => False.elim (by rcases h with h1 | ⟨_, h2⟩; cases h1; cases h2)

/-- `contractConn` is cut-free (`hasCut = false`). -/
theorem hasCut_contractConn (α : DTConn) (hα : α = .or ∨ ∃ a, α = .atom a) (A : DTForm) :
    (contractConn α hα A).hasCut = false := by
  cases α with
  | or => exact hasCut_contractOr A
  | atom a => exact hasCut_contractAtom a A
  | and => rcases hα with h1 | ⟨_, h2⟩; cases h1; cases h2

/-- `contractConn` is identity-free (`hasId = false`). -/
theorem hasId_contractConn (α : DTConn) (hα : α = .or ∨ ∃ a, α = .atom a) (A : DTForm) :
    (contractConn α hα A).hasId = false := by
  cases α with
  | or => exact hasId_contractOr A
  | atom a => exact hasId_contractAtom a A
  | and => rcases hα with h1 | ⟨_, h2⟩; cases h1; cases h2

/-- **Lemma 5.1 (Conjunctive Co-contraction `A ⊢ A ∧ A`):** exact dual of `contractOr A.dual`. -/
def cocontractAnd (A : DTForm) : DTsaDeriv A (.and A A) :=
  DTDeriv.castDeriv (A₁ := A.dual.dual) (B₁ := (DTForm.or A.dual A.dual).dual)
    A.dual_dual (by simp [DTForm.dual, DTForm.dual_dual])
    ((contractOr A.dual).dual inDTsa_dual)

/-- `cocontractAnd` is cut-free (`hasCut = false`). -/
theorem hasCut_cocontractAnd (A : DTForm) : (cocontractAnd A).hasCut = false := by
  rw [cocontractAnd, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_contractOr]

/-- `cocontractAnd` is identity-free (`hasId = false`). -/
theorem hasId_cocontractAnd (A : DTForm) : (cocontractAnd A).hasId = false := by
  rw [cocontractAnd, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_contractOr]

/-- Width bound for `cocontractAnd`: `≤ 2 * A.unitSize`. -/
theorem width_cocontractAnd (A : DTForm) : (cocontractAnd A).width ≤ 2 * A.unitSize := by
  rw [cocontractAnd, DTDeriv.width_castDeriv, DTDeriv.width_dual]
  simpa [DTForm.dual_unitSize] using width_contractOr A.dual

/-- Height bound for `cocontractAnd`: `≤ A.astDepth + 1`. -/
theorem height_cocontractAnd (A : DTForm) : (cocontractAnd A).height ≤ A.astDepth + 1 := by
  rw [cocontractAnd, DTDeriv.height_castDeriv, DTDeriv.height_dual]
  simpa [DTForm.dual_astDepth] using height_contractOr A.dual

/-- **Lemma 5.1 (Atomic Co-contraction `A ⊢ A a A`):** exact dual of `contractAtom a A.dual`. -/
def cocontractAtom (a : Nat) (A : DTForm) : DTsaDeriv A (.atom a A A) :=
  DTDeriv.castDeriv (A₁ := A.dual.dual) (B₁ := (DTForm.atom a A.dual A.dual).dual)
    A.dual_dual (by simp [DTForm.dual, DTForm.dual_dual])
    ((contractAtom a A.dual).dual inDTsa_dual)

/-- `cocontractAtom` is cut-free (`hasCut = false`). -/
theorem hasCut_cocontractAtom (a : Nat) (A : DTForm) : (cocontractAtom a A).hasCut = false := by
  rw [cocontractAtom, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_contractAtom]

/-- `cocontractAtom` is identity-free (`hasId = false`). -/
theorem hasId_cocontractAtom (a : Nat) (A : DTForm) : (cocontractAtom a A).hasId = false := by
  rw [cocontractAtom, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_contractAtom]

/-- Width bound for `cocontractAtom`: `≤ 2 * A.unitSize`. -/
theorem width_cocontractAtom (a : Nat) (A : DTForm) :
    (cocontractAtom a A).width ≤ 2 * A.unitSize := by
  rw [cocontractAtom, DTDeriv.width_castDeriv, DTDeriv.width_dual]
  simpa [DTForm.dual_unitSize] using width_contractAtom a A.dual

/-- Height bound for `cocontractAtom`: `≤ A.astDepth + 1`. -/
theorem height_cocontractAtom (a : Nat) (A : DTForm) :
    (cocontractAtom a A).height ≤ A.astDepth + 1 := by
  rw [cocontractAtom, DTDeriv.height_castDeriv, DTDeriv.height_dual]
  simpa [DTForm.dual_astDepth] using height_contractAtom a A.dual

/-- **Lemma 5.1 (General Co-contraction `A ⊢ A β A` for `β ∈ {∧} ∪ atoms`):** unified wrapper
combining `cocontractAnd` and `cocontractAtom`. -/
def cocontractConn (β : DTConn) (hβ : β = .and ∨ ∃ a, β = .atom a) (A : DTForm) :
    DTsaDeriv A (DTForm.conn β A A) :=
  match β, hβ with
  | .and, _ => cocontractAnd A
  | .atom a, _ => cocontractAtom a A
  | .or, h => False.elim (by rcases h with h1 | ⟨_, h2⟩; cases h1; cases h2)

/-- `cocontractConn` is cut-free (`hasCut = false`). -/
theorem hasCut_cocontractConn (β : DTConn) (hβ : β = .and ∨ ∃ a, β = .atom a) (A : DTForm) :
    (cocontractConn β hβ A).hasCut = false := by
  cases β with
  | and => exact hasCut_cocontractAnd A
  | atom a => exact hasCut_cocontractAtom a A
  | or => rcases hβ with h1 | ⟨_, h2⟩; cases h1; cases h2

/-- `cocontractConn` is identity-free (`hasId = false`). -/
theorem hasId_cocontractConn (β : DTConn) (hβ : β = .and ∨ ∃ a, β = .atom a) (A : DTForm) :
    (cocontractConn β hβ A).hasId = false := by
  cases β with
  | and => exact hasId_cocontractAnd A
  | atom a => exact hasId_cocontractAtom a A
  | or => rcases hβ with h1 | ⟨_, h2⟩; cases h1; cases h2

/-! ## Section 3: Repaired Deep Context Pushing/Pulling (Lemma 5.3 & `[BG22-E1]`) -/

/-- **Lemma 5.3 (Repaired Context Pushing `K{A} ∧ B ⊢ K{A ∧ B}`, `[BG22-E1]`):**
derives `K{A} ∧ B ⊢ K{A ∧ B}` cut-freely and identity-freely for any context `K : DTCtx`,
branching on `dtNorm B = 0` inside atomic context layers so zero units never create cuts. -/
def pushAndCtx : (K : DTCtx) → (A B : DTForm) → DTsaDeriv (.and (K.fill A) B) (K.fill (.and A B))
  | .hole, A, B => .form (.and A B)
  | .andL H C, A, B =>
      .eqStep (.congAnd (.refl _) (.symm (.andOneR B))) ≫ᵥ
        dtRuleStep (.up .and .and) (H.fill A) C B .one ≫ᵥ
        .eqStep (.congAnd (.refl _) (.andOneR C)) ≫ᵥ
        .hcompAnd (pushAndCtx H A B) (.form C)
  | .andR C H, A, B =>
      .eqStep (.congAnd (.refl _) (.symm (.andOneL B))) ≫ᵥ
        dtRuleStep (.up .and .and) C (H.fill A) .one B ≫ᵥ
        .eqStep (.congAnd (.andOneR C) (.refl _)) ≫ᵥ
        .hcompAnd (.form C) (pushAndCtx H A B)
  | .orL H C, A, B =>
      .eqStep (.congAnd (.refl _) (.symm (.orZeroR B))) ≫ᵥ
        dtRuleStep (.down .or .and) (H.fill A) C B .zero ≫ᵥ
        .eqStep (.congOr (.refl _) (.orZeroR C)) ≫ᵥ
        .hcompOr (pushAndCtx H A B) (.form C)
  | .orR C H, A, B =>
      .hcompAnd (sksToDT (dtOrComm C (H.fill A))) (.form B) ≫ᵥ
        .eqStep (.congAnd (.refl _) (.symm (.orZeroR B))) ≫ᵥ
        dtRuleStep (.down .or .and) (H.fill A) C B .zero ≫ᵥ
        .eqStep (.congOr (.refl _) (.orZeroR C)) ≫ᵥ
        sksToDT (dtOrComm (.and (H.fill A) B) C) ≫ᵥ
        .hcompOr (.form C) (pushAndCtx H A B)
  | .atomL a H C, A, B =>
      if h0 : dtNorm B = .zero then
        have hB0 : DTEq B .zero := dtEq_iff_dtNorm_eq.mpr h0
        .eqStep (.congAnd (.refl _) (.trans hB0 (.symm (.atomZero a)))) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) (H.fill A) C .zero .zero ≫ᵥ
          .hcompAtom a
            (.eqStep (.congAnd (.refl _) (.symm hB0)) ≫ᵥ pushAndCtx H A B)
            (.hcompAnd (.form C) (sksToDT unitZeroToOneCompact) ≫ᵥ .eqStep (.andOneR C))
      else
        .hcompAnd (.form _) (atomIntroRight a B) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) (H.fill A) C B .one ≫ᵥ
          .hcompAtom a (pushAndCtx H A B) (.eqStep (.andOneR C))
  | .atomR a C H, A, B =>
      if h0 : dtNorm B = .zero then
        have hB0 : DTEq B .zero := dtEq_iff_dtNorm_eq.mpr h0
        .eqStep (.congAnd (.refl _) (.trans hB0 (.symm (.atomZero a)))) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) C (H.fill A) .zero .zero ≫ᵥ
          .hcompAtom a
            (.hcompAnd (.form C) (sksToDT unitZeroToOneCompact) ≫ᵥ .eqStep (.andOneR C))
            (.eqStep (.congAnd (.refl _) (.symm hB0)) ≫ᵥ pushAndCtx H A B)
      else
        .hcompAnd (.form _) (atomIntroLeft a B) ≫ᵥ
          dtRuleStep (.up .and (.atom a)) C (H.fill A) .one B ≫ᵥ
          .hcompAtom a (.eqStep (.andOneR C)) (pushAndCtx H A B)

private theorem hasCut_dtOrComm (X Y : DTForm) : (dtOrComm X Y).hasCut = false := by
  simp [dtOrComm, DTDeriv.hasCut, DTRuleKind.isCut]

private theorem hasId_dtOrComm (X Y : DTForm) : (dtOrComm X Y).hasId = false := by
  simp [dtOrComm, DTDeriv.hasId, DTRuleKind.isId]

/-- `pushAndCtx` is cut-free (`hasCut = false`) for every context `K` and formulas `A, B`. -/
theorem hasCut_pushAndCtx :
    (K : DTCtx) → (A B : DTForm) → (pushAndCtx K A B).hasCut = false
  | .hole, _, _ => rfl
  | .andL H C, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_pushAndCtx H A B]
  | .andR C H, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_pushAndCtx H A B]
  | .orL H C, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_pushAndCtx H A B]
  | .orR C H, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_dtOrComm, hasCut_pushAndCtx H A B]
  | .atomL a H C, A, B => by
      dsimp only [pushAndCtx]
      split
      · simp [dtRuleStep, unitZeroToOneCompact, DTDeriv.hasCut_syncComp, DTDeriv.hasCut,
          DTRuleKind.isCut, DTRuleKind.isCutTuple, dtNorm, hasCut_pushAndCtx H A B]
      · rename_i hne
        have hnb : (dtNorm B == DTForm.zero) = false := beq_false_of_ne hne
        simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
          DTRuleKind.isCutTuple, hasCut_atomIntroRight, hnb, dtNorm, hasCut_pushAndCtx H A B]
  | .atomR a C H, A, B => by
      dsimp only [pushAndCtx]
      split
      · simp [dtRuleStep, unitZeroToOneCompact, DTDeriv.hasCut_syncComp, DTDeriv.hasCut,
          DTRuleKind.isCut, DTRuleKind.isCutTuple, dtNorm, hasCut_pushAndCtx H A B]
      · rename_i hne
        have hnb : (dtNorm B == DTForm.zero) = false := beq_false_of_ne hne
        simp [dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut,
          DTRuleKind.isCutTuple, hasCut_atomIntroLeft, hnb, dtNorm, hasCut_pushAndCtx H A B]

/-- `pushAndCtx` is identity-free (`hasId = false`) for every context `K` and formulas `A, B`. -/
theorem hasId_pushAndCtx :
    (K : DTCtx) → (A B : DTForm) → (pushAndCtx K A B).hasId = false
  | .hole, _, _ => rfl
  | .andL H C, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_pushAndCtx H A B]
  | .andR C H, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_pushAndCtx H A B]
  | .orL H C, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_pushAndCtx H A B]
  | .orR C H, A, B => by
      simp [pushAndCtx, dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
        hasId_dtOrComm, hasId_pushAndCtx H A B]
  | .atomL a H C, A, B => by
      dsimp only [pushAndCtx]
      split
      · simp [dtRuleStep, unitZeroToOneCompact, DTDeriv.hasId_syncComp, DTDeriv.hasId,
          DTRuleKind.isId, hasId_pushAndCtx H A B]
      · simp [dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
          hasId_atomIntroRight, hasId_pushAndCtx H A B]
  | .atomR a C H, A, B => by
      dsimp only [pushAndCtx]
      split
      · simp [dtRuleStep, unitZeroToOneCompact, DTDeriv.hasId_syncComp, DTDeriv.hasId,
          DTRuleKind.isId, hasId_pushAndCtx H A B]
      · simp [dtRuleStep, DTDeriv.hasId_syncComp, DTDeriv.hasId, DTRuleKind.isId,
          hasId_atomIntroLeft, hasId_pushAndCtx H A B]

private theorem fill_dual_dual : (K : DTCtx) → (X : DTForm) →
    (K.dual.fill X).dual = K.fill X.dual
  | .hole, _ => rfl
  | .orL K R, X => by simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]
  | .orR L K, X => by simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]
  | .andL K R, X => by simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]
  | .andR L K, X => by simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]
  | .atomL a K R, X => by
      simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]
  | .atomR a L K, X => by
      simp [DTCtx.dual, DTCtx.fill, DTForm.dual, DTForm.dual_dual, fill_dual_dual K X]

/-- **Lemma 5.3 (Repaired Context Pulling `K{A ∨ B} ⊢ K{A} ∨ B`):** exact De Morgan dual of
`pushAndCtx K.dual A.dual B.dual`, cut-free and identity-free. -/
def pullOrCtx (K : DTCtx) (A B : DTForm) : DTsaDeriv (K.fill (.or A B)) (.or (K.fill A) B) :=
  DTDeriv.castDeriv
    (A₁ := (K.dual.fill (.and A.dual B.dual)).dual)
    (B₁ := (DTForm.and (K.dual.fill A.dual) B.dual).dual)
    (by rw [fill_dual_dual]; simp [DTForm.dual, DTForm.dual_dual])
    (by simp [DTForm.dual, fill_dual_dual, DTForm.dual_dual])
    ((pushAndCtx K.dual A.dual B.dual).dual inDTsa_dual)

/-- `pullOrCtx` is cut-free (`hasCut = false`). -/
theorem hasCut_pullOrCtx (K : DTCtx) (A B : DTForm) : (pullOrCtx K A B).hasCut = false := by
  rw [pullOrCtx, DTDeriv.hasCut_castDeriv, DTDeriv.hasCut_dual, hasId_pushAndCtx]

/-- `pullOrCtx` is identity-free (`hasId = false`). -/
theorem hasId_pullOrCtx (K : DTCtx) (A B : DTForm) : (pullOrCtx K A B).hasId = false := by
  rw [pullOrCtx, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_pushAndCtx]

/-- **Negative Control `NC-B1` (`[BG22-E1]`):** the unguarded Lemma 5.3 step applying
`atomIntroRight a B` unconditionally at `K = (□ a 0), A = 1, B = 0` inserts an atomic cut on `a`,
whereas `pushAndCtx` produces a cut-free derivation on the identical endpoints. -/
theorem erratum_e1_lem53_cut_witness (a : Nat) :
    let dBroken : DTsaDeriv (.and (.atom a .one .zero) .zero) (.atom a (.and .one .zero) .zero) :=
      .hcompAnd (.form (.atom a .one .zero)) (atomIntroRight a .zero) ≫ᵥ
        dtRuleStep (.up .and (.atom a)) .one .zero .zero .one ≫ᵥ
        .hcompAtom a (.form (.and .one .zero)) (.eqStep (.andOneR .zero))
    dBroken.hasCutOn a = true ∧
    dBroken.hasCut = true ∧
    (pushAndCtx (.atomL a .hole .zero) .one .zero).hasCut = false := by
  dsimp only
  have h1 : (dtRuleStep (.up .and (.atom a)) .one .zero .zero .one).hasCutOn a = true := by
    simp [dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasCutOn, DTRuleKind.isCutOn,
      DTRuleKind.isCutTuple, dtNorm]
  have h3 : ((DTDeriv.hcompAnd (.form (.atom a .one .zero)) (atomIntroRight a .zero) ≫ᵥ
      dtRuleStep (.up .and (.atom a)) .one .zero .zero .one) ≫ᵥ
      .hcompAtom a (.form (.and .one .zero)) (.eqStep (.andOneR .zero))).hasCutOn a = true := by
    simp [dtRuleStep, DTDeriv.ruleStep, atomIntroRight, sksToDT, unitZeroToOneCompact,
      DTDeriv.syncComp, DTDeriv.hasCutOn, DTRuleKind.isCutOn, DTRuleKind.isCutTuple, dtNorm]
  have h4 : ((DTDeriv.hcompAnd (.form (.atom a .one .zero)) (atomIntroRight a .zero) ≫ᵥ
      dtRuleStep (.up .and (.atom a)) .one .zero .zero .one) ≫ᵥ
      .hcompAtom a (.form (.and .one .zero)) (.eqStep (.andOneR .zero))).hasCut = true :=
    (DTDeriv.hasCut_iff_exists_hasCutOn _).mpr ⟨a, h3⟩
  exact ⟨h3, h4, hasCut_pushAndCtx (.atomL a .hole .zero) .one .zero⟩

/-! ## Section 4: Subatomic Weakening Inside Decision Trees (Lemma 5.4 & `[BG22-E7]`) -/

private def dupOneZero (a : Nat) :
    DTsaDeriv (.atom a .one .zero) (.and (.atom a .one .zero) (.atom a .one .zero)) :=
  .eqStep (.symm (.congAtom a (.andOneR .one) .andZero)) ≫ᵥ
    dtRuleStep (.down .and (.atom a)) .one .one .zero .zero

private theorem hasCut_dupOneZero (a : Nat) : (dupOneZero a).hasCut = false := by
  simp [dupOneZero, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut]

private def dupZeroOne (a : Nat) :
    DTsaDeriv (.atom a .zero .one) (.and (.atom a .zero .one) (.atom a .zero .one)) :=
  .eqStep (.symm (.congAtom a .andZero (.andOneR .one))) ≫ᵥ
    dtRuleStep (.down .and (.atom a)) .zero .zero .one .one

private theorem hasCut_dupZeroOne (a : Nat) : (dupZeroOne a).hasCut = false := by
  simp [dupZeroOne, dtRuleStep, DTDeriv.hasCut_syncComp, DTDeriv.hasCut, DTRuleKind.isCut]

/-- **Lemma 5.4 (Left Decision-Tree Weakening `K{A} a C ⊢ K{A a B} a C`, `[BG22-E7]`):**
cut-free derivation extending `A` to `A a B` inside an arbitrary deep context `K` on the left
branch of `a`. -/
def dtWeakL (K : DTCtx) (a : Nat) (A B C : DTForm) :
    DTsaDeriv (.atom a (K.fill A) C) (.atom a (K.fill (.atom a A B)) C) :=
  let dup : DTsaDeriv (.and (K.fill A) (.atom a .one .zero))
      (.and (.and (K.fill A) (.atom a .one .zero)) (.atom a .one .zero)) :=
    .hcompAnd (.form (K.fill A)) (dupOneZero a) ≫ᵥ
      sksToDT (dtAndAssocR (K.fill A) (.atom a .one .zero) (.atom a .one .zero))
  let push := .hcompAnd (pushAndCtx K A (.atom a .one .zero)) (.form (.atom a .one .zero))
  let wk : DTsaDeriv (.and A (.atom a .one .zero)) (.atom a A B) :=
    .eqStep (.symm (.orZeroR (.and A (.atom a .one .zero)))) ≫ᵥ
      .hcompOr (.form (.and A (.atom a .one .zero)))
        (sksToDT (weakenFromZero (.and (.atom a .zero .one) B))) ≫ᵥ
      nestAtom a A B
  let liftK := .hcompAnd (DTDeriv.inCtx K wk) (.form (.atom a .one .zero))
  unnestAtom a (K.fill A) C ≫ᵥ
    .hcompOr (dup ≫ᵥ push ≫ᵥ liftK) (.form (.and (.atom a .zero .one) C)) ≫ᵥ
    nestAtom a (K.fill (.atom a A B)) C

/-- `dtWeakL` is cut-free (`hasCut = false`). -/
theorem hasCut_dtWeakL (K : DTCtx) (a : Nat) (A B C : DTForm) :
    (dtWeakL K a A B C).hasCut = false := by
  dsimp only [dtWeakL]
  have hAndR : (dtAndAssocR (K.fill A) (.atom a .one .zero) (.atom a .one .zero)).hasCut = false := by
    simp [dtAndAssocR, DTDeriv.hasCut, DTRuleKind.isCut]
  rw [DTDeriv.hasCut_syncComp, DTDeriv.hasCut_syncComp, hasCut_unnestAtom, hasCut_nestAtom]
  simp [DTDeriv.hasCut, DTDeriv.hasCut_syncComp, hasCut_dupOneZero, hAndR,
    hasCut_pushAndCtx, hasCut_weakenFromZero, hasCut_nestAtom]

/-- **Lemma 5.4 (Right Decision-Tree Weakening `C a K{A} ⊢ C a K{B a A}`, `[BG22-E7]`):**
cut-free derivation extending `A` to `B a A` inside an arbitrary deep context `K` on the right
branch of `a`. -/
def dtWeakR (K : DTCtx) (a : Nat) (C B A : DTForm) :
    DTsaDeriv (.atom a C (K.fill A)) (.atom a C (K.fill (.atom a B A))) :=
  let dup : DTsaDeriv (.and (.atom a .zero .one) (K.fill A))
      (.and (.atom a .zero .one) (.and (K.fill A) (.atom a .zero .one))) :=
    .hcompAnd (dupZeroOne a) (.form (K.fill A)) ≫ᵥ
      sksToDT (dtAndAssocL (.atom a .zero .one) (.atom a .zero .one) (K.fill A)) ≫ᵥ
      .hcompAnd (.form (.atom a .zero .one)) (sksToDT (dtAndComm (.atom a .zero .one) (K.fill A)))
  let push := .hcompAnd (.form (.atom a .zero .one)) (pushAndCtx K A (.atom a .zero .one))
  let wk : DTsaDeriv (.and A (.atom a .zero .one)) (.atom a B A) :=
    sksToDT (dtAndComm A (.atom a .zero .one)) ≫ᵥ
      .eqStep (.symm (.orZeroL (.and (.atom a .zero .one) A))) ≫ᵥ
      .hcompOr (sksToDT (weakenFromZero (.and B (.atom a .one .zero))))
        (.form (.and (.atom a .zero .one) A)) ≫ᵥ
      nestAtom a B A
  let liftK := .hcompAnd (.form (.atom a .zero .one)) (DTDeriv.inCtx K wk)
  unnestAtom a C (K.fill A) ≫ᵥ
    .hcompOr (.form (.and C (.atom a .one .zero))) (dup ≫ᵥ push ≫ᵥ liftK) ≫ᵥ
    nestAtom a C (K.fill (.atom a B A))

/-- `dtWeakR` is cut-free (`hasCut = false`). -/
theorem hasCut_dtWeakR (K : DTCtx) (a : Nat) (C B A : DTForm) :
    (dtWeakR K a C B A).hasCut = false := by
  dsimp only [dtWeakR]
  have hAndL : (dtAndAssocL (.atom a .zero .one) (.atom a .zero .one) (K.fill A)).hasCut = false := by
    simp [dtAndAssocL, DTDeriv.hasCut, DTRuleKind.isCut]
  have hComm1 : (dtAndComm (.atom a .zero .one) (K.fill A)).hasCut = false := by
    simp [dtAndComm, DTDeriv.hasCut, DTRuleKind.isCut]
  have hComm2 : (dtAndComm A (.atom a .zero .one)).hasCut = false := by
    simp [dtAndComm, DTDeriv.hasCut, DTRuleKind.isCut]
  rw [DTDeriv.hasCut_syncComp, DTDeriv.hasCut_syncComp, hasCut_unnestAtom, hasCut_nestAtom]
  simp [DTDeriv.hasCut, DTDeriv.hasCut_syncComp, hasCut_dupZeroOne, hAndL, hComm1, hComm2,
    hasCut_pushAndCtx, hasCut_weakenFromZero, hasCut_nestAtom]

/-! ## Section 5: Complete Atomic Projections (Definition 5.6 & `[BG22-E4]`) -/

/-- Left atomic projection `l_a(A)` of a formula (Definition 5.6): selects the left branch of
every occurrence of atom `a`. -/
def lproj (a : Nat) : DTForm → DTForm
  | .zero => .zero
  | .one => .one
  | .or A B => .or (lproj a A) (lproj a B)
  | .and A B => .and (lproj a A) (lproj a B)
  | .atom b A B => if b = a then lproj a A else .atom b (lproj a A) (lproj a B)

/-- Right atomic projection `r_a(A)` of a formula (Definition 5.6): selects the right branch of
every occurrence of atom `a`. -/
def rproj (a : Nat) : DTForm → DTForm
  | .zero => .zero
  | .one => .one
  | .or A B => .or (rproj a A) (rproj a B)
  | .and A B => .and (rproj a A) (rproj a B)
  | .atom b A B => if b = a then rproj a B else .atom b (rproj a A) (rproj a B)

/-- `lproj a (.atom a A B) = lproj a A`. -/
@[simp] theorem lproj_atom_eq (a : Nat) (A B : DTForm) : lproj a (.atom a A B) = lproj a A := by
  simp [lproj]

/-- `rproj a (.atom a A B) = rproj a B`. -/
@[simp] theorem rproj_atom_eq (a : Nat) (A B : DTForm) : rproj a (.atom a A B) = rproj a B := by
  simp [rproj]

/-- `lproj a (.atom b A B)` distributes when `b ≠ a`. -/
theorem lproj_atom_ne {a b : Nat} (h : b ≠ a) (A B : DTForm) :
    lproj a (.atom b A B) = .atom b (lproj a A) (lproj a B) := by
  simp [lproj, h]

/-- `rproj a (.atom b A B)` distributes when `b ≠ a`. -/
theorem rproj_atom_ne {a b : Nat} (h : b ≠ a) (A B : DTForm) :
    rproj a (.atom b A B) = .atom b (rproj a A) (rproj a B) := by
  simp [rproj, h]

/-- `lproj` preserves `DTEq` congruence (`A = B → l_a A = l_a B`). -/
theorem dtEq_lproj (a : Nat) {A B : DTForm} (h : DTEq A B) : DTEq (lproj a A) (lproj a B) := by
  induction h with
  | refl X => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congOr _ _ ih₁ ih₂ => exact .congOr ih₁ ih₂
  | congAnd _ _ ih₁ ih₂ => exact .congAnd ih₁ ih₂
  | congAtom b _ _ ih₁ ih₂ =>
      dsimp only [lproj]
      split
      · exact ih₁
      · exact .congAtom b ih₁ ih₂
  | orZeroR X => exact .orZeroR _
  | orZeroL X => exact .orZeroL _
  | andOneR X => exact .andOneR _
  | andOneL X => exact .andOneL _
  | andZero => exact .andZero
  | orOne => exact .orOne
  | atomZero b => dsimp only [lproj]; split <;> first | exact .refl .zero | exact .atomZero b
  | atomOne b => dsimp only [lproj]; split <;> first | exact .refl .one | exact .atomOne b

/-- `rproj` preserves `DTEq` congruence (`A = B → r_a A = r_a B`). -/
theorem dtEq_rproj (a : Nat) {A B : DTForm} (h : DTEq A B) : DTEq (rproj a A) (rproj a B) := by
  induction h with
  | refl X => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂
  | congOr _ _ ih₁ ih₂ => exact .congOr ih₁ ih₂
  | congAnd _ _ ih₁ ih₂ => exact .congAnd ih₁ ih₂
  | congAtom b _ _ ih₁ ih₂ =>
      dsimp only [rproj]
      split
      · exact ih₂
      · exact .congAtom b ih₁ ih₂
  | orZeroR X => exact .orZeroR _
  | orZeroL X => exact .orZeroL _
  | andOneR X => exact .andOneR _
  | andOneL X => exact .andOneL _
  | andZero => exact .andZero
  | orOne => exact .orOne
  | atomZero b => dsimp only [rproj]; split <;> first | exact .refl .zero | exact .atomZero b
  | atomOne b => dsimp only [rproj]; split <;> first | exact .refl .one | exact .atomOne b

/-- Atom `a` never appears in `lproj a A`. -/
@[simp] theorem hasAtom_lproj_self (a : Nat) : ∀ A : DTForm, (lproj a A).hasAtom a = false
  | .zero | .one => rfl
  | .or A B | .and A B => by
      simp [lproj, DTForm.hasAtom, hasAtom_lproj_self a A, hasAtom_lproj_self a B]
  | .atom b A B => by
      dsimp only [lproj]
      split
      · exact hasAtom_lproj_self a A
      · rename_i hne
        have hba : (b == a) = false := beq_false_of_ne hne
        simp [DTForm.hasAtom, hba, hasAtom_lproj_self a A, hasAtom_lproj_self a B]

/-- Atom `a` never appears in `rproj a A`. -/
@[simp] theorem hasAtom_rproj_self (a : Nat) : ∀ A : DTForm, (rproj a A).hasAtom a = false
  | .zero | .one => rfl
  | .or A B | .and A B => by
      simp [rproj, DTForm.hasAtom, hasAtom_rproj_self a A, hasAtom_rproj_self a B]
  | .atom b A B => by
      dsimp only [rproj]
      split
      · exact hasAtom_rproj_self a B
      · rename_i hne
        have hba : (b == a) = false := beq_false_of_ne hne
        simp [DTForm.hasAtom, hba, hasAtom_rproj_self a A, hasAtom_rproj_self a B]

/-- Any atom remaining in `lproj a A` differs from `a` and occurred in `A`. -/
theorem hasAtom_lproj_imp (a x : Nat) :
    ∀ A : DTForm, (lproj a A).hasAtom x = true → A.hasAtom x = true ∧ x ≠ a
  | .zero, h | .one, h => by simp [lproj, DTForm.hasAtom] at h
  | .or A B, h | .and A B, h => by
      simp only [lproj, DTForm.hasAtom, Bool.or_eq_true] at h
      rcases h with hA | hB
      · obtain ⟨h1, h2⟩ := hasAtom_lproj_imp a x A hA
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
      · obtain ⟨h1, h2⟩ := hasAtom_lproj_imp a x B hB
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
  | .atom b A B, h => by
      dsimp only [lproj] at h
      split at h
      · obtain ⟨h1, h2⟩ := hasAtom_lproj_imp a x A h
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
      · rename_i hba
        simp only [DTForm.hasAtom, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (rfl | hA) | hB
        · exact ⟨by simp [DTForm.hasAtom], hba⟩
        · obtain ⟨h1, h2⟩ := hasAtom_lproj_imp a x A hA
          exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
        · obtain ⟨h1, h2⟩ := hasAtom_lproj_imp a x B hB
          exact ⟨by simp [DTForm.hasAtom, h1], h2⟩

/-- Any atom remaining in `rproj a A` differs from `a` and occurred in `A`. -/
theorem hasAtom_rproj_imp (a x : Nat) :
    ∀ A : DTForm, (rproj a A).hasAtom x = true → A.hasAtom x = true ∧ x ≠ a
  | .zero, h | .one, h => by simp [rproj, DTForm.hasAtom] at h
  | .or A B, h | .and A B, h => by
      simp only [rproj, DTForm.hasAtom, Bool.or_eq_true] at h
      rcases h with hA | hB
      · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x A hA
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
      · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x B hB
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
  | .atom b A B, h => by
      dsimp only [rproj] at h
      split at h
      · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x B h
        exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
      · rename_i hba
        simp only [DTForm.hasAtom, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (rfl | hA) | hB
        · exact ⟨by simp [DTForm.hasAtom], hba⟩
        · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x A hA
          exact ⟨by simp [DTForm.hasAtom, h1], h2⟩
        · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x B hB
          exact ⟨by simp [DTForm.hasAtom, h1], h2⟩

/-- If `a` does not occur in `A`, then `lproj a A = A`. -/
@[simp] theorem lproj_of_hasAtom_false (a : Nat) :
    ∀ A : DTForm, A.hasAtom a = false → lproj a A = A
  | .zero, _ | .one, _ => rfl
  | .or A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [lproj, lproj_of_hasAtom_false a A h.1, lproj_of_hasAtom_false a B h.2]
  | .and A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [lproj, lproj_of_hasAtom_false a A h.1, lproj_of_hasAtom_false a B h.2]
  | .atom b A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      simp [lproj, h.1.1, lproj_of_hasAtom_false a A h.1.2, lproj_of_hasAtom_false a B h.2]

/-- If `a` does not occur in `A`, then `rproj a A = A`. -/
@[simp] theorem rproj_of_hasAtom_false (a : Nat) :
    ∀ A : DTForm, A.hasAtom a = false → rproj a A = A
  | .zero, _ | .one, _ => rfl
  | .or A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [rproj, rproj_of_hasAtom_false a A h.1, rproj_of_hasAtom_false a B h.2]
  | .and A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [rproj, rproj_of_hasAtom_false a A h.1, rproj_of_hasAtom_false a B h.2]
  | .atom b A B, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      simp [rproj, h.1.1, rproj_of_hasAtom_false a A h.1.2, rproj_of_hasAtom_false a B h.2]

/-- `unitSize (lproj a A) ≤ unitSize A`. -/
theorem unitSize_lproj_le (a : Nat) : ∀ A : DTForm, (lproj a A).unitSize ≤ A.unitSize
  | .zero | .one => Nat.le_refl 1
  | .or A B | .and A B => by
      have hA := unitSize_lproj_le a A
      have hB := unitSize_lproj_le a B
      simp only [lproj, DTForm.unitSize]; omega
  | .atom b A B => by
      have hA := unitSize_lproj_le a A
      have hB := unitSize_lproj_le a B
      dsimp only [lproj]
      split
      · simp only [DTForm.unitSize]; omega
      · simp only [DTForm.unitSize]; omega

/-- `unitSize (rproj a A) ≤ unitSize A`. -/
theorem unitSize_rproj_le (a : Nat) : ∀ A : DTForm, (rproj a A).unitSize ≤ A.unitSize
  | .zero | .one => Nat.le_refl 1
  | .or A B | .and A B => by
      have hA := unitSize_rproj_le a A
      have hB := unitSize_rproj_le a B
      simp only [rproj, DTForm.unitSize]; omega
  | .atom b A B => by
      have hA := unitSize_rproj_le a A
      have hB := unitSize_rproj_le a B
      dsimp only [rproj]
      split
      · simp only [DTForm.unitSize]; omega
      · simp only [DTForm.unitSize]; omega

/-- `lproj a A` agrees semantically with setting atom `a` to `false`. -/
theorem eval_lproj (a : Nat) (X : Nat → Bool) :
    ∀ A : DTForm, (lproj a A).eval X = A.eval (fun k => if k = a then false else X k)
  | .zero | .one => rfl
  | .or A B => by simp [lproj, DTForm.eval, eval_lproj a X A, eval_lproj a X B]
  | .and A B => by simp [lproj, DTForm.eval, eval_lproj a X A, eval_lproj a X B]
  | .atom b A B => by
      dsimp only [lproj]
      split
      · rename_i h; rw [h]; simp [DTForm.eval, eval_lproj a X A]
      · rename_i h; simp [DTForm.eval, h, eval_lproj a X A, eval_lproj a X B]

/-- `rproj a A` agrees semantically with setting atom `a` to `true`. -/
theorem eval_rproj (a : Nat) (X : Nat → Bool) :
    ∀ A : DTForm, (rproj a A).eval X = A.eval (fun k => if k = a then true else X k)
  | .zero | .one => rfl
  | .or A B => by simp [rproj, DTForm.eval, eval_rproj a X A, eval_rproj a X B]
  | .and A B => by simp [rproj, DTForm.eval, eval_rproj a X A, eval_rproj a X B]
  | .atom b A B => by
      dsimp only [rproj]
      split
      · rename_i h; rw [h]; simp [DTForm.eval, eval_rproj a X B]
      · rename_i h; simp [DTForm.eval, h, eval_rproj a X A, eval_rproj a X B]

/-- Non-identity switch step `X ∧ Y ⊢ X ∨ Y` used for `r_a` on `a ∨^` and `∧ aˇ` (`[BG22-E4]`). -/
def projSwitchAndToOr (X Y : DTForm) : DTsaDeriv (.and X Y) (.or X Y) :=
  .eqStep (.symm (.congAnd (.orZeroL X) (.orZeroL Y))) ≫ᵥ
    dtRuleStep (.down .or .and) .zero X .zero Y ≫ᵥ
    .eqStep (.trans (.congOr .andZero (.refl _)) (.orZeroL (.or X Y)))

private theorem hasAtomDeriv_projSwitchAndToOr (x : Nat) (X Y : DTForm) :
    (projSwitchAndToOr X Y).hasAtomDeriv x = true → X.hasAtom x = true ∨ Y.hasAtom x = true := by
  intro h
  dsimp only [projSwitchAndToOr] at h
  rcases hasAtomDeriv_syncComp_imp x _ _ h with h12 | h3
  · rcases hasAtomDeriv_syncComp_imp x _ _ h12 with h1 | h2
    · simp only [DTDeriv.eqStep, DTDeriv.hasAtomDeriv, DTForm.hasAtom, Bool.or_eq_true,
        Bool.false_eq_true, false_or] at h1
      rcases h1 with h1 | h1 <;> exact h1
    · simp only [dtRuleStep, DTDeriv.ruleStep] at h2
      rw [hasAtomDeriv_inferRule_eq] at h2
      simp only [DTDeriv.hasAtomDeriv, ruleHasAtom, DTForm.hasAtom,
        Bool.or_eq_true, Bool.false_eq_true, false_or, or_false] at h2
      cases hX : X.hasAtom x <;> cases hY : Y.hasAtom x <;> simp_all
  · simp only [DTDeriv.eqStep, DTDeriv.hasAtomDeriv, DTForm.hasAtom, Bool.or_eq_true,
      Bool.false_eq_true, false_or] at h3
    rcases h3 with h3 | h3 <;> exact h3

/-- Project a single subatomic rule instance `(r, P, Q, R, T)` along `l_a` (`[BG22-E4]`):
every `a`-involving rule maps to an exact formula identity, while non-`a` rules persist. -/
def projLStep (a : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    DTsaDeriv (lproj a (r.prem P Q R T)) (lproj a (r.concl P Q R T)) :=
  match r with
  | .up .or .or => dtRuleStep (.up .or .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .up .or .and => dtRuleStep (.up .or .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .up .and .or => dtRuleStep (.up .and .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .up .and .and => dtRuleStep (.up .and .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .down .or .or => dtRuleStep (.down .or .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .down .or .and => dtRuleStep (.down .or .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .down .and .or => dtRuleStep (.down .and .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .down .and .and => dtRuleStep (.down .and .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T)
  | .up (.atom b) .or =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.up (.atom b) .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .up (.atom b) .and =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.up (.atom b) .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .down .or (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.down .or (.atom b)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .down .and (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.down .and (.atom b)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .up .or (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.up .or (.atom b)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .up .and (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.up .and (.atom b)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .down (.atom b) .or =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.down (.atom b) .or) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .down (.atom b) .and =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [lproj])
      else
        castFrom (dtRuleStep (.down (.atom b) .and) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, h]) (by simp [lproj, h])
  | .up (.atom b) (.atom c) =>
      if hb : b = a then
        castEqRight (.form _) (by rw [hb]; by_cases hc : c = a <;> simp [lproj, hc])
      else if hc : c = a then
        castEqRight (.form _) (by rw [hc]; simp [lproj, hb])
      else
        castFrom
          (dtRuleStep (.up (.atom b) (.atom c)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, hb, hc]) (by simp [lproj, hb, hc])
  | .down (.atom b) (.atom c) =>
      if hb : b = a then
        castEqRight (.form _) (by rw [hb]; by_cases hc : c = a <;> simp [lproj, hc])
      else if hc : c = a then
        castEqRight (.form _) (by rw [hc]; simp [lproj, hb])
      else
        castFrom
          (dtRuleStep (.down (.atom b) (.atom c)) (lproj a P) (lproj a Q) (lproj a R) (lproj a T))
          (by simp [lproj, hb, hc]) (by simp [lproj, hb, hc])

/-- Project a single subatomic rule instance `(r, P, Q, R, T)` along `r_a` (`[BG22-E4]`):
`a ∨^` and `∧ aˇ` map to `projSwitchAndToOr` (`∨∧ˇ`), remaining `a`-rules map to identities,
and non-`a` rules persist. -/
def projRStep (a : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    DTsaDeriv (rproj a (r.prem P Q R T)) (rproj a (r.concl P Q R T)) :=
  match r with
  | .up .or .or => dtRuleStep (.up .or .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .up .or .and => dtRuleStep (.up .or .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .up .and .or => dtRuleStep (.up .and .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .up .and .and => dtRuleStep (.up .and .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .down .or .or => dtRuleStep (.down .or .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .down .or .and => dtRuleStep (.down .or .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .down .and .or => dtRuleStep (.down .and .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .down .and .and => dtRuleStep (.down .and .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T)
  | .up (.atom b) .or =>
      if h : b = a then
        castFrom (projSwitchAndToOr (rproj a R) (rproj a T))
          (by rw [h]; simp [rproj]) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.up (.atom b) .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .up (.atom b) .and =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.up (.atom b) .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .down .or (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.down .or (.atom b)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .down .and (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.down .and (.atom b)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .up .or (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.up .or (.atom b)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .up .and (.atom b) =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.up .and (.atom b)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .down (.atom b) .or =>
      if h : b = a then
        castEqRight (.form _) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.down (.atom b) .or) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .down (.atom b) .and =>
      if h : b = a then
        castFrom (projSwitchAndToOr (rproj a Q) (rproj a T))
          (by rw [h]; simp [rproj]) (by rw [h]; simp [rproj])
      else
        castFrom (dtRuleStep (.down (.atom b) .and) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, h]) (by simp [rproj, h])
  | .up (.atom b) (.atom c) =>
      if hb : b = a then
        castEqRight (.form _) (by rw [hb]; by_cases hc : c = a <;> simp [rproj, hc])
      else if hc : c = a then
        castEqRight (.form _) (by rw [hc]; simp [rproj, hb])
      else
        castFrom
          (dtRuleStep (.up (.atom b) (.atom c)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, hb, hc]) (by simp [rproj, hb, hc])
  | .down (.atom b) (.atom c) =>
      if hb : b = a then
        castEqRight (.form _) (by rw [hb]; by_cases hc : c = a <;> simp [rproj, hc])
      else if hc : c = a then
        castEqRight (.form _) (by rw [hc]; simp [rproj, hb])
      else
        castFrom
          (dtRuleStep (.down (.atom b) (.atom c)) (rproj a P) (rproj a Q) (rproj a R) (rproj a T))
          (by simp [rproj, hb, hc]) (by simp [rproj, hb, hc])

private theorem hasAtom_prem_imp (x : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    (r.prem P Q R T).hasAtom x = true →
    ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true := by
  intro h
  cases hP : P.hasAtom x <;> cases hQ : Q.hasAtom x <;>
  cases hR : R.hasAtom x <;> cases hT : T.hasAtom x <;>
  cases r with
  | up α β | down α β =>
      cases α <;> cases β <;>
        (simp_all [DTRuleKind.prem, ruleHasAtom, DTForm.hasAtom]; try exact h.symm)

private theorem hasAtom_concl_imp (x : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    (r.concl P Q R T).hasAtom x = true →
    ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true := by
  intro h
  cases hP : P.hasAtom x <;> cases hQ : Q.hasAtom x <;>
  cases hR : R.hasAtom x <;> cases hT : T.hasAtom x <;>
  cases r with
  | up α β | down α β =>
      cases α <;> cases β <;>
        (simp_all [DTRuleKind.concl, ruleHasAtom, DTForm.hasAtom]; try exact h.symm)

private theorem hasAtomDeriv_dtRuleStep_lproj (a x : Nat) (r : DTRuleKind)
    (hr : ruleHasAtom a r = false) (P Q R T : DTForm) :
    (dtRuleStep r (lproj a P) (lproj a Q) (lproj a R) (lproj a T)).hasAtomDeriv x = true →
    x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true) := by
  intro hx
  simp only [dtRuleStep, DTDeriv.ruleStep] at hx
  rw [hasAtomDeriv_inferRule_eq] at hx
  simp only [DTDeriv.hasAtomDeriv, Bool.or_eq_true] at hx
  have h1 : ∀ h : ruleHasAtom x r = true, x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨
      Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) := fun h =>
    ⟨(fun heq => by subst heq; rw [h] at hr; cases hr), Or.inl h⟩
  have hP' : (lproj a P).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨hp, hne⟩ := hasAtom_lproj_imp a x P h; ⟨hne, Or.inr (Or.inl hp)⟩
  have hQ' : (lproj a Q).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨hq, hne⟩ := hasAtom_lproj_imp a x Q h; ⟨hne, Or.inr (Or.inr (Or.inl hq))⟩
  have hR' : (lproj a R).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h =>
      let ⟨hr', hne⟩ := hasAtom_lproj_imp a x R h; ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl hr')))⟩
  have hT' : (lproj a T).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨ht, hne⟩ := hasAtom_lproj_imp a x T h; ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ht)))⟩
  rcases hx with ((((((h0 | hP) | hQ) | hR) | hT) | hPrem) | hConcl)
  · exact h1 h0
  · exact hP' hP
  · exact hQ' hQ
  · exact hR' hR
  · exact hT' hT
  · rcases hasAtom_prem_imp x r _ _ _ _ hPrem with hr0 | hP | hQ | hR | hT
    · exact h1 hr0
    · exact hP' hP
    · exact hQ' hQ
    · exact hR' hR
    · exact hT' hT
  · rcases hasAtom_concl_imp x r _ _ _ _ hConcl with hr0 | hP | hQ | hR | hT
    · exact h1 hr0
    · exact hP' hP
    · exact hQ' hQ
    · exact hR' hR
    · exact hT' hT

private theorem hasAtomDeriv_dtRuleStep_rproj (a x : Nat) (r : DTRuleKind)
    (hr : ruleHasAtom a r = false) (P Q R T : DTForm) :
    (dtRuleStep r (rproj a P) (rproj a Q) (rproj a R) (rproj a T)).hasAtomDeriv x = true →
    x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true) := by
  intro hx
  simp only [dtRuleStep, DTDeriv.ruleStep] at hx
  rw [hasAtomDeriv_inferRule_eq] at hx
  simp only [DTDeriv.hasAtomDeriv, Bool.or_eq_true] at hx
  have h1 : ∀ h : ruleHasAtom x r = true, x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨
      Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) := fun h =>
    ⟨(fun heq => by subst heq; rw [h] at hr; cases hr), Or.inl h⟩
  have hP' : (rproj a P).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨hp, hne⟩ := hasAtom_rproj_imp a x P h; ⟨hne, Or.inr (Or.inl hp)⟩
  have hQ' : (rproj a Q).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨hq, hne⟩ := hasAtom_rproj_imp a x Q h; ⟨hne, Or.inr (Or.inr (Or.inl hq))⟩
  have hR' : (rproj a R).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h =>
      let ⟨hr', hne⟩ := hasAtom_rproj_imp a x R h; ⟨hne, Or.inr (Or.inr (Or.inr (Or.inl hr')))⟩
  have hT' : (rproj a T).hasAtom x = true → x ≠ a ∧ (ruleHasAtom x r = true ∨
      P.hasAtom x = true ∨ Q.hasAtom x = true ∨ R.hasAtom x = true ∨ T.hasAtom x = true) :=
    fun h => let ⟨ht, hne⟩ := hasAtom_rproj_imp a x T h; ⟨hne, Or.inr (Or.inr (Or.inr (Or.inr ht)))⟩
  rcases hx with ((((((h0 | hP) | hQ) | hR) | hT) | hPrem) | hConcl)
  · exact h1 h0
  · exact hP' hP
  · exact hQ' hQ
  · exact hR' hR
  · exact hT' hT
  · rcases hasAtom_prem_imp x r _ _ _ _ hPrem with hr0 | hP | hQ | hR | hT
    · exact h1 hr0
    · exact hP' hP
    · exact hQ' hQ
    · exact hR' hR
    · exact hT' hT
  · rcases hasAtom_concl_imp x r _ _ _ _ hConcl with hr0 | hP | hQ | hR | hT
    · exact h1 hr0
    · exact hP' hP
    · exact hQ' hQ
    · exact hR' hR
    · exact hT' hT

private theorem hasAtomDeriv_form_lproj_imp (a x : Nat) (A : DTForm)
    (h : (DTDeriv.form (S := DTRuleKind.inDTsa) (lproj a A)).hasAtomDeriv x = true) :
    x ≠ a ∧ A.hasAtom x = true := by
  have h' := hasAtom_lproj_imp a x A h
  exact ⟨h'.2, h'.1⟩

private theorem hasAtomDeriv_form_rproj_imp (a x : Nat) (A : DTForm)
    (h : (DTDeriv.form (S := DTRuleKind.inDTsa) (rproj a A)).hasAtomDeriv x = true) :
    x ≠ a ∧ A.hasAtom x = true := by
  have h' := hasAtom_rproj_imp a x A h
  exact ⟨h'.2, h'.1⟩

private theorem hasAtomDeriv_projLStep_imp (a x : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    (projLStep a r P Q R T).hasAtomDeriv x = true →
    x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true) := by
  intro hx
  cases r with
  | up α β =>
      cases α <;> cases β <;> dsimp only [projLStep] at hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up .or (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up .and (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) .or) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) .and) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx
        · simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) (.atom _)) P Q R T ha⟩
        · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
            exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) (.atom _)) P Q R T ha⟩
          · rename_i hne1 hne2
            exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne1, hne2]) P Q R T hx
  | down β α =>
      cases β <;> cases α <;> dsimp only [projLStep] at hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down .or (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_lproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down .and (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) .or) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) .and) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx
        · simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) (.atom _)) P Q R T ha⟩
        · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_lproj_imp a x _ hx
            exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) (.atom _)) P Q R T ha⟩
          · rename_i hne1 hne2
            exact hasAtomDeriv_dtRuleStep_lproj a x _ (by simp [ruleHasAtom, hne1, hne2]) P Q R T hx

private theorem hasAtomDeriv_projRStep_imp (a x : Nat) (r : DTRuleKind) (P Q R T : DTForm) :
    (projRStep a r P Q R T).hasAtomDeriv x = true →
    x ≠ a ∧ (ruleHasAtom x r = true ∨ P.hasAtom x = true ∨ Q.hasAtom x = true ∨
      R.hasAtom x = true ∨ T.hasAtom x = true) := by
  intro hx
  cases r with
  | up α β =>
      cases α <;> cases β <;> dsimp only [projRStep] at hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up .or (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up .and (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · rcases hasAtomDeriv_projSwitchAndToOr x (rproj a R) (rproj a T) hx with hR | hT
          · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x R hR
            exact ⟨h2, Or.inr (Or.inr (Or.inr (Or.inl h1)))⟩
          · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x T hT
            exact ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr h1)))⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) .and) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx
        · simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) (.atom _)) P Q R T ha⟩
        · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
            exact ⟨hne, hasAtom_prem_imp x (.up (.atom _) (.atom _)) P Q R T ha⟩
          · rename_i hne1 hne2
            exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne1, hne2]) P Q R T hx
  | down β α =>
      cases β <;> cases α <;> dsimp only [projRStep] at hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down .or (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · exact hasAtomDeriv_dtRuleStep_rproj a x _ rfl P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down .and (.atom _)) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) .or) P Q R T ha⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
        · rcases hasAtomDeriv_projSwitchAndToOr x (rproj a Q) (rproj a T) hx with hQ | hT
          · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x Q hQ
            exact ⟨h2, Or.inr (Or.inr (Or.inl h1))⟩
          · obtain ⟨h1, h2⟩ := hasAtom_rproj_imp a x T hT
            exact ⟨h2, Or.inr (Or.inr (Or.inr (Or.inr h1)))⟩
        · rename_i hne
          exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne]) P Q R T hx
      · split at hx
        · simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
          exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) (.atom _)) P Q R T ha⟩
        · split at hx <;> simp only [hasAtomDeriv_castEqRight, hasAtomDeriv_castFrom] at hx
          · obtain ⟨hne, ha⟩ := hasAtomDeriv_form_rproj_imp a x _ hx
            exact ⟨hne, hasAtom_prem_imp x (.down (.atom _) (.atom _)) P Q R T ha⟩
          · rename_i hne1 hne2
            exact hasAtomDeriv_dtRuleStep_rproj a x _ (by simp [ruleHasAtom, hne1, hne2]) P Q R T hx

/-- **Definition 5.6 (Left Atomic Projection of Derivations `l_a(φ)`):** maps any `DTsa`
derivation `A ⊢ B` to a `DTsa` derivation `l_a(A) ⊢ l_a(B)` free of atom `a`. -/
def projL (a : Nat) : {A B : DTForm} → DTsaDeriv A B → DTsaDeriv (lproj a A) (lproj a B)
  | _, _, .form A => .form (lproj a A)
  | _, _, .inferEq ψ heq χ => .inferEq (projL a ψ) (dtEq_lproj a heq) (projL a χ)
  | _, _, .inferRule r _ P Q R T ψ χ => (projL a ψ ≫ᵥ projLStep a r P Q R T) ≫ᵥ projL a χ
  | _, _, .hcompOr ψ χ => .hcompOr (projL a ψ) (projL a χ)
  | _, _, .hcompAnd ψ χ => .hcompAnd (projL a ψ) (projL a χ)
  | _, _, .hcompAtom b ψ χ =>
      if h : b = a then
        DTDeriv.castDeriv (by subst h; simp [lproj]) (by subst h; simp [lproj]) (projL a ψ)
      else
        DTDeriv.castDeriv (by simp [lproj, h]) (by simp [lproj, h])
          (.hcompAtom b (projL a ψ) (projL a χ))

/-- **Definition 5.6 (Right Atomic Projection of Derivations `r_a(φ)`):** maps any `DTsa`
derivation `A ⊢ B` to a `DTsa` derivation `r_a(A) ⊢ r_a(B)` free of atom `a`. -/
def projR (a : Nat) : {A B : DTForm} → DTsaDeriv A B → DTsaDeriv (rproj a A) (rproj a B)
  | _, _, .form A => .form (rproj a A)
  | _, _, .inferEq ψ heq χ => .inferEq (projR a ψ) (dtEq_rproj a heq) (projR a χ)
  | _, _, .inferRule r _ P Q R T ψ χ => (projR a ψ ≫ᵥ projRStep a r P Q R T) ≫ᵥ projR a χ
  | _, _, .hcompOr ψ χ => .hcompOr (projR a ψ) (projR a χ)
  | _, _, .hcompAnd ψ χ => .hcompAnd (projR a ψ) (projR a χ)
  | _, _, .hcompAtom b ψ χ =>
      if h : b = a then
        DTDeriv.castDeriv (by subst h; simp [rproj]) (by subst h; simp [rproj]) (projR a χ)
      else
        DTDeriv.castDeriv (by simp [rproj, h]) (by simp [rproj, h])
          (.hcompAtom b (projR a ψ) (projR a χ))

/-- Every atom appearing in `projL a d` differs from `a` and already appeared in `d`. -/
theorem hasAtomDeriv_projL_imp (a x : Nat) :
    {A B : DTForm} → (d : DTsaDeriv A B) →
    (projL a d).hasAtomDeriv x = true → d.hasAtomDeriv x = true ∧ x ≠ a
  | _, _, .form A, h => hasAtom_lproj_imp a x A h
  | _, _, .inferEq ψ _ χ, h => by
      simp only [projL, DTDeriv.hasAtomDeriv, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x ψ h1
        exact ⟨Or.inl hd, hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x χ h2
        exact ⟨Or.inr hd, hne⟩
  | _, _, .inferRule r _ P Q R T ψ χ, h => by
      dsimp only [projL] at h
      rcases hasAtomDeriv_syncComp_imp x _ _ h with h12 | hχ
      · rcases hasAtomDeriv_syncComp_imp x _ _ h12 with hψ | hr
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x ψ hψ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
        · obtain ⟨hne, hor⟩ := hasAtomDeriv_projLStep_imp a x r P Q R T hr
          exact ⟨by
            rcases hor with hr' | hP | hQ | hR | hT
            · simp [hasAtomDeriv_inferRule_eq, hr']
            · simp [hasAtomDeriv_inferRule_eq, hP]
            · simp [hasAtomDeriv_inferRule_eq, hQ]
            · simp [hasAtomDeriv_inferRule_eq, hR]
            · simp [hasAtomDeriv_inferRule_eq, hT], hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x χ hχ
        exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
  | _, _, .hcompOr ψ χ, h | _, _, .hcompAnd ψ χ, h => by
      simp only [projL, DTDeriv.hasAtomDeriv, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x ψ h1
        exact ⟨Or.inl hd, hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x χ h2
        exact ⟨Or.inr hd, hne⟩
  | _, _, .hcompAtom b ψ χ, h => by
      dsimp only [projL] at h
      split at h
      · simp only [hasAtomDeriv_castDeriv] at h
        obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x ψ h
        exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
      · rename_i hba
        simp only [hasAtomDeriv_castDeriv, DTDeriv.hasAtomDeriv, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (rfl | hψ) | hχ
        · exact ⟨by simp [DTDeriv.hasAtomDeriv], hba⟩
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x ψ hψ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a x χ hχ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩

/-- Every atom appearing in `projR a d` differs from `a` and already appeared in `d`. -/
theorem hasAtomDeriv_projR_imp (a x : Nat) :
    {A B : DTForm} → (d : DTsaDeriv A B) →
    (projR a d).hasAtomDeriv x = true → d.hasAtomDeriv x = true ∧ x ≠ a
  | _, _, .form A, h => hasAtom_rproj_imp a x A h
  | _, _, .inferEq ψ _ χ, h => by
      simp only [projR, DTDeriv.hasAtomDeriv, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x ψ h1
        exact ⟨Or.inl hd, hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x χ h2
        exact ⟨Or.inr hd, hne⟩
  | _, _, .inferRule r _ P Q R T ψ χ, h => by
      dsimp only [projR] at h
      rcases hasAtomDeriv_syncComp_imp x _ _ h with h12 | hχ
      · rcases hasAtomDeriv_syncComp_imp x _ _ h12 with hψ | hr
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x ψ hψ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
        · obtain ⟨hne, hor⟩ := hasAtomDeriv_projRStep_imp a x r P Q R T hr
          exact ⟨by
            rcases hor with hr' | hP | hQ | hR | hT
            · simp [hasAtomDeriv_inferRule_eq, hr']
            · simp [hasAtomDeriv_inferRule_eq, hP]
            · simp [hasAtomDeriv_inferRule_eq, hQ]
            · simp [hasAtomDeriv_inferRule_eq, hR]
            · simp [hasAtomDeriv_inferRule_eq, hT], hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x χ hχ
        exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
  | _, _, .hcompOr ψ χ, h | _, _, .hcompAnd ψ χ, h => by
      simp only [projR, DTDeriv.hasAtomDeriv, Bool.or_eq_true] at h ⊢
      rcases h with h1 | h2
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x ψ h1
        exact ⟨Or.inl hd, hne⟩
      · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x χ h2
        exact ⟨Or.inr hd, hne⟩
  | _, _, .hcompAtom b ψ χ, h => by
      dsimp only [projR] at h
      split at h
      · simp only [hasAtomDeriv_castDeriv] at h
        obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x χ h
        exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
      · rename_i hba
        simp only [hasAtomDeriv_castDeriv, DTDeriv.hasAtomDeriv, Bool.or_eq_true, beq_iff_eq] at h
        rcases h with (rfl | hψ) | hχ
        · exact ⟨by simp [DTDeriv.hasAtomDeriv], hba⟩
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x ψ hψ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩
        · obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a x χ hχ
          exact ⟨by simp [DTDeriv.hasAtomDeriv, hd], hne⟩

/-- `projL a d` has strictly zero occurrences of atom `a` (`hasCutOn a = false`). -/
theorem hasCutOn_projL_self (a : Nat) {A B : DTForm} (d : DTsaDeriv A B) :
    (projL a d).hasCutOn a = false := by
  cases h : (projL a d).hasCutOn a
  · rfl
  · have ha := DTDeriv.hasAtomDeriv_of_hasCutOn a _ h
    exact False.elim ((hasAtomDeriv_projL_imp a a d ha).2 rfl)

/-- `projR a d` has strictly zero occurrences of atom `a` (`hasCutOn a = false`). -/
theorem hasCutOn_projR_self (a : Nat) {A B : DTForm} (d : DTsaDeriv A B) :
    (projR a d).hasCutOn a = false := by
  cases h : (projR a d).hasCutOn a
  · rfl
  · have ha := DTDeriv.hasAtomDeriv_of_hasCutOn a _ h
    exact False.elim ((hasAtomDeriv_projR_imp a a d ha).2 rfl)

/-! ## Section 6: Cut-Free Merge `(l_a A) a (r_a A) ⊢ A` (Lemma 5.8 & `[BG22-E5]`) -/

private def weakHoleL (a : Nat) (A B C : DTForm) :
    DTsaDeriv (.atom a A C) (.atom a (.atom a A B) C) :=
  dtWeakL .hole a A B C

private theorem hasCut_weakHoleL (a : Nat) (A B C : DTForm) :
    (weakHoleL a A B C).hasCut = false :=
  hasCut_dtWeakL .hole a A B C

private def weakHoleR (a : Nat) (C B A : DTForm) :
    DTsaDeriv (.atom a C A) (.atom a C (.atom a B A)) :=
  dtWeakR .hole a C B A

private theorem hasCut_weakHoleR (a : Nat) (C B A : DTForm) :
    (weakHoleR a C B A).hasCut = false :=
  hasCut_dtWeakR .hole a C B A

/-- **Lemma 5.8 (Cut-Free Projection Merge `(l_a A) a (r_a A) ⊢ A`, `[BG22-E5]`):**
handles all formula constructors including nested `a` via Lemma 5.4 (`dtWeakL` / `dtWeakR`),
and reduces directly by `.form` when neither child of `A = B a C` mentions `a`. -/
def mergeProjCutFree (a : Nat) : (A : DTForm) → DTsaDeriv (.atom a (lproj a A) (rproj a A)) A
  | .zero => .eqStep (.atomZero a)
  | .one => .eqStep (.atomOne a)
  | .or B C =>
      .inferRule (.down .or (.atom a)) rfl (lproj a B) (lproj a C) (rproj a B) (rproj a C)
        (.form _) (.hcompOr (mergeProjCutFree a B) (mergeProjCutFree a C))
  | .and B C =>
      .inferRule (.down .and (.atom a)) rfl (lproj a B) (lproj a C) (rproj a B) (rproj a C)
        (.form _) (.hcompAnd (mergeProjCutFree a B) (mergeProjCutFree a C))
  | .atom b B C =>
      if hba : b = a then
        if hno : (B.hasAtom a || C.hasAtom a) = false then
          let hBC : B.hasAtom a = false ∧ C.hasAtom a = false := by
            simpa [Bool.or_eq_false_iff] using hno
          castFrom (.form (.atom a B C))
            (by rw [hba]; simp [lproj, rproj, lproj_of_hasAtom_false a B hBC.1,
              rproj_of_hasAtom_false a C hBC.2])
            (by rw [hba])
        else
          let d1 := weakHoleL a (lproj a B) (rproj a B) (rproj a C)
          let d2 := weakHoleR a (.atom a (lproj a B) (rproj a B)) (lproj a C) (rproj a C)
          let d3 := .hcompAtom a (mergeProjCutFree a B) (mergeProjCutFree a C)
          castFrom ((d1 ≫ᵥ d2) ≫ᵥ d3) (by rw [hba]; simp [lproj, rproj]) (by rw [hba])
      else
        castFrom
          (.inferRule (.down (.atom b) (.atom a)) rfl
            (lproj a B) (lproj a C) (rproj a B) (rproj a C) (.form _)
            (.hcompAtom b (mergeProjCutFree a B) (mergeProjCutFree a C)))
          (by simp [lproj, rproj, hba])
          rfl

/-- `mergeProjCutFree a A` is cut-free (`hasCut = false`) for every `a` and `A`. -/
theorem hasCut_mergeProjCutFree (a : Nat) :
    ∀ A : DTForm, (mergeProjCutFree a A).hasCut = false
  | .zero | .one => rfl
  | .or B C | .and B C => by
      simp [mergeProjCutFree, DTDeriv.hasCut, DTRuleKind.isCut,
        hasCut_mergeProjCutFree a B, hasCut_mergeProjCutFree a C]
  | .atom b B C => by
      dsimp only [mergeProjCutFree]
      split
      · split
        · rw [hasCut_castFrom]; simp [DTDeriv.hasCut]
        · rw [hasCut_castFrom, DTDeriv.hasCut_syncComp, DTDeriv.hasCut_syncComp]
          simp [DTDeriv.hasCut, hasCut_weakHoleL, hasCut_weakHoleR,
            hasCut_mergeProjCutFree a B, hasCut_mergeProjCutFree a C]
      · rw [hasCut_castFrom]
        simp [DTDeriv.hasCut, DTRuleKind.isCut,
          hasCut_mergeProjCutFree a B, hasCut_mergeProjCutFree a C]

private theorem hasNestedAtomOf_eq_false_of_hasAtom_eq_false (a : Nat) :
    ∀ A : DTForm, A.hasAtom a = false → A.hasNestedAtomOf a = false
  | .zero, _ | .one, _ => rfl
  | .or B C, h | .and B C, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.hasNestedAtomOf,
        hasNestedAtomOf_eq_false_of_hasAtom_eq_false a B h.1,
        hasNestedAtomOf_eq_false_of_hasAtom_eq_false a C h.2]
  | .atom _ B C, h => by
      simp only [DTForm.hasAtom, Bool.or_eq_false_iff] at h
      simp [DTForm.hasNestedAtomOf, h.1.2, h.2]

/-- Sharp height bound for `mergeProjCutFree` when atom `a` is non-nested in `A`:
`height ≤ A.astDepth + 1` (`0` depth penalty from `dtWeakL`/`dtWeakR`). -/
theorem height_mergeProjCutFree_of_noNested (a : Nat) :
    ∀ A : DTForm, A.hasNestedAtomOf a = false → (mergeProjCutFree a A).height ≤ A.astDepth + 1
  | .zero, _ => by simp [mergeProjCutFree, DTDeriv.eqStep, DTDeriv.height]
  | .one, _ => by simp [mergeProjCutFree, DTDeriv.eqStep, DTDeriv.height]
  | .or B C, h | .and B C, h => by
      simp only [DTForm.hasNestedAtomOf, Bool.or_eq_false_iff] at h
      have ihB := height_mergeProjCutFree_of_noNested a B h.1
      have ihC := height_mergeProjCutFree_of_noNested a C h.2
      simp only [mergeProjCutFree, DTDeriv.height, DTForm.astDepth]
      omega
  | .atom b B C, h => by
      simp only [DTForm.hasNestedAtomOf, Bool.or_eq_false_iff] at h
      have hBC : (B.hasAtom a || C.hasAtom a) = false := by simp [h.1, h.2]
      dsimp only [mergeProjCutFree]
      split
      · rw [height_castFrom]; simp [DTDeriv.height]
      · have ihB := height_mergeProjCutFree_of_noNested a B
          (hasNestedAtomOf_eq_false_of_hasAtom_eq_false a B h.1)
        have ihC := height_mergeProjCutFree_of_noNested a C
          (hasNestedAtomOf_eq_false_of_hasAtom_eq_false a C h.2)
        rw [height_castFrom]
        simp only [DTDeriv.height, DTForm.astDepth]
        omega

/-- Sharp width bound for `mergeProjCutFree` when atom `a` is non-nested in `A`:
`width ≤ 2 * A.unitSize`. -/
theorem width_mergeProjCutFree_of_noNested (a : Nat) :
    ∀ A : DTForm, A.hasNestedAtomOf a = false → (mergeProjCutFree a A).width ≤ 2 * A.unitSize
  | .zero, _ => by simp [mergeProjCutFree, DTDeriv.eqStep, DTDeriv.width, DTForm.unitSize, lproj, rproj]
  | .one, _ => by simp [mergeProjCutFree, DTDeriv.eqStep, DTDeriv.width, DTForm.unitSize, lproj, rproj]
  | .or B C, h | .and B C, h => by
      simp only [DTForm.hasNestedAtomOf, Bool.or_eq_false_iff] at h
      have ihB := width_mergeProjCutFree_of_noNested a B h.1
      have ihC := width_mergeProjCutFree_of_noNested a C h.2
      have hLB := unitSize_lproj_le a B
      have hLC := unitSize_lproj_le a C
      have hRB := unitSize_rproj_le a B
      have hRC := unitSize_rproj_le a C
      simp only [mergeProjCutFree, DTDeriv.width, DTForm.conn, DTRuleKind.prem,
        DTConn.weak, DTConn.strong, DTForm.unitSize, lproj, rproj]
      omega
  | .atom b B C, h => by
      simp only [DTForm.hasNestedAtomOf, Bool.or_eq_false_iff] at h
      have hBC : (B.hasAtom a || C.hasAtom a) = false := by simp [h.1, h.2]
      dsimp only [mergeProjCutFree]
      split
      · rw [width_castFrom]
        simp only [DTDeriv.width, DTForm.unitSize]
        omega
      · have ihB := width_mergeProjCutFree_of_noNested a B
          (hasNestedAtomOf_eq_false_of_hasAtom_eq_false a B h.1)
        have ihC := width_mergeProjCutFree_of_noNested a C
          (hasNestedAtomOf_eq_false_of_hasAtom_eq_false a C h.2)
        have hLB := unitSize_lproj_le a B
        have hLC := unitSize_lproj_le a C
        have hRB := unitSize_rproj_le a B
        have hRC := unitSize_rproj_le a C
        rw [width_castFrom]
        simp only [DTDeriv.width, DTForm.conn, DTRuleKind.prem, DTConn.weak, DTConn.strong,
          DTForm.unitSize]
        omega

/-- Identity-free dual of Lemma 5.8 (`A ⊢ (l_a A) a (r_a A)`): dualizes `mergeProjCutFree a A.dual`. -/
def splitProjIdFree (a : Nat) (A : DTForm) : DTsaDeriv A (.atom a (lproj a A) (rproj a A)) :=
  have hl : ∀ X : DTForm, (lproj a X.dual).dual = lproj a X := fun X => by
    induction X with
    | zero | one => rfl
    | or X₁ X₂ ih₁ ih₂ => simp [lproj, DTForm.dual, ih₁, ih₂]
    | and X₁ X₂ ih₁ ih₂ => simp [lproj, DTForm.dual, ih₁, ih₂]
    | atom b X₁ X₂ ih₁ ih₂ =>
        dsimp only [DTForm.dual, lproj]
        split <;> first | exact ih₁ | simp [DTForm.dual, ih₁, ih₂]
  have hr : ∀ X : DTForm, (rproj a X.dual).dual = rproj a X := fun X => by
    induction X with
    | zero | one => rfl
    | or X₁ X₂ ih₁ ih₂ => simp [rproj, DTForm.dual, ih₁, ih₂]
    | and X₁ X₂ ih₁ ih₂ => simp [rproj, DTForm.dual, ih₁, ih₂]
    | atom b X₁ X₂ ih₁ ih₂ =>
        dsimp only [DTForm.dual, rproj]
        split <;> first | exact ih₂ | simp [DTForm.dual, ih₁, ih₂]
  DTDeriv.castDeriv A.dual_dual (by simp [DTForm.dual, hl A, hr A])
    ((mergeProjCutFree a A.dual).dual inDTsa_dual)

/-- `splitProjIdFree a A` is identity-free (`hasId = false`). -/
theorem hasId_splitProjIdFree (a : Nat) (A : DTForm) :
    (splitProjIdFree a A).hasId = false := by
  rw [splitProjIdFree, DTDeriv.hasId_castDeriv, DTDeriv.hasId_dual, hasCut_mergeProjCutFree]

/-! ## Section 7: Top-Down Cut Elimination (Theorem 5.9 & `[BG22-E8]`) -/

private def elimCutsAux : (k : Nat) → {A : DTForm} → (d : DTsaDeriv .one A) →
    d.atomsDeriv.length ≤ k → { c : DTsaDeriv .one A // c.hasCut = false }
  | 0, _, d, hlen =>
      match hcut : firstCutAtom? d with
      | none => ⟨d, (firstCutAtom?_eq_none_iff d).mp hcut⟩
      | some a =>
          False.elim (by
            have ha_cut : d.hasCutOn a = true := hasCutOn_of_firstCutAtom?_eq_some a d hcut
            have ha_atom : a ∈ d.atomsDeriv :=
              (DTDeriv.mem_atomsDeriv_iff a d).mpr (DTDeriv.hasAtomDeriv_of_hasCutOn a d ha_cut)
            have hpos : 0 < d.atomsDeriv.length := by
              cases hlist : d.atomsDeriv with
              | nil => rw [hlist] at ha_atom; simp at ha_atom
              | cons _ _ => simp [List.length]
            omega)
  | k + 1, A, d, hlen =>
      match hcut : firstCutAtom? d with
      | none => ⟨d, (firstCutAtom?_eq_none_iff d).mp hcut⟩
      | some a =>
          let dL : DTsaDeriv .one (lproj a A) := projL a d
          let dR : DTsaDeriv .one (rproj a A) := projR a d
          have ha_cut : d.hasCutOn a = true := hasCutOn_of_firstCutAtom?_eq_some a d hcut
          have ha_mem : a ∈ d.atomsDeriv :=
            (DTDeriv.mem_atomsDeriv_iff a d).mpr (DTDeriv.hasAtomDeriv_of_hasCutOn a d ha_cut)
          have hlenL : dL.atomsDeriv.length ≤ k := by
            have hlt := length_lt_of_nodup_subset_ne (a := a) dL.nodup_atomsDeriv
              (fun y hy => by
                have hy' := (DTDeriv.mem_atomsDeriv_iff y dL).mp hy
                obtain ⟨hd, hne⟩ := hasAtomDeriv_projL_imp a y d hy'
                exact ⟨(DTDeriv.mem_atomsDeriv_iff y d).mpr hd, hne⟩)
              ha_mem
            omega
          have hlenR : dR.atomsDeriv.length ≤ k := by
            have hlt := length_lt_of_nodup_subset_ne (a := a) dR.nodup_atomsDeriv
              (fun y hy => by
                have hy' := (DTDeriv.mem_atomsDeriv_iff y dR).mp hy
                obtain ⟨hd, hne⟩ := hasAtomDeriv_projR_imp a y d hy'
                exact ⟨(DTDeriv.mem_atomsDeriv_iff y d).mpr hd, hne⟩)
              ha_mem
            omega
          let cL := elimCutsAux k dL hlenL
          let cR := elimCutsAux k dR hlenR
          let c : DTsaDeriv .one A :=
            (.eqStep (.symm (.atomOne a)) ≫ᵥ .hcompAtom a cL.1 cR.1) ≫ᵥ mergeProjCutFree a A
          ⟨c, by
            have hL := cL.2
            have hR := cR.2
            have hm := hasCut_mergeProjCutFree a A
            dsimp only [c]
            rw [DTDeriv.hasCut_syncComp, DTDeriv.hasCut_syncComp]
            simp [DTDeriv.hasCut, hL, hR, hm]⟩

/-- Constructive top-down cut-elimination procedure returning an explicit cut-free `DTsa` proof
for any `DTsa` proof `1 ⊢ A` (`[BG22-E8]`). -/
def elimCuts {A : DTForm} (d : DTsaDeriv .one A) : { c : DTsaDeriv .one A // c.hasCut = false } :=
  elimCutsAux d.atomsDeriv.length d (Nat.le_refl _)

/-- **Theorem 5.9 (Cut Admissibility in `DTsa`, repaired top-down proof via `|atomsDeriv|`):**
every `DTsa` proof `1 ⊢ A` converts constructively into a cut-free `DTsa` proof `1 ⊢ A`. -/
theorem theorem5_9_cut_elimination {A : DTForm} (d : DTsaDeriv .one A) :
    ∃ c : DTsaDeriv .one A, c.hasCut = false :=
  ⟨(elimCuts d).1, (elimCuts d).2⟩

/-- **Negative Control `NC-B5` (`[BG22-E8]`):** a cut-free `b ∧^` inference step acting on
compound subterms `((0 a 1) b (1 a 0)) ∧ ((1 a 0) b (0 a 1))` becomes an explicit atomic cut
on `b` in **both** `projL a` and `projR a` simultaneously, refuting the assumption that atomic
projections never introduce cuts on distinct atoms `b ≠ a`. -/
theorem erratum_e8_bottomUp_projection_new_cut (a b : Nat) (hab : b ≠ a) :
    let P := DTForm.atom a .zero .one
    let Q := DTForm.atom a .one .zero
    let dStep : DTsaDeriv ((DTRuleKind.up .and (.atom b)).prem P Q Q P)
        ((DTRuleKind.up .and (.atom b)).concl P Q Q P) :=
      dtRuleStep (.up .and (.atom b)) P Q Q P
    dStep.hasCut = false ∧
    (projL a dStep).hasCutOn b = true ∧
    (projR a dStep).hasCutOn b = true := by
  dsimp only
  have hd0 : (dtRuleStep (.up .and (.atom b))
      (DTForm.atom a .zero .one) (DTForm.atom a .one .zero)
      (DTForm.atom a .one .zero) (DTForm.atom a .zero .one)).hasCut = false := by
    simp [dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasCut, DTRuleKind.isCut,
      DTRuleKind.isCutTuple, dtNorm, dtNormAtom]
  have hl : (projL a (dtRuleStep (.up .and (.atom b))
      (DTForm.atom a .zero .one) (DTForm.atom a .one .zero)
      (DTForm.atom a .one .zero) (DTForm.atom a .zero .one))).hasCutOn b = true := by
    simp only [projL, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, syncComp_form_right]
    simp only [projLStep, hab, dite_false]
    rw [hasCutOn_castFrom]
    simp [dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasCutOn, lproj, DTRuleKind.isCutOn,
      DTRuleKind.isCutTuple, dtNorm, dtNormAtom]
  have hr : (projR a (dtRuleStep (.up .and (.atom b))
      (DTForm.atom a .zero .one) (DTForm.atom a .one .zero)
      (DTForm.atom a .one .zero) (DTForm.atom a .zero .one))).hasCutOn b = true := by
    simp only [projR, dtRuleStep, DTDeriv.ruleStep, DTDeriv.syncComp, syncComp_form_right]
    simp only [projRStep, hab, dite_false]
    rw [hasCutOn_castFrom]
    simp [dtRuleStep, DTDeriv.ruleStep, DTDeriv.hasCutOn, rproj, DTRuleKind.isCutOn,
      DTRuleKind.isCutTuple, dtNorm, dtNormAtom]
  exact ⟨hd0, hl, hr⟩

end PNP.BG22DTsaProjectionAndCutElimCore
