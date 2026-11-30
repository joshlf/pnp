/-
Copyright (c) 2026 PNP Research Team. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: PNP Research Team
-/
import PNP.LightLinearLogicPhaseA

/-!
# Intuitionistic Light Linear Logic (`LLL2`): Polynomial Bound and `ELL2` Separation

This file completes the polynomial normalization theorem and the `2`-premise exponential
promotion separation for second-order intuitionistic Light Linear Logic (`LLL2` / `ILAL2`,
following Girard 1998, Asperti–Roversi 2002, Yves Lafont 2004, and Olivier Laurent's Coq
`Yalla` style):

1. **Phase `0b` depth-`0` contraction/box-merge normalization** (`NoBetaMulAndElimComm0`,
   `headSpineVar`, `varSlots`, `boxMass0`, `spineWeight`, `scrutWcScore0`, `meas0b`,
   `step0b_decreases_meas0b`, `normalizeDepth0`): discharges all remaining depth-`0` redexes
   after Phase `0a` in quadratic steps `O(S^2)`, yielding `termSize t₂ ≤ 2 * S^2 - 1` (for
   `S ≥ 2`) and `NormalForm StepAt0 t₂`.
2. **Theorem 1 (`lll_poly_normalization_bound`)**: structural recursion over box depth `d`
   combining depth-`0` Phase `0a`/`0b` normalization with recursive normalization of depth-`1`
   box bodies (`LightProm`/`ParaProm`), establishing Girard's contraction-rank-independent
   bound `n ≤ (2 * termSize t) ^ (2 ^ (d + 1))`.
3. **Section 2 (`lll_cannot_type_twoPremiseBang` vs `multiPremise_bang_yields_exponential_blowup`)**:
   proves via a two-level linear resource realizability predicate (`Fits`) that `LLL2` cannot
   type `∀ α. !α ⊸ !α ⊸ !(α ⊗ α)`, whereas Elementary Linear Logic (`ELL2`) with multi-premise
   `!`-promotion types it and exhibits constant-depth (`ellBoxDepth ≤ 1`) terms taking `≥ 2^n`
   reduction steps to a normal form of size `≥ 2^n`.
-/

namespace PNP.LightLinearLogic

section Phase0b

/-! ### Phase `0b` Syntactic Invariant `NoBetaMulAndElimComm0` -/

/-- Check whether `t` is `unitVal`. -/
def isUnit : LLLTerm → Bool
  | .unitVal => true
  | _ => false

/-- Check whether `t` is `.tLam b`. -/
def isTLam : LLLTerm → Bool
  | .tLam _ => true
  | _ => false

/-- Check whether `t` is `.weakenBang _ _` or `.contractBang _ _`. -/
def isWc : LLLTerm → Bool
  | .weakenBang _ _ => true
  | .contractBang _ _ => true
  | _ => false

/-- Side-condition predicate matching a ready `caseSum` branch in `Step0`. -/
def CaseReady (env : List LLLTerm) (u : LLLTerm) : Prop :=
  occCount 0 u ≤ 1 ∧ (∀ i, i < env.length → occCount (i + 1) u ≤ 1) ∧
    closedAt (env.length + 1) u = true

mutual
  /-- Absence of `hasA`-gated depth-`0` beta/elimination-commutation redexes. -/
  def NoBetaMulAndElimComm0 : LLLTerm → Prop
    | .var _ => True
    | .unitVal => True
    | .letUnit s b =>
        isUnit s = false ∧ isWc s = false ∧ NoBetaMulAndElimComm0 s ∧ NoBetaMulAndElimComm0 b
    | .lam _ b => NoBetaMulAndElimComm0 b
    | .app f a =>
        (∀ ty b, f = .lam ty b → ¬(occCount 0 b ≤ 1)) ∧ isWc f = false ∧
          NoBetaMulAndElimComm0 f ∧ NoBetaMulAndElimComm0 a
    | .pair a b => NoBetaMulAndElimComm0 a ∧ NoBetaMulAndElimComm0 b
    | .letPair s b =>
        (∀ a b', s = .pair a b' → ¬(occCount 0 b ≤ 1 ∧ occCount 1 b ≤ 1)) ∧ isWc s = false ∧
          NoBetaMulAndElimComm0 s ∧ NoBetaMulAndElimComm0 b
    | .inl _ v => NoBetaMulAndElimComm0 v
    | .inr _ v => NoBetaMulAndElimComm0 v
    | .caseSum env s u₁ u₂ =>
        (∀ ty v, s = .inl ty v → ¬CaseReady env u₁) ∧
          (∀ ty v, s = .inr ty v → ¬CaseReady env u₂) ∧ isWc s = false ∧
          NoBetaMulAndElimComm0List env ∧ NoBetaMulAndElimComm0 s ∧
          NoBetaMulAndElimComm0 u₁ ∧ NoBetaMulAndElimComm0 u₂
    | .tLam b => NoBetaMulAndElimComm0 b
    | .tApp f _ => isTLam f = false ∧ isWc f = false ∧ NoBetaMulAndElimComm0 f
    | .lightProm arg? _ => NoBetaMulAndElimComm0Opt arg?
    | .paraProm args _ => NoBetaMulAndElimComm0List args
    | .weakenBang s b => NoBetaMulAndElimComm0 s ∧ NoBetaMulAndElimComm0 b
    | .contractBang s b => NoBetaMulAndElimComm0 s ∧ NoBetaMulAndElimComm0 b

  /-- Optional subterm version of `NoBetaMulAndElimComm0`. -/
  def NoBetaMulAndElimComm0Opt : Option LLLTerm → Prop
    | none => True
    | some t => NoBetaMulAndElimComm0 t

  /-- List version of `NoBetaMulAndElimComm0`. -/
  def NoBetaMulAndElimComm0List : List LLLTerm → Prop
    | [] => True
    | t :: ts => NoBetaMulAndElimComm0 t ∧ NoBetaMulAndElimComm0List ts
end

/-- Append distributivity for `NoBetaMulAndElimComm0List`. -/
theorem noBetaMulList_append {xs ys : List LLLTerm} :
    NoBetaMulAndElimComm0List (xs ++ ys) ↔
      NoBetaMulAndElimComm0List xs ∧ NoBetaMulAndElimComm0List ys := by
  induction xs with
  | nil => simp [NoBetaMulAndElimComm0List]
  | cons x xs ih => simp [NoBetaMulAndElimComm0List, ih, and_assoc]

mutual
  /-- Any `Step0a` normal form satisfies `NoBetaMulAndElimComm0`. -/
  theorem step0a_normal_to_noBetaMul : ∀ {t : LLLTerm},
      NormalForm Step0a t → NoBetaMulAndElimComm0 t
    | .var _, _ => trivial
    | .unitVal, _ => trivial
    | .letUnit s b, hnf => by
        refine ⟨?_, ?_,
          step0a_normal_to_noBetaMul (fun _ hs => hnf _ (.stepLetUnitL hs)),
          step0a_normal_to_noBetaMul (fun _ hb => hnf _ (.stepLetUnitR hb))⟩
        · cases s <;> first | exact rfl | exact False.elim (hnf _ (.betaUnit b rfl))
        · cases s <;> first
            | exact rfl
            | exact False.elim (hnf _ (.commLetUnitWeak _ _ b rfl))
            | exact False.elim (hnf _ (.commLetUnitCont _ _ b rfl))
    | .lam _ b, hnf => step0a_normal_to_noBetaMul (t := b) (fun _ hb => hnf _ (.stepLam hb))
    | .app f a, hnf => by
        refine ⟨?_, ?_,
          step0a_normal_to_noBetaMul (fun _ hf => hnf _ (.stepAppL hf)),
          step0a_normal_to_noBetaMul (fun _ ha => hnf _ (.stepAppR ha))⟩
        · intro ty b heq h0; subst heq; exact hnf _ (.betaLolli ty b a rfl h0)
        · cases f <;> first
            | exact rfl
            | exact False.elim (hnf _ (.commAppWeak _ _ a rfl))
            | exact False.elim (hnf _ (.commAppCont _ _ a rfl))
    | .pair _ _, hnf =>
        ⟨step0a_normal_to_noBetaMul (fun _ ha => hnf _ (.stepPairL ha)),
         step0a_normal_to_noBetaMul (fun _ hb => hnf _ (.stepPairR hb))⟩
    | .letPair s b, hnf => by
        refine ⟨?_, ?_,
          step0a_normal_to_noBetaMul (fun _ hs => hnf _ (.stepLetPairL hs)),
          step0a_normal_to_noBetaMul (fun _ hb => hnf _ (.stepLetPairR hb))⟩
        · intro a b' heq ⟨h0, h1⟩; subst heq; exact hnf _ (.betaTensor a b' b rfl h0 h1)
        · cases s <;> first
            | exact rfl
            | exact False.elim (hnf _ (.commLetPairWeak _ _ b rfl))
            | exact False.elim (hnf _ (.commLetPairCont _ _ b rfl))
    | .inl _ v, hnf => step0a_normal_to_noBetaMul (t := v) (fun _ hv => hnf _ (.stepInl hv))
    | .inr _ v, hnf => step0a_normal_to_noBetaMul (t := v) (fun _ hv => hnf _ (.stepInr hv))
    | .caseSum env s u₁ u₂, hnf => by
        refine ⟨?_, ?_, ?_,
          step0aList_normal_to_noBetaMul (fun _ he => hnf _ (.stepCaseEnv he)),
          step0a_normal_to_noBetaMul (fun _ hs => hnf _ (.stepCaseScrut hs)),
          step0a_normal_to_noBetaMul (fun _ h1 => hnf _ (.stepCaseL h1)),
          step0a_normal_to_noBetaMul (fun _ h2 => hnf _ (.stepCaseR h2))⟩
        · intro ty v heq ⟨h0, hi, hc⟩; subst heq
          exact hnf _ (.betaOplusL env ty v u₁ u₂ rfl h0 hi hc)
        · intro ty v heq ⟨h0, hi, hc⟩; subst heq
          exact hnf _ (.betaOplusR env ty v u₁ u₂ rfl h0 hi hc)
        · cases s <;> first
            | exact rfl
            | exact False.elim (hnf _ (.commCaseSumWeak env _ _ u₁ u₂ rfl))
            | exact False.elim (hnf _ (.commCaseSumCont env _ _ u₁ u₂ rfl))
    | .tLam b, hnf => step0a_normal_to_noBetaMul (t := b) (fun _ hb => hnf _ (.stepTLam hb))
    | .tApp f ty, hnf => by
        refine ⟨?_, ?_, step0a_normal_to_noBetaMul (fun _ hf => hnf _ (.stepTApp hf))⟩
        · cases f <;> first | exact rfl | exact False.elim (hnf _ (.betaForall _ ty rfl))
        · cases f <;> first
            | exact rfl
            | exact False.elim (hnf _ (.commTAppWeak _ _ ty rfl))
            | exact False.elim (hnf _ (.commTAppCont _ _ ty rfl))
    | .lightProm arg? _, hnf => by
        cases arg? with
        | none => trivial
        | some s =>
            exact step0a_normal_to_noBetaMul (t := s) (fun _ hs => hnf _ (.stepLightPromArg hs))
    | .paraProm _ _, hnf =>
        step0aList_normal_to_noBetaMul (fun _ ha => hnf _ (.stepParaPromArgs ha))
    | .weakenBang _ _, hnf =>
        ⟨step0a_normal_to_noBetaMul (fun _ hs => hnf _ (.stepWeakenScrut hs)),
         step0a_normal_to_noBetaMul (fun _ hb => hnf _ (.stepWeakenBody hb))⟩
    | .contractBang _ _, hnf =>
        ⟨step0a_normal_to_noBetaMul (fun _ hs => hnf _ (.stepContractScrut hs)),
         step0a_normal_to_noBetaMul (fun _ hb => hnf _ (.stepContractBody hb))⟩

  /-- List version of `step0a_normal_to_noBetaMul`. -/
  theorem step0aList_normal_to_noBetaMul : ∀ {ts : List LLLTerm},
      NormalForm Step0aList ts → NoBetaMulAndElimComm0List ts
    | [], _ => trivial
    | _ :: _, hnf =>
        ⟨step0a_normal_to_noBetaMul (fun _ ht => hnf _ (.head ht)),
         step0aList_normal_to_noBetaMul (fun _ hts => hnf _ (.tail hts))⟩
end

mutual
  /-- A `Step0b` normal form satisfying `NoBetaMulAndElimComm0` is a full `StepAt0` normal form. -/
  theorem normal_step0b_noBetaMul_to_stepAt0 : ∀ {t t' : LLLTerm},
      NormalForm Step0b t → NoBetaMulAndElimComm0 t → StepAt0 t t' → False := by
    intro t t' hnf hno hs
    cases hs with
    | betaUnit _ _ => simp [NoBetaMulAndElimComm0, isUnit] at hno
    | betaLolli ty b _ _ h0 => exact hno.1 ty b rfl h0
    | betaTensor a b _ _ h0 h1 => exact hno.1 a b rfl ⟨h0, h1⟩
    | betaOplusL _ ty v _ _ _ h0 hi hc => exact hno.1 ty v rfl ⟨h0, hi, hc⟩
    | betaOplusR _ ty v _ _ _ h0 hi hc => exact hno.2.1 ty v rfl ⟨h0, hi, hc⟩
    | betaForall _ _ _ => simp [NoBetaMulAndElimComm0, isTLam] at hno
    | betaWeaken0 b₀ _ => exact hnf _ (.betaWeaken0 b₀ _)
    | betaWeaken1 s b₀ u => exact hnf _ (.betaWeaken1 s b₀ u)
    | betaContract0 b₀ u _ h0 h1 hc => exact hnf _ (.betaContract0 b₀ u rfl h0 h1 hc)
    | betaContract1 s b₀ u _ h0 h1 hb hc => exact hnf _ (.betaContract1 s b₀ u rfl h0 h1 hb hc)
    | betaLightLight0 b₀ b h0 h1 h2 => exact hnf _ (.betaLightLight0 b₀ b h0 h1 h2)
    | betaLightLight1 s b₀ b h0 h1 h2 h3 => exact hnf _ (.betaLightLight1 s b₀ b h0 h1 h2 h3)
    | betaParaLight0 vs₁ vs₂ b₀ b h0 h1 => exact hnf _ (.betaParaLight0 vs₁ vs₂ b₀ b h0 h1)
    | betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2 =>
        exact hnf _ (.betaParaLight1 vs₁ vs₂ s b₀ b h0 h1 h2)
    | betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc =>
        exact hnf _ (.betaParaPara vs₁ vs₂ iargs b₀ b h0 hi hc)
    | commLetUnitWeak _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commLetUnitCont _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commAppWeak _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commAppCont _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commLetPairWeak _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commLetPairCont _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commCaseSumWeak _ _ _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commCaseSumCont _ _ _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commTAppWeak _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commTAppCont _ _ _ _ => simp [NoBetaMulAndElimComm0, isWc] at hno
    | commWeakWeak s s₁ u => exact hnf _ (.commWeakWeak s s₁ u)
    | commWeakCont s s₁ u => exact hnf _ (.commWeakCont s s₁ u)
    | commContWeak s s₁ u => exact hnf _ (.commContWeak s s₁ u)
    | commContCont s s₁ u => exact hnf _ (.commContCont s s₁ u)
    | stepLetUnitL h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hs => hnf _ (.stepLetUnitL hs)) hno.2.2.1 h
    | stepLetUnitR h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepLetUnitR hb)) hno.2.2.2 h
    | stepLam h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepLam hb)) hno h
    | stepAppL h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hf => hnf _ (.stepAppL hf)) hno.2.2.1 h
    | stepAppR h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ ha => hnf _ (.stepAppR ha)) hno.2.2.2 h
    | stepPairL h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ ha => hnf _ (.stepPairL ha)) hno.1 h
    | stepPairR h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepPairR hb)) hno.2 h
    | stepLetPairL h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hs => hnf _ (.stepLetPairL hs)) hno.2.2.1 h
    | stepLetPairR h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepLetPairR hb)) hno.2.2.2 h
    | stepInl h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hv => hnf _ (.stepInl hv)) hno h
    | stepInr h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hv => hnf _ (.stepInr hv)) hno h
    | stepCaseEnv h =>
        exact normalList_step0b_noBetaMul_to_stepAt0
          (fun _ he => hnf _ (.stepCaseEnv he)) hno.2.2.2.1 h
    | stepCaseScrut h =>
        exact normal_step0b_noBetaMul_to_stepAt0
          (fun _ hs => hnf _ (.stepCaseScrut hs)) hno.2.2.2.2.1 h
    | stepCaseL h =>
        exact normal_step0b_noBetaMul_to_stepAt0
          (fun _ hl => hnf _ (.stepCaseL hl)) hno.2.2.2.2.2.1 h
    | stepCaseR h =>
        exact normal_step0b_noBetaMul_to_stepAt0
          (fun _ hr => hnf _ (.stepCaseR hr)) hno.2.2.2.2.2.2 h
    | stepTLam h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepTLam hb)) hno h
    | stepTApp h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hf => hnf _ (.stepTApp hf)) hno.2.2 h
    | stepLightPromArg h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hs => hnf _ (.stepLightPromArg hs)) hno h
    | stepParaPromArgs h =>
        exact normalList_step0b_noBetaMul_to_stepAt0
          (fun _ ha => hnf _ (.stepParaPromArgs ha)) hno h
    | stepWeakenScrut h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hs => hnf _ (.stepWeakenScrut hs)) hno.1 h
    | stepWeakenBody h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepWeakenBody hb)) hno.2 h
    | stepContractScrut h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hs => hnf _ (.stepContractScrut hs)) hno.1 h
    | stepContractBody h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ hb => hnf _ (.stepContractBody hb)) hno.2 h

  /-- List version of `normal_step0b_noBetaMul_to_stepAt0`. -/
  theorem normalList_step0b_noBetaMul_to_stepAt0 : ∀ {ts ts' : List LLLTerm},
      NormalForm Step0bList ts → NoBetaMulAndElimComm0List ts → StepAt0List ts ts' → False := by
    intro ts ts' hnf hno hs
    cases hs with
    | head h =>
        exact normal_step0b_noBetaMul_to_stepAt0 (fun _ ht => hnf _ (.head ht)) hno.1 h
    | tail h =>
        exact normalList_step0b_noBetaMul_to_stepAt0 (fun _ hts => hnf _ (.tail hts)) hno.2 h
end

/-! ### Exact `occCount`, `closedAt`, and `NoBetaMulAndElimComm0` Under `Step0b` -/

/-- Exact variable-count tracking for renaming maps via partial preimage `f : Nat → Option Nat`. -/
def RenPre (f : Nat → Option Nat) (ρ : Nat → Nat) : Prop :=
  ∀ j x, (if j == ρ x then 1 else 0) = match f j with
    | none => 0
    | some k => if k == x then 1 else 0

/-- Lifting preserves `RenPre`. -/
theorem renPre_lift (k : Nat) {f : Nat → Option Nat} {ρ : Nat → Nat} (h : RenPre f ρ) :
    RenPre (fun j => if j < k then some j else (f (j - k)).map (· + k)) (liftRen k ρ) := by
  intro j x
  simp only [liftRen]
  by_cases hj : j < k <;> by_cases hx : x < k
  · simp [hj, hx]
  · simp [hj, hx, beq_false_of_ne (by omega : j ≠ ρ (x - k) + k),
      beq_false_of_ne (by omega : j ≠ x)]
  · simp only [hj, hx, ↓reduceIte, beq_false_of_ne (by omega : j ≠ x), ↓reduceIte]
    cases hfx : f (j - k) with
    | none => rfl
    | some y => simp [beq_false_of_ne (by omega : y + k ≠ x)]
  · simp only [hj, hx, ↓reduceIte]
    have h0 := h (j - k) (x - k)
    have hbe : (j == ρ (x - k) + k) = (j - k == ρ (x - k)) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    rw [hbe, h0]
    cases hfx : f (j - k) with
    | none => rfl
    | some y =>
        simp only [Option.map_some]
        have hby : (y + k == x) = (y == x - k) := by
          rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
        rw [hby]

mutual
  /-- Exact `occCount` formula for any renaming satisfying `RenPre f ρ`. -/
  theorem occCount_rename_pre : ∀ (t : LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → occCount j (rename ρ t) = match f j with | none => 0 | some k => occCount k t
    | .var x, f, ρ, j, h => h j x
    | .unitVal, f, _, j, _ => by cases f j <;> simp [rename, occCount]
    | .letUnit s b, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre s h, occCount_rename_pre b h]
        cases f j <;> simp
    | .lam _ b, f, ρ, j, h => by
        simp only [rename, occCount]
        have hb := occCount_rename_pre b (j := j + 1) (renPre_lift 1 h)
        simp only [show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] at hb
        rw [hb]; cases f j <;> simp
    | .app fn a, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre fn h, occCount_rename_pre a h]
        cases f j <;> simp
    | .pair a b, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre a h, occCount_rename_pre b h]
        cases f j <;> simp
    | .letPair s b, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre s h]
        have hb := occCount_rename_pre b (j := j + 2) (renPre_lift 2 h)
        simp only [show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at hb
        rw [hb]; cases f j <;> simp
    | .inl _ v, _, _, _, h => occCount_rename_pre v h
    | .inr _ v, _, _, _, h => occCount_rename_pre v h
    | .caseSum env s _ _, f, ρ, j, h => by
        simp only [rename, occCount, occCountList_rename_pre env h, occCount_rename_pre s h]
        cases f j <;> simp
    | .tLam b, _, _, _, h => occCount_rename_pre b h
    | .tApp fn _, _, _, _, h => occCount_rename_pre fn h
    | .lightProm arg? _, _, _, _, h => occCountOpt_rename_pre arg? h
    | .paraProm args _, _, _, _, h => occCountList_rename_pre args h
    | .weakenBang s b, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre s h, occCount_rename_pre b h]
        cases f j <;> simp
    | .contractBang s b, f, ρ, j, h => by
        simp only [rename, occCount, occCount_rename_pre s h]
        have hb := occCount_rename_pre b (j := j + 2) (renPre_lift 2 h)
        simp only [show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at hb
        rw [hb]; cases f j <;> simp

  /-- Optional subterm version of `occCount_rename_pre`. -/
  theorem occCountOpt_rename_pre : ∀ (o : Option LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → occCountOpt j (renameOpt ρ o) = match f j with | none => 0 | some k => occCountOpt k o
    | none, f, _, j, _ => by cases f j <;> simp [renameOpt, occCountOpt]
    | some t, _, _, _, h => occCount_rename_pre t h

  /-- List version of `occCount_rename_pre`. -/
  theorem occCountList_rename_pre : ∀ (ts : List LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → occCountList j (renameList ρ ts) = match f j with | none => 0 | some k => occCountList k ts
    | [], f, _, j, _ => by cases f j <;> simp [renameList, occCountList]
    | t :: ts, f, _, j, h => by
        simp only [renameList, occCountList, occCount_rename_pre t h, occCountList_rename_pre ts h]
        cases f j <;> simp
end

/-- Helper fusing nested `liftRen m (liftRen k ρ)` into `liftRen (k + m) ρ`. -/
private theorem liftRen_add_eq (m k : Nat) (ρ : Nat → Nat) (x : Nat) :
    liftRen m (liftRen k ρ) x = liftRen (k + m) ρ x := by
  simp only [liftRen]
  by_cases hx : x < m
  · simp [hx, show x < k + m by omega]
  · by_cases hxk : x - m < k
    · simp [hx, hxk, show x < k + m by omega]; omega
    · simp only [hx, hxk, ↓reduceIte]
      have hxeq : x - m - k = x - (k + m) := by omega
      rw [hxeq, Nat.add_assoc]
      simp [show ¬(x < k + m) by omega]

/-- `rename (liftRen k ρ)` preserves `occCount i` for all `i < k`. -/
theorem occCount_rename_lift_eq (k : Nat) (ρ : Nat → Nat) :
    ∀ (t : LLLTerm) {i : Nat}, i < k → occCount i (rename (liftRen k ρ) t) = occCount i t := by
  have hall : (∀ t : LLLTerm, ∀ k ρ i, i < k →
        occCount i (rename (liftRen k ρ) t) = occCount i t) ∧
      (∀ o : Option LLLTerm, ∀ k ρ i, i < k →
        occCountOpt i (renameOpt (liftRen k ρ) o) = occCountOpt i o) ∧
      (∀ ts : List LLLTerm, ∀ k ρ i, i < k →
        occCountList i (renameList (liftRen k ρ) ts) = occCountList i ts) := by
    refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro x k ρ i hi
      by_cases hx : x < k
      · simp [rename, liftRen, hx, occCount]
      · simp [rename, liftRen, hx, occCount, beq_false_of_ne (by omega : i ≠ ρ (x - k) + k),
          beq_false_of_ne (by omega : i ≠ x)]
    · intro _ _ _ _; rfl
    · intro s b ihs ihb k ρ i hi; simp [rename, occCount, ihs k ρ i hi, ihb k ρ i hi]
    · intro _ b ihb k ρ i hi
      have hcongr := rename_congr_all.1 b (liftRen_add_eq 1 k ρ)
      simp only [rename, occCount]
      rw [hcongr]
      exact ihb (k + 1) ρ (i + 1) (by omega)
    · intro f a ihf iha k ρ i hi; simp [rename, occCount, ihf k ρ i hi, iha k ρ i hi]
    · intro a b iha ihb k ρ i hi; simp [rename, occCount, iha k ρ i hi, ihb k ρ i hi]
    · intro s b ihs ihb k ρ i hi
      have hcongr := rename_congr_all.1 b (liftRen_add_eq 2 k ρ)
      simp only [rename, occCount]
      rw [hcongr, ihs k ρ i hi, ihb (k + 2) ρ (i + 2) (by omega)]
    · intro _ v ihv k ρ i hi; exact ihv k ρ i hi
    · intro _ v ihv k ρ i hi; exact ihv k ρ i hi
    · intro env s _ _ ihe ihs _ _ k ρ i hi
      simp [rename, occCount, ihe k ρ i hi, ihs k ρ i hi]
    · intro b ihb k ρ i hi; exact ihb k ρ i hi
    · intro f _ ihf k ρ i hi; exact ihf k ρ i hi
    · intro arg? _ iha _ k ρ i hi; exact iha k ρ i hi
    · intro args _ iha _ k ρ i hi; exact iha k ρ i hi
    · intro s b ihs ihb k ρ i hi; simp [rename, occCount, ihs k ρ i hi, ihb k ρ i hi]
    · intro s b ihs ihb k ρ i hi
      have hcongr := rename_congr_all.1 b (liftRen_add_eq 2 k ρ)
      simp only [rename, occCount]
      rw [hcongr, ihs k ρ i hi, ihb (k + 2) ρ (i + 2) (by omega)]
    · intro _ _ _ _; rfl
    · intro t iht k ρ i hi; exact iht k ρ i hi
    · intro _ _ _ _; rfl
    · intro t ts iht ihts k ρ i hi; simp [renameList, occCountList, iht k ρ i hi, ihts k ρ i hi]
  intro t i hi; exact hall.1 t k ρ i hi

/-- `occCount (j + m) (rename (· + m) t) = occCount j t`. -/
theorem occCount_rename_add_eq (m j : Nat) (t : LLLTerm) :
    occCount (j + m) (rename (· + m) t) = occCount j t := by
  have hpre : RenPre (fun y => if y < m then none else some (y - m)) (· + m) := by
    intro y x
    by_cases hy : y < m
    · simp [hy, beq_false_of_ne (by omega : y ≠ x + m)]
    · simp only [hy, ↓reduceIte]
      have hbe : (y == x + m) = (y - m == x) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
      rw [hbe]
  simpa [show ¬(j + m < m) by omega] using occCount_rename_pre (j := j + m) t hpre

/-- `occCount (j + 4) (rename (liftRen 2 (· + 2)) u) = occCount (j + 2) u`. -/
theorem occCount_rename_lift2_add2 (j : Nat) (u : LLLTerm) :
    occCount (j + 4) (rename (liftRen 2 (· + 2)) u) = occCount (j + 2) u := by
  let f : Nat → Option Nat := fun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
    | 3 => none
    | y + 4 => some (y + 2)
  have hpre : RenPre f (liftRen 2 (· + 2)) := by
    intro y x
    rcases y with _ | _ | _ | _ | y' <;> rcases x with _ | _ | x'
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 0 ≠ x' + 2 + 2)]
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 1 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 2 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 3 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      by_cases hyx : y' = x' <;> simp [hyx] <;> omega
  simpa [f] using occCount_rename_pre (j := j + 4) u hpre

/-- Length preservation for `renameList`. -/
private theorem renameList_length_eq (ρ : Nat → Nat) (ts : List LLLTerm) :
    (renameList ρ ts).length = ts.length := by
  induction ts with | nil => rfl | cons _ _ ih => simp [renameList, ih]

/-- Length preservation for `substList`. -/
private theorem substList_length_eq (σ : Nat → LLLTerm) (ts : List LLLTerm) :
    (substList σ ts).length = ts.length := by
  induction ts with | nil => rfl | cons _ _ ih => simp [substList, ih]

mutual
  /-- Type substitution leaves `occCount` unchanged. -/
  theorem occCount_tySubstTerm_eq : ∀ (t : LLLTerm) (σ : Nat → LLLTy) (j : Nat),
      occCount j (tySubstTerm σ t) = occCount j t
    | .var _, _, _ => rfl
    | .unitVal, _, _ => rfl
    | .letUnit s b, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq s σ j, occCount_tySubstTerm_eq b σ j]
    | .lam _ b, σ, j => occCount_tySubstTerm_eq b σ (j + 1)
    | .app f a, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq f σ j, occCount_tySubstTerm_eq a σ j]
    | .pair a b, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq a σ j, occCount_tySubstTerm_eq b σ j]
    | .letPair s b, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq s σ j,
          occCount_tySubstTerm_eq b σ (j + 2)]
    | .inl _ v, σ, j => occCount_tySubstTerm_eq v σ j
    | .inr _ v, σ, j => occCount_tySubstTerm_eq v σ j
    | .caseSum env s _ _, σ, j => by
        simp [tySubstTerm, occCount, occCountList_tySubstTerm_eq env σ j,
          occCount_tySubstTerm_eq s σ j]
    | .tLam b, σ, j => occCount_tySubstTerm_eq b (liftTySubst σ) j
    | .tApp f _, σ, j => occCount_tySubstTerm_eq f σ j
    | .lightProm arg? _, σ, j => occCountOpt_tySubstTerm_eq arg? σ j
    | .paraProm args _, σ, j => occCountList_tySubstTerm_eq args σ j
    | .weakenBang s b, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq s σ j, occCount_tySubstTerm_eq b σ j]
    | .contractBang s b, σ, j => by
        simp [tySubstTerm, occCount, occCount_tySubstTerm_eq s σ j,
          occCount_tySubstTerm_eq b σ (j + 2)]

  /-- Optional subterm version of `occCount_tySubstTerm_eq`. -/
  theorem occCountOpt_tySubstTerm_eq : ∀ (o : Option LLLTerm) (σ : Nat → LLLTy) (j : Nat),
      occCountOpt j (tySubstTermOpt σ o) = occCountOpt j o
    | none, _, _ => rfl
    | some t, σ, j => occCount_tySubstTerm_eq t σ j

  /-- List version of `occCount_tySubstTerm_eq`. -/
  theorem occCountList_tySubstTerm_eq : ∀ (ts : List LLLTerm) (σ : Nat → LLLTy) (j : Nat),
      occCountList j (tySubstTermList σ ts) = occCountList j ts
    | [], _, _ => rfl
    | t :: ts, σ, j => by
        simp [tySubstTermList, occCountList, occCount_tySubstTerm_eq t σ j,
          occCountList_tySubstTerm_eq ts σ j]
end

/-- Exact variable-count tracking for parallel substitutions via `f : Nat → Nat`. -/
def SubstPerm (f : Nat → Nat) (σ : Nat → LLLTerm) : Prop :=
  ∀ j x, occCount j (σ x) = occCount (f j) (.var x)

/-- Lifting preserves `SubstPerm`. -/
theorem substPerm_lift (k : Nat) {f : Nat → Nat} {σ : Nat → LLLTerm} (h : SubstPerm f σ) :
    SubstPerm (fun j => if j < k then j else f (j - k) + k) (liftSubst k σ) := by
  intro j x
  simp only [liftSubst]
  by_cases hj : j < k <;> by_cases hx : x < k
  · simp [hj, hx, occCount]
  · simp only [hj, hx, ↓reduceIte]
    rw [occCount_rename_add_zero k _ hj]
    simp [occCount, beq_false_of_ne (by omega : j ≠ x)]
  · simp [hj, hx, occCount, beq_false_of_ne (by omega : j ≠ x),
      beq_false_of_ne (by omega : f (j - k) + k ≠ x)]
  · simp only [hj, hx, ↓reduceIte]
    have hadd := occCount_rename_add_eq k (j - k) (σ (x - k))
    have hj_eq : j - k + k = j := by omega
    rw [hj_eq] at hadd
    rw [hadd, h (j - k) (x - k)]
    simp only [occCount]
    have hbe : (f (j - k) == x - k) = (f (j - k) + k == x) := by
      rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
    rw [hbe]

mutual
  /-- Exact `occCount` preservation under substitutions satisfying `SubstPerm f σ`. -/
  theorem occCount_subst_perm : ∀ (t : LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstPerm f σ → ∀ j, occCount j (subst σ t) = occCount (f j) t
    | .var x, f, σ, h, j => h j x
    | .unitVal, _, _, _, _ => rfl
    | .letUnit s b, f, σ, h, j => by
        simp [subst, occCount, occCount_subst_perm s h j, occCount_subst_perm b h j]
    | .lam _ b, f, σ, h, j => by
        simp only [subst, occCount]
        have hb := occCount_subst_perm b (substPerm_lift 1 h) (j + 1)
        simpa [show ¬(j + 1 < 1) by omega] using hb
    | .app fn a, f, σ, h, j => by
        simp [subst, occCount, occCount_subst_perm fn h j, occCount_subst_perm a h j]
    | .pair a b, f, σ, h, j => by
        simp [subst, occCount, occCount_subst_perm a h j, occCount_subst_perm b h j]
    | .letPair s b, f, σ, h, j => by
        simp only [subst, occCount, occCount_subst_perm s h j]
        have hb := occCount_subst_perm b (substPerm_lift 2 h) (j + 2)
        simpa [show ¬(j + 2 < 2) by omega] using hb
    | .inl _ v, f, σ, h, j => occCount_subst_perm v h j
    | .inr _ v, f, σ, h, j => occCount_subst_perm v h j
    | .caseSum env s _ _, f, σ, h, j => by
        simp [subst, occCount, occCountList_subst_perm env h j, occCount_subst_perm s h j]
    | .tLam b, f, σ, h, j => by
        have h' : SubstPerm f (fun x => tyShiftTerm (σ x)) := fun j x => by
          simpa [tyShiftTerm, occCount_tySubstTerm_eq] using h j x
        exact occCount_subst_perm b h' j
    | .tApp fn _, f, σ, h, j => occCount_subst_perm fn h j
    | .lightProm arg? _, f, σ, h, j => occCountOpt_subst_perm arg? h j
    | .paraProm args _, f, σ, h, j => occCountList_subst_perm args h j
    | .weakenBang s b, f, σ, h, j => by
        simp [subst, occCount, occCount_subst_perm s h j, occCount_subst_perm b h j]
    | .contractBang s b, f, σ, h, j => by
        simp only [subst, occCount, occCount_subst_perm s h j]
        have hb := occCount_subst_perm b (substPerm_lift 2 h) (j + 2)
        simpa [show ¬(j + 2 < 2) by omega] using hb

  /-- Optional subterm version of `occCount_subst_perm`. -/
  theorem occCountOpt_subst_perm : ∀ (o : Option LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstPerm f σ → ∀ j, occCountOpt j (substOpt σ o) = occCountOpt (f j) o
    | none, _, _, _, _ => rfl
    | some t, _, _, h, j => occCount_subst_perm t h j

  /-- List version of `occCount_subst_perm`. -/
  theorem occCountList_subst_perm : ∀ (ts : List LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstPerm f σ → ∀ j, occCountList j (substList σ ts) = occCountList (f j) ts
    | [], _, _, _, _ => rfl
    | t :: ts, f, _, h, j => by
        simp [substList, occCountList, occCount_subst_perm t h j, occCountList_subst_perm ts h j]
end

mutual
  /-- `Step0b` preserves `occCount` exactly at every variable index. -/
  theorem step0b_preserves_occCount : ∀ {t t' : LLLTerm}, Step0b t t' → ∀ x, occCount x t' = occCount x t
    | _, _, .betaWeaken0 _ _, _ => by simp [occCount, occCountOpt]
    | _, _, .betaWeaken1 _ _ _, _ => by simp [occCount, occCountOpt]
    | _, _, .betaContract0 b₀ u _ _ _ _, x => by
        rw [substPair_eq_subst]
        have hp : SubstPerm (· + 2) (substPairSigma (.lightProm none b₀) (.lightProm none b₀)) := by
          intro j y
          rcases y with _ | _ | y <;> simp [substPairSigma, occCount, occCountOpt]
        simpa [occCount, occCountOpt] using occCount_subst_perm u hp x
    | _, _, .betaContract1 _ b₀ u _ _ _ _ _, x => by
        rw [substContract1_eq_subst]
        have hp : SubstPerm id
            (substContract1Sigma (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)) := by
          intro j y
          rcases y with _ | _ | y <;> simp [substContract1Sigma, occCount, occCountOpt]
        have hu := occCount_subst_perm u hp (x + 2)
        simp only [id_eq] at hu
        simp only [occCount, occCountOpt, hu]
    | _, _, .betaLightLight0 _ _ _ _ _, _ => rfl
    | _, _, .betaLightLight1 _ _ _ _ _ _ _, _ => rfl
    | _, _, .betaParaLight0 _ _ _ _ _ _, _ => by
        simp [occCount, occCountList_append, occCountList, occCountOpt]
    | _, _, .betaParaLight1 _ _ _ _ _ _ _ _, _ => by
        simp [occCount, occCountList_append, occCountList, occCountOpt]
    | _, _, .betaParaPara _ _ _ _ _ _ _ _, _ => by
        simp [occCount, occCountList_append, occCountList]
    | _, _, .commWeakWeak _ _ _, _ => by simp [occCount, Nat.add_assoc]
    | _, _, .commWeakCont _ _ u, x => by
        simp [occCount, occCount_rename_add_eq 2 x u, Nat.add_assoc]
    | _, _, .commContWeak _ _ _, _ => by simp [occCount, Nat.add_assoc]
    | _, _, .commContCont _ _ u, x => by
        simp [occCount, occCount_rename_lift2_add2 x u, Nat.add_assoc]
    | _, _, .stepLetUnitL h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepLetUnitR h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepLam h, x => by simp [occCount, step0b_preserves_occCount h (x + 1)]
    | _, _, .stepAppL h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepAppR h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepPairL h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepPairR h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepLetPairL h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepLetPairR h, x => by simp [occCount, step0b_preserves_occCount h (x + 2)]
    | _, _, .stepInl h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepInr h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepCaseEnv h, x => by
        simp [occCount, step0bList_preserves_occCount h x]
    | _, _, .stepCaseScrut h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepCaseL _, _ => rfl
    | _, _, .stepCaseR _, _ => rfl
    | _, _, .stepTLam h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepTApp h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepLightPromArg h, x => by
        simp [occCount, occCountOpt, step0b_preserves_occCount h x]
    | _, _, .stepParaPromArgs h, x => by
        simp [occCount, step0bList_preserves_occCount h x]
    | _, _, .stepWeakenScrut h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepWeakenBody h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepContractScrut h, x => by simp [occCount, step0b_preserves_occCount h x]
    | _, _, .stepContractBody h, x => by simp [occCount, step0b_preserves_occCount h (x + 2)]

  /-- List version of `step0b_preserves_occCount`. -/
  theorem step0bList_preserves_occCount : ∀ {ts ts' : List LLLTerm},
      Step0bList ts ts' → ∀ x, occCountList x ts' = occCountList x ts
    | _, _, .head hs, x => by simp [occCountList, step0b_preserves_occCount hs x]
    | _, _, .tail ht, x => by simp [occCountList, step0bList_preserves_occCount ht x]
end

/-- `closedAt` exactness under any renaming satisfying `∀ x, ρ x < k' ↔ x < k`. -/
theorem closedAt_rename_iff_all :
    (∀ (t : LLLTerm) (ρ : Nat → Nat) (k k' : Nat),
      (∀ x, ρ x < k' ↔ x < k) → closedAt k' (rename ρ t) = closedAt k t) ∧
    (∀ (o : Option LLLTerm) (ρ : Nat → Nat) (k k' : Nat),
      (∀ x, ρ x < k' ↔ x < k) → closedAtOpt k' (renameOpt ρ o) = closedAtOpt k o) ∧
    (∀ (ts : List LLLTerm) (ρ : Nat → Nat) (k k' : Nat),
      (∀ x, ρ x < k' ↔ x < k) → closedAtList k' (renameList ρ ts) = closedAtList k ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x ρ k k' h; simp only [rename, closedAt, decide_eq_decide]; exact h x
  · intro _ _ _ _; rfl
  · intro s b ihs ihb ρ k k' h; simp [rename, closedAt, ihs ρ k k' h, ihb ρ k k' h]
  · intro _ b ihb ρ k k' h
    exact ihb (liftRen 1 ρ) (k + 1) (k' + 1) fun x => by
      cases x with
      | zero => simp [liftRen]
      | succ x' =>
          simp only [liftRen, show ¬(x' + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
          exact ⟨fun h1 => by have := (h x').mp (by omega); omega,
            fun h2 => by have := (h x').mpr (by omega); omega⟩
  · intro fn a ihf iha ρ k k' h; simp [rename, closedAt, ihf ρ k k' h, iha ρ k k' h]
  · intro a b iha ihb ρ k k' h; simp [rename, closedAt, iha ρ k k' h, ihb ρ k k' h]
  · intro s b ihs ihb ρ k k' h
    simp only [rename, closedAt, ihs ρ k k' h]
    congr 1
    exact ihb (liftRen 2 ρ) (k + 2) (k' + 2) fun x => by
      rcases x with _ | _ | x
      · simp [liftRen]
      · simp [liftRen]
      · simp only [liftRen, show ¬(x + 2 < 2) by omega, ↓reduceIte]
        have hx : x + 1 + 1 - 2 = x := by omega
        rw [hx]
        exact ⟨fun h1 => by have := (h x).mp (by omega); omega,
          fun h2 => by have := (h x).mpr (by omega); omega⟩
  · intro _ v ih ρ k k' h; exact ih ρ k k' h
  · intro _ v ih ρ k k' h; exact ih ρ k k' h
  · intro env s _ _ ihe ihs _ _ ρ k k' h
    simp [rename, closedAt, ihe ρ k k' h, ihs ρ k k' h]
  · intro b ih ρ k k' h; exact ih ρ k k' h
  · intro fn _ ih ρ k k' h; exact ih ρ k k' h
  · intro arg? _ ih _ ρ k k' h; exact ih ρ k k' h
  · intro args _ ih _ ρ k k' h; exact ih ρ k k' h
  · intro s b ihs ihb ρ k k' h; simp [rename, closedAt, ihs ρ k k' h, ihb ρ k k' h]
  · intro s b ihs ihb ρ k k' h
    simp only [rename, closedAt, ihs ρ k k' h]
    congr 1
    exact ihb (liftRen 2 ρ) (k + 2) (k' + 2) fun x => by
      rcases x with _ | _ | x
      · simp [liftRen]
      · simp [liftRen]
      · simp only [liftRen, show ¬(x + 2 < 2) by omega, ↓reduceIte]
        have hx : x + 1 + 1 - 2 = x := by omega
        rw [hx]
        exact ⟨fun h1 => by have := (h x).mp (by omega); omega,
          fun h2 => by have := (h x).mpr (by omega); omega⟩
  · intro _ _ _ _; rfl
  · intro t ih ρ k k' h; exact ih ρ k k' h
  · intro _ _ _ _; rfl
  · intro t ts iht ihts ρ k k' h; simp [renameList, closedAtList, iht ρ k k' h, ihts ρ k k' h]

/-- `closedAt` exactness under substitutions preserving closedness cutoff. -/
theorem closedAt_subst_iff_all :
    (∀ (t : LLLTerm) (σ : Nat → LLLTerm) (k k' : Nat),
      (∀ x, (x < k → closedAt k' (σ x) = true) ∧ (k ≤ x → ∃ y, σ x = .var y ∧ k' ≤ y)) →
      closedAt k' (subst σ t) = closedAt k t) ∧
    (∀ (o : Option LLLTerm) (σ : Nat → LLLTerm) (k k' : Nat),
      (∀ x, (x < k → closedAt k' (σ x) = true) ∧ (k ≤ x → ∃ y, σ x = .var y ∧ k' ≤ y)) →
      closedAtOpt k' (substOpt σ o) = closedAtOpt k o) ∧
    (∀ (ts : List LLLTerm) (σ : Nat → LLLTerm) (k k' : Nat),
      (∀ x, (x < k → closedAt k' (σ x) = true) ∧ (k ≤ x → ∃ y, σ x = .var y ∧ k' ≤ y)) →
      closedAtList k' (substList σ ts) = closedAtList k ts) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ k k' h
    by_cases hx : x < k
    · have hcx := (h x).1 hx; simp [subst, hcx, closedAt, hx]
    · rcases (h x).2 (by omega) with ⟨y, hy, hyk⟩
      simp [subst, hy, closedAt, hx, show ¬(y < k') by omega]
  · intro _ _ _ _; rfl
  · intro s b ihs ihb σ k k' h; simp [subst, closedAt, ihs σ k k' h, ihb σ k k' h]
  · intro _ b ihb σ k k' h
    exact ihb (liftSubst 1 σ) (k + 1) (k' + 1) fun x => by
      cases x with
      | zero => exact ⟨fun _ => by simp [liftSubst, closedAt], fun hx => by omega⟩
      | succ x' =>
          refine ⟨fun hx => ?_, fun hx => ?_⟩
          · simp only [liftSubst, show ¬(x' + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
            rw [closedAt_rename_iff_all.1 (σ x') (· + 1) k' (k' + 1) (fun y => by omega)]
            exact (h x').1 (by omega)
          · simp only [liftSubst, show ¬(x' + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel]
            rcases (h x').2 (by omega) with ⟨y, hy, hyk⟩
            exact ⟨y + 1, by simp [hy, rename], by omega⟩
  · intro fn a ihf iha σ k k' h; simp [subst, closedAt, ihf σ k k' h, iha σ k k' h]
  · intro a b iha ihb σ k k' h; simp [subst, closedAt, iha σ k k' h, ihb σ k k' h]
  · intro s b ihs ihb σ k k' h
    simp only [subst, closedAt, ihs σ k k' h]
    congr 1
    exact ihb (liftSubst 2 σ) (k + 2) (k' + 2) fun x => by
      rcases x with _ | _ | x
      · exact ⟨fun _ => by simp [liftSubst, closedAt], fun hx => by omega⟩
      · exact ⟨fun _ => by simp [liftSubst, closedAt], fun hx => by omega⟩
      · refine ⟨fun hx => ?_, fun hx => ?_⟩
        · simp only [liftSubst, show ¬(x + 2 < 2) by omega, ↓reduceIte]
          have hsub : x + 1 + 1 - 2 = x := by omega
          rw [hsub, closedAt_rename_iff_all.1 (σ x) (· + 2) k' (k' + 2) (fun y => by omega)]
          exact (h x).1 (by omega)
        · simp only [liftSubst, show ¬(x + 2 < 2) by omega, ↓reduceIte]
          have hsub : x + 1 + 1 - 2 = x := by omega
          rw [hsub]
          rcases (h x).2 (by omega) with ⟨y, hy, hyk⟩
          exact ⟨y + 2, by simp [hy, rename], by omega⟩
  · intro _ v ih σ k k' h; exact ih σ k k' h
  · intro _ v ih σ k k' h; exact ih σ k k' h
  · intro env s _ _ ihe ihs _ _ σ k k' h
    simp [subst, closedAt, ihe σ k k' h, ihs σ k k' h]
  · intro b ih σ k k' h
    refine ih (fun x => tyShiftTerm (σ x)) k k' fun x => ?_
    refine ⟨fun hx => ?_, fun hx => ?_⟩
    · simpa [tyShiftTerm, closedAt_tySubstTerm_all.1] using (h x).1 hx
    · rcases (h x).2 hx with ⟨y, hy, hyk⟩
      exact ⟨y, by simp [hy, tyShiftTerm, tySubstTerm], hyk⟩
  · intro fn _ ih σ k k' h; exact ih σ k k' h
  · intro arg? _ ih _ σ k k' h; exact ih σ k k' h
  · intro args _ ih _ σ k k' h; exact ih σ k k' h
  · intro s b ihs ihb σ k k' h; simp [subst, closedAt, ihs σ k k' h, ihb σ k k' h]
  · intro s b ihs ihb σ k k' h
    simp only [subst, closedAt, ihs σ k k' h]
    congr 1
    exact ihb (liftSubst 2 σ) (k + 2) (k' + 2) fun x => by
      rcases x with _ | _ | x
      · exact ⟨fun _ => by simp [liftSubst, closedAt], fun hx => by omega⟩
      · exact ⟨fun _ => by simp [liftSubst, closedAt], fun hx => by omega⟩
      · refine ⟨fun hx => ?_, fun hx => ?_⟩
        · simp only [liftSubst, show ¬(x + 2 < 2) by omega, ↓reduceIte]
          have hsub : x + 1 + 1 - 2 = x := by omega
          rw [hsub, closedAt_rename_iff_all.1 (σ x) (· + 2) k' (k' + 2) (fun y => by omega)]
          exact (h x).1 (by omega)
        · simp only [liftSubst, show ¬(x + 2 < 2) by omega, ↓reduceIte]
          have hsub : x + 1 + 1 - 2 = x := by omega
          rw [hsub]
          rcases (h x).2 (by omega) with ⟨y, hy, hyk⟩
          exact ⟨y + 2, by simp [hy, rename], by omega⟩
  · intro _ _ _ _; rfl
  · intro t ih σ k k' h; exact ih σ k k' h
  · intro _ _ _ _; rfl
  · intro t ts iht ihts σ k k' h; simp [substList, closedAtList, iht σ k k' h, ihts σ k k' h]

mutual
  /-- `Step0b` preserves `closedAt` exactly at every binder depth. -/
  theorem step0b_preserves_closedAt_iff :
      ∀ {t t' : LLLTerm}, Step0b t t' → ∀ k, closedAt k t' = closedAt k t
    | _, _, .betaWeaken0 _ _, _ => by simp [closedAt, closedAtOpt]
    | _, _, .betaWeaken1 _ _ _, _ => by simp [closedAt, closedAtOpt]
    | _, _, .betaContract0 b₀ u _ _ _ _, k => by
        rw [substPair_eq_subst]
        have hu := closedAt_subst_iff_all.1 u
          (substPairSigma (.lightProm none b₀) (.lightProm none b₀)) (k + 2) k fun x => by
          rcases x with _ | _ | x
          · exact ⟨fun _ => by simp [substPairSigma, closedAt, closedAtOpt], fun hx => by omega⟩
          · exact ⟨fun _ => by simp [substPairSigma, closedAt, closedAtOpt], fun hx => by omega⟩
          · exact ⟨fun hx => by simp [substPairSigma, closedAt]; omega,
              fun hx => ⟨x, by rfl, by omega⟩⟩
        simpa [closedAt, closedAtOpt] using hu
    | _, _, .betaContract1 _ b₀ u _ _ _ _ _, k => by
        rw [substContract1_eq_subst]
        have hu := closedAt_subst_iff_all.1 u
          (substContract1Sigma (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀))
          (k + 2) (k + 2) fun x => by
          rcases x with _ | _ | x
          · exact ⟨fun _ => by simp [substContract1Sigma, closedAt, closedAtOpt], fun hx => by omega⟩
          · exact ⟨fun _ => by simp [substContract1Sigma, closedAt, closedAtOpt], fun hx => by omega⟩
          · exact ⟨fun hx => by simp [substContract1Sigma, closedAt]; omega,
              fun hx => ⟨x + 2, rfl, by omega⟩⟩
        simp [closedAt, closedAtOpt, hu]
    | _, _, .betaLightLight0 _ _ _ _ _, _ => rfl
    | _, _, .betaLightLight1 _ _ _ _ _ _ _, _ => rfl
    | _, _, .betaParaLight0 _ _ _ _ _ _, _ => by
        simp [closedAt, closedAtList_append, closedAtList, closedAtOpt]
    | _, _, .betaParaLight1 _ _ _ _ _ _ _ _, _ => by
        simp [closedAt, closedAtList_append, closedAtList, closedAtOpt]
    | _, _, .betaParaPara _ _ _ _ _ _ _ _, _ => by
        simp [closedAt, closedAtList_append, closedAtList]
    | _, _, .commWeakWeak _ _ _, _ => by simp [closedAt, Bool.and_assoc]
    | _, _, .commWeakCont _ _ u, k => by
        have hu := closedAt_rename_iff_all.1 u (· + 2) k (k + 2) fun x => by omega
        simp [closedAt, hu, Bool.and_assoc]
    | _, _, .commContWeak _ _ _, _ => by simp [closedAt, Bool.and_assoc]
    | _, _, .commContCont _ _ u, k => by
        have hu := closedAt_rename_iff_all.1 u (liftRen 2 (· + 2)) (k + 2) (k + 4) fun x => by
          rcases x with _ | _ | x
          · simp [liftRen]
          · simp [liftRen]
          · simp only [liftRen, show ¬(x + 2 < 2) by omega, ↓reduceIte]
            constructor <;> intro h <;> omega
        simp [closedAt, hu, Bool.and_assoc]
    | _, _, .stepLetUnitL h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepLetUnitR h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepLam h, k => by simp [closedAt, step0b_preserves_closedAt_iff h (k + 1)]
    | _, _, .stepAppL h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepAppR h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepPairL h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepPairR h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepLetPairL h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepLetPairR h, k => by simp [closedAt, step0b_preserves_closedAt_iff h (k + 2)]
    | _, _, .stepInl h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepInr h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepCaseEnv h, k => by
        simp [closedAt, step0bList_preserves_closedAt_iff h k]
    | _, _, .stepCaseScrut h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepCaseL _, _ => rfl
    | _, _, .stepCaseR _, _ => rfl
    | _, _, .stepTLam h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepTApp h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepLightPromArg h, k => by
        simp [closedAt, closedAtOpt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepParaPromArgs h, k => by
        simp [closedAt, step0bList_preserves_closedAt_iff h k]
    | _, _, .stepWeakenScrut h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepWeakenBody h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepContractScrut h, k => by simp [closedAt, step0b_preserves_closedAt_iff h k]
    | _, _, .stepContractBody h, k => by simp [closedAt, step0b_preserves_closedAt_iff h (k + 2)]

  /-- List version of `step0b_preserves_closedAt_iff`. -/
  theorem step0bList_preserves_closedAt_iff :
      ∀ {ts ts' : List LLLTerm}, Step0bList ts ts' → ∀ k, closedAtList k ts' = closedAtList k ts
    | _, _, .head hs, k => by simp [closedAtList, step0b_preserves_closedAt_iff hs k]
    | _, _, .tail ht, k => by simp [closedAtList, step0bList_preserves_closedAt_iff ht k]
end

mutual
  /-- Renaming preserves `NoBetaMulAndElimComm0`. -/
  theorem noBetaMul_rename (ρ : Nat → Nat) : ∀ {t : LLLTerm},
      NoBetaMulAndElimComm0 t → NoBetaMulAndElimComm0 (rename ρ t)
    | .var _, _ => trivial
    | .unitVal, _ => trivial
    | .letUnit s b, h => by
        rcases h with ⟨h1, h2, hs, hb⟩
        refine ⟨?_, ?_, noBetaMul_rename ρ (t := s) hs, noBetaMul_rename ρ (t := b) hb⟩
        · cases s <;> simp [isUnit, rename] at h1 ⊢
        · cases s <;> simp [isWc, rename] at h2 ⊢
    | .lam _ b, h => noBetaMul_rename (liftRen 1 ρ) (t := b) h
    | .app f a, h => by
        rcases h with ⟨h1, h2, hf, ha⟩
        refine ⟨?_, ?_, noBetaMul_rename ρ (t := f) hf, noBetaMul_rename ρ (t := a) ha⟩
        · cases f with
          | lam ty b =>
              intro ty' b' heq
              simp only [rename, LLLTerm.lam.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [occCount_rename_lift_eq 1 ρ b Nat.zero_lt_one]
              exact h1 ty b rfl
          | _ => intro _ _ heq; simp [rename] at heq
        · cases f <;> simp [isWc, rename] at h2 ⊢
    | .pair a b, h => ⟨noBetaMul_rename ρ (t := a) h.1, noBetaMul_rename ρ (t := b) h.2⟩
    | .letPair s b, h => by
        rcases h with ⟨h1, h2, hs, hb⟩
        refine ⟨?_, ?_, noBetaMul_rename ρ (t := s) hs,
          noBetaMul_rename (liftRen 2 ρ) (t := b) hb⟩
        · cases s with
          | pair a b' =>
              intro a' b'' heq ⟨h0, h1'⟩
              simp only [rename, LLLTerm.pair.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [occCount_rename_lift_eq 2 ρ b (i := 0) (by omega)] at h0
              rw [occCount_rename_lift_eq 2 ρ b (i := 1) (by omega)] at h1'
              exact h1 a b' rfl ⟨h0, h1'⟩
          | _ => intro _ _ heq; simp [rename] at heq
        · cases s <;> simp [isWc, rename] at h2 ⊢
    | .inl _ v, h => noBetaMul_rename ρ (t := v) h
    | .inr _ v, h => noBetaMul_rename ρ (t := v) h
    | .caseSum env s _ _, h => by
        rcases h with ⟨h1, h2, h3, he, hs, hu1, hu2⟩
        refine ⟨?_, ?_, ?_, noBetaMulList_rename ρ (ts := env) he,
          noBetaMul_rename ρ (t := s) hs, hu1, hu2⟩
        · cases s with
          | inl ty v =>
              intro ty' v' heq ⟨h0, hi, hc⟩
              simp only [rename, LLLTerm.inl.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [renameList_length_eq] at hi hc
              exact h1 ty v rfl ⟨h0, hi, hc⟩
          | _ => intro _ _ heq; simp [rename] at heq
        · cases s with
          | inr ty v =>
              intro ty' v' heq ⟨h0, hi, hc⟩
              simp only [rename, LLLTerm.inr.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [renameList_length_eq] at hi hc
              exact h2 ty v rfl ⟨h0, hi, hc⟩
          | _ => intro _ _ heq; simp [rename] at heq
        · cases s <;> simp [isWc, rename] at h3 ⊢
    | .tLam b, h => noBetaMul_rename ρ (t := b) h
    | .tApp f _, h => by
        rcases h with ⟨h1, h2, hf⟩
        refine ⟨?_, ?_, noBetaMul_rename ρ (t := f) hf⟩
        · cases f <;> simp [isTLam, rename] at h1 ⊢
        · cases f <;> simp [isWc, rename] at h2 ⊢
    | .lightProm arg? _, h => noBetaMulOpt_rename ρ (o := arg?) h
    | .paraProm args _, h => noBetaMulList_rename ρ (ts := args) h
    | .weakenBang s b, h =>
        ⟨noBetaMul_rename ρ (t := s) h.1, noBetaMul_rename ρ (t := b) h.2⟩
    | .contractBang s b, h =>
        ⟨noBetaMul_rename ρ (t := s) h.1, noBetaMul_rename (liftRen 2 ρ) (t := b) h.2⟩

  /-- Optional subterm version of `noBetaMul_rename`. -/
  theorem noBetaMulOpt_rename (ρ : Nat → Nat) : ∀ {o : Option LLLTerm},
      NoBetaMulAndElimComm0Opt o → NoBetaMulAndElimComm0Opt (renameOpt ρ o)
    | none, _ => trivial
    | some t, h => noBetaMul_rename ρ (t := t) h

  /-- List version of `noBetaMul_rename`. -/
  theorem noBetaMulList_rename (ρ : Nat → Nat) : ∀ {ts : List LLLTerm},
      NoBetaMulAndElimComm0List ts → NoBetaMulAndElimComm0List (renameList ρ ts)
    | [], _ => trivial
    | t :: ts, h => ⟨noBetaMul_rename ρ (t := t) h.1, noBetaMulList_rename ρ (ts := ts) h.2⟩
end

/-- `BoxOrVarSubst`: every variable maps to `.var y` or `.lightProm arg? b₀` with
`NoBetaMulAndElimComm0Opt arg?`. -/
def BoxOrVarSubst (σ : Nat → LLLTerm) : Prop :=
  ∀ x, (∃ y, σ x = .var y) ∨
    (∃ arg? b₀, σ x = .lightProm arg? b₀ ∧ NoBetaMulAndElimComm0Opt arg?)

/-- Lifting preserves `BoxOrVarSubst`. -/
theorem boxOrVarSubst_lift (k : Nat) {σ : Nat → LLLTerm} (hσ : BoxOrVarSubst σ) :
    BoxOrVarSubst (liftSubst k σ) := by
  intro x
  by_cases hx : x < k
  · left; exact ⟨x, by simp [liftSubst, hx]⟩
  · rcases hσ (x - k) with ⟨y, hy⟩ | ⟨arg?, b₀, hb, harg⟩
    · left; exact ⟨y + k, by simp [liftSubst, hx, hy, rename]⟩
    · right; exact ⟨renameOpt (· + k) arg?, b₀,
        by simp [liftSubst, hx, hb, rename], noBetaMulOpt_rename (· + k) harg⟩

/-- Length preservation for `tySubstTermList`. -/
private theorem tySubstTermList_length_eq (τ : Nat → LLLTy) (ts : List LLLTerm) :
    (tySubstTermList τ ts).length = ts.length := by
  induction ts with | nil => rfl | cons _ _ ih => simp [tySubstTermList, ih]

mutual
  /-- Type substitution preserves `NoBetaMulAndElimComm0`. -/
  theorem noBetaMul_tySubstTerm (τ : Nat → LLLTy) : ∀ {t : LLLTerm},
      NoBetaMulAndElimComm0 t → NoBetaMulAndElimComm0 (tySubstTerm τ t)
    | .var _, _ => trivial
    | .unitVal, _ => trivial
    | .letUnit s b, h => by
        rcases h with ⟨h1, h2, hs, hb⟩
        refine ⟨?_, ?_, noBetaMul_tySubstTerm τ (t := s) hs,
          noBetaMul_tySubstTerm τ (t := b) hb⟩
        · cases s <;> simp [isUnit, tySubstTerm] at h1 ⊢
        · cases s <;> simp [isWc, tySubstTerm] at h2 ⊢
    | .lam _ b, h => noBetaMul_tySubstTerm τ (t := b) h
    | .app f a, h => by
        rcases h with ⟨h1, h2, hf, ha⟩
        refine ⟨?_, ?_, noBetaMul_tySubstTerm τ (t := f) hf,
          noBetaMul_tySubstTerm τ (t := a) ha⟩
        · cases f with
          | lam ty b =>
              intro ty' b' heq
              simp only [tySubstTerm, LLLTerm.lam.injEq] at heq
              rcases heq with ⟨_, rfl⟩
              rw [occCount_tySubstTerm_eq]
              exact h1 ty b rfl
          | _ => intro _ _ heq; simp [tySubstTerm] at heq
        · cases f <;> simp [isWc, tySubstTerm] at h2 ⊢
    | .pair a b, h =>
        ⟨noBetaMul_tySubstTerm τ (t := a) h.1, noBetaMul_tySubstTerm τ (t := b) h.2⟩
    | .letPair s b, h => by
        rcases h with ⟨h1, h2, hs, hb⟩
        refine ⟨?_, ?_, noBetaMul_tySubstTerm τ (t := s) hs,
          noBetaMul_tySubstTerm τ (t := b) hb⟩
        · cases s with
          | pair a b' =>
              intro a' b'' heq ⟨h0, h1'⟩
              simp only [tySubstTerm, LLLTerm.pair.injEq] at heq
              rcases heq with ⟨rfl, rfl⟩
              rw [occCount_tySubstTerm_eq b τ 0] at h0
              rw [occCount_tySubstTerm_eq b τ 1] at h1'
              exact h1 a b' rfl ⟨h0, h1'⟩
          | _ => intro _ _ heq; simp [tySubstTerm] at heq
        · cases s <;> simp [isWc, tySubstTerm] at h2 ⊢
    | .inl _ v, h => noBetaMul_tySubstTerm τ (t := v) h
    | .inr _ v, h => noBetaMul_tySubstTerm τ (t := v) h
    | .caseSum env s u₁ u₂, h => by
        rcases h with ⟨h1, h2, h3, he, hs, hu1, hu2⟩
        refine ⟨?_, ?_, ?_, noBetaMulList_tySubstTerm τ (ts := env) he,
          noBetaMul_tySubstTerm τ (t := s) hs,
          noBetaMul_tySubstTerm τ (t := u₁) hu1,
          noBetaMul_tySubstTerm τ (t := u₂) hu2⟩
        · cases s with
          | inl ty v =>
              intro ty' v' heq ⟨h0, hi, hc⟩
              simp only [tySubstTerm, LLLTerm.inl.injEq] at heq
              rcases heq with ⟨_, rfl⟩
              simp only [occCount_tySubstTerm_eq, tySubstTermList_length_eq,
                closedAt_tySubstTerm_all.1] at h0 hi hc
              exact h1 ty v rfl ⟨h0, hi, hc⟩
          | _ => intro _ _ heq; simp [tySubstTerm] at heq
        · cases s with
          | inr ty v =>
              intro ty' v' heq ⟨h0, hi, hc⟩
              simp only [tySubstTerm, LLLTerm.inr.injEq] at heq
              rcases heq with ⟨_, rfl⟩
              simp only [occCount_tySubstTerm_eq, tySubstTermList_length_eq,
                closedAt_tySubstTerm_all.1] at h0 hi hc
              exact h2 ty v rfl ⟨h0, hi, hc⟩
          | _ => intro _ _ heq; simp [tySubstTerm] at heq
        · cases s <;> simp [isWc, tySubstTerm] at h3 ⊢
    | .tLam b, h => noBetaMul_tySubstTerm (liftTySubst τ) (t := b) h
    | .tApp f _, h => by
        rcases h with ⟨h1, h2, hf⟩
        refine ⟨?_, ?_, noBetaMul_tySubstTerm τ (t := f) hf⟩
        · cases f <;> simp [isTLam, tySubstTerm] at h1 ⊢
        · cases f <;> simp [isWc, tySubstTerm] at h2 ⊢
    | .lightProm arg? _, h => noBetaMulOpt_tySubstTerm τ (o := arg?) h
    | .paraProm args _, h => noBetaMulList_tySubstTerm τ (ts := args) h
    | .weakenBang s b, h =>
        ⟨noBetaMul_tySubstTerm τ (t := s) h.1, noBetaMul_tySubstTerm τ (t := b) h.2⟩
    | .contractBang s b, h =>
        ⟨noBetaMul_tySubstTerm τ (t := s) h.1, noBetaMul_tySubstTerm τ (t := b) h.2⟩

  /-- Optional subterm version of `noBetaMul_tySubstTerm`. -/
  theorem noBetaMulOpt_tySubstTerm (τ : Nat → LLLTy) : ∀ {o : Option LLLTerm},
      NoBetaMulAndElimComm0Opt o → NoBetaMulAndElimComm0Opt (tySubstTermOpt τ o)
    | none, _ => trivial
    | some t, h => noBetaMul_tySubstTerm τ (t := t) h

  /-- List version of `noBetaMul_tySubstTerm`. -/
  theorem noBetaMulList_tySubstTerm (τ : Nat → LLLTy) : ∀ {ts : List LLLTerm},
      NoBetaMulAndElimComm0List ts → NoBetaMulAndElimComm0List (tySubstTermList τ ts)
    | [], _ => trivial
    | t :: ts, h =>
        ⟨noBetaMul_tySubstTerm τ (t := t) h.1, noBetaMulList_tySubstTerm τ (ts := ts) h.2⟩
end

/-- `NoBetaMulAndElimComm0` is preserved by any `BoxOrVarSubst`. -/
theorem noBetaMul_subst_all :
    (∀ (t : LLLTerm) (σ : Nat → LLLTerm), BoxOrVarSubst σ →
      NoBetaMulAndElimComm0 t → NoBetaMulAndElimComm0 (subst σ t)) ∧
    (∀ (o : Option LLLTerm) (σ : Nat → LLLTerm), BoxOrVarSubst σ →
      NoBetaMulAndElimComm0Opt o → NoBetaMulAndElimComm0Opt (substOpt σ o)) ∧
    (∀ (ts : List LLLTerm) (σ : Nat → LLLTerm), BoxOrVarSubst σ →
      NoBetaMulAndElimComm0List ts → NoBetaMulAndElimComm0List (substList σ ts)) := by
  refine lllTerm_inductWithList ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro x σ hσ _
    rcases hσ x with ⟨y, hy⟩ | ⟨arg?, b₀, hb, harg⟩
    · simp [subst, hy, NoBetaMulAndElimComm0]
    · simp only [subst, hb, NoBetaMulAndElimComm0]
      exact harg
  · intro _ _ _; trivial
  · intro s b ihs ihb σ hσ h
    rcases h with ⟨h1, h2, hs, hb⟩
    refine ⟨?_, ?_, ihs σ hσ hs, ihb σ hσ hb⟩
    · cases s with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isUnit]
          · simp [subst, hbox, isUnit]
      | _ => simp [subst, isUnit] at h1 ⊢
    · cases s with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isWc]
          · simp [subst, hbox, isWc]
      | _ => simp [subst, isWc] at h2 ⊢
  · intro _ b ihb σ hσ h; exact ihb (liftSubst 1 σ) (boxOrVarSubst_lift 1 hσ) h
  · intro fn a ihf iha σ hσ h
    rcases h with ⟨h1, h2, hf, ha⟩
    refine ⟨?_, ?_, ihf σ hσ hf, iha σ hσ ha⟩
    · cases fn with
      | var x =>
          intro ty b heq
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy] at heq
          · simp [subst, hbox] at heq
      | lam ty b =>
          intro ty' b' heq
          simp only [subst, LLLTerm.lam.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [occCount_subst_lift_all.1 b 1 σ Nat.zero_lt_one]
          exact h1 ty b rfl
      | _ => intro _ _ heq; simp [subst] at heq
    · cases fn with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isWc]
          · simp [subst, hbox, isWc]
      | _ => simp [subst, isWc] at h2 ⊢
  · intro a b iha ihb σ hσ h; exact ⟨iha σ hσ h.1, ihb σ hσ h.2⟩
  · intro s b ihs ihb σ hσ h
    rcases h with ⟨h1, h2, hs, hb⟩
    refine ⟨?_, ?_, ihs σ hσ hs, ihb (liftSubst 2 σ) (boxOrVarSubst_lift 2 hσ) hb⟩
    · cases s with
      | var x =>
          intro a' b' heq
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy] at heq
          · simp [subst, hbox] at heq
      | pair a' b' =>
          intro a'' b'' heq ⟨h0, h1'⟩
          simp only [subst, LLLTerm.pair.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [occCount_subst_lift_all.1 b 2 σ (i := 0) (by omega)] at h0
          rw [occCount_subst_lift_all.1 b 2 σ (i := 1) (by omega)] at h1'
          exact h1 a' b' rfl ⟨h0, h1'⟩
      | _ => intro _ _ heq; simp [subst] at heq
    · cases s with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isWc]
          · simp [subst, hbox, isWc]
      | _ => simp [subst, isWc] at h2 ⊢
  · intro _ v ihv σ hσ h; exact ihv σ hσ h
  · intro _ v ihv σ hσ h; exact ihv σ hσ h
  · intro env s _ _ ihe ihs _ _ σ hσ h
    rcases h with ⟨h1, h2, h3, he, hs, hu1, hu2⟩
    refine ⟨?_, ?_, ?_, ihe σ hσ he, ihs σ hσ hs, hu1, hu2⟩
    · cases s with
      | var x =>
          intro ty v heq
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy] at heq
          · simp [subst, hbox] at heq
      | inl ty v =>
          intro ty' v' heq ⟨h0, hi, hc⟩
          simp only [subst, LLLTerm.inl.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [substList_length_eq] at hi hc
          exact h1 ty v rfl ⟨h0, hi, hc⟩
      | _ => intro _ _ heq; simp [subst] at heq
    · cases s with
      | var x =>
          intro ty v heq
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy] at heq
          · simp [subst, hbox] at heq
      | inr ty v =>
          intro ty' v' heq ⟨h0, hi, hc⟩
          simp only [subst, LLLTerm.inr.injEq] at heq
          rcases heq with ⟨rfl, rfl⟩
          rw [substList_length_eq] at hi hc
          exact h2 ty v rfl ⟨h0, hi, hc⟩
      | _ => intro _ _ heq; simp [subst] at heq
    · cases s with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isWc]
          · simp [subst, hbox, isWc]
      | _ => simp [subst, isWc] at h3 ⊢
  · intro b ihb σ hσ h
    exact ihb (fun x => tyShiftTerm (σ x)) (fun x => by
      rcases hσ x with ⟨y, hy⟩ | ⟨arg?, b₀, hb, harg⟩
      · left; exact ⟨y, by simp [tyShiftTerm, tySubstTerm, hy]⟩
      · right; exact ⟨tySubstTermOpt (fun k => .tvar (k + 1)) arg?,
          tyShiftTerm b₀, by simp [tyShiftTerm, tySubstTerm, hb],
          noBetaMulOpt_tySubstTerm (fun k => .tvar (k + 1)) harg⟩) h
  · intro fn _ ihf σ hσ h
    rcases h with ⟨h1, h2, hf⟩
    refine ⟨?_, ?_, ihf σ hσ hf⟩
    · cases fn with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isTLam]
          · simp [subst, hbox, isTLam]
      | _ => simp [subst, isTLam] at h1 ⊢
    · cases fn with
      | var x =>
          rcases hσ x with ⟨y, hy⟩ | ⟨_, _, hbox⟩
          · simp [subst, hy, isWc]
          · simp [subst, hbox, isWc]
      | _ => simp [subst, isWc] at h2 ⊢
  · intro arg? _ iho _ σ hσ h; exact iho σ hσ h
  · intro args _ ihl _ σ hσ h; exact ihl σ hσ h
  · intro s b ihs ihb σ hσ h; exact ⟨ihs σ hσ h.1, ihb σ hσ h.2⟩
  · intro s b ihs ihb σ hσ h; exact ⟨ihs σ hσ h.1, ihb (liftSubst 2 σ) (boxOrVarSubst_lift 2 hσ) h.2⟩
  · intro _ _ _; trivial
  · intro t iht σ hσ h; exact iht σ hσ h
  · intro _ _ _; trivial
  · intro t ts iht ihts σ hσ h; exact ⟨iht σ hσ h.1, ihts σ hσ h.2⟩

/-- Shape stability of non-`weakenBang`/non-`contractBang` terms under `Step0b`. -/
theorem step0b_preserves_shape : ∀ {s s' : LLLTerm},
    Step0 false true s s' → isWc s = false →
    isWc s' = false ∧ isUnit s' = isUnit s ∧ isTLam s' = isTLam s ∧
    (∀ ty b', s' = .lam ty b' → ∃ b, s = .lam ty b ∧ Step0b b b') ∧
    (∀ a' b', s' = .pair a' b' → ∃ a b, s = .pair a b) ∧
    (∀ ty v', s' = .inl ty v' → ∃ v, s = .inl ty v) ∧
    (∀ ty v', s' = .inr ty v' → ∃ v, s = .inr ty v) := by
  intro s s' h hwc
  cases s with
  | weakenBang _ _ => simp [isWc] at hwc
  | contractBang _ _ => simp [isWc] at hwc
  | var _ => cases h
  | unitVal => cases h
  | lightProm _ _ =>
      cases h with
      | betaLightLight0 _ _ _ _ _ | betaLightLight1 _ _ _ _ _ _ _ | stepLightPromArg _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | paraProm _ _ =>
      cases h with
      | betaParaLight0 _ _ _ _ _ _ | betaParaLight1 _ _ _ _ _ _ _ _
      | betaParaPara _ _ _ _ _ _ _ _ | stepParaPromArgs _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | letUnit _ _ =>
      cases h with
      | betaUnit _ hA | commLetUnitWeak _ _ _ hA | commLetUnitCont _ _ _ hA => cases hA
      | stepLetUnitL _ | stepLetUnitR _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | lam ty b =>
      cases h with
      | stepLam hb =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => (by cases heq; exact ⟨b, rfl, hb⟩),
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | app _ _ =>
      cases h with
      | betaLolli _ _ _ hA _ | commAppWeak _ _ _ hA | commAppCont _ _ _ hA => cases hA
      | stepAppL _ | stepAppR _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | pair a b =>
      cases h with
      | stepPairL _ | stepPairR _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq, fun _ _ _ => ⟨a, b, rfl⟩,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | letPair _ _ =>
      cases h with
      | betaTensor _ _ _ hA _ _ | commLetPairWeak _ _ _ hA | commLetPairCont _ _ _ hA => cases hA
      | stepLetPairL _ | stepLetPairR _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | inl ty v =>
      cases h with
      | stepInl _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => (by cases heq; exact ⟨v, rfl⟩),
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | inr ty v =>
      cases h with
      | stepInr _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => (by cases heq; exact ⟨v, rfl⟩)⟩
  | caseSum _ _ _ _ =>
      cases h with
      | betaOplusL _ _ _ _ _ hA _ _ _ | betaOplusR _ _ _ _ _ hA _ _ _
      | commCaseSumWeak _ _ _ _ _ hA | commCaseSumCont _ _ _ _ _ hA => cases hA
      | stepCaseEnv _ | stepCaseScrut _ | stepCaseL _ | stepCaseR _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | tLam _ =>
      cases h with
      | stepTLam _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩
  | tApp _ _ =>
      cases h with
      | betaForall _ _ hA | commTAppWeak _ _ _ hA | commTAppCont _ _ _ hA => cases hA
      | stepTApp _ =>
          exact ⟨rfl, rfl, rfl, fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq,
            fun _ _ heq => LLLTerm.noConfusion heq⟩

/-- List step preserves list length for `Step0bList`. -/
private theorem step0bList_length_eq :
    ∀ {xs ys : List LLLTerm}, Step0bList xs ys → ys.length = xs.length
  | _, _, .head _ => rfl
  | _, _, .tail h => by simp [step0bList_length_eq h]

mutual
  /-- `Step0b` preserves `NoBetaMulAndElimComm0`. -/
  theorem step0b_preserves_noBetaMul : ∀ {t t' : LLLTerm},
      Step0 false true t t' → NoBetaMulAndElimComm0 t → NoBetaMulAndElimComm0 t'
    | _, _, .betaWeaken0 _ _, hno => hno.2
    | _, _, .betaWeaken1 _ _ _, hno => ⟨hno.1, hno.2⟩
    | _, _, .betaContract0 b₀ u _ _ _ _, hno => by
        rw [substPair_eq_subst]
        refine noBetaMul_subst_all.1 u _ (fun x => ?_) hno.2
        rcases x with _ | _ | x
        · exact Or.inr ⟨none, b₀, rfl, trivial⟩
        · exact Or.inr ⟨none, b₀, rfl, trivial⟩
        · exact Or.inl ⟨x, rfl⟩
    | _, _, .betaContract1 _ b₀ u _ _ _ _ _, hno => by
        refine ⟨hno.1, ?_⟩
        rw [substContract1_eq_subst]
        refine noBetaMul_subst_all.1 u _ (fun x => ?_) hno.2
        rcases x with _ | _ | x
        · exact Or.inr ⟨some (.var 0), b₀, rfl, trivial⟩
        · exact Or.inr ⟨some (.var 1), b₀, rfl, trivial⟩
        · exact Or.inl ⟨x + 2, rfl⟩
    | _, _, .betaLightLight0 _ _ _ _ _, _ => trivial
    | _, _, .betaLightLight1 _ _ _ _ _ _ _, hno => hno
    | _, _, .betaParaLight0 _ _ _ _ _ _, hno => by
        simp only [NoBetaMulAndElimComm0, noBetaMulList_append, NoBetaMulAndElimComm0List] at hno ⊢
        exact ⟨hno.1.1, hno.2⟩
    | _, _, .betaParaLight1 _ _ _ _ _ _ _ _, hno => by
        simp only [NoBetaMulAndElimComm0, noBetaMulList_append, NoBetaMulAndElimComm0List] at hno ⊢
        exact hno
    | _, _, .betaParaPara _ _ _ _ _ _ _ _, hno => by
        simp only [NoBetaMulAndElimComm0, noBetaMulList_append, NoBetaMulAndElimComm0List] at hno ⊢
        exact ⟨⟨hno.1.1, hno.1.2.1⟩, hno.2⟩
    | _, _, .commWeakWeak _ _ _, hno => ⟨hno.1.1, hno.1.2, hno.2⟩
    | _, _, .commWeakCont _ _ u, hno => ⟨hno.1.1, hno.1.2, noBetaMul_rename (· + 2) hno.2⟩
    | _, _, .commContWeak _ _ _, hno => ⟨hno.1.1, hno.1.2, hno.2⟩
    | _, _, .commContCont _ _ u, hno =>
        ⟨hno.1.1, hno.1.2, noBetaMul_rename (liftRen 2 (· + 2)) hno.2⟩
    | _, _, .stepLetUnitL h, hno => by
        have hsh := step0b_preserves_shape h hno.2.1
        exact ⟨by simp [hsh.2.1, hno.1], hsh.1,
          step0b_preserves_noBetaMul h hno.2.2.1, hno.2.2.2⟩
    | _, _, .stepLetUnitR h, hno =>
        ⟨hno.1, hno.2.1, hno.2.2.1, step0b_preserves_noBetaMul h hno.2.2.2⟩
    | _, _, .stepLam h, hno => by
        dsimp only [NoBetaMulAndElimComm0] at hno ⊢
        exact step0b_preserves_noBetaMul (t := _) (t' := _) h hno
    | _, _, .stepAppL h, hno => by
        have hsh := step0b_preserves_shape h hno.2.1
        refine ⟨fun ty b' heq h0 => ?_, hsh.1,
          step0b_preserves_noBetaMul h hno.2.2.1, hno.2.2.2⟩
        rcases hsh.2.2.2.1 ty b' heq with ⟨b, rfl, hb⟩
        rw [step0b_preserves_occCount hb 0] at h0
        exact hno.1 ty b rfl h0
    | _, _, .stepAppR h, hno =>
        ⟨hno.1, hno.2.1, hno.2.2.1, step0b_preserves_noBetaMul h hno.2.2.2⟩
    | _, _, .stepPairL h, hno => ⟨step0b_preserves_noBetaMul h hno.1, hno.2⟩
    | _, _, .stepPairR h, hno => ⟨hno.1, step0b_preserves_noBetaMul h hno.2⟩
    | _, _, .stepLetPairL h, hno => by
        have hsh := step0b_preserves_shape h hno.2.1
        refine ⟨fun a' b' heq => ?_, hsh.1,
          step0b_preserves_noBetaMul h hno.2.2.1, hno.2.2.2⟩
        rcases hsh.2.2.2.2.1 a' b' heq with ⟨a, b, rfl⟩
        exact hno.1 a b rfl
    | _, _, .stepLetPairR h, hno => by
        refine ⟨fun a b' heq ⟨h0, h1⟩ => ?_, hno.2.1,
          hno.2.2.1, step0b_preserves_noBetaMul h hno.2.2.2⟩
        rw [step0b_preserves_occCount h 0] at h0
        rw [step0b_preserves_occCount h 1] at h1
        exact hno.1 a b' heq ⟨h0, h1⟩
    | _, _, .stepInl h, hno => by
        dsimp only [NoBetaMulAndElimComm0] at hno ⊢
        exact step0b_preserves_noBetaMul (t := _) (t' := _) h hno
    | _, _, .stepInr h, hno => by
        dsimp only [NoBetaMulAndElimComm0] at hno ⊢
        exact step0b_preserves_noBetaMul (t := _) (t' := _) h hno
    | _, _, .stepCaseEnv h, hno => by
        refine ⟨fun ty v heq ⟨h0, hi, hc⟩ => ?_, fun ty v heq ⟨h0, hi, hc⟩ => ?_,
          hno.2.2.1, step0bList_preserves_noBetaMul h hno.2.2.2.1,
          hno.2.2.2.2.1, hno.2.2.2.2.2.1, hno.2.2.2.2.2.2⟩
        · rw [step0bList_length_eq h] at hi hc; exact hno.1 ty v heq ⟨h0, hi, hc⟩
        · rw [step0bList_length_eq h] at hi hc; exact hno.2.1 ty v heq ⟨h0, hi, hc⟩
    | _, _, .stepCaseScrut h, hno => by
        have hsh := step0b_preserves_shape h hno.2.2.1
        refine ⟨fun ty v' heq hc => ?_, fun ty v' heq hc => ?_, hsh.1,
          hno.2.2.2.1, step0b_preserves_noBetaMul h hno.2.2.2.2.1,
          hno.2.2.2.2.2.1, hno.2.2.2.2.2.2⟩
        · rcases hsh.2.2.2.2.2.1 ty v' heq with ⟨v, rfl⟩; exact hno.1 ty v rfl hc
        · rcases hsh.2.2.2.2.2.2 ty v' heq with ⟨v, rfl⟩; exact hno.2.1 ty v rfl hc
    | _, _, .stepCaseL h, hno => by
        refine ⟨fun ty v heq ⟨h0, hi, hc⟩ => ?_, hno.2.1, hno.2.2.1,
          hno.2.2.2.1, hno.2.2.2.2.1, step0b_preserves_noBetaMul h hno.2.2.2.2.2.1,
          hno.2.2.2.2.2.2⟩
        rw [step0b_preserves_occCount h 0] at h0
        simp only [step0b_preserves_occCount h _] at hi
        rw [step0b_preserves_closedAt_iff h _] at hc
        exact hno.1 ty v heq ⟨h0, hi, hc⟩
    | _, _, .stepCaseR h, hno => by
        refine ⟨hno.1, fun ty v heq ⟨h0, hi, hc⟩ => ?_, hno.2.2.1,
          hno.2.2.2.1, hno.2.2.2.2.1, hno.2.2.2.2.2.1,
          step0b_preserves_noBetaMul h hno.2.2.2.2.2.2⟩
        rw [step0b_preserves_occCount h 0] at h0
        simp only [step0b_preserves_occCount h _] at hi
        rw [step0b_preserves_closedAt_iff h _] at hc
        exact hno.2.1 ty v heq ⟨h0, hi, hc⟩
    | _, _, .stepTLam h, hno => by
        dsimp only [NoBetaMulAndElimComm0] at hno ⊢
        exact step0b_preserves_noBetaMul (t := _) (t' := _) h hno
    | _, _, .stepTApp h, hno => by
        have hsh := step0b_preserves_shape h hno.2.1
        exact ⟨by simp [hsh.2.2.1, hno.1], hsh.1, step0b_preserves_noBetaMul h hno.2.2⟩
    | _, _, .stepLightPromArg h, hno => by
        simp only [NoBetaMulAndElimComm0, NoBetaMulAndElimComm0Opt] at hno ⊢
        exact step0b_preserves_noBetaMul h hno
    | _, _, .stepParaPromArgs h, hno => step0bList_preserves_noBetaMul h hno
    | _, _, .stepWeakenScrut h, hno => ⟨step0b_preserves_noBetaMul h hno.1, hno.2⟩
    | _, _, .stepWeakenBody h, hno => ⟨hno.1, step0b_preserves_noBetaMul h hno.2⟩
    | _, _, .stepContractScrut h, hno => ⟨step0b_preserves_noBetaMul h hno.1, hno.2⟩
    | _, _, .stepContractBody h, hno => ⟨hno.1, step0b_preserves_noBetaMul h hno.2⟩

  /-- List version of `step0b_preserves_noBetaMul`. -/
  theorem step0bList_preserves_noBetaMul : ∀ {ts ts' : List LLLTerm},
      Step0bList ts ts' → NoBetaMulAndElimComm0List ts → NoBetaMulAndElimComm0List ts'
    | _, _, .head h, hno => ⟨step0b_preserves_noBetaMul h hno.1, hno.2⟩
    | _, _, .tail h, hno => ⟨hno.1, step0bList_preserves_noBetaMul h hno.2⟩
end

/-! ### Phase `0b` Potential (`headSpineVar`, `varSlots`, `spineWeight`, `scrutWcScore0`, `meas0b`) -/

mutual
  /-- Spine head variable indicator (`0` or `1`): tracks whether `.var x` reaches a
  `contractBang` scrutinee head without passing through `weakenBang` scrutinees or value nodes. -/
  def headSpineVar (x : Nat) : LLLTerm → Nat
    | .var y => if x == y then 1 else 0
    | .lightProm arg? _ => headSpineVarOpt x arg?
    | .weakenBang _ b => headSpineVar x b
    | .contractBang s b =>
        headSpineVar x s * (headSpineVar 0 b + headSpineVar 1 b) + headSpineVar (x + 2) b
    | _ => 0

  /-- Optional subterm version of `headSpineVar`. -/
  def headSpineVarOpt (x : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => headSpineVar x t
end

/-- Unique spine head invariant: `sumFin n (fun i => headSpineVar i t) ≤ 1` for every `t`. -/
theorem headSpineVar_sumFin_le : ∀ (t : LLLTerm) (n : Nat),
    sumFin n (fun i => headSpineVar i t) ≤ 1
  | .var y, n => by
      have hs : (fun i => headSpineVar i (.var y)) = fun i => if (y == i) = true then 1 else 0 := by
        funext i; dsimp [headSpineVar]; by_cases h : i = y
        · subst h; simp
        · simp [h, Ne.symm h]
      rw [hs]; exact sumFin_single_ite (n := n) (y := y) (a := 1)
  | .unitVal, n => by simp [headSpineVar, sumFin_zero]
  | .letUnit _ _, n => by simp [headSpineVar, sumFin_zero]
  | .lam _ _, n => by simp [headSpineVar, sumFin_zero]
  | .app _ _, n => by simp [headSpineVar, sumFin_zero]
  | .pair _ _, n => by simp [headSpineVar, sumFin_zero]
  | .letPair _ _, n => by simp [headSpineVar, sumFin_zero]
  | .inl _ _, n => by simp [headSpineVar, sumFin_zero]
  | .inr _ _, n => by simp [headSpineVar, sumFin_zero]
  | .caseSum _ _ _ _, n => by simp [headSpineVar, sumFin_zero]
  | .tLam _, n => by simp [headSpineVar, sumFin_zero]
  | .tApp _ _, n => by simp [headSpineVar, sumFin_zero]
  | .lightProm none _, n => by simp [headSpineVar, headSpineVarOpt, sumFin_zero]
  | .lightProm (some s) _, n => headSpineVar_sumFin_le s n
  | .paraProm _ _, n => by simp [headSpineVar, sumFin_zero]
  | .weakenBang _ b, n => headSpineVar_sumFin_le b n
  | .contractBang s b, n => by
      have hs := headSpineVar_sumFin_le s n
      have hb := headSpineVar_sumFin_le b (n + 2)
      have hb_split : sumFin (n + 2) (fun i => headSpineVar i b) =
          (headSpineVar 0 b + headSpineVar 1 b) + sumFin n (fun i => headSpineVar (i + 2) b) := by
        simp [sumFin, Nat.add_assoc]
      rw [hb_split] at hb
      simp only [headSpineVar, sumFin_add, sumFin_mul_const]
      have hmul : sumFin n (fun i => headSpineVar i s) * (headSpineVar 0 b + headSpineVar 1 b) ≤
          headSpineVar 0 b + headSpineVar 1 b := by
        simpa using Nat.mul_le_mul_right (headSpineVar 0 b + headSpineVar 1 b) hs
      omega

/-- Pair bound `headSpineVar 0 t + headSpineVar 1 t ≤ 1`. -/
theorem headSpineVar_pair_le (t : LLLTerm) : headSpineVar 0 t + headSpineVar 1 t ≤ 1 := by
  simpa [sumFin] using headSpineVar_sumFin_le t 2

/-- Exact `headSpineVar` formula for any renaming satisfying `RenPre f ρ`. -/
theorem headSpineVar_rename_pre : ∀ (t : LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
    RenPre f ρ → headSpineVar j (rename ρ t) = match f j with | none => 0 | some k => headSpineVar k t
  | .var x, f, ρ, j, h => h j x
  | .unitVal, f, _, j, _ => by cases f j <;> rfl
  | .letUnit _ _, f, _, j, _ => by cases f j <;> rfl
  | .lam _ _, f, _, j, _ => by cases f j <;> rfl
  | .app _ _, f, _, j, _ => by cases f j <;> rfl
  | .pair _ _, f, _, j, _ => by cases f j <;> rfl
  | .letPair _ _, f, _, j, _ => by cases f j <;> rfl
  | .inl _ _, f, _, j, _ => by cases f j <;> rfl
  | .inr _ _, f, _, j, _ => by cases f j <;> rfl
  | .caseSum _ _ _ _, f, _, j, _ => by cases f j <;> rfl
  | .tLam _, f, _, j, _ => by cases f j <;> rfl
  | .tApp _ _, f, _, j, _ => by cases f j <;> rfl
  | .lightProm none _, f, _, j, _ => by cases f j <;> rfl
  | .lightProm (some s) _, _, _, _, h => headSpineVar_rename_pre s h
  | .paraProm _ _, f, _, j, _ => by cases f j <;> rfl
  | .weakenBang _ b, _, _, _, h => headSpineVar_rename_pre b h
  | .contractBang s b, f, ρ, j, h => by
      simp only [rename, headSpineVar]
      have hs := headSpineVar_rename_pre s (j := j) h
      have h0 := headSpineVar_rename_pre b (j := 0) (renPre_lift 2 h)
      have h1 := headSpineVar_rename_pre b (j := 1) (renPre_lift 2 h)
      have h2 := headSpineVar_rename_pre b (j := j + 2) (renPre_lift 2 h)
      simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
        show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at h0 h1 h2
      rw [hs, h0, h1, h2]
      cases f j <;> simp

/-- `headSpineVar (j + m) (rename (· + m) t) = headSpineVar j t` and vanishes below `m`. -/
theorem headSpineVar_rename_add (m j : Nat) (t : LLLTerm) :
    (j < m → headSpineVar j (rename (· + m) t) = 0) ∧
    headSpineVar (j + m) (rename (· + m) t) = headSpineVar j t := by
  have hpre : RenPre (fun y => if y < m then none else some (y - m)) (· + m) := by
    intro y x
    by_cases hy : y < m
    · simp [hy, beq_false_of_ne (by omega : y ≠ x + m)]
    · simp [hy]; cases heq : (y - m == x) <;> simp_all <;> omega
  refine ⟨fun hj => ?_, ?_⟩
  · simpa [hj] using headSpineVar_rename_pre t (j := j) hpre
  · simpa [show ¬(j + m < m) by omega] using headSpineVar_rename_pre t (j := j + m) hpre

/-- `headSpineVar` under `liftRen 2 (· + 2)` preserves `0, 1`, clears `2, 3`, and shifts `≥ 4`. -/
theorem headSpineVar_rename_lift2_add2 (j : Nat) (u : LLLTerm) :
    headSpineVar 0 (rename (liftRen 2 (· + 2)) u) = headSpineVar 0 u ∧
    headSpineVar 1 (rename (liftRen 2 (· + 2)) u) = headSpineVar 1 u ∧
    headSpineVar 2 (rename (liftRen 2 (· + 2)) u) = 0 ∧
    headSpineVar 3 (rename (liftRen 2 (· + 2)) u) = 0 ∧
    headSpineVar (j + 4) (rename (liftRen 2 (· + 2)) u) = headSpineVar (j + 2) u := by
  let f : Nat → Option Nat := fun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
    | 3 => none
    | y + 4 => some (y + 2)
  have hpre : RenPre f (liftRen 2 (· + 2)) := by
    intro y x
    rcases y with _ | _ | _ | _ | y' <;> rcases x with _ | _ | x'
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 0 ≠ x' + 2 + 2)]
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 1 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 2 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 3 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      by_cases hyx : y' = x' <;> simp [hyx] <;> omega
  exact ⟨by simpa [f] using headSpineVar_rename_pre u (j := 0) hpre,
    by simpa [f] using headSpineVar_rename_pre u (j := 1) hpre,
    by simpa [f] using headSpineVar_rename_pre u (j := 2) hpre,
    by simpa [f] using headSpineVar_rename_pre u (j := 3) hpre,
    by simpa [f] using headSpineVar_rename_pre u (j := j + 4) hpre⟩

mutual
  /-- Variable-slot weight counting depth-`0` occurrences weighted by inner `contractBang`
  scrutinees above them. -/
  def varSlots (x : Nat) : LLLTerm → Nat
    | .var y => if x == y then 1 else 0
    | .unitVal => 0
    | .letUnit s b => varSlots x s + varSlots x b
    | .lam _ b => varSlots (x + 1) b
    | .app fn a => varSlots x fn + varSlots x a
    | .pair a b => varSlots x a + varSlots x b
    | .letPair s b => varSlots x s + varSlots (x + 2) b
    | .inl _ v => varSlots x v
    | .inr _ v => varSlots x v
    | .caseSum env s _ _ => varSlotsList x env + varSlots x s
    | .tLam b => varSlots x b
    | .tApp fn _ => varSlots x fn
    | .lightProm arg? _ => varSlotsOpt x arg?
    | .paraProm args _ => varSlotsList x args
    | .weakenBang s b => varSlots x s + varSlots x b
    | .contractBang s b =>
        varSlots x s + headSpineVar x s * (1 + varSlots 0 b + varSlots 1 b) + varSlots (x + 2) b

  /-- Optional subterm version of `varSlots`. -/
  def varSlotsOpt (x : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => varSlots x t

  /-- List version of `varSlots`. -/
  def varSlotsList (x : Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => varSlots x t + varSlotsList x ts
end

/-- Append distributivity for `varSlotsList`. -/
theorem varSlotsList_append (x : Nat) (xs ys : List LLLTerm) :
    varSlotsList x (xs ++ ys) = varSlotsList x xs + varSlotsList x ys := by
  induction xs with
  | nil => simp [varSlotsList]
  | cons t ts ih => simp [varSlotsList, ih, Nat.add_assoc]

mutual
  /-- Linear size bound on `varSlots`: `sumFin n (fun i => varSlots i t) ≤ size0 t`. -/
  theorem varSlots_sumFin_le : ∀ (t : LLLTerm) (n : Nat),
      sumFin n (fun i => varSlots i t) ≤ size0 t
    | .var y, n => by
        have hs : (fun i => varSlots i (.var y)) = fun i => if (y == i) = true then 1 else 0 := by
          funext i; dsimp [varSlots]; by_cases h : i = y
          · subst h; simp
          · simp [h, Ne.symm h]
        rw [hs]; simp only [size0]; exact sumFin_single_ite (n := n) (y := y) (a := 1)
    | .unitVal, n => by simp [varSlots, size0, sumFin_zero]
    | .letUnit s b, n => by
        have h1 := varSlots_sumFin_le s n; have h2 := varSlots_sumFin_le b n
        simp [varSlots, size0, sumFin_add]; omega
    | .lam _ b, n => by
        have hb := varSlots_sumFin_le b (n + 1)
        have hsplit : sumFin (n + 1) (fun i => varSlots i b) =
            varSlots 0 b + sumFin n (fun i => varSlots (i + 1) b) := by simp [sumFin]
        simp only [varSlots, size0] at hb ⊢; omega
    | .app fn a, n => by
        have h1 := varSlots_sumFin_le fn n; have h2 := varSlots_sumFin_le a n
        simp [varSlots, size0, sumFin_add]; omega
    | .pair a b, n => by
        have h1 := varSlots_sumFin_le a n; have h2 := varSlots_sumFin_le b n
        simp [varSlots, size0, sumFin_add]; omega
    | .letPair s b, n => by
        have h1 := varSlots_sumFin_le s n; have h2 := varSlots_sumFin_le b (n + 2)
        have hsplit : sumFin (n + 2) (fun i => varSlots i b) =
            (varSlots 0 b + varSlots 1 b) + sumFin n (fun i => varSlots (i + 2) b) := by
          simp [sumFin, Nat.add_assoc]
        simp only [varSlots, size0, sumFin_add] at h2 ⊢; omega
    | .inl _ v, n => by have h := varSlots_sumFin_le v n; simp [varSlots, size0]; omega
    | .inr _ v, n => by have h := varSlots_sumFin_le v n; simp [varSlots, size0]; omega
    | .caseSum env s _ _, n => by
        have h1 := varSlotsList_sumFin_le env n; have h2 := varSlots_sumFin_le s n
        simp [varSlots, size0, sumFin_add]; omega
    | .tLam b, n => by have h := varSlots_sumFin_le b n; simp [varSlots, size0]; omega
    | .tApp fn _, n => by have h := varSlots_sumFin_le fn n; simp [varSlots, size0]; omega
    | .lightProm arg? _, n => by
        have h := varSlotsOpt_sumFin_le arg? n; simp [varSlots, size0]; omega
    | .paraProm args _, n => by
        have h := varSlotsList_sumFin_le args n; simp [varSlots, size0]; omega
    | .weakenBang s b, n => by
        have h1 := varSlots_sumFin_le s n; have h2 := varSlots_sumFin_le b n
        simp [varSlots, size0, sumFin_add]; omega
    | .contractBang s b, n => by
        have h1 := varSlots_sumFin_le s n; have h2 := varSlots_sumFin_le b (n + 2)
        have hhd := headSpineVar_sumFin_le s n
        have hsplit : sumFin (n + 2) (fun i => varSlots i b) =
            (varSlots 0 b + varSlots 1 b) + sumFin n (fun i => varSlots (i + 2) b) := by
          simp [sumFin, Nat.add_assoc]
        have hmul : sumFin n (fun i => headSpineVar i s) * (1 + varSlots 0 b + varSlots 1 b) ≤
            1 + varSlots 0 b + varSlots 1 b := by
          simpa using Nat.mul_le_mul_right (1 + varSlots 0 b + varSlots 1 b) hhd
        simp only [varSlots, size0, sumFin_add, sumFin_mul_const] at h2 ⊢; omega

  /-- Optional subterm version of `varSlots_sumFin_le`. -/
  theorem varSlotsOpt_sumFin_le : ∀ (o : Option LLLTerm) (n : Nat),
      sumFin n (fun i => varSlotsOpt i o) ≤ size0Opt o
    | none, _ => by simp [varSlotsOpt, size0Opt, sumFin_zero]
    | some t, n => varSlots_sumFin_le t n

  /-- List version of `varSlots_sumFin_le`. -/
  theorem varSlotsList_sumFin_le : ∀ (ts : List LLLTerm) (n : Nat),
      sumFin n (fun i => varSlotsList i ts) ≤ size0List ts
    | [], _ => by simp [varSlotsList, size0List, sumFin_zero]
    | t :: ts, n => by
        have h1 := varSlots_sumFin_le t n; have h2 := varSlotsList_sumFin_le ts n
        simp [varSlotsList, size0List, sumFin_add]; omega
end

/-- Pair bound `varSlots 0 t + varSlots 1 t ≤ size0 t`. -/
theorem varSlots_pair_le (t : LLLTerm) : varSlots 0 t + varSlots 1 t ≤ size0 t := by
  simpa [sumFin] using varSlots_sumFin_le t 2

mutual
  /-- Exact `varSlots` formula for any renaming satisfying `RenPre f ρ`. -/
  theorem varSlots_rename_pre : ∀ (t : LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → varSlots j (rename ρ t) = match f j with | none => 0 | some k => varSlots k t
    | .var x, f, ρ, j, h => h j x
    | .unitVal, f, _, j, _ => by cases f j <;> rfl
    | .letUnit s b, f, _, j, h => by
        simp only [rename, varSlots, varSlots_rename_pre s h, varSlots_rename_pre b h]
        cases f j <;> simp
    | .lam _ b, f, _, j, h => by
        simp only [rename, varSlots]
        have hb := varSlots_rename_pre b (j := j + 1) (renPre_lift 1 h)
        simp only [show ¬(j + 1 < 1) by omega, ↓reduceIte, Nat.add_sub_cancel] at hb
        rw [hb]; cases f j <;> simp
    | .app fn a, f, _, j, h => by
        simp only [rename, varSlots, varSlots_rename_pre fn h, varSlots_rename_pre a h]
        cases f j <;> simp
    | .pair a b, f, _, j, h => by
        simp only [rename, varSlots, varSlots_rename_pre a h, varSlots_rename_pre b h]
        cases f j <;> simp
    | .letPair s b, f, _, j, h => by
        simp only [rename, varSlots, varSlots_rename_pre s h]
        have hb := varSlots_rename_pre b (j := j + 2) (renPre_lift 2 h)
        simp only [show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at hb
        rw [hb]; cases f j <;> simp
    | .inl _ v, _, _, _, h => varSlots_rename_pre v h
    | .inr _ v, _, _, _, h => varSlots_rename_pre v h
    | .caseSum env s _ _, f, _, j, h => by
        simp only [rename, varSlots, varSlotsList_rename_pre env h, varSlots_rename_pre s h]
        cases f j <;> simp
    | .tLam b, _, _, _, h => varSlots_rename_pre b h
    | .tApp fn _, _, _, _, h => varSlots_rename_pre fn h
    | .lightProm arg? _, _, _, _, h => varSlotsOpt_rename_pre arg? h
    | .paraProm args _, _, _, _, h => varSlotsList_rename_pre args h
    | .weakenBang s b, f, _, j, h => by
        simp only [rename, varSlots, varSlots_rename_pre s h, varSlots_rename_pre b h]
        cases f j <;> simp
    | .contractBang s b, f, _, j, h => by
        simp only [rename, varSlots]
        have hs := varSlots_rename_pre s (j := j) h
        have hhd := headSpineVar_rename_pre s (j := j) h
        have h0 := varSlots_rename_pre b (j := 0) (renPre_lift 2 h)
        have h1 := varSlots_rename_pre b (j := 1) (renPre_lift 2 h)
        have h2 := varSlots_rename_pre b (j := j + 2) (renPre_lift 2 h)
        simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
          show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at h0 h1 h2
        rw [hs, hhd, h0, h1, h2]
        cases f j <;> simp

  /-- Optional subterm version of `varSlots_rename_pre`. -/
  theorem varSlotsOpt_rename_pre : ∀ (o : Option LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → varSlotsOpt j (renameOpt ρ o) = match f j with | none => 0 | some k => varSlotsOpt k o
    | none, f, _, j, _ => by cases f j <;> simp [renameOpt, varSlotsOpt]
    | some t, _, _, _, h => varSlots_rename_pre t h

  /-- List version of `varSlots_rename_pre`. -/
  theorem varSlotsList_rename_pre : ∀ (ts : List LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} {j : Nat},
      RenPre f ρ → varSlotsList j (renameList ρ ts) = match f j with | none => 0 | some k => varSlotsList k ts
    | [], f, _, j, _ => by cases f j <;> simp [renameList, varSlotsList]
    | t :: ts, f, _, j, h => by
        simp only [renameList, varSlotsList, varSlots_rename_pre t h, varSlotsList_rename_pre ts h]
        cases f j <;> simp
end

/-- `varSlots` under `(· + m)` renaming (`i < m` vanishes, `j + m` matches `j`). -/
theorem varSlots_rename_add (m j : Nat) (t : LLLTerm) :
    (j < m → varSlots j (rename (· + m) t) = 0) ∧
    varSlots (j + m) (rename (· + m) t) = varSlots j t := by
  have hpre : RenPre (fun y => if y < m then none else some (y - m)) (· + m) := by
    intro y x
    by_cases hy : y < m
    · simp [hy, beq_false_of_ne (by omega : y ≠ x + m)]
    · simp [hy]; cases heq : (y - m == x) <;> simp_all <;> omega
  refine ⟨fun hj => ?_, ?_⟩
  · simpa [hj] using varSlots_rename_pre t (j := j) hpre
  · simpa [show ¬(j + m < m) by omega] using varSlots_rename_pre t (j := j + m) hpre

/-- `varSlots` under `liftRen 2 (· + 2)` preserves `0, 1`, clears `2, 3`, and shifts `≥ 4`. -/
theorem varSlots_rename_lift2_add2 (j : Nat) (u : LLLTerm) :
    varSlots 0 (rename (liftRen 2 (· + 2)) u) = varSlots 0 u ∧
    varSlots 1 (rename (liftRen 2 (· + 2)) u) = varSlots 1 u ∧
    varSlots 2 (rename (liftRen 2 (· + 2)) u) = 0 ∧
    varSlots 3 (rename (liftRen 2 (· + 2)) u) = 0 ∧
    varSlots (j + 4) (rename (liftRen 2 (· + 2)) u) = varSlots (j + 2) u := by
  let f : Nat → Option Nat := fun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
    | 3 => none
    | y + 4 => some (y + 2)
  have hpre : RenPre f (liftRen 2 (· + 2)) := by
    intro y x
    rcases y with _ | _ | _ | _ | y' <;> rcases x with _ | _ | x'
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 0 ≠ x' + 2 + 2)]
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 1 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 2 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 3 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      by_cases hyx : y' = x' <;> simp [hyx] <;> omega
  exact ⟨by simpa [f] using varSlots_rename_pre u (j := 0) hpre,
    by simpa [f] using varSlots_rename_pre u (j := 1) hpre,
    by simpa [f] using varSlots_rename_pre u (j := 2) hpre,
    by simpa [f] using varSlots_rename_pre u (j := 3) hpre,
    by simpa [f] using varSlots_rename_pre u (j := j + 4) hpre⟩

mutual
  /-- Type substitution preserves `headSpineVar` and `varSlots`. -/
  theorem headSpineVar_varSlots_tySubstTerm_eq : ∀ (t : LLLTerm) (τ : Nat → LLLTy) (j : Nat),
      headSpineVar j (tySubstTerm τ t) = headSpineVar j t ∧
      varSlots j (tySubstTerm τ t) = varSlots j t
    | .var _, _, _ => ⟨rfl, rfl⟩
    | .unitVal, _, _ => ⟨rfl, rfl⟩
    | .letUnit s b, τ, j => by
        have hs := headSpineVar_varSlots_tySubstTerm_eq s τ j
        have hb := headSpineVar_varSlots_tySubstTerm_eq b τ j
        simp [tySubstTerm, headSpineVar, varSlots, hs.2, hb.2]
    | .lam _ b, τ, j => by
        have hb := headSpineVar_varSlots_tySubstTerm_eq b τ (j + 1)
        simp [tySubstTerm, headSpineVar, varSlots, hb.2]
    | .app f a, τ, j => by
        have hf := headSpineVar_varSlots_tySubstTerm_eq f τ j
        have ha := headSpineVar_varSlots_tySubstTerm_eq a τ j
        simp [tySubstTerm, headSpineVar, varSlots, hf.2, ha.2]
    | .pair a b, τ, j => by
        have ha := headSpineVar_varSlots_tySubstTerm_eq a τ j
        have hb := headSpineVar_varSlots_tySubstTerm_eq b τ j
        simp [tySubstTerm, headSpineVar, varSlots, ha.2, hb.2]
    | .letPair s b, τ, j => by
        have hs := headSpineVar_varSlots_tySubstTerm_eq s τ j
        have hb := headSpineVar_varSlots_tySubstTerm_eq b τ (j + 2)
        simp [tySubstTerm, headSpineVar, varSlots, hs.2, hb.2]
    | .inl _ v, τ, j => by
        have hv := headSpineVar_varSlots_tySubstTerm_eq v τ j
        simp [tySubstTerm, headSpineVar, varSlots, hv.2]
    | .inr _ v, τ, j => by
        have hv := headSpineVar_varSlots_tySubstTerm_eq v τ j
        simp [tySubstTerm, headSpineVar, varSlots, hv.2]
    | .caseSum env s _ _, τ, j => by
        have he := varSlotsList_tySubstTerm_eq env τ j
        have hs := headSpineVar_varSlots_tySubstTerm_eq s τ j
        simp [tySubstTerm, headSpineVar, varSlots, he, hs.2]
    | .tLam b, τ, j => by
        have hb := headSpineVar_varSlots_tySubstTerm_eq b (liftTySubst τ) j
        simp [tySubstTerm, headSpineVar, varSlots, hb.2]
    | .tApp f _, τ, j => by
        have hf := headSpineVar_varSlots_tySubstTerm_eq f τ j
        simp [tySubstTerm, headSpineVar, varSlots, hf.2]
    | .lightProm arg? _, τ, j => headSpineVar_varSlotsOpt_tySubstTerm_eq arg? τ j
    | .paraProm args _, τ, j => by
        have ha := varSlotsList_tySubstTerm_eq args τ j
        simp [tySubstTerm, headSpineVar, varSlots, ha]
    | .weakenBang s b, τ, j => by
        have hs := headSpineVar_varSlots_tySubstTerm_eq s τ j
        have hb := headSpineVar_varSlots_tySubstTerm_eq b τ j
        simp [tySubstTerm, headSpineVar, varSlots, hs.2, hb.1, hb.2]
    | .contractBang s b, τ, j => by
        have hs := headSpineVar_varSlots_tySubstTerm_eq s τ j
        have h0 := headSpineVar_varSlots_tySubstTerm_eq b τ 0
        have h1 := headSpineVar_varSlots_tySubstTerm_eq b τ 1
        have h2 := headSpineVar_varSlots_tySubstTerm_eq b τ (j + 2)
        simp [tySubstTerm, headSpineVar, varSlots, hs.1, hs.2, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

  /-- Optional subterm version of `headSpineVar_varSlots_tySubstTerm_eq`. -/
  theorem headSpineVar_varSlotsOpt_tySubstTerm_eq :
      ∀ (o : Option LLLTerm) (τ : Nat → LLLTy) (j : Nat),
      headSpineVarOpt j (tySubstTermOpt τ o) = headSpineVarOpt j o ∧
      varSlotsOpt j (tySubstTermOpt τ o) = varSlotsOpt j o
    | none, _, _ => ⟨rfl, rfl⟩
    | some t, τ, j => headSpineVar_varSlots_tySubstTerm_eq t τ j

  /-- List version of `headSpineVar_varSlots_tySubstTerm_eq`. -/
  theorem varSlotsList_tySubstTerm_eq : ∀ (ts : List LLLTerm) (τ : Nat → LLLTy) (j : Nat),
      varSlotsList j (tySubstTermList τ ts) = varSlotsList j ts
    | [], _, _ => rfl
    | t :: ts, τ, j => by
        have h1 := (headSpineVar_varSlots_tySubstTerm_eq t τ j).2
        have h2 := varSlotsList_tySubstTerm_eq ts τ j
        simp [tySubstTermList, varSlotsList, h1, h2]
end

/-- Substitution condition tracking `headSpineVar` exactly and `varSlots` monotonically. -/
def SubstHeadVarLe (f : Nat → Nat) (σ : Nat → LLLTerm) : Prop :=
  (∀ j x, headSpineVar j (σ x) = headSpineVar (f j) (.var x)) ∧
  (∀ j x, varSlots j (σ x) ≤ varSlots (f j) (.var x))

/-- Lifting preserves `SubstHeadVarLe`. -/
theorem substHeadVarLe_lift (k : Nat) {f : Nat → Nat} {σ : Nat → LLLTerm}
    (h : SubstHeadVarLe f σ) :
    SubstHeadVarLe (fun j => if j < k then j else f (j - k) + k) (liftSubst k σ) := by
  refine ⟨fun j x => ?_, fun j x => ?_⟩
  · simp only [liftSubst]
    by_cases hj : j < k <;> by_cases hx : x < k
    · simp [hj, hx, headSpineVar]
    · simp only [hj, hx, ↓reduceIte]
      rw [(headSpineVar_rename_add k j (σ (x - k))).1 hj]
      simp [headSpineVar, beq_false_of_ne (by omega : j ≠ x)]
    · simp [hj, hx, headSpineVar, beq_false_of_ne (by omega : j ≠ x),
        beq_false_of_ne (by omega : f (j - k) + k ≠ x)]
    · simp only [hj, hx, ↓reduceIte]
      have ha := (headSpineVar_rename_add k (j - k) (σ (x - k))).2
      have hje : j - k + k = j := by omega
      rw [hje] at ha
      rw [ha, h.1 (j - k) (x - k)]
      simp only [headSpineVar]
      cases heq : (f (j - k) == x - k) <;> simp_all <;> omega
  · simp only [liftSubst]
    by_cases hj : j < k <;> by_cases hx : x < k
    · simp [hj, hx, varSlots]
    · simp only [hj, hx, ↓reduceIte]
      rw [(varSlots_rename_add k j (σ (x - k))).1 hj]
      exact Nat.zero_le _
    · simp [hj, hx, varSlots, beq_false_of_ne (by omega : j ≠ x)]
    · simp only [hj, hx, ↓reduceIte]
      have ha := (varSlots_rename_add k (j - k) (σ (x - k))).2
      have hje : j - k + k = j := by omega
      rw [hje] at ha
      rw [ha]
      have hle := h.2 (j - k) (x - k)
      simp only [varSlots] at hle ⊢
      cases heq : (f (j - k) == x - k) <;> simp_all <;> omega

mutual
  /-- Substitution preserves `headSpineVar` exactly and does not increase `varSlots`. -/
  theorem subst_headSpineVar_varSlots_le :
      ∀ (t : LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → ∀ j,
      headSpineVar j (subst σ t) = headSpineVar (f j) t ∧
      varSlots j (subst σ t) ≤ varSlots (f j) t
    | .var x, _, _, h, j => ⟨h.1 j x, h.2 j x⟩
    | .unitVal, _, _, _, _ => ⟨rfl, Nat.le_refl _⟩
    | .letUnit s b, _, _, h, j => by
        have hs := subst_headSpineVar_varSlots_le s h j
        have hb := subst_headSpineVar_varSlots_le b h j
        simp [subst, headSpineVar, varSlots]; omega
    | .lam _ b, f, σ, h, j => by
        have hb := subst_headSpineVar_varSlots_le b (substHeadVarLe_lift 1 h) (j + 1)
        simp only [subst, headSpineVar, varSlots, show ¬(j + 1 < 1) by omega, ↓reduceIte,
          Nat.add_sub_cancel] at hb ⊢
        exact ⟨trivial, hb.2⟩
    | .app fn a, _, _, h, j => by
        have hf := subst_headSpineVar_varSlots_le fn h j
        have ha := subst_headSpineVar_varSlots_le a h j
        simp [subst, headSpineVar, varSlots]; omega
    | .pair a b, _, _, h, j => by
        have ha := subst_headSpineVar_varSlots_le a h j
        have hb := subst_headSpineVar_varSlots_le b h j
        simp [subst, headSpineVar, varSlots]; omega
    | .letPair s b, f, σ, h, j => by
        have hs := subst_headSpineVar_varSlots_le s h j
        have hb := subst_headSpineVar_varSlots_le b (substHeadVarLe_lift 2 h) (j + 2)
        simp only [subst, headSpineVar, varSlots, show ¬(j + 2 < 2) by omega, ↓reduceIte,
          Nat.add_sub_cancel] at hb ⊢
        exact ⟨trivial, by omega⟩
    | .inl _ v, _, _, h, j => by
        have hv := subst_headSpineVar_varSlots_le v h j
        simp [subst, headSpineVar, varSlots, hv.2]
    | .inr _ v, _, _, h, j => by
        have hv := subst_headSpineVar_varSlots_le v h j
        simp [subst, headSpineVar, varSlots, hv.2]
    | .caseSum env s _ _, _, _, h, j => by
        have he := substList_headSpineVar_varSlots_le env h j
        have hs := subst_headSpineVar_varSlots_le s h j
        simp [subst, headSpineVar, varSlots]; omega
    | .tLam b, f, σ, h, j => by
        have hb := subst_headSpineVar_varSlots_le b (f := f) (σ := fun x => tyShiftTerm (σ x))
          ⟨fun j' x => by
              simpa [tyShiftTerm, (headSpineVar_varSlots_tySubstTerm_eq (σ x) _ j').1] using h.1 j' x,
           fun j' x => by
              simpa [tyShiftTerm, (headSpineVar_varSlots_tySubstTerm_eq (σ x) _ j').2] using h.2 j' x⟩
          j
        simp only [subst, headSpineVar, varSlots]
        exact ⟨trivial, hb.2⟩
    | .tApp fn _, _, _, h, j => by
        have hf := subst_headSpineVar_varSlots_le fn h j
        simp [subst, headSpineVar, varSlots, hf.2]
    | .lightProm arg? _, _, _, h, j => substOpt_headSpineVar_varSlots_le arg? h j
    | .paraProm args _, _, _, h, j => by
        have ha := substList_headSpineVar_varSlots_le args h j
        simp [subst, headSpineVar, varSlots, ha]
    | .weakenBang s b, _, _, h, j => by
        have hs := subst_headSpineVar_varSlots_le s h j
        have hb := subst_headSpineVar_varSlots_le b h j
        simp [subst, headSpineVar, varSlots]; omega
    | .contractBang s b, f, σ, h, j => by
        have hs := subst_headSpineVar_varSlots_le s h j
        have h0 := subst_headSpineVar_varSlots_le b (substHeadVarLe_lift 2 h) 0
        have h1 := subst_headSpineVar_varSlots_le b (substHeadVarLe_lift 2 h) 1
        have h2 := subst_headSpineVar_varSlots_le b (substHeadVarLe_lift 2 h) (j + 2)
        simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega,
          show ¬(j + 2 < 2) by omega, ↓reduceIte, Nat.add_sub_cancel] at h0 h1 h2
        simp only [subst, headSpineVar, varSlots, hs.1, h0.1, h1.1, h2.1]
        refine ⟨trivial, ?_⟩
        have hmul := Nat.mul_le_mul_left (headSpineVar (f j) s) (by omega :
          1 + varSlots 0 (subst (liftSubst 2 σ) b) + varSlots 1 (subst (liftSubst 2 σ) b) ≤
          1 + varSlots 0 b + varSlots 1 b)
        omega

  /-- Optional subterm version of `subst_headSpineVar_varSlots_le`. -/
  theorem substOpt_headSpineVar_varSlots_le :
      ∀ (o : Option LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → ∀ j,
      headSpineVarOpt j (substOpt σ o) = headSpineVarOpt (f j) o ∧
      varSlotsOpt j (substOpt σ o) ≤ varSlotsOpt (f j) o
    | none, _, _, _, _ => ⟨rfl, Nat.le_refl _⟩
    | some t, _, _, h, j => subst_headSpineVar_varSlots_le t h j

  /-- List version of `subst_headSpineVar_varSlots_le`. -/
  theorem substList_headSpineVar_varSlots_le :
      ∀ (ts : List LLLTerm) {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → ∀ j, varSlotsList j (substList σ ts) ≤ varSlotsList (f j) ts
    | [], _, _, _, _ => Nat.le_refl _
    | t :: ts, _, _, h, j => by
        have h1 := (subst_headSpineVar_varSlots_le t h j).2
        have h2 := substList_headSpineVar_varSlots_le ts h j
        simp [substList, varSlotsList]; omega
end

mutual
  /-- Every `Step0b` step preserves `headSpineVar` and does not increase `varSlots`. -/
  theorem step0b_preserves_headSpineVar_varSlots_le : ∀ {t t' : LLLTerm}, Step0b t t' →
      ∀ x, headSpineVar x t' = headSpineVar x t ∧ varSlots x t' ≤ varSlots x t
    | _, _, .betaWeaken0 _ _, _ => by simp [headSpineVar, varSlots, varSlotsOpt]
    | _, _, .betaWeaken1 _ _ _, _ => by
        simp [headSpineVar, varSlots, varSlotsOpt]
    | _, _, .betaContract0 b₀ u _ _ _ _, x => by
        rw [substPair_eq_subst]
        have hs := subst_headSpineVar_varSlots_le u (f := (· + 2)) (σ :=
          substPairSigma (.lightProm none b₀) (.lightProm none b₀))
          ⟨fun j y => by
              rcases y with _ | _ | y <;> simp [substPairSigma, headSpineVar, headSpineVarOpt],
           fun j y => by
              rcases y with _ | _ | y <;> simp [substPairSigma, varSlots, varSlotsOpt]⟩ x
        simp only [headSpineVar, headSpineVarOpt, varSlots, varSlotsOpt, Nat.zero_mul, Nat.zero_add]
        exact hs
    | _, _, .betaContract1 s b₀ u _ _ _ _ _, x => by
        rw [substContract1_eq_subst]
        let σc := substContract1Sigma (.lightProm (some (.var 0)) b₀) (.lightProm (some (.var 1)) b₀)
        have hs := subst_headSpineVar_varSlots_le u (f := id) (σ := σc)
          ⟨fun j y => by
              rcases y with _ | _ | y <;> simp [σc, substContract1Sigma, headSpineVar, headSpineVarOpt],
           fun j y => by
              rcases y with _ | _ | y <;> simp [σc, substContract1Sigma, varSlots, varSlotsOpt]⟩
        have h0 := hs 0; have h1 := hs 1; have h2 := hs (x + 2)
        have h02 := h0.2; have h12 := h1.2; have h22 := h2.2
        dsimp only [σc] at h0 h1 h2 h02 h12 h22
        simp only [id_eq] at h0 h1 h2 h02 h12 h22
        simp only [headSpineVar, headSpineVarOpt, varSlots, varSlotsOpt, h0.1, h1.1, h2.1]
        refine ⟨trivial, ?_⟩
        have hmul := Nat.mul_le_mul_left (headSpineVar x s) (by omega :
          1 + varSlots 0 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
            (.lightProm (some (.var 1)) b₀)) u) +
          varSlots 1 (subst (substContract1Sigma (.lightProm (some (.var 0)) b₀)
            (.lightProm (some (.var 1)) b₀)) u) ≤ 1 + varSlots 0 u + varSlots 1 u)
        omega
    | _, _, .betaLightLight0 _ _ _ _ _, _ => ⟨rfl, Nat.le_refl _⟩
    | _, _, .betaLightLight1 _ _ _ _ _ _ _, _ => ⟨rfl, Nat.le_refl _⟩
    | _, _, .betaParaLight0 _ _ _ _ _ _, x => by
        simp [headSpineVar, varSlots, varSlotsList_append, varSlotsList, varSlotsOpt]
    | _, _, .betaParaLight1 _ _ _ _ _ _ _ _, x => by
        simp [headSpineVar, varSlots, varSlotsList_append, varSlotsList, varSlotsOpt]
    | _, _, .betaParaPara _ _ _ _ _ _ _ _, x => by
        simp [headSpineVar, varSlots, varSlotsList_append, varSlotsList]
    | _, _, .commWeakWeak _ _ _, _ => by simp [headSpineVar, varSlots, Nat.add_assoc]
    | _, _, .commWeakCont _ _ u, x => by
        have hr0 := (headSpineVar_rename_add 2 0 u).1 (by omega)
        have hr1 := (headSpineVar_rename_add 2 1 u).1 (by omega)
        have hr2 := (headSpineVar_rename_add 2 x u).2
        have vs0 := (varSlots_rename_add 2 0 u).1 (by omega)
        have vs1 := (varSlots_rename_add 2 1 u).1 (by omega)
        have vs2 := (varSlots_rename_add 2 x u).2
        simp [headSpineVar, varSlots, hr0, hr1, hr2, vs0, vs1, vs2, Nat.add_assoc]
    | _, _, .commContWeak _ _ _, _ => by simp [headSpineVar, varSlots, Nat.add_assoc]
    | _, _, .commContCont s s₁ u, x => by
        have hr := headSpineVar_rename_lift2_add2 x u
        have vs := varSlots_rename_lift2_add2 x u
        simp only [headSpineVar, varSlots, hr.1, hr.2.1, hr.2.2.1, hr.2.2.2.1, hr.2.2.2.2,
          vs.1, vs.2.1, vs.2.2.1, vs.2.2.2.1, vs.2.2.2.2]
        refine ⟨?_, ?_⟩
        · simp only [Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.mul_assoc]; omega
        · simp only [Nat.add_zero, Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_one]; omega
    | _, _, .stepLetUnitL h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepLetUnitR h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepLam h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h (x + 1)
        simp [headSpineVar, varSlots]; exact ih.2
    | _, _, .stepAppL h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepAppR h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepPairL h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepPairR h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepLetPairL h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepLetPairR h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h (x + 2)
        simp [headSpineVar, varSlots]; exact ih.2
    | _, _, .stepInl h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ih.2
    | _, _, .stepInr h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ih.2
    | _, _, .stepCaseEnv h, x => by
        have ih := step0bList_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ih
    | _, _, .stepCaseScrut h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepCaseL _, _ => ⟨rfl, Nat.le_refl _⟩
    | _, _, .stepCaseR _, _ => ⟨rfl, Nat.le_refl _⟩
    | _, _, .stepTLam h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        exact ⟨rfl, ih.2⟩
    | _, _, .stepTApp h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ih.2
    | _, _, .stepLightPromArg h, x => step0b_preserves_headSpineVar_varSlots_le h x
    | _, _, .stepParaPromArgs h, x => by
        have ih := step0bList_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ih
    | _, _, .stepWeakenScrut h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; omega
    | _, _, .stepWeakenBody h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [headSpineVar, varSlots]; exact ⟨ih.1, by omega⟩
    | _, _, .stepContractScrut h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp only [headSpineVar, varSlots, ih.1]
        refine ⟨trivial, ?_⟩
        omega
    | _, _, .stepContractBody h, x => by
        rename_i s b b'
        have h0 := step0b_preserves_headSpineVar_varSlots_le h 0
        have h1 := step0b_preserves_headSpineVar_varSlots_le h 1
        have h2 := step0b_preserves_headSpineVar_varSlots_le h (x + 2)
        simp only [headSpineVar, varSlots, h0.1, h1.1, h2.1]
        refine ⟨trivial, ?_⟩
        have hmul := Nat.mul_le_mul_left (headSpineVar x s) (by omega :
          1 + varSlots 0 b' + varSlots 1 b' ≤ 1 + varSlots 0 b + varSlots 1 b)
        omega

  /-- List version of `varSlots` monotonicity under `Step0bList`. -/
  theorem step0bList_varSlots_le : ∀ {ts ts' : List LLLTerm}, Step0bList ts ts' →
      ∀ x, varSlotsList x ts' ≤ varSlotsList x ts
    | _, _, .head h, x => by
        have ih := step0b_preserves_headSpineVar_varSlots_le h x
        simp [varSlotsList]; omega
    | _, _, .tail h, x => by
        have ih := step0bList_varSlots_le h x
        simp [varSlotsList]; omega
end

/-! ### Phase `0b` Potential (`boxMass0`, `spineWeight`, `scrutWcScore0`, `meas0b`) -/

mutual
  /-- Sum of `1 + termSize b₀` over all depth-`0` `lightProm`/`paraProm` boxes
  (entering `caseSum` branches as well so `boxMass0` bounds `spineWeight` cleanly). -/
  def boxMass0 : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => boxMass0 s + boxMass0 b
    | .lam _ b => boxMass0 b
    | .app f a => boxMass0 f + boxMass0 a
    | .pair a b => boxMass0 a + boxMass0 b
    | .letPair s b => boxMass0 s + boxMass0 b
    | .inl _ v => boxMass0 v
    | .inr _ v => boxMass0 v
    | .caseSum env s u₁ u₂ => boxMass0List env + boxMass0 s + boxMass0 u₁ + boxMass0 u₂
    | .tLam b => boxMass0 b
    | .tApp f _ => boxMass0 f
    | .lightProm arg? b₀ => (1 + termSize b₀) + boxMass0Opt arg?
    | .paraProm args b₀ => (1 + termSize b₀) + boxMass0List args
    | .weakenBang s b => boxMass0 s + boxMass0 b
    | .contractBang s b => boxMass0 s + boxMass0 b

  /-- Optional subterm version of `boxMass0`. -/
  def boxMass0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => boxMass0 t

  /-- List version of `boxMass0`. -/
  def boxMass0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => boxMass0 t + boxMass0List ts
end

mutual
  /-- Bounds `boxMass0 t ≤ termSize t` and `2 * (size0 t + boxMass0 t) ≤ 3 * termSize t`. -/
  theorem boxMass0_size0_bound : ∀ t : LLLTerm,
      boxMass0 t ≤ termSize t ∧ 2 * (size0 t + boxMass0 t) ≤ 3 * termSize t
    | .var _ => by simp [boxMass0, size0, termSize]
    | .unitVal => by simp [boxMass0, size0, termSize]
    | .letUnit s b => by
        have h1 := boxMass0_size0_bound s; have h2 := boxMass0_size0_bound b
        simp [boxMass0, size0, termSize]; omega
    | .lam _ b => by
        have h1 := boxMass0_size0_bound b; simp [boxMass0, size0, termSize]; omega
    | .app f a => by
        have h1 := boxMass0_size0_bound f; have h2 := boxMass0_size0_bound a
        simp [boxMass0, size0, termSize]; omega
    | .pair a b => by
        have h1 := boxMass0_size0_bound a; have h2 := boxMass0_size0_bound b
        simp [boxMass0, size0, termSize]; omega
    | .letPair s b => by
        have h1 := boxMass0_size0_bound s; have h2 := boxMass0_size0_bound b
        simp [boxMass0, size0, termSize]; omega
    | .inl _ v => by
        have h1 := boxMass0_size0_bound v; simp [boxMass0, size0, termSize]; omega
    | .inr _ v => by
        have h1 := boxMass0_size0_bound v; simp [boxMass0, size0, termSize]; omega
    | .caseSum env s u₁ u₂ => by
        have he := boxMass0List_size0_bound env
        have hs := boxMass0_size0_bound s
        have h1 := boxMass0_size0_bound u₁
        have h2 := boxMass0_size0_bound u₂
        simp [boxMass0, size0, termSize]; omega
    | .tLam b => by
        have h1 := boxMass0_size0_bound b; simp [boxMass0, size0, termSize]; omega
    | .tApp f _ => by
        have h1 := boxMass0_size0_bound f; simp [boxMass0, size0, termSize]; omega
    | .lightProm arg? b₀ => by
        have ha := boxMass0Opt_size0_bound arg?
        have hb := termSize_pos b₀
        simp [boxMass0, size0, termSize]; omega
    | .paraProm args b₀ => by
        have ha := boxMass0List_size0_bound args
        have hb := termSize_pos b₀
        simp [boxMass0, size0, termSize]; omega
    | .weakenBang s b => by
        have h1 := boxMass0_size0_bound s; have h2 := boxMass0_size0_bound b
        simp [boxMass0, size0, termSize]; omega
    | .contractBang s b => by
        have h1 := boxMass0_size0_bound s; have h2 := boxMass0_size0_bound b
        simp [boxMass0, size0, termSize]; omega

  /-- Optional subterm version of `boxMass0_size0_bound`. -/
  theorem boxMass0Opt_size0_bound : ∀ o : Option LLLTerm,
      boxMass0Opt o ≤ termSizeOpt o ∧ 2 * (size0Opt o + boxMass0Opt o) ≤ 3 * termSizeOpt o
    | none => by simp [boxMass0Opt, size0Opt, termSizeOpt]
    | some t => boxMass0_size0_bound t

  /-- List version of `boxMass0_size0_bound`. -/
  theorem boxMass0List_size0_bound : ∀ ts : List LLLTerm,
      boxMass0List ts ≤ termSizeList ts ∧ 2 * (size0List ts + boxMass0List ts) ≤ 3 * termSizeList ts
    | [] => by simp [boxMass0List, size0List, termSizeList]
    | t :: ts => by
        have h1 := boxMass0_size0_bound t; have h2 := boxMass0List_size0_bound ts
        simp [boxMass0List, size0List, termSizeList]; omega
end

mutual
  /-- A zero-depth term (`boxDepth t = 0`) has `boxMass0 t = 0`. -/
  theorem boxMass0_eq_zero_of_boxDepth_zero : ∀ t : LLLTerm, boxDepth t = 0 → boxMass0 t = 0
    | .var _, _ => rfl
    | .unitVal, _ => rfl
    | .letUnit s b, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero s hd.1,
          boxMass0_eq_zero_of_boxDepth_zero b hd.2]
    | .lam _ b, hd => boxMass0_eq_zero_of_boxDepth_zero b hd
    | .app f a, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero f hd.1,
          boxMass0_eq_zero_of_boxDepth_zero a hd.2]
    | .pair a b, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero a hd.1,
          boxMass0_eq_zero_of_boxDepth_zero b hd.2]
    | .letPair s b, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero s hd.1,
          boxMass0_eq_zero_of_boxDepth_zero b hd.2]
    | .inl _ v, hd => boxMass0_eq_zero_of_boxDepth_zero v hd
    | .inr _ v, hd => boxMass0_eq_zero_of_boxDepth_zero v hd
    | .caseSum env s u₁ u₂, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0List_eq_zero_of_boxDepth_zero env hd.1,
          boxMass0_eq_zero_of_boxDepth_zero s hd.2.1,
          boxMass0_eq_zero_of_boxDepth_zero u₁ hd.2.2.1,
          boxMass0_eq_zero_of_boxDepth_zero u₂ hd.2.2.2]
    | .tLam b, hd => boxMass0_eq_zero_of_boxDepth_zero b hd
    | .tApp f _, hd => boxMass0_eq_zero_of_boxDepth_zero f hd
    | .lightProm _ _, hd => by simp [boxDepth] at hd
    | .paraProm _ _, hd => by simp [boxDepth] at hd
    | .weakenBang s b, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero s hd.1,
          boxMass0_eq_zero_of_boxDepth_zero b hd.2]
    | .contractBang s b, hd => by
        simp [boxDepth, Nat.max_eq_zero_iff] at hd
        simp [boxMass0, boxMass0_eq_zero_of_boxDepth_zero s hd.1,
          boxMass0_eq_zero_of_boxDepth_zero b hd.2]

  /-- List version of `boxMass0_eq_zero_of_boxDepth_zero`. -/
  theorem boxMass0List_eq_zero_of_boxDepth_zero :
      ∀ ts : List LLLTerm, boxDepthList ts = 0 → boxMass0List ts = 0
    | [], _ => rfl
    | t :: ts, hd => by
        simp [boxDepthList, Nat.max_eq_zero_iff] at hd
        simp [boxMass0List, boxMass0_eq_zero_of_boxDepth_zero t hd.1,
          boxMass0List_eq_zero_of_boxDepth_zero ts hd.2]
end

mutual
  /-- Spine-weighted box potential along `contractBang` / `weakenBang` / `lightProm` spines
  (linear factor `1` on `varSlots`, preventing `2^k` blowup across nested contractions). -/
  def spineWeight (act : Nat) : LLLTerm → Nat
    | .var _ => 0
    | .unitVal => 0
    | .letUnit s b => spineWeight 0 s + spineWeight 0 b
    | .lam _ b => spineWeight 0 b
    | .app f a => spineWeight 0 f + spineWeight 0 a
    | .pair a b => spineWeight 0 a + spineWeight 0 b
    | .letPair s b => spineWeight 0 s + spineWeight 0 b
    | .inl _ v => spineWeight 0 v
    | .inr _ v => spineWeight 0 v
    | .caseSum env s u₁ u₂ =>
        spineWeightList 0 env + spineWeight 0 s + spineWeight 0 u₁ + spineWeight 0 u₂
    | .tLam b => spineWeight 0 b
    | .tApp f _ => spineWeight 0 f
    | .lightProm arg? b₀ => (1 + act) * (1 + termSize b₀) + spineWeightOpt act arg?
    | .paraProm args b₀ => (1 + termSize b₀) + spineWeightList 0 args
    | .weakenBang s b => spineWeight 0 s + spineWeight act b
    | .contractBang s b =>
        spineWeight (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b) s +
          spineWeight act b

  /-- Optional subterm version of `spineWeight`. -/
  def spineWeightOpt (act : Nat) : Option LLLTerm → Nat
    | none => 0
    | some t => spineWeight act t

  /-- List version of `spineWeight`. -/
  def spineWeightList (act : Nat) : List LLLTerm → Nat
    | [] => 0
    | t :: ts => spineWeight act t + spineWeightList act ts
end

/-- Append distributivity for `spineWeightList`. -/
theorem spineWeightList_append (act : Nat) (xs ys : List LLLTerm) :
    spineWeightList act (xs ++ ys) = spineWeightList act xs + spineWeightList act ys := by
  induction xs with
  | nil => simp [spineWeightList]
  | cons t ts ih => simp [spineWeightList, ih, Nat.add_assoc]

mutual
  /-- Monotonicity of `spineWeight` in the active multiplier `act`. -/
  theorem spineWeight_mono_act : ∀ (t : LLLTerm) {a₁ a₂ : Nat},
      a₁ ≤ a₂ → spineWeight a₁ t ≤ spineWeight a₂ t
    | .var _, _, _, _ => Nat.le_refl 0
    | .unitVal, _, _, _ => Nat.le_refl 0
    | .letUnit _ _, _, _, _ => Nat.le_refl _
    | .lam _ _, _, _, _ => Nat.le_refl _
    | .app _ _, _, _, _ => Nat.le_refl _
    | .pair _ _, _, _, _ => Nat.le_refl _
    | .letPair _ _, _, _, _ => Nat.le_refl _
    | .inl _ _, _, _, _ => Nat.le_refl _
    | .inr _ _, _, _, _ => Nat.le_refl _
    | .caseSum _ _ _ _, _, _, _ => Nat.le_refl _
    | .tLam _, _, _, _ => Nat.le_refl _
    | .tApp _ _, _, _, _ => Nat.le_refl _
    | .lightProm arg? b₀, a₁, a₂, h => by
        have ha := spineWeightOpt_mono_act arg? h
        have hm := Nat.mul_le_mul_right (1 + termSize b₀) (Nat.add_le_add_left h 1)
        simp only [spineWeight]; omega
    | .paraProm _ _, _, _, _ => Nat.le_refl _
    | .weakenBang s b, _, _, h => by
        have hb := spineWeight_mono_act b h
        simp only [spineWeight]; omega
    | .contractBang s b, a₁, a₂, h => by
        have hm0 := Nat.mul_le_mul_right (headSpineVar 0 b + headSpineVar 1 b) h
        have hmul : a₁ * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b ≤
            a₂ * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b := by omega
        have hs := spineWeight_mono_act s hmul
        have hb := spineWeight_mono_act b h
        simp only [spineWeight]; omega

  /-- Optional subterm version of `spineWeight_mono_act`. -/
  theorem spineWeightOpt_mono_act : ∀ (o : Option LLLTerm) {a₁ a₂ : Nat},
      a₁ ≤ a₂ → spineWeightOpt a₁ o ≤ spineWeightOpt a₂ o
    | none, _, _, _ => Nat.le_refl 0
    | some t, _, _, h => spineWeight_mono_act t h
end

mutual
  /-- Depth-`0` + `caseSum`-branch size (excluding `lightProm`/`paraProm` bodies) used to bound
  `spineWeight` and `scrutWcScore0` uniformly without leaving `caseSum` branches out. -/
  def sizeAll0 : LLLTerm → Nat
    | .var _ => 1
    | .unitVal => 1
    | .letUnit s b => 1 + sizeAll0 s + sizeAll0 b
    | .lam _ b => 1 + sizeAll0 b
    | .app f a => 1 + sizeAll0 f + sizeAll0 a
    | .pair a b => 1 + sizeAll0 a + sizeAll0 b
    | .letPair s b => 1 + sizeAll0 s + sizeAll0 b
    | .inl _ v => 1 + sizeAll0 v
    | .inr _ v => 1 + sizeAll0 v
    | .caseSum env s u₁ u₂ => 1 + sizeAll0List env + sizeAll0 s + sizeAll0 u₁ + sizeAll0 u₂
    | .tLam b => 1 + sizeAll0 b
    | .tApp f _ => 1 + sizeAll0 f
    | .lightProm arg? _ => 1 + sizeAll0Opt arg?
    | .paraProm args _ => 1 + sizeAll0List args
    | .weakenBang s b => 1 + sizeAll0 s + sizeAll0 b
    | .contractBang s b => 1 + sizeAll0 s + sizeAll0 b

  /-- Optional subterm version of `sizeAll0`. -/
  def sizeAll0Opt : Option LLLTerm → Nat
    | none => 0
    | some t => sizeAll0 t

  /-- List version of `sizeAll0`. -/
  def sizeAll0List : List LLLTerm → Nat
    | [] => 0
    | t :: ts => sizeAll0 t + sizeAll0List ts
end

mutual
  /-- Bounds relating `size0`, `sizeAll0`, `boxMass0`, and `termSize`. -/
  theorem sizeAll0_bounds : ∀ t : LLLTerm,
      size0 t ≤ sizeAll0 t ∧ 2 * (sizeAll0 t + boxMass0 t) ≤ 3 * termSize t
    | .var _ => by simp [size0, sizeAll0, boxMass0, termSize]
    | .unitVal => by simp [size0, sizeAll0, boxMass0, termSize]
    | .letUnit s b => by
        have h1 := sizeAll0_bounds s; have h2 := sizeAll0_bounds b
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .lam _ b => by
        have h1 := sizeAll0_bounds b; simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .app f a => by
        have h1 := sizeAll0_bounds f; have h2 := sizeAll0_bounds a
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .pair a b => by
        have h1 := sizeAll0_bounds a; have h2 := sizeAll0_bounds b
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .letPair s b => by
        have h1 := sizeAll0_bounds s; have h2 := sizeAll0_bounds b
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .inl _ v => by
        have h1 := sizeAll0_bounds v; simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .inr _ v => by
        have h1 := sizeAll0_bounds v; simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .caseSum env s u₁ u₂ => by
        have he := sizeAll0List_bounds env
        have hs := sizeAll0_bounds s
        have h1 := sizeAll0_bounds u₁
        have h2 := sizeAll0_bounds u₂
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .tLam b => by
        have h1 := sizeAll0_bounds b; simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .tApp f _ => by
        have h1 := sizeAll0_bounds f; simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .lightProm arg? b₀ => by
        have ha := sizeAll0Opt_bounds arg?
        have hb := termSize_pos b₀
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .paraProm args b₀ => by
        have ha := sizeAll0List_bounds args
        have hb := termSize_pos b₀
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .weakenBang s b => by
        have h1 := sizeAll0_bounds s; have h2 := sizeAll0_bounds b
        simp [size0, sizeAll0, boxMass0, termSize]; omega
    | .contractBang s b => by
        have h1 := sizeAll0_bounds s; have h2 := sizeAll0_bounds b
        simp [size0, sizeAll0, boxMass0, termSize]; omega

  /-- Optional subterm version of `sizeAll0_bounds`. -/
  theorem sizeAll0Opt_bounds : ∀ o : Option LLLTerm,
      size0Opt o ≤ sizeAll0Opt o ∧ 2 * (sizeAll0Opt o + boxMass0Opt o) ≤ 3 * termSizeOpt o
    | none => by simp [size0Opt, sizeAll0Opt, boxMass0Opt, termSizeOpt]
    | some t => sizeAll0_bounds t

  /-- List version of `sizeAll0_bounds`. -/
  theorem sizeAll0List_bounds : ∀ ts : List LLLTerm,
      size0List ts ≤ sizeAll0List ts ∧ 2 * (sizeAll0List ts + boxMass0List ts) ≤ 3 * termSizeList ts
    | [] => by simp [size0List, sizeAll0List, boxMass0List, termSizeList]
    | t :: ts => by
        have h1 := sizeAll0_bounds t; have h2 := sizeAll0List_bounds ts
        simp [size0List, sizeAll0List, boxMass0List, termSizeList]; omega
end

mutual
  /-- Quadratic potential bound `spineWeight act t ≤ (1 + act + sizeAll0 t) * boxMass0 t`. -/
  theorem spineWeight_le_boxMass_mul : ∀ (t : LLLTerm) (act : Nat),
      spineWeight act t ≤ (1 + act + sizeAll0 t) * boxMass0 t
    | .var _, _ => by simp [spineWeight, boxMass0]
    | .unitVal, _ => by simp [spineWeight, boxMass0]
    | .letUnit s b, act => by
        have hs := spineWeight_le_boxMass_mul s 0
        have hb := spineWeight_le_boxMass_mul b 0
        have hm1 : (1 + 0 + sizeAll0 s) * boxMass0 s ≤
            (1 + act + sizeAll0 (.letUnit s b)) * boxMass0 s :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + 0 + sizeAll0 b) * boxMass0 b ≤
            (1 + act + sizeAll0 (.letUnit s b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        omega
    | .lam ty b, act => by
        have hb := spineWeight_le_boxMass_mul b 0
        have hm : (1 + 0 + sizeAll0 b) * boxMass0 b ≤ (1 + act + sizeAll0 (.lam ty b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; omega
    | .app f a, act => by
        have hf := spineWeight_le_boxMass_mul f 0
        have ha := spineWeight_le_boxMass_mul a 0
        have hm1 : (1 + 0 + sizeAll0 f) * boxMass0 f ≤ (1 + act + sizeAll0 (.app f a)) * boxMass0 f :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + 0 + sizeAll0 a) * boxMass0 a ≤ (1 + act + sizeAll0 (.app f a)) * boxMass0 a :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        omega
    | .pair a b, act => by
        have ha := spineWeight_le_boxMass_mul a 0
        have hb := spineWeight_le_boxMass_mul b 0
        have hm1 : (1 + 0 + sizeAll0 a) * boxMass0 a ≤
            (1 + act + sizeAll0 (.pair a b)) * boxMass0 a :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + 0 + sizeAll0 b) * boxMass0 b ≤
            (1 + act + sizeAll0 (.pair a b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        omega
    | .letPair s b, act => by
        have hs := spineWeight_le_boxMass_mul s 0
        have hb := spineWeight_le_boxMass_mul b 0
        have hm1 : (1 + 0 + sizeAll0 s) * boxMass0 s ≤
            (1 + act + sizeAll0 (.letPair s b)) * boxMass0 s :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + 0 + sizeAll0 b) * boxMass0 b ≤
            (1 + act + sizeAll0 (.letPair s b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        omega
    | .inl rty v, act => by
        have hv := spineWeight_le_boxMass_mul v 0
        have hm : (1 + 0 + sizeAll0 v) * boxMass0 v ≤ (1 + act + sizeAll0 (.inl rty v)) * boxMass0 v :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; omega
    | .inr lty v, act => by
        have hv := spineWeight_le_boxMass_mul v 0
        have hm : (1 + 0 + sizeAll0 v) * boxMass0 v ≤ (1 + act + sizeAll0 (.inr lty v)) * boxMass0 v :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; omega
    | .caseSum env s u₁ u₂, act => by
        have he := spineWeightList_le_boxMass_mul env 0
        have hs := spineWeight_le_boxMass_mul s 0
        have h1 := spineWeight_le_boxMass_mul u₁ 0
        have h2 := spineWeight_le_boxMass_mul u₂ 0
        have hm_e : (1 + 0 + sizeAll0List env) * boxMass0List env ≤
            (1 + act + sizeAll0 (.caseSum env s u₁ u₂)) * boxMass0List env :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm_s : (1 + 0 + sizeAll0 s) * boxMass0 s ≤
            (1 + act + sizeAll0 (.caseSum env s u₁ u₂)) * boxMass0 s :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm_1 : (1 + 0 + sizeAll0 u₁) * boxMass0 u₁ ≤
            (1 + act + sizeAll0 (.caseSum env s u₁ u₂)) * boxMass0 u₁ :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm_2 : (1 + 0 + sizeAll0 u₂) * boxMass0 u₂ ≤
            (1 + act + sizeAll0 (.caseSum env s u₁ u₂)) * boxMass0 u₂ :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; repeat rw [Nat.mul_add]
        omega
    | .tLam b, act => by
        have hb := spineWeight_le_boxMass_mul b 0
        have hm : (1 + 0 + sizeAll0 b) * boxMass0 b ≤ (1 + act + sizeAll0 (.tLam b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; omega
    | .tApp f aty, act => by
        have hf := spineWeight_le_boxMass_mul f 0
        have hm : (1 + 0 + sizeAll0 f) * boxMass0 f ≤ (1 + act + sizeAll0 (.tApp f aty)) * boxMass0 f :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; omega
    | .lightProm arg? b₀, act => by
        have ha := spineWeightOpt_le_boxMass_mul arg? act
        have hm1 : (1 + act) * (1 + termSize b₀) ≤
            (1 + act + sizeAll0 (.lightProm arg? b₀)) * (1 + termSize b₀) :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + act + sizeAll0Opt arg?) * boxMass0Opt arg? ≤
            (1 + act + sizeAll0 (.lightProm arg? b₀)) * boxMass0Opt arg? :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hdist : act + (1 + act) * termSize b₀ ≤ (1 + act) * (1 + termSize b₀) := by
          rw [Nat.mul_add, Nat.mul_one]; omega
        have hsplit : (1 + act + sizeAll0 (.lightProm arg? b₀)) * (1 + termSize b₀ + boxMass0Opt arg?) =
            (1 + act + sizeAll0 (.lightProm arg? b₀)) * (1 + termSize b₀) +
              (1 + act + sizeAll0 (.lightProm arg? b₀)) * boxMass0Opt arg? := Nat.mul_add _ _ _
        simp only [spineWeight, boxMass0]; rw [hsplit]
        omega
    | .paraProm args b₀, act => by
        have ha := spineWeightList_le_boxMass_mul args 0
        have hm1 : 1 * (1 + termSize b₀) ≤
            (1 + act + sizeAll0 (.paraProm args b₀)) * (1 + termSize b₀) :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + 0 + sizeAll0List args) * boxMass0List args ≤
            (1 + act + sizeAll0 (.paraProm args b₀)) * boxMass0List args :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        simp only [Nat.one_mul] at hm1
        omega
    | .weakenBang s b, act => by
        have hs := spineWeight_le_boxMass_mul s 0
        have hb := spineWeight_le_boxMass_mul b act
        have hm1 : (1 + 0 + sizeAll0 s) * boxMass0 s ≤
            (1 + act + sizeAll0 (.weakenBang s b)) * boxMass0 s :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + act + sizeAll0 b) * boxMass0 b ≤
            (1 + act + sizeAll0 (.weakenBang s b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        simp only [spineWeight, boxMass0]; rw [Nat.mul_add]
        omega
    | .contractBang s b, act => by
        let act_s := act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b
        have hs := spineWeight_le_boxMass_mul s act_s
        have hb := spineWeight_le_boxMass_mul b act
        have hhd := headSpineVar_pair_le b
        have hvs := varSlots_pair_le b
        have hsz := (sizeAll0_bounds b).1
        have hm_act : act_s ≤ act + 1 + sizeAll0 b := by
          have hm : act * (headSpineVar 0 b + headSpineVar 1 b) ≤ act * 1 :=
            Nat.mul_le_mul_left act hhd
          dsimp [act_s]; omega
        have hm1 : (1 + act_s + sizeAll0 s) * boxMass0 s ≤
            (1 + act + sizeAll0 (.contractBang s b)) * boxMass0 s :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hm2 : (1 + act + sizeAll0 b) * boxMass0 b ≤
            (1 + act + sizeAll0 (.contractBang s b)) * boxMass0 b :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0]; omega)
        have hsplit : (1 + act + sizeAll0 (.contractBang s b)) * (boxMass0 s + boxMass0 b) =
            (1 + act + sizeAll0 (.contractBang s b)) * boxMass0 s +
              (1 + act + sizeAll0 (.contractBang s b)) * boxMass0 b := Nat.mul_add _ _ _
        simp only [spineWeight, boxMass0]; rw [hsplit]
        dsimp [act_s] at hs hm1
        omega

  /-- Optional subterm version of `spineWeight_le_boxMass_mul`. -/
  theorem spineWeightOpt_le_boxMass_mul : ∀ (o : Option LLLTerm) (act : Nat),
      spineWeightOpt act o ≤ (1 + act + sizeAll0Opt o) * boxMass0Opt o
    | none, _ => by simp [spineWeightOpt, boxMass0Opt]
    | some t, act => spineWeight_le_boxMass_mul t act

  /-- List version of `spineWeight_le_boxMass_mul`. -/
  theorem spineWeightList_le_boxMass_mul : ∀ (ts : List LLLTerm) (act : Nat),
      spineWeightList act ts ≤ (1 + act + sizeAll0List ts) * boxMass0List ts
    | [], _ => by simp [spineWeightList, boxMass0List]
    | t :: ts, act => by
        have h1 := spineWeight_le_boxMass_mul t act
        have h2 := spineWeightList_le_boxMass_mul ts act
        have hm1 : (1 + act + sizeAll0 t) * boxMass0 t ≤
            (1 + act + sizeAll0List (t :: ts)) * boxMass0 t :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0List]; omega)
        have hm2 : (1 + act + sizeAll0List ts) * boxMass0List ts ≤
            (1 + act + sizeAll0List (t :: ts)) * boxMass0List ts :=
          Nat.mul_le_mul_right _ (by simp only [sizeAll0List]; omega)
        simp only [spineWeightList, boxMass0List]; rw [Nat.mul_add]
        omega
end

/-- Elementary `16`-scaled AM-GM identity `16 * (1 + a) * b ≤ (2 * a + 2 + 2 * b) ^ 2`. -/
private theorem sixteen_mul_amgm (a b : Nat) :
    16 * ((1 + a) * b) ≤ (2 * a + 2 + 2 * b) * (2 * a + 2 + 2 * b) := by
  have amgm_le : ∀ x d : Nat, 4 * (x * (x + d)) ≤ (x + (x + d)) * (x + (x + d)) := by
    intro x d
    have hd : 0 ≤ d * d := Nat.zero_le _
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_comm d x]
    omega
  have amgm2 : ∀ x y : Nat, 4 * (x * y) ≤ (x + y) * (x + y) := by
    intro x y
    rcases Nat.le_total x y with h | h
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      exact amgm_le x d
    · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [Nat.mul_comm (y + d) y, Nat.add_comm (y + d) y]
      exact amgm_le y d
  have h4 := amgm2 (2 * a + 2) (2 * b)
  have h16 : 16 * ((1 + a) * b) = 4 * ((2 * a + 2) * (2 * b)) := by
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_left_comm a 2 b]; omega
  omega

/-- Quadratic `termSize` bound `16 * spineWeight 0 t ≤ (3 * termSize t + 2) * (3 * termSize t + 2)`
and vanishing when `boxDepth t = 0`. -/
theorem spineWeight_zero_bounds (t : LLLTerm) :
    (boxDepth t = 0 → spineWeight 0 t = 0) ∧
    16 * spineWeight 0 t ≤ (3 * termSize t + 2) * (3 * termSize t + 2) := by
  have hbm := spineWeight_le_boxMass_mul t 0
  have hsz := (sizeAll0_bounds t).2
  refine ⟨fun hd => ?_, ?_⟩
  · have h0 := boxMass0_eq_zero_of_boxDepth_zero t hd
    rw [h0, Nat.mul_zero] at hbm
    omega
  · have h16 : 16 * spineWeight 0 t ≤ 16 * ((1 + sizeAll0 t) * boxMass0 t) := by
      have hm := Nat.mul_le_mul_left 16 hbm
      simpa using hm
    have ham := sixteen_mul_amgm (sizeAll0 t) (boxMass0 t)
    have hsum : 2 * sizeAll0 t + 2 + 2 * boxMass0 t ≤ 3 * termSize t + 2 := by omega
    have hsq := Nat.mul_le_mul hsum hsum
    omega

mutual
  /-- Exact `spineWeight` invariance under any renaming satisfying `RenPre f ρ`. -/
  theorem spineWeight_rename_pre :
      ∀ (t : LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} (act : Nat),
      RenPre f ρ → spineWeight act (rename ρ t) = spineWeight act t
    | .var _, _, _, _, _ => rfl
    | .unitVal, _, _, _, _ => rfl
    | .letUnit s b, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeight_rename_pre s 0 h, spineWeight_rename_pre b 0 h]
    | .lam _ b, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeight_rename_pre b 0 (renPre_lift 1 h)]
    | .app fn a, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeight_rename_pre fn 0 h, spineWeight_rename_pre a 0 h]
    | .pair a b, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeight_rename_pre a 0 h, spineWeight_rename_pre b 0 h]
    | .letPair s b, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeight_rename_pre s 0 h,
          spineWeight_rename_pre b 0 (renPre_lift 2 h)]
    | .inl _ v, _, _, _, h => spineWeight_rename_pre v 0 h
    | .inr _ v, _, _, _, h => spineWeight_rename_pre v 0 h
    | .caseSum env s _ _, f, ρ, _, h => by
        simp [rename, spineWeight, spineWeightList_rename_pre env 0 h,
          spineWeight_rename_pre s 0 h]
    | .tLam b, _, _, _, h => spineWeight_rename_pre b 0 h
    | .tApp fn _, _, _, _, h => spineWeight_rename_pre fn 0 h
    | .lightProm arg? b₀, f, ρ, act, h => by
        simp only [rename, spineWeight, spineWeightOpt_rename_pre arg? act h]
    | .paraProm args b₀, f, ρ, _, h => by
        simp only [rename, spineWeight, spineWeightList_rename_pre args 0 h]
    | .weakenBang s b, f, ρ, act, h => by
        simp [rename, spineWeight, spineWeight_rename_pre s 0 h,
          spineWeight_rename_pre b act h]
    | .contractBang s b, f, ρ, act, h => by
        simp only [rename, spineWeight]
        have h0 := headSpineVar_rename_pre b (j := 0) (renPre_lift 2 h)
        have h1 := headSpineVar_rename_pre b (j := 1) (renPre_lift 2 h)
        have v0 := varSlots_rename_pre b (j := 0) (renPre_lift 2 h)
        have v1 := varSlots_rename_pre b (j := 1) (renPre_lift 2 h)
        simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte]
          at h0 h1 v0 v1
        rw [h0, h1, v0, v1, spineWeight_rename_pre s _ h,
          spineWeight_rename_pre b act (renPre_lift 2 h)]

  /-- Optional subterm version of `spineWeight_rename_pre`. -/
  theorem spineWeightOpt_rename_pre :
      ∀ (o : Option LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} (act : Nat),
      RenPre f ρ → spineWeightOpt act (renameOpt ρ o) = spineWeightOpt act o
    | none, _, _, _, _ => rfl
    | some t, _, _, act, h => spineWeight_rename_pre t act h

  /-- List version of `spineWeight_rename_pre`. -/
  theorem spineWeightList_rename_pre :
      ∀ (ts : List LLLTerm) {f : Nat → Option Nat} {ρ : Nat → Nat} (act : Nat),
      RenPre f ρ → spineWeightList act (renameList ρ ts) = spineWeightList act ts
    | [], _, _, _, _ => rfl
    | t :: ts, _, _, act, h => by
        simp [renameList, spineWeightList, spineWeight_rename_pre t act h,
          spineWeightList_rename_pre ts act h]
end

/-- `spineWeight` is invariant under shifting `(· + m)`. -/
theorem spineWeight_rename_add (m act : Nat) (t : LLLTerm) :
    spineWeight act (rename (· + m) t) = spineWeight act t := by
  have hpre : RenPre (fun y => if y < m then none else some (y - m)) (· + m) := by
    intro y x
    by_cases hy : y < m
    · simp [hy, beq_false_of_ne (by omega : y ≠ x + m)]
    · simp only [hy, ↓reduceIte]
      have hbe : (y == x + m) = (y - m == x) := by
        rw [Bool.eq_iff_iff]; simp only [beq_iff_eq]; omega
      rw [hbe]
  exact spineWeight_rename_pre t act hpre

/-- `spineWeight` is invariant under `liftRen 2 (· + 2)`. -/
theorem spineWeight_rename_lift2_add2 (act : Nat) (t : LLLTerm) :
    spineWeight act (rename (liftRen 2 (· + 2)) t) = spineWeight act t := by
  let f : Nat → Option Nat := fun
    | 0 => some 0
    | 1 => some 1
    | 2 => none
    | 3 => none
    | y + 4 => some (y + 2)
  have hpre : RenPre f (liftRen 2 (· + 2)) := by
    intro y x
    rcases y with _ | _ | _ | _ | y' <;> rcases x with _ | _ | x'
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 0 ≠ x' + 2 + 2)]
    · rfl
    · rfl
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 1 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 2 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      simp [beq_false_of_ne (by omega : 3 ≠ x' + 2 + 2)]
    · simp [f, liftRen]
    · simp [f, liftRen]
    · simp only [f, liftRen, show ¬(x' + 1 + 1 < 2) by omega, ↓reduceIte]
      by_cases hyx : y' = x' <;> simp [hyx] <;> omega
  exact spineWeight_rename_pre t act hpre

mutual
  /-- Type substitution leaves `headSpineVar`, `varSlots`, and `spineWeight` invariant. -/
  theorem spineWeight_tySubstTerm_all : ∀ (t : LLLTerm) (σ : Nat → LLLTy) (j act : Nat),
      headSpineVar j (tySubstTerm σ t) = headSpineVar j t ∧
      varSlots j (tySubstTerm σ t) = varSlots j t ∧
      spineWeight act (tySubstTerm σ t) = spineWeight act t
    | .var _, _, _, _ => ⟨rfl, rfl, rfl⟩
    | .unitVal, _, _, _ => ⟨rfl, rfl, rfl⟩
    | .letUnit s b, σ, j, act => by
        have hs := spineWeight_tySubstTerm_all s σ j 0
        have hb := spineWeight_tySubstTerm_all b σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hs.2.1, hs.2.2,
          hb.2.1, hb.2.2]
    | .lam _ b, σ, j, _ => by
        have hb := spineWeight_tySubstTerm_all b σ (j + 1) 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hb.2.1, hb.2.2]
    | .app fn a, σ, j, _ => by
        have hf := spineWeight_tySubstTerm_all fn σ j 0
        have ha := spineWeight_tySubstTerm_all a σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hf.2.1, hf.2.2, ha.2.1, ha.2.2]
    | .pair a b, σ, j, _ => by
        have ha := spineWeight_tySubstTerm_all a σ j 0
        have hb := spineWeight_tySubstTerm_all b σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, ha.2.1, ha.2.2, hb.2.1, hb.2.2]
    | .letPair s b, σ, j, _ => by
        have hs := spineWeight_tySubstTerm_all s σ j 0
        have hb := spineWeight_tySubstTerm_all b σ (j + 2) 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hs.2.1, hs.2.2, hb.2.1, hb.2.2]
    | .inl _ v, σ, j, _ => by
        have hv := spineWeight_tySubstTerm_all v σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hv.2.1, hv.2.2]
    | .inr _ v, σ, j, _ => by
        have hv := spineWeight_tySubstTerm_all v σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hv.2.1, hv.2.2]
    | .caseSum env s u₁ u₂, σ, j, _ => by
        have he := spineWeightList_tySubstTerm_all env σ j
        have hs := spineWeight_tySubstTerm_all s σ j 0
        have h1 := spineWeight_tySubstTerm_all u₁ σ j 0
        have h2 := spineWeight_tySubstTerm_all u₂ σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, he.1, he.2, hs.2.1, hs.2.2,
          h1.2.2, h2.2.2]
    | .tLam b, σ, j, _ => by
        have hb := spineWeight_tySubstTerm_all b (liftTySubst σ) j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hb.2.1, hb.2.2]
    | .tApp fn _, σ, j, _ => by
        have hf := spineWeight_tySubstTerm_all fn σ j 0
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, hf.2.1, hf.2.2]
    | .lightProm arg? b₀, σ, j, act => by
        have ha := spineWeightOpt_tySubstTerm_all arg? σ j act
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, termSize_tySubstTerm_all.1,
          ha.1, ha.2.1, ha.2.2]
    | .paraProm args b₀, σ, j, _ => by
        have ha := spineWeightList_tySubstTerm_all args σ j
        simp [tySubstTerm, headSpineVar, varSlots, spineWeight, termSize_tySubstTerm_all.1,
          ha.1, ha.2]
    | .weakenBang s b, σ, j, act => by
        have hs := spineWeight_tySubstTerm_all s σ j 0
        have hb := spineWeight_tySubstTerm_all b σ j act
        simp only [tySubstTerm, headSpineVar, varSlots, spineWeight,
          hs.2.1, hs.2.2, hb.1, hb.2.1, hb.2.2]
        exact ⟨trivial, trivial, trivial⟩
    | .contractBang s b, σ, j, act => by
        have h0 := spineWeight_tySubstTerm_all b σ 0 0
        have h1 := spineWeight_tySubstTerm_all b σ 1 0
        have h2 := spineWeight_tySubstTerm_all b σ (j + 2) act
        have hs' := spineWeight_tySubstTerm_all s σ j
          (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b)
        simp only [tySubstTerm, headSpineVar, varSlots, spineWeight,
          hs'.1, hs'.2.1, hs'.2.2, h0.1, h0.2.1, h1.1, h1.2.1, h2.1, h2.2.1, h2.2.2]
        exact ⟨trivial, trivial, trivial⟩

  /-- Optional subterm version of `spineWeight_tySubstTerm_all`. -/
  theorem spineWeightOpt_tySubstTerm_all : ∀ (o : Option LLLTerm) (σ : Nat → LLLTy) (j act : Nat),
      headSpineVarOpt j (tySubstTermOpt σ o) = headSpineVarOpt j o ∧
      varSlotsOpt j (tySubstTermOpt σ o) = varSlotsOpt j o ∧
      spineWeightOpt act (tySubstTermOpt σ o) = spineWeightOpt act o
    | none, _, _, _ => ⟨rfl, rfl, rfl⟩
    | some t, σ, j, act => spineWeight_tySubstTerm_all t σ j act

  /-- List version of `spineWeight_tySubstTerm_all`. -/
  theorem spineWeightList_tySubstTerm_all : ∀ (ts : List LLLTerm) (σ : Nat → LLLTy) (j : Nat),
      varSlotsList j (tySubstTermList σ ts) = varSlotsList j ts ∧
      spineWeightList 0 (tySubstTermList σ ts) = spineWeightList 0 ts
    | [], _, _ => ⟨rfl, rfl⟩
    | t :: ts, σ, j => by
        have h1 := spineWeight_tySubstTerm_all t σ j 0
        have h2 := spineWeightList_tySubstTerm_all ts σ j
        simp [tySubstTermList, varSlotsList, spineWeightList, h1.2.1, h1.2.2, h2.1, h2.2]
end

/-- `spineWeight` substitution condition bounding box insertions at `(lo, lo + 1)` by `M`. -/
def BoxSpineLe (M lo : Nat) (σ : Nat → LLLTerm) : Prop :=
  ∀ act x, spineWeight act (σ x) ≤ M * (1 + act) * (if x == lo || x == lo + 1 then 1 else 0)

/-- Lifting preserves `BoxSpineLe` with window shifted by `k`. -/
theorem boxSpineLe_lift (k : Nat) {M lo : Nat} {σ : Nat → LLLTerm}
    (h : BoxSpineLe M lo σ) : BoxSpineLe M (lo + k) (liftSubst k σ) := by
  intro act x
  simp only [liftSubst]
  by_cases hx : x < k
  · simp [hx, spineWeight]
  · simp only [hx, ↓reduceIte]
    rw [spineWeight_rename_add]
    have h0 := h act (x - k)
    have hcond : (x - k == lo || x - k == lo + 1) = (x == lo + k || x == lo + k + 1) := by
      cases heq1 : (x - k == lo) <;> cases heq2 : (x - k == lo + 1) <;>
        cases heq3 : (x == lo + k) <;> cases heq4 : (x == lo + k + 1) <;>
        simp_all <;> omega
    rw [← hcond]; exact h0

/-- Lifting `SubstHeadVarLe` and `BoxSpineLe` through `tyShiftTerm` under `tLam`. -/
theorem subst_tyShift_preserves {M lo : Nat} {f : Nat → Nat} {σ : Nat → LLLTerm}
    (h1 : SubstHeadVarLe f σ) (h2 : BoxSpineLe M lo σ) :
    SubstHeadVarLe f (fun x => tyShiftTerm (σ x)) ∧
    BoxSpineLe M lo (fun x => tyShiftTerm (σ x)) := by
  refine ⟨⟨fun j x => ?_, fun j x => ?_⟩, fun act x => ?_⟩
  · simpa [tyShiftTerm, (spineWeight_tySubstTerm_all (σ x) _ j 0).1] using h1.1 j x
  · simpa [tyShiftTerm, (spineWeight_tySubstTerm_all (σ x) _ j 0).2.1] using h1.2 j x
  · simpa [tyShiftTerm, (spineWeight_tySubstTerm_all (σ x) _ 0 act).2.2] using h2 act x

mutual
  /-- Exact linear `spineWeight` growth bound for box substitutions in `betaContract0`/`betaContract1`. -/
  theorem spineWeight_subst_box_le :
      ∀ (t : LLLTerm) {M lo : Nat} {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → BoxSpineLe M lo σ → ∀ act,
      spineWeight act (subst σ t) ≤
        spineWeight act t +
          M * (act * (headSpineVar lo t + headSpineVar (lo + 1) t) +
            varSlots lo t + varSlots (lo + 1) t)
    | .var x, M, lo, _, σ, _, h2, act => by
        have hx := h2 act x
        by_cases hlo : x = lo
        · subst hlo
          have hne1 : (x == x + 1) = false := beq_false_of_ne (by omega)
          have hne2 : (x + 1 == x) = false := beq_false_of_ne (by omega)
          simp only [subst, spineWeight, headSpineVar, varSlots, beq_self_eq_true, Bool.true_or,
            hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero,
            Nat.mul_one] at hx ⊢
          rw [Nat.add_comm 1 act] at hx; exact hx
        · by_cases hhi : x = lo + 1
          · subst hhi
            have hne1 : (lo + 1 == lo) = false := beq_false_of_ne (by omega)
            have hne2 : (lo == lo + 1) = false := beq_false_of_ne (by omega)
            simp only [subst, spineWeight, headSpineVar, varSlots, beq_self_eq_true, Bool.or_true,
              hne1, hne2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Nat.add_zero,
              Nat.mul_one] at hx ⊢
            rw [Nat.add_comm 1 act] at hx; exact hx
          · have h1 : (x == lo) = false := beq_false_of_ne hlo
            have h2_ : (x == lo + 1) = false := beq_false_of_ne hhi
            have h3 : (lo == x) = false := beq_false_of_ne (Ne.symm hlo)
            have h4 : (lo + 1 == x) = false := beq_false_of_ne (Ne.symm hhi)
            simp only [subst, spineWeight, headSpineVar, varSlots, h1, h2_, h3, h4,
              Bool.or_self, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.mul_zero] at hx ⊢
            exact hx
    | .unitVal, _, _, _, _, _, _, _ => Nat.le_refl 0
    | .letUnit s b, M, lo, f, σ, h1, h2, act => by
        have hs := spineWeight_subst_box_le s h1 h2 0
        have hb := spineWeight_subst_box_le b h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hs hb ⊢
        have hm : M * (varSlots lo s + varSlots lo b + (varSlots (lo + 1) s + varSlots (lo + 1) b)) =
            M * (varSlots lo s + varSlots (lo + 1) s) + M * (varSlots lo b + varSlots (lo + 1) b) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hm]; omega
    | .lam _ b, M, lo, f, σ, h1, h2, act => by
        have hb := spineWeight_subst_box_le b (substHeadVarLe_lift 1 h1) (boxSpineLe_lift 1 h2) 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hb ⊢
        simpa [Nat.add_assoc] using hb
    | .app fn a, M, lo, f, σ, h1, h2, act => by
        have hf := spineWeight_subst_box_le fn h1 h2 0
        have ha := spineWeight_subst_box_le a h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hf ha ⊢
        have hm : M * (varSlots lo fn + varSlots lo a + (varSlots (lo + 1) fn + varSlots (lo + 1) a)) =
            M * (varSlots lo fn + varSlots (lo + 1) fn) + M * (varSlots lo a + varSlots (lo + 1) a) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hm]; omega
    | .pair a b, M, lo, f, σ, h1, h2, act => by
        have ha := spineWeight_subst_box_le a h1 h2 0
        have hb := spineWeight_subst_box_le b h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at ha hb ⊢
        have hm : M * (varSlots lo a + varSlots lo b + (varSlots (lo + 1) a + varSlots (lo + 1) b)) =
            M * (varSlots lo a + varSlots (lo + 1) a) + M * (varSlots lo b + varSlots (lo + 1) b) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hm]; omega
    | .letPair s b, M, lo, f, σ, h1, h2, act => by
        have hs := spineWeight_subst_box_le s h1 h2 0
        have hb := spineWeight_subst_box_le b (substHeadVarLe_lift 2 h1) (boxSpineLe_lift 2 h2) 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hs hb ⊢
        have h3_ : lo + 2 + 1 = lo + 3 := by omega
        simp only [h3_] at hb ⊢
        have hm : M * (varSlots lo s + varSlots (lo + 2) b +
            (varSlots (lo + 1) s + varSlots (lo + 3) b)) =
            M * (varSlots lo s + varSlots (lo + 1) s) +
              M * (varSlots (lo + 2) b + varSlots (lo + 3) b) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hm]; omega
    | .inl _ v, M, lo, f, σ, h1, h2, act => by
        have hv := spineWeight_subst_box_le v h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hv ⊢
        exact hv
    | .inr _ v, M, lo, f, σ, h1, h2, act => by
        have hv := spineWeight_subst_box_le v h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hv ⊢
        exact hv
    | .caseSum env s u₁ u₂, M, lo, f, σ, h1, h2, act => by
        have he := spineWeightList_subst_box_le env h1 h2
        have hs := spineWeight_subst_box_le s h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at he hs ⊢
        have hm : M * (varSlotsList lo env + varSlots lo s +
            (varSlotsList (lo + 1) env + varSlots (lo + 1) s)) =
            M * (varSlotsList lo env + varSlotsList (lo + 1) env) +
              M * (varSlots lo s + varSlots (lo + 1) s) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hm]; omega
    | .tLam b, M, lo, f, σ, h1, h2, act => by
        have hts := subst_tyShift_preserves h1 h2
        have hb := spineWeight_subst_box_le b hts.1 hts.2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hb ⊢
        exact hb
    | .tApp fn _, M, lo, f, σ, h1, h2, act => by
        have hf := spineWeight_subst_box_le fn h1 h2 0
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero, Nat.zero_mul,
          Nat.zero_add] at hf ⊢
        exact hf
    | .lightProm arg? b₀, M, lo, f, σ, h1, h2, act => by
        have ha := spineWeightOpt_subst_box_le arg? h1 h2 act
        simp only [subst, spineWeight, headSpineVar, varSlots] at ha ⊢
        omega
    | .paraProm args b₀, M, lo, f, σ, h1, h2, act => by
        have ha := spineWeightList_subst_box_le args h1 h2
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.mul_zero,
          Nat.zero_add] at ha ⊢
        omega
    | .weakenBang s b, M, lo, f, σ, h1, h2, act => by
        have hs := spineWeight_subst_box_le s h1 h2 0
        have hb := spineWeight_subst_box_le b h1 h2 act
        simp only [subst, spineWeight, headSpineVar, varSlots, Nat.zero_mul,
          Nat.zero_add] at hs hb ⊢
        have hmul : M * (act * (headSpineVar lo b + headSpineVar (lo + 1) b) +
            (varSlots lo s + varSlots lo b) + (varSlots (lo + 1) s + varSlots (lo + 1) b)) =
            M * (varSlots lo s + varSlots (lo + 1) s) +
              M * (act * (headSpineVar lo b + headSpineVar (lo + 1) b) +
                varSlots lo b + varSlots (lo + 1) b) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hmul]; omega
    | .contractBang s b, M, lo, f, σ, h1, h2, act => by
        have h1' := substHeadVarLe_lift 2 h1
        have h2' := boxSpineLe_lift 2 h2
        have h0 := subst_headSpineVar_varSlots_le b h1' 0
        have h1_ := subst_headSpineVar_varSlots_le b h1' 1
        simp only [show (0 : Nat) < 2 by omega, show (1 : Nat) < 2 by omega, ↓reduceIte] at h0 h1_
        let act_orig := act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b
        let act_sub := act * (headSpineVar 0 (subst (liftSubst 2 σ) b) +
            headSpineVar 1 (subst (liftSubst 2 σ) b)) +
          1 + varSlots 0 (subst (liftSubst 2 σ) b) + varSlots 1 (subst (liftSubst 2 σ) b)
        have hact : act_sub ≤ act_orig := by
          dsimp [act_sub, act_orig]; rw [h0.1, h1_.1]; omega
        have hs_mono := spineWeight_mono_act (subst σ s) hact
        have hs := spineWeight_subst_box_le s h1 h2 act_orig
        have hb := spineWeight_subst_box_le b h1' h2' act
        have h3_ : lo + 2 + 1 = lo + 3 := by omega
        simp only [subst, spineWeight, headSpineVar, varSlots, h3_] at hb ⊢
        have hstep : spineWeight act_sub (subst σ s) + spineWeight act (subst (liftSubst 2 σ) b) ≤
            (spineWeight act_orig s +
              M * (act_orig * (headSpineVar lo s + headSpineVar (lo + 1) s) +
                varSlots lo s + varSlots (lo + 1) s)) +
            (spineWeight act b +
              M * (act * (headSpineVar (lo + 2) b + headSpineVar (lo + 3) b) +
                varSlots (lo + 2) b + varSlots (lo + 3) b)) := by omega
        refine Nat.le_trans hstep ?_
        dsimp [act_orig]
        have hpol :
            (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b + varSlots 1 b) *
              (headSpineVar lo s + headSpineVar (lo + 1) s) +
              varSlots lo s + varSlots (lo + 1) s +
            (act * (headSpineVar (lo + 2) b + headSpineVar (lo + 3) b) +
              varSlots (lo + 2) b + varSlots (lo + 3) b) =
            act * ((headSpineVar lo s * (headSpineVar 0 b + headSpineVar 1 b) +
              headSpineVar (lo + 2) b) + (headSpineVar (lo + 1) s *
              (headSpineVar 0 b + headSpineVar 1 b) + headSpineVar (lo + 3) b)) +
              (varSlots lo s + headSpineVar lo s * (1 + varSlots 0 b + varSlots 1 b) +
                varSlots (lo + 2) b) +
              (varSlots (lo + 1) s + headSpineVar (lo + 1) s * (1 + varSlots 0 b + varSlots 1 b) +
                varSlots (lo + 3) b) := by
          have hcomm : (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b +
              varSlots 1 b) * (headSpineVar lo s + headSpineVar (lo + 1) s) =
              (headSpineVar lo s + headSpineVar (lo + 1) s) *
                (act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b +
                  varSlots 1 b) := Nat.mul_comm _ _
          rw [hcomm]
          simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
          have hc0 : act * (headSpineVar lo s * headSpineVar 0 b) =
              headSpineVar lo s * (act * headSpineVar 0 b) := Nat.mul_left_comm _ _ _
          have hc1 : act * (headSpineVar lo s * headSpineVar 1 b) =
              headSpineVar lo s * (act * headSpineVar 1 b) := Nat.mul_left_comm _ _ _
          have hc2 : act * (headSpineVar (lo + 1) s * headSpineVar 0 b) =
              headSpineVar (lo + 1) s * (act * headSpineVar 0 b) := Nat.mul_left_comm _ _ _
          have hc3 : act * (headSpineVar (lo + 1) s * headSpineVar 1 b) =
              headSpineVar (lo + 1) s * (act * headSpineVar 1 b) := Nat.mul_left_comm _ _ _
          rw [hc0, hc1, hc2, hc3]; omega
        have hm : M * ((act * (headSpineVar 0 b + headSpineVar 1 b) + 1 + varSlots 0 b +
              varSlots 1 b) * (headSpineVar lo s + headSpineVar (lo + 1) s) +
              varSlots lo s + varSlots (lo + 1) s) +
            M * (act * (headSpineVar (lo + 2) b + headSpineVar (lo + 3) b) +
              varSlots (lo + 2) b + varSlots (lo + 3) b) =
            M * (act * ((headSpineVar lo s * (headSpineVar 0 b + headSpineVar 1 b) +
                headSpineVar (lo + 2) b) + (headSpineVar (lo + 1) s *
                (headSpineVar 0 b + headSpineVar 1 b) + headSpineVar (lo + 3) b)) +
              (varSlots lo s + headSpineVar lo s * (1 + varSlots 0 b + varSlots 1 b) +
                varSlots (lo + 2) b) +
              (varSlots (lo + 1) s + headSpineVar (lo + 1) s * (1 + varSlots 0 b + varSlots 1 b) +
                varSlots (lo + 3) b)) := by
          rw [← Nat.mul_add M, hpol]
        omega

  /-- Optional subterm version of `spineWeight_subst_box_le`. -/
  theorem spineWeightOpt_subst_box_le :
      ∀ (o : Option LLLTerm) {M lo : Nat} {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → BoxSpineLe M lo σ → ∀ act,
      spineWeightOpt act (substOpt σ o) ≤
        spineWeightOpt act o +
          M * (act * (headSpineVarOpt lo o + headSpineVarOpt (lo + 1) o) +
            varSlotsOpt lo o + varSlotsOpt (lo + 1) o)
    | none, _, _, _, _, _, _, _ => by simp [substOpt, spineWeightOpt]
    | some t, _, _, _, _, h1, h2, act => spineWeight_subst_box_le t h1 h2 act

  /-- List version of `spineWeight_subst_box_le` (at `act = 0`). -/
  theorem spineWeightList_subst_box_le :
      ∀ (ts : List LLLTerm) {M lo : Nat} {f : Nat → Nat} {σ : Nat → LLLTerm},
      SubstHeadVarLe f σ → BoxSpineLe M lo σ →
      spineWeightList 0 (substList σ ts) ≤
        spineWeightList 0 ts + M * (varSlotsList lo ts + varSlotsList (lo + 1) ts)
    | [], _, _, _, _, _, _ => by simp [substList, spineWeightList, varSlotsList]
    | t :: ts, M, lo, f, σ, h1, h2 => by
        have h1_ := spineWeight_subst_box_le t h1 h2 0
        have h2_ := spineWeightList_subst_box_le ts h1 h2
        simp only [substList, spineWeightList, varSlotsList] at h1_ h2_ ⊢
        simp only [Nat.zero_mul, Nat.zero_add] at h1_
        have hmul : M * (varSlots lo t + varSlotsList lo ts +
            (varSlots (lo + 1) t + varSlotsList (lo + 1) ts)) =
            M * (varSlots lo t + varSlots (lo + 1) t) +
              M * (varSlotsList lo ts + varSlotsList (lo + 1) ts) := by
          rw [← Nat.mul_add]; congr 1; omega
        rw [hmul]; omega
end

end Phase0b

end PNP.LightLinearLogic
