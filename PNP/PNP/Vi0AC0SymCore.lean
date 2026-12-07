/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderPHDefinability

/-!
# Symbolic `Σ^B_0` Expressions (`SymNum0`, `SymStr0`, `SymBool0`) & `HVal0` Checker Core

Constructively develops the symbolic `Σ^B_0` expression and Herbrand-witness verification core used
for `V⁰` (`ViProof 0`) `AC⁰` witnessing in `PNP.Vi0AC0Witnessing`:

1. **Symbolic `Σ^B_0` Expressions & Compiler (`SymNum0`, `SymStr0`, `SymBool0`)**:
   - Polynomially length-bounded symbolic expressions closed under `Σ^B_0` branching (`ite`),
     bounded least-index search (`letMin`), numeric variable binding (`letNum`), and `Σ^B_0`-definable
     string binding (`letStr`), faithfully compiled into `SigmaB0Form`.
2. **Herbrand Witness Trees & Soundness (`HVal0`, `checkH0`, `checkH0_sound`)**:
   - Defines `HVal0` witness trees, variable renaming (`renameVar0`), and the symbolic verifier
     `checkH0` together with full soundness `checkH0_sound`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Symbolic `Σ^B_0` Expressions (`SymNum0`, `SymStr0`, `SymBool0`) & Compilation -/

mutual
/-- Symbolic polynomially bounded numeric expression closed under `Σ^B_0` conditionals,
bounded least-witness search (`letMin`), and `Σ^B_0`-definable string bindings. -/
inductive SymNum0 : Type where
  | term (t : NumTerm) : SymNum0
  | ite (c : SymBool0) (a b : SymNum0) : SymNum0
  | letNum (x : Nat) (n : SymNum0) (body : SymNum0) : SymNum0
  | letMin (x : Nat) (t : NumTerm) (cond : SymBool0) (body : SymNum0) : SymNum0
  | letStr (Z : Nat) (g : SymStr0) (body : SymNum0) : SymNum0

/-- Symbolic polynomially bounded `Word` expression built from `SigmaB0StrDef` leaves. -/
inductive SymStr0 : Type where
  | ofDef (F : SigmaB0StrDef) : SymStr0
  | ite (c : SymBool0) (a b : SymStr0) : SymStr0
  | letNum (x : Nat) (n : SymNum0) (body : SymStr0) : SymStr0
  | letMin (x : Nat) (t : NumTerm) (cond : SymBool0) (body : SymStr0) : SymStr0
  | letStr (Z : Nat) (g : SymStr0) (body : SymStr0) : SymStr0

/-- Symbolic `Σ^B_0` Boolean expression over `SymNum0` and `SymStr0`. -/
inductive SymBool0 : Type where
  | form (φ : SigmaB0Form) : SymBool0
  | not (a : SymBool0) : SymBool0
  | and (a b : SymBool0) : SymBool0
  | or (a b : SymBool0) : SymBool0
  | bAll (x : Nat) (b : NumTerm) (body : SymBool0) : SymBool0
  | bEx (x : Nat) (b : NumTerm) (body : SymBool0) : SymBool0
  | ltNum (a b : SymNum0) : SymBool0
  | lenEq (g : SymStr0) (t : NumTerm) : SymBool0
  | letNum (x : Nat) (n : SymNum0) (body : SymBool0) : SymBool0
  | letMin (x : Nat) (t : NumTerm) (cond body : SymBool0) : SymBool0
  | letStr (Z : Nat) (g : SymStr0) (body : SymBool0) : SymBool0
end

/-- Bounded least index `k < bound` satisfying `P k`, defaulting to `0` if none exists. -/
def firstIdx0 (bound : Nat) (P : Nat → Bool) : Nat :=
  ((List.range bound).find? P).getD 0

private theorem list_find_range_succ (P : Nat → Bool) (n : Nat) :
    (List.range (n + 1)).find? P =
      match (List.range n).find? P with
      | some k => some k
      | none => if P n then some n else none := by
  rw [List.range_succ, List.find?_append]
  cases h : (List.range n).find? P with
  | some k => rfl
  | none =>
      by_cases hPn : P n = true
      · simp [hPn]
      · simp [hPn]

private theorem firstIdx0_spec (bound : Nat) (P : Nat → Bool) :
    (∃ k < bound, P k = true) →
      firstIdx0 bound P < bound ∧ P (firstIdx0 bound P) = true ∧
      ∀ m < firstIdx0 bound P, P m = false := by
  induction bound with
  | zero => rintro ⟨k, hk, _⟩; omega
  | succ n ih =>
      rintro ⟨k, hk, hPk⟩
      dsimp only [firstIdx0]
      rw [list_find_range_succ]
      cases hfind : (List.range n).find? P with
      | some k₀ =>
          have hex : ∃ m < n, P m = true :=
            ⟨k₀, List.mem_range.mp (List.mem_of_find?_eq_some hfind), List.find?_some hfind⟩
          have ih' := ih hex
          dsimp only [firstIdx0] at ih'
          rw [hfind] at ih'
          exact ⟨Nat.lt_succ_of_lt ih'.1, ih'.2.1, ih'.2.2⟩
      | none =>
          have hno : ∀ m < n, P m = false := by
            intro m hm
            have hn := List.find?_eq_none.mp hfind m (List.mem_range.mpr hm)
            cases hPm : P m with
            | false => rfl
            | true => exact False.elim (hn hPm)
          have hkn : k = n := by
            by_contra hne
            have hklt : k < n := by omega
            rw [hno k hklt] at hPk; cases hPk
          subst hkn
          have hget : (if P k = true then some k else none).getD 0 = k := by
            cases hPk' : P k <;> simp_all
          rw [hget]
          exact ⟨Nat.lt_succ_self _, hPk, hno⟩

private theorem firstIdx0_none (bound : Nat) (P : Nat → Bool) :
    (∀ m < bound, P m = false) → firstIdx0 bound P = 0 := by
  intro hall
  dsimp only [firstIdx0]
  have hnone : (List.range bound).find? P = none := by
    apply List.find?_eq_none.mpr
    intro m hm
    rw [hall m (List.mem_range.mp hm)]
    exact Bool.false_ne_true
  rw [hnone]; rfl

mutual
/-- Evaluates a `SymNum0` in `(ρ, σ)`. -/
def evalSymNum0 (ρ : Nat → Nat) (σ : Nat → Word) : SymNum0 → Nat
  | .term t => t.eval ρ σ
  | .ite c a b => if evalSymBool0 ρ σ c then evalSymNum0 ρ σ a else evalSymNum0 ρ σ b
  | .letNum x n body => evalSymNum0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ body
  | .letMin x t cond body =>
      let k := firstIdx0 (t.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ x m) σ cond)
      evalSymNum0 (updateEnv ρ x k) σ body
  | .letStr Z g body => evalSymNum0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) body

/-- Evaluates a `SymStr0` in `(ρ, σ)`. -/
def evalSymStr0 (ρ : Nat → Nat) (σ : Nat → Word) : SymStr0 → Word
  | .ofDef F => F.eval ρ σ
  | .ite c a b => if evalSymBool0 ρ σ c then evalSymStr0 ρ σ a else evalSymStr0 ρ σ b
  | .letNum x n body => evalSymStr0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ body
  | .letMin x t cond body =>
      let k := firstIdx0 (t.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ x m) σ cond)
      evalSymStr0 (updateEnv ρ x k) σ body
  | .letStr Z g body => evalSymStr0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) body

/-- Evaluates a `SymBool0` in `(ρ, σ)`. -/
def evalSymBool0 (ρ : Nat → Nat) (σ : Nat → Word) : SymBool0 → Bool
  | .form φ => satSigmaB0 ρ σ φ
  | .not a => !(evalSymBool0 ρ σ a)
  | .and a b => evalSymBool0 ρ σ a && evalSymBool0 ρ σ b
  | .or a b => evalSymBool0 ρ σ a || evalSymBool0 ρ σ b
  | .bAll x b body => (List.range (b.eval ρ σ)).all fun m => evalSymBool0 (updateEnv ρ x m) σ body
  | .bEx x b body => (List.range (b.eval ρ σ)).any fun m => evalSymBool0 (updateEnv ρ x m) σ body
  | .ltNum a b => decide (evalSymNum0 ρ σ a < evalSymNum0 ρ σ b)
  | .lenEq g t => decide ((evalSymStr0 ρ σ g).length = t.eval ρ σ)
  | .letNum x n body => evalSymBool0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ body
  | .letMin x t cond body =>
      let k := firstIdx0 (t.eval ρ σ) (fun m => evalSymBool0 (updateEnv ρ x m) σ cond)
      evalSymBool0 (updateEnv ρ x k) σ body
  | .letStr Z g body => evalSymBool0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) body
end

mutual
/-- Maximum numeric variable index appearing anywhere in a `SymNum0`. -/
def SymNum0.maxVar : SymNum0 → Nat
  | .term t => t.maxVar
  | .ite c a b => max c.maxVar (max a.maxVar b.maxVar)
  | .letNum x n body => max x (max n.maxVar body.maxVar)
  | .letMin x t cond body => max x (max t.maxVar (max cond.maxVar body.maxVar))
  | .letStr _ g body => max g.maxVar body.maxVar

/-- Maximum numeric variable index appearing anywhere in a `SymStr0`. -/
def SymStr0.maxVar : SymStr0 → Nat
  | .ofDef F => F.maxVar
  | .ite c a b => max c.maxVar (max a.maxVar b.maxVar)
  | .letNum x n body => max x (max n.maxVar body.maxVar)
  | .letMin x t cond body => max x (max t.maxVar (max cond.maxVar body.maxVar))
  | .letStr _ g body => max g.maxVar body.maxVar

/-- Maximum numeric variable index appearing anywhere in a `SymBool0`. -/
def SymBool0.maxVar : SymBool0 → Nat
  | .form φ => φ.maxVar
  | .not a => a.maxVar
  | .and a b | .or a b => max a.maxVar b.maxVar
  | .bAll x b body | .bEx x b body => max x (max b.maxVar body.maxVar)
  | .ltNum a b => max a.maxVar b.maxVar
  | .lenEq g t => max g.maxVar t.maxVar
  | .letNum x n body => max x (max n.maxVar body.maxVar)
  | .letMin x t cond body => max x (max t.maxVar (max cond.maxVar body.maxVar))
  | .letStr _ g body => max g.maxVar body.maxVar
end

mutual
/-- Syntactic upper-bound `NumTerm` dominating `evalSymNum0 ρ σ n`. -/
def SymNum0.maxNum : SymNum0 → NumTerm
  | .term t => t
  | .ite _ a b => .add a.maxNum b.maxNum
  | .letNum x n body => body.maxNum.substNum x n.maxNum
  | .letMin x t _ body => body.maxNum.substNum x t
  | .letStr Z g body => body.maxNum.substStrLen Z g.maxLen

/-- Syntactic upper-bound `NumTerm` dominating `(evalSymStr0 ρ σ g).length`. -/
def SymStr0.maxLen : SymStr0 → NumTerm
  | .ofDef F => F.lenTerm
  | .ite _ a b => .add a.maxLen b.maxLen
  | .letNum x n body => body.maxLen.substNum x n.maxNum
  | .letMin x t _ body => body.maxLen.substNum x t
  | .letStr Z g body => body.maxLen.substStrLen Z g.maxLen
end

private theorem numTerm_eval_mono :
    ∀ (t : NumTerm) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word),
      (∀ y, ρ₁ y ≤ ρ₂ y) → (∀ X, (σ₁ X).length ≤ (σ₂ X).length) →
      t.eval ρ₁ σ₁ ≤ t.eval ρ₂ σ₂
  | .zero, _, _, _, _, _, _ => le_rfl
  | .one, _, _, _, _, _, _ => le_rfl
  | .var y, _, _, _, _, hρ, _ => hρ y
  | .len X, _, _, _, _, _, hσ => hσ X
  | .add t₁ t₂, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      Nat.add_le_add (numTerm_eval_mono t₁ ρ₁ ρ₂ σ₁ σ₂ hρ hσ)
        (numTerm_eval_mono t₂ ρ₁ ρ₂ σ₁ σ₂ hρ hσ)
  | .mul t₁ t₂, ρ₁, ρ₂, σ₁, σ₂, hρ, hσ =>
      Nat.mul_le_mul (numTerm_eval_mono t₁ ρ₁ ρ₂ σ₁ σ₂ hρ hσ)
        (numTerm_eval_mono t₂ ρ₁ ρ₂ σ₁ σ₂ hρ hσ)

private theorem numTerm_eval_substNum_eq (x : Nat) (s : NumTerm) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, (t.substNum x s).eval ρ σ = t.eval (updateEnv ρ x (s.eval ρ σ)) σ :=
  fun t => NumTerm.evalLen_substNum x s ρ _ t

private theorem numTerm_eval_substStrLen_eq (Z : Nat) (s : NumTerm) (ρ : Nat → Nat)
    (σ : Nat → Word) (w : Word) (hw : w.length ≤ s.eval ρ σ) :
    ∀ t : NumTerm, t.eval ρ (updateEnv σ Z w) ≤ (t.substStrLen Z s).eval ρ σ
  | .zero => le_rfl
  | .one => le_rfl
  | .var _ => le_rfl
  | .len U => by
      dsimp only [NumTerm.substStrLen, NumTerm.eval, NumTerm.evalLen, updateEnv]
      by_cases hUZ : U = Z
      · subst hUZ; simpa [NumTerm.eval, NumTerm.evalLen] using hw
      · simp [hUZ, NumTerm.eval, NumTerm.evalLen]
  | .add t₁ t₂ =>
      Nat.add_le_add (numTerm_eval_substStrLen_eq Z s ρ σ w hw t₁)
        (numTerm_eval_substStrLen_eq Z s ρ σ w hw t₂)
  | .mul t₁ t₂ =>
      Nat.mul_le_mul (numTerm_eval_substStrLen_eq Z s ρ σ w hw t₁)
        (numTerm_eval_substStrLen_eq Z s ρ σ w hw t₂)

private theorem firstIdx0_le (bound : Nat) (P : Nat → Bool) :
    firstIdx0 bound P ≤ bound := by
  by_cases hex : ∃ k < bound, P k = true
  · exact Nat.le_of_lt (firstIdx0_spec bound P hex).1
  · have hnone : ∀ m < bound, P m = false := by
      intro m hm
      cases hPm : P m with
      | false => rfl
      | true => exact False.elim (hex ⟨m, hm, hPm⟩)
    rw [firstIdx0_none bound P hnone]
    exact Nat.zero_le _

mutual
/-- `evalSymNum0 ρ σ n` is bounded above by `n.maxNum.eval ρ σ`. -/
theorem evalSymNum0_le_maxNum : ∀ (n : SymNum0) (ρ : Nat → Nat) (σ : Nat → Word),
    evalSymNum0 ρ σ n ≤ n.maxNum.eval ρ σ
  | .term t, _, _ => le_rfl
  | .ite c a b, ρ, σ => by
      dsimp only [evalSymNum0, SymNum0.maxNum, NumTerm.eval, NumTerm.evalLen]
      split_ifs
      · exact Nat.le_add_right_of_le (evalSymNum0_le_maxNum a ρ σ)
      · exact Nat.le_add_left_of_le (evalSymNum0_le_maxNum b ρ σ)
  | .letNum x n body, ρ, σ => by
      dsimp only [evalSymNum0, SymNum0.maxNum]
      rw [numTerm_eval_substNum_eq]
      refine Nat.le_trans (evalSymNum0_le_maxNum body _ σ)
        (numTerm_eval_mono _ _ _ _ _ ?_ fun _ => le_rfl)
      intro y; by_cases hy : y = x
      · subst hy; simp [updateEnv, evalSymNum0_le_maxNum n ρ σ]
      · simp [updateEnv, hy]
  | .letMin x t cond body, ρ, σ => by
      dsimp only [evalSymNum0, SymNum0.maxNum]
      rw [numTerm_eval_substNum_eq]
      refine Nat.le_trans (evalSymNum0_le_maxNum body _ σ)
        (numTerm_eval_mono _ _ _ _ _ ?_ fun _ => le_rfl)
      intro y; by_cases hy : y = x
      · subst hy; simp [updateEnv, firstIdx0_le]
      · simp [updateEnv, hy]
  | .letStr Z g body, ρ, σ => by
      dsimp only [evalSymNum0, SymNum0.maxNum]
      exact Nat.le_trans (evalSymNum0_le_maxNum body ρ _)
        (numTerm_eval_substStrLen_eq Z g.maxLen ρ σ _ (evalSymStr0_len_le_maxLen g ρ σ) _)

/-- `(evalSymStr0 ρ σ g).length` is bounded above by `g.maxLen.eval ρ σ`. -/
theorem evalSymStr0_len_le_maxLen : ∀ (g : SymStr0) (ρ : Nat → Nat) (σ : Nat → Word),
    (evalSymStr0 ρ σ g).length ≤ g.maxLen.eval ρ σ
  | .ofDef F, ρ, σ => by rw [evalSymStr0, SigmaB0StrDef.eval_length]; rfl
  | .ite c a b, ρ, σ => by
      dsimp only [evalSymStr0, SymStr0.maxLen, NumTerm.eval, NumTerm.evalLen]
      split_ifs
      · exact Nat.le_add_right_of_le (evalSymStr0_len_le_maxLen a ρ σ)
      · exact Nat.le_add_left_of_le (evalSymStr0_len_le_maxLen b ρ σ)
  | .letNum x n body, ρ, σ => by
      dsimp only [evalSymStr0, SymStr0.maxLen]
      rw [numTerm_eval_substNum_eq]
      refine Nat.le_trans (evalSymStr0_len_le_maxLen body _ σ)
        (numTerm_eval_mono _ _ _ _ _ ?_ fun _ => le_rfl)
      intro y; by_cases hy : y = x
      · subst hy; simp [updateEnv, evalSymNum0_le_maxNum n ρ σ]
      · simp [updateEnv, hy]
  | .letMin x t cond body, ρ, σ => by
      dsimp only [evalSymStr0, SymStr0.maxLen]
      rw [numTerm_eval_substNum_eq]
      refine Nat.le_trans (evalSymStr0_len_le_maxLen body _ σ)
        (numTerm_eval_mono _ _ _ _ _ ?_ fun _ => le_rfl)
      intro y; by_cases hy : y = x
      · subst hy; simp [updateEnv, firstIdx0_le]
      · simp [updateEnv, hy]
  | .letStr Z g body, ρ, σ => by
      dsimp only [evalSymStr0, SymStr0.maxLen]
      exact Nat.le_trans (evalSymStr0_len_le_maxLen body ρ _)
        (numTerm_eval_substStrLen_eq Z g.maxLen ρ σ _ (evalSymStr0_len_le_maxLen g ρ σ) _)
end

private theorem numTerm_evalLen_congr :
    ∀ (t : NumTerm) (ρ₁ ρ₂ : Nat → Nat) (lens : Nat → Nat),
      (∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) → t.evalLen ρ₁ lens = t.evalLen ρ₂ lens
  | .zero, _, _, _, _ => rfl
  | .one, _, _, _, _ => rfl
  | .var y, _, _, _, h => h y le_rfl
  | .len _, _, _, _, _ => rfl
  | .add t₁ t₂, ρ₁, ρ₂, lens, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr t₁ ρ₁ ρ₂ lens (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        numTerm_evalLen_congr t₂ ρ₁ ρ₂ lens (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .mul t₁ t₂, ρ₁, ρ₂, lens, h => by
      dsimp only [NumTerm.maxVar] at h
      dsimp only [NumTerm.evalLen]
      rw [numTerm_evalLen_congr t₁ ρ₁ ρ₂ lens (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        numTerm_evalLen_congr t₂ ρ₁ ρ₂ lens (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]

private theorem numTerm_eval_congr_num (t : NumTerm) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word)
    (h : ∀ y ≤ t.maxVar, ρ₁ y = ρ₂ y) : t.eval ρ₁ σ = t.eval ρ₂ σ :=
  numTerm_evalLen_congr t ρ₁ ρ₂ (fun X => (σ X).length) h

private theorem numTerm_maxVar_substNum_le :
    ∀ (t s : NumTerm) (x : Nat), (t.substNum x s).maxVar ≤ max t.maxVar s.maxVar
  | .zero, _, _ | .one, _, _ | .len _, _, _ => Nat.zero_le _
  | .var y, s, x => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar]
      by_cases hy : y = x
      · subst hy; simp [Nat.le_max_right]
      · simp [hy, NumTerm.maxVar, Nat.le_max_left]
  | .add t₁ t₂, s, x | .mul t₁ t₂, s, x => by
      dsimp only [NumTerm.substNum, NumTerm.maxVar]
      have h1 := numTerm_maxVar_substNum_le t₁ s x
      have h2 := numTerm_maxVar_substNum_le t₂ s x
      omega

private theorem numTerm_maxVar_substStrLen_le :
    ∀ (t s : NumTerm) (Z : Nat), (t.substStrLen Z s).maxVar ≤ max t.maxVar s.maxVar
  | .zero, _, _ | .one, _, _ | .var _, _, _ => Nat.le_max_left _ _
  | .len U, s, Z => by
      dsimp only [NumTerm.substStrLen, NumTerm.maxVar]
      by_cases hUZ : U = Z
      · simp [hUZ, Nat.le_max_right]
      · simp [hUZ, NumTerm.maxVar]
  | .add t₁ t₂, s, Z | .mul t₁ t₂, s, Z => by
      dsimp only [NumTerm.substStrLen, NumTerm.maxVar]
      have h1 := numTerm_maxVar_substStrLen_le t₁ s Z
      have h2 := numTerm_maxVar_substStrLen_le t₂ s Z
      omega

mutual
private theorem symNum0_maxNum_maxVar_le : ∀ n : SymNum0, n.maxNum.maxVar ≤ n.maxVar
  | .term _ => le_rfl
  | .ite _ a b => by
      dsimp only [SymNum0.maxNum, SymNum0.maxVar, NumTerm.maxVar]
      have ha := symNum0_maxNum_maxVar_le a
      have hb := symNum0_maxNum_maxVar_le b
      omega
  | .letNum x n body => by
      dsimp only [SymNum0.maxNum, SymNum0.maxVar]
      have hn := symNum0_maxNum_maxVar_le n
      have hb := symNum0_maxNum_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substNum_le _ _ _) (by omega)
  | .letMin x t _ body => by
      dsimp only [SymNum0.maxNum, SymNum0.maxVar]
      have hb := symNum0_maxNum_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substNum_le _ _ _) (by omega)
  | .letStr _ g body => by
      dsimp only [SymNum0.maxNum, SymNum0.maxVar]
      have hg := symStr0_maxLen_maxVar_le g
      have hb := symNum0_maxNum_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substStrLen_le _ _ _) (by omega)

private theorem symStr0_maxLen_maxVar_le : ∀ g : SymStr0, g.maxLen.maxVar ≤ g.maxVar
  | .ofDef F => by dsimp only [SymStr0.maxLen, SymStr0.maxVar, SigmaB0StrDef.maxVar]; omega
  | .ite _ a b => by
      dsimp only [SymStr0.maxLen, SymStr0.maxVar, NumTerm.maxVar]
      have ha := symStr0_maxLen_maxVar_le a
      have hb := symStr0_maxLen_maxVar_le b
      omega
  | .letNum x n body => by
      dsimp only [SymStr0.maxLen, SymStr0.maxVar]
      have hn := symNum0_maxNum_maxVar_le n
      have hb := symStr0_maxLen_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substNum_le _ _ _) (by omega)
  | .letMin x t _ body => by
      dsimp only [SymStr0.maxLen, SymStr0.maxVar]
      have hb := symStr0_maxLen_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substNum_le _ _ _) (by omega)
  | .letStr _ g body => by
      dsimp only [SymStr0.maxLen, SymStr0.maxVar]
      have hg := symStr0_maxLen_maxVar_le g
      have hb := symStr0_maxLen_maxVar_le body
      exact Nat.le_trans (numTerm_maxVar_substStrLen_le _ _ _) (by omega)
end

mutual
private theorem evalSymNum0_congr_above :
    ∀ (n : SymNum0) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
      (∀ y ≤ n.maxVar, ρ₁ y = ρ₂ y) →
      evalSymNum0 ρ₁ σ n = evalSymNum0 ρ₂ σ n
  | .term t, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymNum0]
      exact numTerm_eval_congr_num t ρ₁ ρ₂ σ h
  | .ite c a b, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymNum0, SymNum0.maxVar] at h ⊢
      rw [evalSymBool0_congr_above c ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSymNum0_congr_above a ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
        evalSymNum0_congr_above b ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  | .letNum x n body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymNum0, SymNum0.maxVar] at h ⊢
      rw [evalSymNum0_congr_above n ρ₁ ρ₂ σ (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      refine evalSymNum0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
  | .letMin x t cond body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymNum0, SymNum0.maxVar] at h ⊢
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_eval_congr_num t ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      have hcond : (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ cond) =
          (fun m => evalSymBool0 (updateEnv ρ₂ x m) σ cond) := by
        funext m
        refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
      rw [ht, hcond]
      refine evalSymNum0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  | .letStr Z g body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymNum0, SymNum0.maxVar] at h ⊢
      rw [evalSymStr0_congr_above g ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))]
      exact evalSymNum0_congr_above body ρ₁ ρ₂ _ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

private theorem strDef_eval_congr_num0 (F : SigmaB0StrDef) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word)
    (h : ∀ y ≤ F.maxVar, ρ₁ y = ρ₂ y) : F.eval ρ₁ σ = F.eval ρ₂ σ := by
  dsimp only [SigmaB0StrDef.maxVar] at h
  dsimp only [SigmaB0StrDef.eval]
  have hlen := numTerm_eval_congr_num F.lenTerm ρ₁ ρ₂ σ fun y hy =>
    h y (Nat.le_trans hy (Nat.le_max_left _ _))
  rw [hlen]
  apply List.map_congr_left
  intro i _
  refine satSigmaB0_congr_env σ F.bitForm _ _ fun y hy => ?_
  by_cases hyb : y = F.bitVar
  · subst hyb; simp [updateEnv]
  · simp [updateEnv, hyb, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]

private theorem evalSymStr0_congr_above :
    ∀ (g : SymStr0) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
      (∀ y ≤ g.maxVar, ρ₁ y = ρ₂ y) →
      evalSymStr0 ρ₁ σ g = evalSymStr0 ρ₂ σ g
  | .ofDef F, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymStr0, SymStr0.maxVar] at h ⊢
      exact strDef_eval_congr_num0 F ρ₁ ρ₂ σ h
  | .ite c a b, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymStr0, SymStr0.maxVar] at h ⊢
      rw [evalSymBool0_congr_above c ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSymStr0_congr_above a ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))),
        evalSymStr0_congr_above b ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  | .letNum x n body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymStr0, SymStr0.maxVar] at h ⊢
      rw [evalSymNum0_congr_above n ρ₁ ρ₂ σ (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      refine evalSymStr0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
  | .letMin x t cond body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymStr0, SymStr0.maxVar] at h ⊢
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_eval_congr_num t ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      have hcond : (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ cond) =
          (fun m => evalSymBool0 (updateEnv ρ₂ x m) σ cond) := by
        funext m
        refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
      rw [ht, hcond]
      refine evalSymStr0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  | .letStr Z g body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymStr0, SymStr0.maxVar] at h ⊢
      rw [evalSymStr0_congr_above g ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))]
      exact evalSymStr0_congr_above body ρ₁ ρ₂ _ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))

private theorem evalSymBool0_congr_above :
    ∀ (b : SymBool0) (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word),
      (∀ y ≤ b.maxVar, ρ₁ y = ρ₂ y) →
      evalSymBool0 ρ₁ σ b = evalSymBool0 ρ₂ σ b
  | .form φ, ρ₁, ρ₂, σ, h => satSigmaB0_congr_env σ φ ρ₁ ρ₂ h
  | .not a, ρ₁, ρ₂, σ, h => congrArg (!·) (evalSymBool0_congr_above a ρ₁ ρ₂ σ h)
  | .and a b, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymBool0_congr_above a ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSymBool0_congr_above b ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .or a b, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymBool0_congr_above a ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSymBool0_congr_above b ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .bAll x bd body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [numTerm_eval_congr_num bd ρ₁ ρ₂ σ (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; funext m
      refine evalSymBool0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
  | .bEx x bd body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [numTerm_eval_congr_num bd ρ₁ ρ₂ σ (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      congr 1; funext m
      refine evalSymBool0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
  | .ltNum a b, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymNum0_congr_above a ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        evalSymNum0_congr_above b ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .lenEq g t, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymStr0_congr_above g ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _))),
        numTerm_eval_congr_num t ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))]
  | .letNum x n body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymNum0_congr_above n ρ₁ ρ₂ σ (fun y hy => h y
        (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))]
      refine evalSymBool0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))]
  | .letMin x t cond body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      have ht : t.eval ρ₁ σ = t.eval ρ₂ σ :=
        numTerm_eval_congr_num t ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
      have hcond : (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ cond) =
          (fun m => evalSymBool0 (updateEnv ρ₂ x m) σ cond) := by
        funext m
        refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
      rw [ht, hcond]
      refine evalSymBool0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · simp [updateEnv, hyx, h y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))]
  | .letStr Z g body, ρ₁, ρ₂, σ, h => by
      dsimp only [evalSymBool0, SymBool0.maxVar] at h ⊢
      rw [evalSymStr0_congr_above g ρ₁ ρ₂ σ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_left _ _)))]
      exact evalSymBool0_congr_above body ρ₁ ρ₂ _ (fun y hy => h y (Nat.le_trans hy (Nat.le_max_right _ _)))
end

private def letMinForm0 (x m : Nat) (t : NumTerm) (condForm bodyForm : SigmaB0Form) : SigmaB0Form :=
  let isFirst := .and condForm (.bAll m (.var x) (.neg (condForm.substNum x (.var m))))
  let noHit := .bAll m t (.neg (condForm.substNum x (.var m)))
  .or (.bEx x t (.and isFirst bodyForm)) (.and noHit (bodyForm.substNum x .zero))

private theorem satSigmaB0_letMinForm0 (x m : Nat) (t : NumTerm) (condForm bodyForm : SigmaB0Form)
    (ρ : Nat → Nat) (σ : Nat → Word) (hm_ne : m ≠ x)
    (hm_c : ∀ ρ₀ k u, satSigmaB0 (updateEnv (updateEnv ρ₀ m u) x k) σ condForm =
      satSigmaB0 (updateEnv ρ₀ x k) σ condForm) :
    satSigmaB0 ρ σ (letMinForm0 x m t condForm bodyForm) =
      satSigmaB0 (updateEnv ρ x (firstIdx0 (t.eval ρ σ) (fun k => satSigmaB0 (updateEnv ρ x k) σ condForm)))
        σ bodyForm := by
  let P : Nat → Bool := fun k => satSigmaB0 (updateEnv ρ x k) σ condForm
  have hsub : ∀ k j,
      satSigmaB0 (updateEnv (updateEnv ρ x k) m j) σ (condForm.substNum x (.var m)) = P j := by
    intro k j
    rw [satSigmaB0_substNum]
    dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
    simp only [↓reduceIte]
    have hswap : updateEnv (updateEnv (updateEnv ρ x k) m j) x j =
        updateEnv (updateEnv ρ m j) x j := by
      funext y; by_cases hy : y = x
      · subst hy; simp [updateEnv]
      · by_cases hym : y = m <;> simp [updateEnv, hy, hym]
    rw [hswap, hm_c ρ j j]
  let noHitF := SigmaB0Form.bAll m t (.neg (condForm.substNum x (.var m)))
  have hno_eq : (∀ j < t.eval ρ σ, P j = false) ↔ satSigmaB0 ρ σ noHitF = true := by
    dsimp only [noHitF, satSigmaB0]
    simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true']
    constructor
    · intro hall j hj
      rw [satSigmaB0_substNum]
      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
      simp only [↓reduceIte, hm_c ρ j j]
      exact hall j hj
    · intro hall j hj
      have h1 := hall j hj
      rw [satSigmaB0_substNum] at h1
      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at h1
      simp only [↓reduceIte, hm_c ρ j j] at h1
      exact h1
  let exHitF := SigmaB0Form.bEx x t (.and (.and condForm
    (.bAll m (.var x) (.neg (condForm.substNum x (.var m))))) bodyForm)
  have hsplit : satSigmaB0 ρ σ (letMinForm0 x m t condForm bodyForm) =
      (satSigmaB0 ρ σ exHitF || (satSigmaB0 ρ σ noHitF && satSigmaB0 ρ σ (bodyForm.substNum x .zero))) :=
    rfl
  rw [hsplit]
  by_cases hex : ∃ k < t.eval ρ σ, P k = true
  · have hspec := firstIdx0_spec (t.eval ρ σ) P hex
    set k₀ := firstIdx0 (t.eval ρ σ) P
    have hno_false : satSigmaB0 ρ σ noHitF = false := by
      cases hb : satSigmaB0 ρ σ noHitF with
      | false => rfl
      | true =>
          exfalso
          have hfalse := hno_eq.mpr hb k₀ hspec.1
          change P k₀ = false at hfalse
          rw [hspec.2.1] at hfalse; cases hfalse
    rw [hno_false, Bool.false_and, Bool.or_false]
    apply Bool.eq_iff_iff.mpr
    dsimp only [exHitF, satSigmaB0]
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true']
    constructor
    · rintro ⟨k, _, ⟨⟨hPk, hall⟩, hbody⟩⟩
      have hkk : k = k₀ := by
        by_contra hne
        cases Nat.lt_or_gt_of_ne hne with
        | inl hlt =>
            have hf := hspec.2.2 k hlt
            change P k = false at hf
            change P k = true at hPk
            rw [hf] at hPk; cases hPk
        | inr hgt =>
            have h1 := hall k₀ (by
              dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
              simp [hm_ne.symm]; exact hgt)
            rw [hsub k k₀] at h1
            have h2 := hspec.2.1
            change P k₀ = true at h2
            rw [h2] at h1; cases h1
      subst hkk; exact hbody
    · intro hbody
      refine ⟨k₀, hspec.1, ⟨⟨hspec.2.1, fun j hj => ?_⟩, hbody⟩⟩
      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at hj
      simp only [hm_ne.symm, ↓reduceIte] at hj
      rw [hsub k₀ j]
      exact hspec.2.2 j hj
  · have hallF : ∀ j < t.eval ρ σ, P j = false := by
      intro j hj
      cases hPj : P j with
      | false => rfl
      | true => exact False.elim (hex ⟨j, hj, hPj⟩)
    have hnone := firstIdx0_none (t.eval ρ σ) P hallF
    rw [hnone]
    have hno_true : satSigmaB0 ρ σ noHitF = true := hno_eq.mp hallF
    have hex_false : satSigmaB0 ρ σ exHitF = false := by
      cases hb : satSigmaB0 ρ σ exHitF with
      | false => rfl
      | true =>
          exfalso
          dsimp only [exHitF, satSigmaB0] at hb
          simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at hb
          rcases hb with ⟨k, hk, ⟨h1, _⟩, _⟩
          have hf := hallF k hk
          change P k = false at hf
          change P k = true at h1
          rw [hf] at h1; cases h1
    rw [hex_false, hno_true, Bool.false_or, Bool.true_and, satSigmaB0_substNum]
    rfl

mutual
/-- Compile `SymNum0` into a `SigmaB0Form` specifying `ρ v = evalSymNum0 ρ σ n` (for `n.maxVar < v`). -/
def compileNum0 (v : Nat) : SymNum0 → SigmaB0Form
  | .term t => .eq (.var v) t
  | .ite c a b => .or (.and (compileBool0 c) (compileNum0 v a))
      (.and (.neg (compileBool0 c)) (compileNum0 v b))
  | .letNum x n body =>
      let v' := max v (max x (max n.maxVar body.maxVar)) + 1
      .bEx v' (.add n.maxNum .one)
        (.and (compileNum0 v' n) ((compileNum0 v body).substNum x (.var v')))
  | .letMin x t cond body =>
      let m := max v (max x (max t.maxVar (max cond.maxVar body.maxVar))) + 1
      letMinForm0 x m t (compileBool0 cond) (compileNum0 v body)
  | .letStr Z g body =>
      let vLen := max v (max g.maxVar body.maxVar) + 1
      let vBit := vLen + 1
      let gs := compileStr0 vLen vBit g
      let G : SigmaB0StrDef := { lenTerm := .var vLen, bitVar := vBit, bitForm := gs.2 }
      .bEx vLen (.add g.maxLen .one) (.and gs.1 ((compileNum0 v body).substStr Z G))

/-- Compile `SymStr0` into `(lenForm, bitForm)` specifying `(evalSymStr0 ρ σ g).length` at `lVar`
and bit `j < length` at `bVar` (for `g.maxVar < lVar`, `g.maxVar < bVar`, `lVar ≠ bVar`). -/
def compileStr0 (lVar bVar : Nat) : SymStr0 → SigmaB0Form × SigmaB0Form
  | .ofDef F =>
      (.eq (.var lVar) F.lenTerm,
       .and (.lt (.var bVar) F.lenTerm) (F.bitForm.substNum F.bitVar (.var bVar)))
  | .ite c a b =>
      let cf := compileBool0 c
      let as := compileStr0 lVar bVar a
      let bs := compileStr0 lVar bVar b
      (.or (.and cf as.1) (.and (.neg cf) bs.1),
       .or (.and cf as.2) (.and (.neg cf) bs.2))
  | .letNum x n body =>
      let v' := max (max lVar bVar) (max x (max n.maxVar body.maxVar)) + 1
      let nf := compileNum0 v' n
      let bs := compileStr0 lVar bVar body
      (.bEx v' (.add n.maxNum .one) (.and nf (bs.1.substNum x (.var v'))),
       .bEx v' (.add n.maxNum .one) (.and nf (bs.2.substNum x (.var v'))))
  | .letMin x t cond body =>
      let m := max (max lVar bVar) (max x (max t.maxVar (max cond.maxVar body.maxVar))) + 1
      let cf := compileBool0 cond
      let bs := compileStr0 lVar bVar body
      (letMinForm0 x m t cf bs.1, letMinForm0 x m t cf bs.2)
  | .letStr Z g body =>
      let vLen := max (max lVar bVar) (max g.maxVar body.maxVar) + 1
      let vBit := vLen + 1
      let gs := compileStr0 vLen vBit g
      let bs := compileStr0 lVar bVar body
      let G : SigmaB0StrDef := { lenTerm := .var vLen, bitVar := vBit, bitForm := gs.2 }
      (.bEx vLen (.add g.maxLen .one) (.and gs.1 (bs.1.substStr Z G)),
       .bEx vLen (.add g.maxLen .one) (.and gs.1 (bs.2.substStr Z G)))

/-- Compile `SymBool0` into an exact equivalent `SigmaB0Form`. -/
def compileBool0 : SymBool0 → SigmaB0Form
  | .form φ => φ
  | .not a => .neg (compileBool0 a)
  | .and a b => .and (compileBool0 a) (compileBool0 b)
  | .or a b => .or (compileBool0 a) (compileBool0 b)
  | .bAll x b body => .bAll x b (compileBool0 body)
  | .bEx x b body => .bEx x b (compileBool0 body)
  | .ltNum a b =>
      let va := max a.maxVar b.maxVar + 1
      let vb := va + 1
      .bEx va (.add a.maxNum .one) (.bEx vb (.add b.maxNum .one)
        (.and (compileNum0 va a) (.and (compileNum0 vb b) (.lt (.var va) (.var vb)))))
  | .lenEq g t =>
      let vLen := max g.maxVar t.maxVar + 1
      let vBit := vLen + 1
      let gs := compileStr0 vLen vBit g
      .bEx vLen (.add g.maxLen .one) (.and gs.1 (.eq (.var vLen) t))
  | .letNum x n body =>
      let v' := max x (max n.maxVar body.maxVar) + 1
      .bEx v' (.add n.maxNum .one) (.and (compileNum0 v' n) ((compileBool0 body).substNum x (.var v')))
  | .letMin x t cond body =>
      let m := max x (max t.maxVar (max cond.maxVar body.maxVar)) + 1
      letMinForm0 x m t (compileBool0 cond) (compileBool0 body)
  | .letStr Z g body =>
      let vLen := max g.maxVar body.maxVar + 1
      let vBit := vLen + 1
      let gs := compileStr0 vLen vBit g
      let G : SigmaB0StrDef := { lenTerm := .var vLen, bitVar := vBit, bitForm := gs.2 }
      .bEx vLen (.add g.maxLen .one) (.and gs.1 ((compileBool0 body).substStr Z G))
end

private theorem word_ext_lookup_eq {w₁ w₂ : Word} (hlen : w₁.length = w₂.length)
    (hbit : ∀ j < w₁.length, OracleCircuit.lookup w₁ j = OracleCircuit.lookup w₂ j) : w₁ = w₂ := by
  refine List.ext_getElem hlen fun j hj1 hj2 => ?_
  have hb := hbit j hj1
  dsimp only [OracleCircuit.lookup] at hb
  rwa [List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2,
    Option.getD_some, Option.getD_some] at hb

private theorem compile_letNum_eval (x v' : Nat) (bTerm : NumTerm) (nForm bodyForm : SigmaB0Form)
    (val : Nat) (ρ : Nat → Nat) (σ : Nat → Word)
    (hval : val ≤ bTerm.eval ρ σ)
    (hn : ∀ u, satSigmaB0 (updateEnv ρ v' u) σ nForm = decide (u = val)) :
    satSigmaB0 ρ σ (.bEx v' (.add bTerm .one) (.and nForm (bodyForm.substNum x (.var v')))) =
      satSigmaB0 (updateEnv (updateEnv ρ v' val) x val) σ bodyForm := by
  dsimp only [satSigmaB0]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, satSigmaB0_substNum]
  dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
  simp only [↓reduceIte]
  constructor
  · rintro ⟨u, _, hu, hbody⟩
    rw [hn u, decide_eq_true_eq] at hu
    subst hu
    exact hbody
  · intro hbody
    refine ⟨val, ?_, ?_, hbody⟩
    · change val ≤ bTerm.eval ρ σ at hval
      dsimp only [NumTerm.eval] at hval
      exact Nat.lt_succ_of_le hval
    · rw [hn val, decide_eq_true_eq]

private theorem compile_letStr_eval (Z vLen vBit : Nat) (bTerm : NumTerm)
    (gLenForm gBitForm bodyForm : SigmaB0Form) (w : Word) (ρ : Nat → Nat) (σ : Nat → Word)
    (hwLen : w.length ≤ bTerm.eval ρ σ)
    (hgLen : ∀ u, satSigmaB0 (updateEnv ρ vLen u) σ gLenForm = decide (u = w.length))
    (hgBit : ∀ j < w.length,
      satSigmaB0 (updateEnv (updateEnv ρ vLen w.length) vBit j) σ gBitForm =
        OracleCircuit.lookup w j) :
    let G : SigmaB0StrDef := { lenTerm := .var vLen, bitVar := vBit, bitForm := gBitForm }
    satSigmaB0 ρ σ (.bEx vLen (.add bTerm .one) (.and gLenForm (bodyForm.substStr Z G))) =
      satSigmaB0 (updateEnv ρ vLen w.length) (updateEnv σ Z w) bodyForm := by
  intro G
  dsimp only [satSigmaB0]
  apply Bool.eq_iff_iff.mpr
  simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, satSigmaB0_substStr]
  have hG : G.eval (updateEnv ρ vLen w.length) σ = w := by
    apply word_ext_lookup_eq
    · rw [SigmaB0StrDef.eval_length]
      dsimp only [G, NumTerm.eval, NumTerm.evalLen, updateEnv]
      simp
    · intro j hj
      rw [SigmaB0StrDef.eval_lookup]
      have hlenG : G.lenTerm.eval (updateEnv ρ vLen w.length) σ = w.length := by
        dsimp only [G, NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
      have hj' : j < w.length := by
        rw [SigmaB0StrDef.eval_length, hlenG] at hj; exact hj
      rw [hlenG, decide_eq_true hj', Bool.true_and, hgBit j hj']
  constructor
  · rintro ⟨u, _, hu, hbody⟩
    rw [hgLen u, decide_eq_true_eq] at hu
    subst hu
    rwa [hG] at hbody
  · intro hbody
    refine ⟨w.length, ?_, ?_, ?_⟩
    · change w.length ≤ bTerm.eval ρ σ at hwLen
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hwLen ⊢; omega
    · rw [hgLen w.length, decide_eq_true_eq]
    · rwa [hG]

mutual
/-- Exact correctness of `compileNum0 v n` for any `v > n.maxVar`. -/
theorem satSigmaB0_compileNum0 :
    ∀ (n : SymNum0) (v : Nat), n.maxVar < v → ∀ (ρ : Nat → Nat) (σ : Nat → Word) (k : Nat),
      satSigmaB0 (updateEnv ρ v k) σ (compileNum0 v n) = decide (k = evalSymNum0 ρ σ n)
  | .term t, v, hv, ρ, σ, k => by
      dsimp only [SymNum0.maxVar] at hv
      dsimp only [compileNum0, evalSymNum0, satSigmaB0, NumTerm.eval]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq, NumTerm.evalLen, updateEnv_same]
      rw [numTerm_evalLen_congr t (updateEnv ρ v k) ρ (fun X => (σ X).length)
        fun y hy => updateEnv_ne _ _ (by omega)]
      exact decide_eq_true_iff.symm
  | .ite c a b, v, hv, ρ, σ, k => by
      dsimp only [SymNum0.maxVar] at hv
      have hvc : c.maxVar < v := by omega
      have hva : a.maxVar < v := by omega
      have hvb : b.maxVar < v := by omega
      have hc : satSigmaB0 (updateEnv ρ v k) σ (compileBool0 c) = evalSymBool0 ρ σ c := by
        rw [satSigmaB0_compileBool0 c (updateEnv ρ v k) σ]
        exact evalSymBool0_congr_above c _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      dsimp only [compileNum0, evalSymNum0, satSigmaB0]
      rw [hc, satSigmaB0_compileNum0 a v hva ρ σ k, satSigmaB0_compileNum0 b v hvb ρ σ k]
      by_cases hb : evalSymBool0 ρ σ c = true <;> simp [hb]
  | .letNum x n body, v, hv, ρ, σ, k => by
      dsimp only [SymNum0.maxVar] at hv
      set v' := max v (max x (max n.maxVar body.maxVar)) + 1
      have hvn : n.maxVar < v := by omega
      have hvn' : n.maxVar < v' := by dsimp only [v']; omega
      have hvb : body.maxVar < v := by omega
      have hvx : v ≠ x := by omega
      have hvv' : v ≠ v' := by dsimp only [v']; omega
      have hn_eq : evalSymNum0 (updateEnv ρ v k) σ n = evalSymNum0 ρ σ n :=
        evalSymNum0_congr_above n _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      have hval : evalSymNum0 ρ σ n ≤ n.maxNum.eval (updateEnv ρ v k) σ := by
        have h1 := evalSymNum0_le_maxNum n ρ σ
        have hm := symNum0_maxNum_maxVar_le n
        rw [numTerm_eval_congr_num n.maxNum (updateEnv ρ v k) ρ σ fun y hy =>
          updateEnv_ne _ _ (by omega)]
        exact h1
      dsimp only [compileNum0]
      rw [compile_letNum_eval x v' n.maxNum (compileNum0 v' n) (compileNum0 v body)
        (evalSymNum0 ρ σ n) (updateEnv ρ v k) σ hval (fun u => by
          rw [satSigmaB0_compileNum0 n v' hvn' (updateEnv ρ v k) σ u, hn_eq])]
      have hswap : updateEnv (updateEnv (updateEnv ρ v k) v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n) =
          updateEnv (updateEnv (updateEnv ρ v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n)) v k := by
        funext y
        have hxv' : x ≠ v' := by dsimp only [v']; omega
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv, hvx.symm, hxv']
        · by_cases hyv' : y = v'
          · subst hyv'; simp [updateEnv, hyx, hvv'.symm]
          · simp [updateEnv, hyx, hyv']
      rw [hswap, satSigmaB0_compileNum0 body v hvb]
      congr 1
      refine congrArg (k = ·) ?_
      dsimp only [evalSymNum0]
      refine evalSymNum0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · have hyv' : y ≠ v' := by dsimp only [v']; omega
        simp [updateEnv, hyx, hyv']
  | .letMin x t cond body, v, hv, ρ, σ, k => by
      dsimp only [SymNum0.maxVar] at hv
      set m := max v (max x (max t.maxVar (max cond.maxVar body.maxVar))) + 1
      have hmx : m ≠ x := by dsimp only [m]; omega
      have hvb : body.maxVar < v := by omega
      have hvx : v ≠ x := by omega
      dsimp only [compileNum0, evalSymNum0]
      rw [satSigmaB0_letMinForm0 x m t (compileBool0 cond) (compileNum0 v body)
        (updateEnv ρ v k) σ hmx (fun ρ₀ u w => by
          rw [satSigmaB0_compileBool0 cond, satSigmaB0_compileBool0 cond]
          refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
          have hym : y ≠ m := by dsimp only [m]; omega
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp [updateEnv, hyx, hym])]
      have htEq : t.eval (updateEnv ρ v k) σ = t.eval ρ σ :=
        numTerm_eval_congr_num t _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      have hcondEq : (fun u => satSigmaB0 (updateEnv (updateEnv ρ v k) x u) σ (compileBool0 cond)) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ cond) := by
        funext u
        rw [satSigmaB0_compileBool0 cond]
        refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · have hyv : y ≠ v := by omega
          simp [updateEnv, hyx, hyv]
      rw [htEq, hcondEq, SecondOrderPSpaceExpArith.updateEnv_comm ρ k _ hvx,
        satSigmaB0_compileNum0 body v hvb]
      rfl
  | .letStr Z g body, v, hv, ρ, σ, k => by
      dsimp only [SymNum0.maxVar] at hv
      set vLen := max v (max g.maxVar body.maxVar) + 1
      set vBit := vLen + 1
      have hgv : g.maxVar < v := by omega
      have hgl : g.maxVar < vLen := by dsimp only [vLen]; omega
      have hgb : g.maxVar < vBit := by dsimp only [vBit, vLen]; omega
      have hne : vLen ≠ vBit := by dsimp only [vBit]; omega
      have hvb : body.maxVar < v := by omega
      have hvv : v ≠ vLen := by dsimp only [vLen]; omega
      have hg_eq : evalSymStr0 (updateEnv ρ v k) σ g = evalSymStr0 ρ σ g :=
        evalSymStr0_congr_above g _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      have hwLen : (evalSymStr0 ρ σ g).length ≤ g.maxLen.eval (updateEnv ρ v k) σ := by
        have h1 := evalSymStr0_len_le_maxLen g ρ σ
        have hm := symStr0_maxLen_maxVar_le g
        rw [numTerm_eval_congr_num g.maxLen (updateEnv ρ v k) ρ σ fun y hy =>
          updateEnv_ne _ _ (by omega)]
        exact h1
      dsimp only [compileNum0, evalSymNum0]
      rw [compile_letStr_eval Z vLen vBit g.maxLen (compileStr0 vLen vBit g).1
        (compileStr0 vLen vBit g).2 (compileNum0 v body) (evalSymStr0 ρ σ g)
        (updateEnv ρ v k) σ hwLen
        (fun u => by
          rw [(satSigmaB0_compileStr0 g vLen vBit hgl hgb hne (updateEnv ρ v k) σ u 0).1, hg_eq])
        (fun j hj => by
          have hbit := (satSigmaB0_compileStr0 g vLen vBit hgl hgb hne
            (updateEnv (updateEnv ρ v k) vLen (evalSymStr0 ρ σ g).length) σ 0 j).2
          have hg2 : evalSymStr0 (updateEnv (updateEnv ρ v k) vLen (evalSymStr0 ρ σ g).length) σ g =
              evalSymStr0 ρ σ g := by
            refine evalSymStr0_congr_above g _ ρ σ fun y hy => ?_
            have hyv : y ≠ v := by omega
            have hyvL : y ≠ vLen := by dsimp only [vLen]; omega
            simp [updateEnv, hyv, hyvL]
          rw [hbit, hg2]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
          by_cases hlk : OracleCircuit.lookup (evalSymStr0 ρ σ g) j = true
          · exact iff_of_true ⟨hj, hlk⟩ hlk
          · exact iff_of_false (fun h => hlk h.2) hlk)]
      rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k _ hvv,
        satSigmaB0_compileNum0 body v hvb]
      congr 1; congr 1
      refine evalSymNum0_congr_above body _ _ _ fun y hy =>
        updateEnv_ne _ _ (by dsimp only [vLen]; omega)

/-- Exact correctness of `compileStr0 lVar bVar g` for `g.maxVar < lVar`, `g.maxVar < bVar`,
`lVar ≠ bVar`. -/
theorem satSigmaB0_compileStr0 :
    ∀ (g : SymStr0) (lVar bVar : Nat), g.maxVar < lVar → g.maxVar < bVar →
      lVar ≠ bVar → ∀ (ρ : Nat → Nat) (σ : Nat → Word) (k j : Nat),
      satSigmaB0 (updateEnv ρ lVar k) σ (compileStr0 lVar bVar g).1 =
        decide (k = (evalSymStr0 ρ σ g).length) ∧
      satSigmaB0 (updateEnv ρ bVar j) σ (compileStr0 lVar bVar g).2 =
        decide (j < (evalSymStr0 ρ σ g).length ∧
          OracleCircuit.lookup (evalSymStr0 ρ σ g) j = true)
  | .ofDef F, lVar, bVar, hl, hb, _, ρ, σ, k, j => by
      dsimp only [SymStr0.maxVar, SigmaB0StrDef.maxVar] at hl hb
      dsimp only [compileStr0, evalSymStr0, satSigmaB0]
      constructor
      · apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same,
          SigmaB0StrDef.eval_length]
        rw [numTerm_evalLen_congr F.lenTerm (updateEnv ρ lVar k) ρ (fun X => (σ X).length)
          fun y hy => updateEnv_ne _ _ (by omega)]
      · have hlen : F.lenTerm.eval (updateEnv ρ bVar j) σ = F.lenTerm.eval ρ σ :=
          numTerm_eval_congr_num F.lenTerm (updateEnv ρ bVar j) ρ σ fun y hy =>
            updateEnv_ne _ _ (by omega)
        have hbit : satSigmaB0 (updateEnv (updateEnv ρ bVar j) F.bitVar j) σ F.bitForm =
            satSigmaB0 (updateEnv ρ F.bitVar j) σ F.bitForm := by
          refine satSigmaB0_congr_env σ F.bitForm _ _ fun y hy => ?_
          by_cases hyb : y = F.bitVar
          · subst hyb; simp [updateEnv]
          · have hyv : y ≠ bVar := by omega
            simp [updateEnv, hyb, hyv]
        change (decide (NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar) <
              NumTerm.eval (updateEnv ρ bVar j) σ F.lenTerm) &&
            satSigmaB0 (updateEnv ρ bVar j) σ (F.bitForm.substNum F.bitVar (.var bVar))) =
          decide (j < (F.eval ρ σ).length ∧ OracleCircuit.lookup (F.eval ρ σ) j = true)
        rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_lookup, satSigmaB0_substNum]
        have hltEq : (j < F.lenTerm.eval (updateEnv ρ bVar j) σ) ↔ (j < F.lenTerm.eval ρ σ) := by
          rw [hlen]
        have hbvEq : NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar) = j := by
          dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
        have hlhs : NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar) <
            NumTerm.eval (updateEnv ρ bVar j) σ F.lenTerm ↔ j < F.lenTerm.eval ρ σ := by
          rw [hbvEq, hlen]
        have hbfEq : satSigmaB0 (updateEnv (updateEnv ρ bVar j) F.bitVar
            (NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar))) σ F.bitForm =
            satSigmaB0 (updateEnv ρ F.bitVar j) σ F.bitForm := by
          rw [hbvEq, hbit]
        rw [hbfEq]
        by_cases hj : j < F.lenTerm.eval ρ σ
        · have h1 : NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar) <
              NumTerm.eval (updateEnv ρ bVar j) σ F.lenTerm := hlhs.mpr hj
          simp [hj, h1]
        · have h1 : ¬ (NumTerm.eval (updateEnv ρ bVar j) σ (.var bVar) <
              NumTerm.eval (updateEnv ρ bVar j) σ F.lenTerm) := fun hc => hj (hlhs.mp hc)
          simp [hj, h1]
  | .ite c a b, lVar, bVar, hl, hb, hne, ρ, σ, k, j => by
      dsimp only [SymStr0.maxVar] at hl hb
      have hc1 : satSigmaB0 (updateEnv ρ lVar k) σ (compileBool0 c) = evalSymBool0 ρ σ c := by
        rw [satSigmaB0_compileBool0 c]
        exact evalSymBool0_congr_above c _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      have hc2 : satSigmaB0 (updateEnv ρ bVar j) σ (compileBool0 c) = evalSymBool0 ρ σ c := by
        rw [satSigmaB0_compileBool0 c]
        exact evalSymBool0_congr_above c _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
      have iha := satSigmaB0_compileStr0 a lVar bVar (by omega) (by omega) hne ρ σ k j
      have ihb := satSigmaB0_compileStr0 b lVar bVar (by omega) (by omega) hne ρ σ k j
      dsimp only [compileStr0, evalSymStr0, satSigmaB0]
      constructor
      · rw [hc1, iha.1, ihb.1]; by_cases hb1 : evalSymBool0 ρ σ c = true <;> simp [hb1]
      · rw [hc2, iha.2, ihb.2]; by_cases hb2 : evalSymBool0 ρ σ c = true <;> simp [hb2]
  | .letNum x n body, lVar, bVar, hl, hb, hne, ρ, σ, k, j => by
      dsimp only [SymStr0.maxVar] at hl hb
      set v' := max (max lVar bVar) (max x (max n.maxVar body.maxVar)) + 1
      have hn_l : n.maxVar < lVar := by omega
      have hn_b : n.maxVar < bVar := by omega
      have hn' : n.maxVar < v' := by dsimp only [v']; omega
      have hbl : body.maxVar < lVar := by omega
      have hbb : body.maxVar < bVar := by omega
      have hlx : lVar ≠ x := by omega
      have hbx : bVar ≠ x := by omega
      have hlv : lVar ≠ v' := by dsimp only [v']; omega
      have hbv : bVar ≠ v' := by dsimp only [v']; omega
      have hm := symNum0_maxNum_maxVar_le n
      dsimp only [compileStr0, evalSymStr0]
      constructor
      · have hval : evalSymNum0 ρ σ n ≤ n.maxNum.eval (updateEnv ρ lVar k) σ := by
          rw [numTerm_eval_congr_num n.maxNum (updateEnv ρ lVar k) ρ σ fun y hy =>
            updateEnv_ne _ _ (by omega)]
          exact evalSymNum0_le_maxNum n ρ σ
        rw [compile_letNum_eval x v' n.maxNum (compileNum0 v' n) (compileStr0 lVar bVar body).1
          (evalSymNum0 ρ σ n) (updateEnv ρ lVar k) σ hval (fun u => by
            rw [satSigmaB0_compileNum0 n v' hn' (updateEnv ρ lVar k) σ u,
              evalSymNum0_congr_above n _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)])]
        have hswap : updateEnv (updateEnv (updateEnv ρ lVar k) v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n) =
            updateEnv (updateEnv (updateEnv ρ v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n)) lVar k := by
          funext y
          have hxv' : x ≠ v' := by dsimp only [v']; omega
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv, hlx.symm, hxv']
          · by_cases hyv : y = v'
            · subst hyv; simp [updateEnv, hyx, hlv.symm]
            · simp [updateEnv, hyx, hyv]
        rw [hswap, (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ σ k j).1]
        congr 1; congr 1
        refine congrArg List.length (evalSymStr0_congr_above body _ _ σ fun y hy => ?_)
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv]
        · have hyv : y ≠ v' := by dsimp only [v']; omega
          simp [updateEnv, hyx, hyv]
      · have hval : evalSymNum0 ρ σ n ≤ n.maxNum.eval (updateEnv ρ bVar j) σ := by
          rw [numTerm_eval_congr_num n.maxNum (updateEnv ρ bVar j) ρ σ fun y hy =>
            updateEnv_ne _ _ (by omega)]
          exact evalSymNum0_le_maxNum n ρ σ
        rw [compile_letNum_eval x v' n.maxNum (compileNum0 v' n) (compileStr0 lVar bVar body).2
          (evalSymNum0 ρ σ n) (updateEnv ρ bVar j) σ hval (fun u => by
            rw [satSigmaB0_compileNum0 n v' hn' (updateEnv ρ bVar j) σ u,
              evalSymNum0_congr_above n _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)])]
        have hswap : updateEnv (updateEnv (updateEnv ρ bVar j) v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n) =
            updateEnv (updateEnv (updateEnv ρ v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n)) bVar j := by
          funext y
          have hxv' : x ≠ v' := by dsimp only [v']; omega
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv, hbx.symm, hxv']
          · by_cases hyv : y = v'
            · subst hyv; simp [updateEnv, hyx, hbv.symm]
            · simp [updateEnv, hyx, hyv]
        rw [hswap, (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ σ k j).2]
        have hstr : evalSymStr0 (updateEnv (updateEnv ρ v' (evalSymNum0 ρ σ n)) x (evalSymNum0 ρ σ n)) σ body =
            evalSymStr0 (updateEnv ρ x (evalSymNum0 ρ σ n)) σ body := by
          refine evalSymStr0_congr_above body _ _ σ fun y hy => ?_
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hyv : y ≠ v' := by dsimp only [v']; omega
            simp [updateEnv, hyx, hyv]
        exact congrArg (fun w : Word => decide (j < w.length ∧ OracleCircuit.lookup w j = true)) hstr
  | .letMin x t cond body, lVar, bVar, hl, hb, hne, ρ, σ, k, j => by
      dsimp only [SymStr0.maxVar] at hl hb
      set m := max (max lVar bVar) (max x (max t.maxVar (max cond.maxVar body.maxVar))) + 1
      have hmx : m ≠ x := by dsimp only [m]; omega
      have hbl : body.maxVar < lVar := by omega
      have hbb : body.maxVar < bVar := by omega
      have hlx : lVar ≠ x := by omega
      have hbx : bVar ≠ x := by omega
      dsimp only [compileStr0, evalSymStr0]
      constructor
      · rw [satSigmaB0_letMinForm0 x m t (compileBool0 cond) (compileStr0 lVar bVar body).1
          (updateEnv ρ lVar k) σ hmx (fun ρ₀ u w => by
            rw [satSigmaB0_compileBool0 cond, satSigmaB0_compileBool0 cond]
            refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
            have hym : y ≠ m := by dsimp only [m]; omega
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp [updateEnv, hyx, hym])]
        have htEq : t.eval (updateEnv ρ lVar k) σ = t.eval ρ σ :=
          numTerm_eval_congr_num t _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
        have hcondEq : (fun u => satSigmaB0 (updateEnv (updateEnv ρ lVar k) x u) σ (compileBool0 cond)) =
            (fun u => evalSymBool0 (updateEnv ρ x u) σ cond) := by
          funext u
          rw [satSigmaB0_compileBool0 cond]
          refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hyl : y ≠ lVar := by omega
            simp [updateEnv, hyx, hyl]
        rw [htEq, hcondEq, SecondOrderPSpaceExpArith.updateEnv_comm ρ k _ hlx]
        exact (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ σ k j).1
      · rw [satSigmaB0_letMinForm0 x m t (compileBool0 cond) (compileStr0 lVar bVar body).2
          (updateEnv ρ bVar j) σ hmx (fun ρ₀ u w => by
            rw [satSigmaB0_compileBool0 cond, satSigmaB0_compileBool0 cond]
            refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
            have hym : y ≠ m := by dsimp only [m]; omega
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp [updateEnv, hyx, hym])]
        have htEq : t.eval (updateEnv ρ bVar j) σ = t.eval ρ σ :=
          numTerm_eval_congr_num t _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
        have hcondEq : (fun u => satSigmaB0 (updateEnv (updateEnv ρ bVar j) x u) σ (compileBool0 cond)) =
            (fun u => evalSymBool0 (updateEnv ρ x u) σ cond) := by
          funext u
          rw [satSigmaB0_compileBool0 cond]
          refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hyb : y ≠ bVar := by omega
            simp [updateEnv, hyx, hyb]
        rw [htEq, hcondEq, SecondOrderPSpaceExpArith.updateEnv_comm ρ j _ hbx]
        exact (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ σ k j).2
  | .letStr Z g body, lVar, bVar, hl, hb, hne, ρ, σ, k, j => by
      dsimp only [SymStr0.maxVar] at hl hb
      set vLen := max (max lVar bVar) (max g.maxVar body.maxVar) + 1
      set vBit := vLen + 1
      have hgl : g.maxVar < vLen := by dsimp only [vLen]; omega
      have hgb : g.maxVar < vBit := by dsimp only [vBit, vLen]; omega
      have hne' : vLen ≠ vBit := by dsimp only [vBit]; omega
      have hbl : body.maxVar < lVar := by omega
      have hbb : body.maxVar < bVar := by omega
      have hlv : lVar ≠ vLen := by dsimp only [vLen]; omega
      have hbv : bVar ≠ vLen := by dsimp only [vLen]; omega
      have hm := symStr0_maxLen_maxVar_le g
      dsimp only [compileStr0, evalSymStr0]
      constructor
      · have hg_eq : evalSymStr0 (updateEnv ρ lVar k) σ g = evalSymStr0 ρ σ g :=
          evalSymStr0_congr_above g _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
        have hwLen : (evalSymStr0 ρ σ g).length ≤ g.maxLen.eval (updateEnv ρ lVar k) σ := by
          rw [numTerm_eval_congr_num g.maxLen (updateEnv ρ lVar k) ρ σ fun y hy =>
            updateEnv_ne _ _ (by omega)]
          exact evalSymStr0_len_le_maxLen g ρ σ
        rw [compile_letStr_eval Z vLen vBit g.maxLen (compileStr0 vLen vBit g).1
          (compileStr0 vLen vBit g).2 (compileStr0 lVar bVar body).1 (evalSymStr0 ρ σ g)
          (updateEnv ρ lVar k) σ hwLen
          (fun u => by
            rw [(satSigmaB0_compileStr0 g vLen vBit hgl hgb hne' (updateEnv ρ lVar k) σ u 0).1, hg_eq])
          (fun m hm' => by
            have hbit := (satSigmaB0_compileStr0 g vLen vBit hgl hgb hne'
              (updateEnv (updateEnv ρ lVar k) vLen (evalSymStr0 ρ σ g).length) σ 0 m).2
            have hg2 : evalSymStr0 (updateEnv (updateEnv ρ lVar k) vLen (evalSymStr0 ρ σ g).length) σ g =
                evalSymStr0 ρ σ g := by
              refine evalSymStr0_congr_above g _ ρ σ fun y hy => ?_
              have hyl : y ≠ lVar := by omega
              have hyv : y ≠ vLen := by dsimp only [vLen]; omega
              simp [updateEnv, hyl, hyv]
            rw [hbit, hg2]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
            by_cases hlk : OracleCircuit.lookup (evalSymStr0 ρ σ g) m = true
            · exact iff_of_true ⟨hm', hlk⟩ hlk
            · exact iff_of_false (fun h => hlk h.2) hlk)]
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k _ hlv,
          (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ _ k j).1]
        congr 1; congr 1
        refine congrArg List.length (evalSymStr0_congr_above body _ _ _ fun y hy => ?_)
        exact updateEnv_ne _ _ (by dsimp only [vLen]; omega)
      · have hg_eq : evalSymStr0 (updateEnv ρ bVar j) σ g = evalSymStr0 ρ σ g :=
          evalSymStr0_congr_above g _ ρ σ fun y hy => updateEnv_ne _ _ (by omega)
        have hwLen : (evalSymStr0 ρ σ g).length ≤ g.maxLen.eval (updateEnv ρ bVar j) σ := by
          rw [numTerm_eval_congr_num g.maxLen (updateEnv ρ bVar j) ρ σ fun y hy =>
            updateEnv_ne _ _ (by omega)]
          exact evalSymStr0_len_le_maxLen g ρ σ
        rw [compile_letStr_eval Z vLen vBit g.maxLen (compileStr0 vLen vBit g).1
          (compileStr0 vLen vBit g).2 (compileStr0 lVar bVar body).2 (evalSymStr0 ρ σ g)
          (updateEnv ρ bVar j) σ hwLen
          (fun u => by
            rw [(satSigmaB0_compileStr0 g vLen vBit hgl hgb hne' (updateEnv ρ bVar j) σ u 0).1, hg_eq])
          (fun m hm' => by
            have hbit := (satSigmaB0_compileStr0 g vLen vBit hgl hgb hne'
              (updateEnv (updateEnv ρ bVar j) vLen (evalSymStr0 ρ σ g).length) σ 0 m).2
            have hg2 : evalSymStr0 (updateEnv (updateEnv ρ bVar j) vLen (evalSymStr0 ρ σ g).length) σ g =
                evalSymStr0 ρ σ g := by
              refine evalSymStr0_congr_above g _ ρ σ fun y hy => ?_
              have hyb : y ≠ bVar := by omega
              have hyv : y ≠ vLen := by dsimp only [vLen]; omega
              simp [updateEnv, hyb, hyv]
            rw [hbit, hg2]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
            by_cases hlk : OracleCircuit.lookup (evalSymStr0 ρ σ g) m = true
            · exact iff_of_true ⟨hm', hlk⟩ hlk
            · exact iff_of_false (fun h => hlk h.2) hlk)]
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ j _ hbv,
          (satSigmaB0_compileStr0 body lVar bVar hbl hbb hne _ _ k j).2]
        have hstr : evalSymStr0 (updateEnv ρ vLen (evalSymStr0 ρ σ g).length) (updateEnv σ Z (evalSymStr0 ρ σ g)) body =
            evalSymStr0 ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) body :=
          evalSymStr0_congr_above body _ _ _ fun y hy =>
            updateEnv_ne _ _ (by dsimp only [vLen]; omega)
        exact congrArg (fun w : Word => decide (j < w.length ∧ OracleCircuit.lookup w j = true)) hstr

/-- Exact correctness of `compileBool0`. -/
theorem satSigmaB0_compileBool0 :
    ∀ (b : SymBool0) (ρ : Nat → Nat) (σ : Nat → Word),
      satSigmaB0 ρ σ (compileBool0 b) = evalSymBool0 ρ σ b
  | .form _, _, _ => rfl
  | .not a, ρ, σ => congrArg (!·) (satSigmaB0_compileBool0 a ρ σ)
  | .and a b, ρ, σ => by
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      rw [satSigmaB0_compileBool0 a ρ σ, satSigmaB0_compileBool0 b ρ σ]
  | .or a b, ρ, σ => by
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      rw [satSigmaB0_compileBool0 a ρ σ, satSigmaB0_compileBool0 b ρ σ]
  | .bAll x bd body, ρ, σ => by
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      congr 1; funext k
      exact satSigmaB0_compileBool0 body (updateEnv ρ x k) σ
  | .bEx x bd body, ρ, σ => by
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      congr 1; funext k
      exact satSigmaB0_compileBool0 body (updateEnv ρ x k) σ
  | .ltNum a b, ρ, σ => by
      let va := max a.maxVar b.maxVar + 1
      let vb := va + 1
      have hva_a : a.maxVar < va := by dsimp only [va]; omega
      have hvb_b : b.maxVar < vb := by dsimp only [vb, va]; omega
      have hne : va ≠ vb := by dsimp only [vb]; omega
      have hma := evalSymNum0_le_maxNum a ρ σ
      have hmb := evalSymNum0_le_maxNum b ρ σ
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hma hmb
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, _, w, _, hu, hw, hlt⟩
        change satSigmaB0 (updateEnv (updateEnv ρ va u) vb w) σ (compileNum0 va a) = true at hu
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ u w hne,
          satSigmaB0_compileNum0 a va hva_a _ σ u, decide_eq_true_eq,
          evalSymNum0_congr_above a _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [vb, va]; omega)] at hu
        change satSigmaB0 (updateEnv (updateEnv ρ va u) vb w) σ (compileNum0 vb b) = true at hw
        rw [satSigmaB0_compileNum0 b vb hvb_b (updateEnv ρ va u) σ w, decide_eq_true_eq,
          evalSymNum0_congr_above b _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [va]; omega)] at hw
        subst hu; subst hw
        dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at hlt
        dsimp only [va, vb] at hne
        simp only [hne, ↓reduceIte] at hlt
        exact hlt
      · intro hlt
        refine ⟨evalSymNum0 ρ σ a, Nat.lt_succ_of_le hma, evalSymNum0 ρ σ b, ?_, ?_, ?_, ?_⟩
        · have hm := symNum0_maxNum_maxVar_le b
          have hmbEq := numTerm_eval_congr_num b.maxNum
            (updateEnv ρ va (evalSymNum0 ρ σ a)) ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [va]; omega)
          change evalSymNum0 ρ σ b < b.maxNum.eval (updateEnv ρ va (evalSymNum0 ρ σ a)) σ + 1
          rw [hmbEq]
          exact Nat.lt_succ_of_le hmb
        · change satSigmaB0 (updateEnv (updateEnv ρ va (evalSymNum0 ρ σ a)) vb (evalSymNum0 ρ σ b)) σ
            (compileNum0 va a) = true
          rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ (evalSymNum0 ρ σ a) (evalSymNum0 ρ σ b) hne,
            satSigmaB0_compileNum0 a va hva_a _ σ _, decide_eq_true_eq,
            evalSymNum0_congr_above a _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [vb, va]; omega)]
        · change satSigmaB0 (updateEnv (updateEnv ρ va (evalSymNum0 ρ σ a)) vb (evalSymNum0 ρ σ b)) σ
            (compileNum0 vb b) = true
          rw [satSigmaB0_compileNum0 b vb hvb_b _ σ _, decide_eq_true_eq,
            evalSymNum0_congr_above b _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [va]; omega)]
        · dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
          dsimp only [va, vb] at hne
          simp only [hne, ↓reduceIte]; exact hlt
  | .lenEq g t, ρ, σ => by
      set vLen := max g.maxVar t.maxVar + 1
      set vBit := vLen + 1
      have hgl : g.maxVar < vLen := by dsimp only [vLen]; omega
      have hgb : g.maxVar < vBit := by dsimp only [vBit, vLen]; omega
      have hne : vLen ≠ vBit := by dsimp only [vBit]; omega
      have hmg := evalSymStr0_len_le_maxLen g ρ σ
      dsimp only [NumTerm.eval, NumTerm.evalLen] at hmg
      dsimp only [compileBool0, evalSymBool0, satSigmaB0]
      apply Bool.eq_iff_iff.mpr
      simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨u, _, hu, hle⟩
        rw [(satSigmaB0_compileStr0 g vLen vBit hgl hgb hne ρ σ u 0).1, decide_eq_true_eq] at hu
        subst hu
        have ht : t.eval (updateEnv ρ vLen (evalSymStr0 ρ σ g).length) σ = t.eval ρ σ :=
          numTerm_eval_congr_num t _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [vLen]; omega)
        dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at hle ht ⊢
        simp only [↓reduceIte] at hle
        rwa [ht] at hle
      · intro hle
        refine ⟨(evalSymStr0 ρ σ g).length, by dsimp only [NumTerm.eval, NumTerm.evalLen]; omega,
          ?_, ?_⟩
        · rw [(satSigmaB0_compileStr0 g vLen vBit hgl hgb hne ρ σ _ 0).1, decide_eq_true_eq]
        · have ht : t.eval (updateEnv ρ vLen (evalSymStr0 ρ σ g).length) σ = t.eval ρ σ :=
            numTerm_eval_congr_num t _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [vLen]; omega)
          dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at ht ⊢
          simp only [↓reduceIte]; rw [ht]; exact hle
  | .letNum x n body, ρ, σ => by
      set v' := max x (max n.maxVar body.maxVar) + 1
      have hn' : n.maxVar < v' := by dsimp only [v']; omega
      dsimp only [compileBool0, evalSymBool0]
      rw [compile_letNum_eval x v' n.maxNum (compileNum0 v' n) (compileBool0 body)
        (evalSymNum0 ρ σ n) ρ σ (evalSymNum0_le_maxNum n ρ σ) (fun u =>
          satSigmaB0_compileNum0 n v' hn' ρ σ u),
        satSigmaB0_compileBool0 body]
      refine evalSymBool0_congr_above body _ _ σ fun y hy => ?_
      by_cases hyx : y = x
      · subst hyx; simp [updateEnv]
      · have hyv : y ≠ v' := by dsimp only [v']; omega
        simp [updateEnv, hyx, hyv]
  | .letMin x t cond body, ρ, σ => by
      set m := max x (max t.maxVar (max cond.maxVar body.maxVar)) + 1
      have hmx : m ≠ x := by dsimp only [m]; omega
      dsimp only [compileBool0, evalSymBool0]
      rw [satSigmaB0_letMinForm0 x m t (compileBool0 cond) (compileBool0 body) ρ σ hmx
        (fun ρ₀ u w => by
          rw [satSigmaB0_compileBool0 cond, satSigmaB0_compileBool0 cond]
          refine evalSymBool0_congr_above cond _ _ σ fun y hy => ?_
          have hym : y ≠ m := by dsimp only [m]; omega
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp [updateEnv, hyx, hym])]
      have hcondEq : (fun u => satSigmaB0 (updateEnv ρ x u) σ (compileBool0 cond)) =
          (fun u => evalSymBool0 (updateEnv ρ x u) σ cond) := by
        funext u; exact satSigmaB0_compileBool0 cond _ σ
      rw [hcondEq, satSigmaB0_compileBool0 body]
  | .letStr Z g body, ρ, σ => by
      set vLen := max g.maxVar body.maxVar + 1
      set vBit := vLen + 1
      have hgl : g.maxVar < vLen := by dsimp only [vLen]; omega
      have hgb : g.maxVar < vBit := by dsimp only [vBit, vLen]; omega
      have hne : vLen ≠ vBit := by dsimp only [vBit]; omega
      dsimp only [compileBool0, evalSymBool0]
      rw [compile_letStr_eval Z vLen vBit g.maxLen (compileStr0 vLen vBit g).1
        (compileStr0 vLen vBit g).2 (compileBool0 body) (evalSymStr0 ρ σ g) ρ σ
        (evalSymStr0_len_le_maxLen g ρ σ)
        (fun u => (satSigmaB0_compileStr0 g vLen vBit hgl hgb hne ρ σ u 0).1)
        (fun j hj => by
          have hbit := (satSigmaB0_compileStr0 g vLen vBit hgl hgb hne
            (updateEnv ρ vLen (evalSymStr0 ρ σ g).length) σ 0 j).2
          have hg2 : evalSymStr0 (updateEnv ρ vLen (evalSymStr0 ρ σ g).length) σ g =
              evalSymStr0 ρ σ g :=
            evalSymStr0_congr_above g _ ρ σ fun y hy => updateEnv_ne _ _ (by dsimp only [vLen]; omega)
          rw [hbit, hg2]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_iff]
          by_cases hlk : OracleCircuit.lookup (evalSymStr0 ρ σ g) j = true
          · exact iff_of_true ⟨hj, hlk⟩ hlk
          · exact iff_of_false (fun h => hlk h.2) hlk),
        satSigmaB0_compileBool0 body]
      refine evalSymBool0_congr_above body _ _ _ fun y hy =>
        updateEnv_ne _ _ (by dsimp only [vLen]; omega)
end

/-! ### 2.2: `V⁰` Sequent Witnessing (`HVal0`, `checkH0`) & `V⁰ ⊊ V¹` -/

mutual
/-- Capture-free renaming of numeric variable `x` to a fresh variable `xNew` (`maxVar < xNew`)
inside `SymNum0`. -/
def SymNum0.renameVar0 (x xNew : Nat) : SymNum0 → SymNum0
  | .term t => .term (t.substNum x (.var xNew))
  | .ite c a b => .ite (c.renameVar0 x xNew) (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .letNum y n body =>
      .letNum y (n.renameVar0 x xNew) (if y = x then body else body.renameVar0 x xNew)
  | .letMin y t cond body =>
      .letMin y (t.substNum x (.var xNew))
        (if y = x then cond else cond.renameVar0 x xNew)
        (if y = x then body else body.renameVar0 x xNew)
  | .letStr Z g body => .letStr Z (g.renameVar0 x xNew) (body.renameVar0 x xNew)

/-- Capture-free renaming of numeric variable `x` to a fresh variable `xNew` inside `SymStr0`. -/
def SymStr0.renameVar0 (x xNew : Nat) : SymStr0 → SymStr0
  | .ofDef F =>
      let b' := if F.bitVar = x then F.bitForm else F.bitForm.substNum x (.var xNew)
      .ofDef { lenTerm := F.lenTerm.substNum x (.var xNew), bitVar := F.bitVar, bitForm := b' }
  | .ite c a b => .ite (c.renameVar0 x xNew) (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .letNum y n body =>
      .letNum y (n.renameVar0 x xNew) (if y = x then body else body.renameVar0 x xNew)
  | .letMin y t cond body =>
      .letMin y (t.substNum x (.var xNew))
        (if y = x then cond else cond.renameVar0 x xNew)
        (if y = x then body else body.renameVar0 x xNew)
  | .letStr Z g body => .letStr Z (g.renameVar0 x xNew) (body.renameVar0 x xNew)

/-- Capture-free renaming of numeric variable `x` to a fresh variable `xNew` inside `SymBool0`. -/
def SymBool0.renameVar0 (x xNew : Nat) : SymBool0 → SymBool0
  | .form φ => .form (φ.substNum x (.var xNew))
  | .not a => .not (a.renameVar0 x xNew)
  | .and a b => .and (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .or a b => .or (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .bAll y b body =>
      .bAll y (b.substNum x (.var xNew)) (if y = x then body else body.renameVar0 x xNew)
  | .bEx y b body =>
      .bEx y (b.substNum x (.var xNew)) (if y = x then body else body.renameVar0 x xNew)
  | .ltNum a b => .ltNum (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .lenEq g t => .lenEq (g.renameVar0 x xNew) (t.substNum x (.var xNew))
  | .letNum y n body =>
      .letNum y (n.renameVar0 x xNew) (if y = x then body else body.renameVar0 x xNew)
  | .letMin y t cond body =>
      .letMin y (t.substNum x (.var xNew))
        (if y = x then cond else cond.renameVar0 x xNew)
        (if y = x then body else body.renameVar0 x xNew)
  | .letStr Z g body => .letStr Z (g.renameVar0 x xNew) (body.renameVar0 x xNew)
end

private theorem eval_renameVar0_sigmaB0StrDef (F : SigmaB0StrDef) (x xNew : Nat)
    (hxNew : F.maxVar < xNew) (ρ : Nat → Nat) (σ : Nat → Word) :
    let b' := if F.bitVar = x then F.bitForm else F.bitForm.substNum x (.var xNew)
    let F' : SigmaB0StrDef :=
      { lenTerm := F.lenTerm.substNum x (.var xNew), bitVar := F.bitVar, bitForm := b' }
    F'.eval ρ σ = F.eval (updateEnv ρ x (ρ xNew)) σ := by
  intro b' F'
  dsimp only [SigmaB0StrDef.maxVar] at hxNew
  apply word_ext_lookup_eq
  · rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_length]
    dsimp only [NumTerm.eval]
    exact NumTerm.evalLen_substNum x (.var xNew) ρ _ F.lenTerm
  · intro j hj
    rw [SigmaB0StrDef.eval_length] at hj
    dsimp only [NumTerm.eval] at hj
    rw [NumTerm.evalLen_substNum x (.var xNew) ρ _ F.lenTerm] at hj
    have hltF : F'.lenTerm.eval ρ σ = F.lenTerm.eval (updateEnv ρ x (ρ xNew)) σ := by
      dsimp only [F', NumTerm.eval]
      exact NumTerm.evalLen_substNum x (.var xNew) ρ _ F.lenTerm
    rw [SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
    have hjd : decide (j < F'.lenTerm.eval ρ σ) = decide (j < F.lenTerm.eval (updateEnv ρ x (ρ xNew)) σ) :=
      congrArg (decide <| j < ·) hltF
    rw [hjd]
    have hj' : j < F.lenTerm.eval (updateEnv ρ x (ρ xNew)) σ := hj
    rw [decide_eq_true hj', Bool.true_and, Bool.true_and]
    by_cases hbx : F.bitVar = x
    · subst hbx
      simp only [F', b', ↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem]
    · simp only [F', b', hbx, ↓reduceIte, satSigmaB0_substNum]
      have hbxNew : F.bitVar ≠ xNew := by omega
      have hvar : NumTerm.eval (updateEnv ρ F.bitVar j) σ (.var xNew) = ρ xNew := by
        dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
        simp [hbxNew.symm]
      rw [hvar, SecondOrderPSpaceExpArith.updateEnv_comm ρ j (ρ xNew) hbx]

mutual
/-- Semantic correctness of `SymNum0.renameVar0 x xNew` when `n.maxVar < xNew`. -/
theorem evalSymNum0_renameVar0 :
    ∀ (n : SymNum0) (x xNew : Nat), n.maxVar < xNew → ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      evalSymNum0 ρ σ (n.renameVar0 x xNew) = evalSymNum0 (updateEnv ρ x (ρ xNew)) σ n
  | .term t, x, xNew, _, ρ, σ => by
      dsimp only [SymNum0.renameVar0, evalSymNum0]
      exact numTerm_eval_substNum_eq x (.var xNew) ρ σ t
  | .ite c a b, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymNum0.maxVar] at hxNew
      dsimp only [SymNum0.renameVar0, evalSymNum0]
      rw [evalSymBool0_renameVar0 c x xNew (by omega) ρ σ,
        evalSymNum0_renameVar0 a x xNew (by omega) ρ σ,
        evalSymNum0_renameVar0 b x xNew (by omega) ρ σ]
  | .letNum y n body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymNum0.maxVar] at hxNew
      dsimp only [SymNum0.renameVar0, evalSymNum0]
      rw [evalSymNum0_renameVar0 n x xNew (by omega) ρ σ]
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        rw [evalSymNum0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ (evalSymNum0 (updateEnv ρ x (ρ xNew)) σ n) (ρ xNew) hyx]
  | .letMin y t cond body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymNum0.maxVar] at hxNew
      dsimp only [SymNum0.renameVar0, evalSymNum0]
      rw [numTerm_eval_substNum_eq x (.var xNew) ρ σ t]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem, NumTerm.eval, NumTerm.evalLen]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        have hcond : (fun m => evalSymBool0 (updateEnv ρ y m) σ (cond.renameVar0 x xNew)) =
            (fun m => evalSymBool0 (updateEnv (updateEnv ρ x (ρ xNew)) y m) σ cond) := by
          funext m
          rw [evalSymBool0_renameVar0 cond x xNew (by omega), updateEnv_ne _ _ hyNew,
            SecondOrderPSpaceExpArith.updateEnv_comm ρ m (ρ xNew) hyx]
        have hvar : NumTerm.eval ρ σ (.var xNew) = ρ xNew := rfl
        rw [hvar, hcond, evalSymNum0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ _ (ρ xNew) hyx]
  | .letStr Z g body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymNum0.maxVar] at hxNew
      dsimp only [SymNum0.renameVar0, evalSymNum0]
      rw [evalSymStr0_renameVar0 g x xNew (by omega) ρ σ,
        evalSymNum0_renameVar0 body x xNew (by omega) ρ _]

/-- Semantic correctness of `SymStr0.renameVar0 x xNew` when `g.maxVar < xNew`. -/
theorem evalSymStr0_renameVar0 :
    ∀ (g : SymStr0) (x xNew : Nat), g.maxVar < xNew → ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      evalSymStr0 ρ σ (g.renameVar0 x xNew) = evalSymStr0 (updateEnv ρ x (ρ xNew)) σ g
  | .ofDef F, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymStr0.maxVar] at hxNew
      dsimp only [SymStr0.renameVar0, evalSymStr0]
      exact eval_renameVar0_sigmaB0StrDef F x xNew hxNew ρ σ
  | .ite c a b, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymStr0.maxVar] at hxNew
      dsimp only [SymStr0.renameVar0, evalSymStr0]
      rw [evalSymBool0_renameVar0 c x xNew (by omega) ρ σ,
        evalSymStr0_renameVar0 a x xNew (by omega) ρ σ,
        evalSymStr0_renameVar0 b x xNew (by omega) ρ σ]
  | .letNum y n body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymStr0.maxVar] at hxNew
      dsimp only [SymStr0.renameVar0, evalSymStr0]
      rw [evalSymNum0_renameVar0 n x xNew (by omega) ρ σ]
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        rw [evalSymStr0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ (evalSymNum0 (updateEnv ρ x (ρ xNew)) σ n) (ρ xNew) hyx]
  | .letMin y t cond body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymStr0.maxVar] at hxNew
      dsimp only [SymStr0.renameVar0, evalSymStr0]
      rw [numTerm_eval_substNum_eq x (.var xNew) ρ σ t]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem, NumTerm.eval, NumTerm.evalLen]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        have hcond : (fun m => evalSymBool0 (updateEnv ρ y m) σ (cond.renameVar0 x xNew)) =
            (fun m => evalSymBool0 (updateEnv (updateEnv ρ x (ρ xNew)) y m) σ cond) := by
          funext m
          rw [evalSymBool0_renameVar0 cond x xNew (by omega), updateEnv_ne _ _ hyNew,
            SecondOrderPSpaceExpArith.updateEnv_comm ρ m (ρ xNew) hyx]
        have hvar : NumTerm.eval ρ σ (.var xNew) = ρ xNew := rfl
        rw [hvar, hcond, evalSymStr0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ _ (ρ xNew) hyx]
  | .letStr Z g body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymStr0.maxVar] at hxNew
      dsimp only [SymStr0.renameVar0, evalSymStr0]
      rw [evalSymStr0_renameVar0 g x xNew (by omega) ρ σ,
        evalSymStr0_renameVar0 body x xNew (by omega) ρ _]

/-- Semantic correctness of `SymBool0.renameVar0 x xNew` when `b.maxVar < xNew`. -/
theorem evalSymBool0_renameVar0 :
    ∀ (b : SymBool0) (x xNew : Nat), b.maxVar < xNew → ∀ (ρ : Nat → Nat) (σ : Nat → Word),
      evalSymBool0 ρ σ (b.renameVar0 x xNew) = evalSymBool0 (updateEnv ρ x (ρ xNew)) σ b
  | .form φ, x, xNew, _, ρ, σ => by
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      exact satSigmaB0_substNum x (.var xNew) φ ρ σ
  | .not a, x, xNew, hxNew, ρ, σ => congrArg (!·) (evalSymBool0_renameVar0 a x xNew hxNew ρ σ)
  | .and a b, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [evalSymBool0_renameVar0 a x xNew (by omega) ρ σ,
        evalSymBool0_renameVar0 b x xNew (by omega) ρ σ]
  | .or a b, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [evalSymBool0_renameVar0 a x xNew (by omega) ρ σ,
        evalSymBool0_renameVar0 b x xNew (by omega) ρ σ]
  | .bAll y bd body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [numTerm_eval_substNum_eq x (.var xNew) ρ σ bd]
      congr 1; funext m
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        rw [evalSymBool0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ m (ρ xNew) hyx]
  | .bEx y bd body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [numTerm_eval_substNum_eq x (.var xNew) ρ σ bd]
      congr 1; funext m
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        rw [evalSymBool0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ m (ρ xNew) hyx]
  | .ltNum a b, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [evalSymNum0_renameVar0 a x xNew (by omega) ρ σ,
        evalSymNum0_renameVar0 b x xNew (by omega) ρ σ]
  | .lenEq g t, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      have hvar : NumTerm.eval ρ σ (.var xNew) = ρ xNew := rfl
      rw [evalSymStr0_renameVar0 g x xNew (by omega) ρ σ,
        numTerm_eval_substNum_eq x (.var xNew) ρ σ t, hvar]
  | .letNum y n body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [evalSymNum0_renameVar0 n x xNew (by omega) ρ σ]
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        rw [evalSymBool0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ (evalSymNum0 (updateEnv ρ x (ρ xNew)) σ n) (ρ xNew) hyx]
  | .letMin y t cond body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [numTerm_eval_substNum_eq x (.var xNew) ρ σ t]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, SecondOrderPSpaceExpArith.updateEnv_idem, NumTerm.eval, NumTerm.evalLen]
      · have hyNew : xNew ≠ y := by omega
        simp only [hyx, ↓reduceIte]
        have hcond : (fun m => evalSymBool0 (updateEnv ρ y m) σ (cond.renameVar0 x xNew)) =
            (fun m => evalSymBool0 (updateEnv (updateEnv ρ x (ρ xNew)) y m) σ cond) := by
          funext m
          rw [evalSymBool0_renameVar0 cond x xNew (by omega), updateEnv_ne _ _ hyNew,
            SecondOrderPSpaceExpArith.updateEnv_comm ρ m (ρ xNew) hyx]
        have hvar : NumTerm.eval ρ σ (.var xNew) = ρ xNew := rfl
        rw [hvar, hcond, evalSymBool0_renameVar0 body x xNew (by omega),
          updateEnv_ne _ _ hyNew,
          SecondOrderPSpaceExpArith.updateEnv_comm ρ _ (ρ xNew) hyx]
  | .letStr Z g body, x, xNew, hxNew, ρ, σ => by
      dsimp only [SymBool0.maxVar] at hxNew
      dsimp only [SymBool0.renameVar0, evalSymBool0]
      rw [evalSymStr0_renameVar0 g x xNew (by omega) ρ σ,
        evalSymBool0_renameVar0 body x xNew (by omega) ρ _]
end

/-- Herbrand witness tree for `IsSigmaOrPiB 1` formulas in `V⁰`, closed under `Σ^B_0` branching,
least-index selection, numeric/string bindings, and `bAll`/`bEx` eigenvar scoping. -/
inductive HVal0 : Type where
  | unit : HVal0
  | pair (a b : HVal0) : HVal0
  | num (n : SymNum0) (rest : HVal0) : HVal0
  | str (s : SymStr0) (rest : HVal0) : HVal0
  | ite (c : SymBool0) (a b : HVal0) : HVal0
  | letNum (x : Nat) (n : SymNum0) (body : HVal0) : HVal0
  | letMin (x : Nat) (t : NumTerm) (cond : SymBool0) (body : HVal0) : HVal0
  | letStr (Z : Nat) (g : SymStr0) (body : HVal0) : HVal0
  | lamBAll (z : Nat) (body : HVal0) : HVal0

/-- Maximum numeric variable occurring in an `HVal0`. -/
def HVal0.maxVar : HVal0 → Nat
  | .unit => 0
  | .pair a b => max a.maxVar b.maxVar
  | .num n r => max n.maxVar r.maxVar
  | .str s r => max s.maxVar r.maxVar
  | .ite c a b => max c.maxVar (max a.maxVar b.maxVar)
  | .letNum x n body => max x (max n.maxVar body.maxVar)
  | .letMin x t cond body => max x (max t.maxVar (max cond.maxVar body.maxVar))
  | .letStr _ g body => max g.maxVar body.maxVar
  | .lamBAll z body => max z body.maxVar

/-- Capture-free renaming `x ↦ xNew` (`h.maxVar < xNew`) inside `HVal0`. -/
def HVal0.renameVar0 (x xNew : Nat) : HVal0 → HVal0
  | .unit => .unit
  | .pair a b => .pair (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .num n r => .num (n.renameVar0 x xNew) (r.renameVar0 x xNew)
  | .str s r => .str (s.renameVar0 x xNew) (r.renameVar0 x xNew)
  | .ite c a b => .ite (c.renameVar0 x xNew) (a.renameVar0 x xNew) (b.renameVar0 x xNew)
  | .letNum y n body =>
      .letNum y (n.renameVar0 x xNew) (if y = x then body else body.renameVar0 x xNew)
  | .letMin y t cond body =>
      .letMin y (t.substNum x (.var xNew))
        (if y = x then cond else cond.renameVar0 x xNew)
        (if y = x then body else body.renameVar0 x xNew)
  | .letStr Z g body => .letStr Z (g.renameVar0 x xNew) (body.renameVar0 x xNew)
  | .lamBAll z body => .lamBAll z (if z = x then body else body.renameVar0 x xNew)

/-- Syntactic formula-constructor depth invariant under `SOFormula.freshen` and `substNum`. -/
def SOFormula.astDepth : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => φ.astDepth + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.astDepth ψ.astDepth + 1

private theorem astDepth_freshen (renN renS : Nat → Nat) (nextN nextS : Nat) :
    ∀ φ : SOFormula, (φ.freshen renN renS nextN nextS).1.astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ =>
      congrArg (· + 1) (astDepth_freshen _ _ _ _ φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.freshen, SOFormula.astDepth]
      rw [astDepth_freshen _ _ _ _ φ, astDepth_freshen _ _ _ _ ψ]

private theorem astDepth_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNumRaw x s).astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ | .exStr _ _ φ | .allStr _ _ φ =>
      congrArg (· + 1) (astDepth_substNumRaw x s φ)
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      by_cases hy : y = x
      · simp [hy, SOFormula.astDepth]
      · simp [hy, SOFormula.astDepth, astDepth_substNumRaw x s φ]
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      rw [astDepth_substNumRaw x s φ, astDepth_substNumRaw x s ψ]

private theorem astDepth_substNum (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNum x s).astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (astDepth_substNum x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNum, SOFormula.astDepth]
      rw [astDepth_substNum x s φ, astDepth_substNum x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNum]
      split_ifs
      · rfl
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNumRaw, astDepth_freshen]
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNum x s φ]
  | .exStr X _ φ | .allStr X _ φ => by
      dsimp only [SOFormula.substNum]
      split_ifs
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNumRaw, astDepth_freshen]
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNum x s φ]

private theorem astDepth_hasFreeVar_eq (v : Nat) :
    ∀ φ : SOFormula, (φ.substNum 0 (.var v)).astDepth = φ.astDepth :=
  astDepth_substNum 0 (.var v)

/-- Decidable check for whether numeric variable `x` occurs in `NumTerm`. -/
def numTermHasVar (x : Nat) : NumTerm → Bool
  | .var y => decide (y = x)
  | .zero | .one | .len _ => false
  | .add a b | .mul a b => numTermHasVar x a || numTermHasVar x b

private theorem numTerm_eval_updateNum_unused (x k : Nat) (ρ : Nat → Nat) (σ : Nat → Word) :
    ∀ t : NumTerm, numTermHasVar x t = false → t.eval (updateEnv ρ x k) σ = t.eval ρ σ
  | .var y, h => by
      simp only [numTermHasVar, decide_eq_false_iff_not] at h
      exact updateEnv_ne ρ k h
  | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      change NumTerm.eval (updateEnv ρ x k) σ a + NumTerm.eval (updateEnv ρ x k) σ b =
        NumTerm.eval ρ σ a + NumTerm.eval ρ σ b
      rw [numTerm_eval_updateNum_unused x k ρ σ a h.1, numTerm_eval_updateNum_unused x k ρ σ b h.2]
  | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_false_iff] at h
      change NumTerm.eval (updateEnv ρ x k) σ a * NumTerm.eval (updateEnv ρ x k) σ b =
        NumTerm.eval ρ σ a * NumTerm.eval ρ σ b
      rw [numTerm_eval_updateNum_unused x k ρ σ a h.1, numTerm_eval_updateNum_unused x k ρ σ b h.2]

/-- Decidable check for whether numeric variable `x` occurs free in `SigmaB0Form`. -/
def sigmaB0HasFreeNumVar (x : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => numTermHasVar x a || numTermHasVar x b
  | .mem t _ => numTermHasVar x t
  | .const _ => false
  | .neg φ => sigmaB0HasFreeNumVar x φ
  | .and φ ψ | .or φ ψ => sigmaB0HasFreeNumVar x φ || sigmaB0HasFreeNumVar x ψ
  | .bAll y b φ | .bEx y b φ =>
      numTermHasVar x b || (if y = x then false else sigmaB0HasFreeNumVar x φ)

private theorem satSigmaB0_updateNum_unused (x k : Nat) :
    ∀ (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word),
      sigmaB0HasFreeNumVar x φ = false → satSigmaB0 (updateEnv ρ x k) σ φ = satSigmaB0 ρ σ φ
  | .eq a b, ρ, σ, h | .le a b, ρ, σ, h | .lt a b, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateNum_unused x k ρ σ a h.1, numTerm_eval_updateNum_unused x k ρ σ b h.2]
  | .mem t _, ρ, σ, h => by
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateNum_unused x k ρ σ t h]
  | .const _, _, _, _ => rfl
  | .neg φ, ρ, σ, h => congrArg (!·) (satSigmaB0_updateNum_unused x k φ ρ σ h)
  | .and φ ψ, ρ, σ, h | .or φ ψ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [satSigmaB0_updateNum_unused x k φ ρ σ h.1, satSigmaB0_updateNum_unused x k ψ ρ σ h.2]
  | .bAll y b φ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateNum_unused x k ρ σ b h.1]
      congr 1; funext m
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k m (Ne.symm hyx)]
        exact satSigmaB0_updateNum_unused x k φ (updateEnv ρ y m) σ h.2
  | .bEx y b φ, ρ, σ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [satSigmaB0]
      rw [numTerm_eval_updateNum_unused x k ρ σ b h.1]
      congr 1; funext m
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k m (Ne.symm hyx)]
        exact satSigmaB0_updateNum_unused x k φ (updateEnv ρ y m) σ h.2

/-- Decidable check for whether numeric variable `x` occurs free in `SOFormula`. -/
def soHasFreeNumVar (x : Nat) : SOFormula → Bool
  | .s0 φ => sigmaB0HasFreeNumVar x φ
  | .neg φ => soHasFreeNumVar x φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => soHasFreeNumVar x φ || soHasFreeNumVar x ψ
  | .bAll y b φ | .bEx y b φ =>
      numTermHasVar x b || (if y = x then false else soHasFreeNumVar x φ)
  | .exStr _ t φ | .allStr _ t φ => numTermHasVar x t || soHasFreeNumVar x φ

private theorem evalSOBool_updateNum_unused (x k : Nat) :
    ∀ (φ : SOFormula) (ρ : Nat → Nat) (σ : Nat → Word),
      soHasFreeNumVar x φ = false → evalSOBool (updateEnv ρ x k) σ φ = evalSOBool ρ σ φ
  | .s0 φ, ρ, σ, h => satSigmaB0_updateNum_unused x k φ ρ σ h
  | .neg φ, ρ, σ, h => congrArg (!·) (evalSOBool_updateNum_unused x k φ ρ σ h)
  | .and φ ψ, ρ, σ, h | .or φ ψ, ρ, σ, h | .imp φ ψ, ρ, σ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [evalSOBool_updateNum_unused x k φ ρ σ h.1, evalSOBool_updateNum_unused x k ψ ρ σ h.2]
  | .bAll y b φ, ρ, σ, h | .bEx y b φ, ρ, σ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [numTerm_eval_updateNum_unused x k ρ σ b h.1]
      congr 1; funext m
      by_cases hyx : y = x
      · subst hyx; simp [SecondOrderPSpaceExpArith.updateEnv_idem]
      · simp only [hyx, ↓reduceIte] at h
        rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k m (Ne.symm hyx)]
        exact evalSOBool_updateNum_unused x k φ (updateEnv ρ y m) σ h.2
  | .exStr Y t φ, ρ, σ, h | .allStr Y t φ, ρ, σ, h => by
      simp only [soHasFreeNumVar, Bool.or_eq_false_iff] at h
      dsimp only [evalSOBool]
      rw [numTerm_eval_updateNum_unused x k ρ σ t h.1]
      congr 1; funext w
      exact evalSOBool_updateNum_unused x k φ ρ (updateEnv σ Y w) h.2

private theorem satSO_updateNum_unused (x k : Nat) (φ : SOFormula) (ρ : Nat → Nat)
    (σ : Nat → Word) (h : soHasFreeNumVar x φ = false) :
    satSO (updateEnv ρ x k) σ φ ↔ satSO ρ σ φ := by
  rw [← evalSOBool_iff_satSO, ← evalSOBool_iff_satSO, evalSOBool_updateNum_unused x k φ ρ σ h]

/-- Symbolic `Σ^B_0` verification predicate for `HVal0` against an `IsSigmaB 1` (`pol = true`) or
`IsPiB 1` (`pol = false`) `SOFormula`. -/
def checkH0 (pol : Bool) (φ : SOFormula) (h : HVal0) : SymBool0 :=
  if hasNoStrQuant φ then
    if pol then .form φ.toSigmaB0 else .not (.form φ.toSigmaB0)
  else
    match h with
    | .ite c a b => .or (.and c (checkH0 pol φ a)) (.and (.not c) (checkH0 pol φ b))
    | .letNum x n body =>
        if soHasFreeNumVar x φ then .form (.const false)
        else .letNum x n (checkH0 pol φ body)
    | .letMin x t cond body =>
        if soHasFreeNumVar x φ then .form (.const false)
        else .letMin x t cond (checkH0 pol φ body)
    | .letStr Z g body =>
        if φ.hasFreeStrVar Z then .form (.const false)
        else .letStr Z g (checkH0 pol φ body)
    | _ =>
        match pol, φ with
        | _, .neg ψ => checkH0 (!pol) ψ h
        | true, .and a b =>
            match h with
            | .pair ha hb => .and (checkH0 true a ha) (checkH0 true b hb)
            | _ => .form (.const false)
        | false, .and a b =>
            match h with
            | .pair ha hb => .or (checkH0 false a ha) (checkH0 false b hb)
            | _ => .form (.const false)
        | true, .or a b =>
            match h with
            | .pair ha hb => .or (checkH0 true a ha) (checkH0 true b hb)
            | _ => .form (.const false)
        | false, .or a b =>
            match h with
            | .pair ha hb => .and (checkH0 false a ha) (checkH0 false b hb)
            | _ => .form (.const false)
        | true, .imp a b =>
            match h with
            | .pair ha hb => .or (checkH0 false a ha) (checkH0 true b hb)
            | _ => .form (.const false)
        | false, .imp a b =>
            match h with
            | .pair ha hb => .and (checkH0 true a ha) (checkH0 false b hb)
            | _ => .form (.const false)
        | true, .bAll x b ψ =>
            match h with
            | .lamBAll z body =>
                if (soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b then .form (.const false)
                else
                  let sub := checkH0 true (ψ.substNum x (.var z)) body
                  let v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
                  .bAll v b (sub.renameVar0 z v)
            | _ => .form (.const false)
        | false, .bEx x b ψ =>
            match h with
            | .lamBAll z body =>
                if (soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b then .form (.const false)
                else
                  let sub := checkH0 false (ψ.substNum x (.var z)) body
                  let v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
                  .bAll v b (sub.renameVar0 z v)
            | _ => .form (.const false)
        | true, .bEx x b ψ =>
            match h with
            | .num n r =>
                let v := max x (max ψ.maxNumVar r.maxVar) + 1
                .and (.ltNum n (.term b)) (.letNum v n (checkH0 true (ψ.substNum x (.var v)) r))
            | _ => .form (.const false)
        | false, .bAll x b ψ =>
            match h with
            | .num n r =>
                let v := max x (max ψ.maxNumVar r.maxVar) + 1
                .and (.ltNum n (.term b)) (.letNum v n (checkH0 false (ψ.substNum x (.var v)) r))
            | _ => .form (.const false)
        | true, .exStr Y t ψ =>
            match h with
            | .str g r => .and (.lenEq g t) (.letStr Y g (checkH0 true ψ r))
            | _ => .form (.const false)
        | false, .allStr Y t ψ =>
            match h with
            | .str g r => .and (.lenEq g t) (.letStr Y g (checkH0 false ψ r))
            | _ => .form (.const false)
        | _, _ => .form (.const false)
termination_by (φ.astDepth, sizeOf h)
decreasing_by
  all_goals first
    | (apply Prod.Lex.right; decreasing_tactic)
    | (apply Prod.Lex.left; simp [SOFormula.astDepth, astDepth_substNum]; try omega)

private theorem checkH0_noStr (pol : Bool) (φ : SOFormula)
    (hns : hasNoStrQuant φ = true) (ρ : Nat → Nat) (σ : Nat → Word) :
    evalSymBool0 ρ σ (if pol then .form φ.toSigmaB0 else .not (.form φ.toSigmaB0)) = true →
    (if pol then satSO ρ σ φ else ¬ satSO ρ σ φ) := by
  intro hev
  cases pol <;> simp only [↓reduceIte, Bool.false_eq_true, evalSymBool0, Bool.not_eq_true'] at hev ⊢
  · rw [← evalSOBool_iff_satSO, ← satSigmaB0_toSigmaB0 φ ρ σ hns, hev]; decide
  · rw [← evalSOBool_iff_satSO, ← satSigmaB0_toSigmaB0 φ ρ σ hns, hev]

private theorem checkH0_sound_rec :
    ∀ (d s : Nat) (pol : Bool) (φ : SOFormula) (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word),
      φ.astDepth ≤ d → sizeOf h ≤ s →
      (if pol then IsSigmaB 1 φ else IsPiB 1 φ) = true →
      evalSymBool0 ρ σ (checkH0 pol φ h) = true →
      (if pol then satSO ρ σ φ else ¬ satSO ρ σ φ) := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ihd =>
      intro s
      induction s using Nat.strongRecOn with
      | ind s ihs =>
          intro pol φ h ρ σ hd hs hrank hev
          by_cases hns : hasNoStrQuant φ = true
          · rw [checkH0.eq_def] at hev
            simp only [hns, ↓reduceIte] at hev
            exact checkH0_noStr pol φ hns ρ σ hev
          · have hnsf : hasNoStrQuant φ = false := Bool.eq_false_iff.mpr hns
            rw [checkH0.eq_def] at hev
            simp only [hnsf, Bool.false_eq_true, ↓reduceIte] at hev
            cases h with
            | ite c a b =>
                simp only [evalSymBool0, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at hev
                rcases hev with ⟨_, ha⟩ | ⟨_, hb⟩
                · exact ihs (sizeOf a) (by simp only [HVal0.ite.sizeOf_spec] at hs; omega)
                    pol φ a ρ σ hd (le_refl _) hrank ha
                · exact ihs (sizeOf b) (by simp only [HVal0.ite.sizeOf_spec] at hs; omega)
                    pol φ b ρ σ hd (le_refl _) hrank hb
            | letNum x n body =>
                by_cases hx : soHasFreeNumVar x φ = true
                · simp [hx, evalSymBool0, satSigmaB0] at hev
                · have hxf : soHasFreeNumVar x φ = false := Bool.eq_false_iff.mpr hx
                  simp only [hxf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  have hr := ihs (sizeOf body) (by simp only [HVal0.letNum.sizeOf_spec] at hs; omega)
                    pol φ body _ σ hd (le_refl _) hrank hev
                  cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢
                  · exact fun hsat => hr ((satSO_updateNum_unused x _ φ ρ σ hxf).mpr hsat)
                  · exact (satSO_updateNum_unused x _ φ ρ σ hxf).mp hr
            | letMin x t cond body =>
                by_cases hx : soHasFreeNumVar x φ = true
                · simp [hx, evalSymBool0, satSigmaB0] at hev
                · have hxf : soHasFreeNumVar x φ = false := Bool.eq_false_iff.mpr hx
                  simp only [hxf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  have hr := ihs (sizeOf body) (by simp only [HVal0.letMin.sizeOf_spec] at hs; omega)
                    pol φ body _ σ hd (le_refl _) hrank hev
                  cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢
                  · exact fun hsat => hr ((satSO_updateNum_unused x _ φ ρ σ hxf).mpr hsat)
                  · exact (satSO_updateNum_unused x _ φ ρ σ hxf).mp hr
            | letStr Z g body =>
                by_cases hZ : φ.hasFreeStrVar Z = true
                · simp [hZ, evalSymBool0, satSigmaB0] at hev
                · have hZf : φ.hasFreeStrVar Z = false := Bool.eq_false_iff.mpr hZ
                  simp only [hZf, Bool.false_eq_true, ↓reduceIte, evalSymBool0] at hev
                  have hr := ihs (sizeOf body) (by simp only [HVal0.letStr.sizeOf_spec] at hs; omega)
                    pol φ body ρ (updateEnv σ Z (evalSymStr0 ρ σ g)) hd (le_refl _) hrank hev
                  cases pol <;> simp only [↓reduceIte, Bool.false_eq_true] at hr ⊢
                  · exact fun hsat => hr ((satSO_updateStr_unused Z _ φ ρ σ hZf).mpr hsat)
                  · exact (satSO_updateStr_unused Z _ φ ρ σ hZf).mp hr
            | unit =>
                cases φ with
                | s0 _ => simp [hasNoStrQuant] at hnsf
                | neg ψ =>
                    simp only [isSigmaB_neg, isPiB_neg, ↓reduceIte] at hrank ⊢
                    have hrank' : (if !pol then IsSigmaB 1 ψ else IsPiB 1 ψ) = true := by
                      cases pol <;> simpa using hrank
                    have ih := ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                      (sizeOf HVal0.unit) (!pol) ψ .unit ρ σ (le_refl _) (le_refl _) hrank' hev
                    cases pol <;> simpa [satSO] using ih
                | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
                    cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | pair ha hb =>
                cases φ with
                | s0 _ => simp [hasNoStrQuant] at hnsf
                | neg ψ =>
                    simp only [isSigmaB_neg, isPiB_neg, ↓reduceIte] at hrank ⊢
                    have hrank' : (if !pol then IsSigmaB 1 ψ else IsPiB 1 ψ) = true := by
                      cases pol <;> simpa using hrank
                    have ih := ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                      (sizeOf (HVal0.pair ha hb)) (!pol) ψ (.pair ha hb) ρ σ
                      (le_refl _) (le_refl _) hrank' hev
                    cases pol <;> simpa [satSO] using ih
                | and a b =>
                    have hda : a.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    have hdb : b.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    cases pol <;> simp only [isSigmaB_succ_and, isPiB_succ_and, Bool.and_eq_true,
                      ↓reduceIte, Bool.false_eq_true] at hrank hev ⊢
                    · simp only [evalSymBool0, Bool.or_eq_true] at hev
                      rcases hev with h1 | h2
                      · exact fun ⟨ha', _⟩ => ihd a.astDepth hda (sizeOf ha) false a ha ρ σ
                          (le_refl _) (le_refl _) hrank.1 h1 ha'
                      · exact fun ⟨_, hb'⟩ => ihd b.astDepth hdb (sizeOf hb) false b hb ρ σ
                          (le_refl _) (le_refl _) hrank.2 h2 hb'
                    · simp only [evalSymBool0, Bool.and_eq_true] at hev
                      exact ⟨ihd a.astDepth hda (sizeOf ha) true a ha ρ σ
                          (le_refl _) (le_refl _) hrank.1 hev.1,
                        ihd b.astDepth hdb (sizeOf hb) true b hb ρ σ
                          (le_refl _) (le_refl _) hrank.2 hev.2⟩
                | or a b =>
                    have hda : a.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    have hdb : b.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    cases pol <;> simp only [isSigmaB_succ_or, isPiB_succ_or, Bool.and_eq_true,
                      ↓reduceIte, Bool.false_eq_true] at hrank hev ⊢
                    · simp only [evalSymBool0, Bool.and_eq_true] at hev
                      exact fun h0 => h0.elim
                        (ihd a.astDepth hda (sizeOf ha) false a ha ρ σ (le_refl _) (le_refl _) hrank.1 hev.1)
                        (ihd b.astDepth hdb (sizeOf hb) false b hb ρ σ (le_refl _) (le_refl _) hrank.2 hev.2)
                    · simp only [evalSymBool0, Bool.or_eq_true] at hev
                      rcases hev with h1 | h2
                      · exact Or.inl (ihd a.astDepth hda (sizeOf ha) true a ha ρ σ
                          (le_refl _) (le_refl _) hrank.1 h1)
                      · exact Or.inr (ihd b.astDepth hdb (sizeOf hb) true b hb ρ σ
                          (le_refl _) (le_refl _) hrank.2 h2)
                | imp a b =>
                    have hda : a.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    have hdb : b.astDepth < d := by simp [SOFormula.astDepth] at hd; omega
                    cases pol <;> simp only [isSigmaB_succ_imp, isPiB_succ_imp, Bool.and_eq_true,
                      ↓reduceIte, Bool.false_eq_true] at hrank hev ⊢
                    · simp only [evalSymBool0, Bool.and_eq_true] at hev
                      exact fun himp =>
                        ihd b.astDepth hdb (sizeOf hb) false b hb ρ σ (le_refl _) (le_refl _) hrank.2 hev.2
                          (himp (ihd a.astDepth hda (sizeOf ha) true a ha ρ σ
                            (le_refl _) (le_refl _) hrank.1 hev.1))
                    · simp only [evalSymBool0, Bool.or_eq_true] at hev
                      intro ha'
                      rcases hev with h1 | h2
                      · exact False.elim (ihd a.astDepth hda (sizeOf ha) false a ha ρ σ
                          (le_refl _) (le_refl _) hrank.1 h1 ha')
                      · exact ihd b.astDepth hdb (sizeOf hb) true b hb ρ σ
                          (le_refl _) (le_refl _) hrank.2 h2
                | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
                    cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | num n r =>
                cases φ with
                | s0 _ => simp [hasNoStrQuant] at hnsf
                | neg ψ =>
                    simp only [isSigmaB_neg, isPiB_neg, ↓reduceIte] at hrank ⊢
                    have hrank' : (if !pol then IsSigmaB 1 ψ else IsPiB 1 ψ) = true := by
                      cases pol <;> simpa using hrank
                    have ih := ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                      (sizeOf (HVal0.num n r)) (!pol) ψ (.num n r) ρ σ
                      (le_refl _) (le_refl _) hrank' hev
                    cases pol <;> simpa [satSO] using ih
                | bAll x b ψ =>
                    cases pol <;> simp only [isSigmaB_succ_bAll, isPiB_succ_bAll, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · let v := max x (max ψ.maxNumVar r.maxVar) + 1
                      have hvx : v ≠ x := by dsimp only [v]; omega
                      have hvψ : ψ.maxNumVar < v := by dsimp only [v]; omega
                      simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev
                      have hr := ihd (ψ.substNum x (.var v)).astDepth
                        (by simp only [SOFormula.astDepth, astDepth_substNum] at hd ⊢; omega)
                        (sizeOf r) false (ψ.substNum x (.var v)) r
                        (updateEnv ρ v (evalSymNum0 ρ σ n)) σ (le_refl _) (le_refl _)
                        (by simpa [isPiB_substNum] using hrank) hev.2
                      rw [satSO_substNum] at hr
                      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at hr
                      simp only [↓reduceIte] at hr
                      rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ _ _ hvx] at hr
                      intro hall
                      exact hr ((satSO_updateNum_fresh v _ (updateEnv ρ x _) σ ψ hvψ).mpr
                        (hall _ hev.1))
                    · simp [evalSymBool0, satSigmaB0] at hev
                | bEx x b ψ =>
                    cases pol <;> simp only [isSigmaB_succ_bEx, isPiB_succ_bEx, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · simp [evalSymBool0, satSigmaB0] at hev
                    · let v := max x (max ψ.maxNumVar r.maxVar) + 1
                      have hvx : v ≠ x := by dsimp only [v]; omega
                      have hvψ : ψ.maxNumVar < v := by dsimp only [v]; omega
                      simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev
                      have hr := ihd (ψ.substNum x (.var v)).astDepth
                        (by simp only [SOFormula.astDepth, astDepth_substNum] at hd ⊢; omega)
                        (sizeOf r) true (ψ.substNum x (.var v)) r
                        (updateEnv ρ v (evalSymNum0 ρ σ n)) σ (le_refl _) (le_refl _)
                        (by simpa [isSigmaB_substNum] using hrank) hev.2
                      rw [satSO_substNum] at hr
                      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at hr
                      simp only [↓reduceIte] at hr
                      rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ _ _ hvx] at hr
                      exact ⟨_, hev.1, (satSO_updateNum_fresh v _ (updateEnv ρ x _) σ ψ hvψ).mp hr⟩
                | and _ _ | or _ _ | imp _ _ | exStr _ _ _ | allStr _ _ _ =>
                    cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | str g r =>
                cases φ with
                | s0 _ => simp [hasNoStrQuant] at hnsf
                | neg ψ =>
                    simp only [isSigmaB_neg, isPiB_neg, ↓reduceIte] at hrank ⊢
                    have hrank' : (if !pol then IsSigmaB 1 ψ else IsPiB 1 ψ) = true := by
                      cases pol <;> simpa using hrank
                    have ih := ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                      (sizeOf (HVal0.str g r)) (!pol) ψ (.str g r) ρ σ
                      (le_refl _) (le_refl _) hrank' hev
                    cases pol <;> simpa [satSO] using ih
                | exStr Y t ψ =>
                    cases pol <;> simp only [isSigmaB_succ_exStr, isPiB_succ_exStr, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · simp [evalSymBool0, satSigmaB0] at hev
                    · simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev
                      exact ⟨evalSymStr0 ρ σ g, hev.1, ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                        (sizeOf r) true ψ r ρ _ (le_refl _) (le_refl _) hrank hev.2⟩
                | allStr Y t ψ =>
                    cases pol <;> simp only [isSigmaB_succ_allStr, isPiB_succ_allStr, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · simp only [evalSymBool0, Bool.and_eq_true, decide_eq_true_eq] at hev
                      intro hall
                      exact ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                        (sizeOf r) false ψ r ρ _ (le_refl _) (le_refl _) hrank hev.2 (hall _ hev.1)
                    · simp [evalSymBool0, satSigmaB0] at hev
                | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ =>
                    cases pol <;> simp [evalSymBool0, satSigmaB0] at hev
            | lamBAll z body =>
                cases φ with
                | s0 _ => simp [hasNoStrQuant] at hnsf
                | neg ψ =>
                    simp only [isSigmaB_neg, isPiB_neg, ↓reduceIte] at hrank ⊢
                    have hrank' : (if !pol then IsSigmaB 1 ψ else IsPiB 1 ψ) = true := by
                      cases pol <;> simpa using hrank
                    have ih := ihd ψ.astDepth (by simp [SOFormula.astDepth] at hd; omega)
                      (sizeOf (HVal0.lamBAll z body)) (!pol) ψ (.lamBAll z body) ρ σ
                      (le_refl _) (le_refl _) hrank' hev
                    cases pol <;> simpa [satSO] using ih
                | bAll x b ψ =>
                    cases pol <;> simp only [isSigmaB_succ_bAll, isPiB_succ_bAll, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · simp [evalSymBool0, satSigmaB0] at hev
                    · by_cases hbad : ((soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b) = true
                      · rw [hbad] at hev; simp [evalSymBool0, satSigmaB0] at hev
                      · have hok : ((soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b) = false :=
                          Bool.eq_false_iff.mpr hbad
                        rw [hok] at hev
                        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                          Classical.not_not] at hok
                        simp only [Bool.false_eq_true, ↓reduceIte] at hev
                        let sub := checkH0 true (ψ.substNum x (.var z)) body
                        let v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
                        have hsubv : sub.maxVar < v := by dsimp only [v]; omega
                        have hvz : v ≠ z := by dsimp only [v]; omega
                        simp only [evalSymBool0, List.all_eq_true, List.mem_range] at hev
                        intro k hk
                        have h1 := hev k hk
                        rw [evalSymBool0_renameVar0 sub z v hsubv] at h1
                        rw [updateEnv_same] at h1
                        have hsubEq : evalSymBool0 (updateEnv (updateEnv ρ v k) z k) σ sub =
                            evalSymBool0 (updateEnv ρ z k) σ sub := by
                          rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k k hvz]
                          exact evalSymBool0_congr_above sub _ (updateEnv ρ z k) σ fun y hy =>
                            updateEnv_ne _ _ (by omega)
                        rw [hsubEq] at h1
                        have ih := ihd (ψ.substNum x (.var z)).astDepth
                          (by simp only [SOFormula.astDepth, astDepth_substNum] at hd ⊢; omega)
                          (sizeOf body) true (ψ.substNum x (.var z)) body (updateEnv ρ z k) σ
                          (le_refl _) (le_refl _) (by simpa [isSigmaB_substNum] using hrank) h1
                        rw [satSO_substNum] at ih
                        dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at ih
                        simp only [↓reduceIte] at ih
                        rcases hok.1 with hzfree | rfl
                        · by_cases hzx : z = x
                          · subst hzx; rwa [SecondOrderPSpaceExpArith.updateEnv_idem] at ih
                          · rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k k hzx] at ih
                            exact (satSO_updateNum_unused z k ψ (updateEnv ρ x k) σ hzfree).mp ih
                        · rwa [SecondOrderPSpaceExpArith.updateEnv_idem] at ih
                | bEx x b ψ =>
                    cases pol <;> simp only [isSigmaB_succ_bEx, isPiB_succ_bEx, ↓reduceIte,
                      Bool.false_eq_true] at hrank hev ⊢
                    · by_cases hbad : ((soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b) = true
                      · rw [hbad] at hev; simp [evalSymBool0, satSigmaB0] at hev
                      · have hok : ((soHasFreeNumVar z ψ && decide (z ≠ x)) || numTermHasVar z b) = false :=
                          Bool.eq_false_iff.mpr hbad
                        rw [hok] at hev
                        simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
                          Classical.not_not] at hok
                        simp only [Bool.false_eq_true, ↓reduceIte] at hev
                        let sub := checkH0 false (ψ.substNum x (.var z)) body
                        let v := max z (max x (max ψ.maxNumVar (max b.maxVar sub.maxVar))) + 1
                        have hsubv : sub.maxVar < v := by dsimp only [v]; omega
                        have hvz : v ≠ z := by dsimp only [v]; omega
                        simp only [evalSymBool0, List.all_eq_true, List.mem_range] at hev
                        rintro ⟨k, hk, hsat⟩
                        have h1 := hev k hk
                        rw [evalSymBool0_renameVar0 sub z v hsubv] at h1
                        rw [updateEnv_same] at h1
                        have hsubEq : evalSymBool0 (updateEnv (updateEnv ρ v k) z k) σ sub =
                            evalSymBool0 (updateEnv ρ z k) σ sub := by
                          rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k k hvz]
                          exact evalSymBool0_congr_above sub _ (updateEnv ρ z k) σ fun y hy =>
                            updateEnv_ne _ _ (by omega)
                        rw [hsubEq] at h1
                        have ih := ihd (ψ.substNum x (.var z)).astDepth
                          (by simp only [SOFormula.astDepth, astDepth_substNum] at hd ⊢; omega)
                          (sizeOf body) false (ψ.substNum x (.var z)) body (updateEnv ρ z k) σ
                          (le_refl _) (le_refl _) (by simpa [isPiB_substNum] using hrank) h1
                        rw [satSO_substNum] at ih
                        dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv] at ih
                        simp only [↓reduceIte] at ih
                        apply ih
                        rcases hok.1 with hzfree | rfl
                        · by_cases hzx : z = x
                          · subst hzx; rwa [SecondOrderPSpaceExpArith.updateEnv_idem]
                          · rw [SecondOrderPSpaceExpArith.updateEnv_comm ρ k k hzx]
                            exact (satSO_updateNum_unused z k ψ (updateEnv ρ x k) σ hzfree).mpr hsat
                        · rwa [SecondOrderPSpaceExpArith.updateEnv_idem]
                    · simp [evalSymBool0, satSigmaB0] at hev
                | and _ _ | or _ _ | imp _ _ | exStr _ _ _ | allStr _ _ _ =>
                    cases pol <;> simp [evalSymBool0, satSigmaB0] at hev

/-- Soundness of `checkH0`: `evalSymBool0 ρ σ (checkH0 pol φ h) = true` guarantees `satSO ρ σ φ`
(for `pol = true ∧ IsSigmaB 1 φ`) or `¬ satSO ρ σ φ` (for `pol = false ∧ IsPiB 1 φ`). -/
theorem checkH0_sound (pol : Bool) (φ : SOFormula) (h : HVal0) (ρ : Nat → Nat) (σ : Nat → Word)
    (hrank : (if pol then IsSigmaB 1 φ else IsPiB 1 φ) = true)
    (hev : evalSymBool0 ρ σ (checkH0 pol φ h) = true) :
    (if pol then satSO ρ σ φ else ¬ satSO ρ σ φ) :=
  checkH0_sound_rec φ.astDepth (sizeOf h) pol φ h ρ σ (le_refl _) (le_refl _) hrank hev


end PNP.SecondOrderPHHierarchy
