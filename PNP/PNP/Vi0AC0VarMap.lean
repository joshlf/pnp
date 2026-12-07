/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.Vi0AC0FormulaRel

/-!
# `V⁰` Formula String Bounds & Symbolic Variable Mapping

Provides `SOFormula` `strCap` invariance under numeric substitution together with free-variable
tracking and capture-avoiding variable-mapping (`SymNum0.mapVars`, `SymStr0.mapVars`,
`SymBool0.mapVars`) for `HVal0` witness adaptation:

1. **String-Variable Capacity (`strCap`)**:
   - Proves `soMaxStrVar_le_strCap` and `soStrCap_substNum_var_child_le`, plus `hVal0_hasBinderStrVar_le_maxStrVar`.
2. **Symbolic Variable Mapping (`Sym*.mapVars`)**:
   - Defines `SymNum0.hasFreeNumVar`, `SymStr0.hasFreeNumVar`, `SymBool0.hasFreeNumVar` and
     `SymNum0.mapVars`, `SymStr0.mapVars`, `SymBool0.mapVars`, with watermark monotonicity,
     `distinctLetStr` preservation, `maxVar` bounds, and `evalSym*` invariance lemmas.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Formula String Bounds & Symbolic Variable Mapping -/

private theorem astDepth_freshen' (renN renS : Nat → Nat) (nextN nextS : Nat) :
    ∀ φ : SOFormula, (φ.freshen renN renS nextN nextS).1.astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (astDepth_freshen' renN renS nextN nextS φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.freshen, SOFormula.astDepth]
      rw [astDepth_freshen' renN renS nextN nextS φ,
        astDepth_freshen' renN renS (φ.freshen renN renS nextN nextS).2.1
          (φ.freshen renN renS nextN nextS).2.2 ψ]
  | .bAll x _ φ | .bEx x _ φ => by
      dsimp only [SOFormula.freshen, SOFormula.astDepth]
      rw [astDepth_freshen' (updateEnv renN x nextN) renS (nextN + 1) nextS φ]
  | .exStr X _ φ | .allStr X _ φ => by
      dsimp only [SOFormula.freshen, SOFormula.astDepth]
      rw [astDepth_freshen' renN (updateEnv renS X nextS) nextN (nextS + 1) φ]

private theorem astDepth_substNumRaw' (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNumRaw x s).astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (astDepth_substNumRaw' x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      rw [astDepth_substNumRaw' x s φ, astDepth_substNumRaw' x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNumRaw]
      split <;> simp [SOFormula.astDepth, astDepth_substNumRaw' x s φ]
  | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.astDepth]
      rw [astDepth_substNumRaw' x s φ]

/-- Syntactic constructor depth is invariant under `SOFormula.substNum`. -/
theorem astDepth_substNum' (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNum x s).astDepth = φ.astDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (astDepth_substNum' x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNum, SOFormula.astDepth]
      rw [astDepth_substNum' x s φ, astDepth_substNum' x s ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      dsimp only [SOFormula.substNum]
      split
      · simp [SOFormula.astDepth]
      · split
        · dsimp only [SOFormula.astDepth]; rw [astDepth_substNumRaw', astDepth_freshen']
        · dsimp only [SOFormula.astDepth]; rw [astDepth_substNum' x s φ]
  | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substNum]
      split
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNumRaw', astDepth_freshen']
      · dsimp only [SOFormula.astDepth]; rw [astDepth_substNum' x s φ]

/-- Count second-order string quantifier nodes in `SOFormula`. -/
def SOFormula.strQuantCount : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ | .bAll _ _ φ | .bEx _ _ φ => φ.strQuantCount
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.strQuantCount + ψ.strQuantCount
  | .exStr _ _ φ | .allStr _ _ φ => φ.strQuantCount + 1

/-- Count first-order bounded quantifier nodes in `SOFormula`. -/
def SOFormula.bAllCount : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ | .exStr _ _ φ | .allStr _ _ φ => φ.bAllCount
  | .and φ ψ | .or φ ψ | .imp φ ψ => φ.bAllCount + ψ.bAllCount
  | .bAll _ _ φ | .bEx _ _ φ => φ.bAllCount + 1

/-- Upper bound on all string variables reachable along `checkH0` substitutions in `φ`. -/
def SOFormula.strCap (φ : SOFormula) : Nat :=
  φ.maxStrVar + 2 * φ.bAllCount * φ.strQuantCount

/-- `φ.maxStrVar` is always at most `φ.strCap`. -/
theorem soMaxStrVar_le_strCap (φ : SOFormula) : φ.maxStrVar ≤ φ.strCap :=
  Nat.le_add_right _ _

/-- Substituting a numeric variable preserves `numTermMaxStrVar`. -/
theorem numTermMaxStrVar_substNum_var (x z : Nat) :
    ∀ t : NumTerm, numTermMaxStrVar (t.substNum x (.var z)) = numTermMaxStrVar t
  | .var _ => by dsimp only [NumTerm.substNum]; split <;> rfl
  | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, numTermMaxStrVar]
      rw [numTermMaxStrVar_substNum_var x z a, numTermMaxStrVar_substNum_var x z b]

/-- Renaming numeric variables preserves `numTermMaxStrVar`. -/
theorem numTermMaxStrVar_mapVar (renN : Nat → Nat) :
    ∀ t : NumTerm, numTermMaxStrVar (t.mapVar renN) = numTermMaxStrVar t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.mapVar, numTermMaxStrVar]
      rw [numTermMaxStrVar_mapVar renN a, numTermMaxStrVar_mapVar renN b]

/-- Bound on `numTermMaxStrVar` after `numTermMapStr`. -/
theorem numTermMaxStrVar_mapStr_le (renS : Nat → Nat) :
    ∀ (t : NumTerm) (M : Nat), (∀ W, t.hasStrVar W = true → renS W ≤ M) →
      numTermMaxStrVar (numTermMapStr renS t) ≤ M
  | .var _, _, _ | .zero, _, _ | .one, _, _ => Nat.zero_le _
  | .len Z, _, h => h Z (by simp [NumTerm.hasStrVar])
  | .add a b, M, h | .mul a b, M, h => by
      dsimp only [numTermMapStr, numTermMaxStrVar]
      exact max_le
        (numTermMaxStrVar_mapStr_le renS a M fun W hW => h W (by simp [NumTerm.hasStrVar, hW]))
        (numTermMaxStrVar_mapStr_le renS b M fun W hW => h W (by simp [NumTerm.hasStrVar, hW]))

/-- Bound on `sigmaB0MaxStrVar` after `sigmaB0MapStr`. -/
theorem sigmaB0MaxStrVar_mapStr_le (renS : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (M : Nat), (∀ W, φ.hasStrVar W = true → renS W ≤ M) →
      sigmaB0MaxStrVar (sigmaB0MapStr renS φ) ≤ M
  | .eq a b, M, h | .le a b, M, h | .lt a b, M, h =>
      max_le
        (numTermMaxStrVar_mapStr_le renS a M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))
        (numTermMaxStrVar_mapStr_le renS b M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))
  | .mem t W, M, h =>
      max_le
        (numTermMaxStrVar_mapStr_le renS t M fun Z hZ => h Z (by simp [SigmaB0Form.hasStrVar, hZ]))
        (h W (by simp [SigmaB0Form.hasStrVar]))
  | .const _, _, _ => Nat.zero_le _
  | .neg φ, M, h => sigmaB0MaxStrVar_mapStr_le renS φ M h
  | .and φ ψ, M, h | .or φ ψ, M, h =>
      max_le
        (sigmaB0MaxStrVar_mapStr_le renS φ M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))
        (sigmaB0MaxStrVar_mapStr_le renS ψ M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))
  | .bAll _ b φ, M, h | .bEx _ b φ, M, h =>
      max_le
        (numTermMaxStrVar_mapStr_le renS b M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))
        (sigmaB0MaxStrVar_mapStr_le renS φ M fun W hW => h W (by simp [SigmaB0Form.hasStrVar, hW]))

/-- `numTermMapStr id` is the identity on `NumTerm`. -/
theorem numTermMapStr_id : ∀ t : NumTerm, numTermMapStr id t = t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b => by dsimp only [numTermMapStr]; rw [numTermMapStr_id a, numTermMapStr_id b]
  | .mul a b => by dsimp only [numTermMapStr]; rw [numTermMapStr_id a, numTermMapStr_id b]

/-- `sigmaB0MapStr id` is the identity on `SigmaB0Form`. -/
theorem sigmaB0MapStr_id : ∀ φ : SigmaB0Form, sigmaB0MapStr id φ = φ
  | .eq a b => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id, numTermMapStr_id]
  | .le a b => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id, numTermMapStr_id]
  | .lt a b => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id, numTermMapStr_id]
  | .mem t W => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id]; rfl
  | .const _ => rfl
  | .neg φ => by dsimp only [sigmaB0MapStr]; rw [sigmaB0MapStr_id]
  | .and φ ψ => by dsimp only [sigmaB0MapStr]; rw [sigmaB0MapStr_id φ, sigmaB0MapStr_id ψ]
  | .or φ ψ => by dsimp only [sigmaB0MapStr]; rw [sigmaB0MapStr_id φ, sigmaB0MapStr_id ψ]
  | .bAll _ _ _ => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id, sigmaB0MapStr_id]
  | .bEx _ _ _ => by dsimp only [sigmaB0MapStr]; rw [numTermMapStr_id, sigmaB0MapStr_id]

/-- Freshening numeric binders preserves `sigmaB0MaxStrVar`. -/
theorem sigmaB0MaxStrVar_freshen (renN : Nat → Nat) (next : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0MaxStrVar (φ.freshen renN next).1 = sigmaB0MaxStrVar φ
  | .eq a b | .le a b | .lt a b => by
      simp [SigmaB0Form.freshen, sigmaB0MaxStrVar, numTermMaxStrVar_mapVar]
  | .mem t _ => by simp [SigmaB0Form.freshen, sigmaB0MaxStrVar, numTermMaxStrVar_mapVar]
  | .const _ => rfl
  | .neg φ => sigmaB0MaxStrVar_freshen renN next φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0MaxStrVar]
      rw [sigmaB0MaxStrVar_freshen renN next φ,
        sigmaB0MaxStrVar_freshen renN (φ.freshen renN next).2 ψ]
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [SigmaB0Form.freshen, sigmaB0MaxStrVar]
      rw [numTermMaxStrVar_mapVar, sigmaB0MaxStrVar_freshen (updateEnv renN y next) (next + 1) φ]

/-- Raw numeric-variable substitution preserves `sigmaB0MaxStrVar`. -/
theorem sigmaB0MaxStrVar_substNumRaw_var (x z : Nat) :
    ∀ φ : SigmaB0Form, sigmaB0MaxStrVar (φ.substNumRaw x (.var z)) = sigmaB0MaxStrVar φ
  | .eq a b | .le a b | .lt a b => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]
      rw [numTermMaxStrVar_substNum_var, numTermMaxStrVar_substNum_var]
  | .mem t _ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]; rw [numTermMaxStrVar_substNum_var]
  | .const _ => rfl
  | .neg φ => sigmaB0MaxStrVar_substNumRaw_var x z φ
  | .and φ ψ | .or φ ψ => by
      dsimp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]
      rw [sigmaB0MaxStrVar_substNumRaw_var x z φ, sigmaB0MaxStrVar_substNumRaw_var x z ψ]
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [SigmaB0Form.substNumRaw]
      split
      · simp [sigmaB0MaxStrVar, numTermMaxStrVar_substNum_var]
      · simp [sigmaB0MaxStrVar, numTermMaxStrVar_substNum_var,
          sigmaB0MaxStrVar_substNumRaw_var x z φ]

/-- Capture-free numeric-variable substitution preserves `sigmaB0MaxStrVar`. -/
theorem sigmaB0MaxStrVar_substNum_var (x z : Nat) (φ : SigmaB0Form) :
    sigmaB0MaxStrVar (φ.substNum x (.var z)) = sigmaB0MaxStrVar φ := by
  dsimp only [SigmaB0Form.substNum]
  rw [sigmaB0MaxStrVar_substNumRaw_var, sigmaB0MaxStrVar_freshen]

private theorem soFreshen_snd_snd :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS : Nat),
      (φ.freshen renN renS nextN nextS).2.2 = nextS + φ.strQuantCount
  | .s0 _, _, _, _, _ => by simp [SOFormula.freshen, SOFormula.strQuantCount]
  | .neg φ, renN, renS, nextN, nextS => soFreshen_snd_snd φ renN renS nextN nextS
  | .and φ ψ, renN, renS, nextN, nextS | .or φ ψ, renN, renS, nextN, nextS |
    .imp φ ψ, renN, renS, nextN, nextS => by
      dsimp only [SOFormula.freshen, SOFormula.strQuantCount]
      rw [soFreshen_snd_snd ψ, soFreshen_snd_snd φ]; omega
  | .bAll x _ φ, renN, renS, nextN, nextS | .bEx x _ φ, renN, renS, nextN, nextS =>
      soFreshen_snd_snd φ (updateEnv renN x nextN) renS (nextN + 1) nextS
  | .exStr X _ φ, renN, renS, nextN, nextS | .allStr X _ φ, renN, renS, nextN, nextS => by
      dsimp only [SOFormula.freshen, SOFormula.strQuantCount]
      rw [soFreshen_snd_snd φ]; omega

private theorem soFreshen_counts (renN renS : Nat → Nat) (nextN nextS : Nat) :
    ∀ φ : SOFormula,
      (φ.freshen renN renS nextN nextS).1.strQuantCount = φ.strQuantCount ∧
      (φ.freshen renN renS nextN nextS).1.bAllCount = φ.bAllCount
  | .s0 _ => ⟨rfl, rfl⟩
  | .neg φ => soFreshen_counts renN renS nextN nextS φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.freshen, SOFormula.strQuantCount, SOFormula.bAllCount]
      have h1 := soFreshen_counts renN renS nextN nextS φ
      have h2 := soFreshen_counts renN renS
        (φ.freshen renN renS nextN nextS).2.1 (φ.freshen renN renS nextN nextS).2.2 ψ
      omega
  | .bAll x _ φ | .bEx x _ φ => by
      dsimp only [SOFormula.freshen, SOFormula.strQuantCount, SOFormula.bAllCount]
      have h := soFreshen_counts (updateEnv renN x nextN) renS (nextN + 1) nextS φ
      omega
  | .exStr X _ φ | .allStr X _ φ => by
      dsimp only [SOFormula.freshen, SOFormula.strQuantCount, SOFormula.bAllCount]
      have h := soFreshen_counts renN (updateEnv renS X nextS) nextN (nextS + 1) φ
      omega

private theorem soMaxStrVar_freshen_le :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nextN nextS M : Nat),
      nextS + φ.strQuantCount ≤ M →
      (∀ W, φ.hasStrVar W = true → renS W ≤ M) →
      (φ.freshen renN renS nextN nextS).1.maxStrVar ≤ M
  | .s0 p, renN, renS, nextN, _, M, _, hr => by
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      rw [sigmaB0MaxStrVar_freshen]
      exact sigmaB0MaxStrVar_mapStr_le renS p M fun W hW => hr W hW
  | .neg φ, renN, renS, nextN, nextS, M, hM, hr =>
      soMaxStrVar_freshen_le φ renN renS nextN nextS M hM hr
  | .and φ ψ, renN, renS, nextN, nextS, M, hM, hr |
    .or φ ψ, renN, renS, nextN, nextS, M, hM, hr |
    .imp φ ψ, renN, renS, nextN, nextS, M, hM, hr => by
      dsimp only [SOFormula.strQuantCount] at hM
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      have h1 := soMaxStrVar_freshen_le φ renN renS nextN nextS M (by omega)
        fun W hW => hr W (by simp [SOFormula.hasStrVar, hW])
      have h2 := soMaxStrVar_freshen_le ψ renN renS
        (φ.freshen renN renS nextN nextS).2.1 (φ.freshen renN renS nextN nextS).2.2 M
        (by rw [soFreshen_snd_snd]; omega)
        fun W hW => hr W (by simp [SOFormula.hasStrVar, hW])
      exact max_le h1 h2
  | .bAll x bound φ, renN, renS, nextN, nextS, M, hM, hr |
    .bEx x bound φ, renN, renS, nextN, nextS, M, hM, hr => by
      dsimp only [SOFormula.strQuantCount] at hM
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      have ht := numTermMaxStrVar_mapStr_le renS bound M
        fun W hW => hr W (by simp [SOFormula.hasStrVar, hW])
      rw [numTermMaxStrVar_mapVar]
      have hφ := soMaxStrVar_freshen_le φ (updateEnv renN x nextN) renS (nextN + 1) nextS M hM
        fun W hW => hr W (by simp [SOFormula.hasStrVar, hW])
      exact max_le ht hφ
  | .exStr X t φ, renN, renS, nextN, nextS, M, hM, hr |
    .allStr X t φ, renN, renS, nextN, nextS, M, hM, hr => by
      dsimp only [SOFormula.strQuantCount] at hM
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      have ht := numTermMaxStrVar_mapStr_le renS t M
        fun W hW => hr W (by simp [SOFormula.hasStrVar, hW])
      rw [numTermMaxStrVar_mapVar]
      have hφ := soMaxStrVar_freshen_le φ renN (updateEnv renS X nextS) nextN (nextS + 1) M
        (by omega) fun W hW => by
          by_cases hWX : W = X
          · subst hWX; simp [updateEnv]; omega
          · simp only [updateEnv, hWX, ↓reduceIte]
            exact hr W (by simp [SOFormula.hasStrVar, hW])
      exact max_le (by omega) (max_le ht hφ)

private theorem soMaxStrVar_freshen_noStr :
    ∀ (φ : SOFormula) (renN : Nat → Nat) (nextN nextS : Nat),
      φ.strQuantCount = 0 →
      (φ.freshen renN id nextN nextS).1.maxStrVar = φ.maxStrVar
  | .s0 p, renN, nextN, _, _ => by
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      rw [sigmaB0MaxStrVar_freshen, sigmaB0MapStr_id]
  | .neg φ, renN, nextN, nextS, hq => soMaxStrVar_freshen_noStr φ renN nextN nextS hq
  | .and φ ψ, renN, nextN, nextS, hq | .or φ ψ, renN, nextN, nextS, hq |
    .imp φ ψ, renN, nextN, nextS, hq => by
      simp only [SOFormula.strQuantCount, Nat.add_eq_zero_iff] at hq
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      rw [soMaxStrVar_freshen_noStr φ renN nextN nextS hq.1,
        soMaxStrVar_freshen_noStr ψ renN _ _ hq.2]
  | .bAll x _ φ, renN, nextN, nextS, hq | .bEx x _ φ, renN, nextN, nextS, hq => by
      dsimp only [SOFormula.freshen, SOFormula.maxStrVar]
      rw [numTermMaxStrVar_mapVar, numTermMapStr_id,
        soMaxStrVar_freshen_noStr φ (updateEnv renN x nextN) (nextN + 1) nextS hq]
  | .exStr _ _ φ, _, _, _, hq | .allStr _ _ φ, _, _, _, hq => by
      simp [SOFormula.strQuantCount] at hq

private theorem soMaxStrVar_freshen_id_le (φ : SOFormula) (renN : Nat → Nat) (nextN : Nat) :
    (φ.freshen renN id nextN (φ.maxStrVar + 1)).1.maxStrVar ≤ φ.maxStrVar + 2 * φ.strQuantCount := by
  by_cases hq : φ.strQuantCount = 0
  · rw [soMaxStrVar_freshen_noStr φ renN nextN (φ.maxStrVar + 1) hq, hq]; omega
  · have h := soMaxStrVar_freshen_le φ renN id nextN (φ.maxStrVar + 1)
      (φ.maxStrVar + 2 * φ.strQuantCount) (by omega) fun W hW => by
        have hw : W ≤ φ.maxStrVar := Nat.not_lt.mp fun hlt => by
          rw [SOFormula.hasStrVar_of_gt φ hlt] at hW; cases hW
        dsimp only [id]; omega
    exact h

private theorem soSubstNumRaw_var_invariants (x z : Nat) :
    ∀ φ : SOFormula,
      (φ.substNumRaw x (.var z)).maxStrVar = φ.maxStrVar ∧
      (φ.substNumRaw x (.var z)).strQuantCount = φ.strQuantCount ∧
      (φ.substNumRaw x (.var z)).bAllCount = φ.bAllCount
  | .s0 p => by
      dsimp only [SOFormula.substNumRaw, SOFormula.maxStrVar, SOFormula.strQuantCount,
        SOFormula.bAllCount]
      rw [sigmaB0MaxStrVar_substNum_var]; exact ⟨rfl, rfl, rfl⟩
  | .neg φ => soSubstNumRaw_var_invariants x z φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.maxStrVar, SOFormula.strQuantCount,
        SOFormula.bAllCount]
      have h1 := soSubstNumRaw_var_invariants x z φ
      have h2 := soSubstNumRaw_var_invariants x z ψ
      omega
  | .bAll _ b φ | .bEx _ b φ => by
      dsimp only [SOFormula.substNumRaw]
      split
      · simp [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount,
          numTermMaxStrVar_substNum_var]
      · have h := soSubstNumRaw_var_invariants x z φ
        simp [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount,
          numTermMaxStrVar_substNum_var, h.1, h.2.1, h.2.2]
  | .exStr _ t φ | .allStr _ t φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.maxStrVar, SOFormula.strQuantCount,
        SOFormula.bAllCount]
      have h := soSubstNumRaw_var_invariants x z φ
      rw [numTermMaxStrVar_substNum_var, h.1, h.2.1, h.2.2]
      exact ⟨rfl, rfl, rfl⟩

private theorem soSubstNum_var_invariants (x z : Nat) :
    ∀ φ : SOFormula,
      (φ.substNum x (.var z)).maxStrVar ≤ φ.maxStrVar + 2 * φ.strQuantCount ∧
      (φ.substNum x (.var z)).strQuantCount = φ.strQuantCount ∧
      (φ.substNum x (.var z)).bAllCount = φ.bAllCount
  | .s0 p => by
      dsimp only [SOFormula.substNum, SOFormula.maxStrVar, SOFormula.strQuantCount,
        SOFormula.bAllCount]
      rw [sigmaB0MaxStrVar_substNum_var]; exact ⟨Nat.le_refl _, rfl, rfl⟩
  | .neg φ => soSubstNum_var_invariants x z φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNum, SOFormula.maxStrVar, SOFormula.strQuantCount,
        SOFormula.bAllCount]
      have h1 := soSubstNum_var_invariants x z φ
      have h2 := soSubstNum_var_invariants x z ψ
      have hq1 : φ.strQuantCount ≤ φ.strQuantCount + ψ.strQuantCount := Nat.le_add_right _ _
      have hq2 : ψ.strQuantCount ≤ φ.strQuantCount + ψ.strQuantCount := Nat.le_add_left _ _
      have hm1 : 2 * φ.strQuantCount ≤ 2 * (φ.strQuantCount + ψ.strQuantCount) := by omega
      have hm2 : 2 * ψ.strQuantCount ≤ 2 * (φ.strQuantCount + ψ.strQuantCount) := by omega
      exact ⟨max_le (by omega) (by omega), by omega, by omega⟩
  | .bAll y b φ | .bEx y b φ => by
      dsimp only [SOFormula.substNum]
      split
      · simp [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount,
          numTermMaxStrVar_substNum_var]
      · split
        · dsimp only [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount]
          have hmt : max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1 = φ.maxStrVar + 1 := by
            simp [numTermMaxStrVar]
          rw [hmt]
          have hr := soSubstNumRaw_var_invariants x z (φ.freshen
            (updateEnv id y (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1)) id
            (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1 + 1) (φ.maxStrVar + 1)).1
          have hc := soFreshen_counts
            (updateEnv id y (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1)) id
            (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1 + 1)
            (φ.maxStrVar + 1) φ
          have hm := soMaxStrVar_freshen_id_le φ
            (updateEnv id y (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1))
            (max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1 + 1)
          rw [hr.1, hr.2.1, hr.2.2, hc.1, hc.2, numTermMaxStrVar_substNum_var]
          exact ⟨max_le (by omega) (by omega), rfl, rfl⟩
        · dsimp only [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount]
          have h := soSubstNum_var_invariants x z φ
          rw [numTermMaxStrVar_substNum_var, h.2.1, h.2.2]
          exact ⟨max_le (by omega) (by omega), rfl, rfl⟩
  | .exStr X t φ | .allStr X t φ => by
      dsimp only [SOFormula.substNum]
      split
      · rename_i hc; simp [NumTerm.hasStrVar] at hc
      · dsimp only [SOFormula.maxStrVar, SOFormula.strQuantCount, SOFormula.bAllCount]
        have h := soSubstNum_var_invariants x z φ
        rw [numTermMaxStrVar_substNum_var, h.2.1, h.2.2]
        have : 2 * φ.strQuantCount ≤ 2 * (φ.strQuantCount + 1) := by omega
        exact ⟨max_le (by omega) (max_le (by omega) (by omega)), rfl, rfl⟩

/-- Substituting a numeric variable `x ↦ .var z` keeps `strCap` below the enclosing `bAll`/`bEx`
`strCap`. -/
theorem soStrCap_substNum_var_child_le (x z : Nat) (φ : SOFormula) :
    (φ.substNum x (.var z)).strCap ≤ φ.maxStrVar + 2 * (φ.bAllCount + 1) * φ.strQuantCount := by
  have h := soSubstNum_var_invariants x z φ
  dsimp only [SOFormula.strCap]
  rw [h.2.1, h.2.2]
  have h1 := h.1
  have : 2 * (φ.bAllCount + 1) * φ.strQuantCount =
      2 * φ.bAllCount * φ.strQuantCount + 2 * φ.strQuantCount := by ring
  omega

/-- Every string binder of `HVal0` is bounded by `h.maxStrVar`. -/
theorem hVal0_hasBinderStrVar_le_maxStrVar :
    ∀ {h : HVal0} {W : Nat}, h.hasBinderStrVar W = true → W ≤ h.maxStrVar
  | .pair a b, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := a) ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := b) hb) (Nat.le_max_right _ _)
  | .num n r, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with hn | hr
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symNum0_hasLetStrBinder_of_gt n hlt] at hn; cases hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := r) hr) (Nat.le_max_right _ _)
  | .str s r, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with hs | hr
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symStr0_hasLetStrBinder_of_gt s hlt] at hs; cases hs) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := r) hr) (Nat.le_max_right _ _)
  | .ite c a b, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with (hc | ha) | hb
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symBool0_hasLetStrBinder_of_gt c hlt] at hc; cases hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := a) ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := b) hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letNum _ n body, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with hn | hb
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symNum0_hasLetStrBinder_of_gt n hlt] at hn; cases hn) (Nat.le_max_left _ _)
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := body) hb) (Nat.le_max_right _ _)
  | .letMin _ _ cond body, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true] at h
      rcases h with hc | hb
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symBool0_hasLetStrBinder_of_gt cond hlt] at hc; cases hc)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := body) hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .letStr Z g body, W, h => by
      simp only [HVal0.hasBinderStrVar, Bool.or_eq_true, decide_eq_true_eq] at h
      rcases h with (rfl | hg) | hb
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (Nat.not_lt.mp fun hlt => by
          rw [symStr0_hasLetStrBinder_of_gt g hlt] at hg; cases hg)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (hVal0_hasBinderStrVar_le_maxStrVar (h := body) hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | .lamBAll _ body, W, h => hVal0_hasBinderStrVar_le_maxStrVar (h := body) h
termination_by h _ _ => sizeOf h

private theorem numTerm_hasVar_mapVar_le (t : NumTerm) (renN : Nat → Nat) (u : Nat)
    (hu : numTermHasVar u t = true) : renN u ≤ (t.mapVar renN).maxVar := by
  induction t with
  | var y =>
      simp only [numTermHasVar, decide_eq_true_eq] at hu
      subst hu; simp [NumTerm.mapVar, NumTerm.maxVar]
  | zero | one | len _ => simp [numTermHasVar] at hu
  | add a b iha ihb | mul a b iha ihb =>
      simp only [numTermHasVar, Bool.or_eq_true] at hu
      dsimp only [NumTerm.mapVar, NumTerm.maxVar]
      rcases hu with ha | hb
      · exact Nat.le_trans (iha ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (ihb hb) (Nat.le_max_right _ _)

private theorem sigmaB0_freshen_free_maxVar (u : Nat) :
    ∀ (φ : SigmaB0Form) (renN : Nat → Nat) (next : Nat),
      sigmaB0HasFreeNumVar u φ = true → renN u ≤ (φ.freshen renN next).1.maxVar
  | .eq a b, renN, _, h | .le a b, renN, _, h | .lt a b, renN, _, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      rcases h with ha | hb
      · exact Nat.le_trans (numTerm_hasVar_mapVar_le a renN u ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTerm_hasVar_mapVar_le b renN u hb) (Nat.le_max_right _ _)
  | .mem t _, renN, _, h => by
      dsimp only [sigmaB0HasFreeNumVar] at h
      exact numTerm_hasVar_mapVar_le t renN u h
  | .const _, _, _, h => by simp [sigmaB0HasFreeNumVar] at h
  | .neg φ, renN, next, h => sigmaB0_freshen_free_maxVar u φ renN next h
  | .and φ ψ, renN, next, h | .or φ ψ, renN, next, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0_freshen_free_maxVar u φ renN next h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0_freshen_free_maxVar u ψ renN _ h2) (Nat.le_max_right _ _)
  | .bAll y b φ, renN, next, h | .bEx y b φ, renN, next, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      dsimp only [SigmaB0Form.freshen, SigmaB0Form.maxVar]
      rcases h with hb | hφ
      · exact Nat.le_trans (numTerm_hasVar_mapVar_le b renN u hb)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hyu : y = u
        · simp [hyu] at hφ
        · simp only [hyu, ↓reduceIte] at hφ
          have ih := sigmaB0_freshen_free_maxVar u φ (updateEnv renN y next) (next + 1) hφ
          simp only [updateEnv, Ne.symm hyu, ↓reduceIte] at ih
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))

private theorem numTerm_eval_mapVar_free (t : NumTerm) (renN : Nat → Nat)
    (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word)
    (hρ : ∀ y, numTermHasVar y t = true → ρ₂ (renN y) = ρ₁ y) :
    (t.mapVar renN).eval ρ₂ σ = t.eval ρ₁ σ := by
  induction t with
  | var y => exact hρ y (by simp [numTermHasVar])
  | zero | one | len _ => rfl
  | add a b iha ihb =>
      dsimp only [NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      rw [show NumTerm.evalLen ρ₂ (fun X => (σ X).length) (a.mapVar renN) =
            (a.mapVar renN).eval ρ₂ σ from rfl,
          show NumTerm.evalLen ρ₂ (fun X => (σ X).length) (b.mapVar renN) =
            (b.mapVar renN).eval ρ₂ σ from rfl,
          iha (fun y hy => hρ y (by simp [numTermHasVar, hy])),
          ihb (fun y hy => hρ y (by simp [numTermHasVar, hy]))]
      rfl
  | mul a b iha ihb =>
      dsimp only [NumTerm.mapVar, NumTerm.eval, NumTerm.evalLen]
      rw [show NumTerm.evalLen ρ₂ (fun X => (σ X).length) (a.mapVar renN) =
            (a.mapVar renN).eval ρ₂ σ from rfl,
          show NumTerm.evalLen ρ₂ (fun X => (σ X).length) (b.mapVar renN) =
            (b.mapVar renN).eval ρ₂ σ from rfl,
          iha (fun y hy => hρ y (by simp [numTermHasVar, hy])),
          ihb (fun y hy => hρ y (by simp [numTermHasVar, hy]))]
      rfl

private theorem numTermHasVar_le_maxVar' {x : Nat} :
    ∀ {t : NumTerm}, numTermHasVar x t = true → x ≤ t.maxVar
  | .var y, h => by
      simp only [numTermHasVar, decide_eq_true_eq] at h; subst h; simp [NumTerm.maxVar]
  | .add a b, h | .mul a b, h => by
      simp only [numTermHasVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hb) (Nat.le_max_right _ _)

private theorem sigmaB0HasFreeNumVar_le_maxVar' {x : Nat} :
    ∀ {φ : SigmaB0Form}, sigmaB0HasFreeNumVar x φ = true → x ≤ φ.maxVar
  | .eq a b, h | .le a b, h | .lt a b, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with ha | hb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hb) (Nat.le_max_right _ _)
  | .mem t _, h => numTermHasVar_le_maxVar' h
  | .neg φ, h => sigmaB0HasFreeNumVar_le_maxVar' (φ := φ) h
  | .and φ ψ, h | .or φ ψ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' h1) (Nat.le_max_left _ _)
      · exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' h2) (Nat.le_max_right _ _)
  | .bAll y b φ, h | .bEx y b φ, h => by
      simp only [sigmaB0HasFreeNumVar, Bool.or_eq_true] at h
      rcases h with hb | hφ
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hb)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hyx : y = x
        · simp [hyx] at hφ
        · simp only [hyx, ↓reduceIte] at hφ
          exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' hφ)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
termination_by φ _ => sizeOf φ

private theorem satSigmaB0_freshen_free (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (renN : Nat → Nat) (ρ₁ ρ₂ : Nat → Nat) (next : Nat),
      (∀ y ≤ φ.maxVar, renN y < next) →
      (∀ y, sigmaB0HasFreeNumVar y φ = true → ρ₂ (renN y) = ρ₁ y) →
      satSigmaB0 ρ₂ σ (φ.freshen renN next).1 = satSigmaB0 ρ₁ σ φ
  | .eq a b, renN, ρ₁, ρ₂, _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free a renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy])),
        numTerm_eval_mapVar_free b renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy]))]
  | .le a b, renN, ρ₁, ρ₂, _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free a renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy])),
        numTerm_eval_mapVar_free b renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy]))]
  | .lt a b, renN, ρ₁, ρ₂, _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free a renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy])),
        numTerm_eval_mapVar_free b renN ρ₁ ρ₂ σ
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy]))]
  | .mem t _, renN, ρ₁, ρ₂, _, _, hρ => by
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free t renN ρ₁ ρ₂ σ hρ]
  | .const _, _, _, _, _, _, _ => rfl
  | .neg φ, renN, ρ₁, ρ₂, next, hlt, hρ =>
      congrArg (!·) (satSigmaB0_freshen_free σ φ renN ρ₁ ρ₂ next hlt hρ)
  | .and φ ψ, renN, ρ₁, ρ₂, next, hlt, hρ => by
      dsimp only [SigmaB0Form.maxVar] at hlt
      have hge := SigmaB0Form.freshen_le_snd renN φ next
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [satSigmaB0_freshen_free σ φ renN ρ₁ ρ₂ next
          (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy])),
        satSigmaB0_freshen_free σ ψ renN ρ₁ ρ₂ (φ.freshen renN next).2
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hge)
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy]))]
  | .or φ ψ, renN, ρ₁, ρ₂, next, hlt, hρ => by
      dsimp only [SigmaB0Form.maxVar] at hlt
      have hge := SigmaB0Form.freshen_le_snd renN φ next
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [satSigmaB0_freshen_free σ φ renN ρ₁ ρ₂ next
          (fun y hy => hlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy])),
        satSigmaB0_freshen_free σ ψ renN ρ₁ ρ₂ (φ.freshen renN next).2
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (Nat.le_trans hy (Nat.le_max_right _ _))) hge)
          (fun y hy => hρ y (by simp [sigmaB0HasFreeNumVar, hy]))]
  | .bAll y b φ, renN, ρ₁, ρ₂, next, hlt, hρ => by
      dsimp only [SigmaB0Form.maxVar] at hlt
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free b renN ρ₁ ρ₂ σ
        (fun u hu => hρ u (by simp [sigmaB0HasFreeNumVar, hu]))]
      congr 1; funext m
      exact satSigmaB0_freshen_free σ φ (updateEnv renN y next) (updateEnv ρ₁ y m)
        (updateEnv ρ₂ next m) (next + 1)
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv]
          · simp only [updateEnv, huy, ↓reduceIte]
            exact Nat.lt_trans (hlt u (Nat.le_trans hu (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _)))) (Nat.lt_succ_self next))
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv]
          · have hne : renN u ≠ next := Nat.ne_of_lt
              (hlt u (Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' hu)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [updateEnv, huy, hne, ↓reduceIte]
            exact hρ u (by simp [sigmaB0HasFreeNumVar, Ne.symm huy, hu]))
  | .bEx y b φ, renN, ρ₁, ρ₂, next, hlt, hρ => by
      dsimp only [SigmaB0Form.maxVar] at hlt
      dsimp only [SigmaB0Form.freshen, satSigmaB0]
      rw [numTerm_eval_mapVar_free b renN ρ₁ ρ₂ σ
        (fun u hu => hρ u (by simp [sigmaB0HasFreeNumVar, hu]))]
      congr 1; funext m
      exact satSigmaB0_freshen_free σ φ (updateEnv renN y next) (updateEnv ρ₁ y m)
        (updateEnv ρ₂ next m) (next + 1)
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv]
          · simp only [updateEnv, huy, ↓reduceIte]
            exact Nat.lt_trans (hlt u (Nat.le_trans hu (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _)))) (Nat.lt_succ_self next))
        (fun u hu => by
          by_cases huy : u = y
          · subst huy; simp [updateEnv]
          · have hne : renN u ≠ next := Nat.ne_of_lt
              (hlt u (Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' hu)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            simp only [updateEnv, huy, hne, ↓reduceIte]
            exact hρ u (by simp [sigmaB0HasFreeNumVar, Ne.symm huy, hu]))

mutual
/-- Check whether numeric variable `u` occurs free inside `SymNum0`. -/
def SymNum0.hasFreeNumVar (u : Nat) : SymNum0 → Bool
  | .term t => numTermHasVar u t
  | .ite c a b => c.hasFreeNumVar u || a.hasFreeNumVar u || b.hasFreeNumVar u
  | .letNum x n body => n.hasFreeNumVar u || (if x = u then false else body.hasFreeNumVar u)
  | .letMin x t cond body =>
      numTermHasVar u t || (if x = u then false else cond.hasFreeNumVar u || body.hasFreeNumVar u)
  | .letStr _ g body => g.hasFreeNumVar u || body.hasFreeNumVar u

/-- Check whether numeric variable `u` occurs free inside `SymStr0`. -/
def SymStr0.hasFreeNumVar (u : Nat) : SymStr0 → Bool
  | .ofDef F =>
      numTermHasVar u F.lenTerm || (if F.bitVar = u then false else sigmaB0HasFreeNumVar u F.bitForm)
  | .ite c a b => c.hasFreeNumVar u || a.hasFreeNumVar u || b.hasFreeNumVar u
  | .letNum x n body => n.hasFreeNumVar u || (if x = u then false else body.hasFreeNumVar u)
  | .letMin x t cond body =>
      numTermHasVar u t || (if x = u then false else cond.hasFreeNumVar u || body.hasFreeNumVar u)
  | .letStr _ g body => g.hasFreeNumVar u || body.hasFreeNumVar u

/-- Check whether numeric variable `u` occurs free inside `SymBool0`. -/
def SymBool0.hasFreeNumVar (u : Nat) : SymBool0 → Bool
  | .form φ => sigmaB0HasFreeNumVar u φ
  | .not a => a.hasFreeNumVar u
  | .and a b | .or a b => a.hasFreeNumVar u || b.hasFreeNumVar u
  | .bAll x b body | .bEx x b body =>
      numTermHasVar u b || (if x = u then false else body.hasFreeNumVar u)
  | .ltNum a b => a.hasFreeNumVar u || b.hasFreeNumVar u
  | .lenEq g t => g.hasFreeNumVar u || numTermHasVar u t
  | .letNum x n body => n.hasFreeNumVar u || (if x = u then false else body.hasFreeNumVar u)
  | .letMin x t cond body =>
      numTermHasVar u t || (if x = u then false else cond.hasFreeNumVar u || body.hasFreeNumVar u)
  | .letStr _ g body => g.hasFreeNumVar u || body.hasFreeNumVar u
end

mutual
/-- Free numeric variables in `SymNum0` are at most `maxVar`. -/
theorem symNum0_hasFreeNumVar_le_maxVar {u : Nat} (e : SymNum0)
    (hu : e.hasFreeNumVar u = true) : u ≤ e.maxVar := by
  cases e with
  | term t => exact numTermHasVar_le_maxVar' hu
  | ite c a b =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.maxVar]
      rcases hu with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar a ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar b hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letNum x n body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.maxVar]
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.maxVar]
      rcases hu with ht | hcb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ht)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hc)
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar body hb)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr _ g body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.maxVar]
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar body hb) (Nat.le_max_right _ _)
termination_by sizeOf e

/-- Free numeric variables in `SymStr0` are at most `maxVar`. -/
theorem symStr0_hasFreeNumVar_le_maxVar {u : Nat} (e : SymStr0)
    (hu : e.hasFreeNumVar u = true) : u ≤ e.maxVar := by
  cases e with
  | ofDef F =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.maxVar]
      rcases hu with hl | hb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hl) (Nat.le_max_left _ _)
      · by_cases hbu : F.bitVar = u
        · simp [hbu] at hb
        · simp only [hbu, ↓reduceIte] at hb
          exact Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | ite c a b =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.maxVar]
      rcases hu with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar c hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar a ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar b hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letNum x n body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.maxVar]
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.maxVar]
      rcases hu with ht | hcb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ht)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hc)
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar body hb)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr _ g body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.maxVar]
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar body hb) (Nat.le_max_right _ _)
termination_by sizeOf e

/-- Free numeric variables in `SymBool0` are at most `maxVar`. -/
theorem symBool0_hasFreeNumVar_le_maxVar {u : Nat} (e : SymBool0)
    (hu : e.hasFreeNumVar u = true) : u ≤ e.maxVar := by
  cases e with
  | form φ => exact sigmaB0HasFreeNumVar_le_maxVar' hu
  | not a => exact symBool0_hasFreeNumVar_le_maxVar a hu
  | and a b | or a b =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with ha | hb
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar b hb) (Nat.le_max_right _ _)
  | bAll x b body | bEx x b body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with hb | hbd
      · exact Nat.le_trans (numTermHasVar_le_maxVar' hb)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hbd
        · simp only [hxu, ↓reduceIte] at hbd
          exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hbd)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | ltNum a b =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with ha | hb
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar a ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar b hb) (Nat.le_max_right _ _)
  | lenEq g t =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with hg | ht
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ht) (Nat.le_max_right _ _)
  | letNum x n body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar n hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hb)
            (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with ht | hcb
      · exact Nat.le_trans (numTermHasVar_le_maxVar' ht)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hc)
              (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hb)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr _ g body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.maxVar]
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar g hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hb) (Nat.le_max_right _ _)
termination_by sizeOf e
end

mutual
/-- Simultaneously rename free variables `(renN, renS)` and freshen internal `SymNum0` binders
starting at `(symN, symS)`. -/
def SymNum0.mapVars (renN renS : Nat → Nat) (symN symS : Nat) : SymNum0 → SymNum0 × Nat × Nat
  | .term t => (.term ((numTermMapStr renS t).mapVar renN), symN, symS)
  | .ite c a b =>
      let pc := c.mapVars renN renS symN symS
      let pa := a.mapVars renN renS pc.2.1 pc.2.2
      let pb := b.mapVars renN renS pa.2.1 pa.2.2
      (.ite pc.1 pa.1 pb.1, pb.2.1, pb.2.2)
  | .letNum x n body =>
      let pn := n.mapVars renN renS symN symS
      let x' := pn.2.1
      let pb := body.mapVars (updateEnv renN x x') renS (x' + 1) pn.2.2
      (.letNum x' pn.1 pb.1, pb.2.1, pb.2.2)
  | .letMin x t cond body =>
      let x' := symN
      let renN' := updateEnv renN x x'
      let pc := cond.mapVars renN' renS (x' + 1) symS
      let pb := body.mapVars renN' renS pc.2.1 pc.2.2
      (.letMin x' ((numTermMapStr renS t).mapVar renN) pc.1 pb.1, pb.2.1, pb.2.2)
  | .letStr Z g body =>
      let pg := g.mapVars renN renS symN symS
      let Z' := pg.2.2
      let pb := body.mapVars renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
      (.letStr Z' pg.1 pb.1, pb.2.1, pb.2.2)

/-- Simultaneously rename free variables `(renN, renS)` and freshen internal `SymStr0` binders
starting at `(symN, symS)`. -/
def SymStr0.mapVars (renN renS : Nat → Nat) (symN symS : Nat) : SymStr0 → SymStr0 × Nat × Nat
  | .ofDef F =>
      let b' := ((sigmaB0MapStr renS F.bitForm).freshen (updateEnv renN F.bitVar symN) (symN + 1)).1
      (.ofDef { lenTerm := (numTermMapStr renS F.lenTerm).mapVar renN, bitVar := symN, bitForm := b' },
        symN + 1, symS)
  | .ite c a b =>
      let pc := c.mapVars renN renS symN symS
      let pa := a.mapVars renN renS pc.2.1 pc.2.2
      let pb := b.mapVars renN renS pa.2.1 pa.2.2
      (.ite pc.1 pa.1 pb.1, pb.2.1, pb.2.2)
  | .letNum x n body =>
      let pn := n.mapVars renN renS symN symS
      let x' := pn.2.1
      let pb := body.mapVars (updateEnv renN x x') renS (x' + 1) pn.2.2
      (.letNum x' pn.1 pb.1, pb.2.1, pb.2.2)
  | .letMin x t cond body =>
      let x' := symN
      let renN' := updateEnv renN x x'
      let pc := cond.mapVars renN' renS (x' + 1) symS
      let pb := body.mapVars renN' renS pc.2.1 pc.2.2
      (.letMin x' ((numTermMapStr renS t).mapVar renN) pc.1 pb.1, pb.2.1, pb.2.2)
  | .letStr Z g body =>
      let pg := g.mapVars renN renS symN symS
      let Z' := pg.2.2
      let pb := body.mapVars renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
      (.letStr Z' pg.1 pb.1, pb.2.1, pb.2.2)

/-- Simultaneously rename free variables `(renN, renS)` and freshen internal `SymBool0` binders
starting at `(symN, symS)`. -/
def SymBool0.mapVars (renN renS : Nat → Nat) (symN symS : Nat) : SymBool0 → SymBool0 × Nat × Nat
  | .form φ => (.form ((sigmaB0MapStr renS φ).freshen renN symN).1, symN, symS)
  | .not a =>
      let pa := a.mapVars renN renS symN symS
      (.not pa.1, pa.2.1, pa.2.2)
  | .and a b =>
      let pa := a.mapVars renN renS symN symS
      let pb := b.mapVars renN renS pa.2.1 pa.2.2
      (.and pa.1 pb.1, pb.2.1, pb.2.2)
  | .or a b =>
      let pa := a.mapVars renN renS symN symS
      let pb := b.mapVars renN renS pa.2.1 pa.2.2
      (.or pa.1 pb.1, pb.2.1, pb.2.2)
  | .bAll x b body =>
      let x' := symN
      let pb := body.mapVars (updateEnv renN x x') renS (x' + 1) symS
      (.bAll x' ((numTermMapStr renS b).mapVar renN) pb.1, pb.2.1, pb.2.2)
  | .bEx x b body =>
      let x' := symN
      let pb := body.mapVars (updateEnv renN x x') renS (x' + 1) symS
      (.bEx x' ((numTermMapStr renS b).mapVar renN) pb.1, pb.2.1, pb.2.2)
  | .ltNum a b =>
      let pa := a.mapVars renN renS symN symS
      let pb := b.mapVars renN renS pa.2.1 pa.2.2
      (.ltNum pa.1 pb.1, pb.2.1, pb.2.2)
  | .lenEq g t =>
      let pg := g.mapVars renN renS symN symS
      (.lenEq pg.1 ((numTermMapStr renS t).mapVar renN), pg.2.1, pg.2.2)
  | .letNum x n body =>
      let pn := n.mapVars renN renS symN symS
      let x' := pn.2.1
      let pb := body.mapVars (updateEnv renN x x') renS (x' + 1) pn.2.2
      (.letNum x' pn.1 pb.1, pb.2.1, pb.2.2)
  | .letMin x t cond body =>
      let x' := symN
      let renN' := updateEnv renN x x'
      let pc := cond.mapVars renN' renS (x' + 1) symS
      let pb := body.mapVars renN' renS pc.2.1 pc.2.2
      (.letMin x' ((numTermMapStr renS t).mapVar renN) pc.1 pb.1, pb.2.1, pb.2.2)
  | .letStr Z g body =>
      let pg := g.mapVars renN renS symN symS
      let Z' := pg.2.2
      let pb := body.mapVars renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
      (.letStr Z' pg.1 pb.1, pb.2.1, pb.2.2)
end

/-- `numTermMapStr` preserves free numeric variable occurrences. -/
theorem numTermHasVar_numTermMapStr' (u : Nat) (renS : Nat → Nat) :
    ∀ t : NumTerm, numTermHasVar u (numTermMapStr renS t) = numTermHasVar u t
  | .var _ | .zero | .one | .len _ => rfl
  | .add a b | .mul a b => by
      simp [numTermMapStr, numTermHasVar, numTermHasVar_numTermMapStr' u renS a,
        numTermHasVar_numTermMapStr' u renS b]

/-- `sigmaB0MapStr` preserves free numeric variable occurrences. -/
theorem sigmaB0HasFreeNumVar_sigmaB0MapStr' (u : Nat) (renS : Nat → Nat) :
    ∀ φ : SigmaB0Form, sigmaB0HasFreeNumVar u (sigmaB0MapStr renS φ) = sigmaB0HasFreeNumVar u φ
  | .eq a b | .le a b | .lt a b => by
      simp [sigmaB0MapStr, sigmaB0HasFreeNumVar, numTermHasVar_numTermMapStr']
  | .mem t _ => numTermHasVar_numTermMapStr' u renS t
  | .const _ => rfl
  | .neg φ => sigmaB0HasFreeNumVar_sigmaB0MapStr' u renS φ
  | .and φ ψ | .or φ ψ => by
      simp [sigmaB0MapStr, sigmaB0HasFreeNumVar, sigmaB0HasFreeNumVar_sigmaB0MapStr' u renS φ,
        sigmaB0HasFreeNumVar_sigmaB0MapStr' u renS ψ]
  | .bAll y b φ | .bEx y b φ => by
      simp [sigmaB0MapStr, sigmaB0HasFreeNumVar, numTermHasVar_numTermMapStr',
        sigmaB0HasFreeNumVar_sigmaB0MapStr' u renS φ]

mutual
/-- Fresh watermarks produced by `SymNum0.mapVars` are monotonic. -/
theorem symNum0_mapVars_snd_ge (e : SymNum0) (renN renS : Nat → Nat) (symN symS : Nat) :
    symN ≤ (e.mapVars renN renS symN symS).2.1 ∧ symS ≤ (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | term _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | ite c a b =>
      dsimp only [SymNum0.mapVars]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have h1 := symBool0_mapVars_snd_ge c renN renS symN symS
      have h2 := symNum0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have h3 := symNum0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      try dsimp only [pc, pa] at *
      omega
  | letNum x n body =>
      dsimp only [SymNum0.mapVars]
      set pn := n.mapVars renN renS symN symS
      have h1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have h2 := symNum0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      try dsimp only [pn] at *
      omega
  | letMin x _ cond body =>
      dsimp only [SymNum0.mapVars]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have h1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have h2 := symNum0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      try dsimp only [pc] at *
      omega
  | letStr Z g body =>
      dsimp only [SymNum0.mapVars]
      set pg := g.mapVars renN renS symN symS
      have h1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have h2 := symNum0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      try dsimp only [pg] at *
      omega
termination_by sizeOf e

/-- Fresh watermarks produced by `SymStr0.mapVars` are monotonic. -/
theorem symStr0_mapVars_snd_ge (e : SymStr0) (renN renS : Nat → Nat) (symN symS : Nat) :
    symN ≤ (e.mapVars renN renS symN symS).2.1 ∧ symS ≤ (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | ofDef _ => exact ⟨Nat.le_succ _, Nat.le_refl _⟩
  | ite c a b =>
      dsimp only [SymStr0.mapVars]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have h1 := symBool0_mapVars_snd_ge c renN renS symN symS
      have h2 := symStr0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have h3 := symStr0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      try dsimp only [pc, pa] at *
      omega
  | letNum x n body =>
      dsimp only [SymStr0.mapVars]
      set pn := n.mapVars renN renS symN symS
      have h1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have h2 := symStr0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      try dsimp only [pn] at *
      omega
  | letMin x _ cond body =>
      dsimp only [SymStr0.mapVars]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have h1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have h2 := symStr0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      try dsimp only [pc] at *
      omega
  | letStr Z g body =>
      dsimp only [SymStr0.mapVars]
      set pg := g.mapVars renN renS symN symS
      have h1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have h2 := symStr0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      try dsimp only [pg] at *
      omega
termination_by sizeOf e

/-- Fresh watermarks produced by `SymBool0.mapVars` are monotonic. -/
theorem symBool0_mapVars_snd_ge (e : SymBool0) (renN renS : Nat → Nat) (symN symS : Nat) :
    symN ≤ (e.mapVars renN renS symN symS).2.1 ∧ symS ≤ (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | form _ => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | not a => exact symBool0_mapVars_snd_ge a renN renS symN symS
  | and a b | or a b =>
      dsimp only [SymBool0.mapVars]
      set pa := a.mapVars renN renS symN symS
      have h1 := symBool0_mapVars_snd_ge a renN renS symN symS
      have h2 := symBool0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      try dsimp only [pa] at *
      omega
  | bAll x _ body | bEx x _ body =>
      dsimp only [SymBool0.mapVars]
      have h1 := symBool0_mapVars_snd_ge body (updateEnv renN x symN) renS (symN + 1) symS
      omega
  | ltNum a b =>
      dsimp only [SymBool0.mapVars]
      set pa := a.mapVars renN renS symN symS
      have h1 := symNum0_mapVars_snd_ge a renN renS symN symS
      have h2 := symNum0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      try dsimp only [pa] at *
      omega
  | lenEq g _ => exact symStr0_mapVars_snd_ge g renN renS symN symS
  | letNum x n body =>
      dsimp only [SymBool0.mapVars]
      set pn := n.mapVars renN renS symN symS
      have h1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have h2 := symBool0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      try dsimp only [pn] at *
      omega
  | letMin x _ cond body =>
      dsimp only [SymBool0.mapVars]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have h1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have h2 := symBool0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      try dsimp only [pc] at *
      omega
  | letStr Z g body =>
      dsimp only [SymBool0.mapVars]
      set pg := g.mapVars renN renS symN symS
      have h1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have h2 := symBool0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      try dsimp only [pg] at *
      omega
termination_by sizeOf e
end

mutual
/-- `SymNum0.mapVars` produces `distinctLetStr` witnesses with bounded `letStr` binders. -/
theorem symNum0_mapVars_letStr_spec (e : SymNum0) (renN renS : Nat → Nat) (symN symS : Nat) :
    (e.mapVars renN renS symN symS).1.distinctLetStr = true ∧
    ∀ W, (e.mapVars renN renS symN symS).1.hasLetStrBinder W = true →
      symS ≤ W ∧ W < (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | term _ => exact ⟨rfl, fun _ h => by cases h⟩
  | ite c a b =>
      dsimp only [SymNum0.mapVars, SymNum0.distinctLetStr, SymNum0.hasLetStrBinder]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have hc := symBool0_mapVars_letStr_spec c renN renS symN symS
      have ha := symNum0_mapVars_letStr_spec a renN renS pc.2.1 pc.2.2
      have hb := symNum0_mapVars_letStr_spec b renN renS pa.2.1 pa.2.2
      have g1 := symBool0_mapVars_snd_ge c renN renS symN symS
      have g2 := symNum0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have g3 := symNum0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      refine ⟨by simp [pc, pa, hc.1, ha.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with (h1 | h2) | h3
      · have := hc.2 W h1; try dsimp only [pc, pa] at *; omega
      · have := ha.2 W h2; try dsimp only [pc, pa] at *; omega
      · have := hb.2 W h3; try dsimp only [pc, pa] at *; omega
  | letNum x n body =>
      dsimp only [SymNum0.mapVars, SymNum0.distinctLetStr, SymNum0.hasLetStrBinder]
      set pn := n.mapVars renN renS symN symS
      have hn := symNum0_mapVars_letStr_spec n renN renS symN symS
      have hb := symNum0_mapVars_letStr_spec body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      have g1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have g2 := symNum0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      refine ⟨by simp [pn, hn.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hn.2 W h1; try dsimp only [pn] at *; omega
      · have := hb.2 W h2; try dsimp only [pn] at *; omega
  | letMin x _ cond body =>
      dsimp only [SymNum0.mapVars, SymNum0.distinctLetStr, SymNum0.hasLetStrBinder]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have hc := symBool0_mapVars_letStr_spec cond (updateEnv renN x symN) renS (symN + 1) symS
      have hb := symNum0_mapVars_letStr_spec body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      have g1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have g2 := symNum0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      refine ⟨by simp [pc, hc.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hc.2 W h1; try dsimp only [pc] at *; omega
      · have := hb.2 W h2; try dsimp only [pc] at *; omega
  | letStr Z g body =>
      dsimp only [SymNum0.mapVars, SymNum0.distinctLetStr, SymNum0.hasLetStrBinder]
      set pg := g.mapVars renN renS symN symS
      have hg := symStr0_mapVars_letStr_spec g renN renS symN symS
      have hb := symNum0_mapVars_letStr_spec body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have g1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have g2 := symNum0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have hnb : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
          pg.2.2 = false := by
        cases hb' : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
            pg.2.2
        · rfl
        · have := hb.2 _ hb'; try dsimp only [pg] at *; omega
      refine ⟨by simp [pg, hnb, hg.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hW
      rcases hW with (rfl | h1) | h2
      try dsimp only [pg] at *
      · omega
      · have := hg.2 W h1; try dsimp only [pg] at *; omega
      · have := hb.2 W h2; try dsimp only [pg] at *; omega
termination_by sizeOf e

/-- `SymStr0.mapVars` produces `distinctLetStr` witnesses with bounded `letStr` binders. -/
theorem symStr0_mapVars_letStr_spec (e : SymStr0) (renN renS : Nat → Nat) (symN symS : Nat) :
    (e.mapVars renN renS symN symS).1.distinctLetStr = true ∧
    ∀ W, (e.mapVars renN renS symN symS).1.hasLetStrBinder W = true →
      symS ≤ W ∧ W < (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | ofDef _ => exact ⟨rfl, fun _ h => by cases h⟩
  | ite c a b =>
      dsimp only [SymStr0.mapVars, SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have hc := symBool0_mapVars_letStr_spec c renN renS symN symS
      have ha := symStr0_mapVars_letStr_spec a renN renS pc.2.1 pc.2.2
      have hb := symStr0_mapVars_letStr_spec b renN renS pa.2.1 pa.2.2
      have g1 := symBool0_mapVars_snd_ge c renN renS symN symS
      have g2 := symStr0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have g3 := symStr0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      refine ⟨by simp [pc, pa, hc.1, ha.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with (h1 | h2) | h3
      · have := hc.2 W h1; try dsimp only [pc, pa] at *; omega
      · have := ha.2 W h2; try dsimp only [pc, pa] at *; omega
      · have := hb.2 W h3; try dsimp only [pc, pa] at *; omega
  | letNum x n body =>
      dsimp only [SymStr0.mapVars, SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
      set pn := n.mapVars renN renS symN symS
      have hn := symNum0_mapVars_letStr_spec n renN renS symN symS
      have hb := symStr0_mapVars_letStr_spec body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      have g1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have g2 := symStr0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      refine ⟨by simp [pn, hn.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hn.2 W h1; try dsimp only [pn] at *; omega
      · have := hb.2 W h2; try dsimp only [pn] at *; omega
  | letMin x _ cond body =>
      dsimp only [SymStr0.mapVars, SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have hc := symBool0_mapVars_letStr_spec cond (updateEnv renN x symN) renS (symN + 1) symS
      have hb := symStr0_mapVars_letStr_spec body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      have g1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have g2 := symStr0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      refine ⟨by simp [pc, hc.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hc.2 W h1; try dsimp only [pc] at *; omega
      · have := hb.2 W h2; try dsimp only [pc] at *; omega
  | letStr Z g body =>
      dsimp only [SymStr0.mapVars, SymStr0.distinctLetStr, SymStr0.hasLetStrBinder]
      set pg := g.mapVars renN renS symN symS
      have hg := symStr0_mapVars_letStr_spec g renN renS symN symS
      have hb := symStr0_mapVars_letStr_spec body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have g1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have g2 := symStr0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have hnb : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
          pg.2.2 = false := by
        cases hb' : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
            pg.2.2
        · rfl
        · have := hb.2 _ hb'; try dsimp only [pg] at *; omega
      refine ⟨by simp [pg, hnb, hg.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hW
      rcases hW with (rfl | h1) | h2
      try dsimp only [pg] at *
      · omega
      · have := hg.2 W h1; try dsimp only [pg] at *; omega
      · have := hb.2 W h2; try dsimp only [pg] at *; omega
termination_by sizeOf e

/-- `SymBool0.mapVars` produces `distinctLetStr` witnesses with bounded `letStr` binders. -/
theorem symBool0_mapVars_letStr_spec (e : SymBool0) (renN renS : Nat → Nat) (symN symS : Nat) :
    (e.mapVars renN renS symN symS).1.distinctLetStr = true ∧
    ∀ W, (e.mapVars renN renS symN symS).1.hasLetStrBinder W = true →
      symS ≤ W ∧ W < (e.mapVars renN renS symN symS).2.2 := by
  cases e with
  | form _ => exact ⟨rfl, fun _ h => by cases h⟩
  | not a => exact symBool0_mapVars_letStr_spec a renN renS symN symS
  | and a b | or a b =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      set pa := a.mapVars renN renS symN symS
      have ha := symBool0_mapVars_letStr_spec a renN renS symN symS
      have hb := symBool0_mapVars_letStr_spec b renN renS pa.2.1 pa.2.2
      have g1 := symBool0_mapVars_snd_ge a renN renS symN symS
      have g2 := symBool0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      refine ⟨by simp [pa, ha.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := ha.2 W h1; try dsimp only [pa] at *; omega
      · have := hb.2 W h2; try dsimp only [pa] at *; omega
  | bAll x _ body | bEx x _ body =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      exact symBool0_mapVars_letStr_spec body (updateEnv renN x symN) renS (symN + 1) symS
  | ltNum a b =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      set pa := a.mapVars renN renS symN symS
      have ha := symNum0_mapVars_letStr_spec a renN renS symN symS
      have hb := symNum0_mapVars_letStr_spec b renN renS pa.2.1 pa.2.2
      have g1 := symNum0_mapVars_snd_ge a renN renS symN symS
      have g2 := symNum0_mapVars_snd_ge b renN renS pa.2.1 pa.2.2
      refine ⟨by simp [pa, ha.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := ha.2 W h1; try dsimp only [pa] at *; omega
      · have := hb.2 W h2; try dsimp only [pa] at *; omega
  | lenEq g _ => exact symStr0_mapVars_letStr_spec g renN renS symN symS
  | letNum x n body =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      set pn := n.mapVars renN renS symN symS
      have hn := symNum0_mapVars_letStr_spec n renN renS symN symS
      have hb := symBool0_mapVars_letStr_spec body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      have g1 := symNum0_mapVars_snd_ge n renN renS symN symS
      have g2 := symBool0_mapVars_snd_ge body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2
      refine ⟨by simp [pn, hn.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hn.2 W h1; try dsimp only [pn] at *; omega
      · have := hb.2 W h2; try dsimp only [pn] at *; omega
  | letMin x _ cond body =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have hc := symBool0_mapVars_letStr_spec cond (updateEnv renN x symN) renS (symN + 1) symS
      have hb := symBool0_mapVars_letStr_spec body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      have g1 := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have g2 := symBool0_mapVars_snd_ge body (updateEnv renN x symN) renS pc.2.1 pc.2.2
      refine ⟨by simp [pc, hc.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true] at hW
      rcases hW with h1 | h2
      · have := hc.2 W h1; try dsimp only [pc] at *; omega
      · have := hb.2 W h2; try dsimp only [pc] at *; omega
  | letStr Z g body =>
      dsimp only [SymBool0.mapVars, SymBool0.distinctLetStr, SymBool0.hasLetStrBinder]
      set pg := g.mapVars renN renS symN symS
      have hg := symStr0_mapVars_letStr_spec g renN renS symN symS
      have hb := symBool0_mapVars_letStr_spec body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have g1 := symStr0_mapVars_snd_ge g renN renS symN symS
      have g2 := symBool0_mapVars_snd_ge body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)
      have hnb : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
          pg.2.2 = false := by
        cases hb' : (body.mapVars renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1)).1.hasLetStrBinder
            pg.2.2
        · rfl
        · have := hb.2 _ hb'; try dsimp only [pg] at *; omega
      refine ⟨by simp [pg, hnb, hg.1, hb.1], fun W hW => ?_⟩
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hW
      rcases hW with (rfl | h1) | h2
      try dsimp only [pg] at *
      · omega
      · have := hg.2 W h1; try dsimp only [pg] at *; omega
      · have := hb.2 W h2; try dsimp only [pg] at *; omega
termination_by sizeOf e
end

mutual
/-- Free numeric variables mapped by `SymNum0.mapVars` lie below `maxVar`. -/
theorem symNum0_mapVars_free_le (u : Nat) (e : SymNum0) (renN renS : Nat → Nat)
    (symN symS : Nat) (hu : e.hasFreeNumVar u = true) :
    renN u ≤ (e.mapVars renN renS symN symS).1.maxVar := by
  cases e with
  | term t =>
      dsimp only [SymNum0.hasFreeNumVar] at hu
      have h := numTerm_hasVar_mapVar_le (numTermMapStr renS t) renN u (by rwa [numTermHasVar_numTermMapStr'])
      exact h
  | ite c a b =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.mapVars, SymNum0.maxVar]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      rcases hu with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_mapVars_free_le u c renN renS symN symS hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_mapVars_free_le u a renN renS pc.2.1 pc.2.2 ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symNum0_mapVars_free_le u b renN renS pa.2.1 pa.2.2 hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letNum x n body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.mapVars, SymNum0.maxVar]
      set pn := n.mapVars renN renS symN symS
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_mapVars_free_le u n renN renS symN symS hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          have ih := symNum0_mapVars_free_le u body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2 hb
          simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.mapVars, SymNum0.maxVar]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      rcases hu with ht | hcb
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS t) renN u (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · have ih := symBool0_mapVars_free_le u cond (updateEnv renN x symN) renS (symN + 1) symS hc
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · have ih := symNum0_mapVars_free_le u body (updateEnv renN x symN) renS pc.2.1 pc.2.2 hb
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr Z g body =>
      simp only [SymNum0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymNum0.mapVars, SymNum0.maxVar]
      set pg := g.mapVars renN renS symN symS
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN symS hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_mapVars_free_le u body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1) hb)
          (Nat.le_max_right _ _)
termination_by sizeOf e

/-- Free numeric variables mapped by `SymStr0.mapVars` lie below `maxVar`. -/
theorem symStr0_mapVars_free_le (u : Nat) (e : SymStr0) (renN renS : Nat → Nat)
    (symN symS : Nat) (hu : e.hasFreeNumVar u = true) :
    renN u ≤ (e.mapVars renN renS symN symS).1.maxVar := by
  cases e with
  | ofDef F =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.mapVars, SymStr0.maxVar]
      rcases hu with hl | hb
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS F.lenTerm) renN u
          (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_max_left _ _)
      · by_cases hbu : F.bitVar = u
        · simp [hbu] at hb
        · simp only [hbu, ↓reduceIte] at hb
          have h := sigmaB0_freshen_free_maxVar u (sigmaB0MapStr renS F.bitForm)
            (updateEnv renN F.bitVar symN) (symN + 1) (by rwa [sigmaB0HasFreeNumVar_sigmaB0MapStr'])
          simp only [updateEnv, Ne.symm hbu, ↓reduceIte] at h
          exact Nat.le_trans h (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | ite c a b =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.mapVars, SymStr0.maxVar]
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      rcases hu with (hc | ha) | hb
      · exact Nat.le_trans (symBool0_mapVars_free_le u c renN renS symN symS hc) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_mapVars_free_le u a renN renS pc.2.1 pc.2.2 ha)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · exact Nat.le_trans (symStr0_mapVars_free_le u b renN renS pa.2.1 pa.2.2 hb)
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letNum x n body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.mapVars, SymStr0.maxVar]
      set pn := n.mapVars renN renS symN symS
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_mapVars_free_le u n renN renS symN symS hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          have ih := symStr0_mapVars_free_le u body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2 hb
          simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.mapVars, SymStr0.maxVar]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      rcases hu with ht | hcb
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS t) renN u (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · have ih := symBool0_mapVars_free_le u cond (updateEnv renN x symN) renS (symN + 1) symS hc
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · have ih := symStr0_mapVars_free_le u body (updateEnv renN x symN) renS pc.2.1 pc.2.2 hb
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr Z g body =>
      simp only [SymStr0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymStr0.mapVars, SymStr0.maxVar]
      set pg := g.mapVars renN renS symN symS
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN symS hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symStr0_mapVars_free_le u body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1) hb)
          (Nat.le_max_right _ _)
termination_by sizeOf e

/-- Free numeric variables mapped by `SymBool0.mapVars` lie below `maxVar`. -/
theorem symBool0_mapVars_free_le (u : Nat) (e : SymBool0) (renN renS : Nat → Nat)
    (symN symS : Nat) (hu : e.hasFreeNumVar u = true) :
    renN u ≤ (e.mapVars renN renS symN symS).1.maxVar := by
  cases e with
  | form φ =>
      dsimp only [SymBool0.hasFreeNumVar] at hu
      exact sigmaB0_freshen_free_maxVar u (sigmaB0MapStr renS φ) renN symN
        (by rwa [sigmaB0HasFreeNumVar_sigmaB0MapStr'])
  | not a => exact symBool0_mapVars_free_le u a renN renS symN symS hu
  | and a b | or a b =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      set pa := a.mapVars renN renS symN symS
      rcases hu with ha | hb
      · exact Nat.le_trans (symBool0_mapVars_free_le u a renN renS symN symS ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_mapVars_free_le u b renN renS pa.2.1 pa.2.2 hb) (Nat.le_max_right _ _)
  | bAll x b body | bEx x b body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      rcases hu with hb | hbd
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS b) renN u (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hbd
        · simp only [hxu, ↓reduceIte] at hbd
          have ih := symBool0_mapVars_free_le u body (updateEnv renN x symN) renS (symN + 1) symS hbd
          simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | ltNum a b =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      set pa := a.mapVars renN renS symN symS
      rcases hu with ha | hb
      · exact Nat.le_trans (symNum0_mapVars_free_le u a renN renS symN symS ha) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symNum0_mapVars_free_le u b renN renS pa.2.1 pa.2.2 hb) (Nat.le_max_right _ _)
  | lenEq g t =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      rcases hu with hg | ht
      · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN symS hg) (Nat.le_max_left _ _)
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS t) renN u (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_max_right _ _)
  | letNum x n body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      set pn := n.mapVars renN renS symN symS
      rcases hu with hn | hb
      · exact Nat.le_trans (symNum0_mapVars_free_le u n renN renS symN symS hn)
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hb
        · simp only [hxu, ↓reduceIte] at hb
          have ih := symBool0_mapVars_free_le u body (updateEnv renN x pn.2.1) renS (pn.2.1 + 1) pn.2.2 hb
          simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
          exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  | letMin x t cond body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      rcases hu with ht | hcb
      · have h := numTerm_hasVar_mapVar_le (numTermMapStr renS t) renN u (by rwa [numTermHasVar_numTermMapStr'])
        exact Nat.le_trans h (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))
      · by_cases hxu : x = u
        · simp [hxu] at hcb
        · simp only [hxu, ↓reduceIte, Bool.or_eq_true] at hcb
          rcases hcb with hc | hb
          · have ih := symBool0_mapVars_free_le u cond (updateEnv renN x symN) renS (symN + 1) symS hc
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_left _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
          · have ih := symBool0_mapVars_free_le u body (updateEnv renN x symN) renS pc.2.1 pc.2.2 hb
            simp only [updateEnv, Ne.symm hxu, ↓reduceIte] at ih
            exact Nat.le_trans ih (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
  | letStr Z g body =>
      simp only [SymBool0.hasFreeNumVar, Bool.or_eq_true] at hu
      dsimp only [SymBool0.mapVars, SymBool0.maxVar]
      set pg := g.mapVars renN renS symN symS
      rcases hu with hg | hb
      · exact Nat.le_trans (symStr0_mapVars_free_le u g renN renS symN symS hg) (Nat.le_max_left _ _)
      · exact Nat.le_trans (symBool0_mapVars_free_le u body renN (updateEnv renS Z pg.2.2) pg.2.1 (pg.2.2 + 1) hb)
          (Nat.le_max_right _ _)
termination_by sizeOf e
end

mutual
/-- Semantic invariance of `evalSymNum0` under `SymNum0.mapVars`. -/
theorem symNum0_mapVars_eval (e : SymNum0) (renN renS : Nat → Nat)
    (symN symS : Nat) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hNlt : ∀ y ≤ e.maxVar, renN y < symN)
    (hρ : ∀ y, e.hasFreeNumVar y = true → ρ₂ (renN y) = ρ₁ y)
    (hS : ∀ W, e.hasFreeStrVar W = true → renS W < symS ∧ σ₂ (renS W) = σ₁ W) :
    evalSymNum0 ρ₂ σ₂ (e.mapVars renN renS symN symS).1 = evalSymNum0 ρ₁ σ₁ e := by
  cases e with
  | term t =>
      dsimp only [SymNum0.mapVars, evalSymNum0]
      have h1 := numTerm_eval_mapVar_free (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rwa [numTermHasVar_numTermMapStr'] at hy))
      have h2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W hW).2.symm)
      exact h1.trans h2
  | ite c a b =>
      dsimp only [SymNum0.mapVars, evalSymNum0]
      dsimp only [SymNum0.maxVar] at hNlt
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have gc := symBool0_mapVars_snd_ge c renN renS symN symS
      have ga := symNum0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have hc := symBool0_mapVars_eval c renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymNum0.hasFreeStrVar, hW]))
      have ha := symNum0_mapVars_eval a renN renS pc.2.1 pc.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) gc.1)
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymNum0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gc.2, this.2⟩)
      have hb := symNum0_mapVars_eval b renN renS pa.2.1 pa.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (Nat.le_trans gc.1 ga.1))
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymNum0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 (Nat.le_trans gc.2 ga.2), this.2⟩)
      rw [hc, ha, hb]
  | letNum x n body =>
      dsimp only [SymNum0.mapVars, evalSymNum0]
      dsimp only [SymNum0.maxVar] at hNlt
      set pn := n.mapVars renN renS symN symS
      have gn := symNum0_mapVars_snd_ge n renN renS symN symS
      have hn := symNum0_mapVars_eval n renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymNum0.hasFreeStrVar, hW]))
      rw [hn]
      set x' := pn.2.1
      set v := evalSymNum0 ρ₁ σ₁ n
      exact symNum0_mapVars_eval body (updateEnv renN x x') renS (x' + 1) pn.2.2
        (updateEnv ρ₁ x v) (updateEnv ρ₂ x' v) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            have hne : renN y ≠ x' := by try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymNum0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymNum0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gn.2, this.2⟩)
  | letMin x t cond body =>
      dsimp only [SymNum0.mapVars, evalSymNum0]
      dsimp only [SymNum0.maxVar] at hNlt
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have gc := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have ht1 := numTerm_eval_mapVar_free (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymNum0.hasFreeNumVar, hy]))
      have ht2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymNum0.hasFreeStrVar, hW])).2.symm)
      have hc : (fun m => evalSymBool0 (updateEnv ρ₂ symN m) σ₂ pc.1) =
          (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond) := by
        funext m
        exact symBool0_mapVars_eval cond (updateEnv renN x symN) renS (symN + 1) symS
          (updateEnv ρ₁ x m) (updateEnv ρ₂ symN m) σ₁ σ₂
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp only [updateEnv, hyx, ↓reduceIte]
              have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              try dsimp only [pc] at *
              omega)
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hy)
                (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              have hne : renN y ≠ symN := Nat.ne_of_lt hlt
              simp only [updateEnv, hyx, hne, ↓reduceIte]
              exact hρ y (by simp [SymNum0.hasFreeNumVar, Ne.symm hyx, hy]))
          (fun W hW => hS W (by simp [SymNum0.hasFreeStrVar, hW]))
      rw [ht1.trans ht2, hc]
      set k := firstIdx0 (t.eval ρ₁ σ₁) (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond)
      exact symNum0_mapVars_eval body (updateEnv renN x symN) renS pc.2.1 pc.2.2
        (updateEnv ρ₁ x k) (updateEnv ρ₂ symN k) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp only [updateEnv, ↓reduceIte]; try dsimp only [pc] at *; omega
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            try dsimp only [pc] at *
            omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symNum0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            have hne : renN y ≠ symN := Nat.ne_of_lt hlt
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymNum0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymNum0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gc.2, this.2⟩)
  | letStr Z g body =>
      dsimp only [SymNum0.mapVars, evalSymNum0]
      dsimp only [SymNum0.maxVar] at hNlt
      set pg := g.mapVars renN renS symN symS
      have gg := symStr0_mapVars_snd_ge g renN renS symN symS
      have hg := symStr0_mapVars_eval g renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymNum0.hasFreeStrVar, hW]))
      rw [hg]
      set Z' := pg.2.2
      set w := evalSymStr0 ρ₁ σ₁ g
      exact symNum0_mapVars_eval body renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
        ρ₁ ρ₂ (updateEnv σ₁ Z w) (updateEnv σ₂ Z' w)
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg.1)
        (fun y hy => hρ y (by simp [SymNum0.hasFreeNumVar, hy]))
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · have := hS W (by simp [SymNum0.hasFreeStrVar, Ne.symm hWZ, hW])
            have hne : renS W ≠ Z' := by try try dsimp only [Z'] at *; try dsimp only [pg, Z'] at *; omega
            simp only [updateEnv, hWZ, hne, ↓reduceIte]
            exact ⟨by try dsimp only [pg, Z'] at *; omega, this.2⟩)
termination_by sizeOf e

/-- Semantic invariance of `evalSymStr0` under `SymStr0.mapVars`. -/
theorem symStr0_mapVars_eval (e : SymStr0) (renN renS : Nat → Nat)
    (symN symS : Nat) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hNlt : ∀ y ≤ e.maxVar, renN y < symN)
    (hρ : ∀ y, e.hasFreeNumVar y = true → ρ₂ (renN y) = ρ₁ y)
    (hS : ∀ W, e.hasFreeStrVar W = true → renS W < symS ∧ σ₂ (renS W) = σ₁ W) :
    evalSymStr0 ρ₂ σ₂ (e.mapVars renN renS symN symS).1 = evalSymStr0 ρ₁ σ₁ e := by
  cases e with
  | ofDef F =>
      dsimp only [SymStr0.mapVars, evalSymStr0]
      dsimp only [SymStr0.maxVar] at hNlt
      have hlen1 := numTerm_eval_mapVar_free (numTermMapStr renS F.lenTerm) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymStr0.hasFreeNumVar, hy]))
      have hlen2 := numTerm_eval_mapStr_free F.lenTerm renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymStr0.hasFreeStrVar, hW])).2.symm)
      have hlen : ((numTermMapStr renS F.lenTerm).mapVar renN).eval ρ₂ σ₂ = F.lenTerm.eval ρ₁ σ₁ :=
        hlen1.trans hlen2
      apply List.ext_getElem
      · rw [SigmaB0StrDef.eval_length, SigmaB0StrDef.eval_length]; exact hlen
      · intro i hi1 hi2
        have hlk (w : Word) (hj : i < w.length) : w[i] = OracleCircuit.lookup w i := by
          simp [OracleCircuit.lookup, hj]
        rw [hlk _ hi1, hlk _ hi2, SigmaB0StrDef.eval_lookup, SigmaB0StrDef.eval_lookup]
        have hi2' : i < ((numTermMapStr renS F.lenTerm).mapVar renN).eval ρ₂ σ₂ := by
          simpa [SigmaB0StrDef.eval_length] using hi1
        have hi1' : i < F.lenTerm.eval ρ₁ σ₁ := by simpa [SigmaB0StrDef.eval_length] using hi2
        simp only [decide_eq_true hi2', decide_eq_true hi1', Bool.true_and]
        have h1 := satSigmaB0_freshen_free σ₂ (sigmaB0MapStr renS F.bitForm)
          (updateEnv renN F.bitVar symN) (updateEnv ρ₁ F.bitVar i) (updateEnv ρ₂ symN i)
          (symN + 1)
          (fun y hy => by
            rw [sigmaB0MapStr_maxVar] at hy
            by_cases hyb : y = F.bitVar
            · subst hyb; simp [updateEnv]
            · simp only [updateEnv, hyb, ↓reduceIte]
              exact Nat.lt_trans (hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_max_right _ _)))) (Nat.lt_succ_self symN))
          (fun y hy => by
            rw [sigmaB0HasFreeNumVar_sigmaB0MapStr'] at hy
            by_cases hyb : y = F.bitVar
            · subst hyb; simp [updateEnv]
            · have hlt := hNlt y (Nat.le_trans (sigmaB0HasFreeNumVar_le_maxVar' hy)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
              simp only [updateEnv, hyb, Nat.ne_of_lt hlt, ↓reduceIte]
              exact hρ y (by simp [SymStr0.hasFreeNumVar, Ne.symm hyb, hy]))
        have h2 := satSigmaB0_mapStr_free F.bitForm renS (updateEnv ρ₁ F.bitVar i) σ₁ σ₂
          (fun W hW => (hS W (by simp [SymStr0.hasFreeStrVar, hW])).2.symm)
        exact h1.trans h2
  | ite c a b =>
      dsimp only [SymStr0.mapVars, evalSymStr0]
      dsimp only [SymStr0.maxVar] at hNlt
      set pc := c.mapVars renN renS symN symS
      set pa := a.mapVars renN renS pc.2.1 pc.2.2
      have gc := symBool0_mapVars_snd_ge c renN renS symN symS
      have ga := symStr0_mapVars_snd_ge a renN renS pc.2.1 pc.2.2
      have hc := symBool0_mapVars_eval c renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymStr0.hasFreeStrVar, hW]))
      have ha := symStr0_mapVars_eval a renN renS pc.2.1 pc.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))) gc.1)
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymStr0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gc.2, this.2⟩)
      have hb := symStr0_mapVars_eval b renN renS pa.2.1 pa.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy
          (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
          (Nat.le_trans gc.1 ga.1))
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymStr0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 (Nat.le_trans gc.2 ga.2), this.2⟩)
      rw [hc, ha, hb]
  | letNum x n body =>
      dsimp only [SymStr0.mapVars, evalSymStr0]
      dsimp only [SymStr0.maxVar] at hNlt
      set pn := n.mapVars renN renS symN symS
      have gn := symNum0_mapVars_snd_ge n renN renS symN symS
      have hn := symNum0_mapVars_eval n renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymStr0.hasFreeStrVar, hW]))
      rw [hn]
      set x' := pn.2.1
      set v := evalSymNum0 ρ₁ σ₁ n
      exact symStr0_mapVars_eval body (updateEnv renN x x') renS (x' + 1) pn.2.2
        (updateEnv ρ₁ x v) (updateEnv ρ₂ x' v) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            have hne : renN y ≠ x' := by try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymStr0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymStr0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gn.2, this.2⟩)
  | letMin x t cond body =>
      dsimp only [SymStr0.mapVars, evalSymStr0]
      dsimp only [SymStr0.maxVar] at hNlt
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have gc := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have ht1 := numTerm_eval_mapVar_free (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymStr0.hasFreeNumVar, hy]))
      have ht2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymStr0.hasFreeStrVar, hW])).2.symm)
      have hc : (fun m => evalSymBool0 (updateEnv ρ₂ symN m) σ₂ pc.1) =
          (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond) := by
        funext m
        exact symBool0_mapVars_eval cond (updateEnv renN x symN) renS (symN + 1) symS
          (updateEnv ρ₁ x m) (updateEnv ρ₂ symN m) σ₁ σ₂
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp only [updateEnv, hyx, ↓reduceIte]
              have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              try dsimp only [pc] at *
              omega)
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hy)
                (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              have hne : renN y ≠ symN := Nat.ne_of_lt hlt
              simp only [updateEnv, hyx, hne, ↓reduceIte]
              exact hρ y (by simp [SymStr0.hasFreeNumVar, Ne.symm hyx, hy]))
          (fun W hW => hS W (by simp [SymStr0.hasFreeStrVar, hW]))
      rw [ht1.trans ht2, hc]
      set k := firstIdx0 (t.eval ρ₁ σ₁) (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond)
      exact symStr0_mapVars_eval body (updateEnv renN x symN) renS pc.2.1 pc.2.2
        (updateEnv ρ₁ x k) (updateEnv ρ₂ symN k) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp only [updateEnv, ↓reduceIte]; try dsimp only [pc] at *; omega
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            try dsimp only [pc] at *
            omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symStr0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            have hne : renN y ≠ symN := Nat.ne_of_lt hlt
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymStr0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymStr0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gc.2, this.2⟩)
  | letStr Z g body =>
      dsimp only [SymStr0.mapVars, evalSymStr0]
      dsimp only [SymStr0.maxVar] at hNlt
      set pg := g.mapVars renN renS symN symS
      have gg := symStr0_mapVars_snd_ge g renN renS symN symS
      have hg := symStr0_mapVars_eval g renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymStr0.hasFreeStrVar, hW]))
      rw [hg]
      set Z' := pg.2.2
      set w := evalSymStr0 ρ₁ σ₁ g
      exact symStr0_mapVars_eval body renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
        ρ₁ ρ₂ (updateEnv σ₁ Z w) (updateEnv σ₂ Z' w)
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg.1)
        (fun y hy => hρ y (by simp [SymStr0.hasFreeNumVar, hy]))
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · have := hS W (by simp [SymStr0.hasFreeStrVar, Ne.symm hWZ, hW])
            have hne : renS W ≠ Z' := by try try dsimp only [Z'] at *; try dsimp only [pg, Z'] at *; omega
            simp only [updateEnv, hWZ, hne, ↓reduceIte]
            exact ⟨by try dsimp only [pg, Z'] at *; omega, this.2⟩)
termination_by sizeOf e

/-- Semantic invariance of `evalSymBool0` under `SymBool0.mapVars`. -/
theorem symBool0_mapVars_eval (e : SymBool0) (renN renS : Nat → Nat)
    (symN symS : Nat) (ρ₁ ρ₂ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hNlt : ∀ y ≤ e.maxVar, renN y < symN)
    (hρ : ∀ y, e.hasFreeNumVar y = true → ρ₂ (renN y) = ρ₁ y)
    (hS : ∀ W, e.hasFreeStrVar W = true → renS W < symS ∧ σ₂ (renS W) = σ₁ W) :
    evalSymBool0 ρ₂ σ₂ (e.mapVars renN renS symN symS).1 = evalSymBool0 ρ₁ σ₁ e := by
  cases e with
  | form φ =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      have h1 := satSigmaB0_freshen_free σ₂ (sigmaB0MapStr renS φ) renN ρ₁ ρ₂ symN
        (fun y hy => by rw [sigmaB0MapStr_maxVar] at hy; exact hNlt y hy)
        (fun y hy => by rw [sigmaB0HasFreeNumVar_sigmaB0MapStr'] at hy; exact hρ y hy)
      have h2 := satSigmaB0_mapStr_free φ renS ρ₁ σ₁ σ₂ (fun W hW => (hS W hW).2.symm)
      exact h1.trans h2
  | not a =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      exact congrArg (!·) (symBool0_mapVars_eval a renN renS symN symS ρ₁ ρ₂ σ₁ σ₂ hNlt hρ hS)
  | and a b =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pa := a.mapVars renN renS symN symS
      have ga := symBool0_mapVars_snd_ge a renN renS symN symS
      have ha := symBool0_mapVars_eval a renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      have hb := symBool0_mapVars_eval b renN renS pa.2.1 pa.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) ga.1)
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymBool0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 ga.2, this.2⟩)
      rw [ha, hb]
  | or a b =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pa := a.mapVars renN renS symN symS
      have ga := symBool0_mapVars_snd_ge a renN renS symN symS
      have ha := symBool0_mapVars_eval a renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      have hb := symBool0_mapVars_eval b renN renS pa.2.1 pa.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) ga.1)
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymBool0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 ga.2, this.2⟩)
      rw [ha, hb]
  | bAll x b body =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      have hb1 := numTerm_eval_mapVar_free (numTermMapStr renS b) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymBool0.hasFreeNumVar, hy]))
      have hb2 := numTerm_eval_mapStr_free b renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymBool0.hasFreeStrVar, hW])).2.symm)
      rw [hb1.trans hb2]
      congr 1; funext m
      exact symBool0_mapVars_eval body (updateEnv renN x symN) renS (symN + 1) symS
        (updateEnv ρ₁ x m) (updateEnv ρ₂ symN m) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ↓reduceIte]
            exact Nat.lt_trans (hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _)))) (Nat.lt_succ_self symN))
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            simp only [updateEnv, hyx, Nat.ne_of_lt hlt, ↓reduceIte]
            exact hρ y (by simp [SymBool0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
  | bEx x b body =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      have hb1 := numTerm_eval_mapVar_free (numTermMapStr renS b) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymBool0.hasFreeNumVar, hy]))
      have hb2 := numTerm_eval_mapStr_free b renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymBool0.hasFreeStrVar, hW])).2.symm)
      rw [hb1.trans hb2]
      congr 1; funext m
      exact symBool0_mapVars_eval body (updateEnv renN x symN) renS (symN + 1) symS
        (updateEnv ρ₁ x m) (updateEnv ρ₂ symN m) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ↓reduceIte]
            exact Nat.lt_trans (hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_max_right _ _)))) (Nat.lt_succ_self symN))
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            simp only [updateEnv, hyx, Nat.ne_of_lt hlt, ↓reduceIte]
            exact hρ y (by simp [SymBool0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
  | ltNum a b =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pa := a.mapVars renN renS symN symS
      have ga := symNum0_mapVars_snd_ge a renN renS symN symS
      have ha := symNum0_mapVars_eval a renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      have hb := symNum0_mapVars_eval b renN renS pa.2.1 pa.2.2 ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) ga.1)
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => by
          have := hS W (by simp [SymBool0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 ga.2, this.2⟩)
      rw [ha, hb]
  | lenEq g t =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      have hg := symStr0_mapVars_eval g renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      have ht1 := numTerm_eval_mapVar_free (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymBool0.hasFreeNumVar, hy]))
      have ht2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymBool0.hasFreeStrVar, hW])).2.symm)
      rw [hg, ht1.trans ht2]
  | letNum x n body =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pn := n.mapVars renN renS symN symS
      have gn := symNum0_mapVars_snd_ge n renN renS symN symS
      have hn := symNum0_mapVars_eval n renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _))))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      rw [hn]
      set x' := pn.2.1
      set v := evalSymNum0 ρ₁ σ₁ n
      exact symBool0_mapVars_eval body (updateEnv renN x x') renS (x' + 1) pn.2.2
        (updateEnv ρ₁ x v) (updateEnv ρ₂ x' v) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))
            have hne : renN y ≠ x' := by try try dsimp only [x'] at *; try dsimp only [pn, x'] at *; omega
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymBool0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymBool0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gn.2, this.2⟩)
  | letMin x t cond body =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pc := cond.mapVars (updateEnv renN x symN) renS (symN + 1) symS
      have gc := symBool0_mapVars_snd_ge cond (updateEnv renN x symN) renS (symN + 1) symS
      have ht1 := numTerm_eval_mapVar_free (numTermMapStr renS t) renN ρ₁ ρ₂ σ₂
        (fun y hy => hρ y (by rw [numTermHasVar_numTermMapStr'] at hy; simp [SymBool0.hasFreeNumVar, hy]))
      have ht2 := numTerm_eval_mapStr_free t renS ρ₁ σ₁ σ₂
        (fun W hW => (hS W (by simp [SymBool0.hasFreeStrVar, hW])).2.symm)
      have hc : (fun m => evalSymBool0 (updateEnv ρ₂ symN m) σ₂ pc.1) =
          (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond) := by
        funext m
        exact symBool0_mapVars_eval cond (updateEnv renN x symN) renS (symN + 1) symS
          (updateEnv ρ₁ x m) (updateEnv ρ₂ symN m) σ₁ σ₂
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · simp only [updateEnv, hyx, ↓reduceIte]
              have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_left _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              try dsimp only [pc] at *
              omega)
          (fun y hy => by
            by_cases hyx : y = x
            · subst hyx; simp [updateEnv]
            · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar cond hy)
                (Nat.le_trans (Nat.le_max_left _ _)
                  (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
              have hne : renN y ≠ symN := Nat.ne_of_lt hlt
              simp only [updateEnv, hyx, hne, ↓reduceIte]
              exact hρ y (by simp [SymBool0.hasFreeNumVar, Ne.symm hyx, hy]))
          (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      rw [ht1.trans ht2, hc]
      set k := firstIdx0 (t.eval ρ₁ σ₁) (fun m => evalSymBool0 (updateEnv ρ₁ x m) σ₁ cond)
      exact symBool0_mapVars_eval body (updateEnv renN x symN) renS pc.2.1 pc.2.2
        (updateEnv ρ₁ x k) (updateEnv ρ₂ symN k) σ₁ σ₂
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp only [updateEnv, ↓reduceIte]; try dsimp only [pc] at *; omega
          · simp only [updateEnv, hyx, ↓reduceIte]
            have hlt := hNlt y (Nat.le_trans hy (Nat.le_trans (Nat.le_max_right _ _)
              (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            try dsimp only [pc] at *
            omega)
        (fun y hy => by
          by_cases hyx : y = x
          · subst hyx; simp [updateEnv]
          · have hlt := hNlt y (Nat.le_trans (symBool0_hasFreeNumVar_le_maxVar body hy)
              (Nat.le_trans (Nat.le_max_right _ _)
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
            have hne : renN y ≠ symN := Nat.ne_of_lt hlt
            simp only [updateEnv, hyx, hne, ↓reduceIte]
            exact hρ y (by simp [SymBool0.hasFreeNumVar, Ne.symm hyx, hy]))
        (fun W hW => by
          have := hS W (by simp [SymBool0.hasFreeStrVar, hW])
          exact ⟨Nat.lt_of_lt_of_le this.1 gc.2, this.2⟩)
  | letStr Z g body =>
      dsimp only [SymBool0.mapVars, evalSymBool0]
      dsimp only [SymBool0.maxVar] at hNlt
      set pg := g.mapVars renN renS symN symS
      have gg := symStr0_mapVars_snd_ge g renN renS symN symS
      have hg := symStr0_mapVars_eval g renN renS symN symS ρ₁ ρ₂ σ₁ σ₂
        (fun y hy => hNlt y (Nat.le_trans hy (Nat.le_max_left _ _)))
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => hS W (by simp [SymBool0.hasFreeStrVar, hW]))
      rw [hg]
      set Z' := pg.2.2
      set w := evalSymStr0 ρ₁ σ₁ g
      exact symBool0_mapVars_eval body renN (updateEnv renS Z Z') pg.2.1 (Z' + 1)
        ρ₁ ρ₂ (updateEnv σ₁ Z w) (updateEnv σ₂ Z' w)
        (fun y hy => Nat.lt_of_lt_of_le (hNlt y (Nat.le_trans hy (Nat.le_max_right _ _))) gg.1)
        (fun y hy => hρ y (by simp [SymBool0.hasFreeNumVar, hy]))
        (fun W hW => by
          by_cases hWZ : W = Z
          · subst hWZ; simp [updateEnv]
          · have := hS W (by simp [SymBool0.hasFreeStrVar, Ne.symm hWZ, hW])
            have hne : renS W ≠ Z' := by try try dsimp only [Z'] at *; try dsimp only [pg, Z'] at *; omega
            simp only [updateEnv, hWZ, hne, ↓reduceIte]
            exact ⟨by try dsimp only [pg, Z'] at *; omega, this.2⟩)
termination_by sizeOf e
end


end PNP.SecondOrderPHHierarchy
