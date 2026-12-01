/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.V0ExtSubstCong

/-!
# `SOFormula` De-Bruijn Canonicalization & Alpha-Equivalence Compiler (`viOfSOCanon`)

Provides de-Bruijn canonical representation (`SOCanonNum`, `SOCanonB0`, `SOCanon`) for `SOFormula`
and `SigmaB0Form`, capture-free opening/freshening congruence theorems, and the constructive
`ViProof` alpha-equivalence compiler (`viOfSOCanon`).
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace PNP.SecondOrderPHHierarchy

open PNP.ParisWilkieAC0FregeIndependence hiding Word
open PNP.BoundedDepthFregeAndInterpolation
open PNP.SecondOrderBoundedArith
open PNP.HeytingRefutationLattice hiding Word
open PNP.HeytingFPBinaryBridge

/-! ### Section 1C: `SOFormula` Alpha-Equivalence & `ViProof` String-Definition Congruence -/

/-- De-Bruijn canonical representation of `NumTerm` over both numeric and string binders. -/
inductive SOCanonNum where
  | nfvar (x : Nat)
  | nbvar (k : Nat)
  | zero
  | one
  | sfvar (X : Nat)
  | sbvar (k : Nat)
  | add (a b : SOCanonNum)
  | mul (a b : SOCanonNum)
  deriving DecidableEq

/-- Push a bound variable `x` to index `0` in a de-Bruijn variable map. -/
def pushDBEnv (x : Nat) (env : Nat → Option Nat) (y : Nat) : Option Nat :=
  if y = x then some 0 else (env y).map Nat.succ

/-- Canonicalize a `NumTerm` to de-Bruijn form under numeric/string maps. -/
def toSOCanonNum (envN envS : Nat → Option Nat) : NumTerm → SOCanonNum
  | .var x => match envN x with | some k => .nbvar k | none => .nfvar x
  | .zero => .zero
  | .one => .one
  | .len X => match envS X with | some k => .sbvar k | none => .sfvar X
  | .add a b => .add (toSOCanonNum envN envS a) (toSOCanonNum envN envS b)
  | .mul a b => .mul (toSOCanonNum envN envS a) (toSOCanonNum envN envS b)

/-- De-Bruijn canonical representation of `SigmaB0Form`. -/
inductive SOCanonB0 where
  | eq (a b : SOCanonNum)
  | le (a b : SOCanonNum)
  | lt (a b : SOCanonNum)
  | mem (t : SOCanonNum) (X : Option Nat) (Xraw : Nat)
  | const (b : Bool)
  | neg (φ : SOCanonB0)
  | and (φ ψ : SOCanonB0)
  | or (φ ψ : SOCanonB0)
  | bAll (b : SOCanonNum) (φ : SOCanonB0)
  | bEx (b : SOCanonNum) (φ : SOCanonB0)
  deriving DecidableEq

/-- Canonicalize a `SigmaB0Form` to de-Bruijn form under numeric/string maps. -/
def toSOCanonB0 (envN envS : Nat → Option Nat) : SigmaB0Form → SOCanonB0
  | .eq a b => .eq (toSOCanonNum envN envS a) (toSOCanonNum envN envS b)
  | .le a b => .le (toSOCanonNum envN envS a) (toSOCanonNum envN envS b)
  | .lt a b => .lt (toSOCanonNum envN envS a) (toSOCanonNum envN envS b)
  | .mem t X =>
      match envS X with
      | some k => .mem (toSOCanonNum envN envS t) (some k) 0
      | none => .mem (toSOCanonNum envN envS t) none X
  | .const b => .const b
  | .neg φ => .neg (toSOCanonB0 envN envS φ)
  | .and φ ψ => .and (toSOCanonB0 envN envS φ) (toSOCanonB0 envN envS ψ)
  | .or φ ψ => .or (toSOCanonB0 envN envS φ) (toSOCanonB0 envN envS ψ)
  | .bAll x b φ => .bAll (toSOCanonNum envN envS b) (toSOCanonB0 (pushDBEnv x envN) envS φ)
  | .bEx x b φ => .bEx (toSOCanonNum envN envS b) (toSOCanonB0 (pushDBEnv x envN) envS φ)

/-- De-Bruijn canonical representation of `SOFormula`. -/
inductive SOCanon where
  | s0 (φ : SOCanonB0)
  | neg (φ : SOCanon)
  | and (φ ψ : SOCanon)
  | or (φ ψ : SOCanon)
  | imp (φ ψ : SOCanon)
  | bAll (b : SOCanonNum) (φ : SOCanon)
  | bEx (b : SOCanonNum) (φ : SOCanon)
  | exStr (t : SOCanonNum) (φ : SOCanon)
  | allStr (t : SOCanonNum) (φ : SOCanon)
  deriving DecidableEq

/-- Canonicalize an `SOFormula` to de-Bruijn form under numeric/string maps. -/
def toSOCanonSO (envN envS : Nat → Option Nat) : SOFormula → SOCanon
  | .s0 φ => .s0 (toSOCanonB0 envN envS φ)
  | .neg φ => .neg (toSOCanonSO envN envS φ)
  | .and φ ψ => .and (toSOCanonSO envN envS φ) (toSOCanonSO envN envS ψ)
  | .or φ ψ => .or (toSOCanonSO envN envS φ) (toSOCanonSO envN envS ψ)
  | .imp φ ψ => .imp (toSOCanonSO envN envS φ) (toSOCanonSO envN envS ψ)
  | .bAll x b φ => .bAll (toSOCanonNum envN envS b) (toSOCanonSO (pushDBEnv x envN) envS φ)
  | .bEx x b φ => .bEx (toSOCanonNum envN envS b) (toSOCanonSO (pushDBEnv x envN) envS φ)
  | .exStr X t φ => .exStr (toSOCanonNum envN envS t) (toSOCanonSO envN (pushDBEnv X envS) φ)
  | .allStr X t φ => .allStr (toSOCanonNum envN envS t) (toSOCanonSO envN (pushDBEnv X envS) φ)

/-- Quantifier/connective structural depth of an `SOFormula`. -/
def SOFormula.soQDepth : SOFormula → Nat
  | .s0 _ => 0
  | .neg φ => φ.soQDepth + 1
  | .and φ ψ | .or φ ψ | .imp φ ψ => max φ.soQDepth ψ.soQDepth + 1
  | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => φ.soQDepth + 1

/-- `SOFormula.freshen` preserves `soQDepth`. -/
theorem soQDepth_freshen (renN renS : Nat → Nat) :
    ∀ (φ : SOFormula) (nN nS : Nat), (φ.freshen renN renS nN nS).1.soQDepth = φ.soQDepth
  | .s0 _, _, _ => rfl
  | .neg φ, nN, nS => congrArg (· + 1) (soQDepth_freshen renN renS φ nN nS)
  | .and φ ψ, nN, nS | .or φ ψ, nN, nS | .imp φ ψ, nN, nS => by
      dsimp only [SOFormula.freshen, SOFormula.soQDepth]
      rw [soQDepth_freshen renN renS φ nN nS, soQDepth_freshen renN renS ψ _ _]
  | .bAll x _ φ, nN, nS | .bEx x _ φ, nN, nS => by
      dsimp only [SOFormula.freshen, SOFormula.soQDepth]
      exact congrArg (· + 1) (soQDepth_freshen (updateEnv renN x nN) renS φ (nN + 1) nS)
  | .exStr X _ φ, nN, nS | .allStr X _ φ, nN, nS => by
      dsimp only [SOFormula.freshen, SOFormula.soQDepth]
      exact congrArg (· + 1) (soQDepth_freshen renN (updateEnv renS X nS) φ nN (nS + 1))

/-- `SOFormula.substNumRaw` preserves `soQDepth`. -/
theorem soQDepth_substNumRaw (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNumRaw x s).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (soQDepth_substNumRaw x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.soQDepth]
      rw [soQDepth_substNumRaw x s φ, soQDepth_substNumRaw x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNumRaw, SOFormula.soQDepth]
      by_cases hy : y = x <;> simp [hy, soQDepth_substNumRaw x s φ]
  | .exStr _ _ φ | .allStr _ _ φ =>
      congrArg (· + 1) (soQDepth_substNumRaw x s φ)

/-- `SOFormula.substNum` preserves `soQDepth`. -/
theorem soQDepth_substNum (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNum x s).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (soQDepth_substNum x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNum, SOFormula.soQDepth]
      rw [soQDepth_substNum x s φ, soQDepth_substNum x s ψ]
  | .bAll _ _ φ | .bEx _ _ φ => by
      dsimp only [SOFormula.substNum]
      split_ifs
      · rfl
      · dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNumRaw, soQDepth_freshen]
      · dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNum x s φ]
  | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substNum]
      split_ifs
      · dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNumRaw, soQDepth_freshen]
      · dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNum x s φ]

/-- `SOFormula.renameStr` preserves `soQDepth`. -/
theorem soQDepth_renameStr (Y Z : Nat) :
    ∀ φ : SOFormula, (φ.renameStr Y Z).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (soQDepth_renameStr Y Z φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.renameStr, SOFormula.soQDepth]
      rw [soQDepth_renameStr Y Z φ, soQDepth_renameStr Y Z ψ]
  | .bAll _ _ φ | .bEx _ _ φ => congrArg (· + 1) (soQDepth_renameStr Y Z φ)
  | .exStr W _ φ | .allStr W _ φ => by
      dsimp only [SOFormula.renameStr, SOFormula.soQDepth]
      by_cases hW : W = Y <;> simp [hW, soQDepth_renameStr Y Z φ]

/-- `SOFormula.substStrRaw` preserves `soQDepth`. -/
theorem soQDepth_substStrRaw (Y : Nat) (F : SigmaB0StrDef) :
    ∀ φ : SOFormula, (φ.substStrRaw Y F).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (soQDepth_substStrRaw Y F φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.soQDepth]
      rw [soQDepth_substStrRaw Y F φ, soQDepth_substStrRaw Y F ψ]
  | .bAll _ _ φ | .bEx _ _ φ => congrArg (· + 1) (soQDepth_substStrRaw Y F φ)
  | .exStr W _ φ | .allStr W _ φ => by
      dsimp only [SOFormula.substStrRaw, SOFormula.soQDepth]
      by_cases hW : W = Y <;> simp [hW, soQDepth_substStrRaw Y F φ]

/-- `SOFormula.substStr` preserves `soQDepth`. -/
theorem soQDepth_substStr (Y : Nat) (F : SigmaB0StrDef) :
    ∀ φ : SOFormula, (φ.substStr Y F).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ | .and φ _ | .or φ _ | .imp φ _ | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substStr]
      rw [soQDepth_substStrRaw, soQDepth_freshen]

private theorem numTerm_toSOCanon_evalSub :
    ∀ (t₁ t₂ : NumTerm) (env₁ env₂ : Nat → Option Nat) (s₁ s₂ : Nat → NumTerm),
      toSOCanonNum env₁ (fun _ => none) t₁ = toSOCanonNum env₂ (fun _ => none) t₂ →
      (∀ x ≤ t₁.maxVar, env₁ x = none → env₂ x = none →
        ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ x ≤ t₁.maxVar, ∀ y ≤ t₂.maxVar, ∀ k,
        env₁ x = some k → env₂ y = some k → ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ y).evalLen ρ L) →
      ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂ := by
  intro t₁
  induction t₁ with
  | var x =>
      intro t₂ env₁ env₂ s₁ s₂ h hfree hbound ρ L
      cases t₂ <;> dsimp only [toSOCanonNum] at h
      · rename_i y
        cases h1 : env₁ x <;> cases h2 : env₂ y <;> simp only [h1, h2] at h
        · simp only [SOCanonNum.nfvar.injEq] at h
          have h2' : env₂ x = none := h ▸ h2
          have := hfree x (Nat.le_refl _) h1 h2' ρ L
          simpa [evalSub, NumTerm.evalLen, h] using this
        · cases h
        · cases h
        · simp only [SOCanonNum.nbvar.injEq] at h; subst h
          exact hbound x (Nat.le_refl _) y (Nat.le_refl _) _ h1 h2 ρ L
      all_goals cases h1 : env₁ x <;> simp [h1] at h
  | zero =>
      intro t₂ _ env₂ _ _ h _ _ _ _
      cases t₂ with
      | var u => cases h2 : env₂ u <;> simp only [toSOCanonNum, h2] at h <;> cases h
      | zero => rfl
      | one | len _ | add _ _ | mul _ _ => simp only [toSOCanonNum] at h; cases h
  | one =>
      intro t₂ _ env₂ _ _ h _ _ _ _
      cases t₂ with
      | var u => cases h2 : env₂ u <;> simp only [toSOCanonNum, h2] at h <;> cases h
      | one => rfl
      | zero | len _ | add _ _ | mul _ _ => simp only [toSOCanonNum] at h; cases h
  | len X =>
      intro t₂ _ env₂ _ _ h _ _ _ _
      cases t₂ with
      | var u => cases h2 : env₂ u <;> simp only [toSOCanonNum, h2] at h <;> cases h
      | len Y => simp only [toSOCanonNum, SOCanonNum.sfvar.injEq] at h; subst h; rfl
      | zero | one | add _ _ | mul _ _ => simp only [toSOCanonNum] at h; cases h
  | add a₁ b₁ iha ihb =>
      intro t₂ env₁ env₂ s₁ s₂ h hfree hbound ρ L
      cases t₂ with
      | var u => cases h2 : env₂ u <;> simp only [toSOCanonNum, h2] at h <;> cases h
      | add a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.add.injEq] at h
          have h1 := iha a₂ env₁ env₂ s₁ s₂ h.1
            (fun x hx => hfree x (by dsimp [NumTerm.maxVar]; omega))
            (fun x hx y hy => hbound x (by dsimp [NumTerm.maxVar]; omega) y (by dsimp [NumTerm.maxVar]; omega)) ρ L
          have h2 := ihb b₂ env₁ env₂ s₁ s₂ h.2
            (fun x hx => hfree x (by dsimp [NumTerm.maxVar]; omega))
            (fun x hx y hy => hbound x (by dsimp [NumTerm.maxVar]; omega) y (by dsimp [NumTerm.maxVar]; omega)) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢
          rw [h1, h2]
      | zero | one | len _ | mul _ _ => simp only [toSOCanonNum] at h; cases h
  | mul a₁ b₁ iha ihb =>
      intro t₂ env₁ env₂ s₁ s₂ h hfree hbound ρ L
      cases t₂ with
      | var u => cases h2 : env₂ u <;> simp only [toSOCanonNum, h2] at h <;> cases h
      | mul a₂ b₂ =>
          simp only [toSOCanonNum, SOCanonNum.mul.injEq] at h
          have h1 := iha a₂ env₁ env₂ s₁ s₂ h.1
            (fun x hx => hfree x (by dsimp [NumTerm.maxVar]; omega))
            (fun x hx y hy => hbound x (by dsimp [NumTerm.maxVar]; omega) y (by dsimp [NumTerm.maxVar]; omega)) ρ L
          have h2 := ihb b₂ env₁ env₂ s₁ s₂ h.2
            (fun x hx => hfree x (by dsimp [NumTerm.maxVar]; omega))
            (fun x hx y hy => hbound x (by dsimp [NumTerm.maxVar]; omega) y (by dsimp [NumTerm.maxVar]; omega)) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢
          rw [h1, h2]
      | zero | one | len _ | add _ _ => simp only [toSOCanonNum] at h; cases h

/-- Equal canonical `SOCanonB0` representations share arithmetic shape. -/
theorem b0Canon_eq_implies_sameArithShape :
    ∀ (φ₁ φ₂ : SigmaB0Form) (env₁ env₂ : Nat → Option Nat) (s₁ s₂ : Nat → NumTerm),
      toSOCanonB0 env₁ (fun _ => none) φ₁ = toSOCanonB0 env₂ (fun _ => none) φ₂ →
      (∀ x ≤ φ₁.maxVar, env₁ x = none → env₂ x = none →
        ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ x ≤ φ₁.maxVar, ∀ y ≤ φ₂.maxVar, ∀ k,
        env₁ x = some k → env₂ y = some k → ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ y).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ φ₁ φ₂ := by
  intro φ₁
  induction φ₁ with
  | eq a₁ b₁ =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.eq.injEq] at heq
      intro ρ L _
      rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L,
        numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ heq.2
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L]
  | le a₁ b₁ =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.le.injEq] at heq
      intro ρ L _
      rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L,
        numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ heq.2
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L]
  | lt a₁ b₁ =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanonB0.lt.injEq] at heq
      intro ρ L _
      rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L,
        numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ heq.2
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L]
  | mem t₁ X₁ =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i t₂ X₂; simp only [SOCanonB0.mem.injEq] at heq
      exact ⟨heq.2.2, fun ρ L _ => numTerm_toSOCanon_evalSub t₁ t₂ env₁ env₂ s₁ s₂ heq.1
        (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
        (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
          y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L⟩
  | const b₁ =>
      intro φ₂ _ _ _ _ heq _ _
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      simp only [SOCanonB0.const.injEq] at heq; exact heq
  | neg _ ih =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      simp only [SOCanonB0.neg.injEq] at heq; exact ih _ env₁ env₂ s₁ s₂ heq hfree hbound
  | and _ _ ih1 ih2 =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      simp only [SOCanonB0.and.injEq] at heq
      exact ⟨ih1 _ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar]; omega) y (by dsimp [SigmaB0Form.maxVar]; omega)),
        ih2 _ env₁ env₂ s₁ s₂ heq.2
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar]; omega) y (by dsimp [SigmaB0Form.maxVar]; omega))⟩
  | or _ _ ih1 ih2 =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      simp only [SOCanonB0.or.injEq] at heq
      exact ⟨ih1 _ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar]; omega) y (by dsimp [SigmaB0Form.maxVar]; omega)),
        ih2 _ env₁ env₂ s₁ s₂ heq.2
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar]; omega) y (by dsimp [SigmaB0Form.maxVar]; omega))⟩
  | bAll x₁ b₁ body₁ ih =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i x₂ b₂ body₂; simp only [SOCanonB0.bAll.injEq] at heq
      refine ⟨fun ρ L _ => numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L, fun arg => ?_⟩
      refine ih body₂ (pushDBEnv x₁ env₁) (pushDBEnv x₂ env₂)
        (updateEnv s₁ x₁ arg) (updateEnv s₂ x₂ arg) heq.2 ?_ ?_
      · intro u hu h1 h2 ρ L
        by_cases hux : u = x₁
        · simp [pushDBEnv, hux] at h1
        · by_cases hvx : u = x₂
          · simp [pushDBEnv, hvx] at h2
          · simp only [pushDBEnv, hux, hvx, ↓reduceIte] at h1 h2
            cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
            cases e2 : env₂ u <;> rw [e2] at h2 <;> simp at h2
            simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
            exact hfree u (by dsimp [SigmaB0Form.maxVar]; omega) e1 e2 ρ L
      · intro u hu v hv k h1 h2 ρ L
        by_cases hux : u = x₁ <;> by_cases hvx : v = x₂
        · subst hux hvx; simp only [updateEnv_same]
        · simp [pushDBEnv, hux] at h1; cases h1
          simp only [pushDBEnv, hvx, ↓reduceIte] at h2
          cases e2 : env₂ v <;> rw [e2] at h2 <;> simp at h2
        · simp [pushDBEnv, hvx] at h2; cases h2
          simp only [pushDBEnv, hux, ↓reduceIte] at h1
          cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
        · simp only [pushDBEnv, hux, hvx, ↓reduceIte] at h1 h2
          cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
          cases e2 : env₂ v <;> rw [e2] at h2 <;> simp at h2
          have hveq : _ = _ := Nat.succ.inj (h1.trans h2.symm)
          rw [← hveq] at e2
          simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
          exact hbound u (by dsimp [SigmaB0Form.maxVar]; omega) v (by dsimp [SigmaB0Form.maxVar]; omega) _ e1 e2 ρ L
  | bEx x₁ b₁ body₁ ih =>
      intro φ₂ env₁ env₂ s₁ s₂ heq hfree hbound
      cases φ₂ <;> simp only [toSOCanonB0] at heq <;> try contradiction
      rename_i x₂ b₂ body₂; simp only [SOCanonB0.bEx.injEq] at heq
      refine ⟨fun ρ L _ => numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ heq.1
          (fun x hx => hfree x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega))
          (fun x hx y hy => hbound x (by dsimp [SigmaB0Form.maxVar] at hx ⊢; omega)
            y (by dsimp [SigmaB0Form.maxVar] at hy ⊢; omega)) ρ L, fun arg => ?_⟩
      refine ih body₂ (pushDBEnv x₁ env₁) (pushDBEnv x₂ env₂)
        (updateEnv s₁ x₁ arg) (updateEnv s₂ x₂ arg) heq.2 ?_ ?_
      · intro u hu h1 h2 ρ L
        by_cases hux : u = x₁
        · simp [pushDBEnv, hux] at h1
        · by_cases hvx : u = x₂
          · simp [pushDBEnv, hvx] at h2
          · simp only [pushDBEnv, hux, hvx, ↓reduceIte] at h1 h2
            cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
            cases e2 : env₂ u <;> rw [e2] at h2 <;> simp at h2
            simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
            exact hfree u (by dsimp [SigmaB0Form.maxVar]; omega) e1 e2 ρ L
      · intro u hu v hv k h1 h2 ρ L
        by_cases hux : u = x₁ <;> by_cases hvx : v = x₂
        · subst hux hvx; simp only [updateEnv_same]
        · simp [pushDBEnv, hux] at h1; cases h1
          simp only [pushDBEnv, hvx, ↓reduceIte] at h2
          cases e2 : env₂ v <;> rw [e2] at h2 <;> simp at h2
        · simp [pushDBEnv, hvx] at h2; cases h2
          simp only [pushDBEnv, hux, ↓reduceIte] at h1
          cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
        · simp only [pushDBEnv, hux, hvx, ↓reduceIte] at h1 h2
          cases e1 : env₁ u <;> rw [e1] at h1 <;> simp at h1
          cases e2 : env₂ v <;> rw [e2] at h2 <;> simp at h2
          have hveq : _ = _ := Nat.succ.inj (h1.trans h2.symm)
          rw [← hveq] at e2
          simp only [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
          exact hbound u (by dsimp [SigmaB0Form.maxVar]; omega) v (by dsimp [SigmaB0Form.maxVar]; omega) _ e1 e2 ρ L

/-- Canonicalization under empty environments is injective on `NumTerm`. -/
theorem toSOCanonNum_none_inj {t₁ t₂ : NumTerm}
    (h : toSOCanonNum (fun _ => none) (fun _ => none) t₁ =
         toSOCanonNum (fun _ => none) (fun _ => none) t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | var x =>
      cases t₂ with
      | var _ => simp only [toSOCanonNum, SOCanonNum.nfvar.injEq] at h; subst h; rfl
      | _ => simp only [toSOCanonNum] at h; cases h
  | zero =>
      cases t₂ with
      | zero => rfl
      | _ => simp only [toSOCanonNum] at h; cases h
  | one =>
      cases t₂ with
      | one => rfl
      | _ => simp only [toSOCanonNum] at h; cases h
  | len X =>
      cases t₂ with
      | len _ => simp only [toSOCanonNum, SOCanonNum.sfvar.injEq] at h; subst h; rfl
      | _ => simp only [toSOCanonNum] at h; cases h
  | add _ _ ih1 ih2 =>
      cases t₂ with
      | add _ _ => simp only [toSOCanonNum, SOCanonNum.add.injEq] at h; rw [ih1 h.1, ih2 h.2]
      | _ => simp only [toSOCanonNum] at h; cases h
  | mul _ _ ih1 ih2 =>
      cases t₂ with
      | mul _ _ => simp only [toSOCanonNum, SOCanonNum.mul.injEq] at h; rw [ih1 h.1, ih2 h.2]
      | _ => simp only [toSOCanonNum] at h; cases h

private theorem toSOCanonNum_mapVar (renN : Nat → Nat) :
    ∀ (t : NumTerm) (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y ≤ t.maxVar, envN₁ (renN y) = envN₂ y ∧ (envN₂ y = none → renN y = y)) →
      toSOCanonNum envN₁ envS (t.mapVar renN) = toSOCanonNum envN₂ envS t
  | .var x, envN₁, envN₂, _, hN => by
      dsimp only [NumTerm.mapVar, toSOCanonNum]
      have ⟨h1, h2⟩ := hN x (Nat.le_refl _)
      cases he : envN₂ x <;> simp only [h1, he]
      rw [h2 he]
  | .zero, _, _, _, _ | .one, _, _, _, _ | .len _, _, _, _, _ => rfl
  | .add a b, envN₁, envN₂, envS, hN | .mul a b, envN₁, envN₂, envS, hN => by
      dsimp only [NumTerm.mapVar, toSOCanonNum]
      rw [toSOCanonNum_mapVar renN a envN₁ envN₂ envS (fun y hy => hN y (by dsimp [NumTerm.maxVar]; omega)),
        toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (by dsimp [NumTerm.maxVar]; omega))]

private theorem toSOCanonNum_mapStr (renS : Nat → Nat) :
    ∀ (t : NumTerm) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X ≤ numTermMaxStrVar t, envS₁ (renS X) = envS₂ X ∧ (envS₂ X = none → renS X = X)) →
      toSOCanonNum envN envS₁ (numTermMapStr renS t) = toSOCanonNum envN envS₂ t
  | .var _, _, _, _, _ | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len X, _, envS₁, envS₂, hS => by
      dsimp only [numTermMapStr, toSOCanonNum]
      have ⟨h1, h2⟩ := hS X (Nat.le_refl _)
      cases he : envS₂ X <;> simp only [h1, he]
      rw [h2 he]
  | .add a b, envN, envS₁, envS₂, hS | .mul a b, envN, envS₁, envS₂, hS => by
      dsimp only [numTermMapStr, toSOCanonNum]
      rw [toSOCanonNum_mapStr renS a envN envS₁ envS₂ (fun X hX => hS X (by dsimp [numTermMaxStrVar]; omega)),
        toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (by dsimp [numTermMaxStrVar]; omega))]

private theorem b0Freshen_le_snd (ren : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n : Nat), n ≤ (SigmaB0Form.freshen ren n φ).2
  | .eq _ _, _ | .le _ _, _ | .lt _ _, _ | .mem _ _, _ | .const _, _ => Nat.le_refl _
  | .neg φ, n => b0Freshen_le_snd ren φ n
  | .and φ ψ, n | .or φ ψ, n =>
      Nat.le_trans (b0Freshen_le_snd ren φ n) (b0Freshen_le_snd ren ψ _)
  | .bAll x _ φ, n | .bEx x _ φ, n =>
      Nat.le_trans (Nat.le_succ n) (b0Freshen_le_snd (updateEnv ren x n) φ (n + 1))

private theorem toSOCanonB0_mapStr (renS : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X ≤ sigmaB0MaxStrVar φ, envS₁ (renS X) = envS₂ X ∧ (envS₂ X = none → renS X = X)) →
      toSOCanonB0 envN envS₁ (sigmaB0MapStr renS φ) = toSOCanonB0 envN envS₂ φ
  | .eq a b, envN, envS₁, envS₂, hS
  | .le a b, envN, envS₁, envS₂, hS
  | .lt a b, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      rw [toSOCanonNum_mapStr renS a envN envS₁ envS₂ (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega)),
        toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega))]
  | .mem t X, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      have ⟨h1, h2⟩ := hS X (by dsimp [sigmaB0MaxStrVar]; omega)
      rw [toSOCanonNum_mapStr renS t envN envS₁ envS₂ (fun U hU => hS U (by dsimp [sigmaB0MaxStrVar]; omega))]
      cases he : envS₂ X <;> simp only [h1, he]
      rw [h2 he]
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN, envS₁, envS₂, hS =>
      congrArg SOCanonB0.neg (toSOCanonB0_mapStr renS φ envN envS₁ envS₂ hS)
  | .and φ ψ, envN, envS₁, envS₂, hS | .or φ ψ, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      rw [toSOCanonB0_mapStr renS φ envN envS₁ envS₂ (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega)),
        toSOCanonB0_mapStr renS ψ envN envS₁ envS₂ (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega))]
  | .bAll x b φ, envN, envS₁, envS₂, hS | .bEx x b φ, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      rw [toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega)),
        toSOCanonB0_mapStr renS φ (pushDBEnv x envN) envS₁ envS₂
          (fun X hX => hS X (by dsimp [sigmaB0MaxStrVar]; omega))]

/-- Canonicalization `toSOCanonB0` commutes with capture-avoiding `freshen`. -/
theorem toSOCanonB0_freshen :
    ∀ (φ : SigmaB0Form) (renN : Nat → Nat) (nN : Nat)
      (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y ≤ φ.maxVar, renN y < nN) →
      (∀ y ≤ φ.maxVar, envN₁ (renN y) = envN₂ y ∧ (envN₂ y = none → renN y = y)) →
      (∀ y k, envN₁ y = some k → y < nN) →
      toSOCanonB0 envN₁ envS (SigmaB0Form.freshen renN nN φ).1 = toSOCanonB0 envN₂ envS φ
  | .eq a b, renN, _, envN₁, envN₂, envS, _, hN, _
  | .le a b, renN, _, envN₁, envN₂, envS, _, hN, _
  | .lt a b, renN, _, envN₁, envN₂, envS, _, hN, _ => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      rw [toSOCanonNum_mapVar renN a envN₁ envN₂ envS (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega)),
        toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega))]
  | .mem t X, renN, _, envN₁, envN₂, envS, _, hN, _ => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      cases envS X <;> simp only [toSOCanonNum_mapVar renN t envN₁ envN₂ envS
        (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega))]
  | .const _, _, _, _, _, _, _, _, _ => rfl
  | .neg φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb =>
      congrArg SOCanonB0.neg (toSOCanonB0_freshen φ renN nN envN₁ envN₂ envS hlt hN hb)
  | .and φ ψ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb
  | .or φ ψ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      have hfst : nN ≤ (SigmaB0Form.freshen renN nN φ).2 := b0Freshen_le_snd renN φ nN
      rw [toSOCanonB0_freshen φ renN nN envN₁ envN₂ envS
          (fun y hy => hlt y (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega)) hb,
        toSOCanonB0_freshen ψ renN _ envN₁ envN₂ envS
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (by dsimp [SigmaB0Form.maxVar]; omega)) hfst)
          (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega))
          (fun y k hy => Nat.lt_of_lt_of_le (hb y k hy) hfst)]
  | .bAll x b φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb
  | .bEx x b φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      rw [toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (by dsimp [SigmaB0Form.maxVar]; omega))]
      congr 1
      refine toSOCanonB0_freshen φ (updateEnv renN x nN) (nN + 1)
        (pushDBEnv nN envN₁) (pushDBEnv x envN₂) envS ?_ ?_ ?_
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv_same]
        · simp only [updateEnv_ne _ _ hyx]; exact Nat.lt_succ_of_lt (hlt y (by dsimp [SigmaB0Form.maxVar]; omega))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [pushDBEnv, updateEnv_same]
        · simp only [updateEnv_ne _ _ hyx]
          have hne : renN y ≠ nN := Nat.ne_of_lt (hlt y (by dsimp [SigmaB0Form.maxVar]; omega))
          have ⟨h1, h2⟩ := hN y (by dsimp [SigmaB0Form.maxVar]; omega)
          refine ⟨by simp [pushDBEnv, hne, hyx, h1], fun hnone => ?_⟩
          simp only [pushDBEnv, hyx, ↓reduceIte] at hnone
          cases e2 : envN₂ y <;> rw [e2] at hnone <;> simp at hnone
          exact h2 e2
      · intro y k hk
        by_cases hyn : y = nN
        · omega
        · simp only [pushDBEnv, hyn, ↓reduceIte] at hk
          cases hk' : envN₁ y <;> rw [hk'] at hk <;> simp at hk
          exact Nat.lt_succ_of_lt (hb y _ hk')

/-- `SOFormula.freshen` never decreases fresh-variable counters. -/
theorem soFreshen_le_snd (renN renS : Nat → Nat) :
    ∀ (φ : SOFormula) (nN nS : Nat),
      nN ≤ (φ.freshen renN renS nN nS).2.1 ∧ nS ≤ (φ.freshen renN renS nN nS).2.2
  | .s0 ψ, nN, nS => ⟨b0Freshen_le_snd renN (sigmaB0MapStr renS ψ) nN, Nat.le_refl _⟩
  | .neg φ, nN, nS => soFreshen_le_snd renN renS φ nN nS
  | .and φ ψ, nN, nS | .or φ ψ, nN, nS | .imp φ ψ, nN, nS => by
      have h1 := soFreshen_le_snd renN renS φ nN nS
      have h2 := soFreshen_le_snd renN renS ψ (φ.freshen renN renS nN nS).2.1 (φ.freshen renN renS nN nS).2.2
      exact ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
  | .bAll x _ φ, nN, nS | .bEx x _ φ, nN, nS => by
      have h := soFreshen_le_snd (updateEnv renN x nN) renS φ (nN + 1) nS
      exact ⟨Nat.le_trans (Nat.le_succ _) h.1, h.2⟩
  | .exStr X _ φ, nN, nS | .allStr X _ φ, nN, nS => by
      have h := soFreshen_le_snd renN (updateEnv renS X nS) φ nN (nS + 1)
      exact ⟨h.1, Nat.le_trans (Nat.le_succ _) h.2⟩

/-- Canonicalization `toSOCanonSO` commutes with capture-avoiding `freshen`. -/
theorem toSOCanonSO_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nN nS : Nat)
      (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      (∀ y ≤ φ.maxNumVar, renN y < nN) →
      (∀ y ≤ φ.maxNumVar, envN₁ (renN y) = envN₂ y ∧ (envN₂ y = none → renN y = y)) →
      (∀ y k, envN₁ y = some k → y < nN) →
      (∀ X ≤ φ.maxStrVar, renS X < nS) →
      (∀ X ≤ φ.maxStrVar, envS₁ (renS X) = envS₂ X ∧ (envS₂ X = none → renS X = X)) →
      (∀ X k, envS₁ X = some k → X < nS) →
      toSOCanonSO envN₁ envS₁ (φ.freshen renN renS nN nS).1 = toSOCanonSO envN₂ envS₂ φ
  | .s0 ψ, renN, renS, nN, _, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, _, hS, _ => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      congr 1
      rw [toSOCanonB0_freshen (sigmaB0MapStr renS ψ) renN nN envN₁ envN₂ envS₁
          (fun y hy => hltN y (by rw [sigmaB0MapStr_maxVar] at hy; exact hy))
          (fun y hy => hN y (by rw [sigmaB0MapStr_maxVar] at hy; exact hy)) hbN,
        toSOCanonB0_mapStr renS ψ envN₂ envS₁ envS₂ hS]
  | .neg φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS =>
      congrArg SOCanon.neg
        (toSOCanonSO_freshen φ renN renS nN nS envN₁ envN₂ envS₁ envS₂ hltN hN hbN hltS hS hbS)
  | .and φ ψ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .or φ ψ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .imp φ ψ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      have hge := soFreshen_le_snd renN renS φ nN nS
      rw [toSOCanonSO_freshen φ renN renS nN nS envN₁ envN₂ envS₁ envS₂
          (fun y hy => hltN y (by dsimp [SOFormula.maxNumVar]; omega))
          (fun y hy => hN y (by dsimp [SOFormula.maxNumVar]; omega)) hbN
          (fun X hX => hltS X (by dsimp [SOFormula.maxStrVar]; omega))
          (fun X hX => hS X (by dsimp [SOFormula.maxStrVar]; omega)) hbS,
        toSOCanonSO_freshen ψ renN renS _ _ envN₁ envN₂ envS₁ envS₂
          (fun y hy => Nat.lt_of_lt_of_le (hltN y (by dsimp [SOFormula.maxNumVar]; omega)) hge.1)
          (fun y hy => hN y (by dsimp [SOFormula.maxNumVar]; omega))
          (fun y k hy => Nat.lt_of_lt_of_le (hbN y k hy) hge.1)
          (fun X hX => Nat.lt_of_lt_of_le (hltS X (by dsimp [SOFormula.maxStrVar]; omega)) hge.2)
          (fun X hX => hS X (by dsimp [SOFormula.maxStrVar]; omega))
          (fun X k hX => Nat.lt_of_lt_of_le (hbS X k hX) hge.2)]
  | .bAll x b φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .bEx x b φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      rw [toSOCanonNum_mapVar renN (numTermMapStr renS b) envN₁ envN₂ envS₁
          (fun y hy => hN y (by rw [numTermMapStr_maxVar] at hy; dsimp [SOFormula.maxNumVar]; omega)),
        toSOCanonNum_mapStr renS b envN₂ envS₁ envS₂
          (fun X hX => hS X (by dsimp [SOFormula.maxStrVar]; omega))]
      congr 1
      refine toSOCanonSO_freshen φ (updateEnv renN x nN) renS (nN + 1) nS
        (pushDBEnv nN envN₁) (pushDBEnv x envN₂) envS₁ envS₂ ?_ ?_ ?_
        (fun X hX => hltS X (by dsimp [SOFormula.maxStrVar]; omega))
        (fun X hX => hS X (by dsimp [SOFormula.maxStrVar]; omega)) hbS
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [updateEnv_same]
        · simp only [updateEnv_ne _ _ hyx]; exact Nat.lt_succ_of_lt (hltN y (by dsimp [SOFormula.maxNumVar]; omega))
      · intro y hy
        by_cases hyx : y = x
        · subst hyx; simp [pushDBEnv, updateEnv_same]
        · simp only [updateEnv_ne _ _ hyx]
          have hne : renN y ≠ nN := Nat.ne_of_lt (hltN y (by dsimp [SOFormula.maxNumVar]; omega))
          have ⟨h1, h2⟩ := hN y (by dsimp [SOFormula.maxNumVar]; omega)
          refine ⟨by simp [pushDBEnv, hne, hyx, h1], fun hnone => ?_⟩
          simp only [pushDBEnv, hyx, ↓reduceIte] at hnone
          cases e2 : envN₂ y <;> rw [e2] at hnone <;> simp at hnone
          exact h2 e2
      · intro y k hk
        by_cases hyn : y = nN
        · omega
        · simp only [pushDBEnv, hyn, ↓reduceIte] at hk
          cases hk' : envN₁ y <;> rw [hk'] at hk <;> simp at hk
          exact Nat.lt_succ_of_lt (hbN y _ hk')
  | .exStr X t φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .allStr X t φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      rw [toSOCanonNum_mapVar renN (numTermMapStr renS t) envN₁ envN₂ envS₁
          (fun y hy => hN y (by rw [numTermMapStr_maxVar] at hy; dsimp [SOFormula.maxNumVar]; omega)),
        toSOCanonNum_mapStr renS t envN₂ envS₁ envS₂
          (fun X' hX' => hS X' (by dsimp [SOFormula.maxStrVar]; omega))]
      congr 1
      refine toSOCanonSO_freshen φ renN (updateEnv renS X nS) nN (nS + 1)
        envN₁ envN₂ (pushDBEnv nS envS₁) (pushDBEnv X envS₂)
        (fun y hy => hltN y (by dsimp [SOFormula.maxNumVar]; omega))
        (fun y hy => hN y (by dsimp [SOFormula.maxNumVar]; omega)) hbN ?_ ?_ ?_
      · intro U hU
        by_cases hUX : U = X
        · subst hUX; simp [updateEnv_same]
        · simp only [updateEnv_ne _ _ hUX]; exact Nat.lt_succ_of_lt (hltS U (by dsimp [SOFormula.maxStrVar]; omega))
      · intro U hU
        by_cases hUX : U = X
        · subst hUX; simp [pushDBEnv, updateEnv_same]
        · simp only [updateEnv_ne _ _ hUX]
          have hne : renS U ≠ nS := Nat.ne_of_lt (hltS U (by dsimp [SOFormula.maxStrVar]; omega))
          have ⟨h1, h2⟩ := hS U (by dsimp [SOFormula.maxStrVar]; omega)
          refine ⟨by simp [pushDBEnv, hne, hUX, h1], fun hnone => ?_⟩
          simp only [pushDBEnv, hUX, ↓reduceIte] at hnone
          cases e2 : envS₂ U <;> rw [e2] at hnone <;> simp at hnone
          exact h2 e2
      · intro U k hk
        by_cases hUn : U = nS
        · omega
        · simp only [pushDBEnv, hUn, ↓reduceIte] at hk
          cases hk' : envS₁ U <;> rw [hk'] at hk <;> simp at hk
          exact Nat.lt_succ_of_lt (hbS U _ hk')

private def openSOCanonNum (z d : Nat) : SOCanonNum → SOCanonNum
  | .nbvar k => if k = d then .nfvar z else .nbvar k
  | .add a b => .add (openSOCanonNum z d a) (openSOCanonNum z d b)
  | .mul a b => .mul (openSOCanonNum z d a) (openSOCanonNum z d b)
  | c => c

/-- Open bound numeric de-Bruijn index `d` with free variable `z` in `SOCanonB0`. -/
def openSOCanonB0 (z : Nat) : Nat → SOCanonB0 → SOCanonB0
  | d, .eq a b => .eq (openSOCanonNum z d a) (openSOCanonNum z d b)
  | d, .le a b => .le (openSOCanonNum z d a) (openSOCanonNum z d b)
  | d, .lt a b => .lt (openSOCanonNum z d a) (openSOCanonNum z d b)
  | d, .mem t X r => .mem (openSOCanonNum z d t) X r
  | _, .const b => .const b
  | d, .neg φ => .neg (openSOCanonB0 z d φ)
  | d, .and φ ψ => .and (openSOCanonB0 z d φ) (openSOCanonB0 z d ψ)
  | d, .or φ ψ => .or (openSOCanonB0 z d φ) (openSOCanonB0 z d ψ)
  | d, .bAll b φ => .bAll (openSOCanonNum z d b) (openSOCanonB0 z (d + 1) φ)
  | d, .bEx b φ => .bEx (openSOCanonNum z d b) (openSOCanonB0 z (d + 1) φ)

/-- Open bound numeric de-Bruijn index `d` with free variable `z` in `SOCanon`. -/
def openSOCanon (z : Nat) : Nat → SOCanon → SOCanon
  | d, .s0 φ => .s0 (openSOCanonB0 z d φ)
  | d, .neg φ => .neg (openSOCanon z d φ)
  | d, .and φ ψ => .and (openSOCanon z d φ) (openSOCanon z d ψ)
  | d, .or φ ψ => .or (openSOCanon z d φ) (openSOCanon z d ψ)
  | d, .imp φ ψ => .imp (openSOCanon z d φ) (openSOCanon z d ψ)
  | d, .bAll b φ => .bAll (openSOCanonNum z d b) (openSOCanon z (d + 1) φ)
  | d, .bEx b φ => .bEx (openSOCanonNum z d b) (openSOCanon z (d + 1) φ)
  | d, .exStr t φ => .exStr (openSOCanonNum z d t) (openSOCanon z d φ)
  | d, .allStr t φ => .allStr (openSOCanonNum z d t) (openSOCanon z d φ)

private theorem openSOCanonNum_noop {z d : Nat} {envN envS : Nat → Option Nat}
    (hmiss : ∀ u, envN u ≠ some d) :
    ∀ t, openSOCanonNum z d (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var x => by
      dsimp only [toSOCanonNum]
      cases hx : envN x with
      | none => rfl
      | some k =>
          have hkd : k ≠ d := fun h => hmiss x (by simp [hx, h])
          simp [openSOCanonNum, hkd]
  | .zero | .one => rfl
  | .len X => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b => by
      dsimp only [toSOCanonNum, openSOCanonNum]
      rw [openSOCanonNum_noop hmiss a, openSOCanonNum_noop hmiss b]
  | .mul a b => by
      dsimp only [toSOCanonNum, openSOCanonNum]
      rw [openSOCanonNum_noop hmiss a, openSOCanonNum_noop hmiss b]

private theorem openSOCanonB0_noop {z : Nat} :
    ∀ (φ : SigmaB0Form) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ u, envN u ≠ some d) →
      openSOCanonB0 z d (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]; rw [openSOCanonNum_noop h a, openSOCanonNum_noop h b]
  | .le a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]; rw [openSOCanonNum_noop h a, openSOCanonNum_noop h b]
  | .lt a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]; rw [openSOCanonNum_noop h a, openSOCanonNum_noop h b]
  | .mem t X, d, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [openSOCanonB0, openSOCanonNum_noop h t]
  | .const _, _, _, _, _ => rfl
  | .neg φ, d, envN, envS, h => congrArg SOCanonB0.neg (openSOCanonB0_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonB0_noop φ d envN envS h, openSOCanonB0_noop ψ d envN envS h]
  | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonB0_noop φ d envN envS h, openSOCanonB0_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonNum_noop h b, openSOCanonB0_noop φ (d + 1) (pushDBEnv y envN) envS ?_]
      intro u hu
      by_cases huy : u = y
      · simp [pushDBEnv, huy] at hu
      · simp only [pushDBEnv, huy, ↓reduceIte] at hu
        cases h1 : envN u <;> rw [h1] at hu <;> simp at hu
        exact h u (by simp [h1, hu])
  | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonNum_noop h b, openSOCanonB0_noop φ (d + 1) (pushDBEnv y envN) envS ?_]
      intro u hu
      by_cases huy : u = y
      · simp [pushDBEnv, huy] at hu
      · simp only [pushDBEnv, huy, ↓reduceIte] at hu
        cases h1 : envN u <;> rw [h1] at hu <;> simp at hu
        exact h u (by simp [h1, hu])

private theorem openSOCanon_noop {z : Nat} :
    ∀ (φ : SOFormula) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ u, envN u ≠ some d) →
      openSOCanon z d (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, d, envN, envS, h => congrArg SOCanon.s0 (openSOCanonB0_noop φ d envN envS h)
  | .neg φ, d, envN, envS, h => congrArg SOCanon.neg (openSOCanon_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]; rw [openSOCanon_noop φ d envN envS h, openSOCanon_noop ψ d envN envS h]
  | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]; rw [openSOCanon_noop φ d envN envS h, openSOCanon_noop ψ d envN envS h]
  | .imp φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]; rw [openSOCanon_noop φ d envN envS h, openSOCanon_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]
      rw [openSOCanonNum_noop h b, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS ?_]
      intro u hu
      by_cases huy : u = y
      · simp [pushDBEnv, huy] at hu
      · simp only [pushDBEnv, huy, ↓reduceIte] at hu
        cases h1 : envN u <;> rw [h1] at hu <;> simp at hu
        exact h u (by simp [h1, hu])
  | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]
      rw [openSOCanonNum_noop h b, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS ?_]
      intro u hu
      by_cases huy : u = y
      · simp [pushDBEnv, huy] at hu
      · simp only [pushDBEnv, huy, ↓reduceIte] at hu
        cases h1 : envN u <;> rw [h1] at hu <;> simp at hu
        exact h u (by simp [h1, hu])
  | .exStr X t φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]
      rw [openSOCanonNum_noop h t, openSOCanon_noop φ d envN (pushDBEnv X envS) h]
  | .allStr X t φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]
      rw [openSOCanonNum_noop h t, openSOCanon_noop φ d envN (pushDBEnv X envS) h]

private structure OpenNRel (x z d : Nat) (envN envN' : Nat → Option Nat) : Prop where
  hz : envN' z = none
  huniq : ∀ u, envN u = some d → u = x
  hx : envN x = some d → envN' x = none
  hag : ∀ u, (u = x ∧ envN x = some d) ∨ envN' u = envN u

private theorem openNRel_push_shadow {x z d : Nat} {envN envN' : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') :
    pushDBEnv x envN' = pushDBEnv x envN ∧ ∀ u, pushDBEnv x envN u ≠ some (d + 1) := by
  refine ⟨?_, ?_⟩
  · funext u
    by_cases hux : u = x
    · simp [pushDBEnv, hux]
    · rcases h.hag u with ⟨hx, _⟩ | heq
      · exact absurd hx hux
      · simp [pushDBEnv, hux, heq]
  · intro u hu
    by_cases hux : u = x
    · simp [pushDBEnv, hux] at hu
    · simp only [pushDBEnv, hux, ↓reduceIte] at hu
      cases e : envN u <;> rw [e] at hu <;> simp at hu
      exact hux (h.huniq u (by rw [e, hu]))

private theorem openNRel_push {x z d y : Nat} {envN envN' : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') (hyx : y ≠ x) (hyz : y ≠ z) :
    OpenNRel x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') where
  hz := by simp [pushDBEnv, Ne.symm hyz, h.hz]
  huniq u hu := by
    by_cases huy : u = y
    · simp [pushDBEnv, huy] at hu
    · simp only [pushDBEnv, huy, ↓reduceIte] at hu
      cases e : envN u <;> rw [e] at hu <;> simp at hu
      exact h.huniq u (by rw [e, hu])
  hx hpx := by
    have hxy : x ≠ y := Ne.symm hyx
    simp only [pushDBEnv, hxy, ↓reduceIte] at hpx
    cases e : envN x <;> rw [e] at hpx <;> simp at hpx
    simp [pushDBEnv, hxy, h.hx (by rw [e, hpx])]
  hag u := by
    by_cases huy : u = y
    · right; simp [pushDBEnv, huy]
    · by_cases hux : u = x
      · subst hux
        by_cases hdx : envN u = some d
        · left; exact ⟨rfl, by simp [pushDBEnv, huy, hdx]⟩
        · right
          rcases h.hag u with ⟨_, hd⟩ | heq
          · exact absurd hd hdx
          · simp [pushDBEnv, huy, heq]
      · right
        rcases h.hag u with ⟨hx, _⟩ | heq
        · exact absurd hx hux
        · simp [pushDBEnv, huy, heq]

/-- Restrict a de-Bruijn environment to variables strictly below `M`. -/
def restrictDBEnv (M : Nat) (env : Nat → Option Nat) (y : Nat) : Option Nat :=
  if y < M then env y else none

/-- Decidable check whether free numeric variable `x` occurs in `t`. -/
def numHasNumVar (x : Nat) : NumTerm → Bool
  | .var y => y == x
  | .add a b | .mul a b => numHasNumVar x a || numHasNumVar x b
  | _ => false

/-- Decidable check whether numeric variable `x` occurs free in `SigmaB0Form`. -/
def b0HasFreeNum (x : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => numHasNumVar x a || numHasNumVar x b
  | .mem t _ => numHasNumVar x t
  | .const _ => false
  | .neg φ => b0HasFreeNum x φ
  | .and φ ψ | .or φ ψ => b0HasFreeNum x φ || b0HasFreeNum x ψ
  | .bAll y b φ | .bEx y b φ => numHasNumVar x b || (!(y == x) && b0HasFreeNum x φ)

/-- Congruence of `toSOCanonNum` on numeric variables occurring in `t`. -/
theorem toSOCanonNum_congr_envN :
    ∀ (t : NumTerm) (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y, numHasNumVar y t = true → envN₁ y = envN₂ y) →
      toSOCanonNum envN₁ envS t = toSOCanonNum envN₂ envS t
  | .var x, envN₁, envN₂, _, h => by
      dsimp only [toSOCanonNum]; rw [h x (by simp [numHasNumVar])]
  | .zero, _, _, _, _ | .one, _, _, _, _ | .len _, _, _, _, _ => rfl
  | .add a b, envN₁, envN₂, envS, h | .mul a b, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_congr_envN a envN₁ envN₂ envS (fun y hy => h y (by simp [numHasNumVar, hy])),
        toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (by simp [numHasNumVar, hy]))]

/-- Congruence of `toSOCanonB0` on free numeric variables of `φ`. -/
theorem toSOCanonB0_congr_free :
    ∀ (φ : SigmaB0Form) (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y, b0HasFreeNum y φ = true → envN₁ y = envN₂ y) →
      toSOCanonB0 envN₁ envS φ = toSOCanonB0 envN₂ envS φ
  | .eq a b, envN₁, envN₂, envS, h | .le a b, envN₁, envN₂, envS, h | .lt a b, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envN a envN₁ envN₂ envS (fun y hy => h y (by simp [b0HasFreeNum, hy])),
        toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (by simp [b0HasFreeNum, hy]))]
  | .mem t X, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [toSOCanonNum_congr_envN t envN₁ envN₂ envS
        (fun y hy => h y (by simp [b0HasFreeNum, hy]))]
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN₁, envN₂, envS, h => congrArg SOCanonB0.neg (toSOCanonB0_congr_free φ envN₁ envN₂ envS h)
  | .and φ ψ, envN₁, envN₂, envS, h | .or φ ψ, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonB0_congr_free φ envN₁ envN₂ envS (fun y hy => h y (by simp [b0HasFreeNum, hy])),
        toSOCanonB0_congr_free ψ envN₁ envN₂ envS (fun y hy => h y (by simp [b0HasFreeNum, hy]))]
  | .bAll x b φ, envN₁, envN₂, envS, h | .bEx x b φ, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (by simp [b0HasFreeNum, hy]))]
      congr 1
      refine toSOCanonB0_congr_free φ (pushDBEnv x envN₁) (pushDBEnv x envN₂) envS fun y hy => ?_
      by_cases hyx : y = x
      · simp [pushDBEnv, hyx]
      · have hyx' : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
        simp [pushDBEnv, hyx, h y (by simp [b0HasFreeNum, hyx', hy])]

/-- Every numeric variable occurring in `t` is bounded by `t.maxVar`. -/
theorem numHasNumVar_le_maxVar :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y t = true → y ≤ t.maxVar
  | .var x, y, h => by simp [numHasNumVar] at h; subst h; exact Nat.le_refl _
  | .add a b, y, h | .mul a b, y, h => by
      simp only [numHasNumVar, Bool.or_eq_true] at h
      dsimp only [NumTerm.maxVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasNumVar_le_maxVar a y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numHasNumVar_le_maxVar b y h) (Nat.le_max_right _ _)

/-- Every free numeric variable of `φ` is bounded by `φ.maxVar`. -/
theorem b0HasFreeNum_le_maxVar :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y φ = true → y ≤ φ.maxVar
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      simp only [b0HasFreeNum, Bool.or_eq_true] at h; dsimp only [SigmaB0Form.maxVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasNumVar_le_maxVar a y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numHasNumVar_le_maxVar b y h) (Nat.le_max_right _ _)
  | .mem t _, y, h => by
      simp only [b0HasFreeNum] at h
      exact Nat.le_trans (numHasNumVar_le_maxVar t y h) (by dsimp [SigmaB0Form.maxVar]; omega)
  | .neg φ, y, h => b0HasFreeNum_le_maxVar φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      simp only [b0HasFreeNum, Bool.or_eq_true] at h; dsimp only [SigmaB0Form.maxVar]
      rcases h with h | h
      · exact Nat.le_trans (b0HasFreeNum_le_maxVar φ y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (b0HasFreeNum_le_maxVar ψ y h) (Nat.le_max_right _ _)
  | .bAll _ b φ, y, h | .bEx _ b φ, y, h => by
      simp only [b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true] at h; dsimp only [SigmaB0Form.maxVar]
      rcases h with h | ⟨_, h⟩
      · exact Nat.le_trans (numHasNumVar_le_maxVar b y h) (by omega)
      · exact Nat.le_trans (b0HasFreeNum_le_maxVar φ y h) (by omega)

private theorem numHasNumVar_mapVar (ren : Nat → Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.mapVar ren) = true →
      ∃ u, u ≤ t.maxVar ∧ ren u = y ∧ numHasNumVar u t = true
  | .var x, y, h => by
      simp only [NumTerm.mapVar, numHasNumVar, beq_iff_eq] at h
      exact ⟨x, Nat.le_refl _, h, by simp [numHasNumVar]⟩
  | .add a b, y, h | .mul a b, y, h => by
      simp only [NumTerm.mapVar, numHasNumVar, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren a y h
        exact ⟨u, Nat.le_trans hle (by dsimp [NumTerm.maxVar]; omega), heq, by simp [numHasNumVar, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, Nat.le_trans hle (by dsimp [NumTerm.maxVar]; omega), heq, by simp [numHasNumVar, hu]⟩

/-- Free numeric variable preimage under `SigmaB0Form.freshen`. -/
theorem b0HasFreeNum_freshen :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n y : Nat),
      (∀ u ≤ φ.maxVar, ren u < n) →
      b0HasFreeNum y (SigmaB0Form.freshen ren n φ).1 = true →
      ∃ u ≤ φ.maxVar, ren u = y ∧ b0HasFreeNum u φ = true
  | .eq a b, ren, n, y, _, h | .le a b, ren, n, y, _, h | .lt a b, ren, n, y, _, h => by
      simp only [SigmaB0Form.freshen, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren a y h
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
  | .mem t _, ren, _, y, _, h => by
      simp only [SigmaB0Form.freshen, b0HasFreeNum] at h
      obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren t y h
      exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
  | .neg φ, ren, n, y, hlt, h =>
      b0HasFreeNum_freshen φ ren n y hlt h
  | .and φ ψ, ren, n, y, hlt, h | .or φ ψ, ren, n, y, hlt, h => by
      simp only [SigmaB0Form.freshen, b0HasFreeNum, Bool.or_eq_true] at h
      have hfst : n ≤ (SigmaB0Form.freshen ren n φ).2 := b0Freshen_le_snd ren φ n
      rcases h with h | h
      · obtain ⟨u, hle, heq, hu⟩ :=
          b0HasFreeNum_freshen φ ren n y (fun u hu => hlt u (by dsimp [SigmaB0Form.maxVar]; omega)) h
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen ψ ren _ y
          (fun u hu => Nat.lt_of_lt_of_le (hlt u (by dsimp [SigmaB0Form.maxVar]; omega)) hfst) h
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
  | .bAll x b φ, ren, n, y, hlt, h | .bEx x b φ, ren, n, y, hlt, h => by
      simp only [SigmaB0Form.freshen, b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      rcases h with h | ⟨hne, h⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen φ (updateEnv ren x n) (n + 1) y (fun u hu => by
          by_cases hux : u = x
          · subst hux; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ hux]
            exact Nat.lt_succ_of_lt (hlt u (by dsimp [SigmaB0Form.maxVar]; omega))) h
        have hux : u ≠ x := by
          intro hux; subst hux; simp [updateEnv_same] at heq; exact hne heq
        simp only [updateEnv_ne _ _ hux] at heq
        exact ⟨u, by dsimp [SigmaB0Form.maxVar]; omega, heq, by simp [b0HasFreeNum, hux.symm, hu]⟩

private theorem numHasNumVar_substNum_var (x z : Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substNum x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ numHasNumVar y t = true)
  | .var u, y, h => by
      dsimp only [NumTerm.substNum] at h
      by_cases hux : u = x <;> simp only [hux, ↓reduceIte, numHasNumVar, beq_iff_eq] at h
      · left; exact h.symm
      · subst h; right; exact ⟨fun he => hux he, by simp [numHasNumVar]⟩
  | .add a b, y, h | .mul a b, y, h => by
      simp only [NumTerm.substNum, numHasNumVar, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases numHasNumVar_substNum_var x z a y h with rfl | ⟨hne, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, ha]⟩
      · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hne, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [numHasNumVar, hb]⟩

private theorem b0HasFreeNum_substNumRaw_var (x z : Nat) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ b0HasFreeNum y φ = true)
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases numHasNumVar_substNum_var x z a y h with rfl | ⟨hne, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, ha]⟩
      · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hne, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, hb]⟩
  | .mem t _, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum] at h
      rcases numHasNumVar_substNum_var x z t y h with rfl | ⟨hne, ht⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, by simp [b0HasFreeNum, ht]⟩
  | .neg φ, y, h => b0HasFreeNum_substNumRaw_var x z φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      simp only [SigmaB0Form.substNumRaw, b0HasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases b0HasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hne, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h1]⟩
      · rcases b0HasFreeNum_substNumRaw_var x z ψ y h with rfl | ⟨hne, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [b0HasFreeNum, h2]⟩
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      by_cases hwx : w = x <;> simp only [SigmaB0Form.substNumRaw, hwx, ↓reduceIte,
        b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      · rcases h with h | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hyx, hb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb]⟩
        · have hyx : y ≠ x := fun he => hne (he.symm)
          rw [hwx]
          exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hne, hφ]⟩
      · rcases h with h | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hyx, hb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hb]⟩
        · rcases b0HasFreeNum_substNumRaw_var x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [b0HasFreeNum, hne, hφ']⟩

private theorem toSOCanonNum_substNum_var {x z d : Nat} {envN envN' envS : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') (hxd : envN x = some d) :
    ∀ t, toSOCanonNum envN' envS (t.substNum x (.var z)) =
      openSOCanonNum z d (toSOCanonNum envN envS t)
  | .var u => by
      dsimp only [NumTerm.substNum]
      by_cases hux : u = x
      · subst hux; simp only [↓reduceIte, toSOCanonNum, h.hz, hxd, openSOCanonNum]
      · have heq : envN' u = envN u := by
          rcases h.hag u with ⟨hx, _⟩ | heq; exact absurd hx hux; exact heq
        simp only [hux, ↓reduceIte, toSOCanonNum, heq]
        cases e : envN u with
        | none => rfl
        | some k =>
            have hkd : k ≠ d := fun hk => hux (h.huniq u (by rw [e, hk]))
            simp [openSOCanonNum, hkd]
  | .zero | .one => rfl
  | .len X => by dsimp only [NumTerm.substNum, toSOCanonNum]; cases envS X <;> rfl
  | .add a b | .mul a b => by
      dsimp only [NumTerm.substNum, toSOCanonNum, openSOCanonNum]
      rw [toSOCanonNum_substNum_var h hxd a, toSOCanonNum_substNum_var h hxd b]

/-- Unused variable `x` makes `SigmaB0Form.substNumRaw` a `toSOCanonB0` no-op. -/
theorem toSOCanonB0_substNumRaw_unused :
    ∀ (φ : SigmaB0Form) (x : Nat) (s : NumTerm) (envN envS : Nat → Option Nat),
      b0HasFreeNum x φ = false →
      toSOCanonB0 envN envS (φ.substNumRaw x s) = toSOCanonB0 envN envS φ := by
  have hterm : ∀ (t : NumTerm) (x : Nat) (s : NumTerm),
      numHasNumVar x t = false → t.substNum x s = t := by
    intro t; induction t with
    | var u =>
        intro x s h; simp only [numHasNumVar, beq_eq_false_iff_ne] at h
        simp [NumTerm.substNum, h]
    | zero | one | len _ => intro _ _ _; rfl
    | add a b ia ib =>
        intro x s h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia x s h.1, ib x s h.2]
    | mul a b ia ib =>
        intro x s h; simp only [numHasNumVar, Bool.or_eq_false_iff] at h
        dsimp only [NumTerm.substNum]; rw [ia x s h.1, ib x s h.2]
  intro φ; induction φ with
  | eq a b | le a b | lt a b =>
      intro x s envN envS h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm a x s h.1, hterm b x s h.2]
  | mem t X =>
      intro x s envN envS h; simp only [b0HasFreeNum] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm t x s h]
  | const _ => intro _ _ _ _ _; rfl
  | neg φ ih =>
      intro x s envN envS h; exact congrArg SOCanonB0.neg (ih x s envN envS h)
  | and φ ψ i1 i2 | or φ ψ i1 i2 =>
      intro x s envN envS h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]; rw [i1 x s envN envS h.1, i2 x s envN envS h.2]
  | bAll y b φ ih | bEx y b φ ih =>
      intro x s envN envS h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm b x s h.1]
      by_cases hyx : y = x
      · simp [hyx]
      · simp only [hyx, ↓reduceIte, toSOCanonB0]
        rcases h.2 with hyx' | hf
        · exact absurd hyx' hyx
        · rw [ih x s (pushDBEnv y envN) envS hf]

private theorem toSOCanonB0_substNumRaw_var :
    ∀ (φ : SigmaB0Form) (x z d : Nat) (envN envN' envS : Nat → Option Nat),
      φ.boundVarsGe (z + 1) → OpenNRel x z d envN envN' → envN x = some d →
      toSOCanonB0 envN' envS (φ.substNumRaw x (.var z)) =
        openSOCanonB0 z d (toSOCanonB0 envN envS φ)
  | .eq a b, x, z, d, envN, envN', envS, _, h, hxd
  | .le a b, x, z, d, envN, envN', envS, _, h, hxd
  | .lt a b, x, z, d, envN, envN', envS, _, h, hxd => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, openSOCanonB0]
      rw [toSOCanonNum_substNum_var h hxd a, toSOCanonNum_substNum_var h hxd b]
  | .mem t X, x, z, d, envN, envN', envS, _, h, hxd => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]
      cases envS X <;> simp only [openSOCanonB0, toSOCanonNum_substNum_var h hxd t]
  | .const _, _, _, _, _, _, _, _, _, _ => rfl
  | .neg φ, x, z, d, envN, envN', envS, hbd, h, hxd =>
      congrArg SOCanonB0.neg (toSOCanonB0_substNumRaw_var φ x z d envN envN' envS hbd h hxd)
  | .and φ ψ, x, z, d, envN, envN', envS, ⟨h1, h2⟩, h, hxd
  | .or φ ψ, x, z, d, envN, envN', envS, ⟨h1, h2⟩, h, hxd => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, openSOCanonB0]
      rw [toSOCanonB0_substNumRaw_var φ x z d envN envN' envS h1 h hxd,
        toSOCanonB0_substNumRaw_var ψ x z d envN envN' envS h2 h hxd]
  | .bAll y b φ, x, z, d, envN, envN', envS, ⟨hybd, hbd⟩, h, hxd
  | .bEx y b φ, x, z, d, envN, envN', envS, ⟨hybd, hbd⟩, h, hxd => by
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0, openSOCanonB0]
      rw [toSOCanonNum_substNum_var h hxd b]
      by_cases hyx : y = x
      · subst hyx
        have ⟨hpush, hmiss⟩ := openNRel_push_shadow h
        simp only [↓reduceIte, toSOCanonB0]
        congr 1
        rw [hpush, openSOCanonB0_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · have hyz : y ≠ z := by omega
        simp only [hyx, ↓reduceIte, toSOCanonB0]
        congr 1
        have hxd' : pushDBEnv y envN x = some (d + 1) := by simp [pushDBEnv, Ne.symm hyx, hxd]
        exact toSOCanonB0_substNumRaw_var φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
          hbd (openNRel_push h hyx hyz) hxd'

private theorem toSOCanonB0_substNum_var_gen (φ : SigmaB0Form) (x z d : Nat)
    (envN envN' envS : Nat → Option Nat) (h : OpenNRel x z d envN envN') (hxd : envN x = some d) :
    toSOCanonB0 envN' envS (φ.substNum x (.var z)) =
      openSOCanonB0 z d (toSOCanonB0 envN envS φ) := by
  dsimp only [SigmaB0Form.substNum]
  let nextN := max φ.maxVar (NumTerm.var z).maxVar + 1
  let eN := restrictDBEnv nextN envN
  let eN' := restrictDBEnv nextN envN'
  have hzmax : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
  have hf := toSOCanonB0_freshen φ id nextN eN eN envS
    (fun y hy => by dsimp [nextN]; omega)
    (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun y k hy => by by_cases hlt : y < nextN; exact hlt; simp [eN, restrictDBEnv, hlt] at hy)
  have hb := SigmaB0Form.freshen_boundVarsGe id φ nextN
  have hcb : toSOCanonB0 envN envS φ = toSOCanonB0 eN envS φ := by
    refine toSOCanonB0_congr_free φ envN eN envS fun y hy => ?_
    have hlt : y < nextN := Nat.lt_of_le_of_lt (b0HasFreeNum_le_maxVar φ y hy) (by dsimp [nextN]; omega)
    simp [eN, restrictDBEnv, hlt]
  have hcb' : toSOCanonB0 envN' envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) =
      toSOCanonB0 eN' envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) := by
    refine toSOCanonB0_congr_free _ envN' eN' envS fun y hy => ?_
    have hlt : y < nextN := by
      rcases b0HasFreeNum_substNumRaw_var x z (SigmaB0Form.freshen id nextN φ).1 y hy with rfl | ⟨_, hf'⟩
      · exact hzmax
      · obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id nextN y (fun u hu => by dsimp [nextN]; omega) hf'
        subst heq; dsimp [nextN]; omega
    simp [eN', restrictDBEnv, hlt]
  rw [hcb, hcb']
  by_cases hxlt : x < nextN
  · have hr : OpenNRel x z d eN eN' :=
      { hz := by simp [eN', restrictDBEnv, hzmax, h.hz]
        huniq := fun u hu => by
          by_cases hlt : u < nextN
          · simp [eN, restrictDBEnv, hlt] at hu; exact h.huniq u hu
          · simp [eN, restrictDBEnv, hlt] at hu
        hx := fun _ => by simp [eN', restrictDBEnv, hxlt, h.hx hxd]
        hag := fun u => by
          by_cases hux : u = x
          · subst hux; left; exact ⟨rfl, by simp [eN, restrictDBEnv, hxlt, hxd]⟩
          · right
            by_cases hlt : u < nextN
            · rcases h.hag u with ⟨hx, _⟩ | heq; exact absurd hx hux
              simp [eN, eN', restrictDBEnv, hlt, heq]
            · simp [eN, eN', restrictDBEnv, hlt] }
    have hxd' : eN x = some d := by simp [eN, restrictDBEnv, hxlt, hxd]
    rw [toSOCanonB0_substNumRaw_var (SigmaB0Form.freshen id nextN φ).1 x z d eN eN' envS
      (boundVarsGe_mono (by dsimp [NumTerm.maxVar, nextN]; omega) _ hb) hr hxd', hf]
  · have hxfree : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1 = false := by
      cases hfx : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1
      · rfl
      · obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id nextN x (fun u hu => by dsimp [nextN]; omega) hfx
        exfalso; apply hxlt; subst heq; dsimp [nextN]; omega
    have heqEnv : eN' = eN := by
      funext u
      by_cases hlt : u < nextN
      · have hux : u ≠ x := fun he => hxlt (he ▸ hlt)
        rcases h.hag u with ⟨hx, _⟩ | heq
        · exact absurd hx hux
        · simp [eN, eN', restrictDBEnv, hlt, heq]
      · simp [eN, eN', restrictDBEnv, hlt]
    have hmiss : ∀ u, eN u ≠ some d := by
      intro u hu
      by_cases hlt : u < nextN
      · simp [eN, restrictDBEnv, hlt] at hu
        exact hxlt ((h.huniq u hu) ▸ hlt)
      · simp [eN, restrictDBEnv, hlt] at hu
    rw [toSOCanonB0_substNumRaw_unused _ x (.var z) eN' envS hxfree, heqEnv, hf,
      openSOCanonB0_noop φ d eN envS hmiss]

private theorem toSOCanonSO_substNumRaw_var :
    ∀ (φ : SOFormula) (x z d : Nat) (envN envN' envS : Nat → Option Nat),
      φ.boundsGe (z + 1) 0 → OpenNRel x z d envN envN' → envN x = some d →
      toSOCanonSO envN' envS (φ.substNumRaw x (.var z)) =
        openSOCanon z d (toSOCanonSO envN envS φ)
  | .s0 ψ, x, z, d, envN, envN', envS, _, h, hxd =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_gen ψ x z d envN envN' envS h hxd)
  | .neg φ, x, z, d, envN, envN', envS, hbd, h, hxd =>
      congrArg SOCanon.neg (toSOCanonSO_substNumRaw_var φ x z d envN envN' envS hbd h hxd)
  | .and φ ψ, x, z, d, envN, envN', envS, ⟨h1, h2⟩, h, hxd
  | .or φ ψ, x, z, d, envN, envN', envS, ⟨h1, h2⟩, h, hxd
  | .imp φ ψ, x, z, d, envN, envN', envS, ⟨h1, h2⟩, h, hxd => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, openSOCanon]
      rw [toSOCanonSO_substNumRaw_var φ x z d envN envN' envS h1 h hxd,
        toSOCanonSO_substNumRaw_var ψ x z d envN envN' envS h2 h hxd]
  | .bAll y b φ, x, z, d, envN, envN', envS, ⟨hybd, hbd⟩, h, hxd
  | .bEx y b φ, x, z, d, envN, envN', envS, ⟨hybd, hbd⟩, h, hxd => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, openSOCanon]
      rw [toSOCanonNum_substNum_var h hxd b]
      by_cases hyx : y = x
      · subst hyx
        have ⟨hpush, hmiss⟩ := openNRel_push_shadow h
        simp only [↓reduceIte, toSOCanonSO]
        congr 1
        rw [hpush, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · have hyz : y ≠ z := by omega
        simp only [hyx, ↓reduceIte, toSOCanonSO]
        congr 1
        have hxd' : pushDBEnv y envN x = some (d + 1) := by simp [pushDBEnv, Ne.symm hyx, hxd]
        exact toSOCanonSO_substNumRaw_var φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
          hbd (openNRel_push h hyx hyz) hxd'
  | .exStr X t φ, x, z, d, envN, envN', envS, ⟨_, hbd⟩, h, hxd
  | .allStr X t φ, x, z, d, envN, envN', envS, ⟨_, hbd⟩, h, hxd => by
      dsimp only [SOFormula.substNumRaw, toSOCanonSO, openSOCanon]
      rw [toSOCanonNum_substNum_var h hxd t,
        toSOCanonSO_substNumRaw_var φ x z d envN envN' (pushDBEnv X envS) hbd h hxd]

/-- Monotonicity of `SOFormula.boundsGe` in lower bounds. -/
theorem soBoundsGe_mono {n₁ n₂ s₁ s₂ : Nat} (hn : n₁ ≤ n₂) (hs : s₁ ≤ s₂) :
    ∀ (φ : SOFormula), φ.boundsGe n₂ s₂ → φ.boundsGe n₁ s₁
  | .s0 φ, h => boundVarsGe_mono hn φ h
  | .neg φ, h => soBoundsGe_mono hn hs φ h
  | .and φ ψ, ⟨h1, h2⟩ | .or φ ψ, ⟨h1, h2⟩ | .imp φ ψ, ⟨h1, h2⟩ =>
      ⟨soBoundsGe_mono hn hs φ h1, soBoundsGe_mono hn hs ψ h2⟩
  | .bAll _ _ φ, ⟨hx, h⟩ | .bEx _ _ φ, ⟨hx, h⟩ =>
      ⟨Nat.le_trans hn hx, soBoundsGe_mono hn hs φ h⟩
  | .exStr _ _ φ, ⟨hX, h⟩ | .allStr _ _ φ, ⟨hX, h⟩ =>
      ⟨Nat.le_trans hs hX, soBoundsGe_mono hn hs φ h⟩

/-- `SOFormula.freshen` guarantees fresh bound variables `≥ nN, nS`. -/
theorem soFreshen_boundsGe :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nN nS : Nat),
      (φ.freshen renN renS nN nS).1.boundsGe nN nS
  | .s0 φ, renN, renS, nN, _ => SigmaB0Form.freshen_boundVarsGe renN (sigmaB0MapStr renS φ) nN
  | .neg φ, renN, renS, nN, nS => soFreshen_boundsGe φ renN renS nN nS
  | .and φ ψ, renN, renS, nN, nS
  | .or φ ψ, renN, renS, nN, nS
  | .imp φ ψ, renN, renS, nN, nS =>
      have hge := soFreshen_le_snd renN renS φ nN nS
      ⟨soFreshen_boundsGe φ renN renS nN nS,
       soBoundsGe_mono hge.1 hge.2 _ (soFreshen_boundsGe ψ renN renS _ _)⟩
  | .bAll x _ φ, renN, renS, nN, nS
  | .bEx x _ φ, renN, renS, nN, nS =>
      ⟨Nat.le_refl nN, soBoundsGe_mono (Nat.le_succ nN) (Nat.le_refl nS) _
        (soFreshen_boundsGe φ (updateEnv renN x nN) renS (nN + 1) nS)⟩
  | .exStr X _ φ, renN, renS, nN, nS
  | .allStr X _ φ, renN, renS, nN, nS =>
      ⟨Nat.le_refl nS, soBoundsGe_mono (Nat.le_refl nN) (Nat.le_succ nS) _
        (soFreshen_boundsGe φ renN (updateEnv renS X nS) nN (nS + 1))⟩

/-- Decidable check whether string variable `X` occurs in `NumTerm`. -/
def numHasStrVar (X : Nat) : NumTerm → Bool
  | .len Y => Y == X
  | .add a b | .mul a b => numHasStrVar X a || numHasStrVar X b
  | _ => false

/-- Decidable check whether string variable `X` occurs in `SigmaB0Form`. -/
def b0HasStrVar (X : Nat) : SigmaB0Form → Bool
  | .eq a b | .le a b | .lt a b => numHasStrVar X a || numHasStrVar X b
  | .mem t Y => numHasStrVar X t || (Y == X)
  | .const _ => false
  | .neg φ => b0HasStrVar X φ
  | .and φ ψ | .or φ ψ => b0HasStrVar X φ || b0HasStrVar X ψ
  | .bAll _ b φ | .bEx _ b φ => numHasStrVar X b || b0HasStrVar X φ

/-- Decidable check whether numeric variable `x` occurs free in `SOFormula`. -/
def soHasFreeNum (x : Nat) : SOFormula → Bool
  | .s0 φ => b0HasFreeNum x φ
  | .neg φ => soHasFreeNum x φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => soHasFreeNum x φ || soHasFreeNum x ψ
  | .bAll y b φ | .bEx y b φ => numHasNumVar x b || (!(y == x) && soHasFreeNum x φ)
  | .exStr _ t φ | .allStr _ t φ => numHasNumVar x t || soHasFreeNum x φ

/-- Decidable check whether string variable `X` occurs free in `SOFormula`. -/
def soHasFreeStr (X : Nat) : SOFormula → Bool
  | .s0 φ => b0HasStrVar X φ
  | .neg φ => soHasFreeStr X φ
  | .and φ ψ | .or φ ψ | .imp φ ψ => soHasFreeStr X φ || soHasFreeStr X ψ
  | .bAll _ b φ | .bEx _ b φ => numHasStrVar X b || soHasFreeStr X φ
  | .exStr W t φ | .allStr W t φ => numHasStrVar X t || (!(W == X) && soHasFreeStr X φ)

/-- Congruence of `toSOCanonNum` on string variables occurring in `t`. -/
theorem toSOCanonNum_congr_envS :
    ∀ (t : NumTerm) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X, numHasStrVar X t = true → envS₁ X = envS₂ X) →
      toSOCanonNum envN envS₁ t = toSOCanonNum envN envS₂ t
  | .var _, _, _, _, _ | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len X, _, envS₁, envS₂, h => by
      dsimp only [toSOCanonNum]; rw [h X (by simp [numHasStrVar])]
  | .add a b, envN, envS₁, envS₂, h | .mul a b, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_congr_envS a envN envS₁ envS₂ (fun X hX => h X (by simp [numHasStrVar, hX])),
        toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (by simp [numHasStrVar, hX]))]

/-- Congruence of `toSOCanonB0` on string variables occurring in `φ`. -/
theorem toSOCanonB0_congr_envS :
    ∀ (φ : SigmaB0Form) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X, b0HasStrVar X φ = true → envS₁ X = envS₂ X) →
      toSOCanonB0 envN envS₁ φ = toSOCanonB0 envN envS₂ φ
  | .eq a b, envN, envS₁, envS₂, h | .le a b, envN, envS₁, envS₂, h | .lt a b, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS a envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX])),
        toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX]))]
  | .mem t Y, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS t envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX])),
        h Y (by simp [b0HasStrVar])]
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN, envS₁, envS₂, h => congrArg SOCanonB0.neg (toSOCanonB0_congr_envS φ envN envS₁ envS₂ h)
  | .and φ ψ, envN, envS₁, envS₂, h | .or φ ψ, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonB0_congr_envS φ envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX])),
        toSOCanonB0_congr_envS ψ envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX]))]
  | .bAll x b φ, envN, envS₁, envS₂, h | .bEx x b φ, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX])),
        toSOCanonB0_congr_envS φ (pushDBEnv x envN) envS₁ envS₂ (fun X hX => h X (by simp [b0HasStrVar, hX]))]

/-- Congruence of `toSOCanonSO` on free numeric and string variables of `φ`. -/
theorem toSOCanonSO_congr_free :
    ∀ (φ : SOFormula) (envN₁ envN₂ envS₁ envS₂ : Nat → Option Nat),
      (∀ y, soHasFreeNum y φ = true → envN₁ y = envN₂ y) →
      (∀ X, soHasFreeStr X φ = true → envS₁ X = envS₂ X) →
      toSOCanonSO envN₁ envS₁ φ = toSOCanonSO envN₂ envS₂ φ
  | .s0 φ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonB0_congr_free φ envN₁ envN₂ envS₁ hN, toSOCanonB0_congr_envS φ envN₂ envS₁ envS₂ hS]
  | .neg φ, envN₁, envN₂, envS₁, envS₂, hN, hS =>
      congrArg SOCanon.neg (toSOCanonSO_congr_free φ envN₁ envN₂ envS₁ envS₂ hN hS)
  | .and φ ψ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .or φ ψ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .imp φ ψ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonSO_congr_free φ envN₁ envN₂ envS₁ envS₂
          (fun y hy => hN y (by simp [soHasFreeNum, hy])) (fun X hX => hS X (by simp [soHasFreeStr, hX])),
        toSOCanonSO_congr_free ψ envN₁ envN₂ envS₁ envS₂
          (fun y hy => hN y (by simp [soHasFreeNum, hy])) (fun X hX => hS X (by simp [soHasFreeStr, hX]))]
  | .bAll x b φ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .bEx x b φ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonNum_congr_envN b envN₁ envN₂ envS₁ (fun y hy => hN y (by simp [soHasFreeNum, hy])),
        toSOCanonNum_congr_envS b envN₂ envS₁ envS₂ (fun X hX => hS X (by simp [soHasFreeStr, hX]))]
      congr 1
      refine toSOCanonSO_congr_free φ (pushDBEnv x envN₁) (pushDBEnv x envN₂) envS₁ envS₂
        (fun y hy => ?_) (fun X hX => hS X (by simp [soHasFreeStr, hX]))
      by_cases hyx : y = x
      · simp [pushDBEnv, hyx]
      · have hyx' : (x == y) = false := beq_false_of_ne (Ne.symm hyx)
        simp [pushDBEnv, hyx, hN y (by simp [soHasFreeNum, hyx', hy])]
  | .exStr W t φ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .allStr W t φ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonNum_congr_envN t envN₁ envN₂ envS₁ (fun y hy => hN y (by simp [soHasFreeNum, hy])),
        toSOCanonNum_congr_envS t envN₂ envS₁ envS₂ (fun X hX => hS X (by simp [soHasFreeStr, hX]))]
      congr 1
      refine toSOCanonSO_congr_free φ envN₁ envN₂ (pushDBEnv W envS₁) (pushDBEnv W envS₂)
        (fun y hy => hN y (by simp [soHasFreeNum, hy])) (fun X hX => ?_)
      by_cases hXW : X = W
      · simp [pushDBEnv, hXW]
      · have hXW' : (W == X) = false := beq_false_of_ne (Ne.symm hXW)
        simp [pushDBEnv, hXW, hS X (by simp [soHasFreeStr, hXW', hX])]

/-- Every string variable occurring in `t` is bounded by `numTermMaxStrVar t`. -/
theorem numHasStrVar_le_max :
    ∀ (t : NumTerm) (X : Nat), numHasStrVar X t = true → X ≤ numTermMaxStrVar t
  | .len Y, X, h => by simp [numHasStrVar] at h; subst h; exact Nat.le_refl _
  | .add a b, X, h | .mul a b, X, h => by
      simp only [numHasStrVar, Bool.or_eq_true] at h; dsimp only [numTermMaxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasStrVar_le_max a X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numHasStrVar_le_max b X h) (Nat.le_max_right _ _)

/-- Every string variable occurring in `φ` is bounded by `sigmaB0MaxStrVar φ`. -/
theorem b0HasStrVar_le_max :
    ∀ (φ : SigmaB0Form) (X : Nat), b0HasStrVar X φ = true → X ≤ sigmaB0MaxStrVar φ
  | .eq a b, X, h | .le a b, X, h | .lt a b, X, h => by
      simp only [b0HasStrVar, Bool.or_eq_true] at h; dsimp only [sigmaB0MaxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasStrVar_le_max a X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (numHasStrVar_le_max b X h) (Nat.le_max_right _ _)
  | .mem t Y, X, h => by
      simp only [b0HasStrVar, Bool.or_eq_true, beq_iff_eq] at h; dsimp only [sigmaB0MaxStrVar]
      rcases h with h | rfl
      · exact Nat.le_trans (numHasStrVar_le_max t X h) (Nat.le_max_left _ _)
      · exact Nat.le_max_right _ _
  | .neg φ, X, h => b0HasStrVar_le_max φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h => by
      simp only [b0HasStrVar, Bool.or_eq_true] at h; dsimp only [sigmaB0MaxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (b0HasStrVar_le_max φ X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (b0HasStrVar_le_max ψ X h) (Nat.le_max_right _ _)
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      simp only [b0HasStrVar, Bool.or_eq_true] at h; dsimp only [sigmaB0MaxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasStrVar_le_max b X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (b0HasStrVar_le_max φ X h) (Nat.le_max_right _ _)

/-- Every free numeric variable of `φ` is bounded by `φ.maxNumVar`. -/
theorem soHasFreeNum_le_max :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y φ = true → y ≤ φ.maxNumVar
  | .s0 φ, y, h => b0HasFreeNum_le_maxVar φ y h
  | .neg φ, y, h => soHasFreeNum_le_max φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h | .imp φ ψ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true] at h; dsimp only [SOFormula.maxNumVar]
      rcases h with h | h
      · exact Nat.le_trans (soHasFreeNum_le_max φ y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNum_le_max ψ y h) (Nat.le_max_right _ _)
  | .bAll _ b φ, y, h | .bEx _ b φ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true] at h; dsimp only [SOFormula.maxNumVar]
      rcases h with h | ⟨_, h⟩
      · exact Nat.le_trans (numHasNumVar_le_maxVar b y h) (by omega)
      · exact Nat.le_trans (soHasFreeNum_le_max φ y h) (by omega)
  | .exStr _ t φ, y, h | .allStr _ t φ, y, h => by
      simp only [soHasFreeNum, Bool.or_eq_true] at h; dsimp only [SOFormula.maxNumVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasNumVar_le_maxVar t y h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeNum_le_max φ y h) (Nat.le_max_right _ _)

/-- Every free string variable of `φ` is bounded by `φ.maxStrVar`. -/
theorem soHasFreeStr_le_max :
    ∀ (φ : SOFormula) (X : Nat), soHasFreeStr X φ = true → X ≤ φ.maxStrVar
  | .s0 φ, X, h => b0HasStrVar_le_max φ X h
  | .neg φ, X, h => soHasFreeStr_le_max φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h | .imp φ ψ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true] at h; dsimp only [SOFormula.maxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (soHasFreeStr_le_max φ X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeStr_le_max ψ X h) (Nat.le_max_right _ _)
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true] at h; dsimp only [SOFormula.maxStrVar]
      rcases h with h | h
      · exact Nat.le_trans (numHasStrVar_le_max b X h) (Nat.le_max_left _ _)
      · exact Nat.le_trans (soHasFreeStr_le_max φ X h) (Nat.le_max_right _ _)
  | .exStr _ t φ, X, h | .allStr _ t φ, X, h => by
      simp only [soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true] at h; dsimp only [SOFormula.maxStrVar]
      rcases h with h | ⟨_, h⟩
      · exact Nat.le_trans (numHasStrVar_le_max t X h) (by omega)
      · exact Nat.le_trans (soHasFreeStr_le_max φ X h) (by omega)

private theorem numHasNumVar_mapStr (renS : Nat → Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (numTermMapStr renS t) = numHasNumVar y t
  | .var _, _ | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, y | .mul a b, y => by
      dsimp only [numTermMapStr, numHasNumVar]; rw [numHasNumVar_mapStr renS a y, numHasNumVar_mapStr renS b y]

private theorem b0HasFreeNum_mapStr (renS : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (sigmaB0MapStr renS φ) = b0HasFreeNum y φ
  | .eq a b, y | .le a b, y | .lt a b, y => by
      dsimp only [sigmaB0MapStr, b0HasFreeNum]; rw [numHasNumVar_mapStr renS a y, numHasNumVar_mapStr renS b y]
  | .mem t _, y => numHasNumVar_mapStr renS t y
  | .const _, _ => rfl
  | .neg φ, y => b0HasFreeNum_mapStr renS φ y
  | .and φ ψ, y | .or φ ψ, y => by
      dsimp only [sigmaB0MapStr, b0HasFreeNum]; rw [b0HasFreeNum_mapStr renS φ y, b0HasFreeNum_mapStr renS ψ y]
  | .bAll _ b φ, y | .bEx _ b φ, y => by
      dsimp only [sigmaB0MapStr, b0HasFreeNum]; rw [numHasNumVar_mapStr renS b y, b0HasFreeNum_mapStr renS φ y]

/-- Free numeric variable preimage under `SOFormula.freshen`. -/
theorem soHasFreeNum_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nN nS y : Nat),
      (∀ u ≤ φ.maxNumVar, renN u < nN) →
      soHasFreeNum y (φ.freshen renN renS nN nS).1 = true →
      ∃ u ≤ φ.maxNumVar, renN u = y ∧ soHasFreeNum u φ = true
  | .s0 φ, renN, renS, nN, _, y, hlt, h => by
      dsimp only [SOFormula.freshen, soHasFreeNum] at h
      obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen (sigmaB0MapStr renS φ) renN nN y
        (fun u hu => hlt u (by rw [sigmaB0MapStr_maxVar] at hu; exact hu)) h
      rw [sigmaB0MapStr_maxVar] at hle; rw [b0HasFreeNum_mapStr] at hu
      exact ⟨u, hle, heq, hu⟩
  | .neg φ, renN, renS, nN, nS, y, hlt, h => soHasFreeNum_freshen φ renN renS nN nS y hlt h
  | .and φ ψ, renN, renS, nN, nS, y, hlt, h
  | .or φ ψ, renN, renS, nN, nS, y, hlt, h
  | .imp φ ψ, renN, renS, nN, nS, y, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeNum, Bool.or_eq_true] at h
      have hge := soFreshen_le_snd renN renS φ nN nS
      rcases h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ renN renS nN nS y
          (fun u hu => hlt u (by dsimp [SOFormula.maxNumVar]; omega)) h
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen ψ renN renS _ _ y
          (fun u hu => Nat.lt_of_lt_of_le (hlt u (by dsimp [SOFormula.maxNumVar]; omega)) hge.1) h
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hu]⟩
  | .bAll x b φ, renN, renS, nN, nS, y, hlt, h
  | .bEx x b φ, renN, renS, nN, nS, y, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      rcases h with h | ⟨hne, h⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar renN (numTermMapStr renS b) y h
        rw [numTermMapStr_maxVar] at hle; rw [numHasNumVar_mapStr] at hu
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv renN x nN) renS (nN + 1) nS y (fun u hu => by
          by_cases hux : u = x
          · subst hux; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ hux]; exact Nat.lt_succ_of_lt (hlt u (by dsimp [SOFormula.maxNumVar]; omega))) h
        have hux : u ≠ x := fun he => by subst he; simp [updateEnv_same] at heq; exact hne heq
        simp only [updateEnv_ne _ _ hux] at heq
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hux.symm, hu]⟩
  | .exStr X t φ, renN, renS, nN, nS, y, hlt, h
  | .allStr X t φ, renN, renS, nN, nS, y, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar renN (numTermMapStr renS t) y h
        rw [numTermMapStr_maxVar] at hle; rw [numHasNumVar_mapStr] at hu
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hu]⟩
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ renN (updateEnv renS X nS) nN (nS + 1) y
          (fun u hu => hlt u (by dsimp [SOFormula.maxNumVar]; omega)) h
        exact ⟨u, by dsimp [SOFormula.maxNumVar]; omega, heq, by simp [soHasFreeNum, hu]⟩

private theorem soHasFreeNum_substNumRaw_var (x z : Nat) :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ soHasFreeNum y φ = true)
  | .s0 φ, y, h => by
      simp only [SOFormula.substNumRaw, soHasFreeNum] at h
      dsimp only [SigmaB0Form.substNum] at h
      let nextN := max φ.maxVar (NumTerm.var z).maxVar + 1
      rcases b0HasFreeNum_substNumRaw_var x z (SigmaB0Form.freshen id nextN φ).1 y h with rfl | ⟨hne, hf'⟩
      · exact Or.inl rfl
      · obtain ⟨u, _, heq, hu⟩ := b0HasFreeNum_freshen φ id nextN y (fun u hu => by dsimp [nextN]; omega) hf'
        subst heq; exact Or.inr ⟨hne, hu⟩
  | .neg φ, y, h => soHasFreeNum_substNumRaw_var x z φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h | .imp φ ψ, y, h => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases soHasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hne, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h1]⟩
      · rcases soHasFreeNum_substNumRaw_var x z ψ y h with rfl | ⟨hne, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, by simp [soHasFreeNum, h2]⟩
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      by_cases hwx : w = x <;> simp only [SOFormula.substNumRaw, hwx, ↓reduceIte,
        soHasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at h
      · rcases h with h | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hyx, hb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb]⟩
        · have hyx : y ≠ x := fun he => hne he.symm
          rw [hwx]; exact Or.inr ⟨hyx, by simp [soHasFreeNum, hne, hφ]⟩
      · rcases h with h | ⟨hne, hφ⟩
        · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hyx, hb⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hb]⟩
        · rcases soHasFreeNum_substNumRaw_var x z φ y hφ with rfl | ⟨hyx, hφ'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hne, hφ']⟩
  | .exStr _ t φ, y, h | .allStr _ t φ, y, h => by
      simp only [SOFormula.substNumRaw, soHasFreeNum, Bool.or_eq_true] at h
      rcases h with h | h
      · rcases numHasNumVar_substNum_var x z t y h with rfl | ⟨hyx, ht⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, by simp [soHasFreeNum, ht]⟩
      · rcases soHasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hyx, hφ⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, by simp [soHasFreeNum, hφ]⟩

private theorem numHasStrVar_mapVar (renN : Nat → Nat) :
    ∀ (t : NumTerm) (X : Nat), numHasStrVar X (t.mapVar renN) = numHasStrVar X t
  | .var _, _ | .zero, _ | .one, _ | .len _, _ => rfl
  | .add a b, X | .mul a b, X => by
      dsimp only [NumTerm.mapVar, numHasStrVar]; rw [numHasStrVar_mapVar renN a X, numHasStrVar_mapVar renN b X]

private theorem numHasStrVar_mapStr (renS : Nat → Nat) :
    ∀ (t : NumTerm) (X : Nat), numHasStrVar X (numTermMapStr renS t) = true →
      ∃ U ≤ numTermMaxStrVar t, renS U = X ∧ numHasStrVar U t = true
  | .len W, X, h => by
      simp only [numTermMapStr, numHasStrVar, beq_iff_eq] at h
      exact ⟨W, Nat.le_refl _, h, by simp [numHasStrVar]⟩
  | .add a b, X, h | .mul a b, X, h => by
      simp only [numTermMapStr, numHasStrVar, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS a X h
        exact ⟨U, by dsimp [numTermMaxStrVar]; omega, heq, by simp [numHasStrVar, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, by dsimp [numTermMaxStrVar]; omega, heq, by simp [numHasStrVar, hu]⟩

private theorem b0HasStrVar_mapStr (renS : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (X : Nat), b0HasStrVar X (sigmaB0MapStr renS φ) = true →
      ∃ U ≤ sigmaB0MaxStrVar φ, renS U = X ∧ b0HasStrVar U φ = true
  | .eq a b, X, h | .le a b, X, h | .lt a b, X, h => by
      simp only [sigmaB0MapStr, b0HasStrVar, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS a X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
  | .mem t W, X, h => by
      simp only [sigmaB0MapStr, b0HasStrVar, Bool.or_eq_true, beq_iff_eq] at h
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS t X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
      · exact ⟨W, by dsimp [sigmaB0MaxStrVar]; omega, h, by simp [b0HasStrVar]⟩
  | .neg φ, X, h => b0HasStrVar_mapStr renS φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h => by
      simp only [sigmaB0MapStr, b0HasStrVar, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS φ X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS ψ X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      simp only [sigmaB0MapStr, b0HasStrVar, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS φ X h
        exact ⟨U, by dsimp [sigmaB0MaxStrVar]; omega, heq, by simp [b0HasStrVar, hu]⟩

/-- `SigmaB0Form.freshen` preserves string variable predicate `b0HasStrVar`. -/
theorem b0HasStrVar_freshen (renN : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n X : Nat), b0HasStrVar X (SigmaB0Form.freshen renN n φ).1 = b0HasStrVar X φ
  | .eq a b, _, X | .le a b, _, X | .lt a b, _, X => by
      dsimp only [SigmaB0Form.freshen, b0HasStrVar]
      rw [numHasStrVar_mapVar renN a X, numHasStrVar_mapVar renN b X]
  | .mem t _, _, X => by
      dsimp only [SigmaB0Form.freshen, b0HasStrVar]; rw [numHasStrVar_mapVar renN t X]
  | .const _, _, _ => rfl
  | .neg φ, n, X => b0HasStrVar_freshen renN φ n X
  | .and φ ψ, n, X | .or φ ψ, n, X => by
      dsimp only [SigmaB0Form.freshen, b0HasStrVar]
      rw [b0HasStrVar_freshen renN φ n X, b0HasStrVar_freshen renN ψ _ X]
  | .bAll y b φ, n, X | .bEx y b φ, n, X => by
      dsimp only [SigmaB0Form.freshen, b0HasStrVar]
      rw [numHasStrVar_mapVar renN b X, b0HasStrVar_freshen (updateEnv renN y n) φ (n + 1) X]

/-- Free string variable preimage under `SOFormula.freshen`. -/
theorem soHasFreeStr_freshen :
    ∀ (φ : SOFormula) (renN renS : Nat → Nat) (nN nS X : Nat),
      (∀ U ≤ φ.maxStrVar, renS U < nS) →
      soHasFreeStr X (φ.freshen renN renS nN nS).1 = true →
      ∃ U ≤ φ.maxStrVar, renS U = X ∧ soHasFreeStr U φ = true
  | .s0 φ, renN, renS, nN, _, X, _, h => by
      dsimp only [SOFormula.freshen, soHasFreeStr] at h
      rw [b0HasStrVar_freshen] at h
      exact b0HasStrVar_mapStr renS φ X h
  | .neg φ, renN, renS, nN, nS, X, hlt, h => soHasFreeStr_freshen φ renN renS nN nS X hlt h
  | .and φ ψ, renN, renS, nN, nS, X, hlt, h
  | .or φ ψ, renN, renS, nN, nS, X, hlt, h
  | .imp φ ψ, renN, renS, nN, nS, X, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeStr, Bool.or_eq_true] at h
      have hge := soFreshen_le_snd renN renS φ nN nS
      rcases h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ renN renS nN nS X
          (fun U hU => hlt U (by dsimp [SOFormula.maxStrVar]; omega)) h
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen ψ renN renS _ _ X
          (fun U hU => Nat.lt_of_lt_of_le (hlt U (by dsimp [SOFormula.maxStrVar]; omega)) hge.2) h
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hu]⟩
  | .bAll x b φ, renN, renS, nN, nS, X, hlt, h
  | .bEx x b φ, renN, renS, nN, nS, X, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeStr, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [numHasStrVar_mapVar] at h
        obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ (updateEnv renN x nN) renS (nN + 1) nS X
          (fun U hU => hlt U (by dsimp [SOFormula.maxStrVar]; omega)) h
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hu]⟩
  | .exStr W t φ, renN, renS, nN, nS, X, hlt, h
  | .allStr W t φ, renN, renS, nN, nS, X, hlt, h => by
      simp only [SOFormula.freshen, soHasFreeStr, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true', beq_eq_false_iff_ne] at h
      rcases h with h | ⟨hne, h⟩
      · rw [numHasStrVar_mapVar] at h
        obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS t X h
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hu]⟩
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ renN (updateEnv renS W nS) nN (nS + 1) X (fun U hU => by
          by_cases hUW : U = W
          · subst hUW; simp [updateEnv_same]
          · simp only [updateEnv_ne _ _ hUW]; exact Nat.lt_succ_of_lt (hlt U (by dsimp [SOFormula.maxStrVar]; omega))) h
        have hUW : U ≠ W := fun he => by subst he; simp [updateEnv_same] at heq; exact hne heq
        simp only [updateEnv_ne _ _ hUW] at heq
        exact ⟨U, by dsimp [SOFormula.maxStrVar]; omega, heq, by simp [soHasFreeStr, hUW.symm, hu]⟩

private theorem soHasFreeStr_substNum (x z : Nat) :
    ∀ (φ : SOFormula) (X : Nat), soHasFreeStr X (φ.substNumRaw x (.var z)) = soHasFreeStr X φ := by
  have hnum : ∀ (t : NumTerm) (X : Nat), numHasStrVar X (t.substNum x (.var z)) = numHasStrVar X t := by
    intro t; induction t with
    | var u => intro X; dsimp only [NumTerm.substNum]; by_cases h : u = x <;> simp [h, numHasStrVar]
    | zero | one | len _ => intro _; rfl
    | add a b ia ib => intro X; dsimp only [NumTerm.substNum, numHasStrVar]; rw [ia X, ib X]
    | mul a b ia ib => intro X; dsimp only [NumTerm.substNum, numHasStrVar]; rw [ia X, ib X]
  have hb0 : ∀ (ψ : SigmaB0Form) (X : Nat), b0HasStrVar X (ψ.substNumRaw x (.var z)) = b0HasStrVar X ψ := by
    intro ψ; induction ψ with
    | eq a b | le a b | lt a b => intro X; dsimp only [SigmaB0Form.substNumRaw, b0HasStrVar]; rw [hnum a X, hnum b X]
    | mem t _ => intro X; dsimp only [SigmaB0Form.substNumRaw, b0HasStrVar]; rw [hnum t X]
    | const _ => intro _; rfl
    | neg φ ih => intro X; exact ih X
    | and φ ψ i1 i2 | or φ ψ i1 i2 => intro X; dsimp only [SigmaB0Form.substNumRaw, b0HasStrVar]; rw [i1 X, i2 X]
    | bAll y b φ ih | bEx y b φ ih =>
        intro X; dsimp only [SigmaB0Form.substNumRaw]
        by_cases hy : y = x <;> simp [hy, b0HasStrVar, hnum b X, ih X]
  intro φ; induction φ with
  | s0 ψ =>
      intro X; dsimp only [SOFormula.substNumRaw, SigmaB0Form.substNum, soHasFreeStr]
      rw [hb0 _ X, b0HasStrVar_freshen]
  | neg φ ih => intro X; exact ih X
  | and φ ψ i1 i2 | or φ ψ i1 i2 | imp φ ψ i1 i2 =>
      intro X; dsimp only [SOFormula.substNumRaw, soHasFreeStr]; rw [i1 X, i2 X]
  | bAll y b φ ih | bEx y b φ ih =>
      intro X; dsimp only [SOFormula.substNumRaw]
      by_cases hy : y = x <;> simp [hy, soHasFreeStr, hnum b X, ih X]
  | exStr _ t φ ih | allStr _ t φ ih =>
      intro X; dsimp only [SOFormula.substNumRaw, soHasFreeStr]; rw [hnum t X, ih X]

private theorem toSOCanonSO_substNum_var_gen :
    ∀ (φ : SOFormula) (x z d : Nat) (envN envN' envS : Nat → Option Nat),
      OpenNRel x z d envN envN' → envN x = some d →
      toSOCanonSO envN' envS (φ.substNum x (.var z)) =
        openSOCanon z d (toSOCanonSO envN envS φ)
  | .s0 ψ, x, z, d, envN, envN', envS, h, hxd =>
      congrArg SOCanon.s0 (toSOCanonB0_substNum_var_gen ψ x z d envN envN' envS h hxd)
  | .neg φ, x, z, d, envN, envN', envS, h, hxd =>
      congrArg SOCanon.neg (toSOCanonSO_substNum_var_gen φ x z d envN envN' envS h hxd)
  | .and φ ψ, x, z, d, envN, envN', envS, h, hxd
  | .or φ ψ, x, z, d, envN, envN', envS, h, hxd
  | .imp φ ψ, x, z, d, envN, envN', envS, h, hxd => by
      dsimp only [SOFormula.substNum, toSOCanonSO, openSOCanon]
      rw [toSOCanonSO_substNum_var_gen φ x z d envN envN' envS h hxd,
        toSOCanonSO_substNum_var_gen ψ x z d envN envN' envS h hxd]
  | .bAll y b φ, x, z, d, envN, envN', envS, h, hxd => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        have ⟨hpush, hmiss⟩ := openNRel_push_shadow h
        simp only [↓reduceIte, toSOCanonSO, openSOCanon]
        rw [toSOCanonNum_substNum_var h hxd b, hpush, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b]
          congr 1
          let nextN := max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
          let eN := restrictDBEnv nextN envN
          let eN' := restrictDBEnv nextN envN'
          let eS := restrictDBEnv nextS envS
          have hxf : x < nextN := by dsimp [nextN]; omega
          have hzf : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
          have hr : OpenNRel x z d eN eN' :=
            { hz := by simp [eN', restrictDBEnv, hzf, h.hz]
              huniq := fun u hu => by
                by_cases hlt : u < nextN
                · simp [eN, restrictDBEnv, hlt] at hu; exact h.huniq u hu
                · simp [eN, restrictDBEnv, hlt] at hu
              hx := fun _ => by simp [eN', restrictDBEnv, hxf, h.hx hxd]
              hag := fun u => by
                by_cases hux : u = x
                · subst hux; left; exact ⟨rfl, by simp [eN, restrictDBEnv, hxf, hxd]⟩
                · right
                  by_cases hlt : u < nextN
                  · rcases h.hag u with ⟨hx, _⟩ | heq; exact absurd hx hux
                    simp [eN, eN', restrictDBEnv, hlt, heq]
                  · simp [eN, eN', restrictDBEnv, hlt] }
          have hxd1 : pushDBEnv nextN eN x = some (d + 1) := by
            simp [pushDBEnv, Ne.symm (by omega : nextN ≠ x), eN, restrictDBEnv, hxf, hxd]
          have hf1 := toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
            (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp [updateEnv_same]
              · simp [updateEnv_ne _ _ huy]; dsimp [nextN]; omega)
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp [pushDBEnv, updateEnv_same]
              · simp only [updateEnv_ne _ _ huy]
                have hne : u ≠ nextN := by dsimp [nextN]; omega
                simp [pushDBEnv, hne, huy])
            (fun u k hu => by
              by_cases hun : u = nextN
              · subst hun; omega
              · simp only [pushDBEnv, hun, ↓reduceIte] at hu
                cases e : eN u <;> rw [e] at hu <;> simp at hu
                by_cases hlt : u < nextN; omega; simp [eN, restrictDBEnv, hlt] at e)
            (fun X hX => by dsimp [nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun X k hX => by by_cases hlt : X < nextS; exact hlt; simp [eS, restrictDBEnv, hlt] at hX)
          have hce1 : toSOCanonSO (pushDBEnv y envN) envS φ = toSOCanonSO (pushDBEnv y eN) eS φ := by
            refine toSOCanonSO_congr_free φ _ _ _ _ (fun u hu => ?_) (fun X hX => ?_)
            · by_cases huy : u = y
              · simp [pushDBEnv, huy]
              · have hlt : u < nextN := by
                  have := soHasFreeNum_le_max φ u hu; dsimp [nextN]; omega
                simp [pushDBEnv, huy, eN, restrictDBEnv, hlt]
            · have hlt : X < nextS := by
                have := soHasFreeStr_le_max φ X hX; dsimp [nextS]; omega
              simp [eS, restrictDBEnv, hlt]
          have hce2 : toSOCanonSO (pushDBEnv nextN envN') envS
              ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) =
              toSOCanonSO (pushDBEnv nextN eN') eS
              ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) := by
            refine toSOCanonSO_congr_free _ _ _ _ _ (fun u hu => ?_) (fun X hX => ?_)
            · by_cases hun : u = nextN
              · simp [pushDBEnv, hun]
              · have hlt : u < nextN := by
                  rcases soHasFreeNum_substNumRaw_var x z _ u hu with rfl | ⟨_, hf'⟩
                  · exact hzf
                  · obtain ⟨v, hv, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN)
                      id (nextN + 1) nextS u (fun v hv => by
                        by_cases hvy : v = y
                        · subst hvy; simp [updateEnv_same]
                        · simp [updateEnv_ne _ _ hvy]; dsimp [nextN]; omega) hf'
                    by_cases hvy : v = y
                    · subst hvy; simp [updateEnv_same] at heq; exact absurd heq.symm hun
                    · simp [updateEnv_ne _ _ hvy] at heq; subst heq; dsimp [nextN]; omega
                simp [pushDBEnv, hun, eN', restrictDBEnv, hlt]
            · rw [soHasFreeStr_substNum] at hX
              obtain ⟨U, hU, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS X
                (fun U hU => by dsimp [nextS]; omega) hX
              dsimp only [id] at heq; subst heq
              have hlt : U < nextS := by dsimp [nextS]; omega
              simp [eS, restrictDBEnv, hlt]
          rw [hce2, toSOCanonSO_substNumRaw_var _ x z (d + 1) (pushDBEnv nextN eN) (pushDBEnv nextN eN') eS
            (soBoundsGe_mono (by dsimp [nextN, NumTerm.maxVar]; omega) (Nat.zero_le _) _
              (soFreshen_boundsGe φ _ _ _ _))
            (openNRel_push hr (by dsimp [nextN]; omega) (by dsimp [nextN, NumTerm.maxVar]; omega)) hxd1,
            hf1, hce1]
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b]
          congr 1
          have hyz' : y ≠ z := by dsimp [NumTerm.maxVar] at hyz; omega
          have hxd' : pushDBEnv y envN x = some (d + 1) := by simp [pushDBEnv, Ne.symm hyx, hxd]
          exact toSOCanonSO_substNum_var_gen φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
            (openNRel_push h hyx hyz') hxd'
  | .bEx y b φ, x, z, d, envN, envN', envS, h, hxd => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · subst hyx
        have ⟨hpush, hmiss⟩ := openNRel_push_shadow h
        simp only [↓reduceIte, toSOCanonSO, openSOCanon]
        rw [toSOCanonNum_substNum_var h hxd b, hpush, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b]
          congr 1
          let nextN := max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1
          let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
          let eN := restrictDBEnv nextN envN
          let eN' := restrictDBEnv nextN envN'
          let eS := restrictDBEnv nextS envS
          have hxf : x < nextN := by dsimp [nextN]; omega
          have hzf : z < nextN := by dsimp [nextN, NumTerm.maxVar]; omega
          have hr : OpenNRel x z d eN eN' :=
            { hz := by simp [eN', restrictDBEnv, hzf, h.hz]
              huniq := fun u hu => by
                by_cases hlt : u < nextN
                · simp [eN, restrictDBEnv, hlt] at hu; exact h.huniq u hu
                · simp [eN, restrictDBEnv, hlt] at hu
              hx := fun _ => by simp [eN', restrictDBEnv, hxf, h.hx hxd]
              hag := fun u => by
                by_cases hux : u = x
                · subst hux; left; exact ⟨rfl, by simp [eN, restrictDBEnv, hxf, hxd]⟩
                · right
                  by_cases hlt : u < nextN
                  · rcases h.hag u with ⟨hx, _⟩ | heq; exact absurd hx hux
                    simp [eN, eN', restrictDBEnv, hlt, heq]
                  · simp [eN, eN', restrictDBEnv, hlt] }
          have hxd1 : pushDBEnv nextN eN x = some (d + 1) := by
            simp [pushDBEnv, Ne.symm (by omega : nextN ≠ x), eN, restrictDBEnv, hxf, hxd]
          have hf1 := toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
            (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp [updateEnv_same]
              · simp [updateEnv_ne _ _ huy]; dsimp [nextN]; omega)
            (fun u hu => by
              by_cases huy : u = y
              · subst huy; simp [pushDBEnv, updateEnv_same]
              · simp only [updateEnv_ne _ _ huy]
                have hne : u ≠ nextN := by dsimp [nextN]; omega
                simp [pushDBEnv, hne, huy])
            (fun u k hu => by
              by_cases hun : u = nextN
              · subst hun; omega
              · simp only [pushDBEnv, hun, ↓reduceIte] at hu
                cases e : eN u <;> rw [e] at hu <;> simp at hu
                by_cases hlt : u < nextN; omega; simp [eN, restrictDBEnv, hlt] at e)
            (fun X hX => by dsimp [nextS]; omega) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
            (fun X k hX => by by_cases hlt : X < nextS; exact hlt; simp [eS, restrictDBEnv, hlt] at hX)
          have hce1 : toSOCanonSO (pushDBEnv y envN) envS φ = toSOCanonSO (pushDBEnv y eN) eS φ := by
            refine toSOCanonSO_congr_free φ _ _ _ _ (fun u hu => ?_) (fun X hX => ?_)
            · by_cases huy : u = y
              · simp [pushDBEnv, huy]
              · have hlt : u < nextN := by
                  have := soHasFreeNum_le_max φ u hu; dsimp [nextN]; omega
                simp [pushDBEnv, huy, eN, restrictDBEnv, hlt]
            · have hlt : X < nextS := by
                have := soHasFreeStr_le_max φ X hX; dsimp [nextS]; omega
              simp [eS, restrictDBEnv, hlt]
          have hce2 : toSOCanonSO (pushDBEnv nextN envN') envS
              ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) =
              toSOCanonSO (pushDBEnv nextN eN') eS
              ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) := by
            refine toSOCanonSO_congr_free _ _ _ _ _ (fun u hu => ?_) (fun X hX => ?_)
            · by_cases hun : u = nextN
              · simp [pushDBEnv, hun]
              · have hlt : u < nextN := by
                  rcases soHasFreeNum_substNumRaw_var x z _ u hu with rfl | ⟨_, hf'⟩
                  · exact hzf
                  · obtain ⟨v, hv, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN)
                      id (nextN + 1) nextS u (fun v hv => by
                        by_cases hvy : v = y
                        · subst hvy; simp [updateEnv_same]
                        · simp [updateEnv_ne _ _ hvy]; dsimp [nextN]; omega) hf'
                    by_cases hvy : v = y
                    · subst hvy; simp [updateEnv_same] at heq; exact absurd heq.symm hun
                    · simp [updateEnv_ne _ _ hvy] at heq; subst heq; dsimp [nextN]; omega
                simp [pushDBEnv, hun, eN', restrictDBEnv, hlt]
            · rw [soHasFreeStr_substNum] at hX
              obtain ⟨U, hU, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS X
                (fun U hU => by dsimp [nextS]; omega) hX
              dsimp only [id] at heq; subst heq
              have hlt : U < nextS := by dsimp [nextS]; omega
              simp [eS, restrictDBEnv, hlt]
          rw [hce2, toSOCanonSO_substNumRaw_var _ x z (d + 1) (pushDBEnv nextN eN) (pushDBEnv nextN eN') eS
            (soBoundsGe_mono (by dsimp [nextN, NumTerm.maxVar]; omega) (Nat.zero_le _) _
              (soFreshen_boundsGe φ _ _ _ _))
            (openNRel_push hr (by dsimp [nextN]; omega) (by dsimp [nextN, NumTerm.maxVar]; omega)) hxd1,
            hf1, hce1]
        · simp only [hyx, ↓reduceIte, hyz, toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b]
          congr 1
          have hyz' : y ≠ z := by dsimp [NumTerm.maxVar] at hyz; omega
          have hxd' : pushDBEnv y envN x = some (d + 1) := by simp [pushDBEnv, Ne.symm hyx, hxd]
          exact toSOCanonSO_substNum_var_gen φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
            (openNRel_push h hyx hyz') hxd'
  | .exStr X t φ, x, z, d, envN, envN', envS, h, hxd => by
      have hf : NumTerm.hasStrVar X (NumTerm.var z) = false := rfl
      simp only [SOFormula.substNum, hf, Bool.false_eq_true, ↓reduceIte, toSOCanonSO, openSOCanon]
      rw [toSOCanonNum_substNum_var h hxd t,
        toSOCanonSO_substNum_var_gen φ x z d envN envN' (pushDBEnv X envS) h hxd]
  | .allStr X t φ, x, z, d, envN, envN', envS, h, hxd => by
      have hf : NumTerm.hasStrVar X (NumTerm.var z) = false := rfl
      simp only [SOFormula.substNum, hf, Bool.false_eq_true, ↓reduceIte, toSOCanonSO, openSOCanon]
      rw [toSOCanonNum_substNum_var h hxd t,
        toSOCanonSO_substNum_var_gen φ x z d envN envN' (pushDBEnv X envS) h hxd]

private theorem toSOCanonSO_substNum_var (φ : SOFormula) (x z d : Nat)
    (envN envN' envS : Nat → Option Nat)
    (hzf : ∀ u, envN u = some d → u = x) (hxz : envN' z = none)
    (hx : envN x = some d → envN' x = none)
    (hag : ∀ u, (u = x ∧ envN x = some d) ∨ envN' u = envN u)
    (hxd : envN x = some d) :
    toSOCanonSO envN' envS (φ.substNum x (.var z)) =
      openSOCanon z d (toSOCanonSO envN envS φ) :=
  toSOCanonSO_substNum_var_gen φ x z d envN envN' envS
    { hz := hxz, huniq := hzf, hx := hx, hag := hag } hxd

/-- Open bound string de-Bruijn index `d` with free variable `Z` in `SOCanonNum`. -/
def openSOCanonStrNum (Z d : Nat) : SOCanonNum → SOCanonNum
  | .nfvar x => .nfvar x
  | .nbvar k => .nbvar k
  | .zero => .zero
  | .one => .one
  | .sfvar X => .sfvar X
  | .sbvar k => if k = d then .sfvar Z else .sbvar k
  | .add a b => .add (openSOCanonStrNum Z d a) (openSOCanonStrNum Z d b)
  | .mul a b => .mul (openSOCanonStrNum Z d a) (openSOCanonStrNum Z d b)

/-- Open bound string de-Bruijn index `d` with free variable `Z` in `SOCanonB0`. -/
def openSOCanonStrB0 (Z d : Nat) : SOCanonB0 → SOCanonB0
  | .eq a b => .eq (openSOCanonStrNum Z d a) (openSOCanonStrNum Z d b)
  | .le a b => .le (openSOCanonStrNum Z d a) (openSOCanonStrNum Z d b)
  | .lt a b => .lt (openSOCanonStrNum Z d a) (openSOCanonStrNum Z d b)
  | .mem t (some k) _ =>
      if k = d then .mem (openSOCanonStrNum Z d t) none Z
      else .mem (openSOCanonStrNum Z d t) (some k) 0
  | .mem t none X => .mem (openSOCanonStrNum Z d t) none X
  | .const b => .const b
  | .neg φ => .neg (openSOCanonStrB0 Z d φ)
  | .and φ ψ => .and (openSOCanonStrB0 Z d φ) (openSOCanonStrB0 Z d ψ)
  | .or φ ψ => .or (openSOCanonStrB0 Z d φ) (openSOCanonStrB0 Z d ψ)
  | .bAll b φ => .bAll (openSOCanonStrNum Z d b) (openSOCanonStrB0 Z d φ)
  | .bEx b φ => .bEx (openSOCanonStrNum Z d b) (openSOCanonStrB0 Z d φ)

/-- Open bound string de-Bruijn index `d` with free variable `Z` in `SOCanon`. -/
def openSOCanonStr (Z : Nat) : Nat → SOCanon → SOCanon
  | d, .s0 φ => .s0 (openSOCanonStrB0 Z d φ)
  | d, .neg φ => .neg (openSOCanonStr Z d φ)
  | d, .and φ ψ => .and (openSOCanonStr Z d φ) (openSOCanonStr Z d ψ)
  | d, .or φ ψ => .or (openSOCanonStr Z d φ) (openSOCanonStr Z d ψ)
  | d, .imp φ ψ => .imp (openSOCanonStr Z d φ) (openSOCanonStr Z d ψ)
  | d, .bAll b φ => .bAll (openSOCanonStrNum Z d b) (openSOCanonStr Z d φ)
  | d, .bEx b φ => .bEx (openSOCanonStrNum Z d b) (openSOCanonStr Z d φ)
  | d, .exStr t φ => .exStr (openSOCanonStrNum Z d t) (openSOCanonStr Z (d + 1) φ)
  | d, .allStr t φ => .allStr (openSOCanonStrNum Z d t) (openSOCanonStr Z (d + 1) φ)

private theorem openSOCanonStrNum_noop {Z d : Nat} {envN envS : Nat → Option Nat}
    (hmiss : ∀ U, envS U ≠ some d) :
    ∀ t, openSOCanonStrNum Z d (toSOCanonNum envN envS t) = toSOCanonNum envN envS t
  | .var x => by dsimp only [toSOCanonNum]; cases envN x <;> rfl
  | .zero | .one => rfl
  | .len X => by
      dsimp only [toSOCanonNum]
      cases hX : envS X with
      | none => rfl
      | some k =>
          have hkd : k ≠ d := fun h => hmiss X (by simp [hX, h])
          simp [openSOCanonStrNum, hkd]
  | .add a b => by
      dsimp only [toSOCanonNum, openSOCanonStrNum]
      rw [openSOCanonStrNum_noop hmiss a, openSOCanonStrNum_noop hmiss b]
  | .mul a b => by
      dsimp only [toSOCanonNum, openSOCanonStrNum]
      rw [openSOCanonStrNum_noop hmiss a, openSOCanonStrNum_noop hmiss b]

private theorem openSOCanonStrB0_noop {Z : Nat} :
    ∀ (φ : SigmaB0Form) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ U, envS U ≠ some d) →
      openSOCanonStrB0 Z d (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h a, openSOCanonStrNum_noop h b]
  | .le a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h a, openSOCanonStrNum_noop h b]
  | .lt a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h a, openSOCanonStrNum_noop h b]
  | .mem t X, d, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases hX : envS X with
      | none => simp [openSOCanonStrB0, openSOCanonStrNum_noop h t]
      | some k =>
          have hkd : k ≠ d := fun he => h X (by simp [hX, he])
          simp [openSOCanonStrB0, hkd, openSOCanonStrNum_noop h t]
  | .const _, _, _, _, _ => rfl
  | .neg φ, d, envN, envS, h =>
      congrArg SOCanonB0.neg (openSOCanonStrB0_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrB0_noop φ d envN envS h, openSOCanonStrB0_noop ψ d envN envS h]
  | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrB0_noop φ d envN envS h, openSOCanonStrB0_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h b, openSOCanonStrB0_noop φ d (pushDBEnv y envN) envS h]
  | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h b, openSOCanonStrB0_noop φ d (pushDBEnv y envN) envS h]

private theorem openSOCanonStr_noop {Z : Nat} :
    ∀ (φ : SOFormula) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ U, envS U ≠ some d) →
      openSOCanonStr Z d (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, d, envN, envS, h =>
      congrArg SOCanon.s0 (openSOCanonStrB0_noop φ d envN envS h)
  | .neg φ, d, envN, envS, h =>
      congrArg SOCanon.neg (openSOCanonStr_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStr_noop φ d envN envS h, openSOCanonStr_noop ψ d envN envS h]
  | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStr_noop φ d envN envS h, openSOCanonStr_noop ψ d envN envS h]
  | .imp φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStr_noop φ d envN envS h, openSOCanonStr_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h b, openSOCanonStr_noop φ d (pushDBEnv y envN) envS h]
  | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h b, openSOCanonStr_noop φ d (pushDBEnv y envN) envS h]
  | .exStr W t φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h t, openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) ?_]
      intro U hU
      by_cases hUW : U = W
      · simp [pushDBEnv, hUW] at hU
      · simp only [pushDBEnv, hUW, ↓reduceIte] at hU
        cases e : envS U <;> rw [e] at hU <;> simp at hU
        exact h U (by simp [e, hU])
  | .allStr W t φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h t, openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) ?_]
      intro U hU
      by_cases hUW : U = W
      · simp [pushDBEnv, hUW] at hU
      · simp only [pushDBEnv, hUW, ↓reduceIte] at hU
        cases e : envS U <;> rw [e] at hU <;> simp at hU
        exact h U (by simp [e, hU])

private structure OpenSRel (Y Z d : Nat) (envS envS' : Nat → Option Nat) : Prop where
  hz : envS' Z = none
  huniq : ∀ U, envS U = some d → U = Y
  hY : envS Y = some d → envS' Y = none
  hag : ∀ U, (U = Y ∧ envS Y = some d) ∨ envS' U = envS U

private theorem openSRel_push_shadow {Y Z d : Nat} {envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') :
    pushDBEnv Y envS' = pushDBEnv Y envS ∧ ∀ U, pushDBEnv Y envS U ≠ some (d + 1) := by
  refine ⟨?_, ?_⟩
  · funext U
    by_cases hUY : U = Y
    · simp [pushDBEnv, hUY]
    · rcases h.hag U with ⟨hY, _⟩ | heq
      · exact absurd hY hUY
      · simp [pushDBEnv, hUY, heq]
  · intro U hU
    by_cases hUY : U = Y
    · simp [pushDBEnv, hUY] at hU
    · simp only [pushDBEnv, hUY, ↓reduceIte] at hU
      cases e : envS U <;> rw [e] at hU <;> simp at hU
      exact hUY (h.huniq U (by rw [e, hU]))

private theorem openSRel_push {Y Z d W : Nat} {envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') (hWY : W ≠ Y) (hWZ : W ≠ Z) :
    OpenSRel Y Z (d + 1) (pushDBEnv W envS) (pushDBEnv W envS') where
  hz := by simp [pushDBEnv, Ne.symm hWZ, h.hz]
  huniq U hU := by
    by_cases hUW : U = W
    · simp [pushDBEnv, hUW] at hU
    · simp only [pushDBEnv, hUW, ↓reduceIte] at hU
      cases e : envS U <;> rw [e] at hU <;> simp at hU
      exact h.huniq U (by rw [e, hU])
  hY hp := by
    have hYW : Y ≠ W := Ne.symm hWY
    simp only [pushDBEnv, hYW, ↓reduceIte] at hp
    cases e : envS Y <;> rw [e] at hp <;> simp at hp
    simp [pushDBEnv, hYW, h.hY (by rw [e, hp])]
  hag U := by
    by_cases hUW : U = W
    · right; simp [pushDBEnv, hUW]
    · by_cases hUY : U = Y
      · subst hUY
        by_cases hdY : envS U = some d
        · left; exact ⟨rfl, by simp [pushDBEnv, hUW, hdY]⟩
        · right
          rcases h.hag U with ⟨_, hd⟩ | heq
          · exact absurd hd hdY
          · simp [pushDBEnv, hUW, heq]
      · right
        rcases h.hag U with ⟨hY, _⟩ | heq
        · exact absurd hY hUY
        · simp [pushDBEnv, hUW, heq]

private theorem toSOCanonNum_renameStr {Y Z d : Nat} {envN envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') (hYd : envS Y = some d) :
    ∀ t, toSOCanonNum envN envS' (numTermRenameStr Y Z t) =
      openSOCanonStrNum Z d (toSOCanonNum envN envS t)
  | .var x => by dsimp only [numTermRenameStr, toSOCanonNum]; cases envN x <;> rfl
  | .zero | .one => rfl
  | .len U => by
      dsimp only [numTermRenameStr, toSOCanonNum]
      by_cases hUY : U = Y
      · subst hUY; simp [↓reduceIte, h.hz, hYd, openSOCanonStrNum]
      · simp only [hUY, ↓reduceIte]
        rcases h.hag U with ⟨hY, _⟩ | heq
        · exact absurd hY hUY
        · rw [heq]
          cases hU : envS U with
          | none => rfl
          | some k =>
              have hkd : k ≠ d := fun hk => hUY (h.huniq U (by rw [hU, hk]))
              simp [openSOCanonStrNum, hkd]
  | .add a b => by
      dsimp only [numTermRenameStr, toSOCanonNum, openSOCanonStrNum]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]
  | .mul a b => by
      dsimp only [numTermRenameStr, toSOCanonNum, openSOCanonStrNum]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]

private theorem toSOCanonB0_renameStr {Y Z d : Nat} :
    ∀ (φ : SigmaB0Form) (envN envS envS' : Nat → Option Nat),
      OpenSRel Y Z d envS envS' → envS Y = some d →
      toSOCanonB0 envN envS' (sigmaB0RenameStr Y Z φ) =
        openSOCanonStrB0 Z d (toSOCanonB0 envN envS φ)
  | .eq a b, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]
  | .le a b, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]
  | .lt a b, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]
  | .mem t U, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0]
      by_cases hUY : U = Y
      · subst hUY
        simp only [↓reduceIte, h.hz, hYd, openSOCanonStrB0, toSOCanonNum_renameStr h hYd t]
      · simp only [hUY, ↓reduceIte]
        rcases h.hag U with ⟨hY, _⟩ | heq
        · exact absurd hY hUY
        · rw [heq]
          cases hU : envS U with
          | none => simp [openSOCanonStrB0, toSOCanonNum_renameStr h hYd t]
          | some k =>
              have hkd : k ≠ d := fun hk => hUY (h.huniq U (by rw [hU, hk]))
              simp [openSOCanonStrB0, hkd, toSOCanonNum_renameStr h hYd t]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, envN, envS, envS', h, hYd =>
      congrArg SOCanonB0.neg (toSOCanonB0_renameStr φ envN envS envS' h hYd)
  | .and φ ψ, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonB0_renameStr φ envN envS envS' h hYd,
        toSOCanonB0_renameStr ψ envN envS envS' h hYd]
  | .or φ ψ, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonB0_renameStr φ envN envS envS' h hYd,
        toSOCanonB0_renameStr ψ envN envS envS' h hYd]
  | .bAll x b φ, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd b,
        toSOCanonB0_renameStr φ (pushDBEnv x envN) envS envS' h hYd]
  | .bEx x b φ, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd b,
        toSOCanonB0_renameStr φ (pushDBEnv x envN) envS envS' h hYd]

private theorem toSOCanonSO_renameStr_gen {Y Z : Nat} :
    ∀ (φ : SOFormula) (d : Nat) (envN envS envS' : Nat → Option Nat),
      OpenSRel Y Z d envS envS' → envS Y = some d →
      (Z = Y ∨ φ.hasBoundStrVar Z = false) →
      toSOCanonSO envN envS' (φ.renameStr Y Z) =
        openSOCanonStr Z d (toSOCanonSO envN envS φ)
  | .s0 φ, d, envN, envS, envS', h, hYd, _ =>
      congrArg SOCanon.s0 (toSOCanonB0_renameStr φ envN envS envS' h hYd)
  | .neg φ, d, envN, envS, envS', h, hYd, hZ =>
      congrArg SOCanon.neg (toSOCanonSO_renameStr_gen φ d envN envS envS' h hYd hZ)
  | .and φ ψ, d, envN, envS, envS', h, hYd, hZ => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonSO_renameStr_gen φ d envN envS envS' h hYd h1,
        toSOCanonSO_renameStr_gen ψ d envN envS envS' h hYd h2]
  | .or φ ψ, d, envN, envS, envS', h, hYd, hZ => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonSO_renameStr_gen φ d envN envS envS' h hYd h1,
        toSOCanonSO_renameStr_gen ψ d envN envS envS' h hYd h2]
  | .imp φ ψ, d, envN, envS, envS', h, hYd, hZ => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.1
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
        simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonSO_renameStr_gen φ d envN envS envS' h hYd h1,
        toSOCanonSO_renameStr_gen ψ d envN envS envS' h hYd h2]
  | .bAll x b φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd b,
        toSOCanonSO_renameStr_gen φ d (pushDBEnv x envN) envS envS' h hYd hZ]
  | .bEx x b φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd b,
        toSOCanonSO_renameStr_gen φ d (pushDBEnv x envN) envS envS' h hYd hZ]
  | .exStr W t φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd t]
      by_cases hWY : W = Y
      · subst hWY
        have ⟨hpush, hmiss⟩ := openSRel_push_shadow h
        simp only [↓reduceIte, toSOCanonSO]
        rw [hpush, openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) hmiss]
      · have hWZ : W ≠ Z := by
          rcases hZ with rfl | hh
          · exact hWY
          · simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hh
            exact hh.1
        have hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2
        have hYd' : pushDBEnv W envS Y = some (d + 1) := by simp [pushDBEnv, Ne.symm hWY, hYd]
        simp only [hWY, ↓reduceIte, toSOCanonSO]
        rw [toSOCanonSO_renameStr_gen φ (d + 1) envN (pushDBEnv W envS) (pushDBEnv W envS')
          (openSRel_push h hWY hWZ) hYd' hZφ]
  | .allStr W t φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd t]
      by_cases hWY : W = Y
      · subst hWY
        have ⟨hpush, hmiss⟩ := openSRel_push_shadow h
        simp only [↓reduceIte, toSOCanonSO]
        rw [hpush, openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) hmiss]
      · have hWZ : W ≠ Z := by
          rcases hZ with rfl | hh
          · exact hWY
          · simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff,
              decide_eq_false_iff_not] at hh
            exact hh.1
        have hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh => by
          simp only [SOFormula.hasBoundStrVar, Bool.or_eq_false_iff] at hh; exact hh.2
        have hYd' : pushDBEnv W envS Y = some (d + 1) := by simp [pushDBEnv, Ne.symm hWY, hYd]
        simp only [hWY, ↓reduceIte, toSOCanonSO]
        rw [toSOCanonSO_renameStr_gen φ (d + 1) envN (pushDBEnv W envS) (pushDBEnv W envS')
          (openSRel_push h hWY hWZ) hYd' hZφ]

/-- Opening top-level string binder `Y` with `Z` matches `SOFormula.renameStr`. -/
theorem toSOCanonSO_renameStr_open0 (Y Z : Nat) (φ : SOFormula)
    (hZ : Z = Y ∨ φ.hasBoundStrVar Z = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.renameStr Y Z) =
      openSOCanonStr Z 0 (toSOCanonSO (fun _ => none) (pushDBEnv Y (fun _ => none)) φ) :=
  toSOCanonSO_renameStr_gen φ 0 (fun _ => none) (pushDBEnv Y (fun _ => none)) (fun _ => none)
    { hz := rfl
      huniq := fun U hU => by
        by_cases hUY : U = Y <;> simp [pushDBEnv, hUY] at hU ⊢
      hY := fun _ => rfl
      hag := fun U => by
        by_cases hUY : U = Y
        · subst hUY; left; exact ⟨rfl, by simp [pushDBEnv]⟩
        · right; simp [pushDBEnv, hUY] }
    (by simp [pushDBEnv]) hZ

/-- Opening top-level numeric binder `x` with `z` matches `SOFormula.substNum`. -/
theorem toSOCanonSO_substNum_open0 (x z : Nat) (φ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.substNum x (.var z)) =
      openSOCanon z 0 (toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) φ) :=
  toSOCanonSO_substNum_var φ x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
    (fun u hu => by by_cases hux : u = x <;> simp [pushDBEnv, hux] at hu ⊢)
    rfl (fun _ => rfl)
    (fun u => by
      by_cases hux : u = x
      · subst hux; left; exact ⟨rfl, by simp [pushDBEnv]⟩
      · right; simp [pushDBEnv, hux])
    (by simp [pushDBEnv])

private theorem soQDepth_eq_of_toSOCanonSO :
    ∀ (φ₁ φ₂ : SOFormula) (envN₁ envS₁ envN₂ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      φ₁.soQDepth = φ₂.soQDepth
  | .s0 _, φ₂, _, _, _, _, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rfl
  | .neg φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i ψ₂; simp only [SOCanon.neg.injEq] at h
      exact congrArg (· + 1) (soQDepth_eq_of_toSOCanonSO φ₁ ψ₂ eN1 eS1 eN2 eS2 h)
  | .and a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanon.and.injEq] at h
      dsimp only [SOFormula.soQDepth]
      rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 h.1,
        soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 h.2]
  | .or a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanon.or.injEq] at h
      dsimp only [SOFormula.soQDepth]
      rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 h.1,
        soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 h.2]
  | .imp a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i a₂ b₂; simp only [SOCanon.imp.injEq] at h
      dsimp only [SOFormula.soQDepth]
      rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 h.1,
        soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 h.2]
  | .bAll x₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i x₂ _ ψ₂; simp only [SOCanon.bAll.injEq] at h
      exact congrArg (· + 1)
        (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2)
  | .bEx x₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i x₂ _ ψ₂; simp only [SOCanon.bEx.injEq] at h
      exact congrArg (· + 1)
        (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2)
  | .exStr X₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i X₂ _ ψ₂; simp only [SOCanon.exStr.injEq] at h
      exact congrArg (· + 1)
        (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) h.2)
  | .allStr X₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ <;> simp only [toSOCanonSO] at h <;> try contradiction
      rename_i X₂ _ ψ₂; simp only [SOCanon.allStr.injEq] at h
      exact congrArg (· + 1)
        (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) h.2)

private theorem isRank_eq_of_toSOCanonSO :
    ∀ (r : Nat) (φ₁ φ₂ : SOFormula) (envN₁ envS₁ envN₂ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      IsSigmaB r φ₁ = IsSigmaB r φ₂ ∧ IsPiB r φ₁ = IsPiB r φ₂
  | 0, φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      induction φ₁ generalizing φ₂ eN1 eS1 eN2 eS2 with
      | s0 _ =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> first | exact ⟨rfl, rfl⟩ | cases h
      | neg ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i ψ₂; simp only [SOCanon.neg.injEq] at h
          exact ih ψ₂ eN1 eS1 eN2 eS2 h
      | and a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.and.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
          exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
      | or a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.or.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
          exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
      | imp a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.imp.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
          exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
      | bAll x₁ _ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i x₂ _ ψ₂; simp only [SOCanon.bAll.injEq] at h
          exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2
      | bEx x₁ _ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i x₂ _ ψ₂; simp only [SOCanon.bEx.injEq] at h
          exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2
      | exStr _ _ _ =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> first | exact ⟨rfl, rfl⟩ | cases h
      | allStr _ _ _ =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> first | exact ⟨rfl, rfl⟩ | cases h
  | r + 1, φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      induction φ₁ generalizing φ₂ eN1 eS1 eN2 eS2 with
      | s0 _ => cases φ₂ <;> simp only [toSOCanonSO] at h <;> first | exact ⟨rfl, rfl⟩ | cases h
      | neg ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i ψ₂; simp only [SOCanon.neg.injEq] at h
          have hh := ih ψ₂ eN1 eS1 eN2 eS2 h
          exact ⟨hh.2, hh.1⟩
      | and a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.and.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_succ_and, isPiB_succ_and, ha.1, ha.2, hb.1, hb.2, and_self]
      | or a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.or.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_succ_or, isPiB_succ_or, ha.1, ha.2, hb.1, hb.2, and_self]
      | imp a₁ b₁ iha ihb =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i a₂ b₂; simp only [SOCanon.imp.injEq] at h
          have ha := iha a₂ eN1 eS1 eN2 eS2 h.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 h.2
          simp only [isSigmaB_succ_imp, isPiB_succ_imp, ha.1, ha.2, hb.1, hb.2, and_self]
      | bAll x₁ _ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i x₂ _ ψ₂; simp only [SOCanon.bAll.injEq] at h
          exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2
      | bEx x₁ _ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i x₂ _ ψ₂; simp only [SOCanon.bEx.injEq] at h
          exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 h.2
      | exStr X₁ t₁ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i X₂ t₂ ψ₂; simp only [SOCanon.exStr.injEq] at h
          have hsub := ih ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) h.2
          have hprev := (isRank_eq_of_toSOCanonSO r (.exStr X₁ t₁ ψ₁) (.exStr X₂ t₂ ψ₂)
            eN1 eS1 eN2 eS2 (by simp only [toSOCanonSO, h.1, h.2])).1
          refine ⟨?_, ?_⟩
          · simp only [isSigmaB_succ_exStr]; exact hsub.1
          · simp only [isPiB_succ_exStr]; exact hprev
      | allStr X₁ t₁ ψ₁ ih =>
          cases φ₂ <;> simp only [toSOCanonSO] at h <;> try cases h
          rename_i X₂ t₂ ψ₂; simp only [SOCanon.allStr.injEq] at h
          have hsub := ih ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) h.2
          have hprev := (isRank_eq_of_toSOCanonSO r (.allStr X₁ t₁ ψ₁) (.allStr X₂ t₂ ψ₂)
            eN1 eS1 eN2 eS2 (by simp only [toSOCanonSO, h.1, h.2])).2
          refine ⟨?_, ?_⟩
          · simp only [isSigmaB_succ_allStr]; exact hprev
          · simp only [isPiB_succ_allStr]; exact hsub.2

/-- Weaken a length-declaration context on the left in `ViProof`. -/
def viWeakLenPrefix {i : Nat} :
    ∀ (L : List (Nat × NumTerm)) {Γ Δ : List SOFormula},
      ViProof i [] Γ Δ → ViProof i L Γ Δ
  | [], _, _, pf => pf
  | p :: L, _, _, pf => .weakLen p (viWeakLenPrefix L pf)

private def viOfSOCanonAux (i : Nat) :
    ∀ (n : Nat) (φ₁ φ₂ : SOFormula),
      φ₁.soQDepth ≤ n →
      IsSigmaOrPiB (max 1 i) φ₁ = true →
      toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
        toSOCanonSO (fun _ => none) (fun _ => none) φ₂ →
      ViProof i [] [φ₁] [φ₂]
  | 0, φ₁, φ₂, hqd, _, hcan => by
      cases φ₁ with
      | s0 ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i ψ₂; simp only [SOCanon.s0.injEq] at hcan
          have hs := b0Canon_eq_implies_sameArithShape ψ₁ ψ₂ (fun _ => none) (fun _ => none)
            NumTerm.var NumTerm.var hcan (fun _ _ _ _ _ _ => rfl)
            (fun _ _ _ _ _ h => by simp at h)
          exact .ofV0Ext (Γ := [ψ₁]) (Δ := [ψ₂]) (v0ShapeEq ψ₁ ψ₂ hs).1
      | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _
      | exStr _ _ _ | allStr _ _ _ =>
          simp only [SOFormula.soQDepth] at hqd; omega
  | n + 1, φ₁, φ₂, hqd, hrank, hcan => by
      have hrank2 : IsSigmaOrPiB (max 1 i) φ₂ = true := by
        have hr := isRank_eq_of_toSOCanonSO (max 1 i) φ₁ φ₂ _ _ _ _ hcan
        simp only [IsSigmaOrPiB, ← hr.1, ← hr.2]; exact hrank
      have hqd2 : φ₂.soQDepth ≤ n + 1 :=
        (soQDepth_eq_of_toSOCanonSO φ₁ φ₂ _ _ _ _ hcan).symm ▸ hqd
      cases φ₁ with
      | s0 ψ₁ =>
          exact viOfSOCanonAux i 0 (.s0 ψ₁) φ₂ (Nat.le_refl 0) hrank hcan
      | neg ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i ψ₂; simp only [SOCanon.neg.injEq] at hcan
          have hqd' : ψ₂.soQDepth ≤ n := by
            simp only [SOFormula.soQDepth] at hqd2; omega
          have hrank' : IsSigmaOrPiB (max 1 i) ψ₂ = true := by
            simpa only [isSigmaOrPiB_neg] using hrank2
          have ih := viOfSOCanonAux i n ψ₂ ψ₁ hqd' hrank' hcan.symm
          exact .negR ψ₂ (viSwapL (.negL ψ₁ ih))
      | and a₁ b₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i a₂ b₂; simp only [SOCanon.and.injEq] at hcan
          have ha := isSigmaOrPiB_and_elim hrank
          have ih1 := viOfSOCanonAux i n a₁ a₂ (by simp only [SOFormula.soQDepth] at hqd; omega)
            ha.1 hcan.1
          have ih2 := viOfSOCanonAux i n b₁ b₂ (by simp only [SOFormula.soQDepth] at hqd; omega)
            ha.2 hcan.2
          exact .andL a₁ b₁ (.andR a₂ b₂ (viStructL (by viMem) ih1) (viStructL (by viMem) ih2))
      | or a₁ b₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i a₂ b₂; simp only [SOCanon.or.injEq] at hcan
          have ha := isSigmaOrPiB_or_elim hrank
          have ih1 := viOfSOCanonAux i n a₁ a₂ (by simp only [SOFormula.soQDepth] at hqd; omega)
            ha.1 hcan.1
          have ih2 := viOfSOCanonAux i n b₁ b₂ (by simp only [SOFormula.soQDepth] at hqd; omega)
            ha.2 hcan.2
          exact .orR a₂ b₂ (.orL a₁ b₁ (viStructR (by viMem) ih1) (viStructR (by viMem) ih2))
      | imp a₁ b₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i a₂ b₂; simp only [SOCanon.imp.injEq] at hcan
          have ha := isSigmaOrPiB_imp_elim hrank
          have hb := isSigmaOrPiB_imp_elim hrank2
          have ih1 := viOfSOCanonAux i n a₂ a₁ (by simp only [SOFormula.soQDepth] at hqd2; omega)
            hb.1 hcan.1.symm
          have ih2 := viOfSOCanonAux i n b₁ b₂ (by simp only [SOFormula.soQDepth] at hqd; omega)
            ha.2 hcan.2
          exact .impR a₂ b₂
            (viSwapL (.impL a₁ b₁ (viSwapR (.weakR b₂ ih1)) (viSwapL (.weakL a₂ ih2))))
      | bAll x₁ b₁ ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i x₂ b₂ ψ₂; simp only [SOCanon.bAll.injEq] at hcan
          have hbeq : b₁ = b₂ := toSOCanonNum_none_inj hcan.1
          subst hbeq
          let z := max ψ₁.maxNumVar (max ψ₂.maxNumVar (max b₁.maxVar (max x₁ x₂))) + 1
          have hcan' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
              toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) := by
            rw [toSOCanonSO_substNum_open0, toSOCanonSO_substNum_open0, hcan.2]
          have hqd' : (ψ₁.substNum x₁ (.var z)).soQDepth ≤ n := by
            rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega
          have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
            rw [isSigmaOrPiB_substNum]; exact isSigmaOrPiB_bAll_elim hrank
          have ih := viOfSOCanonAux i n _ _ hqd' hr' hcan'
          have hlow : AllSigmaOrPiB (max 1 i) [SOFormula.bAll x₁ b₁ ψ₁] = true := by
            simp [AllSigmaOrPiB, hrank]
          have hfr : (∀ p ∈ ([] : List (Nat × NumTerm)), p.2.maxVar < z) ∧ b₁.maxVar < z ∧
              ψ₂.maxNumVar < z ∧ (∀ γ ∈ [SOFormula.bAll x₁ b₁ ψ₁], γ.maxNumVar < z) ∧
              (∀ δ ∈ ([] : List SOFormula), δ.maxNumVar < z) :=
            ⟨(fun _ h => nomatch h), by dsimp [z]; omega, by dsimp [z]; omega,
             fun γ hγ => by
               rcases List.mem_singleton.mp hγ with rfl
               dsimp [SOFormula.maxNumVar, z]; omega,
             (fun _ h => nomatch h)⟩
          exact .bAllR x₂ z b₁ ψ₂ hlow rfl hfr (.bAllL x₁ b₁ (.var z) ψ₁ ih)
      | bEx x₁ b₁ ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i x₂ b₂ ψ₂; simp only [SOCanon.bEx.injEq] at hcan
          have hbeq : b₁ = b₂ := toSOCanonNum_none_inj hcan.1
          subst hbeq
          let z := max ψ₁.maxNumVar (max ψ₂.maxNumVar (max b₁.maxVar (max x₁ x₂))) + 1
          have hcan' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
              toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) := by
            rw [toSOCanonSO_substNum_open0, toSOCanonSO_substNum_open0, hcan.2]
          have hqd' : (ψ₁.substNum x₁ (.var z)).soQDepth ≤ n := by
            rw [soQDepth_substNum]; simp only [SOFormula.soQDepth] at hqd; omega
          have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
            rw [isSigmaOrPiB_substNum]; exact isSigmaOrPiB_bEx_elim hrank
          have ih := viOfSOCanonAux i n _ _ hqd' hr' hcan'
          have hlow : AllSigmaOrPiB (max 1 i) [SOFormula.bEx x₂ b₁ ψ₂] = true := by
            simp [AllSigmaOrPiB, hrank2]
          have hfr : (∀ p ∈ ([] : List (Nat × NumTerm)), p.2.maxVar < z) ∧ b₁.maxVar < z ∧
              ψ₁.maxNumVar < z ∧ (∀ γ ∈ ([] : List SOFormula), γ.maxNumVar < z) ∧
              (∀ δ ∈ [SOFormula.bEx x₂ b₁ ψ₂], δ.maxNumVar < z) :=
            ⟨(fun _ h => nomatch h), by dsimp [z]; omega, by dsimp [z]; omega,
             (fun _ h => nomatch h),
             fun δ hδ => by
               rcases List.mem_singleton.mp hδ with rfl
               dsimp [SOFormula.maxNumVar, z]; omega⟩
          exact .bExL x₁ z b₁ ψ₁ rfl hlow hfr (.bExR x₂ b₁ (.var z) ψ₂ ih)
      | exStr W₁ t₁ ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i W₂ t₂ ψ₂; simp only [SOCanon.exStr.injEq] at hcan
          have hteq : t₁ = t₂ := toSOCanonNum_none_inj hcan.1
          subst hteq
          let Z := max ψ₁.maxStrVar (max ψ₂.maxStrVar (max (numTermMaxStrVar t₁) (max W₁ W₂))) + 1
          have hZ1 : ψ₁.hasStrVar Z = false := SOFormula.hasStrVar_of_gt ψ₁ (by dsimp [Z]; omega)
          have hZ2 : ψ₂.hasStrVar Z = false := SOFormula.hasStrVar_of_gt ψ₂ (by dsimp [Z]; omega)
          have hcan' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr W₁ Z) =
              toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr W₂ Z) := by
            rw [toSOCanonSO_renameStr_open0 W₁ Z ψ₁
                (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)),
              toSOCanonSO_renameStr_open0 W₂ Z ψ₂
                (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)),
              hcan.2]
          have hqd' : (ψ₁.renameStr W₁ Z).soQDepth ≤ n := by
            rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega
          have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr W₁ Z) = true := by
            rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim hrank
          have ih := viWeakLenPrefix [(Z, t₁)] (viOfSOCanonAux i n _ _ hqd' hr' hcan')
          have hZt : t₁.hasStrVar Z = false := numTerm_hasStrVar_of_gt t₁ (by dsimp [Z]; omega)
          refine .exStrL W₁ Z t₁ ψ₁ (fun _ h => by cases h) hZt
            (fun _ h => by cases h) (fun δ hδ => ?_) (Or.inr hZ1)
            (.exStrRename W₂ Z t₁ ψ₂ List.mem_cons_self
              (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)) ih)
          rcases List.mem_singleton.mp hδ with rfl
          dsimp [SOFormula.hasFreeStrVar]
          have hW2Z : W₂ ≠ Z := by dsimp [Z]; omega
          simp [hZt, hW2Z, SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ₂ hZ2]
      | allStr W₁ t₁ ψ₁ =>
          cases φ₂ <;> simp only [toSOCanonSO] at hcan <;> try contradiction
          rename_i W₂ t₂ ψ₂; simp only [SOCanon.allStr.injEq] at hcan
          have hteq : t₁ = t₂ := toSOCanonNum_none_inj hcan.1
          subst hteq
          let Z := max ψ₁.maxStrVar (max ψ₂.maxStrVar (max (numTermMaxStrVar t₁) (max W₁ W₂))) + 1
          have hZ1 : ψ₁.hasStrVar Z = false := SOFormula.hasStrVar_of_gt ψ₁ (by dsimp [Z]; omega)
          have hZ2 : ψ₂.hasStrVar Z = false := SOFormula.hasStrVar_of_gt ψ₂ (by dsimp [Z]; omega)
          have hcan' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr W₁ Z) =
              toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr W₂ Z) := by
            rw [toSOCanonSO_renameStr_open0 W₁ Z ψ₁
                (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)),
              toSOCanonSO_renameStr_open0 W₂ Z ψ₂
                (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)),
              hcan.2]
          have hqd' : (ψ₁.renameStr W₁ Z).soQDepth ≤ n := by
            rw [soQDepth_renameStr]; simp only [SOFormula.soQDepth] at hqd; omega
          have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr W₁ Z) = true := by
            rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim hrank
          have ih := viWeakLenPrefix [(Z, t₁)] (viOfSOCanonAux i n _ _ hqd' hr' hcan')
          have hZt : t₁.hasStrVar Z = false := numTerm_hasStrVar_of_gt t₁ (by dsimp [Z]; omega)
          refine .allStrR W₂ Z t₁ ψ₂ (fun _ h => by cases h) hZt
            (fun γ hγ => ?_) (fun _ h => by cases h) (Or.inr hZ2)
            (.allStrRename W₁ Z t₁ ψ₁ List.mem_cons_self
              (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)) ih)
          rcases List.mem_singleton.mp hγ with rfl
          dsimp [SOFormula.hasFreeStrVar]
          have hW1Z : W₁ ≠ Z := by dsimp [Z]; omega
          simp [hZt, hW1Z, SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ₁ hZ1]

/-- Syntactic `ViProof` equivalence for de-Bruijn alpha-equivalent `Σ^B_i ∪ Π^B_i` formulas
(`i`-bounded at `max 1 i`). -/
def viOfSOCanon {i : Nat} {L : List (Nat × NumTerm)} (φ₁ φ₂ : SOFormula)
    (hrank : IsSigmaOrPiB (max 1 i) φ₁ = true)
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂) :
    ViProof i L [φ₁] [φ₂] :=
  viWeakLenPrefix L (viOfSOCanonAux i φ₁.soQDepth φ₁ φ₂ (Nat.le_refl _) hrank hcan)

/-- Open top-level numeric binder `x` with fresh variable `z` inside `SigmaB0Form.substNum`. -/
theorem toSOCanonB0_substNum_open_push (x z : Nat) (φ : SigmaB0Form) :
    toSOCanonB0 (fun _ => none) (fun _ => none) (φ.substNum x (.var z)) =
      openSOCanonB0 z 0 (toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) φ) :=
  toSOCanonB0_substNum_var_gen φ x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none)
    (fun _ => none)
    { hz := rfl
      huniq := fun u hu => by by_cases hux : u = x <;> simp [pushDBEnv, hux] at hu ⊢
      hx := fun _ => rfl
      hag := fun u => by
        by_cases hux : u = x
        · subst hux; left; exact ⟨rfl, by simp [pushDBEnv]⟩
        · right; simp [pushDBEnv, hux] }
    (by simp [pushDBEnv])

/-- Open top-level numeric binder `x` with fresh variable `z` inside `SigmaB0Form.substNumRaw`. -/
theorem toSOCanonB0_substNumRaw_open_push (x z : Nat) (φ : SigmaB0Form)
    (hb : φ.boundVarsGe (z + 1)) :
    toSOCanonB0 (fun _ => none) (fun _ => none) (φ.substNumRaw x (.var z)) =
      openSOCanonB0 z 0 (toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) φ) :=
  toSOCanonB0_substNumRaw_var φ x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none)
    (fun _ => none) hb
    { hz := rfl
      huniq := fun u hu => by by_cases hux : u = x <;> simp [pushDBEnv, hux] at hu ⊢
      hx := fun _ => rfl
      hag := fun u => by
        by_cases hux : u = x
        · subst hux; left; exact ⟨rfl, by simp [pushDBEnv]⟩
        · right; simp [pushDBEnv, hux] }
    (by simp [pushDBEnv])

end PNP.SecondOrderPHHierarchy
