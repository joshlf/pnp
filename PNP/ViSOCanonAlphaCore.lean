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

private theorem le_max_l {x a b : Nat} (h : x ≤ a) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_left _ _)

private theorem le_max_r {x a b : Nat} (h : x ≤ b) : x ≤ max a b :=
  Nat.le_trans h (Nat.le_max_right _ _)

private theorem le_max_rl {x y a b : Nat} (h : x ≤ a) : x ≤ max y (max a b) :=
  le_max_r (le_max_l h)

private theorem le_max_rr {x y a b : Nat} (h : x ≤ b) : x ≤ max y (max a b) :=
  le_max_r (le_max_r h)

private theorem lt_succ_max_l {x a b : Nat} (h : x ≤ a) : x < max a b + 1 :=
  Nat.lt_succ_of_le (le_max_l h)

private theorem lt_succ_max_r {x a b : Nat} (h : x ≤ b) : x < max a b + 1 :=
  Nat.lt_succ_of_le (le_max_r h)

private theorem pushDBEnv_self (x : Nat) (env : Nat → Option Nat) : pushDBEnv x env x = some 0 :=
  ite_eq_left rfl

private theorem pushDBEnv_ne {x y : Nat} (env : Nat → Option Nat) (h : y ≠ x) :
    pushDBEnv x env y = (env y).map Nat.succ :=
  ite_eq_right h

private theorem pushDBEnv_eq_some_succ {x u d : Nat} {env : Nat → Option Nat}
    (h : pushDBEnv x env u = some (d + 1)) : u ≠ x ∧ env u = some d := by
  by_cases hux : u = x
  · rw [hux, pushDBEnv_self] at h; cases h
  · rw [pushDBEnv_ne env hux] at h
    cases he : env u with
    | none => rw [he] at h; cases h
    | some k => rw [he] at h; cases h; exact ⟨hux, rfl⟩

private theorem pushDBEnv_eq_none {x u : Nat} {env : Nat → Option Nat}
    (h : pushDBEnv x env u = none) : u ≠ x ∧ env u = none := by
  by_cases hux : u = x
  · rw [hux, pushDBEnv_self] at h; cases h
  · rw [pushDBEnv_ne env hux] at h
    cases he : env u with
    | none => exact ⟨hux, rfl⟩
    | some k => rw [he] at h; cases h

private theorem pushDBEnv_eq_some_zero {x u : Nat} {env : Nat → Option Nat}
    (h : pushDBEnv x env u = some 0) : u = x := by
  by_cases hux : u = x
  · exact hux
  · rw [pushDBEnv_ne env hux] at h; cases e : env u <;> rw [e] at h <;> cases h

private theorem pushDBEnv_ne_some_succ {y d : Nat} {env : Nat → Option Nat}
    (h : ∀ u, env u ≠ some d) : ∀ u, pushDBEnv y env u ≠ some (d + 1) :=
  fun u hu => h u (pushDBEnv_eq_some_succ hu).2

private theorem updateEnv_push_lt {ren : Nat → Nat} {x n y : Nat}
    (h : y ≠ x → ren y < n) : updateEnv ren x n y < n + 1 := by
  by_cases hyx : y = x
  · rw [hyx, updateEnv_same]; exact Nat.lt_succ_self n
  · rw [updateEnv_ne _ _ hyx]; exact Nat.lt_succ_of_lt (h hyx)

private theorem updateEnv_push_rel {ren : Nat → Nat} {x n y : Nat} {env₁ env₂ : Nat → Option Nat}
    (hyn : y ≠ x → ren y < n)
    (hN : y ≠ x → env₁ (ren y) = env₂ y ∧ (env₂ y = none → ren y = y)) :
    pushDBEnv n env₁ (updateEnv ren x n y) = pushDBEnv x env₂ y ∧
      (pushDBEnv x env₂ y = none → updateEnv ren x n y = y) := by
  by_cases hyx : y = x
  · subst hyx; rw [updateEnv_same, pushDBEnv_self, pushDBEnv_self]
    exact ⟨rfl, fun h => by cases h⟩
  · rw [updateEnv_ne _ _ hyx]
    have hne : ren y ≠ n := Nat.ne_of_lt (hyn hyx)
    have ⟨h1, h2⟩ := hN hyx
    rw [pushDBEnv_ne env₁ hne, pushDBEnv_ne env₂ hyx, h1]
    refine ⟨rfl, fun hnone => ?_⟩
    cases e2 : env₂ y with
    | none => exact h2 e2
    | some _ => rw [e2] at hnone; cases hnone

private theorem pushDBEnv_lt_succ {n y k : Nat} {env : Nat → Option Nat}
    (hb : ∀ y k, env y = some k → y < n) (hk : pushDBEnv n env y = some k) : y < n + 1 := by
  cases k with
  | zero => rw [pushDBEnv_eq_some_zero hk]; exact Nat.lt_succ_self n
  | succ k' => exact Nat.lt_succ_of_lt (hb y k' (pushDBEnv_eq_some_succ hk).2)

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
      dsimp only [SOFormula.substNumRaw]
      by_cases hy : y = x
      · rw [ite_eq_left hy]; rfl
      · rw [ite_eq_right hy]; exact congrArg (· + 1) (soQDepth_substNumRaw x s φ)
  | .exStr _ _ φ | .allStr _ _ φ => congrArg (· + 1) (soQDepth_substNumRaw x s φ)

/-- `SOFormula.substNum` preserves `soQDepth`. -/
theorem soQDepth_substNum (x : Nat) (s : NumTerm) :
    ∀ φ : SOFormula, (φ.substNum x s).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ => congrArg (· + 1) (soQDepth_substNum x s φ)
  | .and φ ψ | .or φ ψ | .imp φ ψ => by
      dsimp only [SOFormula.substNum, SOFormula.soQDepth]
      rw [soQDepth_substNum x s φ, soQDepth_substNum x s ψ]
  | .bAll y _ φ | .bEx y _ φ => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]; rfl
      · rw [ite_eq_right hyx]
        by_cases hyz : y ≤ s.maxVar
        · rw [ite_eq_left hyz]; dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNumRaw, soQDepth_freshen]
        · rw [ite_eq_right hyz]; exact congrArg (· + 1) (soQDepth_substNum x s φ)
  | .exStr X _ φ | .allStr X _ φ => by
      dsimp only [SOFormula.substNum]
      by_cases hX : s.hasStrVar X = true
      · rw [ite_eq_left hX]; dsimp only [SOFormula.soQDepth]; rw [soQDepth_substNumRaw, soQDepth_freshen]
      · rw [ite_eq_right hX]; exact congrArg (· + 1) (soQDepth_substNum x s φ)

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
      dsimp only [SOFormula.renameStr]
      by_cases hW : W = Y
      · rw [ite_eq_left hW]; rfl
      · rw [ite_eq_right hW]; exact congrArg (· + 1) (soQDepth_renameStr Y Z φ)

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
      dsimp only [SOFormula.substStrRaw]
      by_cases hW : W = Y
      · rw [ite_eq_left hW]; rfl
      · rw [ite_eq_right hW]; exact congrArg (· + 1) (soQDepth_substStrRaw Y F φ)

/-- `SOFormula.substStr` preserves `soQDepth`. -/
theorem soQDepth_substStr (Y : Nat) (F : SigmaB0StrDef) :
    ∀ φ : SOFormula, (φ.substStr Y F).soQDepth = φ.soQDepth
  | .s0 _ => rfl
  | .neg φ | .and φ _ | .or φ _ | .imp φ _ | .bAll _ _ φ | .bEx _ _ φ | .exStr _ _ φ | .allStr _ _ φ => by
      dsimp only [SOFormula.substStr]; rw [soQDepth_substStrRaw, soQDepth_freshen]

private theorem numTerm_toSOCanon_evalSub :
    ∀ (t₁ t₂ : NumTerm) (env₁ env₂ : Nat → Option Nat) (s₁ s₂ : Nat → NumTerm),
      toSOCanonNum env₁ (fun _ => none) t₁ = toSOCanonNum env₂ (fun _ => none) t₂ →
      (∀ x ≤ t₁.maxVar, env₁ x = none → env₂ x = none →
        ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ x ≤ t₁.maxVar, ∀ y ≤ t₂.maxVar, ∀ k,
        env₁ x = some k → env₂ y = some k → ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ y).evalLen ρ L) →
      ∀ ρ L, evalSub s₁ ρ L t₁ = evalSub s₂ ρ L t₂
  | .var x, t₂, env₁, env₂, s₁, s₂, h, hfree, hbound, ρ, L => by
      cases t₂ with
      | var y =>
          dsimp only [toSOCanonNum] at h
          cases h1 : env₁ x <;> cases h2 : env₂ y <;> rw [h1, h2] at h
          · have hxy := SOCanonNum.nfvar.inj h; rw [← hxy] at h2
            dsimp only [evalSub, NumTerm.evalLen]; rw [← hxy]
            exact hfree x (Nat.le_refl _) h1 h2 ρ L
          · cases h
          · cases h
          · have hk := SOCanonNum.nbvar.inj h; rw [hk] at h1
            exact hbound x (Nat.le_refl _) y (Nat.le_refl _) _ h1 h2 ρ L
      | zero | one | len _ | add _ _ | mul _ _ =>
          dsimp only [toSOCanonNum] at h; cases h1 : env₁ x <;> rw [h1] at h <;> cases h
  | .zero, t₂, _, env₂, _, _, h, _, _, _, _ => by
      cases t₂ with
      | var u => dsimp only [toSOCanonNum] at h; cases h2 : env₂ u <;> rw [h2] at h <;> cases h
      | zero => rfl
      | one | len _ | add _ _ | mul _ _ => cases h
  | .one, t₂, _, env₂, _, _, h, _, _, _, _ => by
      cases t₂ with
      | var u => dsimp only [toSOCanonNum] at h; cases h2 : env₂ u <;> rw [h2] at h <;> cases h
      | one => rfl
      | zero | len _ | add _ _ | mul _ _ => cases h
  | .len X, t₂, _, env₂, _, _, h, _, _, _, _ => by
      cases t₂ with
      | var u => dsimp only [toSOCanonNum] at h; cases h2 : env₂ u <;> rw [h2] at h <;> cases h
      | len Y => have hXY := SOCanonNum.sfvar.inj h; dsimp only [evalSub, NumTerm.evalLen]; rw [hXY]
      | zero | one | add _ _ | mul _ _ => cases h
  | .add a₁ b₁, t₂, env₁, env₂, s₁, s₂, h, hfree, hbound, ρ, L => by
      cases t₂ with
      | var u => dsimp only [toSOCanonNum] at h; cases h2 : env₂ u <;> rw [h2] at h <;> cases h
      | add a₂ b₂ =>
          have hab := SOCanonNum.add.inj h
          have h1 := numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ hab.1
            (fun x hx => hfree x (le_max_l hx))
            (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)) ρ L
          have h2 := numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hab.2
            (fun x hx => hfree x (le_max_r hx))
            (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy)) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]
      | zero | one | len _ | mul _ _ => cases h
  | .mul a₁ b₁, t₂, env₁, env₂, s₁, s₂, h, hfree, hbound, ρ, L => by
      cases t₂ with
      | var u => dsimp only [toSOCanonNum] at h; cases h2 : env₂ u <;> rw [h2] at h <;> cases h
      | mul a₂ b₂ =>
          have hab := SOCanonNum.mul.inj h
          have h1 := numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ hab.1
            (fun x hx => hfree x (le_max_l hx))
            (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)) ρ L
          have h2 := numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hab.2
            (fun x hx => hfree x (le_max_r hx))
            (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy)) ρ L
          dsimp only [evalSub, NumTerm.evalLen] at h1 h2 ⊢; rw [h1, h2]
      | zero | one | len _ | add _ _ => cases h

private theorem pushDBEnv_evalSub_free {x₁ x₂ : Nat} {env₁ env₂ : Nat → Option Nat}
    {s₁ s₂ : Nat → NumTerm} {arg : NumTerm} {M₁ : Nat}
    (hM : ∀ u ≤ M₁, env₁ u = none → env₂ u = none → ∀ ρ L, (s₁ u).evalLen ρ L = (s₂ u).evalLen ρ L)
    {body₁ : SigmaB0Form} (hb₁ : body₁.maxVar ≤ M₁) :
    ∀ u ≤ body₁.maxVar, pushDBEnv x₁ env₁ u = none → pushDBEnv x₂ env₂ u = none →
      ∀ ρ L, (updateEnv s₁ x₁ arg u).evalLen ρ L = (updateEnv s₂ x₂ arg u).evalLen ρ L := by
  intro u hu h1 h2 ρ L
  have ⟨hux, e1⟩ := pushDBEnv_eq_none h1
  have ⟨hvx, e2⟩ := pushDBEnv_eq_none h2
  rw [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
  exact hM u (Nat.le_trans hu hb₁) e1 e2 ρ L

private theorem pushDBEnv_evalSub_bound {x₁ x₂ : Nat} {env₁ env₂ : Nat → Option Nat}
    {s₁ s₂ : Nat → NumTerm} {arg : NumTerm} {M₁ M₂ : Nat}
    (hM : ∀ u ≤ M₁, ∀ v ≤ M₂, ∀ k, env₁ u = some k → env₂ v = some k →
      ∀ ρ L, (s₁ u).evalLen ρ L = (s₂ v).evalLen ρ L)
    {body₁ body₂ : SigmaB0Form} (hb₁ : body₁.maxVar ≤ M₁) (hb₂ : body₂.maxVar ≤ M₂) :
    ∀ u ≤ body₁.maxVar, ∀ v ≤ body₂.maxVar, ∀ k,
      pushDBEnv x₁ env₁ u = some k → pushDBEnv x₂ env₂ v = some k →
      ∀ ρ L, (updateEnv s₁ x₁ arg u).evalLen ρ L = (updateEnv s₂ x₂ arg v).evalLen ρ L := by
  intro u hu v hv k h1 h2 ρ L
  cases k with
  | zero =>
      rw [pushDBEnv_eq_some_zero h1, pushDBEnv_eq_some_zero h2, updateEnv_same, updateEnv_same]
  | succ k' =>
      have ⟨hux, e1⟩ := pushDBEnv_eq_some_succ h1
      have ⟨hvx, e2⟩ := pushDBEnv_eq_some_succ h2
      rw [updateEnv_ne _ _ hux, updateEnv_ne _ _ hvx]
      exact hM u (Nat.le_trans hu hb₁) v (Nat.le_trans hv hb₂) k' e1 e2 ρ L

/-- Equal canonical `SOCanonB0` representations share arithmetic shape. -/
theorem b0Canon_eq_implies_sameArithShape :
    ∀ (φ₁ φ₂ : SigmaB0Form) (env₁ env₂ : Nat → Option Nat) (s₁ s₂ : Nat → NumTerm),
      toSOCanonB0 env₁ (fun _ => none) φ₁ = toSOCanonB0 env₂ (fun _ => none) φ₂ →
      (∀ x ≤ φ₁.maxVar, env₁ x = none → env₂ x = none →
        ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ x).evalLen ρ L) →
      (∀ x ≤ φ₁.maxVar, ∀ y ≤ φ₂.maxVar, ∀ k,
        env₁ x = some k → env₂ y = some k → ∀ ρ L, (s₁ x).evalLen ρ L = (s₂ y).evalLen ρ L) →
      SameArithShapeEnv [] s₁ s₂ φ₁ φ₂
  | .eq a₁ b₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | eq a₂ b₂ =>
          have hab := SOCanonB0.eq.inj heq; intro ρ L _
          rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ hab.1
              (fun x hx => hfree x (le_max_l hx)) (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)) ρ L,
            numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hab.2
              (fun x hx => hfree x (le_max_r hx)) (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy)) ρ L]
      | _ => cases heq
  | .le a₁ b₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | le a₂ b₂ =>
          have hab := SOCanonB0.le.inj heq; intro ρ L _
          rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ hab.1
              (fun x hx => hfree x (le_max_l hx)) (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)) ρ L,
            numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hab.2
              (fun x hx => hfree x (le_max_r hx)) (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy)) ρ L]
      | _ => cases heq
  | .lt a₁ b₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | lt a₂ b₂ =>
          have hab := SOCanonB0.lt.inj heq; intro ρ L _
          rw [numTerm_toSOCanon_evalSub a₁ a₂ env₁ env₂ s₁ s₂ hab.1
              (fun x hx => hfree x (le_max_l hx)) (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)) ρ L,
            numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hab.2
              (fun x hx => hfree x (le_max_r hx)) (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy)) ρ L]
      | _ => cases heq
  | .mem t₁ _, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | mem t₂ _ =>
          have hm := SOCanonB0.mem.inj heq
          exact ⟨hm.2.2, fun ρ L _ => numTerm_toSOCanon_evalSub t₁ t₂ env₁ env₂ s₁ s₂ hm.1 hfree hbound ρ L⟩
      | _ => cases heq
  | .const _, φ₂, _, _, _, _, heq, _, _ => by
      cases φ₂ with
      | const _ => exact SOCanonB0.const.inj heq
      | _ => cases heq
  | .neg φ₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | neg ψ₂ => exact b0Canon_eq_implies_sameArithShape φ₁ ψ₂ env₁ env₂ s₁ s₂ (SOCanonB0.neg.inj heq) hfree hbound
      | _ => cases heq
  | .and φ₁ ψ₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | and φ₂ ψ₂ =>
          have hsp := SOCanonB0.and.inj heq
          exact ⟨b0Canon_eq_implies_sameArithShape φ₁ φ₂ env₁ env₂ s₁ s₂ hsp.1
              (fun x hx => hfree x (le_max_l hx)) (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)),
            b0Canon_eq_implies_sameArithShape ψ₁ ψ₂ env₁ env₂ s₁ s₂ hsp.2
              (fun x hx => hfree x (le_max_r hx)) (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy))⟩
      | _ => cases heq
  | .or φ₁ ψ₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | or φ₂ ψ₂ =>
          have hsp := SOCanonB0.or.inj heq
          exact ⟨b0Canon_eq_implies_sameArithShape φ₁ φ₂ env₁ env₂ s₁ s₂ hsp.1
              (fun x hx => hfree x (le_max_l hx)) (fun x hx y hy => hbound x (le_max_l hx) y (le_max_l hy)),
            b0Canon_eq_implies_sameArithShape ψ₁ ψ₂ env₁ env₂ s₁ s₂ hsp.2
              (fun x hx => hfree x (le_max_r hx)) (fun x hx y hy => hbound x (le_max_r hx) y (le_max_r hy))⟩
      | _ => cases heq
  | .bAll x₁ b₁ body₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | bAll x₂ b₂ body₂ =>
          have hb := SOCanonB0.bAll.inj heq
          refine ⟨fun ρ L _ => numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hb.1
              (fun x hx => hfree x (le_max_rl hx))
              (fun x hx y hy => hbound x (le_max_rl hx) y (le_max_rl hy)) ρ L, fun arg => ?_⟩
          exact b0Canon_eq_implies_sameArithShape body₁ body₂ (pushDBEnv x₁ env₁) (pushDBEnv x₂ env₂)
            (updateEnv s₁ x₁ arg) (updateEnv s₂ x₂ arg) hb.2
            (pushDBEnv_evalSub_free hfree (le_max_rr (Nat.le_refl body₁.maxVar)))
            (pushDBEnv_evalSub_bound hbound
              (le_max_rr (Nat.le_refl body₁.maxVar)) (le_max_rr (Nat.le_refl body₂.maxVar)))
      | _ => cases heq
  | .bEx x₁ b₁ body₁, φ₂, env₁, env₂, s₁, s₂, heq, hfree, hbound => by
      cases φ₂ with
      | bEx x₂ b₂ body₂ =>
          have hb := SOCanonB0.bEx.inj heq
          refine ⟨fun ρ L _ => numTerm_toSOCanon_evalSub b₁ b₂ env₁ env₂ s₁ s₂ hb.1
              (fun x hx => hfree x (le_max_rl hx))
              (fun x hx y hy => hbound x (le_max_rl hx) y (le_max_rl hy)) ρ L, fun arg => ?_⟩
          exact b0Canon_eq_implies_sameArithShape body₁ body₂ (pushDBEnv x₁ env₁) (pushDBEnv x₂ env₂)
            (updateEnv s₁ x₁ arg) (updateEnv s₂ x₂ arg) hb.2
            (pushDBEnv_evalSub_free hfree (le_max_rr (Nat.le_refl body₁.maxVar)))
            (pushDBEnv_evalSub_bound hbound
              (le_max_rr (Nat.le_refl body₁.maxVar)) (le_max_rr (Nat.le_refl body₂.maxVar)))
      | _ => cases heq

/-- Canonicalization under empty environments is injective on `NumTerm`. -/
theorem toSOCanonNum_none_inj {t₁ t₂ : NumTerm}
    (h : toSOCanonNum (fun _ => none) (fun _ => none) t₁ =
         toSOCanonNum (fun _ => none) (fun _ => none) t₂) : t₁ = t₂ := by
  induction t₁ generalizing t₂ with
  | var _ => cases t₂ with | var _ => rw [SOCanonNum.nfvar.inj h] | _ => cases h
  | zero => cases t₂ with | zero => rfl | _ => cases h
  | one => cases t₂ with | one => rfl | _ => cases h
  | len _ => cases t₂ with | len _ => rw [SOCanonNum.sfvar.inj h] | _ => cases h
  | add _ _ ih1 ih2 =>
      cases t₂ with
      | add _ _ => have hab := SOCanonNum.add.inj h; rw [ih1 hab.1, ih2 hab.2]
      | _ => cases h
  | mul _ _ ih1 ih2 =>
      cases t₂ with
      | mul _ _ => have hab := SOCanonNum.mul.inj h; rw [ih1 hab.1, ih2 hab.2]
      | _ => cases h

private theorem toSOCanonNum_mapVar (renN : Nat → Nat) :
    ∀ (t : NumTerm) (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y ≤ t.maxVar, envN₁ (renN y) = envN₂ y ∧ (envN₂ y = none → renN y = y)) →
      toSOCanonNum envN₁ envS (t.mapVar renN) = toSOCanonNum envN₂ envS t
  | .var x, envN₁, envN₂, _, hN => by
      dsimp only [NumTerm.mapVar, toSOCanonNum]
      have ⟨h1, h2⟩ := hN x (Nat.le_refl _)
      rw [h1]; cases he : envN₂ x
      · rw [h2 he]
      · rfl
  | .zero, _, _, _, _ | .one, _, _, _, _ | .len _, _, _, _, _ => rfl
  | .add a b, envN₁, envN₂, envS, hN | .mul a b, envN₁, envN₂, envS, hN => by
      dsimp only [NumTerm.mapVar, toSOCanonNum]
      rw [toSOCanonNum_mapVar renN a envN₁ envN₂ envS (fun y hy => hN y (le_max_l hy)),
        toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (le_max_r hy))]

private theorem toSOCanonNum_mapStr (renS : Nat → Nat) :
    ∀ (t : NumTerm) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X ≤ numTermMaxStrVar t, envS₁ (renS X) = envS₂ X ∧ (envS₂ X = none → renS X = X)) →
      toSOCanonNum envN envS₁ (numTermMapStr renS t) = toSOCanonNum envN envS₂ t
  | .var _, _, _, _, _ | .zero, _, _, _, _ | .one, _, _, _, _ => rfl
  | .len X, _, envS₁, envS₂, hS => by
      dsimp only [numTermMapStr, toSOCanonNum]
      have ⟨h1, h2⟩ := hS X (Nat.le_refl _)
      rw [h1]; cases he : envS₂ X
      · rw [h2 he]
      · rfl
  | .add a b, envN, envS₁, envS₂, hS | .mul a b, envN, envS₁, envS₂, hS => by
      dsimp only [numTermMapStr, toSOCanonNum]
      rw [toSOCanonNum_mapStr renS a envN envS₁ envS₂ (fun X hX => hS X (le_max_l hX)),
        toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (le_max_r hX))]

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
      rw [toSOCanonNum_mapStr renS a envN envS₁ envS₂ (fun X hX => hS X (le_max_l hX)),
        toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (le_max_r hX))]
  | .mem t X, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      have ⟨h1, h2⟩ := hS X (Nat.le_max_right _ _)
      rw [toSOCanonNum_mapStr renS t envN envS₁ envS₂ (fun U hU => hS U (le_max_l hU)), h1]
      cases he : envS₂ X
      · rw [h2 he]
      · rfl
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN, envS₁, envS₂, hS =>
      congrArg SOCanonB0.neg (toSOCanonB0_mapStr renS φ envN envS₁ envS₂ hS)
  | .and φ ψ, envN, envS₁, envS₂, hS | .or φ ψ, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      rw [toSOCanonB0_mapStr renS φ envN envS₁ envS₂ (fun X hX => hS X (le_max_l hX)),
        toSOCanonB0_mapStr renS ψ envN envS₁ envS₂ (fun X hX => hS X (le_max_r hX))]
  | .bAll x b φ, envN, envS₁, envS₂, hS | .bEx x b φ, envN, envS₁, envS₂, hS => by
      dsimp only [sigmaB0MapStr, toSOCanonB0]
      rw [toSOCanonNum_mapStr renS b envN envS₁ envS₂ (fun X hX => hS X (le_max_l hX)),
        toSOCanonB0_mapStr renS φ (pushDBEnv x envN) envS₁ envS₂ (fun X hX => hS X (le_max_r hX))]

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
      rw [toSOCanonNum_mapVar renN a envN₁ envN₂ envS (fun y hy => hN y (le_max_l hy)),
        toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (le_max_r hy))]
  | .mem t X, renN, _, envN₁, envN₂, envS, _, hN, _ => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      cases envS X <;> simp only [toSOCanonNum_mapVar renN t envN₁ envN₂ envS (fun y hy => hN y hy)]
  | .const _, _, _, _, _, _, _, _, _ => rfl
  | .neg φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb =>
      congrArg SOCanonB0.neg (toSOCanonB0_freshen φ renN nN envN₁ envN₂ envS hlt hN hb)
  | .and φ ψ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb
  | .or φ ψ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      have hfst : nN ≤ (SigmaB0Form.freshen renN nN φ).2 := b0Freshen_le_snd renN φ nN
      rw [toSOCanonB0_freshen φ renN nN envN₁ envN₂ envS
          (fun y hy => hlt y (le_max_l hy)) (fun y hy => hN y (le_max_l hy)) hb,
        toSOCanonB0_freshen ψ renN _ envN₁ envN₂ envS
          (fun y hy => Nat.lt_of_lt_of_le (hlt y (le_max_r hy)) hfst)
          (fun y hy => hN y (le_max_r hy)) (fun y k hy => Nat.lt_of_lt_of_le (hb y k hy) hfst)]
  | .bAll x b φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb
  | .bEx x b φ, renN, nN, envN₁, envN₂, envS, hlt, hN, hb => by
      dsimp only [SigmaB0Form.freshen, toSOCanonB0]
      rw [toSOCanonNum_mapVar renN b envN₁ envN₂ envS (fun y hy => hN y (le_max_rl hy))]
      congr 1
      refine toSOCanonB0_freshen φ (updateEnv renN x nN) (nN + 1)
        (pushDBEnv nN envN₁) (pushDBEnv x envN₂) envS
        (fun y hy => updateEnv_push_lt (fun _ => hlt y (le_max_rr hy)))
        (fun y hy => updateEnv_push_rel (fun _ => hlt y (le_max_rr hy)) (fun _ => hN y (le_max_rr hy)))
        (fun y k hk => pushDBEnv_lt_succ hb hk)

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
          (fun y hy => hltN y (le_max_l hy)) (fun y hy => hN y (le_max_l hy)) hbN
          (fun X hX => hltS X (le_max_l hX)) (fun X hX => hS X (le_max_l hX)) hbS,
        toSOCanonSO_freshen ψ renN renS _ _ envN₁ envN₂ envS₁ envS₂
          (fun y hy => Nat.lt_of_lt_of_le (hltN y (le_max_r hy)) hge.1)
          (fun y hy => hN y (le_max_r hy)) (fun y k hy => Nat.lt_of_lt_of_le (hbN y k hy) hge.1)
          (fun X hX => Nat.lt_of_lt_of_le (hltS X (le_max_r hX)) hge.2)
          (fun X hX => hS X (le_max_r hX)) (fun X k hy => Nat.lt_of_lt_of_le (hbS X k hy) hge.2)]
  | .bAll x b φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .bEx x b φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      rw [toSOCanonNum_mapVar renN (numTermMapStr renS b) envN₁ envN₂ envS₁
          (fun y hy => hN y (le_max_rl (by rw [numTermMapStr_maxVar] at hy; exact hy))),
        toSOCanonNum_mapStr renS b envN₂ envS₁ envS₂ (fun X hX => hS X (le_max_l hX))]
      congr 1
      refine toSOCanonSO_freshen φ (updateEnv renN x nN) renS (nN + 1) nS
        (pushDBEnv nN envN₁) (pushDBEnv x envN₂) envS₁ envS₂
        (fun y hy => updateEnv_push_lt (fun _ => hltN y (le_max_rr hy)))
        (fun y hy => updateEnv_push_rel (fun _ => hltN y (le_max_rr hy)) (fun _ => hN y (le_max_rr hy)))
        (fun y k hk => pushDBEnv_lt_succ hbN hk)
        (fun X hX => hltS X (le_max_r hX)) (fun X hX => hS X (le_max_r hX)) hbS
  | .exStr X t φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS
  | .allStr X t φ, renN, renS, nN, nS, envN₁, envN₂, envS₁, envS₂, hltN, hN, hbN, hltS, hS, hbS => by
      dsimp only [SOFormula.freshen, toSOCanonSO]
      rw [toSOCanonNum_mapVar renN (numTermMapStr renS t) envN₁ envN₂ envS₁
          (fun y hy => hN y (le_max_l (by rw [numTermMapStr_maxVar] at hy; exact hy))),
        toSOCanonNum_mapStr renS t envN₂ envS₁ envS₂ (fun X' hX' => hS X' (le_max_rl hX'))]
      congr 1
      refine toSOCanonSO_freshen φ renN (updateEnv renS X nS) nN (nS + 1)
        envN₁ envN₂ (pushDBEnv nS envS₁) (pushDBEnv X envS₂)
        (fun y hy => hltN y (le_max_r hy)) (fun y hy => hN y (le_max_r hy)) hbN
        (fun U hU => updateEnv_push_lt (fun _ => hltS U (le_max_rr hU)))
        (fun U hU => updateEnv_push_rel (fun _ => hltS U (le_max_rr hU)) (fun _ => hS U (le_max_rr hU)))
        (fun U k hk => pushDBEnv_lt_succ hbS hk)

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
  | d, .mem t X Xraw => .mem (openSOCanonNum z d t) X Xraw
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
          have hkd : k ≠ d := fun h => hmiss x (h ▸ hx)
          exact ite_eq_right hkd
  | .zero | .one => rfl
  | .len X => by dsimp only [toSOCanonNum]; cases envS X <;> rfl
  | .add a b | .mul a b => by
      dsimp only [toSOCanonNum, openSOCanonNum]
      rw [openSOCanonNum_noop hmiss a, openSOCanonNum_noop hmiss b]

private theorem openSOCanonB0_noop {z : Nat} :
    ∀ (φ : SigmaB0Form) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ u, envN u ≠ some d) →
      openSOCanonB0 z d (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, d, envN, envS, h | .le a b, d, envN, envS, h | .lt a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]; rw [openSOCanonNum_noop h a, openSOCanonNum_noop h b]
  | .mem t X, d, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [openSOCanonB0, openSOCanonNum_noop h t]
  | .const _, _, _, _, _ => rfl
  | .neg φ, d, envN, envS, h => congrArg SOCanonB0.neg (openSOCanonB0_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonB0_noop φ d envN envS h, openSOCanonB0_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonB0]
      rw [openSOCanonNum_noop h b,
        openSOCanonB0_noop φ (d + 1) (pushDBEnv y envN) envS (pushDBEnv_ne_some_succ h)]

private theorem openSOCanon_noop {z : Nat} :
    ∀ (φ : SOFormula) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ u, envN u ≠ some d) →
      openSOCanon z d (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, d, envN, envS, h => congrArg SOCanon.s0 (openSOCanonB0_noop φ d envN envS h)
  | .neg φ, d, envN, envS, h => congrArg SOCanon.neg (openSOCanon_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h | .or φ ψ, d, envN, envS, h | .imp φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]; rw [openSOCanon_noop φ d envN envS h, openSOCanon_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanon]
      rw [openSOCanonNum_noop h b,
        openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS (pushDBEnv_ne_some_succ h)]
  | .exStr X t φ, d, envN, envS, h | .allStr X t φ, d, envN, envS, h => by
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
  refine ⟨funext fun u => ?_, fun u hu => ?_⟩
  · by_cases hux : u = x
    · rw [hux, pushDBEnv_self, pushDBEnv_self]
    · rcases h.hag u with ⟨hx, _⟩ | heq
      · exact absurd hx hux
      · rw [pushDBEnv_ne envN' hux, pushDBEnv_ne envN hux, heq]
  · have ⟨hux, e⟩ := pushDBEnv_eq_some_succ hu
    exact hux (h.huniq u e)

private theorem openNRel_push {x z d y : Nat} {envN envN' : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') (hyx : y ≠ x) (hyz : y ≠ z) :
    OpenNRel x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') where
  hz := by rw [pushDBEnv_ne envN' hyz.symm, h.hz]; rfl
  huniq u hu := h.huniq u (pushDBEnv_eq_some_succ hu).2
  hx hpx := by
    have ⟨_, e⟩ := pushDBEnv_eq_some_succ hpx
    rw [pushDBEnv_ne envN' (Ne.symm hyx), h.hx e]; rfl
  hag u := by
    by_cases huy : u = y
    · right; rw [huy, pushDBEnv_self, pushDBEnv_self]
    · by_cases hux : u = x
      · subst hux
        by_cases hdx : envN u = some d
        · left; exact ⟨rfl, by rw [pushDBEnv_ne envN huy, hdx]; rfl⟩
        · right
          rcases h.hag u with ⟨_, hd⟩ | heq
          · exact absurd hd hdx
          · rw [pushDBEnv_ne envN' huy, pushDBEnv_ne envN huy, heq]
      · right
        rcases h.hag u with ⟨hx, _⟩ | heq
        · exact absurd hx hux
        · rw [pushDBEnv_ne envN' huy, pushDBEnv_ne envN huy, heq]

/-- Restrict a de-Bruijn environment to variables strictly below `M`. -/
def restrictDBEnv (M : Nat) (env : Nat → Option Nat) (y : Nat) : Option Nat :=
  if y < M then env y else none

private theorem restrictDBEnv_pos {M y : Nat} (env : Nat → Option Nat) (h : y < M) :
    restrictDBEnv M env y = env y :=
  ite_eq_left h

private theorem restrictDBEnv_neg {M y : Nat} (env : Nat → Option Nat) (h : ¬ y < M) :
    restrictDBEnv M env y = none :=
  ite_eq_right h

private theorem restrictDBEnv_eq_some {M y k : Nat} {env : Nat → Option Nat}
    (h : restrictDBEnv M env y = some k) : y < M ∧ env y = some k := by
  by_cases hlt : y < M
  · rw [restrictDBEnv_pos env hlt] at h; exact ⟨hlt, h⟩
  · rw [restrictDBEnv_neg env hlt] at h; cases h

private theorem openNRel_restrict {x z d nextN : Nat} {envN envN' : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') (hxd : envN x = some d) (hxf : x < nextN) (hzf : z < nextN) :
    OpenNRel x z d (restrictDBEnv nextN envN) (restrictDBEnv nextN envN') where
  hz := by rw [restrictDBEnv_pos envN' hzf, h.hz]
  huniq u hu := h.huniq u (restrictDBEnv_eq_some hu).2
  hx _ := by rw [restrictDBEnv_pos envN' hxf, h.hx hxd]
  hag u := by
    by_cases hux : u = x
    · subst hux; left; exact ⟨rfl, by rw [restrictDBEnv_pos envN hxf, hxd]⟩
    · right
      by_cases hlt : u < nextN
      · rcases h.hag u with ⟨hx, _⟩ | heq
        · exact absurd hx hux
        · rw [restrictDBEnv_pos envN' hlt, restrictDBEnv_pos envN hlt, heq]
      · rw [restrictDBEnv_neg envN' hlt, restrictDBEnv_neg envN hlt]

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
      dsimp only [toSOCanonNum]; rw [h x (beq_self_eq_true x)]
  | .zero, _, _, _, _ | .one, _, _, _, _ | .len _, _, _, _, _ => rfl
  | .add a b, envN₁, envN₂, envS, h | .mul a b, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_congr_envN a envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inl hy))),
        toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inr hy)))]

private theorem pushDBEnv_congr_aux {x y : Nat} {env₁ env₂ : Nat → Option Nat}
    (h : y ≠ x → env₁ y = env₂ y) : pushDBEnv x env₁ y = pushDBEnv x env₂ y := by
  by_cases hyx : y = x
  · rw [hyx, pushDBEnv_self, pushDBEnv_self]
  · rw [pushDBEnv_ne env₁ hyx, pushDBEnv_ne env₂ hyx, h hyx]

/-- Congruence of `toSOCanonB0` on free numeric variables of `φ`. -/
theorem toSOCanonB0_congr_free :
    ∀ (φ : SigmaB0Form) (envN₁ envN₂ envS : Nat → Option Nat),
      (∀ y, b0HasFreeNum y φ = true → envN₁ y = envN₂ y) →
      toSOCanonB0 envN₁ envS φ = toSOCanonB0 envN₂ envS φ
  | .eq a b, envN₁, envN₂, envS, h | .le a b, envN₁, envN₂, envS, h | .lt a b, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envN a envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inl hy))),
        toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inr hy)))]
  | .mem t X, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      cases envS X <;> simp only [toSOCanonNum_congr_envN t envN₁ envN₂ envS (fun y hy => h y hy)]
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN₁, envN₂, envS, h => congrArg SOCanonB0.neg (toSOCanonB0_congr_free φ envN₁ envN₂ envS h)
  | .and φ ψ, envN₁, envN₂, envS, h | .or φ ψ, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonB0_congr_free φ envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inl hy))),
        toSOCanonB0_congr_free ψ envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inr hy)))]
  | .bAll x b φ, envN₁, envN₂, envS, h | .bEx x b φ, envN₁, envN₂, envS, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envN b envN₁ envN₂ envS (fun y hy => h y (Bool.or_eq_true_iff.mpr (Or.inl hy)))]
      congr 1
      refine toSOCanonB0_congr_free φ (pushDBEnv x envN₁) (pushDBEnv x envN₂) envS fun y hy => ?_
      refine pushDBEnv_congr_aux fun hyx => h y ?_
      simp only [b0HasFreeNum, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
      exact Or.inr ⟨(Ne.symm hyx), hy⟩

/-- Every numeric variable occurring in `t` is bounded by `t.maxVar`. -/
theorem numHasNumVar_le_maxVar :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y t = true → y ≤ t.maxVar
  | .var _, y, h => by simp only [numHasNumVar, beq_iff_eq] at h; rw [h]; exact Nat.le_refl _
  | .add a b, y, h | .mul a b, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasNumVar_le_maxVar a y h)
      · exact le_max_r (numHasNumVar_le_maxVar b y h)

/-- Every free numeric variable of `φ` is bounded by `φ.maxVar`. -/
theorem b0HasFreeNum_le_maxVar :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y φ = true → y ≤ φ.maxVar
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasNumVar_le_maxVar a y h)
      · exact le_max_r (numHasNumVar_le_maxVar b y h)
  | .mem t _, y, h => numHasNumVar_le_maxVar t y h
  | .neg φ, y, h => b0HasFreeNum_le_maxVar φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (b0HasFreeNum_le_maxVar φ y h)
      · exact le_max_r (b0HasFreeNum_le_maxVar ψ y h)
  | .bAll _ b φ, y, h | .bEx _ b φ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_rl (numHasNumVar_le_maxVar b y h)
      · exact le_max_rr (b0HasFreeNum_le_maxVar φ y (Bool.and_eq_true _ _ |>.mp h).2)

private theorem numHasNumVar_mapVar (ren : Nat → Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.mapVar ren) = true →
      ∃ u, u ≤ t.maxVar ∧ ren u = y ∧ numHasNumVar u t = true
  | .var x, y, h => by
      simp only [NumTerm.mapVar, numHasNumVar, beq_iff_eq] at h
      exact ⟨x, Nat.le_refl _, h, beq_self_eq_true x⟩
  | .add a b, y, h | .mul a b, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren a y h
        exact ⟨u, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩

/-- Free numeric variable preimage under `SigmaB0Form.freshen`. -/
theorem b0HasFreeNum_freshen :
    ∀ (φ : SigmaB0Form) (ren : Nat → Nat) (n y : Nat),
      (∀ u ≤ φ.maxVar, ren u < n) →
      b0HasFreeNum y (SigmaB0Form.freshen ren n φ).1 = true →
      ∃ u ≤ φ.maxVar, ren u = y ∧ b0HasFreeNum u φ = true
  | .eq a b, ren, _, y, _, h | .le a b, ren, _, y, _, h | .lt a b, ren, _, y, _, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren a y h
        exact ⟨u, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .mem t _, ren, _, y, _, h => by
      obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren t y h
      exact ⟨u, hle, heq, hu⟩
  | .neg φ, ren, n, y, hlt, h => b0HasFreeNum_freshen φ ren n y hlt h
  | .and φ ψ, ren, n, y, hlt, h | .or φ ψ, ren, n, y, hlt, h => by
      have hfst : n ≤ (SigmaB0Form.freshen ren n φ).2 := b0Freshen_le_snd ren φ n
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen φ ren n y (fun u hu => hlt u (le_max_l hu)) h
        exact ⟨u, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen ψ ren _ y
          (fun u hu => Nat.lt_of_lt_of_le (hlt u (le_max_r hu)) hfst) h
        exact ⟨u, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .bAll x b φ, ren, n, y, hlt, h | .bEx x b φ, ren, n, y, hlt, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar ren b y h
        exact ⟨u, le_max_rl hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · have hne : n ≠ y := by
          have := (Bool.and_eq_true _ _ |>.mp h).1
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
        obtain ⟨u, hle, heq, hu⟩ := b0HasFreeNum_freshen φ (updateEnv ren x n) (n + 1) y
          (fun u hu => updateEnv_push_lt (fun _ => hlt u (le_max_rr hu)))
          (Bool.and_eq_true _ _ |>.mp h).2
        have hux : u ≠ x := fun he => hne (by rw [← he, updateEnv_same] at heq; exact heq)
        rw [updateEnv_ne _ _ hux] at heq
        refine ⟨u, le_max_rr hle, heq, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        exact ⟨hux.symm, hu⟩

private theorem numHasNumVar_substNum_var (x z : Nat) :
    ∀ (t : NumTerm) (y : Nat), numHasNumVar y (t.substNum x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ numHasNumVar y t = true)
  | .var u, y, h => by
      dsimp only [NumTerm.substNum] at h
      by_cases hux : u = x
      · rw [ite_eq_left hux] at h; simp only [numHasNumVar, beq_iff_eq] at h; exact Or.inl h.symm
      · rw [ite_eq_right hux] at h; simp only [numHasNumVar, beq_iff_eq] at h; subst h
        exact Or.inr ⟨hux, beq_self_eq_true u⟩
  | .add a b, y, h | .mul a b, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases numHasNumVar_substNum_var x z a y h with rfl | ⟨hne, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inl ha)⟩
      · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hne, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inr hb)⟩

private theorem b0HasFreeNum_substNumRaw_var (x z : Nat) :
    ∀ (φ : SigmaB0Form) (y : Nat), b0HasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ b0HasFreeNum y φ = true)
  | .eq a b, y, h | .le a b, y, h | .lt a b, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases numHasNumVar_substNum_var x z a y h with rfl | ⟨hne, ha⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inl ha)⟩
      · rcases numHasNumVar_substNum_var x z b y h with rfl | ⟨hne, hb⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inr hb)⟩
  | .mem t _, y, h => by
      rcases numHasNumVar_substNum_var x z t y h with rfl | ⟨hne, ht⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hne, ht⟩
  | .neg φ, y, h => b0HasFreeNum_substNumRaw_var x z φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases b0HasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hne, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inl h1)⟩
      · rcases b0HasFreeNum_substNumRaw_var x z ψ y h with rfl | ⟨hne, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inr h2)⟩
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      dsimp only [SigmaB0Form.substNumRaw] at h
      by_cases hwx : w = x
      · rw [ite_eq_left hwx] at h
        rcases Bool.or_eq_true_iff.mp h with hb | hφ
        · rcases numHasNumVar_substNum_var x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inl hb')⟩
        · have ⟨hne, hφ'⟩ := Bool.and_eq_true _ _ |>.mp hφ
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne
          rw [hwx] at hne; exact Or.inr ⟨hne.symm, Bool.or_eq_true_iff.mpr (Or.inr hφ)⟩
      · rw [ite_eq_right hwx] at h
        rcases Bool.or_eq_true_iff.mp h with hb | hφ
        · rcases numHasNumVar_substNum_var x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inl hb')⟩
        · have ⟨hne, hφ'⟩ := Bool.and_eq_true _ _ |>.mp hφ
          rcases b0HasFreeNum_substNumRaw_var x z φ y hφ' with rfl | ⟨hyx, hφ''⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨hne, hφ''⟩))⟩

private theorem toSOCanonNum_substNum_var {x z d : Nat} {envN envN' envS : Nat → Option Nat}
    (h : OpenNRel x z d envN envN') (hxd : envN x = some d) :
    ∀ t, toSOCanonNum envN' envS (t.substNum x (.var z)) =
      openSOCanonNum z d (toSOCanonNum envN envS t)
  | .var u => by
      dsimp only [NumTerm.substNum]
      by_cases hux : u = x
      · subst hux; rw [ite_eq_left rfl]; dsimp only [toSOCanonNum]; rw [h.hz, hxd]; exact (ite_eq_left rfl).symm
      · rw [ite_eq_right hux]
        have heq : envN' u = envN u := (h.hag u).resolve_left fun ⟨hx, _⟩ => hux hx
        dsimp only [toSOCanonNum]; rw [heq]
        cases e : envN u with
        | none => rfl
        | some k =>
            have hkd : k ≠ d := fun hk => hux (h.huniq u (hk ▸ e))
            exact (ite_eq_right hkd).symm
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
        exact ite_eq_right h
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
      intro x s envN envS h; dsimp only [SigmaB0Form.substNumRaw]; rw [hterm t x s h]
  | const _ => intro _ _ _ _ _; rfl
  | neg φ ih => intro x s envN envS h; exact congrArg SOCanonB0.neg (ih x s envN envS h)
  | and φ ψ i1 i2 | or φ ψ i1 i2 =>
      intro x s envN envS h; simp only [b0HasFreeNum, Bool.or_eq_false_iff] at h
      dsimp only [SigmaB0Form.substNumRaw, toSOCanonB0]; rw [i1 x s envN envS h.1, i2 x s envN envS h.2]
  | bAll y b φ ih | bEx y b φ ih =>
      intro x s envN envS h
      simp only [b0HasFreeNum, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
        Bool.not_eq_false', beq_iff_eq] at h
      dsimp only [SigmaB0Form.substNumRaw]; rw [hterm b x s h.1]
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]
      · rw [ite_eq_right hyx]; dsimp only [toSOCanonB0]
        rw [ih x s (pushDBEnv y envN) envS (h.2.resolve_left hyx)]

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
        rw [ite_eq_left rfl]; congr 1
        rw [hpush, openSOCanonB0_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · have hyz : y ≠ z := Nat.ne_of_gt hybd
        rw [ite_eq_right hyx]; congr 1
        have hxd' : pushDBEnv y envN x = some (d + 1) := by rw [pushDBEnv_ne envN (Ne.symm hyx), hxd]; rfl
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
  have hzmax : z < nextN := lt_succ_max_r (Nat.le_refl z)
  have hf := toSOCanonB0_freshen φ id nextN eN eN envS
    (fun y hy => lt_succ_max_l hy) (fun _ _ => ⟨rfl, fun _ => rfl⟩)
    (fun y k hy => (restrictDBEnv_eq_some hy).1)
  have hb := SigmaB0Form.freshen_boundVarsGe id φ nextN
  have hcb : toSOCanonB0 envN envS φ = toSOCanonB0 eN envS φ :=
    toSOCanonB0_congr_free φ envN eN envS fun y hy =>
      (restrictDBEnv_pos envN (lt_succ_max_l (b0HasFreeNum_le_maxVar φ y hy))).symm
  have hcb' : toSOCanonB0 envN' envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) =
      toSOCanonB0 eN' envS ((SigmaB0Form.freshen id nextN φ).1.substNumRaw x (.var z)) := by
    refine toSOCanonB0_congr_free _ envN' eN' envS fun y hy => (restrictDBEnv_pos envN' ?_).symm
    rcases b0HasFreeNum_substNumRaw_var x z (SigmaB0Form.freshen id nextN φ).1 y hy with rfl | ⟨_, hf'⟩
    · exact hzmax
    · obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id nextN y (fun u hu => lt_succ_max_l hu) hf'
      rw [← heq]; exact lt_succ_max_l hle
  rw [hcb, hcb']
  by_cases hxlt : x < nextN
  · have hxd' : eN x = some d := by dsimp only [eN]; rw [restrictDBEnv_pos envN hxlt, hxd]
    rw [toSOCanonB0_substNumRaw_var (SigmaB0Form.freshen id nextN φ).1 x z d eN eN' envS
      (boundVarsGe_mono (Nat.succ_le_succ (Nat.le_max_right φ.maxVar z)) _ hb)
      (openNRel_restrict h hxd hxlt hzmax) hxd', hf]
  · have hxfree : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1 = false := by
      cases hfx : b0HasFreeNum x (SigmaB0Form.freshen id nextN φ).1
      · rfl
      · obtain ⟨u, hle, heq, _⟩ := b0HasFreeNum_freshen φ id nextN x (fun u hu => lt_succ_max_l hu) hfx
        exact absurd (heq ▸ lt_succ_max_l hle) hxlt
    have heqEnv : eN' = eN := funext fun u => by
      by_cases hlt : u < nextN
      · have hux : u ≠ x := fun he => hxlt (he ▸ hlt)
        have heq := (h.hag u).resolve_left fun ⟨hx, _⟩ => hux hx
        dsimp only [eN, eN']; rw [restrictDBEnv_pos envN' hlt, restrictDBEnv_pos envN hlt, heq]
      · dsimp only [eN, eN']; rw [restrictDBEnv_neg envN' hlt, restrictDBEnv_neg envN hlt]
    have hmiss : ∀ u, eN u ≠ some d := fun u hu =>
      hxlt ((h.huniq u (restrictDBEnv_eq_some hu).2) ▸ (restrictDBEnv_eq_some hu).1)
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
        rw [ite_eq_left rfl]; congr 1
        rw [hpush, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]
      · have hyz : y ≠ z := Nat.ne_of_gt hybd
        rw [ite_eq_right hyx]; congr 1
        have hxd' : pushDBEnv y envN x = some (d + 1) := by rw [pushDBEnv_ne envN (Ne.symm hyx), hxd]; rfl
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
      dsimp only [toSOCanonNum]; rw [h X (beq_self_eq_true X)]
  | .add a b, envN, envS₁, envS₂, h | .mul a b, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonNum]
      rw [toSOCanonNum_congr_envS a envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inr hX)))]

/-- Congruence of `toSOCanonB0` on string variables occurring in `φ`. -/
theorem toSOCanonB0_congr_envS :
    ∀ (φ : SigmaB0Form) (envN envS₁ envS₂ : Nat → Option Nat),
      (∀ X, b0HasStrVar X φ = true → envS₁ X = envS₂ X) →
      toSOCanonB0 envN envS₁ φ = toSOCanonB0 envN envS₂ φ
  | .eq a b, envN, envS₁, envS₂, h | .le a b, envN, envS₁, envS₂, h | .lt a b, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS a envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inr hX)))]
  | .mem t Y, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS t envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        h Y (Bool.or_eq_true_iff.mpr (Or.inr (beq_self_eq_true Y)))]
  | .const _, _, _, _, _ => rfl
  | .neg φ, envN, envS₁, envS₂, h => congrArg SOCanonB0.neg (toSOCanonB0_congr_envS φ envN envS₁ envS₂ h)
  | .and φ ψ, envN, envS₁, envS₂, h | .or φ ψ, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonB0_congr_envS φ envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        toSOCanonB0_congr_envS ψ envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inr hX)))]
  | .bAll x b φ, envN, envS₁, envS₂, h | .bEx x b φ, envN, envS₁, envS₂, h => by
      dsimp only [toSOCanonB0]
      rw [toSOCanonNum_congr_envS b envN envS₁ envS₂ (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        toSOCanonB0_congr_envS φ (pushDBEnv x envN) envS₁ envS₂
          (fun X hX => h X (Bool.or_eq_true_iff.mpr (Or.inr hX)))]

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
          (fun y hy => hN y (Bool.or_eq_true_iff.mpr (Or.inl hy)))
          (fun X hX => hS X (Bool.or_eq_true_iff.mpr (Or.inl hX))),
        toSOCanonSO_congr_free ψ envN₁ envN₂ envS₁ envS₂
          (fun y hy => hN y (Bool.or_eq_true_iff.mpr (Or.inr hy)))
          (fun X hX => hS X (Bool.or_eq_true_iff.mpr (Or.inr hX)))]
  | .bAll x b φ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .bEx x b φ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonNum_congr_envN b envN₁ envN₂ envS₁ (fun y hy => hN y (Bool.or_eq_true_iff.mpr (Or.inl hy))),
        toSOCanonNum_congr_envS b envN₂ envS₁ envS₂ (fun X hX => hS X (Bool.or_eq_true_iff.mpr (Or.inl hX)))]
      congr 1
      refine toSOCanonSO_congr_free φ (pushDBEnv x envN₁) (pushDBEnv x envN₂) envS₁ envS₂
        (fun y hy => pushDBEnv_congr_aux fun hyx => by
          refine hN y (Bool.or_eq_true_iff.mpr (Or.inr ?_))
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨(Ne.symm hyx), hy⟩)
        (fun X hX => hS X (Bool.or_eq_true_iff.mpr (Or.inr hX)))
  | .exStr W t φ, envN₁, envN₂, envS₁, envS₂, hN, hS
  | .allStr W t φ, envN₁, envN₂, envS₁, envS₂, hN, hS => by
      dsimp only [toSOCanonSO]
      rw [toSOCanonNum_congr_envN t envN₁ envN₂ envS₁ (fun y hy => hN y (Bool.or_eq_true_iff.mpr (Or.inl hy))),
        toSOCanonNum_congr_envS t envN₂ envS₁ envS₂ (fun X hX => hS X (Bool.or_eq_true_iff.mpr (Or.inl hX)))]
      congr 1
      refine toSOCanonSO_congr_free φ envN₁ envN₂ (pushDBEnv W envS₁) (pushDBEnv W envS₂)
        (fun y hy => hN y (Bool.or_eq_true_iff.mpr (Or.inr hy)))
        (fun X hX => pushDBEnv_congr_aux fun hXW => by
          refine hS X (Bool.or_eq_true_iff.mpr (Or.inr ?_))
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
          exact ⟨hXW.symm, hX⟩)

/-- Every string variable occurring in `t` is bounded by `numTermMaxStrVar t`. -/
theorem numHasStrVar_le_max :
    ∀ (t : NumTerm) (X : Nat), numHasStrVar X t = true → X ≤ numTermMaxStrVar t
  | .len _, X, h => by simp only [numHasStrVar, beq_iff_eq] at h; rw [h]; exact Nat.le_refl _
  | .add a b, X, h | .mul a b, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasStrVar_le_max a X h)
      · exact le_max_r (numHasStrVar_le_max b X h)

/-- Every string variable occurring in `φ` is bounded by `sigmaB0MaxStrVar φ`. -/
theorem b0HasStrVar_le_max :
    ∀ (φ : SigmaB0Form) (X : Nat), b0HasStrVar X φ = true → X ≤ sigmaB0MaxStrVar φ
  | .eq a b, X, h | .le a b, X, h | .lt a b, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasStrVar_le_max a X h)
      · exact le_max_r (numHasStrVar_le_max b X h)
  | .mem t Y, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasStrVar_le_max t X h)
      · rw [beq_iff_eq.mp h]; exact Nat.le_max_right _ _
  | .neg φ, X, h => b0HasStrVar_le_max φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (b0HasStrVar_le_max φ X h)
      · exact le_max_r (b0HasStrVar_le_max ψ X h)
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasStrVar_le_max b X h)
      · exact le_max_r (b0HasStrVar_le_max φ X h)

/-- Every free numeric variable of `φ` is bounded by `φ.maxNumVar`. -/
theorem soHasFreeNum_le_max :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y φ = true → y ≤ φ.maxNumVar
  | .s0 φ, y, h => b0HasFreeNum_le_maxVar φ y h
  | .neg φ, y, h => soHasFreeNum_le_max φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h | .imp φ ψ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (soHasFreeNum_le_max φ y h)
      · exact le_max_r (soHasFreeNum_le_max ψ y h)
  | .bAll _ b φ, y, h | .bEx _ b φ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_rl (numHasNumVar_le_maxVar b y h)
      · exact le_max_rr (soHasFreeNum_le_max φ y (Bool.and_eq_true _ _ |>.mp h).2)
  | .exStr _ t φ, y, h | .allStr _ t φ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasNumVar_le_maxVar t y h)
      · exact le_max_r (soHasFreeNum_le_max φ y h)

/-- Every free string variable of `φ` is bounded by `φ.maxStrVar`. -/
theorem soHasFreeStr_le_max :
    ∀ (φ : SOFormula) (X : Nat), soHasFreeStr X φ = true → X ≤ φ.maxStrVar
  | .s0 φ, X, h => b0HasStrVar_le_max φ X h
  | .neg φ, X, h => soHasFreeStr_le_max φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h | .imp φ ψ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (soHasFreeStr_le_max φ X h)
      · exact le_max_r (soHasFreeStr_le_max ψ X h)
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_l (numHasStrVar_le_max b X h)
      · exact le_max_r (soHasFreeStr_le_max φ X h)
  | .exStr _ t φ, X, h | .allStr _ t φ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · exact le_max_rl (numHasStrVar_le_max t X h)
      · exact le_max_rr (soHasFreeStr_le_max φ X (Bool.and_eq_true _ _ |>.mp h).2)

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
      have hge := soFreshen_le_snd renN renS φ nN nS
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ renN renS nN nS y (fun u hu => hlt u (le_max_l hu)) h
        exact ⟨u, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen ψ renN renS _ _ y
          (fun u hu => Nat.lt_of_lt_of_le (hlt u (le_max_r hu)) hge.1) h
        exact ⟨u, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .bAll x b φ, renN, renS, nN, nS, y, hlt, h
  | .bEx x b φ, renN, renS, nN, nS, y, hlt, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar renN (numTermMapStr renS b) y h
        rw [numTermMapStr_maxVar] at hle; rw [numHasNumVar_mapStr] at hu
        exact ⟨u, le_max_rl hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · have hne : nN ≠ y := by
          have := (Bool.and_eq_true _ _ |>.mp h).1
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
        obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ (updateEnv renN x nN) renS (nN + 1) nS y
          (fun u hu => updateEnv_push_lt (fun _ => hlt u (le_max_rr hu)))
          (Bool.and_eq_true _ _ |>.mp h).2
        have hux : u ≠ x := fun he => hne (by rw [← he, updateEnv_same] at heq; exact heq)
        rw [updateEnv_ne _ _ hux] at heq
        refine ⟨u, le_max_rr hle, heq, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        exact ⟨hux.symm, hu⟩
  | .exStr X t φ, renN, renS, nN, nS, y, hlt, h
  | .allStr X t φ, renN, renS, nN, nS, y, hlt, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨u, hle, heq, hu⟩ := numHasNumVar_mapVar renN (numTermMapStr renS t) y h
        rw [numTermMapStr_maxVar] at hle; rw [numHasNumVar_mapStr] at hu
        exact ⟨u, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨u, hle, heq, hu⟩ := soHasFreeNum_freshen φ renN (updateEnv renS X nS) nN (nS + 1) y
          (fun u hu => hlt u (le_max_r hu)) h
        exact ⟨u, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩

private theorem soHasFreeNum_substNumRaw_var (x z : Nat) :
    ∀ (φ : SOFormula) (y : Nat), soHasFreeNum y (φ.substNumRaw x (.var z)) = true →
      y = z ∨ (y ≠ x ∧ soHasFreeNum y φ = true)
  | .s0 φ, y, h => by
      dsimp only [SOFormula.substNumRaw, soHasFreeNum, SigmaB0Form.substNum] at h
      let nextN := max φ.maxVar (NumTerm.var z).maxVar + 1
      rcases b0HasFreeNum_substNumRaw_var x z (SigmaB0Form.freshen id nextN φ).1 y h with rfl | ⟨hne, hf'⟩
      · exact Or.inl rfl
      · obtain ⟨u, _, heq, hu⟩ := b0HasFreeNum_freshen φ id nextN y (fun u hu => lt_succ_max_l hu) hf'
        subst heq; exact Or.inr ⟨hne, hu⟩
  | .neg φ, y, h => soHasFreeNum_substNumRaw_var x z φ y h
  | .and φ ψ, y, h | .or φ ψ, y, h | .imp φ ψ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases soHasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hne, h1⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inl h1)⟩
      · rcases soHasFreeNum_substNumRaw_var x z ψ y h with rfl | ⟨hne, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hne, Bool.or_eq_true_iff.mpr (Or.inr h2)⟩
  | .bAll w b φ, y, h | .bEx w b φ, y, h => by
      dsimp only [SOFormula.substNumRaw] at h
      by_cases hwx : w = x
      · rw [ite_eq_left hwx] at h
        rcases Bool.or_eq_true_iff.mp h with hb | hφ
        · rcases numHasNumVar_substNum_var x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inl hb')⟩
        · have ⟨hne, _⟩ := Bool.and_eq_true _ _ |>.mp hφ
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at hne
          rw [hwx] at hne; exact Or.inr ⟨hne.symm, Bool.or_eq_true_iff.mpr (Or.inr hφ)⟩
      · rw [ite_eq_right hwx] at h
        rcases Bool.or_eq_true_iff.mp h with hb | hφ
        · rcases numHasNumVar_substNum_var x z b y hb with rfl | ⟨hyx, hb'⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inl hb')⟩
        · have ⟨hne, hφ'⟩ := Bool.and_eq_true _ _ |>.mp hφ
          rcases soHasFreeNum_substNumRaw_var x z φ y hφ' with rfl | ⟨hyx, hφ''⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true _ _ |>.mpr ⟨hne, hφ''⟩))⟩
  | .exStr _ t φ, y, h | .allStr _ t φ, y, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rcases numHasNumVar_substNum_var x z t y h with rfl | ⟨hyx, ht⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inl ht)⟩
      · rcases soHasFreeNum_substNumRaw_var x z φ y h with rfl | ⟨hyx, hφ⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hyx, Bool.or_eq_true_iff.mpr (Or.inr hφ)⟩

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
      exact ⟨W, Nat.le_refl _, h, beq_self_eq_true W⟩
  | .add a b, X, h | .mul a b, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS a X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩

private theorem b0HasStrVar_mapStr (renS : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (X : Nat), b0HasStrVar X (sigmaB0MapStr renS φ) = true →
      ∃ U ≤ sigmaB0MaxStrVar φ, renS U = X ∧ b0HasStrVar U φ = true
  | .eq a b, X, h | .le a b, X, h | .lt a b, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS a X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .mem t W, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS t X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · exact ⟨W, Nat.le_max_right _ _, beq_iff_eq.mp h, Bool.or_eq_true_iff.mpr (Or.inr (beq_self_eq_true W))⟩
  | .neg φ, X, h => b0HasStrVar_mapStr renS φ X h
  | .and φ ψ, X, h | .or φ ψ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS φ X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS ψ X h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .bAll _ b φ, X, h | .bEx _ b φ, X, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := b0HasStrVar_mapStr renS φ X h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩

/-- `SigmaB0Form.freshen` preserves string variable predicate `b0HasStrVar`. -/
theorem b0HasStrVar_freshen (renN : Nat → Nat) :
    ∀ (φ : SigmaB0Form) (n X : Nat), b0HasStrVar X (SigmaB0Form.freshen renN n φ).1 = b0HasStrVar X φ
  | .eq a b, _, X | .le a b, _, X | .lt a b, _, X => by
      dsimp only [SigmaB0Form.freshen, b0HasStrVar]
      rw [numHasStrVar_mapVar renN a X, numHasStrVar_mapVar renN b X]
  | .mem t _, _, X => by dsimp only [SigmaB0Form.freshen, b0HasStrVar]; rw [numHasStrVar_mapVar]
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
      rw [b0HasStrVar_freshen] at h; exact b0HasStrVar_mapStr renS φ X h
  | .neg φ, renN, renS, nN, nS, X, hlt, h => soHasFreeStr_freshen φ renN renS nN nS X hlt h
  | .and φ ψ, renN, renS, nN, nS, X, hlt, h
  | .or φ ψ, renN, renS, nN, nS, X, hlt, h
  | .imp φ ψ, renN, renS, nN, nS, X, hlt, h => by
      have hge := soFreshen_le_snd renN renS φ nN nS
      rcases Bool.or_eq_true_iff.mp h with h | h
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ renN renS nN nS X (fun U hU => hlt U (le_max_l hU)) h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen ψ renN renS _ _ X
          (fun U hU => Nat.lt_of_lt_of_le (hlt U (le_max_r hU)) hge.2) h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .bAll x b φ, renN, renS, nN, nS, X, hlt, h
  | .bEx x b φ, renN, renS, nN, nS, X, hlt, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [numHasStrVar_mapVar] at h
        obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS b X h
        exact ⟨U, le_max_l hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ (updateEnv renN x nN) renS (nN + 1) nS X
          (fun U hU => hlt U (le_max_r hU)) h
        exact ⟨U, le_max_r hle, heq, Bool.or_eq_true_iff.mpr (Or.inr hu)⟩
  | .exStr W t φ, renN, renS, nN, nS, X, hlt, h
  | .allStr W t φ, renN, renS, nN, nS, X, hlt, h => by
      rcases Bool.or_eq_true_iff.mp h with h | h
      · rw [numHasStrVar_mapVar] at h
        obtain ⟨U, hle, heq, hu⟩ := numHasStrVar_mapStr renS t X h
        exact ⟨U, le_max_rl hle, heq, Bool.or_eq_true_iff.mpr (Or.inl hu)⟩
      · have hne : nS ≠ X := by
          have := (Bool.and_eq_true _ _ |>.mp h).1
          simp only [Bool.not_eq_true', beq_eq_false_iff_ne] at this; exact this
        obtain ⟨U, hle, heq, hu⟩ := soHasFreeStr_freshen φ renN (updateEnv renS W nS) nN (nS + 1) X
          (fun U hU => updateEnv_push_lt (fun _ => hlt U (le_max_rr hU)))
          (Bool.and_eq_true _ _ |>.mp h).2
        have hUW : U ≠ W := fun he => hne (by rw [← he, updateEnv_same] at heq; exact heq)
        rw [updateEnv_ne _ _ hUW] at heq
        refine ⟨U, le_max_rr hle, heq, Bool.or_eq_true_iff.mpr (Or.inr ?_)⟩
        simp only [Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne]
        exact ⟨hUW.symm, hu⟩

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
        by_cases hy : y = x
        · rw [ite_eq_left hy]; dsimp only [b0HasStrVar]; rw [hnum b X]
        · rw [ite_eq_right hy]; dsimp only [b0HasStrVar]; rw [hnum b X, ih X]
  intro φ; induction φ with
  | s0 ψ =>
      intro X; dsimp only [SOFormula.substNumRaw, SigmaB0Form.substNum, soHasFreeStr]
      rw [hb0 _ X, b0HasStrVar_freshen]
  | neg φ ih => intro X; exact ih X
  | and φ ψ i1 i2 | or φ ψ i1 i2 | imp φ ψ i1 i2 =>
      intro X; dsimp only [SOFormula.substNumRaw, soHasFreeStr]; rw [i1 X, i2 X]
  | bAll y b φ ih | bEx y b φ ih =>
      intro X; dsimp only [SOFormula.substNumRaw]
      by_cases hy : y = x
      · rw [ite_eq_left hy]; dsimp only [soHasFreeStr]; rw [hnum b X]
      · rw [ite_eq_right hy]; dsimp only [soHasFreeStr]; rw [hnum b X, ih X]
  | exStr _ t φ ih | allStr _ t φ ih =>
      intro X; dsimp only [SOFormula.substNumRaw, soHasFreeStr]; rw [hnum t X, ih X]

private theorem toSOCanonSO_substNum_capture (y : Nat) (φ : SOFormula) (x z d : Nat)
    (envN envN' envS : Nat → Option Nat) (h : OpenNRel x z d envN envN') (hxd : envN x = some d) :
    let nextN := max φ.maxNumVar (max x (max y (NumTerm.var z).maxVar)) + 1
    let nextS := max φ.maxStrVar (numTermMaxStrVar (.var z)) + 1
    toSOCanonSO (pushDBEnv nextN envN') envS
      ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) =
      openSOCanon z (d + 1) (toSOCanonSO (pushDBEnv y envN) envS φ) := by
  intro nextN nextS
  let eN := restrictDBEnv nextN envN
  let eN' := restrictDBEnv nextN envN'
  let eS := restrictDBEnv nextS envS
  have hxf : x < nextN := Nat.lt_succ_of_le (le_max_rl (Nat.le_refl x))
  have hzf : z < nextN := Nat.lt_succ_of_le (le_max_rr (le_max_r (Nat.le_refl z)))
  have hxd1 : pushDBEnv nextN eN x = some (d + 1) := by
    rw [pushDBEnv_ne eN (Nat.ne_of_lt hxf)]; dsimp only [eN]; rw [restrictDBEnv_pos envN hxf, hxd]; rfl
  have hφn : ∀ u ≤ φ.maxNumVar, u < nextN := fun u hu => lt_succ_max_l hu
  have hφs : ∀ X ≤ φ.maxStrVar, X < nextS := fun X hX => lt_succ_max_l hX
  have hf1 := toSOCanonSO_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS
    (pushDBEnv nextN eN) (pushDBEnv y eN) eS eS
    (fun u hu => updateEnv_push_lt (fun _ => hφn u hu))
    (fun u hu => updateEnv_push_rel (fun _ => hφn u hu) (fun _ => ⟨rfl, fun _ => rfl⟩))
    (fun u k hk => pushDBEnv_lt_succ (fun a _ ha => (restrictDBEnv_eq_some ha).1) hk)
    hφs (fun _ _ => ⟨rfl, fun _ => rfl⟩) (fun X _ hX => (restrictDBEnv_eq_some hX).1)
  have hce1 : toSOCanonSO (pushDBEnv y envN) envS φ = toSOCanonSO (pushDBEnv y eN) eS φ :=
    toSOCanonSO_congr_free φ _ _ _ _
      (fun u hu => pushDBEnv_congr_aux fun _ => (restrictDBEnv_pos envN (hφn u (soHasFreeNum_le_max φ u hu))).symm)
      (fun X hX => (restrictDBEnv_pos envS (hφs X (soHasFreeStr_le_max φ X hX))).symm)
  have hce2 : toSOCanonSO (pushDBEnv nextN envN') envS
      ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) =
      toSOCanonSO (pushDBEnv nextN eN') eS
      ((φ.freshen (updateEnv id y nextN) id (nextN + 1) nextS).1.substNumRaw x (.var z)) := by
    refine toSOCanonSO_congr_free _ _ _ _ _ (fun u hu => ?_) (fun X hX => ?_)
    · refine pushDBEnv_congr_aux fun hun => (restrictDBEnv_pos envN' ?_).symm
      rcases soHasFreeNum_substNumRaw_var x z _ u hu with rfl | ⟨_, hf'⟩
      · exact hzf
      · obtain ⟨v, hv, heq, _⟩ := soHasFreeNum_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS u
          (fun v hv => updateEnv_push_lt (fun _ => hφn v hv)) hf'
        by_cases hvy : v = y
        · subst hvy; rw [updateEnv_same] at heq; exact absurd heq.symm hun
        · rw [updateEnv_ne _ _ hvy] at heq; exact heq ▸ hφn v hv
    · rw [soHasFreeStr_substNum] at hX
      obtain ⟨U, hU, heq, _⟩ := soHasFreeStr_freshen φ (updateEnv id y nextN) id (nextN + 1) nextS X hφs hX
      exact (restrictDBEnv_pos envS (heq ▸ hφs U hU)).symm
  rw [hce2, toSOCanonSO_substNumRaw_var _ x z (d + 1) (pushDBEnv nextN eN) (pushDBEnv nextN eN') eS
    (soBoundsGe_mono (Nat.le_succ_of_le (Nat.succ_le_of_lt hzf)) (Nat.zero_le _) _ (soFreshen_boundsGe φ _ _ _ _))
    (openNRel_push (openNRel_restrict h hxd hxf hzf) (Nat.ne_of_lt hxf).symm (Nat.ne_of_lt hzf).symm) hxd1,
    hf1, hce1]

private theorem toSOCanonSO_substNum_shadow (y : Nat) (φ : SOFormula) (x z d : Nat)
    (envN envN' envS : Nat → Option Nat) (h : OpenNRel x z d envN envN') (hyx : y = x) :
    toSOCanonSO (pushDBEnv y envN') envS φ = openSOCanon z (d + 1) (toSOCanonSO (pushDBEnv y envN) envS φ) := by
  subst hyx
  have ⟨hpush, hmiss⟩ := openNRel_push_shadow h
  rw [hpush, openSOCanon_noop φ (d + 1) (pushDBEnv y envN) envS hmiss]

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
      · rw [ite_eq_left hyx]; dsimp only [toSOCanonSO, openSOCanon]
        rw [toSOCanonNum_substNum_var h hxd b, toSOCanonSO_substNum_shadow y φ x z d envN envN' envS h hyx]
      · rw [ite_eq_right hyx]
        by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · rw [ite_eq_left hyz]; dsimp only [toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b, toSOCanonSO_substNum_capture y φ x z d envN envN' envS h hxd]
        · rw [ite_eq_right hyz]; dsimp only [toSOCanonSO, openSOCanon]
          have hyz' : y ≠ z := fun he => hyz (he ▸ Nat.le_refl z)
          have hxd' : pushDBEnv y envN x = some (d + 1) := by rw [pushDBEnv_ne envN (Ne.symm hyx), hxd]; rfl
          rw [toSOCanonNum_substNum_var h hxd b,
            toSOCanonSO_substNum_var_gen φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
              (openNRel_push h hyx hyz') hxd']
  | .bEx y b φ, x, z, d, envN, envN', envS, h, hxd => by
      dsimp only [SOFormula.substNum]
      by_cases hyx : y = x
      · rw [ite_eq_left hyx]; dsimp only [toSOCanonSO, openSOCanon]
        rw [toSOCanonNum_substNum_var h hxd b, toSOCanonSO_substNum_shadow y φ x z d envN envN' envS h hyx]
      · rw [ite_eq_right hyx]
        by_cases hyz : y ≤ (NumTerm.var z).maxVar
        · rw [ite_eq_left hyz]; dsimp only [toSOCanonSO, openSOCanon]
          rw [toSOCanonNum_substNum_var h hxd b, toSOCanonSO_substNum_capture y φ x z d envN envN' envS h hxd]
        · rw [ite_eq_right hyz]; dsimp only [toSOCanonSO, openSOCanon]
          have hyz' : y ≠ z := fun he => hyz (he ▸ Nat.le_refl z)
          have hxd' : pushDBEnv y envN x = some (d + 1) := by rw [pushDBEnv_ne envN (Ne.symm hyx), hxd]; rfl
          rw [toSOCanonNum_substNum_var h hxd b,
            toSOCanonSO_substNum_var_gen φ x z (d + 1) (pushDBEnv y envN) (pushDBEnv y envN') envS
              (openNRel_push h hyx hyz') hxd']
  | .exStr X t φ, x, z, d, envN, envN', envS, h, hxd
  | .allStr X t φ, x, z, d, envN, envN', envS, h, hxd => by
      have hf : NumTerm.hasStrVar X (NumTerm.var z) = false := rfl
      dsimp only [SOFormula.substNum]; rw [hf, ite_eq_right Bool.false_ne_true]
      dsimp only [toSOCanonSO, openSOCanon]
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
      | some k => exact ite_eq_right fun (h : k = d) => hmiss X (h ▸ hX)
  | .add a b | .mul a b => by
      dsimp only [toSOCanonNum, openSOCanonStrNum]
      rw [openSOCanonStrNum_noop hmiss a, openSOCanonStrNum_noop hmiss b]

private theorem openSOCanonStrB0_noop {Z : Nat} :
    ∀ (φ : SigmaB0Form) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ U, envS U ≠ some d) →
      openSOCanonStrB0 Z d (toSOCanonB0 envN envS φ) = toSOCanonB0 envN envS φ
  | .eq a b, d, envN, envS, h | .le a b, d, envN, envS, h | .lt a b, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h a, openSOCanonStrNum_noop h b]
  | .mem t X, d, envN, envS, h => by
      dsimp only [toSOCanonB0]
      cases hX : envS X with
      | none => dsimp only [openSOCanonStrB0]; rw [openSOCanonStrNum_noop h t]
      | some k =>
          dsimp only [openSOCanonStrB0]
          rw [ite_eq_right fun (he : k = d) => h X (he ▸ hX), openSOCanonStrNum_noop h t]
  | .const _, _, _, _, _ => rfl
  | .neg φ, d, envN, envS, h => congrArg SOCanonB0.neg (openSOCanonStrB0_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h | .or φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrB0_noop φ d envN envS h, openSOCanonStrB0_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonB0, openSOCanonStrB0]
      rw [openSOCanonStrNum_noop h b, openSOCanonStrB0_noop φ d (pushDBEnv y envN) envS h]

private theorem openSOCanonStr_noop {Z : Nat} :
    ∀ (φ : SOFormula) (d : Nat) (envN envS : Nat → Option Nat),
      (∀ U, envS U ≠ some d) →
      openSOCanonStr Z d (toSOCanonSO envN envS φ) = toSOCanonSO envN envS φ
  | .s0 φ, d, envN, envS, h => congrArg SOCanon.s0 (openSOCanonStrB0_noop φ d envN envS h)
  | .neg φ, d, envN, envS, h => congrArg SOCanon.neg (openSOCanonStr_noop φ d envN envS h)
  | .and φ ψ, d, envN, envS, h | .or φ ψ, d, envN, envS, h | .imp φ ψ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStr_noop φ d envN envS h, openSOCanonStr_noop ψ d envN envS h]
  | .bAll y b φ, d, envN, envS, h | .bEx y b φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h b, openSOCanonStr_noop φ d (pushDBEnv y envN) envS h]
  | .exStr W t φ, d, envN, envS, h | .allStr W t φ, d, envN, envS, h => by
      dsimp only [toSOCanonSO, openSOCanonStr]
      rw [openSOCanonStrNum_noop h t,
        openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) (pushDBEnv_ne_some_succ h)]

private structure OpenSRel (Y Z d : Nat) (envS envS' : Nat → Option Nat) : Prop where
  hz : envS' Z = none
  huniq : ∀ U, envS U = some d → U = Y
  hY : envS Y = some d → envS' Y = none
  hag : ∀ U, (U = Y ∧ envS Y = some d) ∨ envS' U = envS U

private theorem openSRel_push_shadow {Y Z d : Nat} {envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') :
    pushDBEnv Y envS' = pushDBEnv Y envS ∧ ∀ U, pushDBEnv Y envS U ≠ some (d + 1) := by
  refine ⟨funext fun U => ?_, fun U hU => ?_⟩
  · by_cases hUY : U = Y
    · rw [hUY, pushDBEnv_self, pushDBEnv_self]
    · rcases h.hag U with ⟨hY, _⟩ | heq
      · exact absurd hY hUY
      · rw [pushDBEnv_ne envS' hUY, pushDBEnv_ne envS hUY, heq]
  · have ⟨hUY, e⟩ := pushDBEnv_eq_some_succ hU
    exact hUY (h.huniq U e)

private theorem openSRel_push {Y Z d W : Nat} {envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') (hWY : W ≠ Y) (hWZ : W ≠ Z) :
    OpenSRel Y Z (d + 1) (pushDBEnv W envS) (pushDBEnv W envS') where
  hz := by rw [pushDBEnv_ne envS' hWZ.symm, h.hz]; rfl
  huniq U hU := h.huniq U (pushDBEnv_eq_some_succ hU).2
  hY hp := by
    have ⟨_, e⟩ := pushDBEnv_eq_some_succ hp
    rw [pushDBEnv_ne envS' (Ne.symm hWY), h.hY e]; rfl
  hag U := by
    by_cases hUW : U = W
    · right; rw [hUW, pushDBEnv_self, pushDBEnv_self]
    · by_cases hUY : U = Y
      · subst hUY
        by_cases hdY : envS U = some d
        · left; exact ⟨rfl, by rw [pushDBEnv_ne envS hUW, hdY]; rfl⟩
        · right
          rcases h.hag U with ⟨_, hd⟩ | heq
          · exact absurd hd hdY
          · rw [pushDBEnv_ne envS' hUW, pushDBEnv_ne envS hUW, heq]
      · right
        rcases h.hag U with ⟨hY, _⟩ | heq
        · exact absurd hY hUY
        · rw [pushDBEnv_ne envS' hUW, pushDBEnv_ne envS hUW, heq]

private theorem toSOCanonNum_renameStr {Y Z d : Nat} {envN envS envS' : Nat → Option Nat}
    (h : OpenSRel Y Z d envS envS') (hYd : envS Y = some d) :
    ∀ t, toSOCanonNum envN envS' (numTermRenameStr Y Z t) =
      openSOCanonStrNum Z d (toSOCanonNum envN envS t)
  | .var x => by dsimp only [numTermRenameStr, toSOCanonNum]; cases envN x <;> rfl
  | .zero | .one => rfl
  | .len U => by
      dsimp only [numTermRenameStr, toSOCanonNum]
      by_cases hUY : U = Y
      · subst hUY; rw [ite_eq_left rfl, h.hz, hYd]; exact (ite_eq_left rfl).symm
      · rw [ite_eq_right hUY]
        rw [(h.hag U).resolve_left fun ⟨hY, _⟩ => hUY hY]
        cases hU : envS U with
        | none => rfl
        | some k => exact (ite_eq_right fun (hk : k = d) => hUY (h.huniq U (hk ▸ hU))).symm
  | .add a b | .mul a b => by
      dsimp only [numTermRenameStr, toSOCanonNum, openSOCanonStrNum]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]

private theorem toSOCanonB0_renameStr {Y Z d : Nat} :
    ∀ (φ : SigmaB0Form) (envN envS envS' : Nat → Option Nat),
      OpenSRel Y Z d envS envS' → envS Y = some d →
      toSOCanonB0 envN envS' (sigmaB0RenameStr Y Z φ) =
        openSOCanonStrB0 Z d (toSOCanonB0 envN envS φ)
  | .eq a b, envN, envS, envS', h, hYd
  | .le a b, envN, envS, envS', h, hYd
  | .lt a b, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonNum_renameStr h hYd a, toSOCanonNum_renameStr h hYd b]
  | .mem t U, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0]
      by_cases hUY : U = Y
      · subst hUY; rw [ite_eq_left rfl, h.hz, hYd]
        dsimp only [openSOCanonStrB0]; rw [ite_eq_left rfl, toSOCanonNum_renameStr h hYd t]
      · rw [ite_eq_right hUY]
        rw [(h.hag U).resolve_left fun ⟨hY, _⟩ => hUY hY]
        cases hU : envS U with
        | none => dsimp only [openSOCanonStrB0]; rw [toSOCanonNum_renameStr h hYd t]
        | some k =>
            dsimp only [openSOCanonStrB0]
            rw [ite_eq_right fun (hk : k = d) => hUY (h.huniq U (hk ▸ hU)), toSOCanonNum_renameStr h hYd t]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, envN, envS, envS', h, hYd =>
      congrArg SOCanonB0.neg (toSOCanonB0_renameStr φ envN envS envS' h hYd)
  | .and φ ψ, envN, envS, envS', h, hYd | .or φ ψ, envN, envS, envS', h, hYd => by
      dsimp only [sigmaB0RenameStr, toSOCanonB0, openSOCanonStrB0]
      rw [toSOCanonB0_renameStr φ envN envS envS' h hYd,
        toSOCanonB0_renameStr ψ envN envS envS' h hYd]
  | .bAll x b φ, envN, envS, envS', h, hYd | .bEx x b φ, envN, envS, envS', h, hYd => by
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
  | .and φ ψ, d, envN, envS, envS', h, hYd, hZ
  | .or φ ψ, d, envN, envS, envS', h, hYd, hZ
  | .imp φ ψ, d, envN, envS, envS', h, hYd, hZ => by
      have h1 : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh =>
        (Bool.or_eq_false_iff.mp hh).1
      have h2 : Z = Y ∨ ψ.hasBoundStrVar Z = false := hZ.imp id fun hh =>
        (Bool.or_eq_false_iff.mp hh).2
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonSO_renameStr_gen φ d envN envS envS' h hYd h1,
        toSOCanonSO_renameStr_gen ψ d envN envS envS' h hYd h2]
  | .bAll x b φ, d, envN, envS, envS', h, hYd, hZ
  | .bEx x b φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd b,
        toSOCanonSO_renameStr_gen φ d (pushDBEnv x envN) envS envS' h hYd hZ]
  | .exStr W t φ, d, envN, envS, envS', h, hYd, hZ
  | .allStr W t φ, d, envN, envS, envS', h, hYd, hZ => by
      dsimp only [SOFormula.renameStr, toSOCanonSO, openSOCanonStr]
      rw [toSOCanonNum_renameStr h hYd t]
      congr 1
      by_cases hWY : W = Y
      · subst hWY
        have ⟨hpush, hmiss⟩ := openSRel_push_shadow h
        rw [ite_eq_left rfl, hpush, openSOCanonStr_noop φ (d + 1) envN (pushDBEnv W envS) hmiss]
      · have hWZ : W ≠ Z := by
          rcases hZ with rfl | hh
          · exact hWY
          · exact decide_eq_false_iff_not.mp (Bool.or_eq_false_iff.mp hh).1
        have hZφ : Z = Y ∨ φ.hasBoundStrVar Z = false := hZ.imp id fun hh =>
          (Bool.or_eq_false_iff.mp hh).2
        have hYd' : pushDBEnv W envS Y = some (d + 1) := by rw [pushDBEnv_ne envS (Ne.symm hWY), hYd]; rfl
        rw [ite_eq_right hWY]
        exact toSOCanonSO_renameStr_gen φ (d + 1) envN (pushDBEnv W envS) (pushDBEnv W envS')
          (openSRel_push h hWY hWZ) hYd' hZφ

/-- Opening top-level string binder `Y` with `Z` matches `SOFormula.renameStr`. -/
theorem toSOCanonSO_renameStr_open0 (Y Z : Nat) (φ : SOFormula)
    (hZ : Z = Y ∨ φ.hasBoundStrVar Z = false) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.renameStr Y Z) =
      openSOCanonStr Z 0 (toSOCanonSO (fun _ => none) (pushDBEnv Y (fun _ => none)) φ) :=
  toSOCanonSO_renameStr_gen φ 0 (fun _ => none) (pushDBEnv Y (fun _ => none)) (fun _ => none)
    { hz := rfl
      huniq := fun _ hU => pushDBEnv_eq_some_zero hU
      hY := fun _ => rfl
      hag := fun U => by
        by_cases hUY : U = Y
        · subst hUY; left; exact ⟨rfl, pushDBEnv_self U _⟩
        · right; rw [pushDBEnv_ne _ hUY]; rfl }
    (pushDBEnv_self Y _) hZ

private theorem openNRel_push_zero (x z : Nat) : OpenNRel x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none) where
  hz := rfl
  huniq _ hu := pushDBEnv_eq_some_zero hu
  hx _ := rfl
  hag u := by
    by_cases hux : u = x
    · subst hux; left; exact ⟨rfl, pushDBEnv_self u _⟩
    · right; rw [pushDBEnv_ne _ hux]; rfl

/-- Opening top-level numeric binder `x` with `z` matches `SOFormula.substNum`. -/
theorem toSOCanonSO_substNum_open0 (x z : Nat) (φ : SOFormula) :
    toSOCanonSO (fun _ => none) (fun _ => none) (φ.substNum x (.var z)) =
      openSOCanon z 0 (toSOCanonSO (pushDBEnv x (fun _ => none)) (fun _ => none) φ) :=
  let hr := openNRel_push_zero x z
  toSOCanonSO_substNum_var φ x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none) (fun _ => none)
    hr.huniq hr.hz hr.hx hr.hag (pushDBEnv_self x _)

private theorem soQDepth_eq_of_toSOCanonSO :
    ∀ (φ₁ φ₂ : SOFormula) (envN₁ envS₁ envN₂ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      φ₁.soQDepth = φ₂.soQDepth
  | .s0 _, φ₂, _, _, _, _, h => by
      cases φ₂ with
      | s0 _ => rfl
      | _ => cases h
  | .neg φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | neg ψ₂ => exact congrArg (· + 1) (soQDepth_eq_of_toSOCanonSO φ₁ ψ₂ eN1 eS1 eN2 eS2 (SOCanon.neg.inj h))
      | _ => cases h
  | .and a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | and a₂ b₂ =>
          have hab := SOCanon.and.inj h; dsimp only [SOFormula.soQDepth]
          rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 hab.1,
            soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 hab.2]
      | _ => cases h
  | .or a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | or a₂ b₂ =>
          have hab := SOCanon.or.inj h; dsimp only [SOFormula.soQDepth]
          rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 hab.1,
            soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 hab.2]
      | _ => cases h
  | .imp a₁ b₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | imp a₂ b₂ =>
          have hab := SOCanon.imp.inj h; dsimp only [SOFormula.soQDepth]
          rw [soQDepth_eq_of_toSOCanonSO a₁ a₂ eN1 eS1 eN2 eS2 hab.1,
            soQDepth_eq_of_toSOCanonSO b₁ b₂ eN1 eS1 eN2 eS2 hab.2]
      | _ => cases h
  | .bAll x₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | bAll x₂ _ ψ₂ =>
          exact congrArg (· + 1)
            (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bAll.inj h).2)
      | _ => cases h
  | .bEx x₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | bEx x₂ _ ψ₂ =>
          exact congrArg (· + 1)
            (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bEx.inj h).2)
      | _ => cases h
  | .exStr X₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | exStr X₂ _ ψ₂ =>
          exact congrArg (· + 1)
            (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) (SOCanon.exStr.inj h).2)
      | _ => cases h
  | .allStr X₁ _ ψ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      cases φ₂ with
      | allStr X₂ _ ψ₂ =>
          exact congrArg (· + 1)
            (soQDepth_eq_of_toSOCanonSO ψ₁ ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) (SOCanon.allStr.inj h).2)
      | _ => cases h

private theorem isRank_eq_of_toSOCanonSO :
    ∀ (r : Nat) (φ₁ φ₂ : SOFormula) (envN₁ envS₁ envN₂ envS₂ : Nat → Option Nat),
      toSOCanonSO envN₁ envS₁ φ₁ = toSOCanonSO envN₂ envS₂ φ₂ →
      IsSigmaB r φ₁ = IsSigmaB r φ₂ ∧ IsPiB r φ₁ = IsPiB r φ₂
  | 0, φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      induction φ₁ generalizing φ₂ eN1 eS1 eN2 eS2 with
      | s0 _ => cases φ₂ with | s0 _ => exact ⟨rfl, rfl⟩ | _ => cases h
      | neg ψ₁ ih =>
          cases φ₂ with | neg ψ₂ => exact ih ψ₂ eN1 eS1 eN2 eS2 (SOCanon.neg.inj h) | _ => cases h
      | and a₁ b₁ iha ihb =>
          cases φ₂ with
          | and a₂ b₂ =>
              have hab := SOCanon.and.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
          | _ => cases h
      | or a₁ b₁ iha ihb =>
          cases φ₂ with
          | or a₂ b₂ =>
              have hab := SOCanon.or.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
          | _ => cases h
      | imp a₁ b₁ iha ihb =>
          cases φ₂ with
          | imp a₂ b₂ =>
              have hab := SOCanon.imp.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_zero, isPiB_zero, hasNoStrQuant] at ha hb ⊢
              exact ⟨by rw [ha.1, hb.1], by rw [ha.2, hb.2]⟩
          | _ => cases h
      | bAll x₁ _ ψ₁ ih =>
          cases φ₂ with
          | bAll x₂ _ ψ₂ => exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bAll.inj h).2
          | _ => cases h
      | bEx x₁ _ ψ₁ ih =>
          cases φ₂ with
          | bEx x₂ _ ψ₂ => exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bEx.inj h).2
          | _ => cases h
      | exStr _ _ _ => cases φ₂ with | exStr _ _ _ => exact ⟨rfl, rfl⟩ | _ => cases h
      | allStr _ _ _ => cases φ₂ with | allStr _ _ _ => exact ⟨rfl, rfl⟩ | _ => cases h
  | r + 1, φ₁, φ₂, eN1, eS1, eN2, eS2, h => by
      induction φ₁ generalizing φ₂ eN1 eS1 eN2 eS2 with
      | s0 _ => cases φ₂ with | s0 _ => exact ⟨rfl, rfl⟩ | _ => cases h
      | neg ψ₁ ih =>
          cases φ₂ with
          | neg ψ₂ => have hh := ih ψ₂ eN1 eS1 eN2 eS2 (SOCanon.neg.inj h); exact ⟨hh.2, hh.1⟩
          | _ => cases h
      | and a₁ b₁ iha ihb =>
          cases φ₂ with
          | and a₂ b₂ =>
              have hab := SOCanon.and.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_succ_and, isPiB_succ_and, ha.1, ha.2, hb.1, hb.2, and_self]
          | _ => cases h
      | or a₁ b₁ iha ihb =>
          cases φ₂ with
          | or a₂ b₂ =>
              have hab := SOCanon.or.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_succ_or, isPiB_succ_or, ha.1, ha.2, hb.1, hb.2, and_self]
          | _ => cases h
      | imp a₁ b₁ iha ihb =>
          cases φ₂ with
          | imp a₂ b₂ =>
              have hab := SOCanon.imp.inj h
              have ha := iha a₂ eN1 eS1 eN2 eS2 hab.1; have hb := ihb b₂ eN1 eS1 eN2 eS2 hab.2
              simp only [isSigmaB_succ_imp, isPiB_succ_imp, ha.1, ha.2, hb.1, hb.2, and_self]
          | _ => cases h
      | bAll x₁ _ ψ₁ ih =>
          cases φ₂ with
          | bAll x₂ _ ψ₂ => exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bAll.inj h).2
          | _ => cases h
      | bEx x₁ _ ψ₁ ih =>
          cases φ₂ with
          | bEx x₂ _ ψ₂ => exact ih ψ₂ (pushDBEnv x₁ eN1) eS1 (pushDBEnv x₂ eN2) eS2 (SOCanon.bEx.inj h).2
          | _ => cases h
      | exStr X₁ t₁ ψ₁ ih =>
          cases φ₂ with
          | exStr X₂ t₂ ψ₂ =>
              have hsub := ih ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) (SOCanon.exStr.inj h).2
              have hprev := (isRank_eq_of_toSOCanonSO r (.exStr X₁ t₁ ψ₁) (.exStr X₂ t₂ ψ₂)
                eN1 eS1 eN2 eS2 h).1
              rw [isSigmaB_succ_exStr, isPiB_succ_exStr, isSigmaB_succ_exStr, isPiB_succ_exStr]
              exact ⟨hsub.1, hprev⟩
          | _ => cases h
      | allStr X₁ t₁ ψ₁ ih =>
          cases φ₂ with
          | allStr X₂ t₂ ψ₂ =>
              have hsub := ih ψ₂ eN1 (pushDBEnv X₁ eS1) eN2 (pushDBEnv X₂ eS2) (SOCanon.allStr.inj h).2
              have hprev := (isRank_eq_of_toSOCanonSO r (.allStr X₁ t₁ ψ₁) (.allStr X₂ t₂ ψ₂)
                eN1 eS1 eN2 eS2 h).2
              rw [isSigmaB_succ_allStr, isPiB_succ_allStr, isSigmaB_succ_allStr, isPiB_succ_allStr]
              exact ⟨hprev, hsub.2⟩
          | _ => cases h

/-- Weaken a length-declaration context on the left in `ViProof`. -/
def viWeakLenPrefix {i : Nat} :
    ∀ (L : List (Nat × NumTerm)) {Γ Δ : List SOFormula},
      ViProof i [] Γ Δ → ViProof i L Γ Δ
  | [], _, _, pf => pf
  | p :: L, _, _, pf => .weakLen p (viWeakLenPrefix L pf)

private def viOfSOCanonS0 (i : Nat) (ψ₁ : SigmaB0Form) (φ₂ : SOFormula)
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) (.s0 ψ₁) =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂) : ViProof i [] [.s0 ψ₁] [φ₂] :=
  match φ₂ with
  | .s0 ψ₂ =>
      have hs := b0Canon_eq_implies_sameArithShape ψ₁ ψ₂ (fun _ => none) (fun _ => none)
        NumTerm.var NumTerm.var (SOCanon.s0.inj hcan) (fun _ _ _ _ _ _ => rfl)
        (fun _ _ _ _ _ h => by cases h)
      .ofV0Ext (Γ := [ψ₁]) (Δ := [ψ₂]) (v0ShapeEq ψ₁ ψ₂ hs).1
  | .neg _ | .and _ _ | .or _ _ | .imp _ _ | .bAll _ _ _ | .bEx _ _ _ | .exStr _ _ _ | .allStr _ _ _ =>
      False.elim (by cases hcan)

private theorem vi_rank_symm (i : Nat) (φ₁ φ₂ : SOFormula)
    (hcan : toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
      toSOCanonSO (fun _ => none) (fun _ => none) φ₂)
    (hrank : IsSigmaOrPiB (max 1 i) φ₁ = true) : IsSigmaOrPiB (max 1 i) φ₂ = true := by
  have hr := isRank_eq_of_toSOCanonSO (max 1 i) φ₁ φ₂ _ _ _ _ hcan
  simp only [IsSigmaOrPiB, ← hr.1, ← hr.2]; exact hrank

private theorem vi_bBinder_fresh (x₁ x₂ : Nat) (b₁ : NumTerm) (ψ₁ ψ₂ : SOFormula) :
    let z := max ψ₁.maxNumVar (max ψ₂.maxNumVar (max b₁.maxVar (max x₁ x₂))) + 1
    b₁.maxVar < z ∧ ψ₁.maxNumVar < z ∧ ψ₂.maxNumVar < z ∧
      (∀ γ ∈ [SOFormula.bAll x₁ b₁ ψ₁], γ.maxNumVar < z) ∧
      (∀ δ ∈ [SOFormula.bEx x₂ b₁ ψ₂], δ.maxNumVar < z) := by
  intro z
  have hb : b₁.maxVar < z := Nat.lt_succ_of_le (le_max_rr (le_max_l (Nat.le_refl _)))
  have h1 : ψ₁.maxNumVar < z := Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have h2 : ψ₂.maxNumVar < z := Nat.lt_succ_of_le (le_max_rl (Nat.le_refl ψ₂.maxNumVar))
  have hx1 : x₁ < z := Nat.lt_succ_of_le (le_max_rr (le_max_rl (Nat.le_refl x₁)))
  have hx2 : x₂ < z := Nat.lt_succ_of_le (le_max_rr (le_max_rr (Nat.le_refl x₂)))
  refine ⟨hb, h1, h2, fun γ hγ => ?_, fun δ hδ => ?_⟩
  · rcases List.mem_singleton.mp hγ with rfl
    exact Nat.max_lt.mpr ⟨hx1, Nat.max_lt.mpr ⟨hb, h1⟩⟩
  · rcases List.mem_singleton.mp hδ with rfl
    exact Nat.max_lt.mpr ⟨hx2, Nat.max_lt.mpr ⟨hb, h2⟩⟩

private theorem vi_strBinder_fresh (W₁ W₂ Z : Nat) (t₁ : NumTerm) (ψ₁ ψ₂ : SOFormula)
    (hZ : Z = max ψ₁.maxStrVar (max ψ₂.maxStrVar (max (numTermMaxStrVar t₁) (max W₁ W₂))) + 1) :
    ψ₁.hasStrVar Z = false ∧ ψ₂.hasStrVar Z = false ∧ t₁.hasStrVar Z = false ∧
      W₁ ≠ Z ∧ W₂ ≠ Z := by
  have h1 : ψ₁.maxStrVar < Z := hZ ▸ Nat.lt_succ_of_le (Nat.le_max_left _ _)
  have h2 : ψ₂.maxStrVar < Z := hZ ▸ Nat.lt_succ_of_le (le_max_rl (Nat.le_refl ψ₂.maxStrVar))
  have ht : numTermMaxStrVar t₁ < Z := hZ ▸ Nat.lt_succ_of_le (le_max_rr (le_max_l (Nat.le_refl _)))
  have hW1 : W₁ < Z := hZ ▸ Nat.lt_succ_of_le (le_max_rr (le_max_rl (Nat.le_refl W₁)))
  have hW2 : W₂ < Z := hZ ▸ Nat.lt_succ_of_le (le_max_rr (le_max_rr (Nat.le_refl W₂)))
  exact ⟨SOFormula.hasStrVar_of_gt ψ₁ h1, SOFormula.hasStrVar_of_gt ψ₂ h2,
    numTerm_hasStrVar_of_gt t₁ ht, Nat.ne_of_lt hW1, Nat.ne_of_lt hW2⟩

private def viOfSOCanonAux (i : Nat) :
    ∀ (n : Nat) (φ₁ φ₂ : SOFormula),
      φ₁.soQDepth ≤ n →
      IsSigmaOrPiB (max 1 i) φ₁ = true →
      toSOCanonSO (fun _ => none) (fun _ => none) φ₁ =
        toSOCanonSO (fun _ => none) (fun _ => none) φ₂ →
      ViProof i [] [φ₁] [φ₂]
  | 0, φ₁, φ₂, hqd, _, hcan => by
      cases φ₁ with
      | s0 ψ₁ => exact viOfSOCanonS0 i ψ₁ φ₂ hcan
      | neg _ | and _ _ | or _ _ | imp _ _ | bAll _ _ _ | bEx _ _ _ | exStr _ _ _ | allStr _ _ _ =>
          exact nomatch hqd
  | n + 1, φ₁, φ₂, hqd, hrank, hcan => by
      cases φ₁ with
      | s0 ψ₁ => exact viOfSOCanonS0 i ψ₁ φ₂ hcan
      | neg ψ₁ =>
          cases φ₂ with
          | neg ψ₂ =>
              have hqd2 : (SOFormula.neg ψ₂).soQDepth ≤ n + 1 :=
                (soQDepth_eq_of_toSOCanonSO (.neg ψ₁) (.neg ψ₂) _ _ _ _ hcan).symm ▸ hqd
              have hr2 : IsSigmaOrPiB (max 1 i) (.neg ψ₂) = true := vi_rank_symm i _ _ hcan hrank
              have ih := viOfSOCanonAux i n ψ₂ ψ₁ (Nat.le_of_succ_le_succ hqd2)
                (by simpa only [isSigmaOrPiB_neg] using hr2) (SOCanon.neg.inj hcan).symm
              exact .negR ψ₂ (viSwapL (.negL ψ₁ ih))
          | _ => exact False.elim (by cases hcan)
      | and a₁ b₁ =>
          cases φ₂ with
          | and a₂ b₂ =>
              have hcan' := SOCanon.and.inj hcan
              have ha := isSigmaOrPiB_and_elim hrank
              have hqd' : max a₁.soQDepth b₁.soQDepth ≤ n := Nat.le_of_succ_le_succ hqd
              have ih1 := viOfSOCanonAux i n a₁ a₂ (Nat.le_trans (Nat.le_max_left _ _) hqd') ha.1 hcan'.1
              have ih2 := viOfSOCanonAux i n b₁ b₂ (Nat.le_trans (Nat.le_max_right _ _) hqd') ha.2 hcan'.2
              exact .andL a₁ b₁ (.andR a₂ b₂ (viStructL (by viMem) ih1) (viStructL (by viMem) ih2))
          | _ => exact False.elim (by cases hcan)
      | or a₁ b₁ =>
          cases φ₂ with
          | or a₂ b₂ =>
              have hcan' := SOCanon.or.inj hcan
              have ha := isSigmaOrPiB_or_elim hrank
              have hqd' : max a₁.soQDepth b₁.soQDepth ≤ n := Nat.le_of_succ_le_succ hqd
              have ih1 := viOfSOCanonAux i n a₁ a₂ (Nat.le_trans (Nat.le_max_left _ _) hqd') ha.1 hcan'.1
              have ih2 := viOfSOCanonAux i n b₁ b₂ (Nat.le_trans (Nat.le_max_right _ _) hqd') ha.2 hcan'.2
              exact .orR a₂ b₂ (.orL a₁ b₁ (viStructR (by viMem) ih1) (viStructR (by viMem) ih2))
          | _ => exact False.elim (by cases hcan)
      | imp a₁ b₁ =>
          cases φ₂ with
          | imp a₂ b₂ =>
              have hcan' := SOCanon.imp.inj hcan
              have ha := isSigmaOrPiB_imp_elim hrank
              have hb := isSigmaOrPiB_imp_elim (vi_rank_symm i _ _ hcan hrank)
              have hqd2 : (SOFormula.imp a₂ b₂).soQDepth ≤ n + 1 :=
                (soQDepth_eq_of_toSOCanonSO (.imp a₁ b₁) (.imp a₂ b₂) _ _ _ _ hcan).symm ▸ hqd
              have hqd2' : max a₂.soQDepth b₂.soQDepth ≤ n := Nat.le_of_succ_le_succ hqd2
              have ih1 := viOfSOCanonAux i n a₂ a₁ (Nat.le_trans (Nat.le_max_left _ _) hqd2') hb.1 hcan'.1.symm
              have ih2 := viOfSOCanonAux i n b₁ b₂
                (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_of_succ_le_succ hqd)) ha.2 hcan'.2
              exact .impR a₂ b₂
                (viSwapL (.impL a₁ b₁ (viSwapR (.weakR b₂ ih1)) (viSwapL (.weakL a₂ ih2))))
          | _ => exact False.elim (by cases hcan)
      | bAll x₁ b₁ ψ₁ =>
          cases φ₂ with
          | bAll x₂ b₂ ψ₂ =>
              have hcan' := SOCanon.bAll.inj hcan
              have hbeq : b₁ = b₂ := toSOCanonNum_none_inj hcan'.1
              subst hbeq
              let z := max ψ₁.maxNumVar (max ψ₂.maxNumVar (max b₁.maxVar (max x₁ x₂))) + 1
              have hcan'' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) := by
                rw [toSOCanonSO_substNum_open0, toSOCanonSO_substNum_open0, hcan'.2]
              have hqd' : (ψ₁.substNum x₁ (.var z)).soQDepth ≤ n := by
                rw [soQDepth_substNum]; exact Nat.le_of_succ_le_succ hqd
              have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
                rw [isSigmaOrPiB_substNum]; exact isSigmaOrPiB_bAll_elim hrank
              have ih := viOfSOCanonAux i n _ _ hqd' hr' hcan''
              have hlow : AllSigmaOrPiB (max 1 i) [SOFormula.bAll x₁ b₁ ψ₁] = true := by
                simp [AllSigmaOrPiB, hrank]
              have ⟨hbz, _, h2z, hγz, _⟩ := vi_bBinder_fresh x₁ x₂ b₁ ψ₁ ψ₂
              exact .bAllR x₂ z b₁ ψ₂ hlow rfl
                ⟨(fun _ h => nomatch h), hbz, h2z, hγz, (fun _ h => nomatch h)⟩
                (.bAllL x₁ b₁ (.var z) ψ₁ ih)
          | _ => exact False.elim (by cases hcan)
      | bEx x₁ b₁ ψ₁ =>
          cases φ₂ with
          | bEx x₂ b₂ ψ₂ =>
              have hcan' := SOCanon.bEx.inj hcan
              have hbeq : b₁ = b₂ := toSOCanonNum_none_inj hcan'.1
              subst hbeq
              let z := max ψ₁.maxNumVar (max ψ₂.maxNumVar (max b₁.maxVar (max x₁ x₂))) + 1
              have hcan'' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.substNum x₁ (.var z)) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.substNum x₂ (.var z)) := by
                rw [toSOCanonSO_substNum_open0, toSOCanonSO_substNum_open0, hcan'.2]
              have hqd' : (ψ₁.substNum x₁ (.var z)).soQDepth ≤ n := by
                rw [soQDepth_substNum]; exact Nat.le_of_succ_le_succ hqd
              have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.substNum x₁ (.var z)) = true := by
                rw [isSigmaOrPiB_substNum]; exact isSigmaOrPiB_bEx_elim hrank
              have ih := viOfSOCanonAux i n _ _ hqd' hr' hcan''
              have hrank2 : IsSigmaOrPiB (max 1 i) (.bEx x₂ b₁ ψ₂) = true := vi_rank_symm i _ _ hcan hrank
              have hlow : AllSigmaOrPiB (max 1 i) [SOFormula.bEx x₂ b₁ ψ₂] = true := by
                simp [AllSigmaOrPiB, hrank2]
              have ⟨hbz, h1z, _, _, hδz⟩ := vi_bBinder_fresh x₁ x₂ b₁ ψ₁ ψ₂
              exact .bExL x₁ z b₁ ψ₁ rfl hlow
                ⟨(fun _ h => nomatch h), hbz, h1z, (fun _ h => nomatch h), hδz⟩
                (.bExR x₂ b₁ (.var z) ψ₂ ih)
          | _ => exact False.elim (by cases hcan)
      | exStr W₁ t₁ ψ₁ =>
          cases φ₂ with
          | exStr W₂ t₂ ψ₂ =>
              have hcan' := SOCanon.exStr.inj hcan
              have hteq : t₁ = t₂ := toSOCanonNum_none_inj hcan'.1
              subst hteq
              let Z := max ψ₁.maxStrVar (max ψ₂.maxStrVar (max (numTermMaxStrVar t₁) (max W₁ W₂))) + 1
              have ⟨hZ1, hZ2, hZt, _, hW2Z⟩ := vi_strBinder_fresh W₁ W₂ Z t₁ ψ₁ ψ₂ rfl
              have hcan'' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr W₁ Z) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr W₂ Z) := by
                rw [toSOCanonSO_renameStr_open0 W₁ Z ψ₁
                    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)),
                  toSOCanonSO_renameStr_open0 W₂ Z ψ₂
                    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)),
                  hcan'.2]
              have hqd' : (ψ₁.renameStr W₁ Z).soQDepth ≤ n := by
                rw [soQDepth_renameStr]; exact Nat.le_of_succ_le_succ hqd
              have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr W₁ Z) = true := by
                rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_exStr_elim hrank
              have ih := viWeakLenPrefix [(Z, t₁)] (viOfSOCanonAux i n _ _ hqd' hr' hcan'')
              refine .exStrL W₁ Z t₁ ψ₁ (fun _ h => nomatch h) hZt
                (fun _ h => nomatch h) (fun δ hδ => ?_) (Or.inr hZ1)
                (.exStrRename W₂ Z t₁ ψ₂ List.mem_cons_self
                  (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)) ih)
              rcases List.mem_singleton.mp hδ with rfl
              dsimp [SOFormula.hasFreeStrVar]; simp [hZt, hW2Z, SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ₂ hZ2]
          | _ => exact False.elim (by cases hcan)
      | allStr W₁ t₁ ψ₁ =>
          cases φ₂ with
          | allStr W₂ t₂ ψ₂ =>
              have hcan' := SOCanon.allStr.inj hcan
              have hteq : t₁ = t₂ := toSOCanonNum_none_inj hcan'.1
              subst hteq
              let Z := max ψ₁.maxStrVar (max ψ₂.maxStrVar (max (numTermMaxStrVar t₁) (max W₁ W₂))) + 1
              have ⟨hZ1, hZ2, hZt, hW1Z, _⟩ := vi_strBinder_fresh W₁ W₂ Z t₁ ψ₁ ψ₂ rfl
              have hcan'' : toSOCanonSO (fun _ => none) (fun _ => none) (ψ₁.renameStr W₁ Z) =
                  toSOCanonSO (fun _ => none) (fun _ => none) (ψ₂.renameStr W₂ Z) := by
                rw [toSOCanonSO_renameStr_open0 W₁ Z ψ₁
                    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)),
                  toSOCanonSO_renameStr_open0 W₂ Z ψ₂
                    (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₂ hZ2)),
                  hcan'.2]
              have hqd' : (ψ₁.renameStr W₁ Z).soQDepth ≤ n := by
                rw [soQDepth_renameStr]; exact Nat.le_of_succ_le_succ hqd
              have hr' : IsSigmaOrPiB (max 1 i) (ψ₁.renameStr W₁ Z) = true := by
                rw [isSigmaOrPiB_renameStr]; exact isSigmaOrPiB_allStr_elim hrank
              have ih := viWeakLenPrefix [(Z, t₁)] (viOfSOCanonAux i n _ _ hqd' hr' hcan'')
              refine .allStrR W₂ Z t₁ ψ₂ (fun _ h => nomatch h) hZt
                (fun γ hγ => ?_) (fun _ h => nomatch h) (Or.inr hZ2)
                (.allStrRename W₁ Z t₁ ψ₁ List.mem_cons_self
                  (Or.inr (SOFormula.hasBoundStrVar_false_of_hasStrVar_false ψ₁ hZ1)) ih)
              rcases List.mem_singleton.mp hγ with rfl
              dsimp [SOFormula.hasFreeStrVar]; simp [hZt, hW1Z, SOFormula.hasFreeStrVar_false_of_hasStrVar_false ψ₁ hZ1]
          | _ => exact False.elim (by cases hcan)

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
    (fun _ => none) (openNRel_push_zero x z) (pushDBEnv_self x _)

/-- Open top-level numeric binder `x` with fresh variable `z` inside `SigmaB0Form.substNumRaw`. -/
theorem toSOCanonB0_substNumRaw_open_push (x z : Nat) (φ : SigmaB0Form)
    (hb : φ.boundVarsGe (z + 1)) :
    toSOCanonB0 (fun _ => none) (fun _ => none) (φ.substNumRaw x (.var z)) =
      openSOCanonB0 z 0 (toSOCanonB0 (pushDBEnv x (fun _ => none)) (fun _ => none) φ) :=
  toSOCanonB0_substNumRaw_var φ x z 0 (pushDBEnv x (fun _ => none)) (fun _ => none)
    (fun _ => none) hb (openNRel_push_zero x z) (pushDBEnv_self x _)

end PNP.SecondOrderPHHierarchy
