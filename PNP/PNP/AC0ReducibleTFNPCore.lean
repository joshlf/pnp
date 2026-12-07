/-
Copyright (c) 2026 Josh Liebow-Feeser.
Licensed under either of Apache License, Version 2.0 or MIT license at your option.
-/
import PNP.SecondOrderBoundedArithWitnessing

/-!
# `AC⁰`-Reducible `TFNP` Core and Second-Order Search Principles

This module develops the syntactic and semantic foundations of second-order
`AC⁰`-reducible total NP search problems (`TFNP`) in the framework of
Cook–Morioka (*Arch. Math. Logic* 44(6):711–747, 2005) and
Kołodziejczyk–Nguyen–Thapen (*APAL* 162(6):419–445, 2011):

1. `AC0StrFn`: `Σ^B_0`-definable `AC⁰` string functions (`FAC⁰`) with a `NumTerm`
   length bound `maxLen`, `Σ^B_0` length selector `lenForm`, and `Σ^B_0` bit
   predicate `bitForm`, strictly generalizing `SigmaB0StrDef` and closed under
   compositional substitution (`AC0StrFn.substStr`).
2. `AC0SearchProblem`: a total search problem specified by a `NumTerm` witness
   length bound and a `SigmaB0Form` verification predicate with string variable `0`
   for the input `X` and string variable `1` for the witness `Y`.
3. `AC0ManyOneReduces`: `AC⁰` many-one reductions `(f, g)` given by explicit
   `AC0StrFn` maps (`f` transforming `X` and `g` mapping `(X, Y')` to `Y`),
   with reflexivity and transitivity.
4. `AC0OracleTree` and `AC0DecisionTreeReduces`: bounded-depth adaptive `AC⁰`
   oracle query trees (`d` rounds of `AC0StrFn` queries), collapsing at depth `0`
   to `AC⁰` computability and at depth `1` to `AC0ManyOneReduces`, plus generic
   `BitDT` query trees for black-box separations.
5. Canonical second-order `TFNP` principles (`BoundedIterInstance`,
   `SoDAC0Instance`, `LocalSearchAC0Instance`, `EoLAC0Instance`), choice-free
   totality proofs, and `AC⁰` many-one reductions among them.
-/

namespace PNP.KNTSecondOrder

open PNP.ParisWilkieAC0FregeIndependence
open PNP.SecondOrderBoundedArith

/-! ## Section 1: Environments, Max-String-Var Tracking, and `AC⁰` Search Reductions -/

/-- String variable environment placing input `x` at index `0` and witness `y` at
index `1`, with empty words at all higher indices. -/
def pairStrEnv (x y : Word) : Nat → Word
  | 0 => x
  | 1 => y
  | _ => []

/-- Zero numeric variable environment `fun _ => 0`. -/
def zeroNumEnv : Nat → Nat := fun _ => 0

/-- Evaluating `pairStrEnv` at index `0` returns the input `x`. -/
@[simp]
theorem pairStrEnv_zero (x y : Word) : pairStrEnv x y 0 = x := rfl

/-- Evaluating `pairStrEnv` at index `1` returns the witness `y`. -/
@[simp]
theorem pairStrEnv_one (x y : Word) : pairStrEnv x y 1 = y := rfl

/-- Evaluating `pairStrEnv` at any index `n + 2` returns `[]`. -/
@[simp]
theorem pairStrEnv_succ_succ (x y : Word) (n : Nat) :
    pairStrEnv x y (n + 2) = [] := rfl

/-- Maximum string variable index referenced by a `SigmaB0StrDef` (`lenTerm` or
`bitForm`), matching `numTermMaxStrVar` and `sigmaB0MaxStrVar`. -/
def strDefMaxStrVar (F : SigmaB0StrDef) : Nat :=
  max (numTermMaxStrVar F.lenTerm) (sigmaB0MaxStrVar F.bitForm)

/-- Monotonicity of `NumTerm.evalLen` in the string-length assignment. -/
theorem numTerm_evalLen_mono_str (ρ : Nat → Nat) (L₁ L₂ : Nat → Nat)
    (hL : ∀ v, L₁ v ≤ L₂ v) :
    ∀ t : NumTerm, t.evalLen ρ L₁ ≤ t.evalLen ρ L₂
  | .var _ | .zero | .one => Nat.le_refl _
  | .len v => hL v
  | .add t₁ t₂ =>
      Nat.add_le_add (numTerm_evalLen_mono_str ρ L₁ L₂ hL t₁)
        (numTerm_evalLen_mono_str ρ L₁ L₂ hL t₂)
  | .mul t₁ t₂ =>
      Nat.mul_le_mul (numTerm_evalLen_mono_str ρ L₁ L₂ hL t₁)
        (numTerm_evalLen_mono_str ρ L₁ L₂ hL t₂)

/-- Monotonicity of `NumTerm.eval` in string lengths. -/
theorem numTerm_eval_mono_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word)
    (hL : ∀ v, (σ₁ v).length ≤ (σ₂ v).length) (t : NumTerm) :
    t.eval ρ σ₁ ≤ t.eval ρ σ₂ :=
  numTerm_evalLen_mono_str ρ _ _ hL t

/-- String-environment congruence for `NumTerm.eval` on variables up to `numTermMaxStrVar t`. -/
theorem numTerm_eval_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (t : NumTerm)
    (h : ∀ v ≤ numTermMaxStrVar t, σ₁ v = σ₂ v) : t.eval ρ σ₁ = t.eval ρ σ₂ := by
  induction t with
  | var _ | zero | one => rfl
  | len v => simp only [numTermMaxStrVar] at h; simp only [NumTerm.eval, NumTerm.evalLen, h v (Nat.le_refl v)]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ =>
      simp only [numTermMaxStrVar] at h
      have h₁ := ih₁ fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))
      have h₂ := ih₂ fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _))
      simp only [NumTerm.eval, NumTerm.evalLen] at h₁ h₂ ⊢; rw [h₁, h₂]

/-- String-environment congruence for `satSigmaB0` on variables up to `sigmaB0MaxStrVar φ`. -/
theorem satSigmaB0_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (φ : SigmaB0Form)
    (h : ∀ v ≤ sigmaB0MaxStrVar φ, σ₁ v = σ₂ v) : satSigmaB0 ρ σ₁ φ = satSigmaB0 ρ σ₂ φ := by
  induction φ generalizing ρ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      simp only [sigmaB0MaxStrVar] at h
      simp only [satSigmaB0,
        numTerm_eval_congr_str ρ σ₁ σ₂ t₁ (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        numTerm_eval_congr_str ρ σ₁ σ₂ t₂ (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | mem t v =>
      simp only [sigmaB0MaxStrVar] at h
      simp only [satSigmaB0,
        numTerm_eval_congr_str ρ σ₁ σ₂ t (fun u hu => h u (Nat.le_trans hu (Nat.le_max_left _ _))),
        h v (Nat.le_max_right _ _)]
  | const _ => rfl
  | neg φ ih => simp only [sigmaB0MaxStrVar] at h; simp only [satSigmaB0, ih ρ h]
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
      simp only [sigmaB0MaxStrVar] at h
      simp only [satSigmaB0, ih₁ ρ (fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))),
        ih₂ ρ (fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _)))]
  | bAll _ bd φ ih | bEx _ bd φ ih =>
      simp only [sigmaB0MaxStrVar] at h
      simp only [satSigmaB0,
        numTerm_eval_congr_str ρ σ₁ σ₂ bd (fun u hu => h u (Nat.le_trans hu (Nat.le_max_left _ _)))]
      congr 1; funext k; exact ih _ fun u hu => h u (Nat.le_trans hu (Nat.le_max_right _ _))

/-- String-environment congruence for `SigmaB0StrDef.eval` on variables up to `strDefMaxStrVar F`. -/
theorem strDef_eval_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (F : SigmaB0StrDef)
    (h : ∀ v ≤ strDefMaxStrVar F, σ₁ v = σ₂ v) :
    F.eval ρ σ₁ = F.eval ρ σ₂ := by
  have hlen : F.lenTerm.eval ρ σ₁ = F.lenTerm.eval ρ σ₂ :=
    numTerm_eval_congr_str ρ σ₁ σ₂ F.lenTerm fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))
  simp only [SigmaB0StrDef.eval, hlen]
  refine List.map_congr_left fun k _ => ?_
  exact satSigmaB0_congr_str _ σ₁ σ₂ F.bitForm fun v hv => h v (Nat.le_trans hv (Nat.le_max_right _ _))

/-- Updating `σ` at index `i > strDefMaxStrVar F` preserves `SigmaB0StrDef.eval`. -/
theorem strDef_eval_update_gt (ρ : Nat → Nat) (σ : Nat → Word) (F : SigmaB0StrDef)
    (i : Nat) (w : Word) (hi : strDefMaxStrVar F < i) :
    F.eval ρ (updateEnv σ i w) = F.eval ρ σ :=
  strDef_eval_congr_str ρ _ σ F fun v hv => by
    simp [updateEnv, show v ≠ i by omega]

/-- `numTermMaxStrVar` is invariant under `NumTerm.mapVar`. -/
@[simp]
theorem numTermMaxStrVar_mapVar (t : NumTerm) (ren : Nat → Nat) :
    numTermMaxStrVar (t.mapVar ren) = numTermMaxStrVar t := by
  induction t with
  | var _ | zero | one | len _ => rfl
  | add t₁ t₂ ih₁ ih₂ => simp [NumTerm.mapVar, numTermMaxStrVar, ih₁, ih₂]
  | mul t₁ t₂ ih₁ ih₂ => simp [NumTerm.mapVar, numTermMaxStrVar, ih₁, ih₂]

/-- `sigmaB0MaxStrVar` is invariant under `SigmaB0Form.freshen`. -/
@[simp]
theorem sigmaB0MaxStrVar_freshen (φ : SigmaB0Form) (ren : Nat → Nat) (next : Nat) :
    sigmaB0MaxStrVar (φ.freshen ren next).1 = sigmaB0MaxStrVar φ := by
  induction φ generalizing ren next with
  | eq _ _ | le _ _ | lt _ _ | mem _ _ | const _ => simp [SigmaB0Form.freshen, sigmaB0MaxStrVar]
  | neg φ ih => exact ih ren next
  | and φ ψ ih₁ ih₂ | or φ ψ ih₁ ih₂ =>
      simp only [SigmaB0Form.freshen, sigmaB0MaxStrVar]; rw [ih₁ ren next, ih₂ ren (φ.freshen ren next).2]
  | bAll x b φ ih | bEx x b φ ih =>
      simp only [SigmaB0Form.freshen, sigmaB0MaxStrVar, numTermMaxStrVar_mapVar]
      rw [ih (updateEnv ren x next) (next + 1)]

/-- `numTermMaxStrVar` bound on `NumTerm.substNum t x s`. -/
theorem numTermMaxStrVar_substNum (t : NumTerm) (x : Nat) (s : NumTerm) :
    numTermMaxStrVar (t.substNum x s) ≤ max (numTermMaxStrVar t) (numTermMaxStrVar s) := by
  induction t with
  | var y =>
      by_cases h : y = x
      · subst h; simp [NumTerm.substNum]
      · simp [NumTerm.substNum, h, numTermMaxStrVar]
  | zero | one | len _ => simp [NumTerm.substNum, numTermMaxStrVar]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ => simp only [NumTerm.substNum, numTermMaxStrVar] at *; omega

/-- `sigmaB0MaxStrVar` bound on `SigmaB0Form.substNumRaw x s φ`. -/
theorem sigmaB0MaxStrVar_substNumRaw (φ : SigmaB0Form) (x : Nat) (s : NumTerm) :
    sigmaB0MaxStrVar (φ.substNumRaw x s) ≤ max (sigmaB0MaxStrVar φ) (numTermMaxStrVar s) := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      simp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]
      have h₁ := numTermMaxStrVar_substNum t₁ x s; have h₂ := numTermMaxStrVar_substNum t₂ x s; omega
  | mem t _ => simp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]; have := numTermMaxStrVar_substNum t x s; omega
  | const _ => simp [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]
  | neg _ ih => simpa [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar] using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar] at *; omega
  | bAll y b _ ih | bEx y b _ ih =>
      simp only [SigmaB0Form.substNumRaw, sigmaB0MaxStrVar]
      have := numTermMaxStrVar_substNum b x s; by_cases hy : y = x <;> simp [hy] <;> omega

/-- `sigmaB0MaxStrVar` bound on `SigmaB0Form.substNum x s φ`. -/
theorem sigmaB0MaxStrVar_substNum (φ : SigmaB0Form) (x : Nat) (s : NumTerm) :
    sigmaB0MaxStrVar (φ.substNum x s) ≤ max (sigmaB0MaxStrVar φ) (numTermMaxStrVar s) := by
  dsimp only [SigmaB0Form.substNum]
  simpa [sigmaB0MaxStrVar_freshen] using
    sigmaB0MaxStrVar_substNumRaw (φ.freshen id (max φ.maxVar s.maxVar + 1)).1 x s

/-- `numTermMaxStrVar` bound on `NumTerm.substStrLen t Y lenT`. -/
theorem numTermMaxStrVar_substStrLen (t : NumTerm) (Y : Nat) (lenT : NumTerm) :
    numTermMaxStrVar (t.substStrLen Y lenT) ≤ max (numTermMaxStrVar t) (numTermMaxStrVar lenT) := by
  induction t with
  | var _ | zero | one => simp [NumTerm.substStrLen, numTermMaxStrVar]
  | len Z =>
      by_cases h : Z = Y
      · subst h; simp [NumTerm.substStrLen]
      · simp [NumTerm.substStrLen, h, numTermMaxStrVar]
  | add t₁ t₂ ih₁ ih₂ | mul t₁ t₂ ih₁ ih₂ => simp only [NumTerm.substStrLen, numTermMaxStrVar] at *; omega

/-- `sigmaB0MaxStrVar` bound on `SigmaB0Form.substStrRaw Y F φ`. -/
theorem sigmaB0MaxStrVar_substStrRaw (φ : SigmaB0Form) (Y : Nat) (F : SigmaB0StrDef) :
    sigmaB0MaxStrVar (φ.substStrRaw Y F) ≤ max (sigmaB0MaxStrVar φ) (strDefMaxStrVar F) := by
  induction φ with
  | eq t₁ t₂ | le t₁ t₂ | lt t₁ t₂ =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar, strDefMaxStrVar]
      have := numTermMaxStrVar_substStrLen t₁ Y F.lenTerm
      have := numTermMaxStrVar_substStrLen t₂ Y F.lenTerm; omega
  | mem t Z =>
      simp only [SigmaB0Form.substStrRaw]
      have := numTermMaxStrVar_substStrLen t Y F.lenTerm
      have := sigmaB0MaxStrVar_substNum F.bitForm F.bitVar (t.substStrLen Y F.lenTerm)
      by_cases hZ : Z = Y
      · subst hZ; simp only [ite_true, sigmaB0MaxStrVar, strDefMaxStrVar] at *; omega
      · simp only [hZ, ite_false, sigmaB0MaxStrVar, strDefMaxStrVar] at *; omega
  | const _ => simp [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar]
  | neg _ ih => simpa [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] using ih
  | and _ _ ih₁ ih₂ | or _ _ ih₁ ih₂ => simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar] at *; omega
  | bAll _ bd _ ih | bEx _ bd _ ih =>
      simp only [SigmaB0Form.substStrRaw, sigmaB0MaxStrVar, strDefMaxStrVar] at *
      have := numTermMaxStrVar_substStrLen bd Y F.lenTerm; omega

/-- `sigmaB0MaxStrVar` bound on `SigmaB0Form.substStr Y G φ`. -/
theorem sigmaB0MaxStrVar_substStr (φ : SigmaB0Form) (Y : Nat) (G : SigmaB0StrDef) :
    sigmaB0MaxStrVar (φ.substStr Y G) ≤
      max (sigmaB0MaxStrVar φ) (strDefMaxStrVar G) := by
  dsimp only [SigmaB0Form.substStr]
  have h := sigmaB0MaxStrVar_substStrRaw (φ.freshen id (max φ.maxVar G.maxVar + 1)).1 Y G
  simpa [sigmaB0MaxStrVar_freshen] using h

/-- `strDefMaxStrVar` bound on `SigmaB0StrDef.substStr F Y G`. -/
theorem strDefMaxStrVar_substStr (F : SigmaB0StrDef) (Y : Nat) (G : SigmaB0StrDef) :
    strDefMaxStrVar (F.substStr Y G) ≤
      max (strDefMaxStrVar F) (strDefMaxStrVar G) := by
  simp only [SigmaB0StrDef.substStr, strDefMaxStrVar]
  have hlen := numTermMaxStrVar_substStrLen F.lenTerm Y G.lenTerm
  have hsub := sigmaB0MaxStrVar_substStr (F.bitForm.substNum F.bitVar (.var (max G.maxVar F.maxVar + 1))) Y G
  have hnum := sigmaB0MaxStrVar_substNum F.bitForm F.bitVar (.var (max G.maxVar F.maxVar + 1))
  simp only [numTermMaxStrVar] at hnum
  have hstrG : strDefMaxStrVar G = max (numTermMaxStrVar G.lenTerm) (sigmaB0MaxStrVar G.bitForm) := rfl
  omega

/-- Smallest `k ∈ [cur, cur + rem)` satisfying `f k = true`, returning `cur + rem`
when no smaller index satisfies `f`. -/
def firstSatFrom (f : Nat → Bool) (cur : Nat) : Nat → Nat
  | 0 => cur
  | rem + 1 => if f cur then cur else firstSatFrom f (cur + 1) rem

/-- Range bounds on `firstSatFrom`. -/
theorem firstSatFrom_bounds (f : Nat → Bool) (cur : Nat) :
    ∀ rem : Nat, cur ≤ firstSatFrom f cur rem ∧ firstSatFrom f cur rem ≤ cur + rem
  | 0 => ⟨Nat.le_refl _, Nat.le_refl _⟩
  | rem + 1 => by
      dsimp only [firstSatFrom]
      by_cases h : f cur = true
      · simp [h]
      · have ih := firstSatFrom_bounds f (cur + 1) rem
        simp [h]; omega

/-- Truncation lemma for `firstSatFrom`: if `f'` agrees with `f` below `M₁`, hits `true`
at `M₁`, and `M₁ ≤ M₂`, then `firstSatFrom f' cur M₂` stops by `M₁` and equals
`firstSatFrom f cur M₁`. -/
theorem firstSatFrom_trunc (f f' : Nat → Bool) (cur : Nat) :
    ∀ (r₁ r₂ : Nat), r₁ ≤ r₂ → (∀ k, cur ≤ k → k < cur + r₁ → f' k = f k) → f' (cur + r₁) = true →
      firstSatFrom f' cur r₂ = firstSatFrom f cur r₁
  | 0, 0, _, _, _ => rfl
  | 0, _ + 1, _, _, htrue => by simp [firstSatFrom, show f' cur = true by simpa using htrue]
  | r₁ + 1, r₂ + 1, hr, heq, htrue => by
      dsimp only [firstSatFrom]; rw [heq cur (Nat.le_refl _) (by omega)]
      by_cases hfc : f cur = true
      · simp [hfc]
      · simp only [hfc, Bool.false_eq_true, ite_false]
        exact firstSatFrom_trunc f f' (cur + 1) r₁ r₂ (by omega) (fun k hk₁ hk₂ => heq k (by omega) (by omega))
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using htrue)
/-- Congruence lemma for `firstSatFrom`: equal predicates below `cur + rem` give equal outputs. -/
theorem firstSatFrom_congr (f g : Nat → Bool) (cur : Nat) :
    ∀ rem : Nat, (∀ k, cur ≤ k → k < cur + rem → f k = g k) → firstSatFrom f cur rem = firstSatFrom g cur rem
  | 0, _ => rfl
  | rem + 1, h => by
      dsimp only [firstSatFrom]; rw [h cur (Nat.le_refl _) (by omega)]
      split_ifs <;> [rfl; exact firstSatFrom_congr f g (cur + 1) rem fun k hk₁ hk₂ => h k (by omega) (by omega)]

/-- First-order `Σ^B_0` characterization of `ℓ = firstSatFrom f cur rem`. -/
theorem eq_firstSatFrom_iff (f : Nat → Bool) (cur : Nat) :
    ∀ (rem ℓ : Nat), ℓ = firstSatFrom f cur rem ↔ cur ≤ ℓ ∧ ℓ ≤ cur + rem ∧
      ((f ℓ = true ∧ ∀ k, cur ≤ k → k < ℓ → f k = false) ∨
        (ℓ = cur + rem ∧ ∀ k, cur ≤ k → k < cur + rem → f k = false))
  | 0, ℓ => by
      simp only [firstSatFrom, Nat.add_zero]
      exact ⟨fun h => h ▸ ⟨Nat.le_refl _, Nat.le_refl _, Or.inr ⟨rfl, fun _ _ _ => by omega⟩⟩,
        fun ⟨_, _, _⟩ => by omega⟩
  | rem + 1, ℓ => by
      dsimp only [firstSatFrom]; by_cases hc : f cur = true
      · simp only [hc, ite_true]
        refine ⟨fun h => by subst h; exact ⟨Nat.le_refl _, by omega, Or.inl ⟨hc, fun _ _ _ => by omega⟩⟩, ?_⟩
        rintro ⟨_, _, ⟨_, hmin⟩ | ⟨_, hnone⟩⟩
        · by_contra hne; have hf := hmin cur (Nat.le_refl _) (by omega); rw [hc] at hf; cases hf
        · have hf := hnone cur (Nat.le_refl _) (by omega); rw [hc] at hf; cases hf
      · have hcf : f cur = false := Bool.eq_false_iff.mpr hc
        simp only [hcf, Bool.false_eq_true, ite_false]; rw [eq_firstSatFrom_iff f (cur + 1) rem ℓ]
        refine ⟨?_, ?_⟩
        · rintro ⟨h₁, h₂, ⟨hf, hmin⟩ | ⟨heq, hnone⟩⟩
          · exact ⟨by omega, by omega, Or.inl ⟨hf, fun k hk₁ hk₂ =>
              if hkc : k = cur then hkc ▸ hcf else hmin k (by omega) hk₂⟩⟩
          · exact ⟨by omega, by omega, Or.inr ⟨by omega, fun k hk₁ hk₂ =>
              if hkc : k = cur then hkc ▸ hcf else hnone k (by omega) (by omega)⟩⟩
        · rintro ⟨h₁, h₂, ⟨hf, hmin⟩ | ⟨heq, hnone⟩⟩
          · have hne : ℓ ≠ cur := fun h => by subst h; rw [hf] at hcf; cases hcf
            exact ⟨by omega, by omega, Or.inl ⟨hf, fun k hk₁ hk₂ => hmin k (by omega) hk₂⟩⟩
          · exact ⟨by omega, by omega, Or.inr ⟨by omega, fun k hk₁ hk₂ => hnone k (by omega) (by omega)⟩⟩

/-- General `Σ^B_0`-definable `AC⁰` string function (`FAC⁰`): output length is the
smallest `ℓ ≤ maxLen` satisfying `lenForm` (defaulting to `maxLen` if none), and
bit `i < ℓ` is evaluated by `bitForm`. Strictly generalizes `SigmaB0StrDef`. -/
structure AC0StrFn where
  maxLen : NumTerm
  lenVar : Nat
  lenForm : SigmaB0Form
  bitVar : Nat
  bitForm : SigmaB0Form

/-- Syntactic maximum numeric variable occurring anywhere in `F : AC0StrFn`. -/
def AC0StrFn.maxVar (F : AC0StrFn) : Nat :=
  max F.maxLen.maxVar (max F.lenVar (max F.lenForm.maxVar (max F.bitVar F.bitForm.maxVar)))

/-- Maximum string variable occurring in `F : AC0StrFn`. -/
def AC0StrFn.maxStrVar (F : AC0StrFn) : Nat :=
  max (numTermMaxStrVar F.maxLen) (max (sigmaB0MaxStrVar F.lenForm) (sigmaB0MaxStrVar F.bitForm))

/-- Output length of `F : AC0StrFn` under assignment `(ρ, σ)`. -/
def AC0StrFn.evalLen (ρ : Nat → Nat) (σ : Nat → Word) (F : AC0StrFn) : Nat :=
  firstSatFrom (fun ℓ => satSigmaB0 (updateEnv ρ F.lenVar ℓ) σ F.lenForm) 0 (F.maxLen.eval ρ σ)

/-- Exact length bound `F.evalLen ρ σ ≤ F.maxLen.eval ρ σ`. -/
theorem AC0StrFn.evalLen_le (ρ : Nat → Nat) (σ : Nat → Word) (F : AC0StrFn) :
    F.evalLen ρ σ ≤ F.maxLen.eval ρ σ :=
  by simpa [AC0StrFn.evalLen] using
    (firstSatFrom_bounds (fun ℓ => satSigmaB0 (updateEnv ρ F.lenVar ℓ) σ F.lenForm)
      0 (F.maxLen.eval ρ σ)).2

/-- Semantic evaluation of `F : AC0StrFn` to a concrete `Word`. -/
def AC0StrFn.eval (ρ : Nat → Nat) (σ : Nat → Word) (F : AC0StrFn) : Word :=
  (List.range (F.evalLen ρ σ)).map fun i => satSigmaB0 (updateEnv ρ F.bitVar i) σ F.bitForm

/-- Exact length of `(F.eval ρ σ)` as `F.evalLen ρ σ`. -/
@[simp]
theorem AC0StrFn.eval_length (ρ : Nat → Nat) (σ : Nat → Word) (F : AC0StrFn) :
    (F.eval ρ σ).length = F.evalLen ρ σ := by
  simp [AC0StrFn.eval]

/-- Numeric-environment congruence for `NumTerm.evalLen` up to `t.maxVar`. -/
theorem numTerm_evalLen_congr_num (ρ₁ ρ₂ L : Nat → Nat) (t : NumTerm)
    (h : ∀ x ≤ t.maxVar, ρ₁ x = ρ₂ x) :
    t.evalLen ρ₁ L = t.evalLen ρ₂ L := by
  induction t with
  | var x => exact h x (Nat.le_refl _)
  | zero | one | len _ => rfl
  | add t₁ t₂ ih₁ ih₂ =>
      simp only [NumTerm.maxVar] at h
      simp only [NumTerm.evalLen]
      rw [ih₁ fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        ih₂ fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]
  | mul t₁ t₂ ih₁ ih₂ =>
      simp only [NumTerm.maxVar] at h
      simp only [NumTerm.evalLen]
      rw [ih₁ fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _)),
        ih₂ fun x hx => h x (Nat.le_trans hx (Nat.le_max_right _ _))]

/-- Numeric-environment congruence for `AC0StrFn.eval` when `ρ₁` and `ρ₂` agree up to
`F.maxVar`. -/
theorem AC0StrFn.eval_congr_num (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) (F : AC0StrFn)
    (h : ∀ x ≤ F.maxVar, ρ₁ x = ρ₂ x) : F.eval ρ₁ σ = F.eval ρ₂ σ := by
  have hm : F.maxLen.eval ρ₁ σ = F.maxLen.eval ρ₂ σ :=
    numTerm_evalLen_congr_num ρ₁ ρ₂ _ F.maxLen fun x hx => h x (Nat.le_trans hx (Nat.le_max_left _ _))
  have hl : F.evalLen ρ₁ σ = F.evalLen ρ₂ σ := by
    simp only [AC0StrFn.evalLen, hm]; congr 1; funext ℓ
    refine satSigmaB0_congr_env σ F.lenForm _ _ fun x hx => ?_
    by_cases hxv : x = F.lenVar <;> simp [updateEnv, hxv]
    exact h x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_left _ _)
      (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))))
  simp only [AC0StrFn.eval, hl]; refine List.map_congr_left fun i _ => ?_
  refine satSigmaB0_congr_env σ F.bitForm _ _ fun x hx => ?_
  by_cases hxv : x = F.bitVar <;> simp [updateEnv, hxv]
  exact h x (Nat.le_trans hx (Nat.le_trans (Nat.le_max_right _ _)
    (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))))

/-- String-environment congruence for `AC0StrFn.eval` on variables up to `F.maxStrVar`. -/
theorem AC0StrFn.eval_congr_str (ρ : Nat → Nat) (σ₁ σ₂ : Nat → Word) (F : AC0StrFn)
    (h : ∀ v ≤ F.maxStrVar, σ₁ v = σ₂ v) : F.eval ρ σ₁ = F.eval ρ σ₂ := by
  have hm : F.maxLen.eval ρ σ₁ = F.maxLen.eval ρ σ₂ :=
    numTerm_eval_congr_str ρ σ₁ σ₂ F.maxLen fun v hv => h v (Nat.le_trans hv (Nat.le_max_left _ _))
  have hl : F.evalLen ρ σ₁ = F.evalLen ρ σ₂ := by
    simp only [AC0StrFn.evalLen, hm]; congr 1; funext ℓ
    exact satSigmaB0_congr_str _ σ₁ σ₂ F.lenForm fun v hv =>
      h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)))
  simp only [AC0StrFn.eval, hl]
  exact List.map_congr_left fun i _ => satSigmaB0_congr_str _ σ₁ σ₂ F.bitForm fun v hv =>
    h v (Nat.le_trans hv (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

/-- Embeds a fixed-length `SigmaB0StrDef` into `AC0StrFn`. -/
def strDefToAC0StrFn (F : SigmaB0StrDef) : AC0StrFn :=
  let lv := max F.lenTerm.maxVar F.maxVar + 1
  { maxLen := F.lenTerm, lenVar := lv, lenForm := .eq (.var lv) F.lenTerm, bitVar := F.bitVar, bitForm := F.bitForm }

/-- Semantic evaluation of `strDefToAC0StrFn F` agrees with `SigmaB0StrDef.eval`. -/
@[simp]
theorem strDefToAC0StrFn_eval (ρ : Nat → Nat) (σ : Nat → Word) (F : SigmaB0StrDef) :
    (strDefToAC0StrFn F).eval ρ σ = F.eval ρ σ := by
  have hspec : ∀ k, satSigmaB0 (updateEnv ρ (strDefToAC0StrFn F).lenVar k) σ
      (.eq (.var (strDefToAC0StrFn F).lenVar) F.lenTerm) = decide (k = F.lenTerm.eval ρ σ) := fun k => by
    have hev := evalLen_update_above F.lenTerm ρ (fun X => (σ X).length)
      (strDefToAC0StrFn F).lenVar k (by simp [strDefToAC0StrFn])
    have hvar : (NumTerm.var (strDefToAC0StrFn F).lenVar).eval
        (updateEnv ρ (strDefToAC0StrFn F).lenVar k) σ = k := by simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    change decide ((NumTerm.var (strDefToAC0StrFn F).lenVar).eval
        (updateEnv ρ (strDefToAC0StrFn F).lenVar k) σ =
      F.lenTerm.evalLen (updateEnv ρ (strDefToAC0StrFn F).lenVar k) (fun X => (σ X).length)) = _
    rw [hvar, hev]; rfl
  have hlen : (strDefToAC0StrFn F).evalLen ρ σ = F.lenTerm.eval ρ σ := by
    symm; rw [AC0StrFn.evalLen, eq_firstSatFrom_iff]
    refine ⟨Nat.zero_le _, by simp [strDefToAC0StrFn], Or.inl ⟨(hspec _).trans (decide_eq_true rfl),
      fun k _ hk => (hspec k).trans (decide_eq_false (Nat.ne_of_lt hk))⟩⟩
  dsimp only [AC0StrFn.eval, SigmaB0StrDef.eval]; rw [hlen]; rfl

/-- Maximum string variable of `strDefToAC0StrFn F` matches `strDefMaxStrVar F`. -/
@[simp]
theorem strDefToAC0StrFn_maxStrVar (F : SigmaB0StrDef) :
    (strDefToAC0StrFn F).maxStrVar = strDefMaxStrVar F := by
  simp [strDefToAC0StrFn, AC0StrFn.maxStrVar, strDefMaxStrVar, sigmaB0MaxStrVar,
    numTermMaxStrVar]

/-- A `Σ^B_0` formula asserting `v = G.evalLen ρ σ` (using fresh bound var `kVar`). -/
def AC0StrFn.chosenLenForm (G : AC0StrFn) (v kVar : Nat) : SigmaB0Form :=
  let lenAtV := G.lenForm.substNum G.lenVar (.var v)
  let lenAtK := G.lenForm.substNum G.lenVar (.var kVar)
  .and (.le (.var v) G.maxLen)
    (.or (.and lenAtV (.bAll kVar (.var v) (.neg lenAtK)))
      (.and (.eq (.var v) G.maxLen) (.bAll kVar G.maxLen (.neg lenAtK))))

/-- Maximum string variable of `G.chosenLenForm` is bounded by `G.maxStrVar`. -/
@[simp]
theorem AC0StrFn.maxStrVar_chosenLenForm (G : AC0StrFn) (v kVar : Nat) :
    sigmaB0MaxStrVar (G.chosenLenForm v kVar) ≤ G.maxStrVar := by
  simp only [AC0StrFn.chosenLenForm, sigmaB0MaxStrVar, numTermMaxStrVar, AC0StrFn.maxStrVar]
  have hv := sigmaB0MaxStrVar_substNum G.lenForm G.lenVar (.var v)
  have hk := sigmaB0MaxStrVar_substNum G.lenForm G.lenVar (.var kVar)
  simp only [numTermMaxStrVar] at hv hk
  omega

/-- Correctness of `AC0StrFn.chosenLenForm` when `v` and `kVar` are fresh above `G.maxVar`. -/
theorem AC0StrFn.sat_chosenLenForm (G : AC0StrFn) (v kVar : Nat)
    (_hv : G.maxVar < v) (hk1 : G.maxVar < kVar) (_hk2 : v ≠ kVar)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (G.chosenLenForm v kVar) = true ↔ ρ v = G.evalLen ρ σ := by
  have hsat_v : satSigmaB0 ρ σ (G.lenForm.substNum G.lenVar (.var v)) =
      satSigmaB0 (updateEnv ρ G.lenVar (ρ v)) σ G.lenForm := by
    rw [satSigmaB0_substNum G.lenVar (.var v) G.lenForm]; rfl
  have hsat_k : ∀ k, satSigmaB0 (updateEnv ρ kVar k) σ (G.lenForm.substNum G.lenVar (.var kVar)) =
      satSigmaB0 (updateEnv ρ G.lenVar k) σ G.lenForm := fun k => by
    rw [satSigmaB0_substNum G.lenVar (.var kVar) G.lenForm]
    refine satSigmaB0_congr_env σ G.lenForm _ _ fun x hx => ?_
    have hf_lt_k : G.lenForm.maxVar < kVar := by dsimp [AC0StrFn.maxVar] at hk1; omega
    by_cases hxg : x = G.lenVar
    · subst hxg; simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    · simp [updateEnv, hxg, show x ≠ kVar by omega]
  dsimp only [AC0StrFn.chosenLenForm]; rw [AC0StrFn.evalLen, eq_firstSatFrom_iff]
  simp only [satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, Bool.not_eq_true']
  have hev_v : (NumTerm.var v).eval ρ σ = ρ v := rfl
  have hball : ∀ B, (∀ x < B, satSigmaB0 (updateEnv ρ kVar x) σ (G.lenForm.substNum G.lenVar (.var kVar)) = false) ↔
      (∀ k, 0 ≤ k → k < B → satSigmaB0 (updateEnv ρ G.lenVar k) σ G.lenForm = false) := fun B =>
    ⟨fun h k _ hk => (hsat_k k).symm.trans (h k hk), fun h k hk => (hsat_k k).trans (h k (Nat.zero_le k) hk)⟩
  simp only [hev_v, hsat_v, hball, Nat.zero_le, true_and, Nat.zero_add]

/-- Substitute an `AC0StrFn` `G` for string variable `Y` inside a `SigmaB0Form` `φ`. -/
def substStrFnForm (Y : Nat) (G : AC0StrFn) (φ : SigmaB0Form) : SigmaB0Form :=
  let v := max φ.maxVar G.maxVar + 1
  let kVar := v + 1
  let Gv : SigmaB0StrDef := { lenTerm := .var v, bitVar := G.bitVar, bitForm := G.bitForm }
  .bEx v (.add G.maxLen .one) (.and (G.chosenLenForm v kVar) (φ.substStr Y Gv))

/-- Bound on `sigmaB0MaxStrVar` for `substStrFnForm`. -/
theorem sigmaB0MaxStrVar_substStrFnForm (Y : Nat) (G : AC0StrFn) (φ : SigmaB0Form) :
    sigmaB0MaxStrVar (substStrFnForm Y G φ) ≤ max (sigmaB0MaxStrVar φ) G.maxStrVar := by
  dsimp only [substStrFnForm, sigmaB0MaxStrVar, numTermMaxStrVar]
  set v := max φ.maxVar G.maxVar + 1; set kVar := v + 1
  set Gv : SigmaB0StrDef := { lenTerm := .var v, bitVar := G.bitVar, bitForm := G.bitForm }
  have hc := G.maxStrVar_chosenLenForm v kVar
  have hs := sigmaB0MaxStrVar_substStr φ Y Gv
  have hgv : strDefMaxStrVar Gv ≤ G.maxStrVar := by
    simp only [strDefMaxStrVar, Gv, numTermMaxStrVar, AC0StrFn.maxStrVar]
    exact Nat.max_le.mpr ⟨Nat.zero_le _, Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩
  refine Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _), Nat.zero_le _⟩,
    Nat.max_le.mpr ⟨Nat.le_trans hc (Nat.le_max_right _ _),
      Nat.le_trans hs (Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hgv (Nat.le_max_right _ _)⟩)⟩⟩

/-- Exact semantic substitution theorem for `substStrFnForm`. -/
theorem satSigmaB0_substStrFnForm (Y : Nat) (G : AC0StrFn) (φ : SigmaB0Form) (ρ : Nat → Nat) (σ : Nat → Word) :
    satSigmaB0 ρ σ (substStrFnForm Y G φ) = satSigmaB0 ρ (updateEnv σ Y (G.eval ρ σ)) φ := by
  dsimp only [substStrFnForm]; set v := max φ.maxVar G.maxVar + 1; set kVar := v + 1
  set Gv : SigmaB0StrDef := { lenTerm := .var v, bitVar := G.bitVar, bitForm := G.bitForm }
  have hGv : G.maxVar < v := by dsimp [v]; omega
  have hGk : G.maxVar < kVar := by dsimp [kVar, v]; omega
  have hev_v : ∀ val, G.evalLen (updateEnv ρ v val) σ = G.evalLen ρ σ := fun val => by
    have hm : G.maxLen.eval (updateEnv ρ v val) σ = G.maxLen.eval ρ σ :=
      evalLen_update_above G.maxLen ρ _ v val (by dsimp [AC0StrFn.maxVar] at hGv; omega)
    dsimp only [AC0StrFn.evalLen]; rw [hm]; congr 1; funext ℓ
    refine satSigmaB0_congr_env σ G.lenForm _ _ fun x _ => ?_
    have hxv : x ≠ v := by dsimp [AC0StrFn.maxVar] at hGv; omega
    by_cases hxg : x = G.lenVar <;> simp [updateEnv, hxg, hxv]
  have hGv_eval : Gv.eval (updateEnv ρ v (G.evalLen ρ σ)) σ = G.eval ρ σ := by
    simp only [SigmaB0StrDef.eval, Gv, AC0StrFn.eval, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
    refine List.map_congr_left fun i _ => satSigmaB0_congr_env σ G.bitForm _ _ fun x _ => ?_
    have hxv : x ≠ v := by dsimp [AC0StrFn.maxVar] at hGv; omega
    by_cases hxb : x = G.bitVar <;> simp [updateEnv, hxb, hxv]
  have hφ_drop : satSigmaB0 (updateEnv ρ v (G.evalLen ρ σ)) (updateEnv σ Y (G.eval ρ σ)) φ =
      satSigmaB0 ρ (updateEnv σ Y (G.eval ρ σ)) φ :=
    satSigmaB0_congr_env _ φ _ _ fun x hx => by simp [updateEnv, show x ≠ v by dsimp [v] at *; omega]
  apply Bool.eq_iff_iff.mpr
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, NumTerm.eval, NumTerm.evalLen]
  refine ⟨fun ⟨ℓ, _, hc, hsub⟩ => by
      rw [G.sat_chosenLenForm v kVar hGv hGk (by dsimp [kVar]; omega), hev_v ℓ, updateEnv_same] at hc
      subst hc; rwa [satSigmaB0_substStr, hGv_eval, hφ_drop] at hsub,
    fun hsat => ⟨G.evalLen ρ σ, Nat.lt_succ_of_le (G.evalLen_le ρ σ),
      by rw [G.sat_chosenLenForm v kVar hGv hGk (by dsimp [kVar]; omega), hev_v]; simp [updateEnv],
      by rw [satSigmaB0_substStr, hGv_eval, hφ_drop]; exact hsat⟩⟩

/-- Compositional substitution of `AC0StrFn` `G` for string variable `Y` inside `F`,
clamping candidate length search at `F.maxLen` so the `G.maxLen` over-approximation
cannot alter `firstSatFrom`. -/
def AC0StrFn.substStr (F : AC0StrFn) (Y : Nat) (G : AC0StrFn) : AC0StrFn :=
  let lv := max G.maxVar F.maxVar + 1
  let bv := lv + 1
  let capLen : SigmaB0Form := .or (.eq (.var lv) F.maxLen) (F.lenForm.substNum F.lenVar (.var lv))
  { maxLen := F.maxLen.substStrLen Y G.maxLen
    lenVar := lv
    lenForm := substStrFnForm Y G capLen
    bitVar := bv
    bitForm := substStrFnForm Y G (F.bitForm.substNum F.bitVar (.var bv)) }

/-- Bound on `maxStrVar` for `AC0StrFn.substStr`. -/
theorem AC0StrFn.maxStrVar_substStr (F : AC0StrFn) (Y : Nat) (G : AC0StrFn) :
    (F.substStr Y G).maxStrVar ≤ max F.maxStrVar G.maxStrVar := by
  dsimp only [AC0StrFn.substStr, AC0StrFn.maxStrVar]
  have hm := numTermMaxStrVar_substStrLen F.maxLen Y G.maxLen
  set lv := max G.maxVar F.maxVar + 1
  set bv := lv + 1
  have hcap := sigmaB0MaxStrVar_substStrFnForm Y G
    (.or (.eq (.var lv) F.maxLen) (F.lenForm.substNum F.lenVar (.var lv)))
  have hlnum := sigmaB0MaxStrVar_substNum F.lenForm F.lenVar (.var lv)
  have hb := sigmaB0MaxStrVar_substStrFnForm Y G (F.bitForm.substNum F.bitVar (.var bv))
  have hbnum := sigmaB0MaxStrVar_substNum F.bitForm F.bitVar (.var bv)
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar] at hcap hlnum hbnum
  have hG : G.maxStrVar = max (numTermMaxStrVar G.maxLen)
      (max (sigmaB0MaxStrVar G.lenForm) (sigmaB0MaxStrVar G.bitForm)) := rfl
  omega

/-- Semantic evaluation of `AC0StrFn.substStr`: evaluating `F.substStr Y G` at `(ρ, σ)`
equals evaluating `F` at `(ρ, updateEnv σ Y (G.eval ρ σ))`. -/
theorem AC0StrFn.eval_substStr (F : AC0StrFn) (Y : Nat) (G : AC0StrFn) (ρ : Nat → Nat) (σ : Nat → Word) :
    (F.substStr Y G).eval ρ σ = F.eval ρ (updateEnv σ Y (G.eval ρ σ)) := by
  dsimp only [AC0StrFn.substStr]; set lv := max G.maxVar F.maxVar + 1; set bv := lv + 1
  have hGlv : G.maxVar < lv := by dsimp [lv]; omega
  have hGbv : G.maxVar < bv := by dsimp [bv, lv]; omega
  have hFlv : F.maxVar < lv := by dsimp [lv]; omega
  have hFbv : F.maxVar < bv := by dsimp [bv, lv]; omega
  have hG_eval_lv : ∀ ℓ, G.eval (updateEnv ρ lv ℓ) σ = G.eval ρ σ := fun ℓ =>
    G.eval_congr_num _ ρ σ fun x _ => by simp [updateEnv, show x ≠ lv by omega]
  have hG_eval_bv : ∀ i, G.eval (updateEnv ρ bv i) σ = G.eval ρ σ := fun i =>
    G.eval_congr_num _ ρ σ fun x _ => by simp [updateEnv, show x ≠ bv by omega]
  have hm_le : F.maxLen.eval ρ (updateEnv σ Y (G.eval ρ σ)) ≤ (F.maxLen.substStrLen Y G.maxLen).eval ρ σ := by
    dsimp only [NumTerm.eval]; rw [NumTerm.evalLen_substStrLen]
    refine numTerm_evalLen_mono_str ρ _ _ (fun v => ?_) F.maxLen
    by_cases hv : v = Y; · subst hv; simpa [updateEnv, NumTerm.eval] using G.evalLen_le ρ σ
    · simp [updateEnv, hv]
  have hFl_max : F.maxLen.maxVar < lv := Nat.lt_of_le_of_lt (Nat.le_max_left _ _) hFlv
  have hFl_form : F.lenForm.maxVar < lv := by dsimp only [AC0StrFn.maxVar] at hFlv; omega
  have hFb_form : F.bitForm.maxVar < bv := by dsimp only [AC0StrFn.maxVar] at hFbv; omega
  have hlen_eq : firstSatFrom (fun ℓ => satSigmaB0 (updateEnv ρ lv ℓ) σ
      (substStrFnForm Y G (SigmaB0Form.or (.eq (.var lv) F.maxLen) (F.lenForm.substNum F.lenVar (.var lv)))))
      0 ((F.maxLen.substStrLen Y G.maxLen).eval ρ σ) = F.evalLen ρ (updateEnv σ Y (G.eval ρ σ)) := by
    dsimp only [AC0StrFn.evalLen]
    refine firstSatFrom_trunc _ _ 0 (F.maxLen.eval ρ (updateEnv σ Y (G.eval ρ σ))) _ hm_le ?_ ?_
    · intro k _ hk; rw [satSigmaB0_substStrFnForm, hG_eval_lv k]
      have hmaxk := evalLen_update_above F.maxLen ρ (fun X => (updateEnv σ Y (G.eval ρ σ) X).length) lv k hFl_max
      have heq_f : decide ((NumTerm.var lv).eval (updateEnv ρ lv k) (updateEnv σ Y (G.eval ρ σ)) =
          F.maxLen.eval (updateEnv ρ lv k) (updateEnv σ Y (G.eval ρ σ))) = false := by
        change decide (updateEnv ρ lv k lv = F.maxLen.evalLen (updateEnv ρ lv k) _) = false
        rw [hmaxk, updateEnv_same]; exact decide_eq_false (Nat.ne_of_lt (by simpa [NumTerm.eval] using hk))
      dsimp only [satSigmaB0]; rw [heq_f, Bool.false_or, satSigmaB0_substNum F.lenVar (.var lv) F.lenForm]
      refine satSigmaB0_congr_env (updateEnv σ Y (G.eval ρ σ)) F.lenForm _ _ fun x _ => ?_
      by_cases hxl : x = F.lenVar <;> simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hxl, show x ≠ lv by omega]
    · simp only [Nat.zero_add]; rw [satSigmaB0_substStrFnForm, hG_eval_lv]
      dsimp only [satSigmaB0]; simp only [Bool.or_eq_true, decide_eq_true_eq]; left
      change updateEnv ρ lv _ lv = F.maxLen.evalLen (updateEnv ρ lv _) _
      rw [evalLen_update_above F.maxLen ρ _ lv _ hFl_max]; simp [updateEnv, NumTerm.eval]
  simp only [AC0StrFn.eval]; show (List.range (firstSatFrom _ 0 _)).map _ = _
  rw [hlen_eq]; refine List.map_congr_left fun i _ => ?_
  rw [satSigmaB0_substStrFnForm, hG_eval_bv i, satSigmaB0_substNum F.bitVar (.var bv) F.bitForm]
  refine satSigmaB0_congr_env (updateEnv σ Y (G.eval ρ σ)) F.bitForm _ _ fun x _ => ?_
  by_cases hxb : x = F.bitVar <;> simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hxb, show x ≠ bv by omega]

/-- A second-order `AC⁰` search problem (`X ↦ {Y : |Y| ≤ witLen(X) ∧ ver(X, Y)}`).
String variable `0` denotes input `X` and string variable `1` denotes witness `Y`. -/
structure AC0SearchProblem where
  witLen : NumTerm
  witLen_str0 : numTermMaxStrVar witLen = 0
  ver : SigmaB0Form
  ver_str01 : sigmaB0MaxStrVar ver ≤ 1

/-- Semantic solution predicate for `AC0SearchProblem`. -/
def AC0SearchProblem.Sol (P : AC0SearchProblem) (x y : Word) : Bool :=
  decide (y.length ≤ P.witLen.eval zeroNumEnv (pairStrEnv x y)) &&
    satSigmaB0 zeroNumEnv (pairStrEnv x y) P.ver

/-- Semantic totality of an `AC0SearchProblem`. -/
def AC0SearchProblem.IsTotal (P : AC0SearchProblem) : Prop :=
  ∀ x : Word, ∃ y : Word, P.Sol x y = true

/-- An `AC⁰` many-one reduction `(f, g)` from `P` to `Q`:
`f(X)` depends only on string variable `0` (`X`), `g(X, Y')` depends only on
string variables `0` and `1` (`X`, `Y'`), and any valid `Q`-witness `Y'` for `f(X)`
maps back via `g(X, Y')` to a valid `P`-witness for `X`. -/
structure AC0ManyOneReduces (P Q : AC0SearchProblem) where
  instMap : AC0StrFn
  instMap_str0 : instMap.maxStrVar = 0
  witMap : AC0StrFn
  witMap_str01 : witMap.maxStrVar ≤ 1
  correct : ∀ x y' : Word,
    Q.Sol (instMap.eval zeroNumEnv (pairStrEnv x [])) y' = true →
    P.Sol x (witMap.eval zeroNumEnv (pairStrEnv x y')) = true

/-- Identity `SigmaB0StrDef` echoing string variable `k` verbatim (`idStrDef k`). -/
def idStrDef (k : Nat) : SigmaB0StrDef where
  lenTerm := .len k
  bitVar := 0
  bitForm := .mem (.var 0) k

/-- Evaluation of `idStrDef k` returns `σ k`. -/
@[simp]
theorem idStrDef_eval (ρ : Nat → Nat) (σ : Nat → Word) (k : Nat) :
    (idStrDef k).eval ρ σ = σ k := by
  simp only [SigmaB0StrDef.eval, idStrDef, NumTerm.eval, NumTerm.evalLen]
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    simp only [List.length_map, List.length_range] at hi₁
    simp only [List.getElem_map, List.getElem_range, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
      updateEnv, ite_true]
    simp [OracleCircuit.lookup, hi₁]

/-- Maximum string variable of `idStrDef k` equals `k`. -/
@[simp]
theorem strDefMaxStrVar_idStrDef (k : Nat) :
    strDefMaxStrVar (idStrDef k) = k := by
  simp [strDefMaxStrVar, idStrDef, numTermMaxStrVar, sigmaB0MaxStrVar]

/-- Identity `AC0StrFn` echoing string variable `k` verbatim (`idStrFn k`). -/
def idStrFn (k : Nat) : AC0StrFn :=
  strDefToAC0StrFn (idStrDef k)

/-- Evaluation of `idStrFn k` returns `σ k`. -/
@[simp]
theorem idStrFn_eval (ρ : Nat → Nat) (σ : Nat → Word) (k : Nat) :
    (idStrFn k).eval ρ σ = σ k := by
  simp [idStrFn]

/-- Maximum string variable of `idStrFn k` equals `k`. -/
@[simp]
theorem idStrFn_maxStrVar (k : Nat) :
    (idStrFn k).maxStrVar = k := by
  simp [idStrFn]

/-- Reflexivity of `AC⁰` many-one reductions (`P ≤_{AC⁰} P`). -/
def AC0ManyOneReduces.refl (P : AC0SearchProblem) : AC0ManyOneReduces P P where
  instMap := idStrFn 0
  instMap_str0 := by simp
  witMap := idStrFn 1
  witMap_str01 := by simp
  correct := by
    intro x y' hq
    simpa using hq

/-- Transitivity of `AC⁰` many-one reductions (`P ≤_{AC⁰} Q ≤_{AC⁰} R → P ≤_{AC⁰} R`). -/
def AC0ManyOneReduces.trans {P Q R : AC0SearchProblem}
    (red₁ : AC0ManyOneReduces P Q) (red₂ : AC0ManyOneReduces Q R) : AC0ManyOneReduces P R where
  instMap := red₂.instMap.substStr 0 red₁.instMap
  instMap_str0 := by
    have h := red₂.instMap.maxStrVar_substStr 0 red₁.instMap; rw [red₂.instMap_str0, red₁.instMap_str0] at h; omega
  witMap := red₁.witMap.substStr 1 (red₂.witMap.substStr 0 red₁.instMap)
  witMap_str01 := by
    have h₂ := red₂.witMap.maxStrVar_substStr 0 red₁.instMap
    have h₁ := red₁.witMap.maxStrVar_substStr 1 (red₂.witMap.substStr 0 red₁.instMap)
    have h₁le := red₁.witMap_str01; have h₂le := red₂.witMap_str01; have h0 := red₁.instMap_str0; omega
  correct := by
    intro x y'' hr; let fx := red₁.instMap.eval zeroNumEnv (pairStrEnv x [])
    have hinst : (red₂.instMap.substStr 0 red₁.instMap).eval zeroNumEnv (pairStrEnv x []) =
        red₂.instMap.eval zeroNumEnv (pairStrEnv fx []) := by
      rw [AC0StrFn.eval_substStr]
      refine red₂.instMap.eval_congr_str zeroNumEnv _ _ fun v hv => ?_
      have hv0 : v = 0 := by rw [red₂.instMap_str0] at hv; omega
      subst hv0; simp [updateEnv, fx]
    have hq := red₂.correct fx y'' (hinst ▸ hr)
    let y' := red₂.witMap.eval zeroNumEnv (pairStrEnv fx y'')
    have hwit₂ : (red₂.witMap.substStr 0 red₁.instMap).eval zeroNumEnv (pairStrEnv x y'') = y' := by
      rw [AC0StrFn.eval_substStr]
      refine red₂.witMap.eval_congr_str zeroNumEnv _ _ fun v hv => ?_
      have hv1 : v ≤ 1 := Nat.le_trans hv red₂.witMap_str01
      match v with
      | 0 => simp only [updateEnv, ite_true, pairStrEnv_zero]
             exact red₁.instMap.eval_congr_str zeroNumEnv _ _ fun u hu => by
               have hu0 : u = 0 := by rw [red₁.instMap_str0] at hu; omega
               subst hu0; rfl
      | 1 => simp [updateEnv]
    have hwit₁ : (red₁.witMap.substStr 1 (red₂.witMap.substStr 0 red₁.instMap)).eval zeroNumEnv
        (pairStrEnv x y'') = red₁.witMap.eval zeroNumEnv (pairStrEnv x y') := by
      rw [AC0StrFn.eval_substStr, hwit₂]
      exact red₁.witMap.eval_congr_str zeroNumEnv _ _ fun v hv => by
        have hv1 : v ≤ 1 := Nat.le_trans hv red₁.witMap_str01
        match v with | 0 | 1 => simp [updateEnv]
    rw [hwit₁]; exact red₁.correct x y' hq

/-- Bounded-depth adaptive `AC⁰` oracle query tree reducing a search problem to
oracle problem `Q`. At node depth `nextVar`, string variable `0` is input `X`
and string variables `1 .. nextVar - 1` hold prior oracle answers. -/
inductive AC0OracleTree : Nat → Nat → Type where
  | leaf {nextVar : Nat} (ans : AC0StrFn) (h_str : ans.maxStrVar < nextVar) :
      AC0OracleTree nextVar 0
  | query {nextVar d : Nat} (req : AC0StrFn) (h_str : req.maxStrVar < nextVar)
      (cont : AC0OracleTree (nextVar + 1) d) :
      AC0OracleTree nextVar (d + 1)

/-- Correctness relation for `AC0OracleTree`: under any valid oracle response
sequence extending `σ` solving `Q` at each query, the leaf produces a valid
`P`-witness. -/
def AC0OracleTree.Valid (P Q : AC0SearchProblem) :
    ∀ {nextVar d : Nat}, AC0OracleTree nextVar d → (Nat → Word) → Word → Prop
  | _, 0, .leaf ans _, σ, x =>
      P.Sol x (ans.eval zeroNumEnv σ) = true
  | nextVar, _ + 1, .query req _ cont, σ, x =>
      ∀ y' : Word, Q.Sol (req.eval zeroNumEnv σ) y' = true →
        AC0OracleTree.Valid P Q cont (updateEnv σ nextVar y') x

/-- Bounded-depth `AC⁰` decision-tree reduction (`P ≤^{d}_{AC⁰-dt} Q`). -/
structure AC0DecisionTreeReduces (P Q : AC0SearchProblem) (d : Nat) where
  tree : AC0OracleTree 1 d
  sound : ∀ x : Word, AC0OracleTree.Valid P Q tree (pairStrEnv x []) x

/-- A depth-`0` `AC⁰` oracle tree computes a `P`-witness directly in `AC⁰`
without any oracle queries. -/
def AC0DecisionTreeReduces.collapseZero {P Q : AC0SearchProblem}
    (red : AC0DecisionTreeReduces P Q 0) :
    { f : AC0StrFn // f.maxStrVar = 0 ∧
        ∀ x : Word, P.Sol x (f.eval zeroNumEnv (pairStrEnv x [])) = true } :=
  match red with
  | ⟨.leaf ans h_str, h_sound⟩ =>
      ⟨ans, Nat.lt_one_iff.mp h_str, h_sound⟩

/-- A depth-`1` `AC⁰` oracle tree collapses directly to an `AC0ManyOneReduces P Q`. -/
def AC0DecisionTreeReduces.collapseOne {P Q : AC0SearchProblem}
    (red : AC0DecisionTreeReduces P Q 1) : AC0ManyOneReduces P Q :=
  match red with
  | ⟨.query req h_req (.leaf ans h_ans), h_sound⟩ =>
      { instMap := req, instMap_str0 := Nat.lt_one_iff.mp h_req
        witMap := ans, witMap_str01 := Nat.lt_succ_iff.mp h_ans
        correct := fun x y' hq => by
          have henv : updateEnv (pairStrEnv x []) 1 y' = pairStrEnv x y' := funext fun i => by
            match i with | 0 | 1 | _ + 2 => rfl
          simpa [AC0OracleTree.Valid, henv] using h_sound x y' hq }

/-- An `AC0ManyOneReduces P Q` lifts to a depth-`1` `AC0DecisionTreeReduces P Q 1`. -/
def AC0ManyOneReduces.toDecisionTree {P Q : AC0SearchProblem}
    (red : AC0ManyOneReduces P Q) : AC0DecisionTreeReduces P Q 1 where
  tree := .query red.instMap (by have := red.instMap_str0; omega)
    (.leaf red.witMap (by have := red.witMap_str01; omega))
  sound := fun x => by
    intro y' hq
    have henv : updateEnv (pairStrEnv x []) 1 y' = pairStrEnv x y' := funext fun i => by
      match i with | 0 | 1 | _ + 2 => rfl
    simpa [AC0OracleTree.Valid, henv] using red.correct x y' hq

/-- Generic bounded-depth black-box decision tree querying an external oracle
`q : Q` with response `R` and returning `A` at depth `0`. -/
inductive BitDT (Q R A : Type) : Nat → Type where
  | leaf (val : A) : BitDT Q R A 0
  | branch {d : Nat} (q : Q) (k : R → BitDT Q R A d) : BitDT Q R A (d + 1)

/-- Evaluates a `BitDT` against an oracle `oracle : Q → R`. -/
def BitDT.eval {Q R A : Type} (oracle : Q → R) : {d : Nat} → BitDT Q R A d → A
  | 0, .leaf val => val
  | _ + 1, .branch q k => BitDT.eval oracle (k (oracle q))

/-- Maps the leaf return value of a `BitDT`. -/
def BitDT.map {Q R A B : Type} (f : A → B) : {d : Nat} → BitDT Q R A d → BitDT Q R B d
  | 0, .leaf val => .leaf (f val)
  | _ + 1, .branch q k => .branch q fun r => BitDT.map f (k r)

/-- Semantic correctness of `BitDT.map`. -/
@[simp]
theorem BitDT.eval_map {Q R A B : Type} (oracle : Q → R) (f : A → B) :
    {d : Nat} → (t : BitDT Q R A d) → (t.map f).eval oracle = f (t.eval oracle)
  | 0, .leaf _ => rfl
  | _ + 1, .branch _ k => BitDT.eval_map oracle f (k _)

/-- Sequential composition (`bind`) of bounded-depth `BitDT`s, resulting in depth
`d₂ + d₁`. -/
def BitDT.bind {Q R A B : Type} :
    {d₁ d₂ : Nat} → BitDT Q R A d₁ → (A → BitDT Q R B d₂) → BitDT Q R B (d₂ + d₁)
  | 0, _, .leaf val, k => k val
  | _ + 1, _, .branch q cont, k => .branch q fun r => BitDT.bind (cont r) k

/-- Semantic correctness of `BitDT.bind`. -/
@[simp]
theorem BitDT.eval_bind {Q R A B : Type} (oracle : Q → R) :
    {d₁ d₂ : Nat} → (t : BitDT Q R A d₁) → (k : A → BitDT Q R B d₂) →
      (t.bind k).eval oracle = (k (t.eval oracle)).eval oracle
  | 0, _, .leaf _, _ => rfl
  | _ + 1, _, .branch _ cont, k => BitDT.eval_bind oracle (cont (oracle _)) k

/-! ## Section 2: Unary Matrix Encodings, Canonical Second-Order `TFNP` Principles, and `AC⁰` Reductions -/

/-- String equality formula `σ X = σ Y` in `SigmaB0Form`. -/
def wordsEqForm (X Y iVar : Nat) : SigmaB0Form :=
  .and (.eq (.len X) (.len Y))
    (.bAll iVar (.len X) (.iff (.mem (.var iVar) X) (.mem (.var iVar) Y)))

/-- String variable bound on `wordsEqForm X Y iVar`. -/
theorem sigmaB0MaxStrVar_wordsEqForm (X Y iVar : Nat) :
    sigmaB0MaxStrVar (wordsEqForm X Y iVar) ≤ max X Y := by
  simp [wordsEqForm, sigmaB0MaxStrVar, numTermMaxStrVar, SigmaB0Form.iff, SigmaB0Form.imp]
  omega

/-- Semantic characterization of `wordsEqForm`. -/
theorem satSigmaB0_wordsEqForm (ρ : Nat → Nat) (σ : Nat → Word) (X Y iVar : Nat) :
    satSigmaB0 ρ σ (wordsEqForm X Y iVar) = true ↔ σ X = σ Y := by
  dsimp only [wordsEqForm]; simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    satSigmaB0_iff, beq_iff_eq, NumTerm.eval, NumTerm.evalLen, updateEnv_same]
  refine ⟨fun ⟨hlen, hbits⟩ => List.ext_getElem (of_decide_eq_true hlen) fun i hi₁ hi₂ => by
      simpa [OracleCircuit.lookup, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂] using hbits i hi₁,
    fun heq => ⟨decide_eq_true (congrArg List.length heq), fun _ _ => by rw [heq]⟩⟩

/-- Canonical unary `Word` of length `u` consisting solely of `true` bits (`1^u`). -/
def unaryWord (u : Nat) : Word :=
  List.replicate u true

/-- Length of `unaryWord u` equals `u`. -/
@[simp]
theorem unaryWord_length (u : Nat) : (unaryWord u).length = u := by
  simp [unaryWord]

/-- Bit `k` of `unaryWord u` equals `decide (k < u)`. -/
@[simp]
theorem unaryWord_lookup {u k : Nat} :
    OracleCircuit.lookup (unaryWord u) k = decide (k < u) := by
  dsimp only [unaryWord, OracleCircuit.lookup]
  by_cases hk : k < u
  · rw [decide_eq_true hk, List.getElem?_eq_getElem (by simpa using hk), Option.getD_some,
      List.getElem_replicate]
  · rw [decide_eq_false hk, List.getElem?_eq_none (by simpa using Nat.le_of_not_lt hk)]
    rfl

/-- Fixed-length unary `Word` `1^u 0^{w - u}` of total length `w` (for `u ≤ w`). -/
def fixedUnaryWord (u w : Nat) : Word :=
  List.replicate u true ++ List.replicate (w - u) false

/-- Length of `fixedUnaryWord u w` equals `w` whenever `u ≤ w`. -/
theorem fixedUnaryWord_length {u w : Nat} (hu : u ≤ w) :
    (fixedUnaryWord u w).length = w := by
  simp [fixedUnaryWord]; omega

/-- Specialization `fixedUnaryWord 0 w = 0^w`. -/
theorem fixedUnaryWord_zero (w : Nat) : fixedUnaryWord 0 w = List.replicate w false := by
  simp [fixedUnaryWord]

/-- Bit `k < w` of `fixedUnaryWord u w` equals `decide (k < u)`. -/
theorem fixedUnaryWord_lookup {u w k : Nat} (hu : u ≤ w) (hk : k < w) :
    OracleCircuit.lookup (fixedUnaryWord u w) k = decide (k < u) := by
  have hlen : (fixedUnaryWord u w).length = w := fixedUnaryWord_length hu
  dsimp only [fixedUnaryWord, OracleCircuit.lookup]
  rw [List.getElem?_eq_getElem (by dsimp only [fixedUnaryWord] at hlen; omega), Option.getD_some]
  by_cases hku : k < u
  · simp [List.getElem_append_left, hku]
  · rw [List.getElem_append_right (by simp; omega)]
    simp [hku]

/-- `Σ^B_0` predicate asserting `σ Y` is a pure `1`-run (`unaryWord |Y|`) of length `≤ maxU`. -/
def isUnaryForm (Y iVar : Nat) (maxU : NumTerm) : SigmaB0Form :=
  .and (.le (.len Y) maxU) (.bAll iVar (.len Y) (.mem (.var iVar) Y))

/-- Bound on `sigmaB0MaxStrVar` for `isUnaryForm`. -/
theorem sigmaB0MaxStrVar_isUnaryForm (Y iVar : Nat) (maxU : NumTerm) :
    sigmaB0MaxStrVar (isUnaryForm Y iVar maxU) ≤ max Y (numTermMaxStrVar maxU) := by
  simp [isUnaryForm, sigmaB0MaxStrVar, numTermMaxStrVar]

/-- Semantic characterization of `isUnaryForm`. -/
theorem satSigmaB0_isUnaryForm (ρ : Nat → Nat) (σ : Nat → Word) (Y iVar : Nat) (maxU : NumTerm) :
    satSigmaB0 ρ σ (isUnaryForm Y iVar maxU) = true ↔
      (σ Y).length ≤ maxU.eval ρ σ ∧ σ Y = unaryWord (σ Y).length := by
  dsimp only [isUnaryForm]
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range]
  have hvar : ∀ i, (NumTerm.var iVar).eval (updateEnv ρ iVar i) σ = i := by
    intro i; dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
  have hlenY : (NumTerm.len Y).eval ρ σ = (σ Y).length := rfl
  simp only [hlenY, hvar, decide_eq_true_eq]
  constructor
  · rintro ⟨hle, hbits⟩
    refine ⟨hle, List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_⟩
    have hb := hbits i hi₁
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hi₁, Option.getD_some] at hb
    simp [unaryWord, hb]
  · rintro ⟨hle, heq⟩
    refine ⟨hle, fun i hi => ?_⟩
    have hi_len : i < (unaryWord (σ Y).length).length := by simpa [unaryWord] using hi
    have hlu : OracleCircuit.lookup (σ Y) i = OracleCircuit.lookup (unaryWord (σ Y).length) i :=
      congrArg (fun w => OracleCircuit.lookup w i) heq
    rw [hlu, unaryWord_lookup, decide_eq_true_eq]
    exact hi

/-- `Σ^B_0` formula asserting `(Z, m)` carries a valid unary-prefix matrix header:
`m < |Z|`, bits `0 .. m - 1` are `1`, bit `m` is `0`, and `(m + 1) + (m + 1)^2 ≤ |Z|`. -/
def unaryMatrixHeader (Z iVar mVar : Nat) : SigmaB0Form :=
  .and (.lt (.var mVar) (.len Z))
    (.and (.bAll iVar (.var mVar) (.mem (.var iVar) Z))
      (.and (.neg (.mem (.var mVar) Z))
        (.le (.add (.add (.var mVar) .one) (.mul (.add (.var mVar) .one) (.add (.var mVar) .one)))
          (.len Z))))

/-- Existential check `hasUnaryMatrixHeader` (`∃ m < |Z|, unaryMatrixHeader Z iVar m`). -/
def hasUnaryMatrixHeader (Z mVar iVar : Nat) : SigmaB0Form :=
  .bEx mVar (.len Z) (unaryMatrixHeader Z iVar mVar)

/-- String variable bound on `unaryMatrixHeader Z iVar mVar`. -/
theorem sigmaB0MaxStrVar_unaryMatrixHeader (Z iVar mVar : Nat) :
    sigmaB0MaxStrVar (unaryMatrixHeader Z iVar mVar) ≤ Z := by
  simp [unaryMatrixHeader, sigmaB0MaxStrVar, numTermMaxStrVar]

/-- String variable bound on `hasUnaryMatrixHeader Z mVar iVar`. -/
theorem sigmaB0MaxStrVar_hasUnaryMatrixHeader (Z mVar iVar : Nat) :
    sigmaB0MaxStrVar (hasUnaryMatrixHeader Z mVar iVar) ≤ Z := by
  simp [hasUnaryMatrixHeader, sigmaB0MaxStrVar, numTermMaxStrVar,
    sigmaB0MaxStrVar_unaryMatrixHeader]

/-- Uniqueness of the header size `m` witnessing `unaryMatrixHeader`. -/
theorem unaryMatrixHeader_unique (ρ : Nat → Nat) (σ : Nat → Word) (Z iVar mVar : Nat)
    (_hi : iVar ≠ mVar) {m₁ m₂ : Nat}
    (h₁ : satSigmaB0 (updateEnv ρ mVar m₁) σ (unaryMatrixHeader Z iVar mVar) = true)
    (h₂ : satSigmaB0 (updateEnv ρ mVar m₂) σ (unaryMatrixHeader Z iVar mVar) = true) :
    m₁ = m₂ := by
  dsimp only [unaryMatrixHeader] at h₁ h₂
  simp only [satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
    decide_eq_true_eq] at h₁ h₂
  have hv : ∀ m, (NumTerm.var mVar).eval (updateEnv ρ mVar m) σ = m := fun m => by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  have hv2 : ∀ m i, (NumTerm.var iVar).eval (updateEnv (updateEnv ρ mVar m) iVar i) σ = i := fun m i => by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
  rcases h₁ with ⟨_, hall₁, hz₁, _⟩; rcases h₂ with ⟨_, hall₂, hz₂, _⟩; rw [hv] at hall₁ hz₁ hall₂ hz₂
  by_contra hne
  rcases Nat.lt_trichotomy m₁ m₂ with hlt | heq | hgt
  · have hb := hall₂ m₁ hlt; rw [hv2] at hb; rw [hb] at hz₁; cases hz₁
  · exact hne heq
  · have hb := hall₁ m₂ hgt; rw [hv2] at hb; rw [hb] at hz₂; cases hz₂

/-- String-env invariance for `pairStrEnv x y 1 = y` updates. -/
@[simp] theorem updateEnv_pairStrEnv_one (x y w : Word) :
    updateEnv (pairStrEnv x y) 1 w = pairStrEnv x w := by
  funext i; match i with | 0 => rfl | 1 => rfl | _ + 2 => rfl

/-- Injectivity of `fixedUnaryWord u n` for `u ≤ n`. -/
private theorem fixedUnaryWord_inj {u₁ u₂ n : Nat} (h₁ : u₁ ≤ n) (h₂ : u₂ ≤ n)
    (heq : fixedUnaryWord u₁ n = fixedUnaryWord u₂ n) : u₁ = u₂ := by
  cases Nat.lt_trichotomy u₁ u₂ with
  | inl hlt =>
      have hk := congrArg (fun w => OracleCircuit.lookup w u₁) heq
      rw [fixedUnaryWord_lookup h₁ (by omega), fixedUnaryWord_lookup h₂ (by omega)] at hk
      simp [hlt] at hk
  | inr h => cases h with
    | inl he => exact he
    | inr hgt =>
      have hk := congrArg (fun w => OracleCircuit.lookup w u₂) heq
      rw [fixedUnaryWord_lookup h₁ (by omega), fixedUnaryWord_lookup h₂ (by omega)] at hk
      simp [hgt] at hk

/-- Uniqueness of base-`(m + 1)` row-major decomposition `a * (m + 1) + b`. -/
private theorem mul_add_eq_inj {m a b u v : Nat} (hb : b ≤ m) (hv : v ≤ m)
    (h : a * (m + 1) + b = u * (m + 1) + v) : a = u ∧ b = v := by
  by_cases hau : a = u
  · exact ⟨hau, by subst hau; omega⟩
  · exfalso
    rcases Nat.lt_or_gt_of_ne hau with hlt | hgt
    · have : a * (m + 1) + b < (a + 1) * (m + 1) := by rw [Nat.succ_mul]; omega
      have : (a + 1) * (m + 1) ≤ u * (m + 1) := Nat.mul_le_mul_right _ hlt
      omega
    · have : u * (m + 1) + v < (u + 1) * (m + 1) := by rw [Nat.succ_mul]; omega
      have : (u + 1) * (m + 1) ≤ a * (m + 1) := Nat.mul_le_mul_right _ hgt
      omega

/-- Closed `AC0StrFn` evaluation helper outputting `unaryWord` of `firstSatFrom`. -/
private theorem unaryTrueStrFn_eval (maxL : NumTerm) (lv bv : Nat) (lenF : SigmaB0Form)
    (ρ : Nat → Nat) (σ : Nat → Word) :
    ({ maxLen := maxL, lenVar := lv, lenForm := lenF, bitVar := bv, bitForm := .const true } :
      AC0StrFn).eval ρ σ =
      unaryWord (firstSatFrom (fun w => satSigmaB0 (updateEnv ρ lv w) σ lenF) 0 (maxL.eval ρ σ)) := by
  dsimp only [AC0StrFn.eval, AC0StrFn.evalLen, unaryWord]
  refine List.ext_getElem (by simp) fun i hi₁ hi₂ => ?_
  simp [satSigmaB0]

/-- Matrix cell offset `(m + 1) + u * (m + 1) + v` for vertex pair `(u, v)`. -/
def matEdgeIdx (mTerm uTerm vTerm : NumTerm) : NumTerm :=
  .add (.add mTerm .one) (.add (.mul uTerm (.add mTerm .one)) vTerm)

/-- Matrix edge bit lookup `((m + 1) + u * (m + 1) + v) ∈ Z`. -/
def matEdgeForm (Z : Nat) (mTerm uTerm vTerm : NumTerm) : SigmaB0Form :=
  .mem (matEdgeIdx mTerm uTerm vTerm) Z

/-- String variable bound on `matEdgeForm Z mTerm uTerm vTerm`. -/
theorem sigmaB0MaxStrVar_matEdgeForm (Z : Nat) (mTerm uTerm vTerm : NumTerm) :
    sigmaB0MaxStrVar (matEdgeForm Z mTerm uTerm vTerm) ≤
      max Z (max (numTermMaxStrVar mTerm) (max (numTermMaxStrVar uTerm) (numTermMaxStrVar vTerm))) := by
  simp [matEdgeForm, matEdgeIdx, sigmaB0MaxStrVar, numTermMaxStrVar]
  omega

/-- Packs `(m, edgeForm)` into a unary-prefixed matrix `Word` of length
`(m + 1) + (m + 1)^2` using string variable `0` (`X`). -/
def packMatrixStrDef (mTerm : NumTerm) (uVar vVar : Nat) (edgeForm : SigmaB0Form) :
    SigmaB0StrDef :=
  let kVar := max mTerm.maxVar (max uVar (max vVar edgeForm.maxVar)) + 1
  let uBnd := kVar + 1
  let vBnd := uBnd + 1
  let e_uv := (edgeForm.substNum uVar (.var uBnd)).substNum vVar (.var vBnd)
  { lenTerm := .add (.add mTerm .one) (.mul (.add mTerm .one) (.add mTerm .one))
    bitVar := kVar
    bitForm :=
      .or (.lt (.var kVar) mTerm)
        (.and (.le (.add mTerm .one) (.var kVar))
          (.bEx uBnd (.add mTerm .one)
            (.bEx vBnd (.add mTerm .one)
              (.and (.eq (.var kVar) (matEdgeIdx mTerm (.var uBnd) (.var vBnd))) e_uv)))) }

/-- String variable bound `0` for `packMatrixStrDef`. -/
theorem strDefMaxStrVar_packMatrix (mTerm : NumTerm) (uVar vVar : Nat)
    (edgeForm : SigmaB0Form) (hm0 : numTermMaxStrVar mTerm = 0)
    (he0 : sigmaB0MaxStrVar edgeForm = 0) :
    strDefMaxStrVar (packMatrixStrDef mTerm uVar vVar edgeForm) = 0 := by
  dsimp only [packMatrixStrDef, strDefMaxStrVar]
  set kVar := max mTerm.maxVar (max uVar (max vVar edgeForm.maxVar)) + 1
  set uBnd := kVar + 1
  set vBnd := uBnd + 1
  have hu : sigmaB0MaxStrVar (edgeForm.substNum uVar (.var uBnd)) ≤ 0 := by
    have h := sigmaB0MaxStrVar_substNum edgeForm uVar (.var uBnd)
    simpa [he0, numTermMaxStrVar] using h
  have huv : sigmaB0MaxStrVar ((edgeForm.substNum uVar (.var uBnd)).substNum vVar (.var vBnd)) ≤ 0 := by
    have h := sigmaB0MaxStrVar_substNum (edgeForm.substNum uVar (.var uBnd)) vVar (.var vBnd)
    have hnum : numTermMaxStrVar (.var vBnd) = 0 := rfl
    omega
  simp only [sigmaB0MaxStrVar, numTermMaxStrVar, matEdgeIdx, hm0] at huv ⊢
  omega

/-- Packed unary-prefix matrix has the exact valid header `m = mTerm.eval ...`. -/
theorem packMatrix_header (mTerm : NumTerm) (uVar vVar : Nat) (edgeForm : SigmaB0Form) (x : Word) :
    let m := mTerm.eval zeroNumEnv (pairStrEnv x [])
    let z := (packMatrixStrDef mTerm uVar vVar edgeForm).eval zeroNumEnv (pairStrEnv x [])
    satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true := by
  dsimp only; set m := mTerm.eval zeroNumEnv (pairStrEnv x [])
  set z := (packMatrixStrDef mTerm uVar vVar edgeForm).eval zeroNumEnv (pairStrEnv x [])
  have hlen : z.length = (m + 1) + (m + 1) * (m + 1) := by
    dsimp only [z, packMatrixStrDef, SigmaB0StrDef.eval]; simp [NumTerm.eval, NumTerm.evalLen, m]
  have hbit : ∀ k < m + 1, OracleCircuit.lookup z k = decide (k < m) := by
    intro k hk; dsimp only [z]; rw [SigmaB0StrDef.eval_lookup]
    have hk_len : k < (packMatrixStrDef mTerm uVar vVar edgeForm).lenTerm.eval zeroNumEnv (pairStrEnv x []) := by
      change k < (m + 1) + (m + 1) * (m + 1); omega
    rw [decide_eq_true hk_len, Bool.true_and]; dsimp only [packMatrixStrDef]
    set kVar := max mTerm.maxVar (max uVar (max vVar edgeForm.maxVar)) + 1
    have hmv : mTerm.eval (updateEnv zeroNumEnv kVar k) (pairStrEnv x []) = m :=
      evalLen_update_above mTerm zeroNumEnv _ kVar k (by omega)
    have hkv : (NumTerm.var kVar).eval (updateEnv zeroNumEnv kVar k) (pairStrEnv x []) = k := by
      simp [NumTerm.eval, NumTerm.evalLen, updateEnv]
    by_cases hkm : k < m
    · rw [decide_eq_true hkm]; simp only [satSigmaB0, Bool.or_eq_true, decide_eq_true_eq]
      exact Or.inl (by rw [hkv, hmv]; exact hkm)
    · rw [decide_eq_false hkm]; have hkeq : k = m := by omega
      subst hkeq
      have hm1 : (mTerm.add .one).eval (updateEnv zeroNumEnv kVar m) (pairStrEnv x []) = m + 1 := congrArg (· + 1) hmv
      simp only [satSigmaB0, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
        not_lt, List.any_eq_false]
      exact ⟨by rw [hkv, hmv], Or.inl (by rw [hm1]; omega)⟩
  simp only [unaryMatrixHeader, satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.mem_range, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, updateEnv, ite_true]
  refine ⟨by simpa [NumTerm.evalLen, updateEnv] using (by rw [hlen]; omega : m < z.length),
    fun i hi => by simpa [pairStrEnv] using (hbit i (by omega)).trans (decide_eq_true (by simpa [updateEnv] using hi)),
    by simpa [pairStrEnv] using (hbit m (by omega)).trans (decide_eq_false (Nat.lt_irrefl m)),
    by simpa [NumTerm.evalLen, updateEnv] using hlen.symm.le⟩

/-- Packed matrix cell lookup agrees identically with `edgeForm` on `u, v ≤ m`. -/
theorem packMatrix_edge (mTerm : NumTerm) (uVar vVar : Nat) (edgeForm : SigmaB0Form)
    (hne : uVar ≠ vVar) (x : Word) {u v : Nat}
    (hu : u ≤ mTerm.eval zeroNumEnv (pairStrEnv x []))
    (hv : v ≤ mTerm.eval zeroNumEnv (pairStrEnv x [])) :
    let m := mTerm.eval zeroNumEnv (pairStrEnv x [])
    let z := (packMatrixStrDef mTerm uVar vVar edgeForm).eval zeroNumEnv (pairStrEnv x [])
    OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v) =
      satSigmaB0 (updateEnv (updateEnv zeroNumEnv uVar u) vVar v) (pairStrEnv x []) edgeForm := by
  dsimp only; set m := mTerm.eval zeroNumEnv (pairStrEnv x []); set k := (m + 1) + u * (m + 1) + v
  have hk_lt : k < (m + 1) + (m + 1) * (m + 1) := by
    have : u * (m + 1) + v < (m + 1) * (m + 1) := by nlinarith
    dsimp [k]; omega
  have hlen : k < (packMatrixStrDef mTerm uVar vVar edgeForm).lenTerm.eval zeroNumEnv (pairStrEnv x []) := hk_lt
  rw [SigmaB0StrDef.eval_lookup, decide_eq_true hlen, Bool.true_and]; dsimp only [packMatrixStrDef]
  set kVar := max mTerm.maxVar (max uVar (max vVar edgeForm.maxVar)) + 1
  set uBnd := kVar + 1; set vBnd := uBnd + 1
  have hmv0 : mTerm.eval (updateEnv zeroNumEnv kVar k) (pairStrEnv x []) = m :=
    evalLen_update_above mTerm zeroNumEnv _ kVar k (by omega)
  have hmv2 : ∀ a b, mTerm.eval (updateEnv (updateEnv (updateEnv zeroNumEnv kVar k) uBnd a) vBnd b)
      (pairStrEnv x []) = m := fun a b => by
    change mTerm.evalLen _ _ = m
    rw [evalLen_update_above mTerm _ _ vBnd b (by omega), evalLen_update_above mTerm _ _ uBnd a (by omega)]
    exact hmv0
  have hsat_uv : ∀ a b, satSigmaB0 (updateEnv (updateEnv (updateEnv zeroNumEnv kVar k) uBnd a) vBnd b)
      (pairStrEnv x []) ((edgeForm.substNum uVar (.var uBnd)).substNum vVar (.var vBnd)) =
      satSigmaB0 (updateEnv (updateEnv zeroNumEnv uVar a) vVar b) (pairStrEnv x []) edgeForm := fun a b => by
    rw [satSigmaB0_substNum vVar (.var vBnd), satSigmaB0_substNum uVar (.var uBnd)]
    refine satSigmaB0_congr_env (pairStrEnv x []) edgeForm _ _ fun w _ => ?_
    dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
    by_cases hwv : w = vVar
    · simp [hwv, hne.symm]
    · by_cases hwu : w = uVar <;> simp [hwv, hwu, hne, show uBnd ≠ vVar by omega,
        show uBnd ≠ vBnd by omega, show w ≠ vBnd by omega, show w ≠ uBnd by omega, show w ≠ kVar by omega]
  have hidx_eq : ∀ a b, (matEdgeIdx mTerm (.var uBnd) (.var vBnd)).eval
      (updateEnv (updateEnv (updateEnv zeroNumEnv kVar k) uBnd a) vBnd b) (pairStrEnv x []) =
      (m + 1) + a * (m + 1) + b := fun a b => by
    dsimp only [matEdgeIdx, NumTerm.eval, NumTerm.evalLen]; have h1 := hmv2 a b
    dsimp only [NumTerm.eval] at h1; rw [h1]; dsimp only [updateEnv]; simp [show uBnd ≠ vBnd by omega, Nat.add_assoc]
  have hk_eq : ∀ a b, (NumTerm.var kVar).eval
      (updateEnv (updateEnv (updateEnv zeroNumEnv kVar k) uBnd a) vBnd b) (pairStrEnv x []) = k := fun _ _ => by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv, show kVar ≠ vBnd by omega, show kVar ≠ uBnd by omega]
  apply Bool.eq_iff_iff.mpr
  simp only [satSigmaB0, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.any_eq_true, List.mem_range]
  rw [show (NumTerm.var kVar).eval (updateEnv zeroNumEnv kVar k) (pairStrEnv x []) = k by
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv], hmv0]
  constructor
  · rintro (hbad | ⟨_, a, ha, b, hb, heq_k, he⟩)
    · omega
    · rw [hk_eq, hidx_eq] at heq_k
      have ha_le : a ≤ m := Nat.lt_succ_iff.mp (by change a < mTerm.eval _ _ + 1 at ha; rw [hmv0] at ha; exact ha)
      have hb_le : b ≤ m := Nat.lt_succ_iff.mp (by
        change b < mTerm.evalLen _ _ + 1 at hb
        rw [evalLen_update_above mTerm _ _ uBnd a (by omega)] at hb
        change b < mTerm.eval _ _ + 1 at hb; rw [hmv0] at hb; exact hb)
      rcases (mul_add_eq_inj hb_le hv (by dsimp [k] at heq_k; omega) : a = u ∧ b = v) with ⟨rfl, rfl⟩
      rw [hsat_uv] at he; exact he
  · intro he
    refine Or.inr ⟨by change mTerm.eval _ _ + 1 ≤ k; rw [hmv0]; dsimp [k]; omega,
      u, by change u < mTerm.eval _ _ + 1; rw [hmv0]; omega,
      v, by change v < mTerm.evalLen _ _ + 1; rw [evalLen_update_above mTerm _ _ uBnd u (by omega)]
            change v < mTerm.eval _ _ + 1; rw [hmv0]; omega,
      (hk_eq u v).trans (hidx_eq u v).symm, (hsat_uv u v).symm ▸ he⟩

/-- Checks that every free numeric variable of `t : NumTerm` belongs to `allowed`. -/
def numTermFreeVarsIn (allowed : List Nat) : NumTerm → Bool
  | .var x => x ∈ allowed
  | .zero | .one | .len _ => true
  | .add t₁ t₂ | .mul t₁ t₂ => numTermFreeVarsIn allowed t₁ && numTermFreeVarsIn allowed t₂

/-- Semantic congruence for `NumTerm.evalLen` under `numTermFreeVarsIn`. -/
theorem numTerm_freeVarsIn_congr (ρ₁ ρ₂ L : Nat → Nat) :
    ∀ (allowed : List Nat) (t : NumTerm),
      numTermFreeVarsIn allowed t = true → (∀ x ∈ allowed, ρ₁ x = ρ₂ x) → t.evalLen ρ₁ L = t.evalLen ρ₂ L
  | allowed, .var x, hx, h => by simp only [numTermFreeVarsIn, decide_eq_true_eq] at hx; exact h x hx
  | _, .zero, _, _ | _, .one, _, _ | _, .len _, _, _ => rfl
  | allowed, .add t₁ t₂, hsub, h | allowed, .mul t₁ t₂, hsub, h => by
      simp only [numTermFreeVarsIn, Bool.and_eq_true] at hsub; simp only [NumTerm.evalLen]
      rw [numTerm_freeVarsIn_congr ρ₁ ρ₂ L allowed t₁ hsub.1 h,
        numTerm_freeVarsIn_congr ρ₁ ρ₂ L allowed t₂ hsub.2 h]

/-- Checks that every free numeric variable of `φ : SigmaB0Form` belongs to `allowed`. -/
def sigmaB0FreeVarsIn (allowed : List Nat) : SigmaB0Form → Bool
  | .eq t₁ t₂ | .le t₁ t₂ | .lt t₁ t₂ => numTermFreeVarsIn allowed t₁ && numTermFreeVarsIn allowed t₂
  | .mem t _ => numTermFreeVarsIn allowed t
  | .const _ => true
  | .neg φ => sigmaB0FreeVarsIn allowed φ
  | .and φ ψ | .or φ ψ => sigmaB0FreeVarsIn allowed φ && sigmaB0FreeVarsIn allowed ψ
  | .bAll x bd φ | .bEx x bd φ => numTermFreeVarsIn allowed bd && sigmaB0FreeVarsIn (x :: allowed) φ

/-- Semantic congruence for `satSigmaB0` under `sigmaB0FreeVarsIn`. -/
theorem satSigmaB0_freeVarsIn_congr (σ : Nat → Word) :
    ∀ (φ : SigmaB0Form) (allowed : List Nat) (ρ₁ ρ₂ : Nat → Nat),
      sigmaB0FreeVarsIn allowed φ = true → (∀ x ∈ allowed, ρ₁ x = ρ₂ x) →
      satSigmaB0 ρ₁ σ φ = satSigmaB0 ρ₂ σ φ
  | .eq t₁ t₂, allowed, ρ₁, ρ₂, hsub, h | .le t₁ t₂, allowed, ρ₁, ρ₂, hsub, h
  | .lt t₁ t₂, allowed, ρ₁, ρ₂, hsub, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hsub
      simp only [satSigmaB0, NumTerm.eval, numTerm_freeVarsIn_congr ρ₁ ρ₂ _ allowed t₁ hsub.1 h,
        numTerm_freeVarsIn_congr ρ₁ ρ₂ _ allowed t₂ hsub.2 h]; rfl
  | .mem t _, allowed, ρ₁, ρ₂, hsub, h => by
      simp only [sigmaB0FreeVarsIn] at hsub
      simp only [satSigmaB0, NumTerm.eval, numTerm_freeVarsIn_congr ρ₁ ρ₂ _ allowed t hsub h]
  | .const _, _, _, _, _, _ => rfl
  | .neg φ, allowed, ρ₁, ρ₂, hsub, h => by
      simp only [sigmaB0FreeVarsIn] at hsub
      simp only [satSigmaB0, satSigmaB0_freeVarsIn_congr σ φ allowed ρ₁ ρ₂ hsub h]
  | .and φ ψ, allowed, ρ₁, ρ₂, hsub, h | .or φ ψ, allowed, ρ₁, ρ₂, hsub, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hsub
      simp only [satSigmaB0, satSigmaB0_freeVarsIn_congr σ φ allowed ρ₁ ρ₂ hsub.1 h,
        satSigmaB0_freeVarsIn_congr σ ψ allowed ρ₁ ρ₂ hsub.2 h]
  | .bAll x bd φ, allowed, ρ₁, ρ₂, hsub, h | .bEx x bd φ, allowed, ρ₁, ρ₂, hsub, h => by
      simp only [sigmaB0FreeVarsIn, Bool.and_eq_true] at hsub
      simp only [satSigmaB0, NumTerm.eval, numTerm_freeVarsIn_congr ρ₁ ρ₂ _ allowed bd hsub.1 h]
      congr 1; funext k
      refine satSigmaB0_freeVarsIn_congr σ φ (x :: allowed) _ _ hsub.2 fun y hy => ?_
      rcases List.mem_cons.mp hy with rfl | hy
      · simp [updateEnv]
      · by_cases hyx : y = x <;> simp [updateEnv, hyx, h y hy]

/-- Congruence for `unaryMatrixHeader 0 100 101` whenever string `0` equals `z`. -/
private theorem unaryHeader_congr (σ : Nat → Word) (ρ : Nat → Nat) (z : Word) (m : Nat) (h0 : σ 0 = z) :
    satSigmaB0 (updateEnv ρ 101 m) σ (unaryMatrixHeader 0 100 101) =
      satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) := by
  rw [satSigmaB0_congr_str _ σ (pairStrEnv z []) _ fun q hq => by
    have := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101; have : q = 0 := by omega
    subst this; simpa using h0]
  exact satSigmaB0_freeVarsIn_congr (pairStrEnv z []) (unaryMatrixHeader 0 100 101) [101] _ _ (by rfl)
    fun q hq => by rcases List.mem_singleton.mp hq with rfl; simp [updateEnv]

/-- Congruence for `hasUnaryMatrixHeader 0 101 100` whenever string `0` equals `z`. -/
private theorem hasUnaryHeader_congr (σ : Nat → Word) (ρ : Nat → Nat) (z : Word) (h0 : σ 0 = z) :
    satSigmaB0 ρ σ (hasUnaryMatrixHeader 0 101 100) =
      satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) := by
  rw [satSigmaB0_congr_str _ σ (pairStrEnv z []) _ fun q hq => by
    have := sigmaB0MaxStrVar_hasUnaryMatrixHeader 0 101 100; have : q = 0 := by omega
    subst this; simpa using h0]
  exact satSigmaB0_freeVarsIn_congr (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) [] _ _ (by rfl)
    fun _ h => by cases h

/-- Uniqueness of `unaryMatrixHeader 0 100 101` across arbitrary string/num environments. -/
private theorem unaryHeader_uniq (σ : Nat → Word) (ρ : Nat → Nat) (z : Word) {m₁ m₂ : Nat}
    (h0 : σ 0 = z)
    (h₁ : satSigmaB0 (updateEnv ρ 101 m₁) σ (unaryMatrixHeader 0 100 101) = true)
    (h₂ : satSigmaB0 (updateEnv zeroNumEnv 101 m₂) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true) :
    m₁ = m₂ := by
  rw [unaryHeader_congr σ ρ z m₁ h0] at h₁
  exact unaryMatrixHeader_unique zeroNumEnv (pairStrEnv z []) 0 100 101 (by decide) h₁ h₂

private theorem hasUnaryHeader_iff (z : Word) :
    satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true ↔
      ∃ m < z.length,
        satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true := by
  dsimp only [hasUnaryMatrixHeader, satSigmaB0]
  simp only [List.any_eq_true, List.mem_range, NumTerm.eval, NumTerm.evalLen, pairStrEnv]

private theorem unaryHeader_lookup_zero (z : Word) (m : Nat)
    (hhdr : satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true)
    (hz0 : OracleCircuit.lookup z 0 = false) : m = 0 := by
  by_contra hm_pos; dsimp only [unaryMatrixHeader] at hhdr
  simp only [satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hhdr
  have hb0 := hhdr.2.1 0 (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using Nat.pos_of_ne_zero hm_pos)
  have hd0 : (NumTerm.var 100).eval (updateEnv (updateEnv zeroNumEnv 101 m) 100 0) (pairStrEnv z []) = 0 := by
    dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp
  have h1 : OracleCircuit.lookup z 0 = true := by simpa [satSigmaB0, hd0, pairStrEnv] using hb0
  rw [hz0] at h1; cases h1

/-- Invariance of closed string-0 `NumTerm` evaluation over `pairStrEnv x w`. -/
theorem numTerm_closed_eval_pair (t : NumTerm) (ht0 : numTermMaxStrVar t = 0)
    (htc : numTermFreeVarsIn [] t = true) (ρ : Nat → Nat) (x y : Word) :
    t.eval ρ (pairStrEnv x y) = t.eval zeroNumEnv (pairStrEnv x []) := by
  calc t.eval ρ (pairStrEnv x y) = t.eval ρ (pairStrEnv x []) :=
        numTerm_eval_congr_str ρ _ _ t fun q hq => by
          have : q = 0 := by rw [ht0] at hq; omega
          subst this; rfl
    _ = t.eval zeroNumEnv (pairStrEnv x []) :=
        numTerm_freeVarsIn_congr ρ zeroNumEnv _ [] t htc fun _ hm => (List.not_mem_nil hm).elim

/-- Closed numeric-variable evaluation invariance for `SigmaB0StrDef`. -/
theorem strDef_eval_closed (F : SigmaB0StrDef)
    (hlen : numTermFreeVarsIn [] F.lenTerm = true)
    (hbit : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (ρ₁ ρ₂ : Nat → Nat) (σ : Nat → Word) :
    F.eval ρ₁ σ = F.eval ρ₂ σ := by
  dsimp only [SigmaB0StrDef.eval]
  have hl : F.lenTerm.eval ρ₁ σ = F.lenTerm.eval ρ₂ σ :=
    numTerm_freeVarsIn_congr ρ₁ ρ₂ _ [] F.lenTerm hlen (fun _ h => by cases h)
  rw [hl]
  refine List.map_congr_left fun i _ =>
    satSigmaB0_freeVarsIn_congr σ F.bitForm [F.bitVar] _ _ hbit fun q hq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      subst hq; simp [updateEnv]

/-- First-order `Σ^B_0` characterization of `firstSatFrom p 0 B ≤ firstSatFrom q 0 B`. -/
theorem firstSatFrom_le_iff (p q : Nat → Bool) (B : Nat) :
    firstSatFrom p 0 B ≤ firstSatFrom q 0 B ↔ ∀ c < B, q c = true → ∃ c' ≤ c, p c' = true := by
  have hp := (eq_firstSatFrom_iff p 0 B (firstSatFrom p 0 B)).mp rfl
  have hq := (eq_firstSatFrom_iff q 0 B (firstSatFrom q 0 B)).mp rfl
  simp only [Nat.zero_add] at hp hq
  refine ⟨fun hle c hc hqc => ?_, fun hall => ?_⟩
  · have hq_le : firstSatFrom q 0 B ≤ c := by
      rcases hq.2.2 with ⟨_, hqmin⟩ | ⟨_, hqnone⟩
      · exact Nat.le_of_not_lt fun hgt => absurd hqc (by rw [hqmin c (Nat.zero_le _) hgt]; decide)
      · exact absurd hqc (by rw [hqnone c (Nat.zero_le _) hc]; decide)
    rcases hp.2.2 with ⟨hpsat, _⟩ | ⟨_, _⟩
    · exact ⟨firstSatFrom p 0 B, Nat.le_trans hle hq_le, hpsat⟩
    · omega
  · rcases hq.2.2 with ⟨hqsat, _⟩ | ⟨hqeq, _⟩
    · rcases Nat.lt_or_ge (firstSatFrom q 0 B) B with hqlt | hqge
      · rcases hall (firstSatFrom q 0 B) hqlt hqsat with ⟨c', hc'le, hpc'⟩
        have hp_le : firstSatFrom p 0 B ≤ c' := by
          rcases hp.2.2 with ⟨_, hpmin⟩ | ⟨_, hpnone⟩
          · exact Nat.le_of_not_lt fun hgt => absurd hpc' (by rw [hpmin c' (Nat.zero_le _) hgt]; decide)
          · exact absurd hpc' (by rw [hpnone c' (Nat.zero_le _) (Nat.lt_of_le_of_lt hc'le hqlt)]; decide)
        exact Nat.le_trans hp_le hc'le
      · exact Nat.le_trans hp.2.1 hqge
    · rw [hqeq]; exact hp.2.1

/-- Canonical `ITER` search instance (`BoundedIterInstance`): given a `Σ^B_0` successor
relation `edgeForm(u, v)` on `[0, m]`, its canonical function `succ(u)` picks the
smallest `v < m` with `edgeForm(u, v)` (defaulting to `m` if none). A witness
`u ≤ m` satisfies `(u = 0 ∧ succ(0) = 0) ∨ (u < succ(u) ∧ succ(succ(u)) ≤ succ(u))`. -/
structure BoundedIterInstance where
  mTerm : NumTerm
  mTerm_str0 : numTermMaxStrVar mTerm = 0
  mTerm_closed : numTermFreeVarsIn [] mTerm = true
  uVar : Nat
  vVar : Nat
  uv_ne : uVar ≠ vVar
  edgeForm : SigmaB0Form
  edgeForm_str0 : sigmaB0MaxStrVar edgeForm = 0
  edgeForm_closed : sigmaB0FreeVarsIn [uVar, vVar] edgeForm = true

/-- Syntactic successor relation `v = succ_I(u)` (`v ≤ m`) in `SigmaB0Form`. -/
def BoundedIterInstance.isSuccForm (I : BoundedIterInstance) (uT vT : NumTerm) : SigmaB0Form :=
  let m := I.mTerm
  let uFresh := max m.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max uT.maxVar vT.maxVar))) + 1
  let vFresh := uFresh + 1; let wFresh := vFresh + 1
  let e_uv := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var vFresh)
  let e_uw := (I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var wFresh)
  .bEx uFresh (.add m .one) (.bEx vFresh (.add m .one)
    (.and (.and (.eq (.var uFresh) uT) (.eq (.var vFresh) vT))
      (.or (.and (.lt (.var vFresh) m) (.and e_uv (.bAll wFresh (.var vFresh) (.neg e_uw))))
        (.and (.eq (.var vFresh) m) (.bAll wFresh m (.neg e_uw))))))

/-- String variable bound on `I.isSuccForm uT vT`. -/
theorem BoundedIterInstance.isSuccForm_str0 (I : BoundedIterInstance) (uT vT : NumTerm) :
    sigmaB0MaxStrVar (I.isSuccForm uT vT) ≤ max (numTermMaxStrVar uT) (numTermMaxStrVar vT) := by
  dsimp only [BoundedIterInstance.isSuccForm]; set m := I.mTerm
  set uFresh := max m.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar) (max uT.maxVar vT.maxVar))) + 1
  have h1 : sigmaB0MaxStrVar (I.edgeForm.substNum I.uVar (.var uFresh)) = 0 := by
    have h := sigmaB0MaxStrVar_substNum I.edgeForm I.uVar (.var uFresh)
    simp only [I.edgeForm_str0, numTermMaxStrVar] at h; omega
  have h2 := sigmaB0MaxStrVar_substNum (I.edgeForm.substNum I.uVar (.var uFresh)) I.vVar (.var (uFresh + 1))
  have h3 := sigmaB0MaxStrVar_substNum (I.edgeForm.substNum I.uVar (.var uFresh)) I.vVar (.var (uFresh + 1 + 1))
  have hm0 : numTermMaxStrVar m = 0 := I.mTerm_str0
  simp only [h1, numTermMaxStrVar] at h2 h3; simp only [sigmaB0MaxStrVar, numTermMaxStrVar, hm0]; omega

/-- Semantic successor function `succ(x, u) ≤ m` for `BoundedIterInstance`. -/
def BoundedIterInstance.succ (I : BoundedIterInstance) (x : Word) (u : Nat) : Nat :=
  firstSatFrom
    (fun v => satSigmaB0 (updateEnv (updateEnv zeroNumEnv I.uVar u) I.vVar v)
      (pairStrEnv x []) I.edgeForm)
    0 (I.mTerm.eval zeroNumEnv (pairStrEnv x []))

/-- Bound `I.succ x u ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x [])`. -/
theorem BoundedIterInstance.succ_le (I : BoundedIterInstance) (x : Word) (u : Nat) :
    I.succ x u ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x []) := by
  dsimp only [BoundedIterInstance.succ]
  simpa using (firstSatFrom_bounds _ 0 _).2

/-- Semantic correctness of `BoundedIterInstance.isSuccForm` for `u, v ≤ m`. -/
theorem BoundedIterInstance.sat_isSuccForm (I : BoundedIterInstance) (uT vT : NumTerm)
    (ρ : Nat → Nat) (x y : Word)
    (hu : uT.eval ρ (pairStrEnv x y) ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x []))
    (hv : vT.eval ρ (pairStrEnv x y) ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x [])) :
    satSigmaB0 ρ (pairStrEnv x y) (I.isSuccForm uT vT) = true ↔
      vT.eval ρ (pairStrEnv x y) = I.succ x (uT.eval ρ (pairStrEnv x y)) := by
  dsimp only [BoundedIterInstance.isSuccForm]
  set m := I.mTerm; set uFresh := max m.maxVar (max I.edgeForm.maxVar (max (max I.uVar I.vVar)
    (max uT.maxVar vT.maxVar))) + 1; set vFresh := uFresh + 1; set wFresh := vFresh + 1
  let mVal := m.eval zeroNumEnv (pairStrEnv x [])
  have hm_eq : ∀ ρ', m.eval ρ' (pairStrEnv x y) = mVal := fun ρ' =>
    numTerm_closed_eval_pair m I.mTerm_str0 I.mTerm_closed ρ' x y
  have ht_eq : ∀ (t : NumTerm) (_ : t.maxVar < uFresh) a b,
      t.eval (updateEnv (updateEnv ρ uFresh a) vFresh b) (pairStrEnv x y) = t.eval ρ (pairStrEnv x y) :=
    fun t ht a b => by
      change t.evalLen _ _ = t.evalLen _ _
      rw [evalLen_update_above t _ _ vFresh b (by omega), evalLen_update_above t _ _ uFresh a (by omega)]
  have hedge_base : ∀ wNew (_hw : uFresh < wNew) ρ' a k, ρ' uFresh = a →
      satSigmaB0 (updateEnv ρ' wNew k) (pairStrEnv x y)
        ((I.edgeForm.substNum I.uVar (.var uFresh)).substNum I.vVar (.var wNew)) =
      satSigmaB0 (updateEnv (updateEnv zeroNumEnv I.uVar a) I.vVar k) (pairStrEnv x []) I.edgeForm := by
    intro wNew _ ρ' a k hru
    rw [satSigmaB0_congr_str _ (pairStrEnv x y) (pairStrEnv x []) _ (fun q hq => by
      have ha := sigmaB0MaxStrVar_substNum I.edgeForm I.uVar (.var uFresh)
      have hb := sigmaB0MaxStrVar_substNum (I.edgeForm.substNum I.uVar (.var uFresh)) I.vVar (.var wNew)
      simp only [I.edgeForm_str0, numTermMaxStrVar] at ha hb
      have : q = 0 := by omega
      subst this; rfl), satSigmaB0_substNum I.vVar (.var wNew), satSigmaB0_substNum I.uVar (.var uFresh)]
    exact satSigmaB0_freeVarsIn_congr (pairStrEnv x []) I.edgeForm [I.uVar, I.vVar] _ _
      I.edgeForm_closed fun z hz => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]
      rcases hz with rfl | rfl
      · simp [I.uv_ne, show uFresh ≠ wNew by omega, show uFresh ≠ I.vVar by omega, hru]
      · simp [I.uv_ne.symm]
  have hedge := fun a b ρ' => hedge_base vFresh (by omega) (updateEnv ρ' uFresh a) a b (by simp [updateEnv])
  have hedge_w := fun a b k => hedge_base wFresh (by omega) (updateEnv (updateEnv ρ uFresh a) vFresh b) a k
    (by simp [updateEnv, show uFresh ≠ vFresh by omega])
  have huF : ∀ a b, (NumTerm.var uFresh).eval (updateEnv (updateEnv ρ uFresh a) vFresh b) (pairStrEnv x y) = a :=
    fun _ _ => by simp [NumTerm.eval, updateEnv, show uFresh ≠ vFresh by omega]
  have hvF : ∀ a b, (NumTerm.var vFresh).eval (updateEnv (updateEnv ρ uFresh a) vFresh b) (pairStrEnv x y) = b :=
    fun _ _ => by simp [NumTerm.eval, updateEnv]
  simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, decide_eq_true_eq]
  have hm1 : ∀ ρ', (NumTerm.add m .one).eval ρ' (pairStrEnv x y) = mVal + 1 := fun ρ' => congrArg (· + 1) (hm_eq ρ')
  rw [hm1 ρ]; dsimp only [BoundedIterInstance.succ]; rw [eq_firstSatFrom_iff]; simp only [Nat.zero_add]
  refine ⟨fun ⟨a, _, b, hb, ⟨heqa, heqb⟩, hdisj⟩ => by
      rw [hm1] at hb; rw [huF, ht_eq uT (by omega)] at heqa; rw [hvF, ht_eq vT (by omega)] at heqb
      subst heqa heqb
      rcases hdisj with ⟨hlt, he, hall⟩ | ⟨heqm, hall⟩
      · rw [hvF, hm_eq] at hlt; rw [hedge] at he; rw [hvF] at hall
        exact ⟨Nat.zero_le _, hv, Or.inl ⟨he, fun k _ hk => by simpa [hedge_w] using hall k hk⟩⟩
      · rw [hvF, hm_eq] at heqm; rw [hm_eq] at hall
        exact ⟨Nat.zero_le _, hv, Or.inr ⟨heqm, fun k _ hk => by simpa [hedge_w] using hall k hk⟩⟩,
    fun ⟨_, hv_le, hdisj⟩ => ?_⟩
  refine ⟨uT.eval ρ (pairStrEnv x y), by omega, vT.eval ρ (pairStrEnv x y), by rw [hm1]; omega,
    ⟨by rw [huF, ht_eq uT (by omega)], by rw [hvF, ht_eq vT (by omega)]⟩, ?_⟩
  by_cases hlt : vT.eval ρ (pairStrEnv x y) < mVal
  · rcases hdisj with ⟨he, hall⟩ | ⟨heqm, _⟩
    · exact Or.inl ⟨by rw [hvF, hm_eq]; exact hlt, by rw [hedge]; exact he,
        fun k hk => by rw [hvF] at hk; rw [hedge_w]; exact hall k (Nat.zero_le _) hk⟩
    · change vT.eval ρ (pairStrEnv x y) = mVal at heqm; omega
  · have heqm : vT.eval ρ (pairStrEnv x y) = mVal := by change _ ≤ mVal at hv_le; omega
    refine Or.inr ⟨by rw [hvF, hm_eq]; exact heqm, fun k hk => ?_⟩
    rw [hm_eq] at hk; rw [hedge_w]
    exact hdisj.elim (fun ⟨_, hall⟩ => hall k (Nat.zero_le _) (by omega)) (fun ⟨_, hall⟩ => hall k (Nat.zero_le _) hk)

/-- Largest index `u ≤ n` satisfying `p u = true`, defaulting to `0` when none above `0`
satisfies `p`. Choice-free bounded scan used for finite totality proofs. -/
def findMaxSat (p : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => if p (n + 1) then n + 1 else findMaxSat p n

/-- Upper bound `findMaxSat p n ≤ n`. -/
theorem findMaxSat_le (p : Nat → Bool) : ∀ n : Nat, findMaxSat p n ≤ n
  | 0 => Nat.le_refl _
  | n + 1 => by
      dsimp only [findMaxSat]
      split_ifs <;> have ih := findMaxSat_le p n <;> omega

/-- Maximality and satisfaction specification for `findMaxSat`. -/
theorem findMaxSat_spec (p : Nat → Bool) (h0 : p 0 = true) :
    ∀ n : Nat, p (findMaxSat p n) = true ∧ ∀ k, findMaxSat p n < k → k ≤ n → p k = false
  | 0 => ⟨h0, fun _ h₁ h₂ => by omega⟩
  | n + 1 => by
      dsimp only [findMaxSat]
      split_ifs with hp
      · exact ⟨hp, fun _ h₁ h₂ => by omega⟩
      · have hpf : p (n + 1) = false := Bool.eq_false_iff.mpr hp
        rcases findMaxSat_spec p h0 n with ⟨hsat, hmax⟩
        refine ⟨hsat, fun k hk₁ hk₂ => ?_⟩
        by_cases hkn : k = n + 1
        · subst hkn; exact hpf
        · exact hmax k hk₁ (by omega)

/-- Generalized maximality and satisfaction specification for `findMaxSat` seeded at `a ≤ n`. -/
private theorem findMaxSat_spec_gen (p : Nat → Bool) (a n : Nat) (han : a ≤ n) (hpa : p a = true) :
    p (findMaxSat p n) = true ∧ ∀ k, findMaxSat p n < k → k ≤ n → p k = false := by
  induction n with
  | zero =>
      have : a = 0 := by omega
      subst this; exact findMaxSat_spec p hpa 0
  | succ n ih =>
      dsimp only [findMaxSat]
      split_ifs with hp
      · exact ⟨hp, fun _ h₁ h₂ => by omega⟩
      · have hne : a ≠ n + 1 := fun h => by subst h; exact hp hpa
        rcases ih (by omega) with ⟨hs, hmax⟩
        refine ⟨hs, fun k hk₁ hk₂ => ?_⟩
        by_cases hkn : k = n + 1
        · subst hkn; exact Bool.eq_false_iff.mpr hp
        · exact hmax k hk₁ (by omega)

/-- Compilation of a `BoundedIterInstance` to an `AC0SearchProblem`. -/
def BoundedIterInstance.toSearchProblem (I : BoundedIterInstance) : AC0SearchProblem :=
  let vVar := I.mTerm.maxVar + 1
  let wVar := vVar + 1
  { witLen := I.mTerm
    witLen_str0 := I.mTerm_str0
    ver :=
      .and (isUnaryForm 1 0 I.mTerm)
        (.or
          (.and (.eq (.len 1) .zero) (I.isSuccForm .zero .zero))
          (.bEx vVar (.add I.mTerm .one)
            (.bEx wVar (.add I.mTerm .one)
              (.and (.lt (.len 1) (.var vVar))
                (.and (.le (.var wVar) (.var vVar))
                  (.and (I.isSuccForm (.len 1) (.var vVar))
                    (I.isSuccForm (.var vVar) (.var wVar))))))))
    ver_str01 := by
      have hu := sigmaB0MaxStrVar_isUnaryForm 1 0 I.mTerm
      have h00 := I.isSuccForm_str0 .zero .zero
      have h1v := I.isSuccForm_str0 (.len 1) (.var vVar)
      have hvw := I.isSuccForm_str0 (.var vVar) (.var wVar)
      simp only [numTermMaxStrVar, I.mTerm_str0] at hu h00 h1v hvw
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, I.mTerm_str0]
      omega }

/-- Semantic solution equivalence for `BoundedIterInstance.toSearchProblem`. -/
theorem BoundedIterInstance.Sol_iff (I : BoundedIterInstance) (x y : Word) :
    I.toSearchProblem.Sol x y = true ↔
      ∃ u ≤ I.mTerm.eval zeroNumEnv (pairStrEnv x []), y = unaryWord u ∧
        ((u = 0 ∧ I.succ x 0 = 0) ∨ (u < I.succ x u ∧ I.succ x (I.succ x u) ≤ I.succ x u)) := by
  dsimp only [AC0SearchProblem.Sol, BoundedIterInstance.toSearchProblem]
  set vVar := I.mTerm.maxVar + 1; set wVar := vVar + 1
  let mVal := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
  have hm_eq : ∀ ρ' w', I.mTerm.eval ρ' (pairStrEnv x w') = mVal := fun ρ' w' =>
    numTerm_closed_eval_pair I.mTerm I.mTerm_str0 I.mTerm_closed ρ' x w'
  simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0_isUnaryForm, satSigmaB0,
    Bool.or_eq_true, List.any_eq_true, List.mem_range, hm_eq]
  constructor
  · rintro ⟨_, ⟨hle, hyu⟩, ⟨h0, hs0⟩ | ⟨v, hv, w, hw, hlt, hlew, hs1, hs2⟩⟩
    · exact ⟨y.length, hle, hyu, Or.inl ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using h0, by
        simpa [NumTerm.eval, NumTerm.evalLen] using ((I.sat_isSuccForm .zero .zero zeroNumEnv x y
          (by simp [NumTerm.eval, NumTerm.evalLen]) (by simp [NumTerm.eval, NumTerm.evalLen])).mp hs0).symm⟩⟩
    · set ρvw := updateEnv (updateEnv zeroNumEnv vVar v) wVar w
      have hne : vVar ≠ wVar := by dsimp [vVar, wVar]; omega
      have hv_eq : (NumTerm.var vVar).eval ρvw (pairStrEnv x y) = v := by simp [ρvw, NumTerm.eval, updateEnv, hne]
      have hw_eq : (NumTerm.var wVar).eval ρvw (pairStrEnv x y) = w := by simp [ρvw, NumTerm.eval]
      have hv' : v ≤ mVal := Nat.lt_succ_iff.mp (hm_eq _ _ ▸ hv)
      have hw' : w ≤ mVal := Nat.lt_succ_iff.mp (hm_eq _ _ ▸ hw)
      have hs1' := (I.sat_isSuccForm (.len 1) (.var vVar) ρvw x y hle (hv_eq ▸ hv')).mp hs1
      have hs2' := (I.sat_isSuccForm (.var vVar) (.var wVar) ρvw x y (hv_eq ▸ hv') (hw_eq ▸ hw')).mp hs2
      rw [hv_eq, show (NumTerm.len 1).eval ρvw (pairStrEnv x y) = y.length from rfl] at hs1'
      rw [hv_eq, hw_eq] at hs2'
      have hlt' : y.length < v := by
        dsimp only [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] at hlt
        simpa [vVar, wVar, hne] using hlt
      have hlew' : w ≤ v := by
        dsimp only [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv] at hlew
        simpa [vVar, wVar, hne] using hlew
      rw [hs1'] at hlt' hlew' hs2'; rw [hs2'] at hlew'
      exact ⟨y.length, hle, hyu, Or.inr ⟨hlt', hlew'⟩⟩
  · rintro ⟨u, hu, rfl, ⟨rfl, hs0⟩ | ⟨hlt, hle⟩⟩
    · refine ⟨by simp [unaryWord_length], ⟨by simp [unaryWord_length], by simp [unaryWord_length]⟩,
        Or.inl ⟨by simp [NumTerm.eval, NumTerm.evalLen, pairStrEnv, unaryWord],
          (I.sat_isSuccForm .zero .zero zeroNumEnv x (unaryWord 0)
            (by simp [NumTerm.eval]) (by simp [NumTerm.eval])).mpr
            (by simpa [NumTerm.eval] using hs0.symm)⟩⟩
    · have hulen : (unaryWord u).length = u := unaryWord_length u
      have hne : vVar ≠ wVar := by dsimp [vVar, wVar]; omega
      set s₁ := I.succ x u; set s₂ := I.succ x s₁
      set ρvw := updateEnv (updateEnv zeroNumEnv vVar s₁) wVar s₂
      have hv_eq : (NumTerm.var vVar).eval ρvw (pairStrEnv x (unaryWord u)) = s₁ := by
        simp [ρvw, NumTerm.eval, updateEnv, hne]
      have hw_eq : (NumTerm.var wVar).eval ρvw (pairStrEnv x (unaryWord u)) = s₂ := by simp [ρvw, NumTerm.eval]
      have hl1 : (NumTerm.len 1).eval ρvw (pairStrEnv x (unaryWord u)) = u := by
        simp [NumTerm.eval, NumTerm.evalLen, hulen]
      refine ⟨by simpa [hulen] using hu, ⟨by simpa [hulen] using hu, by rw [pairStrEnv_one, hulen]⟩,
        Or.inr ⟨s₁, by change s₁ < I.mTerm.eval _ _ + 1; rw [hm_eq]; exact Nat.lt_succ_of_le (I.succ_le x u),
          s₂, by change s₂ < I.mTerm.eval _ _ + 1; rw [hm_eq]; exact Nat.lt_succ_of_le (I.succ_le x s₁),
          by dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp [hulen, hlt],
          by dsimp only [NumTerm.eval, NumTerm.evalLen, updateEnv]; simp [hle],
          (I.sat_isSuccForm (.len 1) (.var vVar) ρvw x (unaryWord u)
            (by rw [hm_eq, hl1]; exact hu) (by rw [hm_eq, hv_eq]; exact I.succ_le x u)).mpr
            (by rw [hv_eq, hl1]),
          (I.sat_isSuccForm (.var vVar) (.var wVar) ρvw x (unaryWord u)
            (by rw [hm_eq, hv_eq]; exact I.succ_le x u)
            (by rw [hm_eq, hw_eq]; exact I.succ_le x s₁)).mpr (by rw [hv_eq, hw_eq])⟩⟩

/-- Choice-free witness finder for `BoundedIterInstance`. -/
def BoundedIterInstance.findWitness (I : BoundedIterInstance) (x : Word) : Word :=
  if I.succ x 0 = 0 then unaryWord 0
  else unaryWord (findMaxSat (fun u => decide (u < I.succ x u))
    (I.mTerm.eval zeroNumEnv (pairStrEnv x [])))

/-- Choice-free totality of `BoundedIterInstance` in the standard model. -/
theorem BoundedIterInstance.total (I : BoundedIterInstance) :
    I.toSearchProblem.IsTotal := by
  intro x
  refine ⟨I.findWitness x, ?_⟩
  rw [I.Sol_iff]
  dsimp only [BoundedIterInstance.findWitness]
  split_ifs with h0
  · exact ⟨0, Nat.zero_le _, rfl, Or.inl ⟨rfl, h0⟩⟩
  · have hpos : decide (0 < I.succ x 0) = true := decide_eq_true (Nat.pos_of_ne_zero h0)
    set m := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
    set u := findMaxSat (fun k => decide (k < I.succ x k)) m
    rcases findMaxSat_spec (fun k => decide (k < I.succ x k)) hpos m with ⟨hu_lt, hmax⟩
    have hu_le : u ≤ m := findMaxSat_le _ m
    have hlt : u < I.succ x u := of_decide_eq_true hu_lt
    have hv_le : I.succ x u ≤ m := I.succ_le x u
    have hnot : decide (I.succ x u < I.succ x (I.succ x u)) = false :=
      hmax (I.succ x u) hlt hv_le
    have hle : I.succ x (I.succ x u) ≤ I.succ x u := by
      have := decide_eq_false_iff_not.mp hnot
      omega
    exact ⟨u, hu_le, rfl, Or.inr ⟨hlt, hle⟩⟩

/-- Matrix successor relation `v = firstSatFrom (matEdge Z m u) 0 m` in `SigmaB0Form`. -/
def matSuccForm (Z : Nat) (mT uT vT : NumTerm) (wVar : Nat) : SigmaB0Form :=
  .and (.le vT mT)
    (.or
      (.and (.lt vT mT)
        (.and (matEdgeForm Z mT uT vT) (.bAll wVar vT (.neg (matEdgeForm Z mT uT (.var wVar))))))
      (.and (.eq vT mT) (.bAll wVar mT (.neg (matEdgeForm Z mT uT (.var wVar))))))

/-- String variable bound on `matSuccForm Z mT uT vT wVar`. -/
theorem sigmaB0MaxStrVar_matSuccForm (Z : Nat) (mT uT vT : NumTerm) (wVar : Nat) :
    sigmaB0MaxStrVar (matSuccForm Z mT uT vT wVar) ≤
      max Z (max (numTermMaxStrVar mT) (max (numTermMaxStrVar uT) (numTermMaxStrVar vT))) := by
  have h1 := sigmaB0MaxStrVar_matEdgeForm Z mT uT vT
  have h2 := sigmaB0MaxStrVar_matEdgeForm Z mT uT (.var wVar)
  simp only [numTermMaxStrVar] at h2
  simp only [matSuccForm, sigmaB0MaxStrVar]
  omega

/-- Semantic successor function `matSucc z m u ≤ m` for unary-matrix encodings. -/
def matSucc (z : Word) (m u : Nat) : Nat :=
  firstSatFrom (fun v => OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v)) 0 m

/-- Upper bound `matSucc z m u ≤ m`. -/
theorem matSucc_le (z : Word) (m u : Nat) : matSucc z m u ≤ m := by
  dsimp only [matSucc]; simpa using (firstSatFrom_bounds _ 0 m).2

/-- Semantic correctness of `matSuccForm` when `wVar` is fresh for `mT` and `uT`. -/
theorem sat_matSuccForm (ρ : Nat → Nat) (σ : Nat → Word) (Z : Nat)
    (mT uT vT : NumTerm) (wVar : Nat)
    (hmw : mT.maxVar < wVar) (huw : uT.maxVar < wVar)
    (hv : vT.eval ρ σ ≤ mT.eval ρ σ) :
    satSigmaB0 ρ σ (matSuccForm Z mT uT vT wVar) = true ↔
      vT.eval ρ σ = matSucc (σ Z) (mT.eval ρ σ) (uT.eval ρ σ) := by
  dsimp only [matSuccForm, matSucc]; rw [eq_firstSatFrom_iff]
  set mVal := mT.eval ρ σ; set uVal := uT.eval ρ σ; set vVal := vT.eval ρ σ
  have hedge_v : satSigmaB0 ρ σ (matEdgeForm Z mT uT vT) =
      OracleCircuit.lookup (σ Z) ((mVal + 1) + uVal * (mVal + 1) + vVal) := by
    simp only [satSigmaB0, matEdgeForm, matEdgeIdx, NumTerm.eval, NumTerm.evalLen, mVal, uVal, vVal, Nat.add_assoc]
  have hedge_w : ∀ k, satSigmaB0 (updateEnv ρ wVar k) σ (matEdgeForm Z mT uT (.var wVar)) =
      OracleCircuit.lookup (σ Z) ((mVal + 1) + uVal * (mVal + 1) + k) := fun k => by
    dsimp only [satSigmaB0, matEdgeForm, matEdgeIdx, NumTerm.eval, NumTerm.evalLen]
    rw [evalLen_update_above mT ρ _ wVar k hmw, evalLen_update_above uT ρ _ wVar k huw]
    have hwk : (updateEnv ρ wVar k) wVar = k := by simp [updateEnv]
    simp only [hwk, Nat.add_assoc]; rfl
  simp only [satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, Nat.zero_add, hedge_v, hedge_w]
  constructor
  · rintro ⟨_, ⟨_, he, hall⟩ | ⟨heqm, hall⟩⟩
    · exact ⟨Nat.zero_le _, hv, Or.inl ⟨he, fun k _ hk => hall k hk⟩⟩
    · exact ⟨Nat.zero_le _, hv, Or.inr ⟨heqm, fun k _ hk => hall k hk⟩⟩
  · rintro ⟨_, _, hdisj⟩; refine ⟨hv, ?_⟩
    by_cases hlt : vVal < mVal
    · rcases hdisj with ⟨he, hall⟩ | ⟨heqm, _⟩
      · exact Or.inl ⟨hlt, he, fun k hk => hall k (Nat.zero_le _) hk⟩
      · omega
    · have heqm : vVal = mVal := by omega
      refine Or.inr ⟨heqm, fun k hk => ?_⟩
      rcases hdisj with ⟨_, hall⟩ | ⟨_, hall⟩
      · exact hall k (Nat.zero_le _) (by omega)
      · exact hall k (Nat.zero_le _) hk

/-- Universal `ITER` problem (`iterAC0Problem`): on a valid unary-prefix matrix `Z`
with size `m`, find `u ≤ m` (in unary `1^u`) solving `ITER` for `matSucc Z m`;
on malformed inputs `Z` lacking a unary matrix header, `[]` (`0`) is valid. -/
def iterAC0Problem : AC0SearchProblem :=
  let mVar := 101
  let iVar := 100
  let vVar := 102
  let wVar := 103
  let zVar := 104
  { witLen := .len 0
    witLen_str0 := rfl
    ver :=
      .or
        (.and (.neg (hasUnaryMatrixHeader 0 mVar iVar)) (.eq (.len 1) .zero))
        (.bEx mVar (.len 0)
          (.and (unaryMatrixHeader 0 iVar mVar)
            (.and (isUnaryForm 1 iVar (.var mVar))
              (.or
                (.and (.eq (.len 1) .zero) (matSuccForm 0 (.var mVar) .zero .zero zVar))
                (.bEx vVar (.add (.var mVar) .one)
                  (.bEx wVar (.add (.var mVar) .one)
                    (.and (.lt (.len 1) (.var vVar))
                      (.and (.le (.var wVar) (.var vVar))
                        (.and (matSuccForm 0 (.var mVar) (.len 1) (.var vVar) zVar)
                          (matSuccForm 0 (.var mVar) (.var vVar) (.var wVar) zVar))))))))))
    ver_str01 := by
      have hh := sigmaB0MaxStrVar_hasUnaryMatrixHeader 0 101 100
      have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
      have hi := sigmaB0MaxStrVar_isUnaryForm 1 100 (.var 101)
      have h0 := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) .zero .zero 104
      have h1 := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) (.len 1) (.var 102) 104
      have h2 := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) (.var 102) (.var 103) 104
      simp only [numTermMaxStrVar] at hi h0 h1 h2
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, mVar, iVar, vVar, wVar, zVar]
      omega }

/-- Semantic solution characterization for universal `iterAC0Problem`. -/
theorem iterAC0Problem_Sol_iff (z y : Word) :
    iterAC0Problem.Sol z y = true ↔
      (satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = false ∧ y = []) ∨
        (∃ m < z.length,
          satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true ∧
          ∃ u ≤ m, y = unaryWord u ∧
            ((u = 0 ∧ matSucc z m 0 = 0) ∨
              (u < matSucc z m u ∧ matSucc z m (matSucc z m u) ≤ matSucc z m u))) := by
  dsimp only [AC0SearchProblem.Sol, iterAC0Problem]
  have hhas_str := hasUnaryHeader_congr (pairStrEnv z y) zeroNumEnv z rfl
  have hh_str : ∀ ρ' m, satSigmaB0 (updateEnv ρ' 101 m) (pairStrEnv z y) (unaryMatrixHeader 0 100 101) =
      satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) :=
    fun ρ' m => unaryHeader_congr (pairStrEnv z y) ρ' z m rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0, Bool.or_eq_true,
    Bool.not_eq_true', List.any_eq_true, List.mem_range, satSigmaB0_isUnaryForm, hhas_str]
  have hlen0 : (NumTerm.len 0).eval zeroNumEnv (pairStrEnv z y) = z.length := rfl
  have hlen1 : ∀ ρ', (NumTerm.len 1).eval ρ' (pairStrEnv z y) = y.length := fun _ => rfl
  constructor
  · rintro ⟨_, ⟨hno, hy0⟩ | ⟨m, hm, hhdr, ⟨hle_m, hyu⟩, ⟨h0, hs0⟩ | ⟨v, hv, w, hw, hlt, hlew, hs1, hs2⟩⟩⟩
    · exact Or.inl ⟨hno, List.eq_nil_of_length_eq_zero (by simpa [hlen1, NumTerm.eval, NumTerm.evalLen] using hy0)⟩
    · rw [hh_str] at hhdr
      have hsat := (sat_matSuccForm (updateEnv zeroNumEnv 101 m) (pairStrEnv z y) 0
        (.var 101) .zero .zero 104 (by decide) (by decide) (by simp [NumTerm.eval, updateEnv])).mp hs0
      exact Or.inr ⟨m, hlen0 ▸ hm, hhdr, y.length, by simpa [NumTerm.eval, updateEnv] using hle_m, hyu,
        Or.inl ⟨by simpa [hlen1, NumTerm.eval, NumTerm.evalLen] using h0,
          by simpa [NumTerm.eval, updateEnv, pairStrEnv] using hsat.symm⟩⟩
    · rw [hh_str] at hhdr
      have hv' : v ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hv)
      have hw' : w ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hw)
      set ρvw := updateEnv (updateEnv (updateEnv zeroNumEnv 101 m) 102 v) 103 w
      have h1' := (sat_matSuccForm ρvw (pairStrEnv z y) 0 (.var 101) (.len 1) (.var 102) 104
        (by decide) (by decide) (by simpa [ρvw, NumTerm.eval, updateEnv] using hv')).mp hs1
      have h2' := (sat_matSuccForm ρvw (pairStrEnv z y) 0 (.var 101) (.var 102) (.var 103) 104
        (by decide) (by decide) (by simpa [ρvw, NumTerm.eval, updateEnv] using hw')).mp hs2
      simp only [ρvw, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, Nat.reduceEqDiff,
        ite_false, ite_true] at h1' h2' hlt hlew
      exact Or.inr ⟨m, hlen0 ▸ hm, hhdr, y.length, by simpa [NumTerm.eval, updateEnv] using hle_m, hyu,
        Or.inr (by rw [← h1', ← h2']; exact ⟨hlt, hlew⟩)⟩
  · rintro (⟨hno, rfl⟩ | ⟨m, hm, hhdr, u, hu, rfl, ⟨rfl, hs0⟩ | ⟨hlt, hle⟩⟩)
    · exact ⟨by simp [hlen0], Or.inl ⟨hno, rfl⟩⟩
    · exact ⟨by simp [hlen0, unaryWord_length], Or.inr ⟨m, hlen0 ▸ hm, hh_str zeroNumEnv m ▸ hhdr,
        ⟨by simp [NumTerm.eval, updateEnv], rfl⟩, Or.inl ⟨rfl, (sat_matSuccForm _ (pairStrEnv z (unaryWord 0)) 0
          (.var 101) .zero .zero 104 (by decide) (by decide) (by simp [NumTerm.eval, updateEnv])).mpr
          (by simpa [NumTerm.eval, updateEnv, pairStrEnv] using hs0.symm)⟩⟩⟩
    · have hulen : (unaryWord u).length = u := unaryWord_length u
      exact ⟨by simp [hlen0, hulen]; omega, Or.inr ⟨m, hlen0 ▸ hm, hh_str zeroNumEnv m ▸ hhdr,
        ⟨by simpa [NumTerm.eval, updateEnv, hulen] using hu, by simp [hulen]⟩,
        Or.inr ⟨matSucc z m u, by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le (matSucc_le z m u),
          matSucc z m (matSucc z m u),
          by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le (matSucc_le z m _),
          by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, hulen] using hlt,
          by simpa [NumTerm.eval, updateEnv] using hle,
          (sat_matSuccForm _ (pairStrEnv z (unaryWord u)) 0 (.var 101) (.len 1) (.var 102) 104 (by decide)
            (by decide) (by simpa [NumTerm.eval, updateEnv] using matSucc_le z m u)).mpr
            (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv, hulen, pairStrEnv]),
          (sat_matSuccForm _ (pairStrEnv z (unaryWord u)) 0 (.var 101) (.var 102) (.var 103) 104 (by decide)
            (by decide) (by simpa [NumTerm.eval, updateEnv] using matSucc_le z m (matSucc z m u))).mpr
            (by simp [NumTerm.eval, updateEnv, pairStrEnv])⟩⟩⟩

/-- Choice-free totality of universal `iterAC0Problem`. -/
theorem iterAC0Problem_total : iterAC0Problem.IsTotal := by
  intro z
  by_cases hhas : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true
  · rcases (hasUnaryHeader_iff z).mp hhas with ⟨m, hm', hhdr⟩
    by_cases h0 : matSucc z m 0 = 0
    · exact ⟨unaryWord 0, (iterAC0Problem_Sol_iff _ _).mpr <|
        Or.inr ⟨m, hm', hhdr, 0, Nat.zero_le _, rfl, Or.inl ⟨rfl, h0⟩⟩⟩
    · set u := findMaxSat (fun k => decide (k < matSucc z m k)) m
      rcases findMaxSat_spec (fun k => decide (k < matSucc z m k))
        (decide_eq_true (Nat.pos_of_ne_zero h0)) m with ⟨hu_lt, hmax⟩
      have hnot := hmax (matSucc z m u) (of_decide_eq_true hu_lt) (matSucc_le z m u)
      exact ⟨unaryWord u, (iterAC0Problem_Sol_iff _ _).mpr <| Or.inr ⟨m, hm', hhdr, u, findMaxSat_le _ m, rfl,
        Or.inr ⟨of_decide_eq_true hu_lt, Nat.le_of_not_lt (decide_eq_false_iff_not.mp hnot)⟩⟩⟩
  · exact ⟨[], (iterAC0Problem_Sol_iff _ _).mpr <| Or.inl ⟨Bool.eq_false_iff.mpr hhas, rfl⟩⟩

/-- Every `BoundedIterInstance` `AC⁰`-many-one reduces to universal `iterAC0Problem`. -/
def boundedIter_reduces_to_universalIter (I : BoundedIterInstance) :
    AC0ManyOneReduces I.toSearchProblem iterAC0Problem where
  instMap := strDefToAC0StrFn (packMatrixStrDef I.mTerm I.uVar I.vVar I.edgeForm)
  instMap_str0 := by
    rw [strDefToAC0StrFn_maxStrVar]
    exact strDefMaxStrVar_packMatrix I.mTerm I.uVar I.vVar I.edgeForm I.mTerm_str0 I.edgeForm_str0
  witMap := idStrFn 1
  witMap_str01 := by simp
  correct := by
    intro x y' hq; simp only [idStrFn_eval, pairStrEnv_one]; rw [strDefToAC0StrFn_eval] at hq
    let mVal := I.mTerm.eval zeroNumEnv (pairStrEnv x [])
    let z := (packMatrixStrDef I.mTerm I.uVar I.vVar I.edgeForm).eval zeroNumEnv (pairStrEnv x [])
    have hhdr := packMatrix_header I.mTerm I.uVar I.vVar I.edgeForm x
    have hm_lt : mVal < z.length := by
      dsimp only [z, packMatrixStrDef, SigmaB0StrDef.eval, NumTerm.eval, NumTerm.evalLen, mVal]; simp; omega
    rw [iterAC0Problem_Sol_iff] at hq
    rcases hq with ⟨hbad, _⟩ | ⟨m, _, hhdr_m, u, hu, rfl, hdisj⟩
    · rw [(hasUnaryHeader_iff z).mpr ⟨mVal, hm_lt, hhdr⟩] at hbad; cases hbad
    · have hmeq : m = mVal := unaryMatrixHeader_unique zeroNumEnv (pairStrEnv z []) 0 100 101 (by decide) hhdr_m hhdr
      subst hmeq
      have hsucc_eq : ∀ a ≤ mVal, matSucc z mVal a = I.succ x a := fun a ha =>
        firstSatFrom_congr _ _ 0 mVal fun b _ hb =>
          packMatrix_edge I.mTerm I.uVar I.vVar I.edgeForm I.uv_ne x ha (by omega)
      rw [I.Sol_iff]; refine ⟨u, hu, rfl, ?_⟩
      rcases hdisj with ⟨rfl, hs0⟩ | ⟨hlt, hle⟩
      · exact Or.inl ⟨rfl, hsucc_eq 0 (Nat.zero_le _) ▸ hs0⟩
      · have hsu := hsucc_eq u hu; have hssu := hsucc_eq (I.succ x u) (I.succ_le x u)
        rw [← hsu]; rw [← hsu] at hssu; rw [← hssu]; exact Or.inr ⟨hlt, hle⟩

/-- Canonical `SoD` (Sink of DAG) search instance (`SoDAC0Instance`) on `[0, m]`: edges
are strictly forward pairs `u < v ∧ edgeForm(u, v)`. -/
structure SoDAC0Instance where
  mTerm : NumTerm
  mTerm_str0 : numTermMaxStrVar mTerm = 0
  mTerm_closed : numTermFreeVarsIn [] mTerm = true
  uVar : Nat
  vVar : Nat
  uv_ne : uVar ≠ vVar
  edgeForm : SigmaB0Form
  edgeForm_str0 : sigmaB0MaxStrVar edgeForm = 0
  edgeForm_closed : sigmaB0FreeVarsIn [uVar, vVar] edgeForm = true

/-- Evaluates the underlying candidate edge predicate `edgeForm(u, v)` for `SoDAC0Instance`. -/
def SoDAC0Instance.edge (S : SoDAC0Instance) (x : Word) (u v : Nat) : Bool :=
  satSigmaB0 (updateEnv (updateEnv zeroNumEnv S.uVar u) S.vVar v) (pairStrEnv x []) S.edgeForm

/-- Compiles `SoDAC0Instance` to an `AC0SearchProblem`. -/
def SoDAC0Instance.toSearchProblem (S : SoDAC0Instance) : AC0SearchProblem :=
  let vVar := max S.mTerm.maxVar (max S.edgeForm.maxVar (max S.uVar S.vVar)) + 1
  let wVar := vVar + 1
  let e_0v := (S.edgeForm.substNum S.uVar .zero).substNum S.vVar (.var vVar)
  let e_w1 := (S.edgeForm.substNum S.uVar (.var wVar)).substNum S.vVar (.len 1)
  let e_1v := (S.edgeForm.substNum S.uVar (.len 1)).substNum S.vVar (.var vVar)
  { witLen := S.mTerm
    witLen_str0 := S.mTerm_str0
    ver :=
      .and (isUnaryForm 1 0 S.mTerm)
        (.or
          (.and (.eq (.len 1) .zero)
            (.bAll vVar (.add S.mTerm .one) (.neg (.and (.lt .zero (.var vVar)) e_0v))))
          (.and (.lt .zero (.len 1))
            (.and
              (.bEx wVar (.len 1) e_w1)
              (.bAll vVar (.add S.mTerm .one) (.neg (.and (.lt (.len 1) (.var vVar)) e_1v))))))
    ver_str01 := by
      have hu := sigmaB0MaxStrVar_isUnaryForm 1 0 S.mTerm
      have h0u := sigmaB0MaxStrVar_substNum S.edgeForm S.uVar .zero
      have h0v := sigmaB0MaxStrVar_substNum (S.edgeForm.substNum S.uVar .zero) S.vVar (.var vVar)
      have hwu := sigmaB0MaxStrVar_substNum S.edgeForm S.uVar (.var wVar)
      have hwv := sigmaB0MaxStrVar_substNum (S.edgeForm.substNum S.uVar (.var wVar)) S.vVar (.len 1)
      have h1u := sigmaB0MaxStrVar_substNum S.edgeForm S.uVar (.len 1)
      have h1v := sigmaB0MaxStrVar_substNum (S.edgeForm.substNum S.uVar (.len 1)) S.vVar (.var vVar)
      simp only [S.edgeForm_str0, numTermMaxStrVar, S.mTerm_str0] at hu h0u h0v hwu hwv h1u h1v
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, S.mTerm_str0, e_0v, e_w1, e_1v]
      omega }

/-- Semantic solution characterization for `SoDAC0Instance.toSearchProblem`. -/
theorem SoDAC0Instance.Sol_iff (S : SoDAC0Instance) (x y : Word) :
    S.toSearchProblem.Sol x y = true ↔
      ∃ u ≤ S.mTerm.eval zeroNumEnv (pairStrEnv x []),
        y = unaryWord u ∧
          ((u = 0 ∧ ∀ v ≤ S.mTerm.eval zeroNumEnv (pairStrEnv x []), 0 < v → S.edge x 0 v = false) ∨
            (0 < u ∧ (∃ w < u, S.edge x w u = true) ∧
              (∀ v ≤ S.mTerm.eval zeroNumEnv (pairStrEnv x []), u < v → S.edge x u v = false))) := by
  dsimp only [AC0SearchProblem.Sol, SoDAC0Instance.toSearchProblem]
  set vVar := max S.mTerm.maxVar (max S.edgeForm.maxVar (max S.uVar S.vVar)) + 1
  set wVar := vVar + 1
  let mVal := S.mTerm.eval zeroNumEnv (pairStrEnv x [])
  have hm_eq : ∀ ρ' w', S.mTerm.eval ρ' (pairStrEnv x w') = mVal := fun ρ' w' =>
    numTerm_closed_eval_pair S.mTerm S.mTerm_str0 S.mTerm_closed ρ' x w'
  have hedge_sub : ∀ (uT vT : NumTerm) (ρ' : Nat → Nat),
      (uT = .zero ∨ uT = .len 1 ∨ uT = .var wVar) →
      satSigmaB0 ρ' (pairStrEnv x y) ((S.edgeForm.substNum S.uVar uT).substNum S.vVar vT) =
        S.edge x (uT.eval ρ' (pairStrEnv x y)) (vT.eval ρ' (pairStrEnv x y)) := by
    intro uT vT ρ' hu_shape; dsimp only [SoDAC0Instance.edge]
    rw [satSigmaB0_substNum S.vVar vT, satSigmaB0_substNum S.uVar uT,
      satSigmaB0_congr_str _ (pairStrEnv x y) (pairStrEnv x []) S.edgeForm fun q hq => by
        have : q = 0 := by rw [S.edgeForm_str0] at hq; omega
        subst this; rfl]
    refine satSigmaB0_freeVarsIn_congr (pairStrEnv x []) S.edgeForm [S.uVar, S.vVar] _ _
      S.edgeForm_closed fun z hz => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    have hu_upd : uT.eval (updateEnv ρ' S.vVar (vT.eval ρ' (pairStrEnv x y))) (pairStrEnv x y) =
        uT.eval ρ' (pairStrEnv x y) := by
      rcases hu_shape with rfl | rfl | rfl <;>
        simp [NumTerm.eval, NumTerm.evalLen, updateEnv, show wVar ≠ S.vVar by omega]
    rcases hz with rfl | rfl
    · simp only [updateEnv, S.uv_ne, ite_false, ite_true, hu_upd]
    · simp only [updateEnv, S.uv_ne.symm, ite_true, ite_false]
  simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0_isUnaryForm, satSigmaB0,
    Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true, List.any_eq_true, List.mem_range, hm_eq]
  have he_0v : ∀ v, satSigmaB0 (updateEnv zeroNumEnv vVar v) (pairStrEnv x y)
      ((S.edgeForm.substNum S.uVar .zero).substNum S.vVar (.var vVar)) = S.edge x 0 v := fun v => by
    rw [hedge_sub .zero (.var vVar) _ (Or.inl rfl)]; simp [NumTerm.eval, updateEnv]
  have he_w1 : ∀ w, satSigmaB0 (updateEnv zeroNumEnv wVar w) (pairStrEnv x y)
      ((S.edgeForm.substNum S.uVar (.var wVar)).substNum S.vVar (.len 1)) = S.edge x w y.length := fun w => by
    rw [hedge_sub (.var wVar) (.len 1) _ (Or.inr (Or.inr rfl))]
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv]
  have he_1v : ∀ v, satSigmaB0 (updateEnv zeroNumEnv vVar v) (pairStrEnv x y)
      ((S.edgeForm.substNum S.uVar (.len 1)).substNum S.vVar (.var vVar)) = S.edge x y.length v := fun v => by
    rw [hedge_sub (.len 1) (.var vVar) _ (Or.inr (Or.inl rfl))]
    simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv]
  constructor
  · rintro ⟨_, ⟨hle, hyu⟩, ⟨h0, hall⟩ | ⟨hpos, ⟨w, hw, he⟩, hall⟩⟩
    · refine ⟨y.length, hle, hyu,
        Or.inl ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using h0, fun v hv h0v => ?_⟩⟩
      rcases Bool.and_eq_false_iff.mp
          (hall v (by change v < S.mTerm.eval _ _ + 1; rw [hm_eq]; omega)) with hbad | hres
      · simp [NumTerm.eval, updateEnv, h0v] at hbad
      · exact he_0v v ▸ hres
    · rw [he_w1] at he
      refine ⟨y.length, hle, hyu, Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hpos,
        ⟨w, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hw, he⟩, fun v hv huv => ?_⟩⟩
      rcases Bool.and_eq_false_iff.mp
          (hall v (by change v < S.mTerm.eval _ _ + 1; rw [hm_eq]; omega)) with hbad | hres
      · simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, huv] at hbad
      · exact he_1v v ▸ hres
  · rintro ⟨u, hu, rfl, ⟨rfl, hall⟩ | ⟨hpos, ⟨w, hw, he⟩, hall⟩⟩
    · refine ⟨by simp [unaryWord_length], ⟨by simp [unaryWord_length], by simp [unaryWord_length]⟩,
        Or.inl ⟨by simp [NumTerm.eval, NumTerm.evalLen, pairStrEnv, unaryWord], fun v hv => ?_⟩⟩
      rw [Bool.and_eq_false_iff, he_0v v]
      exact if h0v : 0 < v then Or.inr (hall v (Nat.lt_succ_iff.mp hv) h0v)
        else Or.inl (by simp [NumTerm.eval, updateEnv, h0v])
    · have hulen : (unaryWord u).length = u := unaryWord_length u
      refine ⟨by simpa [hulen] using hu, ⟨by simpa [hulen] using hu, by rw [pairStrEnv_one, hulen]⟩,
        Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv, hulen] using hpos,
          ⟨w, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hulen] using hw,
            by rw [he_w1, hulen]; exact he⟩, fun v hv => ?_⟩⟩
      rw [Bool.and_eq_false_iff, he_1v v, hulen]
      exact if huv : u < v then Or.inr (hall v (Nat.lt_succ_iff.mp (hm_eq _ _ ▸ hv)) huv)
        else Or.inl (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hulen, huv])

/-- Choice-free sink finder for `SoDAC0Instance`. -/
def SoDAC0Instance.findSink (S : SoDAC0Instance) (x : Word) : Word :=
  let m := S.mTerm.eval zeroNumEnv (pairStrEnv x [])
  let hasIn : Nat → Bool := fun u =>
    if u = 0 then true
    else (List.range u).any fun w => S.edge x w u
  if (List.range (m + 1)).any (fun v => decide (0 < v) && S.edge x 0 v) then
    unaryWord (findMaxSat hasIn m)
  else unaryWord 0

private theorem findMaxSink_spec (m : Nat) (edge : Nat → Nat → Bool) :
    let hasIn : Nat → Bool := fun u => if u = 0 then true else (List.range u).any fun w => edge w u
    let u := if (List.range (m + 1)).any (fun v => decide (0 < v) && edge 0 v) then findMaxSat hasIn m else 0
    u ≤ m ∧ ((u = 0 ∧ ∀ v ≤ m, 0 < v → edge 0 v = false) ∨
      (0 < u ∧ (∃ w < u, edge w u = true) ∧ (∀ v ≤ m, u < v → edge u v = false))) := by
  intro hasIn u
  by_cases h0 : (List.range (m + 1)).any (fun v => decide (0 < v) && edge 0 v) = true
  · let u' := findMaxSat hasIn m
    have hu_eq : u = u' := ite_eq_left_iff.mpr fun hf => absurd h0 hf
    rw [hu_eq]; rcases findMaxSat_spec hasIn rfl m with ⟨hu_in, hmax⟩
    have hu_le : u' ≤ m := findMaxSat_le _ m
    rcases List.any_eq_true.mp h0 with ⟨v₀, hv₀, hve₀⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at hve₀
    have hv₀_le : v₀ ≤ m := Nat.lt_succ_iff.mp (List.mem_range.mp hv₀)
    have hu_pos : 0 < u' := by
      by_contra hnu; have hbad := hmax v₀ (by omega) hv₀_le
      dsimp only [hasIn] at hbad; rw [ite_eq_right_iff.mpr (fun hz => by omega), List.any_eq_false] at hbad
      exact absurd hve₀.2 (hbad 0 (List.mem_range.mpr hve₀.1))
    have hu_wit : ∃ w < u', edge w u' = true := by
      have hu' : hasIn u' = true := hu_in
      dsimp only [hasIn] at hu'
      rw [ite_eq_right_iff.mpr (fun hz => absurd hz (Nat.ne_of_gt hu_pos)), List.any_eq_true] at hu'
      rcases hu' with ⟨w, hw, he⟩; exact ⟨w, List.mem_range.mp hw, he⟩
    refine ⟨hu_le, Or.inr ⟨hu_pos, hu_wit, fun v hv huv => ?_⟩⟩
    have hfalse := hmax v huv hv
    dsimp only [hasIn] at hfalse; rw [ite_eq_right_iff.mpr (fun hz => by omega), List.any_eq_false] at hfalse
    exact Bool.eq_false_iff.mpr (hfalse u' (List.mem_range.mpr huv))
  · have hu_eq : u = 0 := ite_eq_right_iff.mpr fun ht => absurd ht h0
    have hfalse := List.any_eq_false.mp (Bool.eq_false_iff.mpr h0)
    refine ⟨by omega, Or.inl ⟨hu_eq, fun v hv h0v => ?_⟩⟩
    have hn := hfalse v (List.mem_range.mpr (Nat.lt_succ_of_le hv))
    rw [Bool.and_eq_true, decide_eq_true_eq] at hn; exact Bool.eq_false_iff.mpr fun he => hn ⟨h0v, he⟩

/-- Choice-free totality of `SoDAC0Instance` in the standard model. -/
theorem SoDAC0Instance.total (S : SoDAC0Instance) : S.toSearchProblem.IsTotal := by
  intro x; refine ⟨S.findSink x, ?_⟩; rw [S.Sol_iff]
  rcases findMaxSink_spec (S.mTerm.eval zeroNumEnv (pairStrEnv x [])) (S.edge x) with ⟨hle, hdisj⟩
  exact ⟨_, hle, by dsimp only [SoDAC0Instance.findSink]; split_ifs <;> rfl, hdisj⟩

/-- Universal `SoD` (Sink of DAG) problem (`sodAC0Problem`) on unary-prefix matrices. -/
def sodAC0Problem : AC0SearchProblem :=
  let mVar := 101
  let iVar := 100
  let vVar := 102
  let wVar := 103
  { witLen := .len 0
    witLen_str0 := rfl
    ver :=
      .or
        (.and (.neg (hasUnaryMatrixHeader 0 mVar iVar)) (.eq (.len 1) .zero))
        (.bEx mVar (.len 0)
          (.and (unaryMatrixHeader 0 iVar mVar)
            (.and (isUnaryForm 1 iVar (.var mVar))
              (.or
                (.and (.eq (.len 1) .zero)
                  (.bAll vVar (.add (.var mVar) .one)
                    (.neg (.and (.lt .zero (.var vVar)) (matEdgeForm 0 (.var mVar) .zero (.var vVar))))))
                (.and (.lt .zero (.len 1))
                  (.and
                    (.bEx wVar (.len 1) (matEdgeForm 0 (.var mVar) (.var wVar) (.len 1)))
                    (.bAll vVar (.add (.var mVar) .one)
                      (.neg (.and (.lt (.len 1) (.var vVar))
                        (matEdgeForm 0 (.var mVar) (.len 1) (.var vVar)))))))))))
    ver_str01 := by
      have hh := sigmaB0MaxStrVar_hasUnaryMatrixHeader 0 101 100
      have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
      have hi := sigmaB0MaxStrVar_isUnaryForm 1 100 (.var 101)
      have he0 := sigmaB0MaxStrVar_matEdgeForm 0 (.var 101) .zero (.var 102)
      have he1 := sigmaB0MaxStrVar_matEdgeForm 0 (.var 101) (.var 103) (.len 1)
      have he2 := sigmaB0MaxStrVar_matEdgeForm 0 (.var 101) (.len 1) (.var 102)
      simp only [numTermMaxStrVar] at hi he0 he1 he2
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, mVar, iVar, vVar, wVar]
      omega }

/-- Semantic solution characterization for universal `sodAC0Problem`. -/
theorem sodAC0Problem_Sol_iff (z y : Word) :
    sodAC0Problem.Sol z y = true ↔
      (satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = false ∧ y = []) ∨
        (∃ m < z.length,
          satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true ∧
          ∃ u ≤ m, y = unaryWord u ∧
            ((u = 0 ∧ ∀ v ≤ m, 0 < v → OracleCircuit.lookup z ((m + 1) + v) = false) ∨
              (0 < u ∧ (∃ w < u, OracleCircuit.lookup z ((m + 1) + w * (m + 1) + u) = true) ∧
                (∀ v ≤ m, u < v → OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v) = false)))) := by
  dsimp only [AC0SearchProblem.Sol, sodAC0Problem]
  have hhas_str := hasUnaryHeader_congr (pairStrEnv z y) zeroNumEnv z rfl
  have hh_str : ∀ ρ' m, satSigmaB0 (updateEnv ρ' 101 m) (pairStrEnv z y) (unaryMatrixHeader 0 100 101) =
      satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) :=
    fun ρ' m => unaryHeader_congr (pairStrEnv z y) ρ' z m rfl
  simp only [Bool.and_eq_true, decide_eq_true_eq, satSigmaB0, Bool.or_eq_true,
    Bool.not_eq_true', List.all_eq_true, List.any_eq_true, List.mem_range, satSigmaB0_isUnaryForm, hhas_str]
  have hlen0 : (NumTerm.len 0).eval zeroNumEnv (pairStrEnv z y) = z.length := rfl
  have he_0v : ∀ m v, satSigmaB0 (updateEnv (updateEnv zeroNumEnv 101 m) 102 v) (pairStrEnv z y)
      (matEdgeForm 0 (.var 101) .zero (.var 102)) = OracleCircuit.lookup z ((m + 1) + v) := fun m v => by
    simp [satSigmaB0, matEdgeForm, matEdgeIdx, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv]
  have he_w1 : ∀ m w, satSigmaB0 (updateEnv (updateEnv zeroNumEnv 101 m) 103 w) (pairStrEnv z y)
      (matEdgeForm 0 (.var 101) (.var 103) (.len 1)) =
      OracleCircuit.lookup z ((m + 1) + w * (m + 1) + y.length) := fun m w => by
    simp [satSigmaB0, matEdgeForm, matEdgeIdx, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, Nat.add_assoc]
  have he_1v : ∀ m v, satSigmaB0 (updateEnv (updateEnv zeroNumEnv 101 m) 102 v) (pairStrEnv z y)
      (matEdgeForm 0 (.var 101) (.len 1) (.var 102)) =
      OracleCircuit.lookup z ((m + 1) + y.length * (m + 1) + v) := fun m v => by
    simp [satSigmaB0, matEdgeForm, matEdgeIdx, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, Nat.add_assoc]
  constructor
  · rintro ⟨_, ⟨hno, hy0⟩ | ⟨m, hm, hhdr, ⟨hle_m, hyu⟩, ⟨h0, hall⟩ | ⟨hpos, ⟨w, hw, he⟩, hall⟩⟩⟩
    · exact Or.inl ⟨hno, List.eq_nil_of_length_eq_zero (by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hy0)⟩
    · rw [hh_str] at hhdr
      refine Or.inr ⟨m, hlen0 ▸ hm, hhdr, y.length, by simpa [NumTerm.eval, updateEnv] using hle_m, hyu,
        Or.inl ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using h0, fun v hv h0v => ?_⟩⟩
      rcases Bool.and_eq_false_iff.mp
          (hall v (by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hv)) with hbad | hres
      · simp [NumTerm.eval, updateEnv, h0v] at hbad
      · exact he_0v m v ▸ hres
    · rw [hh_str] at hhdr; rw [he_w1] at he
      refine Or.inr ⟨m, hlen0 ▸ hm, hhdr, y.length, by simpa [NumTerm.eval, updateEnv] using hle_m, hyu,
        Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hpos,
          ⟨w, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hw, he⟩,
          fun v hv huv => ?_⟩⟩
      rcases Bool.and_eq_false_iff.mp
          (hall v (by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hv)) with hbad | hres
      · simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, huv] at hbad
      · exact he_1v m v ▸ hres
  · rintro (⟨hno, rfl⟩ | ⟨m, hm, hhdr, u, hu, rfl, ⟨rfl, hall⟩ | ⟨hpos, ⟨w, hw, he⟩, hall⟩⟩)
    · exact ⟨by simp [hlen0], Or.inl ⟨hno, rfl⟩⟩
    · refine ⟨by simp [hlen0, unaryWord_length], Or.inr ⟨m, by simpa [hlen0] using hm,
        hh_str zeroNumEnv m ▸ hhdr, ⟨by simp [NumTerm.eval, updateEnv], by simp [unaryWord_length]⟩,
        Or.inl ⟨by simp [NumTerm.eval, NumTerm.evalLen, pairStrEnv, unaryWord], fun v hv => ?_⟩⟩⟩
      have hv' : v ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hv)
      rw [Bool.and_eq_false_iff, he_0v m v]
      exact if h0v : 0 < v then Or.inr (hall v hv' h0v) else Or.inl (by simp [NumTerm.eval, updateEnv, h0v])
    · have hulen : (unaryWord u).length = u := unaryWord_length u
      refine ⟨by simpa [hlen0, hulen] using Nat.le_trans hu (by omega), Or.inr ⟨m, by simpa [hlen0] using hm,
        hh_str zeroNumEnv m ▸ hhdr, ⟨by simpa [NumTerm.eval, updateEnv, hulen] using hu, by simp [hulen]⟩,
        Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv, hulen] using hpos,
          ⟨w, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hulen] using hw,
            by rw [he_w1, hulen]; exact he⟩, fun v hv => ?_⟩⟩⟩
      have hv' : v ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hv)
      rw [Bool.and_eq_false_iff, he_1v m v, hulen]
      exact if huv : u < v then Or.inr (hall v hv' huv)
        else Or.inl (by simp [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hulen, huv])

/-- Choice-free totality of universal `sodAC0Problem`. -/
theorem sodAC0Problem_total : sodAC0Problem.IsTotal := by
  intro z
  by_cases hhas : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true
  · rcases (hasUnaryHeader_iff z).mp hhas with ⟨m, hm', hhdr⟩
    rcases findMaxSink_spec m (fun u v => OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v)) with ⟨hle, hdisj⟩
    refine ⟨unaryWord _, (sodAC0Problem_Sol_iff _ _).mpr <| Or.inr ⟨m, hm', hhdr, _, hle, rfl, ?_⟩⟩
    simpa only [Nat.zero_mul, Nat.add_zero] using hdisj
  · exact ⟨[], (sodAC0Problem_Sol_iff _ _).mpr <| Or.inl ⟨Bool.eq_false_iff.mpr hhas, rfl⟩⟩

/-- Instance translation from `iterAC0Problem` to `sodAC0Problem`. -/
private def iterToSodStrDef : SigmaB0StrDef :=
  { lenTerm := .len 0
    bitVar := 105
    bitForm :=
      .bEx 101 (.len 0)
        (.and (unaryMatrixHeader 0 100 101)
          (.or (.lt (.var 105) (.var 101))
            (.bEx 102 (.add (.var 101) .one) (.bEx 103 (.add (.var 101) .one)
              (.and (.eq (.var 105) (matEdgeIdx (.var 101) (.var 102) (.var 103)))
                (.and (.lt (.var 102) (.var 103))
                  (matSuccForm 0 (.var 101) (.var 102) (.var 103) 104))))))) }

/-- `ITER ≤_{AC⁰} SoD`: universal `iterAC0Problem` `AC⁰`-many-one reduces to `sodAC0Problem`. -/
def iter_reduces_to_sod : AC0ManyOneReduces iterAC0Problem sodAC0Problem where
  instMap := strDefToAC0StrFn iterToSodStrDef
  instMap_str0 := by
    rw [strDefToAC0StrFn_maxStrVar]
    have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
    have hs := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) (.var 102) (.var 103) 104
    simp only [numTermMaxStrVar] at hs
    simp only [iterToSodStrDef, strDefMaxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar, matEdgeIdx]; omega
  witMap :=
    { maxLen := .len 1, lenVar := 0, bitVar := 0, bitForm := .const true
      lenForm := .bEx 101 (.len 0)
        (.and (unaryMatrixHeader 0 100 101) (matSuccForm 0 (.var 101) (.var 0) (.len 1) 104)) }
  witMap_str01 := by
    have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
    have hs := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) (.var 0) (.len 1) 104
    simp only [numTermMaxStrVar] at hs
    simp only [AC0StrFn.maxStrVar, numTermMaxStrVar, sigmaB0MaxStrVar]; omega
  correct := by
    intro z y' hq; rw [strDefToAC0StrFn_eval] at hq
    let z' := iterToSodStrDef.eval zeroNumEnv (pairStrEnv z [])
    have hz'_len : z'.length = z.length := by dsimp only [z', iterToSodStrDef]; rw [SigmaB0StrDef.eval_length]; rfl
    change sodAC0Problem.Sol z' y' = true at hq; rw [sodAC0Problem_Sol_iff] at hq; rw [iterAC0Problem_Sol_iff]
    by_cases hhas : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true
    · rcases (hasUnaryHeader_iff z).mp hhas with ⟨m, hm', hhdr⟩
      have hz'_bit : ∀ k < z.length, OracleCircuit.lookup z' k =
          decide (k < m ∨ ∃ u ≤ m, ∃ v ≤ m, k = (m + 1) + u * (m + 1) + v ∧ u < v ∧ v = matSucc z m u) := by
        intro k hk
        have hk_len : k < iterToSodStrDef.lenTerm.eval zeroNumEnv (pairStrEnv z []) := by
          simpa [iterToSodStrDef, NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hk
        dsimp only [z']; rw [SigmaB0StrDef.eval_lookup, decide_eq_true hk_len, Bool.true_and]
        apply Bool.eq_iff_iff.mpr; dsimp only [iterToSodStrDef, satSigmaB0]
        simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨m₁, _, hhdr₁, hkt | ⟨u, hu, v, hv, hk_eq, huv, hms⟩⟩
          · rw [unaryHeader_uniq (pairStrEnv z []) _ z rfl hhdr₁ hhdr] at hkt
            exact Or.inl (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hkt)
          · rw [unaryHeader_uniq (pairStrEnv z []) _ z rfl hhdr₁ hhdr] at hu hv hk_eq hms
            have hu' : u ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hu)
            have hv' : v ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hv)
            have hsat_v := (sat_matSuccForm _ (pairStrEnv z []) 0 (.var 101) (.var 102) (.var 103) 104
              (by decide) (by decide) (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hv')).mp hms
            exact Or.inr ⟨u, hu', v, hv',
              by simpa [matEdgeIdx, NumTerm.eval, NumTerm.evalLen, updateEnv, Nat.add_assoc] using hk_eq,
              by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using huv,
              by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hsat_v⟩
        · rintro (hlt | ⟨u, hu, v, hv, hk_eq, huv, hms⟩)
          · exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm',
              (unaryHeader_congr (pairStrEnv z []) _ z m rfl).trans hhdr,
              Or.inl (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hlt)⟩
          · exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm',
              (unaryHeader_congr (pairStrEnv z []) _ z m rfl).trans hhdr,
              Or.inr ⟨u, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using Nat.lt_succ_of_le hu,
                v, by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using Nat.lt_succ_of_le hv,
                by simpa [matEdgeIdx, NumTerm.eval, NumTerm.evalLen, updateEnv, Nat.add_assoc] using hk_eq,
                by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using huv,
                (sat_matSuccForm _ (pairStrEnv z []) 0 (.var 101) (.var 102) (.var 103) 104 (by decide) (by decide)
                  (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv] using hv)).mpr
                  (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hms)⟩⟩
      have hhdr_bnd : (m + 1) + (m + 1) * (m + 1) ≤ z.length := by
        have h1 := hhdr
        simp only [unaryMatrixHeader, satSigmaB0, Bool.and_eq_true, decide_eq_true_eq, NumTerm.eval,
          NumTerm.evalLen, updateEnv, pairStrEnv, ite_true] at h1
        exact h1.2.2.2
      have hhdr_z' : satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z' [])
          (unaryMatrixHeader 0 100 101) = true := by
        simp only [unaryMatrixHeader, satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
          List.mem_range, decide_eq_true_eq, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, ite_true, hz'_len]
        refine ⟨hm', fun i hi => by simp [hz'_bit i (by omega), hi], ?_, hhdr_bnd⟩
        have hlu := hz'_bit m hm'; dsimp only [OracleCircuit.lookup] at hlu ⊢
        rw [hlu, decide_eq_false]; rintro (hlt | ⟨u, hu, v, hv, hk_eq, _⟩) <;> omega
      rcases hq with ⟨hbad, _⟩ | ⟨m', _, hhdr_m', u, hu, rfl, hdisj⟩
      · rw [(hasUnaryHeader_iff z').mpr ⟨m, hz'_len.symm ▸ hm', hhdr_z'⟩] at hbad; cases hbad
      · rw [unaryHeader_uniq (pairStrEnv z' []) _ z' rfl hhdr_m' hhdr_z'] at hu hdisj
        have hedge_eq : ∀ a ≤ m, ∀ b ≤ m,
            OracleCircuit.lookup z' ((m + 1) + a * (m + 1) + b) = decide (a < b ∧ b = matSucc z m a) := fun a ha b hb =>
          (hz'_bit _ (by nlinarith)).trans <| Bool.eq_iff_iff.mpr <| by
            simp only [decide_eq_true_eq]
            refine ⟨?_, fun ⟨hlt, hms⟩ => Or.inr ⟨a, ha, b, hb, rfl, hlt, hms⟩⟩
            rintro (hlt | ⟨a', _, b', hb', heq, hlt', hms⟩); · omega
            · rcases mul_add_eq_inj hb' hb (by omega : a' * (m + 1) + b' = a * (m + 1) + b) with ⟨rfl, rfl⟩
              exact ⟨hlt', hms⟩
        set lenF : SigmaB0Form := .bEx 101 (.len 0)
          (.and (unaryMatrixHeader 0 100 101) (matSuccForm 0 (.var 101) (.var 0) (.len 1) 104))
        have hlen_wit : ∀ w, satSigmaB0 (updateEnv zeroNumEnv 0 w) (pairStrEnv z (unaryWord u)) lenF =
            decide (u = matSucc z m w) := fun w => Bool.eq_iff_iff.mpr <| by
          have hul : (unaryWord u).length = u := unaryWord_length u
          simp only [lenF, satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨_, _, hhdr₁, hms₁⟩
            rw [unaryHeader_uniq (pairStrEnv z (unaryWord u)) _ z rfl hhdr₁ hhdr] at hms₁
            have hsat_v := (sat_matSuccForm _ (pairStrEnv z (unaryWord u)) 0 (.var 101) (.var 0) (.len 1) 104
              (by decide) (by decide)
              (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hul] using hu)).mp hms₁
            simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hul] using hsat_v
          · intro hms; exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm',
              (unaryHeader_congr (pairStrEnv z (unaryWord u)) _ z m rfl).trans hhdr,
              (sat_matSuccForm _ (pairStrEnv z (unaryWord u)) 0 (.var 101) (.var 0) (.len 1) 104 (by decide)
                (by decide) (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hul] using hu)).mpr
                (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hul] using hms)⟩
        rw [unaryTrueStrFn_eval,
          show (NumTerm.len 1).eval zeroNumEnv (pairStrEnv z (unaryWord u)) = u from unaryWord_length u]
        set wWit := firstSatFrom (fun w =>
          satSigmaB0 (updateEnv zeroNumEnv 0 w) (pairStrEnv z (unaryWord u)) lenF) 0 u
        have hw_bounds := (eq_firstSatFrom_iff _ 0 u wWit).mp rfl
        rcases hdisj with ⟨rfl, hall⟩ | ⟨_, ⟨w₀, hw₀, he₀⟩, hall⟩
        · rw [show wWit = 0 by have := hw_bounds.2.1; omega]
          refine Or.inr ⟨m, hm', hhdr, 0, Nat.zero_le _, rfl, Or.inl ⟨rfl, ?_⟩⟩
          by_contra hs0; have hs_le := matSucc_le z m 0; have h0_lt : 0 < matSucc z m 0 := Nat.pos_of_ne_zero hs0
          have hbad := hall (matSucc z m 0) hs_le h0_lt
          rw [show (m + 1) + matSucc z m 0 = (m + 1) + 0 * (m + 1) + matSucc z m 0 by omega,
            hedge_eq 0 (Nat.zero_le _) (matSucc z m 0) hs_le, decide_eq_true ⟨h0_lt, rfl⟩] at hbad; cases hbad
        · have hw0_sat : satSigmaB0 (updateEnv zeroNumEnv 0 w₀) (pairStrEnv z (unaryWord u)) lenF = true := by
            rw [hlen_wit w₀, decide_eq_true_eq]
            exact (decide_eq_true_eq.mp ((hedge_eq w₀ (by omega) u hu).symm.trans he₀)).2
          have hw_sat : u = matSucc z m wWit ∧ wWit < u := by
            rcases hw_bounds.2.2 with ⟨hs, hmin⟩ | ⟨_, hnone⟩
            · rw [hlen_wit wWit, decide_eq_true_eq] at hs
              exact ⟨hs, by by_contra hn; have hf := hmin w₀ (Nat.zero_le _) (by omega); rw [hw0_sat] at hf; cases hf⟩
            · exfalso; have hf := hnone w₀ (Nat.zero_le _) (by simpa using hw₀); rw [hw0_sat] at hf; cases hf
          have hsu : matSucc z m u ≤ u := by
            by_contra hnot; have hs_le := matSucc_le z m u; have hlt_s : u < matSucc z m u := by omega
            have hbad := hall (matSucc z m u) hs_le hlt_s
            rw [hedge_eq u hu (matSucc z m u) hs_le, decide_eq_true ⟨hlt_s, rfl⟩] at hbad; cases hbad
          exact Or.inr ⟨m, hm', hhdr, wWit, by omega, rfl,
            Or.inr ⟨by rw [← hw_sat.1]; exact hw_sat.2, by rw [← hw_sat.1]; exact hsu⟩⟩
    · have hfalse := Bool.eq_false_iff.mpr hhas
      have hz'_0 : OracleCircuit.lookup z' 0 = false := by
        by_cases hk : 0 < z'.length
        · have hk0 : 0 < iterToSodStrDef.lenTerm.eval zeroNumEnv (pairStrEnv z []) := by
            simpa [iterToSodStrDef, NumTerm.eval, NumTerm.evalLen, pairStrEnv, hz'_len] using hk
          dsimp only [z']; rw [SigmaB0StrDef.eval_lookup, decide_eq_true hk0, Bool.true_and]
          apply Bool.eq_false_iff.mpr; intro hkt
          simp only [iterToSodStrDef, satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true] at hkt
          rcases hkt with ⟨m₁, hm₁, hhdr₁, _⟩
          have ht := (hasUnaryHeader_iff z).mpr ⟨m₁,
            by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm₁,
            (unaryHeader_congr (pairStrEnv z []) _ z m₁ rfl).symm.trans hhdr₁⟩
          exact absurd ht (by simp [hfalse])
        · simp [OracleCircuit.lookup, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
      have hy'_nil : y' = [] := by
        rcases hq with ⟨_, rfl⟩ | ⟨m, _, hhdr_m, u, hu, rfl, _⟩; · rfl
        · have hm0 := unaryHeader_lookup_zero z' m hhdr_m hz'_0; subst hm0
          have hu0 : u = 0 := by omega
          subst hu0; rfl
      subst hy'_nil; rw [unaryTrueStrFn_eval]; exact Or.inl ⟨hfalse, rfl⟩

/-- `ITER ≤_{AC⁰} SoD`: any `BoundedIterInstance` `AC⁰`-many-one reduces to `sodAC0Problem`. -/
def boundedIter_reduces_to_sod (I : BoundedIterInstance) :
    AC0ManyOneReduces I.toSearchProblem sodAC0Problem :=
  (boundedIter_reduces_to_universalIter I).trans iter_reduces_to_sod

/-! ## Section 3: `LOCAL-SEARCH`, `END-OF-LINE`, Choice-Free Totality, and Reductions -/

/-- Computable enumeration of all `Word`s of exact length `n`. -/
def allWords : Nat → List Word
  | 0 => [[]]
  | n + 1 => (allWords n).map (false :: ·) ++ (allWords n).map (true :: ·)

/-- Membership in `allWords n` characterizes exact length `n`. -/
theorem mem_allWords_iff : ∀ (n : Nat) (w : Word), w ∈ allWords n ↔ w.length = n
  | 0, w => by cases w <;> simp [allWords]
  | n + 1, w => by
      cases w with
      | nil => simp [allWords]
      | cons b w' => have ih := mem_allWords_iff n w'; cases b <;> simp [allWords, ih]

/-- Choice-free `List.Nodup` pigeonhole cardinality bound. -/
theorem nodup_length_le_of_subset : ∀ (l₁ l₂ : List Word),
    l₁.Nodup → (∀ x ∈ l₁, x ∈ l₂) → l₁.length ≤ l₂.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l₁, l₂, hnd, hsub => by
      have ha : a ∈ l₂ := hsub a List.mem_cons_self
      have hsub' : ∀ x ∈ l₁, x ∈ l₂.erase a := fun x hx =>
        (List.mem_erase_of_ne (fun heq => by subst heq; exact (List.nodup_cons.mp hnd).1 hx)).mpr
          (hsub x (List.mem_cons_of_mem _ hx))
      have ih := nodup_length_le_of_subset l₁ (l₂.erase a) (List.nodup_cons.mp hnd).2 hsub'
      have hlen : (l₂.erase a).length = l₂.length - 1 := List.length_erase_of_mem ha
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha
      simp only [List.length_cons]; omega

/-- Computable minimum-score selector over a nonempty `List Word`. -/
def argMinNat (f : Word → Nat) : List Word → Word
  | [] => []
  | [w] => w
  | w :: u :: ws => let b := argMinNat f (u :: ws); if f w ≤ f b then w else b

/-- Membership of `argMinNat f ws` for nonempty `ws`. -/
theorem argMinNat_mem (f : Word → Nat) : ∀ {ws : List Word}, ws ≠ [] → argMinNat f ws ∈ ws
  | [], h => absurd rfl h
  | [_], _ => by simp [argMinNat]
  | _ :: u :: ws, _ => by
      dsimp only [argMinNat]
      split_ifs
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (argMinNat_mem f (List.cons_ne_nil _ _))

/-- Minimum score property of `argMinNat f ws`. -/
theorem argMinNat_min (f : Word → Nat) :
    ∀ (ws : List Word) (z : Word), z ∈ ws → f (argMinNat f ws) ≤ f z
  | [], _, hz => by cases hz
  | [_], z, hz => by simp only [List.mem_singleton] at hz; subst hz; simp [argMinNat]
  | w :: u :: ws, z, hz => by
      dsimp only [argMinNat]
      rcases List.mem_cons.mp hz with rfl | hm
      · split_ifs with h <;> omega
      · have ih := argMinNat_min f (u :: ws) z hm
        split_ifs with h <;> omega

/-- Canonical second-order `LOCAL-SEARCH` (`PLS` with `Σ^B_0` neighborhood/feasibility
over string states of length `stateLen` and first-order potential `cost ≤ costBound`). -/
structure LocalSearchAC0Instance where
  stateLen : NumTerm
  stateLen_str0 : numTermMaxStrVar stateLen = 0
  stateLen_closed : numTermFreeVarsIn [] stateLen = true
  costBound : NumTerm
  costBound_str0 : numTermMaxStrVar costBound = 0
  costBound_closed : numTermFreeVarsIn [] costBound = true
  initMap : SigmaB0StrDef
  initMap_len : initMap.lenTerm = stateLen
  initMap_str0 : strDefMaxStrVar initMap = 0
  initMap_closed : sigmaB0FreeVarsIn [initMap.bitVar] initMap.bitForm = true
  validForm : SigmaB0Form
  validForm_str01 : sigmaB0MaxStrVar validForm ≤ 1
  validForm_closed : sigmaB0FreeVarsIn [] validForm = true
  nextMap : SigmaB0StrDef
  nextMap_len : nextMap.lenTerm = stateLen
  nextMap_str01 : strDefMaxStrVar nextMap ≤ 1
  nextMap_closed : sigmaB0FreeVarsIn [nextMap.bitVar] nextMap.bitForm = true
  cVar : Nat
  costForm : SigmaB0Form
  costForm_str01 : sigmaB0MaxStrVar costForm ≤ 1
  costForm_closed : sigmaB0FreeVarsIn [cVar] costForm = true

/-- Initial state `init(x)` of `LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.init (L : LocalSearchAC0Instance) (x : Word) : Word :=
  L.initMap.eval zeroNumEnv (pairStrEnv x [])

/-- Exact length of `L.init x`. -/
theorem LocalSearchAC0Instance.init_length (L : LocalSearchAC0Instance) (x : Word) :
    (L.init x).length = L.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
  simp [LocalSearchAC0Instance.init, SigmaB0StrDef.eval_length, L.initMap_len]

/-- Feasibility predicate `valid(x, s)` of `LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.valid (L : LocalSearchAC0Instance) (x s : Word) : Bool :=
  satSigmaB0 zeroNumEnv (pairStrEnv x s) L.validForm

/-- Neighborhood step `next(x, s)` of `LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.next (L : LocalSearchAC0Instance) (x s : Word) : Word :=
  L.nextMap.eval zeroNumEnv (pairStrEnv x s)

/-- Exact length of `L.next x s`. -/
theorem LocalSearchAC0Instance.next_length (L : LocalSearchAC0Instance) (x s : Word) :
    (L.next x s).length = L.stateLen.eval zeroNumEnv (pairStrEnv x []) := by
  dsimp only [LocalSearchAC0Instance.next]
  rw [SigmaB0StrDef.eval_length, L.nextMap_len]
  exact numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed zeroNumEnv x s

/-- First-order cost `cost(x, s) ≤ costBound` of `LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.cost (L : LocalSearchAC0Instance) (x s : Word) : Nat :=
  firstSatFrom (fun c => satSigmaB0 (updateEnv zeroNumEnv L.cVar c) (pairStrEnv x s) L.costForm)
    0 (L.costBound.eval zeroNumEnv (pairStrEnv x []))

/-- Compilation of `LocalSearchAC0Instance` into an `AC0SearchProblem`. -/
def LocalSearchAC0Instance.toSearchProblem (L : LocalSearchAC0Instance) : AC0SearchProblem :=
  let c2 := L.costForm.maxVar + L.costBound.maxVar + L.cVar + 10
  let c1 := c2 + 1
  let initValid := L.validForm.substStr 1 L.initMap
  let nextValid := L.validForm.substStr 1 L.nextMap
  let costNext := (L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)
  let costCur := L.costForm.substNum L.cVar (.var c1)
  { witLen := L.stateLen
    witLen_str0 := L.stateLen_str0
    ver :=
      .or (.and (.neg initValid) (.eq (.len 1) .zero))
        (.and (.eq (.len 1) L.stateLen)
          (.and L.validForm
            (.or (.neg nextValid)
              (.bAll c2 L.costBound (.imp costNext (.bEx c1 (.add (.var c2) .one) costCur))))))
    ver_str01 := by
      have hiv := sigmaB0MaxStrVar_substStr L.validForm 1 L.initMap
      have hnv := sigmaB0MaxStrVar_substStr L.validForm 1 L.nextMap
      have hcn1 := sigmaB0MaxStrVar_substStr L.costForm 1 L.nextMap
      have hcn2 := sigmaB0MaxStrVar_substNum (L.costForm.substStr 1 L.nextMap) L.cVar (.var c2)
      have hcc := sigmaB0MaxStrVar_substNum L.costForm L.cVar (.var c1)
      have hvf := L.validForm_str01; have him := L.initMap_str0; have hnm := L.nextMap_str01
      have hcf := L.costForm_str01; have hsl := L.stateLen_str0; have hcb := L.costBound_str0
      simp only [numTermMaxStrVar] at hcn2 hcc
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, SigmaB0Form.imp, initValid, nextValid,
        costNext, costCur, hsl, hcb]
      omega }

/-- Semantic solution characterization for `LocalSearchAC0Instance.toSearchProblem`. -/
theorem LocalSearchAC0Instance.Sol_iff (L : LocalSearchAC0Instance) (x y : Word) :
    L.toSearchProblem.Sol x y = true ↔
      (L.valid x (L.init x) = false ∧ y = []) ∨
        (y.length = L.stateLen.eval zeroNumEnv (pairStrEnv x []) ∧ L.valid x y = true ∧
          (L.valid x (L.next x y) = false ∨ L.cost x y ≤ L.cost x (L.next x y))) := by
  dsimp only [AC0SearchProblem.Sol, LocalSearchAC0Instance.toSearchProblem]
  set c2 := L.costForm.maxVar + L.costBound.maxVar + L.cVar + 10; set c1 := c2 + 1
  have hst := fun ρ' w' => numTerm_closed_eval_pair L.stateLen L.stateLen_str0 L.stateLen_closed ρ' x w'
  have hcb := fun ρ' w' => numTerm_closed_eval_pair L.costBound L.costBound_str0 L.costBound_closed ρ' x w'
  have hiv : satSigmaB0 zeroNumEnv (pairStrEnv x y) (L.validForm.substStr 1 L.initMap) = L.valid x (L.init x) := by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one]; congr 2
    exact strDef_eval_congr_str zeroNumEnv _ _ L.initMap fun q hq => by
      have : q = 0 := by rw [L.initMap_str0] at hq; omega
      subst this; rfl
  have hnv : satSigmaB0 zeroNumEnv (pairStrEnv x y) (L.validForm.substStr 1 L.nextMap) = L.valid x (L.next x y) := by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one]; rfl
  have hnext_c : ∀ ρ', L.nextMap.eval ρ' (pairStrEnv x y) = L.next x y := fun ρ' =>
    strDef_eval_closed L.nextMap (L.nextMap_len ▸ L.stateLen_closed) L.nextMap_closed ρ' zeroNumEnv _
  have hcf_sub : ∀ ρ' v w, ρ' L.cVar = v →
      satSigmaB0 ρ' (pairStrEnv x w) L.costForm =
        satSigmaB0 (updateEnv zeroNumEnv L.cVar v) (pairStrEnv x w) L.costForm :=
    fun ρ' v w h => satSigmaB0_freeVarsIn_congr (pairStrEnv x w) L.costForm [L.cVar] _ _ L.costForm_closed
      fun q hq => by rcases List.mem_singleton.mp hq with rfl; rw [h, updateEnv_same]
  have hcn : ∀ c, satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
      ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) =
      satSigmaB0 (updateEnv zeroNumEnv L.cVar c) (pairStrEnv x (L.next x y)) L.costForm := fun c => by
    rw [satSigmaB0_substNum, satSigmaB0_substStr, updateEnv_pairStrEnv_one, hnext_c]
    exact hcf_sub _ c _ (by simp [NumTerm.eval, updateEnv])
  have hcc : ∀ c val, satSigmaB0 (updateEnv (updateEnv zeroNumEnv c2 c) c1 val) (pairStrEnv x y)
      (L.costForm.substNum L.cVar (.var c1)) =
      satSigmaB0 (updateEnv zeroNumEnv L.cVar val) (pairStrEnv x y) L.costForm := fun c val => by
    rw [satSigmaB0_substNum]; exact hcf_sub _ val _ (by simp [NumTerm.eval, updateEnv])
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, satSigmaB0,
    SigmaB0Form.imp, List.all_eq_true, List.any_eq_true, List.mem_range, hiv, hnv, hst, hcb]
  have hcost_iff : (∀ c < L.costBound.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
        ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) = true →
      ∃ c' < (NumTerm.add (.var c2) .one).eval (updateEnv zeroNumEnv c2 c) (pairStrEnv x y),
        satSigmaB0 (updateEnv (updateEnv zeroNumEnv c2 c) c1 c') (pairStrEnv x y)
          (L.costForm.substNum L.cVar (.var c1)) = true) ↔
      L.cost x y ≤ L.cost x (L.next x y) := by
    rw [LocalSearchAC0Instance.cost, LocalSearchAC0Instance.cost, firstSatFrom_le_iff]
    refine ⟨fun h c hc hqc => ?_, fun h c hc hqc => ?_⟩
    · rcases h c hc (hcn c ▸ hqc) with ⟨c', hc', hpc'⟩
      exact ⟨c', by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_iff.mp hc', (hcc c c').symm.trans hpc'⟩
    · rcases h c hc (hcn c ▸ hqc) with ⟨c', hc'le, hpc'⟩
      exact ⟨c', by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hc'le, (hcc c c').trans hpc'⟩
  constructor
  · rintro ⟨_, ⟨hno, hy0⟩ | ⟨hlen, hval, hnv' | hball⟩⟩
    · exact Or.inl ⟨hno, List.eq_nil_of_length_eq_zero (by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hy0)⟩
    · exact Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen, hval, Or.inl hnv'⟩
    · exact Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen, hval,
        Or.inr (hcost_iff.mp fun c hc hqc => (hball c hc).resolve_left (by rw [hqc]; decide))⟩
  · rintro (⟨hno, rfl⟩ | ⟨hlen, hval, hnv' | hle⟩)
    · exact ⟨Nat.zero_le _, Or.inl ⟨hno, rfl⟩⟩
    · exact ⟨Nat.le_of_eq hlen, Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen,
        hval, Or.inl hnv'⟩⟩
    · refine ⟨Nat.le_of_eq hlen, Or.inr ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hlen,
        hval, Or.inr fun c hc => ?_⟩⟩
      exact if hqc : satSigmaB0 (updateEnv zeroNumEnv c2 c) (pairStrEnv x y)
          ((L.costForm.substStr 1 L.nextMap).substNum L.cVar (.var c2)) = true
        then Or.inr ((hcost_iff.mpr hle) c hc hqc) else Or.inl (Bool.eq_false_iff.mpr hqc)

/-- Choice-free optimum finder for `LocalSearchAC0Instance`. -/
def LocalSearchAC0Instance.findOptimum (L : LocalSearchAC0Instance) (x : Word) : Word :=
  if L.valid x (L.init x) then
    argMinNat (L.cost x) ((allWords (L.stateLen.eval zeroNumEnv (pairStrEnv x []))).filter (L.valid x))
  else []

/-- Choice-free totality (`#[]` axioms) of `LocalSearchAC0Instance`. -/
theorem LocalSearchAC0Instance.total (L : LocalSearchAC0Instance) :
    L.toSearchProblem.IsTotal := by
  intro x; refine ⟨L.findOptimum x, ?_⟩
  rw [L.Sol_iff]; dsimp only [LocalSearchAC0Instance.findOptimum]
  split_ifs with hinit
  · set m := L.stateLen.eval zeroNumEnv (pairStrEnv x [])
    set cand := (allWords m).filter (L.valid x)
    have hne : cand ≠ [] := List.ne_nil_of_mem
      (List.mem_filter.mpr ⟨(mem_allWords_iff m (L.init x)).mpr (L.init_length x), hinit⟩)
    have hs_f := List.mem_filter.mp (argMinNat_mem (L.cost x) hne)
    refine Or.inr ⟨(mem_allWords_iff m _).mp hs_f.1, hs_f.2, ?_⟩
    by_cases hnv : L.valid x (L.next x (argMinNat (L.cost x) cand)) = true
    · exact Or.inr (argMinNat_min (L.cost x) cand _
        (List.mem_filter.mpr ⟨(mem_allWords_iff m _).mpr (L.next_length x _), hnv⟩))
    · exact Or.inl (Bool.eq_false_iff.mpr hnv)
  · exact Or.inl ⟨Bool.eq_false_iff.mpr hinit, rfl⟩

/-- Evaluates `F.bitForm.substNum F.bitVar (.var 0)` at bit index `i < len`. -/
private theorem strDef_bitAt0_eval (F : SigmaB0StrDef)
    (hclosed : sigmaB0FreeVarsIn [F.bitVar] F.bitForm = true)
    (ρ : Nat → Nat) (σ : Nat → Word) {i : Nat} (hi : i < F.lenTerm.eval ρ σ) :
    satSigmaB0 (updateEnv ρ 0 i) σ (F.bitForm.substNum F.bitVar (.var 0)) =
      OracleCircuit.lookup (F.eval ρ σ) i := by
  rw [satSigmaB0_substNum]
  dsimp only [SigmaB0StrDef.eval, OracleCircuit.lookup]
  rw [List.getElem?_map, List.getElem?_range hi, Option.map_some, Option.getD_some]
  refine satSigmaB0_freeVarsIn_congr _ F.bitForm [F.bitVar] _ _ hclosed fun q hq => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; subst hq
  simp [NumTerm.eval, NumTerm.evalLen, updateEnv]

/-- Bitwise equality between a word `w` and string variable `1` (`y`) as a `Σ^B_0` formula. -/
private theorem all_eq_word_iff (lenT : NumTerm) (hlen0 : numTermMaxStrVar lenT = 0)
    (hlenC : numTermFreeVarsIn [] lenT = true) (φ0 : SigmaB0Form) (x y w : Word)
    (hy : y.length = lenT.eval zeroNumEnv (pairStrEnv x []))
    (hw : w.length = lenT.eval zeroNumEnv (pairStrEnv x []))
    (hbit : ∀ i < lenT.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y) φ0 = OracleCircuit.lookup w i) :
    satSigmaB0 zeroNumEnv (pairStrEnv x y) (.bAll 0 lenT (.iff φ0 (.mem (.var 0) 1))) = true ↔
      w = y := by
  have hl := numTerm_closed_eval_pair lenT hlen0 hlenC zeroNumEnv x y
  dsimp only [satSigmaB0]
  rw [hl, List.all_eq_true]
  exact ⟨fun h => List.ext_getElem (by omega) fun i hi₁ hi₂ => by
      have hi := h i (List.mem_range.mpr (by omega))
      simp only [satSigmaB0_iff, beq_iff_eq, satSigmaB0, NumTerm.eval, NumTerm.evalLen,
        updateEnv_same, pairStrEnv] at hi
      simpa [hbit i (by omega), OracleCircuit.lookup, List.getElem?_eq_getElem hi₁,
        List.getElem?_eq_getElem hi₂] using hi,
    fun heq i hi => by
      subst heq
      simp only [satSigmaB0_iff, beq_iff_eq, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, pairStrEnv]
      exact hbit i (List.mem_range.mp hi)⟩

/-- Non-zero word check `w ≠ 0^m` as a bounded existential `Σ^B_0` formula. -/
private theorem ex_ne_zeroWord_iff (lenT : NumTerm) (hlen0 : numTermMaxStrVar lenT = 0)
    (hlenC : numTermFreeVarsIn [] lenT = true) (φ0 : SigmaB0Form) (x y w : Word)
    (hw : w.length = lenT.eval zeroNumEnv (pairStrEnv x []))
    (hbit : ∀ i < lenT.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y) φ0 = OracleCircuit.lookup w i) :
    satSigmaB0 zeroNumEnv (pairStrEnv x y) (.bEx 0 lenT φ0) = true ↔
      w ≠ List.replicate (lenT.eval zeroNumEnv (pairStrEnv x [])) false := by
  have hl := numTerm_closed_eval_pair lenT hlen0 hlenC zeroNumEnv x y
  dsimp only [satSigmaB0]; rw [hl, List.any_eq_true]
  refine ⟨fun ⟨i, hi, hs⟩ heq => ?_, fun hne => ?_⟩
  · have hi' : i < lenT.eval zeroNumEnv (pairStrEnv x []) := List.mem_range.mp hi
    rw [hbit i hi', heq] at hs; simp [OracleCircuit.lookup, hi'] at hs
  · by_contra hall; apply hne; refine List.ext_getElem (by rw [List.length_replicate]; exact hw) fun i hi₁ _ => ?_
    have hi' : i < lenT.eval zeroNumEnv (pairStrEnv x []) := by omega
    have hf : satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y) φ0 = false :=
      Bool.eq_false_iff.mpr fun h => hall ⟨i, List.mem_range.mpr hi', h⟩
    rw [hbit i hi'] at hf; simpa [OracleCircuit.lookup, List.getElem?_eq_getElem hi₁] using hf

/-- An `AC⁰` End-of-Line (`EoLAC0`) instance (`vertLen`, `succMap`, `predMap`, source `0^m`). -/
structure EoLAC0Instance where
  vertLen : NumTerm
  vertLen_str0 : numTermMaxStrVar vertLen = 0
  vertLen_closed : numTermFreeVarsIn [] vertLen = true
  succMap : SigmaB0StrDef
  succMap_len : succMap.lenTerm = vertLen
  succMap_str01 : strDefMaxStrVar succMap ≤ 1
  succMap_closed : sigmaB0FreeVarsIn [succMap.bitVar] succMap.bitForm = true
  predMap : SigmaB0StrDef
  predMap_len : predMap.lenTerm = vertLen
  predMap_str01 : strDefMaxStrVar predMap ≤ 1
  predMap_closed : sigmaB0FreeVarsIn [predMap.bitVar] predMap.bitForm = true

/-- Successor `succ(x, v)` of vertex `v` in `EoLAC0Instance`. -/
def EoLAC0Instance.succ (E : EoLAC0Instance) (x v : Word) : Word :=
  E.succMap.eval zeroNumEnv (pairStrEnv x v)

/-- Predecessor `pred(x, v)` of vertex `v` in `EoLAC0Instance`. -/
def EoLAC0Instance.pred (E : EoLAC0Instance) (x v : Word) : Word :=
  E.predMap.eval zeroNumEnv (pairStrEnv x v)

/-- Exact length of `E.succ x v`. -/
theorem EoLAC0Instance.succ_length (E : EoLAC0Instance) (x v : Word) :
    (E.succ x v).length = E.vertLen.eval zeroNumEnv (pairStrEnv x []) := by
  dsimp only [EoLAC0Instance.succ]; rw [SigmaB0StrDef.eval_length, E.succMap_len]
  exact numTerm_closed_eval_pair E.vertLen E.vertLen_str0 E.vertLen_closed zeroNumEnv x v

/-- Exact length of `E.pred x v`. -/
theorem EoLAC0Instance.pred_length (E : EoLAC0Instance) (x v : Word) :
    (E.pred x v).length = E.vertLen.eval zeroNumEnv (pairStrEnv x []) := by
  dsimp only [EoLAC0Instance.pred]; rw [SigmaB0StrDef.eval_length, E.predMap_len]
  exact numTerm_closed_eval_pair E.vertLen E.vertLen_str0 E.vertLen_closed zeroNumEnv x v

/-- Consistent outgoing edge predicate `hasOut(x, v)` (excluding self-loops and `0^m` sinks). -/
def EoLAC0Instance.hasOut (E : EoLAC0Instance) (x v : Word) : Bool :=
  let s := E.succ x v
  let z := List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
  decide (s ≠ v ∧ s ≠ z ∧ E.pred x s = v)

/-- Consistent incoming edge predicate `hasIn(x, v)` (with `0^m` enforced source-free). -/
def EoLAC0Instance.hasIn (E : EoLAC0Instance) (x v : Word) : Bool :=
  let p := E.pred x v
  let z := List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
  decide (v ≠ z ∧ p ≠ v ∧ E.succ x p = v)

/-- Compilation of `EoLAC0Instance` into an `AC0SearchProblem`. -/
def EoLAC0Instance.toSearchProblem (E : EoLAC0Instance) : AC0SearchProblem :=
  let s0 := E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)
  let p0 := E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)
  let notZero := SigmaB0Form.bEx 0 E.vertLen (.mem (.var 0) 1)
  let hasOutF := SigmaB0Form.and (.neg (.bAll 0 E.vertLen (.iff s0 (.mem (.var 0) 1))))
    (.and (.bEx 0 E.vertLen s0)
      (.bAll 0 E.vertLen (.iff (p0.substStr 1 E.succMap) (.mem (.var 0) 1))))
  let hasInF := SigmaB0Form.and notZero
    (.and (.neg (.bAll 0 E.vertLen (.iff p0 (.mem (.var 0) 1))))
      (.bAll 0 E.vertLen (.iff (s0.substStr 1 E.predMap) (.mem (.var 0) 1))))
  { witLen := E.vertLen
    witLen_str0 := E.vertLen_str0
    ver := .and (.eq (.len 1) E.vertLen)
      (.or (.and (.neg notZero) (.neg hasOutF)) (.and notZero (.neg (.iff hasInF hasOutF))))
    ver_str01 := by
      have hs0 := sigmaB0MaxStrVar_substNum E.succMap.bitForm E.succMap.bitVar (.var 0)
      have hp0 := sigmaB0MaxStrVar_substNum E.predMap.bitForm E.predMap.bitVar (.var 0)
      have hps := sigmaB0MaxStrVar_substStr p0 1 E.succMap; have hsp := sigmaB0MaxStrVar_substStr s0 1 E.predMap
      have hs := E.succMap_str01; have hp := E.predMap_str01; have hv := E.vertLen_str0
      dsimp only [strDefMaxStrVar] at hs hp; simp only [numTermMaxStrVar] at hs0 hp0
      have hiff_sv : ∀ a b : SigmaB0Form,
          sigmaB0MaxStrVar (a.iff b) = max (sigmaB0MaxStrVar a) (sigmaB0MaxStrVar b) := by
        intro a b; simp only [SigmaB0Form.iff, SigmaB0Form.imp, sigmaB0MaxStrVar]; omega
      have hs0' : sigmaB0MaxStrVar s0 ≤ 1 := by dsimp only [s0]; omega
      have hp0' : sigmaB0MaxStrVar p0 ≤ 1 := by dsimp only [p0]; omega
      have hps' : sigmaB0MaxStrVar (p0.substStr 1 E.succMap) ≤ 1 := by dsimp only [strDefMaxStrVar] at hps; omega
      have hsp' : sigmaB0MaxStrVar (s0.substStr 1 E.predMap) ≤ 1 := by dsimp only [strDefMaxStrVar] at hsp; omega
      have hnz_sv : sigmaB0MaxStrVar notZero ≤ 1 := by dsimp only [notZero, sigmaB0MaxStrVar, numTermMaxStrVar]; omega
      have hout_sv : sigmaB0MaxStrVar hasOutF ≤ 1 := by
        dsimp only [hasOutF, sigmaB0MaxStrVar, numTermMaxStrVar]; rw [hiff_sv, hiff_sv]
        simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
      have hin_sv : sigmaB0MaxStrVar hasInF ≤ 1 := by
        dsimp only [hasInF, sigmaB0MaxStrVar, numTermMaxStrVar]; rw [hiff_sv, hiff_sv]
        simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; rw [hiff_sv]; omega }

/-- Semantic solution characterization for `EoLAC0Instance.toSearchProblem`. -/
theorem EoLAC0Instance.Sol_iff (E : EoLAC0Instance) (x y : Word) :
    E.toSearchProblem.Sol x y = true ↔
      let z := List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
      y.length = E.vertLen.eval zeroNumEnv (pairStrEnv x []) ∧
        ((y = z ∧ E.hasOut x z = false) ∨ (y ≠ z ∧ E.hasIn x y ≠ E.hasOut x y)) := by
  dsimp only [AC0SearchProblem.Sol, EoLAC0Instance.toSearchProblem]
  have hl := fun ρ' w' => numTerm_closed_eval_pair E.vertLen E.vertLen_str0 E.vertLen_closed ρ' x w'
  have hbitS : ∀ i < E.vertLen.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y) (E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)) =
        OracleCircuit.lookup (E.succ x y) i := fun i hi =>
    strDef_bitAt0_eval E.succMap E.succMap_closed zeroNumEnv _ (by rw [E.succMap_len, hl]; exact hi)
  have hbitP : ∀ i < E.vertLen.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y) (E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)) =
        OracleCircuit.lookup (E.pred x y) i := fun i hi =>
    strDef_bitAt0_eval E.predMap E.predMap_closed zeroNumEnv _ (by rw [E.predMap_len, hl]; exact hi)
  have hbitPS : ∀ i < E.vertLen.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y)
        ((E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)).substStr 1 E.succMap) =
        OracleCircuit.lookup (E.pred x (E.succ x y)) i := fun i hi => by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one,
      strDef_eval_closed E.succMap (E.succMap_len ▸ E.vertLen_closed) E.succMap_closed _ _ _]
    exact strDef_bitAt0_eval E.predMap E.predMap_closed zeroNumEnv _ (by rw [E.predMap_len, hl]; exact hi)
  have hbitSP : ∀ i < E.vertLen.eval zeroNumEnv (pairStrEnv x []),
      satSigmaB0 (updateEnv zeroNumEnv 0 i) (pairStrEnv x y)
        ((E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)).substStr 1 E.predMap) =
        OracleCircuit.lookup (E.succ x (E.pred x y)) i := fun i hi => by
    rw [satSigmaB0_substStr, updateEnv_pairStrEnv_one,
      strDef_eval_closed E.predMap (E.predMap_len ▸ E.vertLen_closed) E.predMap_closed _ _ _]
    exact strDef_bitAt0_eval E.succMap E.succMap_closed zeroNumEnv _ (by rw [E.succMap_len, hl]; exact hi)
  by_cases hlen : y.length = E.vertLen.eval zeroNumEnv (pairStrEnv x [])
  · set z := List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
    have hno_iff := ex_ne_zeroWord_iff E.vertLen E.vertLen_str0 E.vertLen_closed (.mem (.var 0) 1) x y y hlen
      fun _ _ => by simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, pairStrEnv]
    have hno : satSigmaB0 zeroNumEnv (pairStrEnv x y) (.bEx 0 E.vertLen (.mem (.var 0) 1)) = decide (y ≠ z) :=
      Bool.eq_iff_iff.mpr <| hno_iff.trans decide_eq_true_iff.symm
    have heqS := all_eq_word_iff E.vertLen E.vertLen_str0 E.vertLen_closed _ x y (E.succ x y) hlen
      (E.succ_length x y) hbitS
    have heqP := all_eq_word_iff E.vertLen E.vertLen_str0 E.vertLen_closed _ x y (E.pred x y) hlen
      (E.pred_length x y) hbitP
    have heqPS := all_eq_word_iff E.vertLen E.vertLen_str0 E.vertLen_closed _ x y (E.pred x (E.succ x y)) hlen
      (E.pred_length x _) hbitPS
    have heqSP := all_eq_word_iff E.vertLen E.vertLen_str0 E.vertLen_closed _ x y (E.succ x (E.pred x y)) hlen
      (E.succ_length x _) hbitSP
    have hsnz := ex_ne_zeroWord_iff E.vertLen E.vertLen_str0 E.vertLen_closed _ x y (E.succ x y)
      (E.succ_length x y) hbitS
    let ha : ∀ a b : SigmaB0Form, satSigmaB0 zeroNumEnv (pairStrEnv x y) (.and a b) =
        (satSigmaB0 zeroNumEnv (pairStrEnv x y) a && satSigmaB0 zeroNumEnv (pairStrEnv x y) b) := fun _ _ => rfl
    let hn : ∀ a : SigmaB0Form, satSigmaB0 zeroNumEnv (pairStrEnv x y) (.neg a) =
        !satSigmaB0 zeroNumEnv (pairStrEnv x y) a := fun _ => rfl
    have houtF : satSigmaB0 zeroNumEnv (pairStrEnv x y) (.and
        (.neg (.bAll 0 E.vertLen (.iff (E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)) (.mem (.var 0) 1))))
        (.and (.bEx 0 E.vertLen (E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)))
          (.bAll 0 E.vertLen (.iff ((E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)).substStr 1 E.succMap)
            (.mem (.var 0) 1))))) = E.hasOut x y := Bool.eq_iff_iff.mpr <| by
      simp only [ha, hn, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        heqS, hsnz, heqPS, EoLAC0Instance.hasOut, decide_eq_true_eq]
    have hinF : satSigmaB0 zeroNumEnv (pairStrEnv x y) (.and (.bEx 0 E.vertLen (.mem (.var 0) 1))
        (.and (.neg (.bAll 0 E.vertLen (.iff (E.predMap.bitForm.substNum E.predMap.bitVar (.var 0)) (.mem (.var 0) 1))))
          (.bAll 0 E.vertLen (.iff ((E.succMap.bitForm.substNum E.succMap.bitVar (.var 0)).substStr 1 E.predMap)
            (.mem (.var 0) 1))))) = E.hasIn x y := Bool.eq_iff_iff.mpr <| by
      simp only [ha, hn, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq,
        hno_iff, heqP, heqSP, EoLAC0Instance.hasIn, decide_eq_true_eq]
    have hlenA : satSigmaB0 zeroNumEnv (pairStrEnv x y) (.eq (.len 1) E.vertLen) = true := by
      dsimp only [satSigmaB0]; rw [hl zeroNumEnv y]; simp [NumTerm.eval, NumTerm.evalLen, pairStrEnv, hlen]
    have hiff : ∀ a b : SigmaB0Form, satSigmaB0 zeroNumEnv (pairStrEnv x y) (a.iff b) =
        decide (satSigmaB0 zeroNumEnv (pairStrEnv x y) a = satSigmaB0 zeroNumEnv (pairStrEnv x y) b) := fun a b => by
      simp only [SigmaB0Form.iff, SigmaB0Form.imp, satSigmaB0]
      cases satSigmaB0 zeroNumEnv (pairStrEnv x y) a <;> cases satSigmaB0 zeroNumEnv (pairStrEnv x y) b <;> rfl
    have hle : y.length ≤ E.vertLen.eval zeroNumEnv (pairStrEnv x y) := by rw [hl, hlen]
    have hcomb : ∀ A B C : SigmaB0Form, satSigmaB0 zeroNumEnv (pairStrEnv x y)
          (.and (.eq (.len 1) E.vertLen) (.or (.and (.neg A) (.neg B)) (.and A (.neg (C.iff B))))) =
        ((!satSigmaB0 zeroNumEnv (pairStrEnv x y) A && !satSigmaB0 zeroNumEnv (pairStrEnv x y) B) ||
         (satSigmaB0 zeroNumEnv (pairStrEnv x y) A && !decide
           (satSigmaB0 zeroNumEnv (pairStrEnv x y) C = satSigmaB0 zeroNumEnv (pairStrEnv x y) B))) := fun A B C => by
      change (satSigmaB0 zeroNumEnv (pairStrEnv x y) (.eq (.len 1) E.vertLen) && _) = _; rw [hlenA, Bool.true_and]
      simp only [satSigmaB0, hiff]
    rw [decide_eq_true hle, Bool.true_and, hcomb, hno, houtF, hinF]
    by_cases hyz : y = z
    · subst hyz; cases E.hasOut x z <;> simp [hlen]
    · cases E.hasOut x y <;> cases E.hasIn x y <;> simp [hyz, hlen]
  · simp only [Bool.and_eq_true, satSigmaB0, decide_eq_true_eq, hl]
    exact ⟨fun h => False.elim (hlen h.2.1), fun h => False.elim (hlen h.1)⟩

/-- Choice-free successor trajectory from `0^m` in `EoLAC0Instance`. -/
def EoLAC0Instance.orbit (E : EoLAC0Instance) (x : Word) : Nat → Word
  | 0 => List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
  | n + 1 => E.succ x (E.orbit x n)

/-- Length invariance along `E.orbit x`. -/
theorem EoLAC0Instance.orbit_length (E : EoLAC0Instance) (x : Word) :
    ∀ n, (E.orbit x n).length = E.vertLen.eval zeroNumEnv (pairStrEnv x [])
  | 0 => List.length_replicate
  | n + 1 => E.succ_length x (E.orbit x n)

/-- Choice-free path-following search bounded by `(allWords m).length + 1`. -/
def EoLAC0Instance.findEndAux (E : EoLAC0Instance) (x : Word) : Nat → Word → Word
  | 0, cur => cur
  | fuel + 1, cur => if E.hasOut x cur then E.findEndAux x fuel (E.succ x cur) else cur

/-- Correctness invariant for `EoLAC0Instance.findEndAux` starting at `E.orbit x i`. -/
private theorem EoLAC0Instance.findEndAux_spec (E : EoLAC0Instance) (x : Word) :
    ∀ fuel i : Nat, (∀ j < i, E.hasOut x (E.orbit x j) = true) →
      let w := E.findEndAux x fuel (E.orbit x i)
      let z := List.replicate (E.vertLen.eval zeroNumEnv (pairStrEnv x [])) false
      (w = z ∧ E.hasOut x z = false) ∨ (w ≠ z ∧ E.hasIn x w = true ∧ E.hasOut x w = false) ∨
        (∀ j < i + fuel, E.hasOut x (E.orbit x j) = true)
  | 0, _, hprev => Or.inr (Or.inr hprev)
  | fuel + 1, i, hprev => by
      dsimp only [EoLAC0Instance.findEndAux]; split_ifs with hout
      · have hrec := EoLAC0Instance.findEndAux_spec E x fuel (i + 1) (fun j hj => by
          by_cases hji : j = i
          · subst hji; exact hout
          · exact hprev j (by omega))
        simpa only [EoLAC0Instance.orbit, show i + 1 + fuel = i + (fuel + 1) by omega] using hrec
      · cases i with
        | zero => exact Or.inl ⟨rfl, Bool.eq_false_iff.mpr hout⟩
        | succ k =>
            have hk := hprev k (Nat.lt_succ_self k)
            simp only [EoLAC0Instance.hasOut, decide_eq_true_eq] at hk
            refine Or.inr (Or.inl ⟨hk.2.1, ?_, Bool.eq_false_iff.mpr hout⟩)
            rw [EoLAC0Instance.hasIn, decide_eq_true_eq]
            dsimp only [EoLAC0Instance.orbit]
            refine ⟨hk.2.1, fun hpe => hk.1 (by rw [hk.2.2] at hpe; exact hpe.symm), ?_⟩
            rw [hk.2.2]

/-- Injectivity along an active `hasOut` prefix of `E.orbit x`. -/
private theorem EoLAC0Instance.orbit_inj_lt (E : EoLAC0Instance) (x : Word) (N : Nat)
    (hact : ∀ k < N, E.hasOut x (E.orbit x k) = true) :
    ∀ i j, i < N → j < N → i < j → E.orbit x i ≠ E.orbit x j := by
  intro i; induction i with
  | zero =>
      intro j _ hj _ heq; cases j with
      | zero => omega
      | succ k =>
          have hk := hact k (by omega)
          simp only [EoLAC0Instance.hasOut, decide_eq_true_eq] at hk
          exact hk.2.1 heq.symm
  | succ i ih =>
      intro j hi hj hij heq; cases j with
      | zero => omega
      | succ k =>
          have h1 := hact i (by omega); have h2 := hact k (by omega)
          simp only [EoLAC0Instance.hasOut, decide_eq_true_eq] at h1 h2
          exact ih k (by omega) (by omega) (by omega)
            (by have := congrArg (E.pred x) heq
                simpa [EoLAC0Instance.orbit, h1.2.2, h2.2.2] using this)

/-- Choice-free totality (`#[]` axioms) of `EoLAC0Instance` via finite-vertex pigeonhole. -/
theorem EoLAC0Instance.total (E : EoLAC0Instance) : E.toSearchProblem.IsTotal := by
  intro x; set m := E.vertLen.eval zeroNumEnv (pairStrEnv x []); set N := (allWords m).length
  refine ⟨E.findEndAux x (N + 1) (E.orbit x 0), ?_⟩; rw [E.Sol_iff]
  rcases E.findEndAux_spec x (N + 1) 0 (fun j hj => by omega) with
    ⟨hz, hfz⟩ | ⟨hne, hin, hout⟩ | hall
  · exact ⟨hz ▸ List.length_replicate, Or.inl ⟨hz, hfz⟩⟩
  · have hlen : ∀ f w, w.length = m → (E.findEndAux x f w).length = m := fun f => by
      induction f with
      | zero => intro _ hw; exact hw
      | succ f ih =>
          intro w hw; dsimp only [EoLAC0Instance.findEndAux]; split_ifs
          · exact ih _ (E.succ_length x w)
          · exact hw
    exact ⟨hlen (N + 1) (E.orbit x 0) List.length_replicate, Or.inr ⟨hne, by simp [hin, hout]⟩⟩
  · exfalso; set pts := (List.range (N + 1)).map (E.orbit x)
    have hall' : ∀ k < N + 1, E.hasOut x (E.orbit x k) = true := by simpa using hall
    have hinj : ∀ a ∈ List.range (N + 1), ∀ b ∈ List.range (N + 1), E.orbit x a = E.orbit x b → a = b := by
      intro a ha b hb heq; simp only [List.mem_range] at ha hb
      rcases Nat.lt_trichotomy a b with h | rfl | h
      · exact absurd heq (E.orbit_inj_lt x (N + 1) hall' a b ha hb h)
      · rfl
      · exact absurd heq.symm (E.orbit_inj_lt x (N + 1) hall' b a hb ha h)
    have hle := nodup_length_le_of_subset pts (allWords m) (List.Nodup.map_on hinj List.nodup_range) fun w hw => by
      rcases List.mem_map.mp hw with ⟨k, _, rfl⟩; exact (mem_allWords_iff m _).mpr (E.orbit_length x k)
    simp [pts, N] at hle

/-- Fixed-length unary check `S = 1^{uT} 0^{|lenT| - uT}` in `SigmaB0Form`. -/
private def isFixedUnaryForm (S : Nat) (uT lenT : NumTerm) (iVar : Nat) : SigmaB0Form :=
  .and (.le uT lenT) (.bAll iVar lenT (.iff (.mem (.var iVar) S) (.lt (.var iVar) uT)))

private theorem sigmaB0MaxStrVar_isFixedUnaryForm (S : Nat) (uT lenT : NumTerm) (iVar : Nat) :
    sigmaB0MaxStrVar (isFixedUnaryForm S uT lenT iVar) ≤
      max S (max (numTermMaxStrVar uT) (numTermMaxStrVar lenT)) := by
  simp [isFixedUnaryForm, sigmaB0MaxStrVar, numTermMaxStrVar, SigmaB0Form.iff, SigmaB0Form.imp]; omega

private theorem getElem_fixedUnaryWord {u w k : Nat} (hu : u ≤ w) (hk : k < (fixedUnaryWord u w).length) :
    GetElem.getElem (fixedUnaryWord u w) k hk = decide (k < u) := by
  have hk' : k < w := by rw [fixedUnaryWord_length hu] at hk; exact hk
  simpa [OracleCircuit.lookup, List.getElem?_eq_getElem hk] using fixedUnaryWord_lookup hu hk'

private theorem sat_isFixedUnaryForm (uVar iVar : Nat) (lenT : NumTerm)
    (hlen0 : numTermMaxStrVar lenT = 0) (hlenC : numTermFreeVarsIn [] lenT = true)
    (hui : uVar ≠ iVar) (ρ : Nat → Nat) (x s : Word)
    (hs : s.length = lenT.eval zeroNumEnv (pairStrEnv x [])) :
    satSigmaB0 ρ (pairStrEnv x s) (isFixedUnaryForm 1 (.var uVar) lenT iVar) = true ↔
      ρ uVar ≤ s.length ∧ s = fixedUnaryWord (ρ uVar) s.length := by
  have hl : lenT.evalLen ρ (fun X => (pairStrEnv x s X).length) = s.length := by
    rw [hs]; exact numTerm_closed_eval_pair lenT hlen0 hlenC ρ x s
  simp only [isFixedUnaryForm, satSigmaB0, Bool.and_eq_true, List.all_eq_true, List.mem_range,
    satSigmaB0_iff, beq_iff_eq, decide_eq_true_eq, NumTerm.eval, hl, NumTerm.evalLen,
    updateEnv_same, updateEnv_ne _ _ hui, pairStrEnv_one]
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, List.ext_getElem (fixedUnaryWord_length hu).symm fun i hi₁ hi₂ => ?_⟩
    have hbi := hall i hi₁
    simp only [OracleCircuit.lookup, List.getElem?_eq_getElem hi₁, Option.getD_some] at hbi
    rw [hbi, getElem_fixedUnaryWord hu hi₂]
  · rintro ⟨hu, heq⟩
    refine ⟨hu, fun i hi => ?_⟩
    exact heq ▸ fixedUnaryWord_lookup hu hi

/-- Canonical `LOCAL-SEARCH` target encoding `sodAC0Problem`. -/
def sodLocalSearch : LocalSearchAC0Instance :=
  let vHasEdge := SigmaB0Form.or (.eq (.var 102) .zero)
    (.bEx 103 (.var 102) (matEdgeForm 0 (.var 101) (.var 103) (.var 102)))
  let valInner := SigmaB0Form.bEx 102 (.add (.var 101) .one)
    (.and (isFixedUnaryForm 1 (.var 102) (.len 0) 105) vHasEdge)
  let nextPick := SigmaB0Form.bEx 103 (.add (.var 101) .one)
    (.and (.lt (.var 102) (.var 103))
      (.and (matEdgeForm 0 (.var 101) (.var 102) (.var 103)) (.lt (.var 106) (.var 103))))
  { stateLen := .len 0, stateLen_str0 := rfl, stateLen_closed := rfl
    costBound := .len 0, costBound_str0 := rfl, costBound_closed := rfl
    initMap := { lenTerm := .len 0, bitVar := 0, bitForm := .const false }
    initMap_len := rfl, initMap_str0 := rfl, initMap_closed := rfl
    validForm := .bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101) valInner)
    validForm_str01 := by
      have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
      have hf := sigmaB0MaxStrVar_isFixedUnaryForm 1 (.var 102) (.len 0) 105
      have hm := sigmaB0MaxStrVar_matEdgeForm 0 (.var 101) (.var 103) (.var 102)
      simp only [numTermMaxStrVar] at hf hm
      simp only [sigmaB0MaxStrVar, numTermMaxStrVar, valInner, vHasEdge]; omega
    validForm_closed := by rfl
    nextMap :=
      { lenTerm := .len 0, bitVar := 106
        bitForm := .bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101)
          (.bEx 102 (.add (.var 101) .one) (.and (isFixedUnaryForm 1 (.var 102) (.len 0) 105) nextPick))) }
    nextMap_len := rfl
    nextMap_str01 := by
      have hu := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
      have hf := sigmaB0MaxStrVar_isFixedUnaryForm 1 (.var 102) (.len 0) 105
      have hm := sigmaB0MaxStrVar_matEdgeForm 0 (.var 101) (.var 102) (.var 103)
      simp only [numTermMaxStrVar] at hf hm
      simp only [strDefMaxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar, nextPick]; omega
    nextMap_closed := by rfl
    cVar := 104
    costForm := .bEx 102 (.add (.len 0) .one)
      (.and (isFixedUnaryForm 1 (.var 102) (.len 0) 105) (.eq (.add (.var 102) (.var 104)) (.len 0)))
    costForm_str01 := by
      have hf := sigmaB0MaxStrVar_isFixedUnaryForm 1 (.var 102) (.len 0) 105
      simp only [numTermMaxStrVar] at hf; simp only [sigmaB0MaxStrVar, numTermMaxStrVar]; omega
    costForm_closed := by rfl }

/-- `SoD ≤_{AC⁰} LOCAL-SEARCH`: universal `sodAC0Problem` reduces to `sodLocalSearch`. -/
def sod_reduces_to_localSearch : AC0ManyOneReduces sodAC0Problem sodLocalSearch.toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := by simp
  witMap := { maxLen := .len 1, lenVar := 0, lenForm := .neg (.mem (.var 0) 1), bitVar := 0, bitForm := .const true }
  witMap_str01 := by simp [AC0StrFn.maxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar]
  correct := by
    intro z y' hq; simp only [idStrFn_eval, pairStrEnv_zero] at hq
    rw [LocalSearchAC0Instance.Sol_iff] at hq; rw [sodAC0Problem_Sol_iff]
    have hsl : sodLocalSearch.stateLen.eval zeroNumEnv (pairStrEnv z []) = z.length := rfl
    have hinit : sodLocalSearch.init z = List.replicate z.length false := by
      dsimp only [LocalSearchAC0Instance.init, sodLocalSearch, SigmaB0StrDef.eval]
      simp [NumTerm.eval, NumTerm.evalLen, pairStrEnv, satSigmaB0, List.map_const']
    have hval_iff : ∀ s, s.length = z.length → (sodLocalSearch.valid z s = true ↔
        ∃ m < z.length, satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true ∧
          ∃ u ≤ m, s = fixedUnaryWord u z.length ∧
            (u = 0 ∨ ∃ w < u, OracleCircuit.lookup z ((m + 1) + w * (m + 1) + u) = true)) := by
      intro s hs; dsimp only [LocalSearchAC0Instance.valid, sodLocalSearch]
      simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨m, hm, hhdr, u, hu, hfix, hdisj⟩
        have hfx := (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z s hs).mp hfix
        simp only [updateEnv_same, hs] at hfx
        refine ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm,
          (unaryHeader_congr (pairStrEnv z s) _ z m rfl).symm.trans hhdr, u,
          Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hu), hfx.2, hdisj.elim
            (fun h => Or.inl (by simpa [NumTerm.eval, updateEnv] using h))
            (fun ⟨w, hw, he⟩ => Or.inr ⟨w, by simpa [NumTerm.eval, updateEnv] using hw, by
              simpa [matEdgeForm, matEdgeIdx, satSigmaB0, NumTerm.eval, updateEnv,
                pairStrEnv, Nat.add_assoc] using he⟩)⟩
      · rintro ⟨m, hm, hhdr, u, hu, hseq, hdisj⟩
        refine ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm,
          (unaryHeader_congr (pairStrEnv z s) _ z m rfl).trans hhdr,
          u, by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hu,
          (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z s hs).mpr
            ⟨by simp [updateEnv, hs]; omega, by rw [hs, hseq]; simp [updateEnv]⟩, hdisj.elim
            (fun h => Or.inl (by simp [NumTerm.eval, updateEnv, h]))
            (fun ⟨w, hw, he⟩ => Or.inr ⟨w, by simpa [NumTerm.eval, updateEnv] using hw, by
              simpa [matEdgeForm, matEdgeIdx, satSigmaB0, NumTerm.eval, updateEnv,
                pairStrEnv, Nat.add_assoc] using he⟩)⟩
    have hcost_u : ∀ u ≤ z.length, sodLocalSearch.cost z (fixedUnaryWord u z.length) = z.length - u := by
      intro u hu; dsimp only [LocalSearchAC0Instance.cost, sodLocalSearch]
      have hf_len : (fixedUnaryWord u z.length).length = z.length := fixedUnaryWord_length hu
      change firstSatFrom _ 0 z.length = z.length - u; symm; rw [eq_firstSatFrom_iff]
      have hsat_iff : ∀ c, satSigmaB0 (updateEnv zeroNumEnv 104 c) (pairStrEnv z (fixedUnaryWord u z.length))
          (.bEx 102 (.add (.len 0) .one)
            (.and (isFixedUnaryForm 1 (.var 102) (.len 0) 105) (.eq (.add (.var 102) (.var 104)) (.len 0)))) =
          true ↔ u + c = z.length := fun c => by
        simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨fun ⟨u', _, hfix, heq⟩ => ?_, fun hadd => ⟨u,
            by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using Nat.lt_succ_of_le hu,
            (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z _ hf_len).mpr
              ⟨by simp [updateEnv, hf_len, hu], by simp [updateEnv, hf_len]⟩,
            by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hadd⟩⟩
        have hfx := (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z _ hf_len).mp hfix
        simp only [updateEnv_same, hf_len] at hfx
        have hu'eq := fixedUnaryWord_inj hfx.1 hu hfx.2.symm; subst u'
        simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using heq
      refine ⟨Nat.zero_le _, by simp, Or.inl ⟨(hsat_iff (z.length - u)).mpr (by omega), fun k _ hk => ?_⟩⟩
      by_contra hkt; have hkt' := Bool.eq_true_of_not_eq_false hkt; rw [hsat_iff] at hkt'; omega
    by_cases hhas : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true
    · rcases (hasUnaryHeader_iff z).mp hhas with ⟨m, hm', hhdr⟩
      have hinit_val : sodLocalSearch.valid z (sodLocalSearch.init z) = true := (hval_iff _
        (by rw [hinit, List.length_replicate])).mpr
        ⟨m, hm', hhdr, 0, Nat.zero_le _, by rw [hinit]; exact (fixedUnaryWord_zero _).symm, Or.inl rfl⟩
      rcases hq with ⟨hbad, _⟩ | ⟨hy'len, hval, hopt⟩
      · rw [hinit_val] at hbad; cases hbad
      · rw [hsl] at hy'len
        rcases (hval_iff y' hy'len).mp hval with ⟨m', _, hhdr', u, hu, rfl, hdisj⟩
        have hmeq : m' = m := unaryMatrixHeader_unique zeroNumEnv (pairStrEnv z []) 0 100 101 (by decide) hhdr' hhdr
        subst m'
        have hno_out : ∀ v ≤ m, u < v → OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v) = false := by
          by_contra hex; push Not at hex; rcases hex with ⟨v₀, hv₀, huv₀, he₀⟩
          let pred : Nat → Bool := fun v => decide (u < v) && OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v)
          set vMax := findMaxSat pred m
          have hv_spec := findMaxSat_spec_gen pred v₀ m hv₀
            (by simp [pred, huv₀, Bool.eq_true_of_not_eq_false he₀])
          have hvMax_le : vMax ≤ m := findMaxSat_le pred m
          have hvMax_p : u < vMax ∧ OracleCircuit.lookup z ((m + 1) + u * (m + 1) + vMax) = true := by
            simpa [pred, Bool.and_eq_true, decide_eq_true_eq] using hv_spec.1
          have hful : (fixedUnaryWord u z.length).length = z.length := fixedUnaryWord_length (by omega)
          have hvm_len : (fixedUnaryWord vMax z.length).length = z.length := fixedUnaryWord_length (by omega)
          have hnext_eq : sodLocalSearch.next z (fixedUnaryWord u z.length) = fixedUnaryWord vMax z.length := by
            refine List.ext_getElem (by
              simp [LocalSearchAC0Instance.next, sodLocalSearch, SigmaB0StrDef.eval,
                NumTerm.eval, NumTerm.evalLen, pairStrEnv, hvm_len]) fun k hk₁ hk₂ => ?_
            simp only [LocalSearchAC0Instance.next, sodLocalSearch, SigmaB0StrDef.eval, List.getElem_map,
              List.getElem_range, getElem_fixedUnaryWord (by omega : vMax ≤ z.length) hk₂, NumTerm.eval,
              NumTerm.evalLen, pairStrEnv]
            apply Bool.eq_iff_iff.mpr; simp only [satSigmaB0, List.any_eq_true, List.mem_range,
              Bool.and_eq_true, decide_eq_true_eq]
            constructor
            · rintro ⟨m₁, _, hhdr₁, u₁, _, hfix₁, v₁, hv₁, huv₁, he₁, hkv₁⟩
              have hm1_eq := unaryHeader_uniq (pairStrEnv z (fixedUnaryWord u z.length)) _ z rfl hhdr₁ hhdr
              subst m₁
              have hfx := (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z
                (fixedUnaryWord u z.length) hful).mp hfix₁
              simp only [updateEnv_same, hful] at hfx
              have hu1_eq := fixedUnaryWord_inj hfx.1 (by omega : u ≤ z.length) hfx.2.symm; subst u₁
              have hv1_le : v₁ ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hv₁)
              have huv1' : u < v₁ := by simpa [NumTerm.eval, updateEnv] using huv₁
              have he1' : OracleCircuit.lookup z ((m + 1) + u * (m + 1) + v₁) = true := by
                simpa [matEdgeForm, matEdgeIdx, satSigmaB0, NumTerm.eval, updateEnv,
                  pairStrEnv, Nat.add_assoc] using he₁
              have hkv1' : k < v₁ := by simpa [NumTerm.eval, updateEnv] using hkv₁
              by_contra hkv_not
              have : v₁ ≤ vMax := by
                by_contra hgt; have hf := hv_spec.2 v₁ (by omega) hv1_le; simp [pred, huv1', he1'] at hf
              omega
            · intro hkv
              exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm',
                (unaryHeader_congr (pairStrEnv z _) _ z m rfl).trans hhdr,
                u, by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hu,
                (sat_isFixedUnaryForm 102 105 (.len 0) rfl rfl (by decide) _ z (fixedUnaryWord u z.length) hful).mpr
                  ⟨by simp [updateEnv, hful]; omega, by simp [updateEnv, hful]⟩,
                vMax, by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hvMax_le,
                by simpa [NumTerm.eval, updateEnv] using hvMax_p.1,
                by simpa [matEdgeForm, matEdgeIdx, satSigmaB0, NumTerm.eval, updateEnv,
                  pairStrEnv, Nat.add_assoc] using hvMax_p.2,
                by simpa [NumTerm.eval, updateEnv] using hkv⟩
          rw [hnext_eq] at hopt
          rcases hopt with hnv | hcost_le
          · have hnv' := (hval_iff _ (fixedUnaryWord_length (by omega))).mpr
              ⟨m, hm', hhdr, vMax, hvMax_le, rfl, Or.inr ⟨u, hvMax_p.1, hvMax_p.2⟩⟩
            rw [hnv'] at hnv; cases hnv
          · rw [hcost_u u (by omega), hcost_u vMax (by omega)] at hcost_le; omega
        rw [unaryTrueStrFn_eval,
          show (NumTerm.len 1).eval zeroNumEnv (pairStrEnv z (fixedUnaryWord u z.length)) = z.length from
            fixedUnaryWord_length (by omega)]
        have hfs : firstSatFrom (fun w => satSigmaB0 (updateEnv zeroNumEnv 0 w)
            (pairStrEnv z (fixedUnaryWord u z.length)) (.neg (.mem (.var 0) 1))) 0 z.length = u := by
          symm; rw [eq_firstSatFrom_iff]; refine ⟨Nat.zero_le _, by omega, Or.inl ⟨?_, fun k _ hk => ?_⟩⟩
          · simp [satSigmaB0, NumTerm.eval, updateEnv, pairStrEnv,
              fixedUnaryWord_lookup (u := u) (w := z.length) (k := u) (by omega) (by omega)]
          · simp [satSigmaB0, NumTerm.eval, updateEnv, pairStrEnv,
              fixedUnaryWord_lookup (u := u) (w := z.length) (k := k) (by omega) (by omega), hk]
        rw [hfs]; exact Or.inr ⟨m, hm', hhdr, u, hu, rfl, hdisj.elim
          (fun h0 => Or.inl ⟨h0, fun v hv _ => by simpa [h0] using hno_out v hv (by omega)⟩)
          (fun ⟨w, hw, he⟩ => Or.inr ⟨by omega, ⟨w, hw, he⟩, hno_out⟩)⟩
    · have hfalse := Bool.eq_false_iff.mpr hhas
      rcases hq with ⟨_, rfl⟩ | ⟨hy'len, hval, _⟩
      · rw [unaryTrueStrFn_eval, show (NumTerm.len 1).eval zeroNumEnv (pairStrEnv z []) = 0 from rfl]
        simp only [firstSatFrom]; exact Or.inl ⟨hfalse, rfl⟩
      · exfalso; rw [hsl] at hy'len; rcases (hval_iff y' hy'len).mp hval with ⟨m, hm, hhdr, _⟩
        exact absurd ((hasUnaryHeader_iff z).mpr ⟨m, hm, hhdr⟩) (by simp [hfalse])

/-- `ITER ≤_{AC⁰} LOCAL-SEARCH`: every `BoundedIterInstance` reduces to `sodLocalSearch`. -/
def boundedIter_reduces_to_localSearch (I : BoundedIterInstance) :
    AC0ManyOneReduces I.toSearchProblem sodLocalSearch.toSearchProblem :=
  (boundedIter_reduces_to_sod I).trans sod_reduces_to_localSearch

private def inPathForm (mT xT : NumTerm) : SigmaB0Form :=
  .or (.eq xT .zero) (.and (.le xT mT) (.mem xT 1))

private def isLastPathForm (mT uT : NumTerm) : SigmaB0Form :=
  .and (inPathForm mT uT) (.bAll 105 (.add mT .one) (.imp (.lt uT (.var 105)) (.neg (.mem (.var 105) 1))))

private def validPathForm (mT : NumTerm) : SigmaB0Form :=
  .and (.neg (.mem .zero 1)) (.and (.bAll 107 (.len 0) (.imp (.lt mT (.var 107)) (.neg (.mem (.var 107) 1))))
    (.bAll 103 (.add mT .one) (.imp (.mem (.var 103) 1) (.bEx 102 (.var 103)
      (.and (.or (.eq (.var 102) .zero) (.mem (.var 102) 1))
        (.and (.bAll 105 (.var 103) (.imp (.lt (.var 102) (.var 105)) (.neg (.mem (.var 105) 1))))
          (matSuccForm 0 mT (.var 102) (.var 103) 104)))))))

private theorem sigmaB0MaxStrVar_isLastPathForm (mT uT : NumTerm) :
    sigmaB0MaxStrVar (isLastPathForm mT uT) ≤ max 1 (max (numTermMaxStrVar mT) (numTermMaxStrVar uT)) := by
  simp [isLastPathForm, inPathForm, sigmaB0MaxStrVar, SigmaB0Form.imp, numTermMaxStrVar]; omega

private theorem sigmaB0MaxStrVar_validPathForm (mT : NumTerm) :
    sigmaB0MaxStrVar (validPathForm mT) ≤ max 1 (numTermMaxStrVar mT) := by
  have hm := sigmaB0MaxStrVar_matSuccForm 0 mT (.var 102) (.var 103) 104
  simp only [numTermMaxStrVar] at hm
  simp [validPathForm, sigmaB0MaxStrVar, SigmaB0Form.imp, numTermMaxStrVar]; omega

private def iterSuccExForm : SigmaB0Form :=
  .bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101) (.and (validPathForm (.var 101))
    (.bEx 102 (.add (.var 101) .one) (.and (isLastPathForm (.var 101) (.var 102))
      (.and (.le (.var 106) (.var 101))
        (.and (.lt (.var 102) (.var 106)) (matSuccForm 0 (.var 101) (.var 102) (.var 106) 104)))))))

private def iterPredExForm : SigmaB0Form :=
  .bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101) (.and (validPathForm (.var 101))
    (.and (.lt .zero (.var 106)) (isLastPathForm (.var 101) (.var 106)))))

/-- Canonical `END-OF-LINE` instance encoding `iterAC0Problem`: vertices are subsets
`V ⊆ [1, m]` forming a valid prefix of the successor chain starting at `0^|z|`. -/
def iterToEoL : EoLAC0Instance where
  vertLen := .len 0
  vertLen_str0 := rfl
  vertLen_closed := rfl
  succMap := { lenTerm := .len 0, bitVar := 106, bitForm := .or (.mem (.var 106) 1) iterSuccExForm }
  succMap_len := rfl
  succMap_str01 := by
    have hh := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
    have hv := sigmaB0MaxStrVar_validPathForm (.var 101)
    have hl := sigmaB0MaxStrVar_isLastPathForm (.var 101) (.var 102)
    have hm := sigmaB0MaxStrVar_matSuccForm 0 (.var 101) (.var 102) (.var 106) 104
    simp only [numTermMaxStrVar] at hv hl hm
    simp only [iterSuccExForm, strDefMaxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  succMap_closed := by rfl
  predMap := { lenTerm := .len 0, bitVar := 106, bitForm := .and (.mem (.var 106) 1) (.neg iterPredExForm) }
  predMap_len := rfl
  predMap_str01 := by
    have hh := sigmaB0MaxStrVar_unaryMatrixHeader 0 100 101
    have hv := sigmaB0MaxStrVar_validPathForm (.var 101)
    have hl := sigmaB0MaxStrVar_isLastPathForm (.var 101) (.var 106)
    simp only [numTermMaxStrVar] at hv hl
    simp only [iterPredExForm, strDefMaxStrVar, sigmaB0MaxStrVar, numTermMaxStrVar]; omega
  predMap_closed := by rfl

private theorem word_ext_lookup {a b : Word} (hl : a.length = b.length)
    (h : ∀ k < a.length, OracleCircuit.lookup a k = OracleCircuit.lookup b k) : a = b :=
  List.ext_getElem hl fun k hk₁ hk₂ => by
    simpa [OracleCircuit.lookup, List.getElem?_eq_getElem hk₁, List.getElem?_eq_getElem hk₂] using h k hk₁

private theorem iterToEoL_succ_lookup (z v : Word) {k : Nat} (hk : k < z.length) :
    OracleCircuit.lookup (iterToEoL.succ z v) k =
      (OracleCircuit.lookup v k || satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v) iterSuccExForm) := by
  dsimp only [EoLAC0Instance.succ, iterToEoL, SigmaB0StrDef.eval, OracleCircuit.lookup,
    NumTerm.eval, NumTerm.evalLen]
  rw [List.getElem?_map, pairStrEnv_zero, List.getElem?_range hk, Option.map_some, Option.getD_some]
  simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, pairStrEnv_one, OracleCircuit.lookup]

private theorem iterToEoL_pred_lookup (z v : Word) {k : Nat} (hk : k < z.length) :
    OracleCircuit.lookup (iterToEoL.pred z v) k =
      (OracleCircuit.lookup v k && !satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v) iterPredExForm) := by
  dsimp only [EoLAC0Instance.pred, iterToEoL, SigmaB0StrDef.eval, OracleCircuit.lookup,
    NumTerm.eval, NumTerm.evalLen]
  rw [List.getElem?_map, pairStrEnv_zero, List.getElem?_range hk, Option.map_some, Option.getD_some]
  simp [satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv_same, pairStrEnv_one, OracleCircuit.lookup]

private theorem iterToEoL_succ_pred_noHeader {z v : Word}
    (hno : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = false)
    (hv : v.length = z.length) : iterToEoL.succ z v = v ∧ iterToEoL.pred z v = v := by
  have hnone : ∀ {f : SigmaB0Form} {k}, satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v)
      (.bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101) f)) = false := fun {f k} =>
    Bool.eq_false_iff.mpr fun h => by
      simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
      rcases h with ⟨m, hm, hhdr, _⟩
      have hm' : m < z.length := by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm
      rw [(hasUnaryHeader_iff z).mpr ⟨m, hm', (unaryHeader_congr (pairStrEnv z v) _ z m rfl).symm.trans hhdr⟩] at hno
      cases hno
  exact ⟨word_ext_lookup ((iterToEoL.succ_length z v).trans hv.symm) fun k hk => by
      have hkz : k < z.length := by rw [iterToEoL.succ_length] at hk; exact hk
      rw [iterToEoL_succ_lookup z v hkz, iterSuccExForm, hnone, Bool.or_false],
    word_ext_lookup ((iterToEoL.pred_length z v).trans hv.symm) fun k hk => by
      have hkz : k < z.length := by rw [iterToEoL.pred_length] at hk; exact hk
      rw [iterToEoL_pred_lookup z v hkz, iterPredExForm, hnone]
      simp⟩

private def validPathProp (z : Word) (m : Nat) (v : Word) : Prop :=
  OracleCircuit.lookup v 0 = false ∧ (∀ k > m, OracleCircuit.lookup v k = false) ∧
    ∀ a ≤ m, OracleCircuit.lookup v a = true → ∃ u < a, (u = 0 ∨ OracleCircuit.lookup v u = true) ∧
      (∀ j, u < j → j < a → OracleCircuit.lookup v j = false) ∧ a = matSucc z m u

private theorem sat_validPathForm {z v : Word} {m : Nat} (hv : v.length = z.length) :
    satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z v) (validPathForm (.var 101)) = true ↔
      validPathProp z m v := by
  simp only [validPathForm, satSigmaB0, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq, SigmaB0Form.imp]
  have hgt_imp : (∀ x < z.length, decide (m < x) = false ∨ OracleCircuit.lookup v x = false) ↔
      ∀ k > m, OracleCircuit.lookup v k = false :=
    ⟨fun h k hk => if hkz : k < z.length then (h k hkz).resolve_left (by simp [hk]) else
      by simp [OracleCircuit.lookup, List.getElem?_eq_none (by omega : v.length ≤ k)],
     fun h k hk => if hmk : m < k then Or.inr (h k hmk) else Or.inl (by simp [hmk])⟩
  refine ⟨fun ⟨hv0, hgt, hall⟩ => ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hv0,
      hgt_imp.mp (by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hgt), fun a ha hva => ?_⟩,
    fun ⟨hv0, hgt, hall⟩ => ⟨by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hv0,
      by simpa [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv] using hgt_imp.mpr hgt, fun a ha => ?_⟩⟩
  · rcases hall a (by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le ha) with hb | ⟨u, hu, h0u, hno, hms⟩
    · simp [NumTerm.eval, updateEnv, pairStrEnv, hva] at hb
    · have hm_s := (sat_matSuccForm _ (pairStrEnv z v) 0 (.var 101) (.var 102) (.var 103) 104 (by decide)
        (by decide) (by simpa [NumTerm.eval, updateEnv] using ha)).mp hms
      refine ⟨u, by simpa [NumTerm.eval, updateEnv] using hu,
        by simpa [NumTerm.eval, updateEnv, pairStrEnv] using h0u, fun j huj hja => ?_,
        by simpa [NumTerm.eval, updateEnv, pairStrEnv] using hm_s⟩
      rcases hno j (by simpa [NumTerm.eval, updateEnv] using hja) with hb | hf
      · simp [NumTerm.eval, updateEnv, huj] at hb
      · simpa [NumTerm.eval, updateEnv, pairStrEnv] using hf
  · have ha' : a ≤ m := Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using ha)
    if hva : OracleCircuit.lookup v a = true then
      rcases hall a ha' hva with ⟨u, hua, h0u, hno, hms⟩
      refine Or.inr ⟨u, by simpa [NumTerm.eval, updateEnv] using hua,
        by simpa [NumTerm.eval, updateEnv, pairStrEnv] using h0u, fun j hj => ?_,
        (sat_matSuccForm _ (pairStrEnv z v) 0 (.var 101) (.var 102) (.var 103) 104 (by decide) (by decide)
          (by simpa [NumTerm.eval, updateEnv] using ha')).mpr
          (by simpa [NumTerm.eval, updateEnv, pairStrEnv] using hms)⟩
      have hja : j < a := by simpa [NumTerm.eval, updateEnv] using hj
      exact if huj : u < j then Or.inr (by simpa [NumTerm.eval, updateEnv, pairStrEnv] using hno j huj hja)
        else Or.inl (by simp [NumTerm.eval, updateEnv, huj])
    else exact Or.inl (by simp [NumTerm.eval, updateEnv, pairStrEnv, hva])

private theorem sat_isLastPathForm {z v : Word} {m uVar u : Nat} (_hu1 : uVar ≠ 101) (hu5 : uVar ≠ 105)
    {ρ : Nat → Nat} (hr1 : ρ 101 = m) (hru : ρ uVar = u) :
    satSigmaB0 ρ (pairStrEnv z v) (isLastPathForm (.var 101) (.var uVar)) = true ↔
      (u = 0 ∨ (u ≤ m ∧ OracleCircuit.lookup v u = true)) ∧ ∀ j ≤ m, u < j → OracleCircuit.lookup v j = false := by
  simp only [isLastPathForm, inPathForm, satSigmaB0, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.mem_range, decide_eq_true_eq, SigmaB0Form.imp, NumTerm.eval, NumTerm.evalLen,
    updateEnv, pairStrEnv, hr1, hru, hu5, ite_false, ite_true, Nat.lt_succ_iff]
  exact ⟨fun ⟨h1, h2⟩ => ⟨h1, fun j hj huj => (h2 j hj).resolve_left (by simp [huj])⟩,
    fun ⟨h1, h2⟩ => ⟨h1, fun j hj => if huj : u < j then Or.inr (h2 j hj huj) else Or.inl (by simp [huj])⟩⟩

private theorem validPath_max {z v : Word} {m : Nat} (_hvp : validPathProp z m v) :
    let u := findMaxSat (OracleCircuit.lookup v) m
    u ≤ m ∧ (u = 0 ∨ (0 < u ∧ OracleCircuit.lookup v u = true)) ∧
      (∀ j ≤ m, u < j → OracleCircuit.lookup v j = false) ∧
      (∀ w ≤ m, (w = 0 ∨ (w ≤ m ∧ OracleCircuit.lookup v w = true)) →
        (∀ j ≤ m, w < j → OracleCircuit.lookup v j = false) → w = u) := by
  intro u; have hul : u ≤ m := findMaxSat_le _ m
  by_cases hpos : u = 0
  · refine ⟨hul, Or.inl hpos, fun j hj huj => ?_, fun w hw hwu hjw => ?_⟩
    · by_contra hjt
      have hf := (findMaxSat_spec_gen (OracleCircuit.lookup v) j m hj
        (Bool.eq_true_of_not_eq_false hjt)).2 j (by omega) hj
      exact absurd hf hjt
    · by_contra hwn
      have hf := (findMaxSat_spec_gen (OracleCircuit.lookup v) w m hw
        (hwu.resolve_left (by omega)).2).2 w (by omega) hw
      rw [(hwu.resolve_left (by omega)).2] at hf; cases hf
  · obtain ⟨w₀, hw₀, hv₀⟩ : ∃ w ≤ m, OracleCircuit.lookup v w = true := by
      by_contra hnone; push Not at hnone
      suffices ∀ n, (∀ k ≤ n, k = 0 ∨ OracleCircuit.lookup v k = false) → findMaxSat (OracleCircuit.lookup v) n = 0 from
        hpos (this m fun k hk => if hk0 : k = 0 then Or.inl hk0 else Or.inr (Bool.eq_false_iff.mpr (hnone k hk)))
      intro n; induction n with
      | zero => intro _; rfl
      | succ n ih =>
          intro hn; dsimp only [findMaxSat]
          have hnf : OracleCircuit.lookup v (n + 1) = false :=
            (hn (n + 1) (Nat.le_refl _)).resolve_left (Nat.succ_ne_zero n)
          rw [ite_eq_right_iff.mpr fun h => by rw [hnf] at h; cases h]
          exact ih fun k hk => hn k (Nat.le_trans hk (Nat.le_succ n))
    have hsp := findMaxSat_spec_gen (OracleCircuit.lookup v) w₀ m hw₀ hv₀
    refine ⟨hul, Or.inr ⟨Nat.pos_of_ne_zero hpos, hsp.1⟩, fun j hj huj => hsp.2 j huj hj, fun w hw hwu hjw => ?_⟩
    · rcases hwu with rfl | ⟨_, hwt⟩
      · exact False.elim (by have := hjw u hul (Nat.pos_of_ne_zero hpos); rw [hsp.1] at this; cases this)
      · by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
        · have := hjw u hul hlt; rw [hsp.1] at this; cases this
        · have := hsp.2 w hgt hw; rw [hwt] at this; cases this

private theorem iterToEoL_succ_pred {z v : Word} {m : Nat} (hm : m < z.length)
    (hhdr : satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true)
    (hv : v.length = z.length) :
    (¬ validPathProp z m v → iterToEoL.succ z v = v ∧ iterToEoL.pred z v = v) ∧
    (validPathProp z m v → let u := findMaxSat (OracleCircuit.lookup v) m
      (matSucc z m u ≤ u → iterToEoL.succ z v = v) ∧
      (u < matSucc z m u → iterToEoL.succ z v = (List.range z.length).map fun k =>
        decide (k = matSucc z m u) || OracleCircuit.lookup v k) ∧
      iterToEoL.pred z v = (List.range z.length).map fun k => decide (k ≠ u) && OracleCircuit.lookup v k) := by
  have hls : (iterToEoL.succ z v).length = z.length := iterToEoL.succ_length z v
  have hlp : (iterToEoL.pred z v).length = z.length := iterToEoL.pred_length z v
  refine ⟨fun hnv => ?_, fun hvp => ?_⟩
  · have hnv_f : ∀ {g : SigmaB0Form} {k}, satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v)
        (.bEx 101 (.len 0) (.and (unaryMatrixHeader 0 100 101) (.and (validPathForm (.var 101)) g))) = false :=
      fun {g k} => Bool.eq_false_iff.mpr fun h => by
        simp only [satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
        rcases h with ⟨m₁, _, hhdr₁, hval₁, _⟩
        rw [unaryHeader_uniq (pairStrEnv z v) _ z rfl hhdr₁ hhdr] at hval₁
        exact hnv ((sat_validPathForm hv).mp hval₁)
    exact ⟨word_ext_lookup (hls.trans hv.symm) fun k hk => by
        rw [iterToEoL_succ_lookup z v (hls ▸ hk), iterSuccExForm, hnv_f, Bool.or_false],
      word_ext_lookup (hlp.trans hv.symm) fun k hk => by
        rw [iterToEoL_pred_lookup z v (hlp ▸ hk), iterPredExForm, hnv_f]; simp⟩
  · have hu_sp := validPath_max hvp; set u := findMaxSat (OracleCircuit.lookup v) m
    have hs_sat : ∀ k, satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v) iterSuccExForm =
        decide (u < k ∧ k = matSucc z m u) := fun k => Bool.eq_iff_iff.mpr <| by
      simp only [iterSuccExForm, satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨m₁, _, hhdr₁, _, u', hu', hlast', hkm, huk, hms⟩ => ?_, fun ⟨huk, hkeq⟩ => ?_⟩
      · rw [unaryHeader_uniq (pairStrEnv z v) _ z rfl hhdr₁ hhdr] at hu' hlast' hkm hms
        have hls' := (sat_isLastPathForm (z := z) (v := v) (m := m) (uVar := 102) (u := u')
          (by decide) (by decide) (by simp [updateEnv]) rfl).mp hlast'
        have hu'_eq := hu_sp.2.2.2 u' (Nat.lt_succ_iff.mp (by simpa [NumTerm.eval, updateEnv] using hu')) hls'.1 hls'.2
        have hms' := (sat_matSuccForm _ (pairStrEnv z v) 0 (.var 101) (.var 102) (.var 106) 104 (by decide) (by decide)
          (by simpa [NumTerm.eval, updateEnv] using hkm)).mp hms
        simp only [NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hu'_eq] at huk hms'; exact ⟨huk, hms'⟩
      · subst hkeq; have hw_le := matSucc_le z m u
        exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm,
          (unaryHeader_congr (pairStrEnv z v) _ z m rfl).trans hhdr,
          (sat_validPathForm hv).mpr hvp, u, by simpa [NumTerm.eval, updateEnv] using Nat.lt_succ_of_le hu_sp.1,
          (sat_isLastPathForm (z := z) (v := v) (m := m) (uVar := 102) (u := u) (by decide) (by decide)
            (by simp [updateEnv]) rfl).mpr
            ⟨hu_sp.2.1.elim Or.inl fun ⟨_, hvt⟩ => Or.inr ⟨hu_sp.1, hvt⟩, hu_sp.2.2.1⟩,
          by simpa [NumTerm.eval, updateEnv] using hw_le, by simpa [NumTerm.eval, updateEnv] using huk,
          (sat_matSuccForm _ (pairStrEnv z v) 0 (.var 101) (.var 102) (.var 106) 104 (by decide) (by decide)
            (by simpa [NumTerm.eval, updateEnv] using hw_le)).mpr (by simp [NumTerm.eval, updateEnv, pairStrEnv])⟩
    have hp_sat : ∀ k, satSigmaB0 (updateEnv zeroNumEnv 106 k) (pairStrEnv z v) iterPredExForm =
        decide (0 < k ∧ k = u) := fun k => Bool.eq_iff_iff.mpr <| by
      simp only [iterPredExForm, satSigmaB0, List.any_eq_true, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨fun ⟨m₁, _, hhdr₁, _, hk0, hlast'⟩ => ?_, fun ⟨hk0, hkeq⟩ => ?_⟩
      · rw [unaryHeader_uniq (pairStrEnv z v) _ z rfl hhdr₁ hhdr] at hlast'
        have hls' := (sat_isLastPathForm (z := z) (v := v) (m := m) (uVar := 106) (u := k)
          (by decide) (by decide) (by simp [updateEnv]) (by simp [updateEnv])).mp hlast'
        exact ⟨by simpa [NumTerm.eval, updateEnv] using hk0,
          hu_sp.2.2.2 k (hls'.1.elim (by omega) And.left) hls'.1 hls'.2⟩
      · subst hkeq
        exact ⟨m, by simpa [NumTerm.eval, NumTerm.evalLen, pairStrEnv] using hm,
          (unaryHeader_congr (pairStrEnv z v) _ z m rfl).trans hhdr,
          (sat_validPathForm hv).mpr hvp, by simpa [NumTerm.eval, updateEnv] using hk0,
          (sat_isLastPathForm (z := z) (v := v) (m := m) (uVar := 106) (u := u) (by decide) (by decide)
            (by simp [updateEnv]) (by simp [updateEnv])).mpr
            ⟨Or.inr ⟨hu_sp.1, (hu_sp.2.1.resolve_left (by omega)).2⟩, hu_sp.2.2.1⟩⟩
    refine ⟨fun hle => word_ext_lookup (hls.trans hv.symm) fun k hk => by
        rw [iterToEoL_succ_lookup z v (hls ▸ hk), hs_sat k,
          decide_eq_false (by rintro ⟨h1, rfl⟩; omega), Bool.or_false],
      fun hlt => word_ext_lookup (by rw [List.length_map, List.length_range]; exact hls) fun k hk => by
        have hkz : k < z.length := hls ▸ hk
        rw [iterToEoL_succ_lookup z v hkz, hs_sat k]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some, Bool.or_comm]
        congr 1; exact Bool.eq_iff_iff.mpr
          (by simp only [decide_eq_true_eq]; exact ⟨And.right, fun hk => ⟨hk ▸ hlt, hk⟩⟩),
      word_ext_lookup (by rw [List.length_map, List.length_range]; exact hlp) fun k hk => by
        have hkz : k < z.length := hlp ▸ hk
        rw [iterToEoL_pred_lookup z v hkz, hp_sat k]
        dsimp only [OracleCircuit.lookup]
        rw [List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some, Bool.and_comm]
        by_cases hku : k = u
        · subst hku; if hu0 : u = 0 then simp [hu0]; exact hvp.1 else simp [Nat.pos_of_ne_zero hu0]
        · simp [hku]⟩

private theorem iterToEoL_step_out {z v : Word} {m : Nat} (hm : m < z.length)
    (hhdr : satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true)
    (hv : v.length = z.length) (hvp : validPathProp z m v)
    (hlt : findMaxSat (OracleCircuit.lookup v) m < matSucc z m (findMaxSat (OracleCircuit.lookup v) m)) :
    iterToEoL.hasOut z v = true := by
  set u := findMaxSat (OracleCircuit.lookup v) m; set w := matSucc z m u
  have hw_le := matSucc_le z m u; have hu_sp := validPath_max hvp
  have hs_eq := (iterToEoL_succ_pred hm hhdr hv).2 hvp |>.2.1 hlt
  set s := iterToEoL.succ z v; have hs_len : s.length = z.length := iterToEoL.succ_length z v
  have hsl : ∀ k < z.length, OracleCircuit.lookup s k = (decide (k = w) || OracleCircuit.lookup v k) := fun k hkz => by
    rw [show OracleCircuit.lookup s k = s[k]?.getD false from rfl,
      hs_eq, List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some]
  have hsl_all : ∀ k, OracleCircuit.lookup s k =
      if k < z.length then decide (k = w) || OracleCircuit.lookup v k else false := fun k =>
    if hkz : k < z.length then by simp only [hkz, ↓reduceIte]; exact hsl k hkz
    else by simp only [hkz, ↓reduceIte]; simp [OracleCircuit.lookup, List.getElem?_eq_none (by omega : s.length ≤ k)]
  have hvp_s : validPathProp z m s := by
    refine ⟨by rw [hsl 0 (by omega)]; simp [hvp.1, show 0 ≠ w by omega],
      fun k hk => by rw [hsl_all]; split_ifs <;> simp [hvp.2.1 k hk, show k ≠ w by omega], fun a ha hsa => ?_⟩
    rw [hsl a (by omega), Bool.or_eq_true, decide_eq_true_eq] at hsa
    rcases hsa with rfl | hva
    · refine ⟨u, hlt, hu_sp.2.1.elim Or.inl fun ⟨_, hvt⟩ => Or.inr (by rw [hsl u (by omega), hvt]; simp),
        fun j huj _ => by rw [hsl j (by omega)]; simp [hu_sp.2.2.1 j (by omega) huj, show j ≠ w by omega], rfl⟩
    · have hau : a ≤ u := by by_contra hgt; have := hu_sp.2.2.1 a ha (by omega); rw [hva] at this; cases this
      rcases hvp.2.2 a ha hva with ⟨u₀, hu₀a, h0u₀, hno₀, hms₀⟩
      exact ⟨u₀, hu₀a, h0u₀.elim Or.inl fun hvt => Or.inr (by rw [hsl u₀ (by omega), hvt]; simp),
        fun j huj hja => by rw [hsl j (by omega)]; simp [hno₀ j huj hja, show j ≠ w by omega], hms₀⟩
  have hs_max : findMaxSat (OracleCircuit.lookup s) m = w := by
    symm; refine (validPath_max hvp_s).2.2.2 w hw_le (Or.inr ⟨hw_le, by rw [hsl w (by omega)]; simp⟩) fun j hj hwj => ?_
    rw [hsl j (by omega), decide_eq_false (by omega), Bool.false_or, hu_sp.2.2.1 j hj (by omega)]
  have hp_eq := (iterToEoL_succ_pred hm hhdr hs_len).2 hvp_s |>.2.2
  rw [hs_max] at hp_eq
  have hps : iterToEoL.pred z s = v := word_ext_lookup ((iterToEoL.pred_length z s).trans hv.symm) fun k hk => by
    have hkz : k < z.length := by rw [iterToEoL.pred_length] at hk; exact hk
    conv_lhs => rw [OracleCircuit.lookup]
    rw [hp_eq, List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some, hsl k hkz]
    have h2 := hu_sp.2.2.1 w hw_le hlt
    by_cases hkw : k = w
    · subst hkw; simp [h2]
    · simp [hkw]
  have hs_nv : s ≠ v := fun heq => by
    have := congrArg (fun x => OracleCircuit.lookup x w) heq
    rw [hsl w (by omega), decide_eq_true rfl, Bool.true_or, hu_sp.2.2.1 w hw_le hlt] at this; cases this
  have hs_nz : s ≠ List.replicate z.length false := fun heq => by
    have := congrArg (fun x => OracleCircuit.lookup x w) heq
    rw [hsl w (by omega), decide_eq_true rfl, Bool.true_or] at this; simp [OracleCircuit.lookup] at this
  exact decide_eq_true ⟨hs_nv, hs_nz, hps⟩

private theorem iterToEoL_drop_in {z v : Word} {m : Nat} (hm : m < z.length)
    (hhdr : satSigmaB0 (updateEnv zeroNumEnv 101 m) (pairStrEnv z []) (unaryMatrixHeader 0 100 101) = true)
    (hv : v.length = z.length) (hvp : validPathProp z m v) (hvz : v ≠ List.replicate z.length false) :
    let u := findMaxSat (OracleCircuit.lookup v) m
    0 < u ∧ u ≤ m ∧ iterToEoL.hasIn z v = true ∧
      ∃ w < u, (w = 0 ∨ OracleCircuit.lookup v w = true) ∧
        (∀ j, w < j → j < u → OracleCircuit.lookup v j = false) ∧ u = matSucc z m w := by
  set u := findMaxSat (OracleCircuit.lookup v) m; have hu_sp := validPath_max hvp
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun hu0 => hvz <| word_ext_lookup (hv.trans List.length_replicate.symm)
    fun k hk => by
      have hkz : k < z.length := hv ▸ hk
      rw [show OracleCircuit.lookup (List.replicate z.length false) k = false by simp [OracleCircuit.lookup, hkz]]
      exact if hk0 : k = 0 then hk0 ▸ hvp.1
        else if hkm : k ≤ m then hu_sp.2.2.1 k hkm (by omega) else hvp.2.1 k (by omega)
  have hvu := (hu_sp.2.1.resolve_left (by omega)).2
  rcases hvp.2.2 u hu_sp.1 hvu with ⟨w, hwu, h0w, hno, hms⟩
  have hp_eq := (iterToEoL_succ_pred hm hhdr hv).2 hvp |>.2.2
  set p := iterToEoL.pred z v; have hp_len : p.length = z.length := iterToEoL.pred_length z v
  have hpl : ∀ k < z.length, OracleCircuit.lookup p k = (decide (k ≠ u) && OracleCircuit.lookup v k) := fun k hkz => by
    rw [show OracleCircuit.lookup p k = p[k]?.getD false from rfl,
      hp_eq, List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some]
  have hpl_all : ∀ k, OracleCircuit.lookup p k =
      if k < z.length then decide (k ≠ u) && OracleCircuit.lookup v k else false := fun k =>
    if hkz : k < z.length then by simp only [hkz, ↓reduceIte]; exact hpl k hkz
    else by simp only [hkz, ↓reduceIte]; simp [OracleCircuit.lookup, List.getElem?_eq_none (by omega : p.length ≤ k)]
  have hvp_p : validPathProp z m p := by
    refine ⟨by rw [hpl 0 (by omega)]; simp [hvp.1],
      fun k hk => by rw [hpl_all]; split_ifs <;> simp [hvp.2.1 k hk], fun a ha hpa => ?_⟩
    rw [hpl a (by omega), Bool.and_eq_true, decide_eq_true_eq] at hpa
    have hau : a < u := Nat.lt_of_le_of_ne
      (by by_contra hgt; have := hu_sp.2.2.1 a ha (by omega); rw [hpa.2] at this; cases this) hpa.1
    rcases hvp.2.2 a ha hpa.2 with ⟨u₀, hu₀a, h0u₀, hno₀, hms₀⟩
    exact ⟨u₀, hu₀a, h0u₀.elim Or.inl fun hvt =>
        Or.inr (by rw [hpl u₀ (by omega), decide_eq_true (by omega), hvt]; rfl),
      fun j huj hja => by rw [hpl j (by omega), hno₀ j huj hja, Bool.and_false], hms₀⟩
  have hp_max : findMaxSat (OracleCircuit.lookup p) m = w := by
    symm; refine (validPath_max hvp_p).2.2.2 w (by omega)
      (h0w.elim Or.inl fun hvt => Or.inr ⟨by omega, by rw [hpl w (by omega), decide_eq_true (by omega), hvt]; rfl⟩)
      fun j hj hwj => ?_
    rw [hpl j (by omega)]; rcases Nat.lt_trichotomy j u with hju | rfl | huj
    · simp [hno j hwj hju]
    · simp
    · simp [hu_sp.2.2.1 j hj huj]
  have hsp_eq := (iterToEoL_succ_pred hm hhdr hp_len).2 hvp_p |>.2.1 (by rw [hp_max, ← hms]; exact hwu)
  rw [hp_max, ← hms] at hsp_eq
  have hsp : iterToEoL.succ z p = v := word_ext_lookup ((iterToEoL.succ_length z p).trans hv.symm) fun k hk => by
    have hkz : k < z.length := by rw [iterToEoL.succ_length] at hk; exact hk
    conv_lhs => rw [OracleCircuit.lookup]
    rw [hsp_eq, List.getElem?_map, List.getElem?_range hkz, Option.map_some, Option.getD_some, hpl k hkz]
    by_cases hku : k = u
    · subst hku; simp; exact hvu
    · simp [hku]
  have hp_nv : p ≠ v := fun heq => by
    have := congrArg (fun x => OracleCircuit.lookup x u) heq
    rw [hpl u (by omega), decide_eq_false (by simp), Bool.false_and, hvu] at this; cases this
  exact ⟨hu_pos, hu_sp.1, decide_eq_true ⟨hvz, hp_nv, hsp⟩, w, hwu, h0w, hno, hms⟩

/-- Witness-length formula for `iter_reduces_to_eol`: selects `0` for an all-false path or the predecessor of `max`. -/
private def iterEoLWitLenForm : SigmaB0Form :=
  .or (.and (.eq (.var 0) .zero) (.bAll 100 (.len 1) (.neg (.mem (.var 100) 1))))
    (.bEx 101 (.len 1) (.and (.mem (.var 101) 1)
      (.and (.bAll 102 (.len 1) (.imp (.lt (.var 101) (.var 102)) (.neg (.mem (.var 102) 1))))
        (.and (.lt (.var 0) (.var 101)) (.and (.or (.eq (.var 0) .zero) (.mem (.var 0) 1))
          (.bAll 103 (.var 101) (.imp (.lt (.var 0) (.var 103)) (.neg (.mem (.var 103) 1)))))))))

/-- `ITER ≤_{AC⁰} END-OF-LINE`: universal `iterAC0Problem` reduces to `iterToEoL`. -/
def iter_reduces_to_eol : AC0ManyOneReduces iterAC0Problem iterToEoL.toSearchProblem where
  instMap := idStrFn 0
  instMap_str0 := by simp
  witMap := { maxLen := .len 1, lenVar := 0, bitVar := 0, bitForm := .const true, lenForm := iterEoLWitLenForm }
  witMap_str01 := by simp [AC0StrFn.maxStrVar, iterEoLWitLenForm, sigmaB0MaxStrVar, SigmaB0Form.imp, numTermMaxStrVar]
  correct := by
    intro z y' hq; simp only [idStrFn_eval, pairStrEnv_zero] at hq ⊢
    rw [EoLAC0Instance.Sol_iff] at hq; rw [iterAC0Problem_Sol_iff]
    rcases hq with ⟨hy'len, hdisj⟩
    have hzl : iterToEoL.vertLen.eval zeroNumEnv (pairStrEnv z []) = z.length := rfl
    rw [hzl] at hy'len hdisj
    by_cases hhas : satSigmaB0 zeroNumEnv (pairStrEnv z []) (hasUnaryMatrixHeader 0 101 100) = true
    · rcases (hasUnaryHeader_iff z).mp hhas with ⟨m, hm', hhdr⟩
      have hvp : validPathProp z m y' := by
        by_contra hnv
        have hyz : y' ≠ List.replicate z.length false := by
          rintro rfl; exact hnv ⟨by simp [OracleCircuit.lookup], fun _ _ => by simp [OracleCircuit.lookup],
            fun _ _ ha => by simp [OracleCircuit.lookup] at ha⟩
        obtain ⟨hs, hp⟩ := (iterToEoL_succ_pred hm' hhdr hy'len).1 hnv
        rcases hdisj with ⟨hy0, _⟩ | ⟨_, hinout⟩
        · exact hyz hy0
        · simp [EoLAC0Instance.hasIn, EoLAC0Instance.hasOut, hs, hp] at hinout
      have hno_out : iterToEoL.hasOut z y' = false := hdisj.elim (fun ⟨hy0, ho⟩ => hy0 ▸ ho) fun ⟨hyz, hinout⟩ =>
        Bool.eq_false_iff.mpr fun h => hinout ((iterToEoL_drop_in hm' hhdr hy'len hvp hyz).2.2.1.trans h.symm)
      have hm_le : matSucc z m (findMaxSat (OracleCircuit.lookup y') m) ≤ findMaxSat (OracleCircuit.lookup y') m := by
        by_contra hlt
        cases (iterToEoL_step_out hm' hhdr hy'len hvp (Nat.lt_of_not_le hlt)).symm.trans hno_out
      rw [unaryTrueStrFn_eval]; simp only [NumTerm.eval, NumTerm.evalLen, pairStrEnv, hy'len]
      by_cases hyz : y' = List.replicate z.length false
      · have h0 : firstSatFrom (fun w => satSigmaB0 (updateEnv zeroNumEnv 0 w)
            (pairStrEnv z y') iterEoLWitLenForm) 0 z.length = 0 := by
          symm; rw [eq_firstSatFrom_iff]; refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ⟨?_, fun k _ hk => by omega⟩⟩
          simp [iterEoLWitLenForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv,
            hyz, OracleCircuit.lookup]
        have hu0 : findMaxSat (OracleCircuit.lookup y') m = 0 := by
          by_contra hne; rcases (validPath_max hvp).2.1 with h0u | ⟨_, hvt⟩
          · exact hne h0u
          · simp [hyz, OracleCircuit.lookup] at hvt
        rw [hu0] at hm_le; rw [h0]; exact Or.inr ⟨m, hm', hhdr, 0, Nat.zero_le _, rfl, Or.inl ⟨rfl, by omega⟩⟩
      · obtain ⟨_, _, _, w, hwu, h0w, hno, hms⟩ := iterToEoL_drop_in hm' hhdr hy'len hvp hyz
        set u := findMaxSat (OracleCircuit.lookup y') m; have hu_sp := validPath_max hvp
        have hfs : firstSatFrom (fun k => satSigmaB0 (updateEnv zeroNumEnv 0 k)
            (pairStrEnv z y') iterEoLWitLenForm) 0 z.length = w := by
          symm; rw [eq_firstSatFrom_iff]
          have hsat_w : ∀ k ≤ z.length, satSigmaB0 (updateEnv zeroNumEnv 0 k)
              (pairStrEnv z y') iterEoLWitLenForm = true ↔ k = w := by
            intro k _; simp only [iterEoLWitLenForm, satSigmaB0, Bool.or_eq_true, Bool.and_eq_true,
              Bool.not_eq_true', List.all_eq_true, List.any_eq_true, List.mem_range, decide_eq_true_eq,
              SigmaB0Form.imp, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hy'len,
              show (0 : Nat) ≠ 101 by decide, show (101 : Nat) ≠ 102 by decide, show (0 : Nat) ≠ 103 by decide,
              ite_false, ite_true]
            refine ⟨?_, fun hkw => ?_⟩
            · rintro (⟨_, hall⟩ | ⟨m₁, _, hm₁_t, hm₁_max, hkm, hk0, hk_no⟩)
              · exfalso; have hf := hall u (by omega); rw [(hu_sp.2.1.resolve_left (by omega)).2] at hf; cases hf
              · have hm1_eq : m₁ = u := by
                  by_contra hne; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
                  · have := (hm₁_max u (by omega)).resolve_left (by simp [hlt])
                    rw [(hu_sp.2.1.resolve_left (by omega)).2] at this; cases this
                  · have hf : OracleCircuit.lookup y' m₁ = false :=
                      if hm₁m : m₁ ≤ m then hu_sp.2.2.1 m₁ hm₁m hgt else hvp.2.1 m₁ (by omega)
                    rw [hf] at hm₁_t; cases hm₁_t
                subst hm1_eq; by_contra hkw; rcases Nat.lt_or_gt_of_ne hkw with hlt | hgt
                · have := (hk_no w hwu).resolve_left (by simp [hlt])
                  rw [h0w.resolve_left (by omega)] at this; cases this
                · rw [hno k hgt hkm] at hk0; simp [show k ≠ 0 by omega] at hk0
            · rw [hkw]
              exact Or.inr ⟨u, by omega, (hu_sp.2.1.resolve_left (by omega)).2,
                fun m₂ hm₂ => if hum : u < m₂ then
                  Or.inr (if hm₂m : m₂ ≤ m then hu_sp.2.2.1 m₂ hm₂m hum else hvp.2.1 m₂ (by omega))
                  else Or.inl (by simp [hum]),
                hwu, h0w, fun j hj => if hwj : w < j then Or.inr (hno j hwj hj) else Or.inl (by simp [hwj])⟩
          refine ⟨Nat.zero_le _, by omega, Or.inl ⟨(hsat_w w (by omega)).mpr rfl, fun k _ hk => ?_⟩⟩
          exact Bool.eq_false_iff.mpr fun ht => by have := (hsat_w k (by omega)).mp ht; omega
        rw [hfs]; exact Or.inr ⟨m, hm', hhdr, w, by omega, rfl, Or.inr ⟨hms ▸ hwu, hms ▸ hm_le⟩⟩
    · have hfalse := Bool.eq_false_iff.mpr hhas
      rcases hdisj with ⟨hyz, _⟩ | ⟨hyz, hinout⟩
      · have h0 : firstSatFrom (fun w => satSigmaB0 (updateEnv zeroNumEnv 0 w)
            (pairStrEnv z y') iterEoLWitLenForm) 0 z.length = 0 := by
          symm; rw [eq_firstSatFrom_iff]; refine ⟨Nat.zero_le _, Nat.zero_le _, Or.inl ⟨?_, fun k _ hk => by omega⟩⟩
          simp [iterEoLWitLenForm, satSigmaB0, NumTerm.eval, NumTerm.evalLen, updateEnv, pairStrEnv, hyz,
            OracleCircuit.lookup]
        rw [unaryTrueStrFn_eval]; simp only [NumTerm.eval, NumTerm.evalLen, pairStrEnv, hy'len]
        rw [h0]; exact Or.inl ⟨hfalse, rfl⟩
      · exfalso; obtain ⟨hs, hp⟩ := iterToEoL_succ_pred_noHeader hfalse hy'len
        simp [EoLAC0Instance.hasIn, EoLAC0Instance.hasOut, hs, hp] at hinout

/-- `ITER ≤_{AC⁰} END-OF-LINE`: every `BoundedIterInstance` reduces to `iterToEoL`. -/
def boundedIter_reduces_to_eol (I : BoundedIterInstance) :
    AC0ManyOneReduces I.toSearchProblem iterToEoL.toSearchProblem :=
  (boundedIter_reduces_to_universalIter I).trans iter_reduces_to_eol

end PNP.KNTSecondOrder
